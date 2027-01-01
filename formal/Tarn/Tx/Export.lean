/- Extend Tarn's graph exporter with ordered edges. Scalar expressions
   compile through ecomp and exportKernelNode, including Cnd.word and hash2. -/
import Tarn.Tx.Tidying
import Tarn.Surface.DoArr
import Tarn.Surface.Checked
import Tarn.Tx.NodeText

namespace Tarn.Tx.DAG

/-- The region that the list of a loop is in: its base, the node that is that
    number and the node where it ends. `put` are the pieces that lie behind the
    list, each with its kind and operands: in a turn behind what the turns
    before left. Of two lists that grow in one loop the one that is handed over
    last lies at the base, and the other over its room: `over` has the node
    where that ends and how many words can stand before the list. `size` is the
    node that has how many words it has, where each turn adds one. -/
private structure Listing where
  base : Nat
  ground : Nat
  stop : Nat
  put : List (List Nat) := []
  kind : Nat := 3
  over : Option (Nat × Nat) := none
  size : Option Nat := none

/-- An occurrence of an ordered word helper. The arguments and results are
    nodes in its caller. These boundaries guide layout only. -/
structure WordSite where
  procedure : Nat
  args : List Nat
  results : List Nat
  /-- For an array parameter, the site and scalar ordinal. The single
      argument is its caller row, with no word procedure to instantiate. -/
  held : Option (Nat × Nat) := none

def WordSite.parameter? (site : WordSite) : Option Nat :=
  site.held.bind fun _ => site.args.head?

def WordSite.move (site : WordSite) (f : Nat → Option Nat) : Option WordSite := do
  return {site with args := ← site.args.mapM f, results := ← site.results.mapM f}

def WordSite.line (site : WordSite) : String :=
  if let some (s,i) := site.held then
    s!"PROC HELD {site.procedure} {s} {i} {site.args.headD 0}"
  else "PROC " ++ " ".intercalate ((site.procedure :: site.args.length :: site.args ++ site.results).map toString)

/-- A scalar procedure has local numbering. Its initial slots are the
    parameters, and its outputs may refer directly to parameters. -/
structure WordProcedure where
  name : String
  arity : Nat
  body : Array Kernel.Node
  outputs : List Nat
  sites : Array WordSite

-- The exporter's private map needs neither injectivity nor size lemmas.
set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure Emission where
  procedures : Array WordProcedure := #[]
  sites : Array WordSite := #[]
  parameters : Std.HashSet Nat := {}
  nextSite : Nat := 0
  nodes : Array Kernel.Node := #[]
  /-- Value numbering for the arithmetic inside an open table. Effect
      nodes have distinct identifiers, including every load and loop input. -/
  words : Std.HashMap String Nat := {}
  lines : Array String := #[]
  /-- Start of the current arithmetic run in emission order. `last` is
      the effect predecessor and can move backwards at a fork. -/
  runStart : Nat := 0
  last : Option Nat := none
  list : Option Listing := none
  /-- The list that grows under it. -/
  low : Option Listing := none
  /-- The words before each list on another one, where that is handed over for
      the last time. -/
  fronts : Array Front := #[]
  /-- What lies open under the list of a loop that has no part in it. -/
  under : List (Listing × Option Listing) := []
  /-- Steps of an open region that no flow has. `aside` says where they go. -/
  asides : Array (Grow → Grow) := #[]
  /-- How many lines there were where the last buffer was opened. -/
  since : Nat := 0
  /-- The least base of each buffer, in order, and what each turned out to
      need: a hash computed while one is open writes below it. -/
  least : List Nat := []
  needs : Array (Nat × Nat × Nat) := #[]

private abbrev Emit := StateT Emission (Except String)

private def appendLine (n : Kernel.Node) (line : String) : Emit Nat := do
  let i := (← get).lines.size
  modify fun g => { g with nodes := g.nodes.push n, lines := g.lines.push line }
  return i

/-- Keep repeated address calculations and literal strides out of the
    certificate. The source link checks the resulting graph against the entry. -/
private def scalarNode (n : Kernel.Node) : Emit Nat := do
  let line ← liftM (exportKernelNode n)
  -- Long uninterrupted arithmetic runs can expand a shared source
  -- expression into thousands of copies before the next effect. Keep
  -- one node per operation there, just as inside a fixed table.
  let g ← get
  unless g.list.any (·.size.isSome) || g.nodes.size - g.runStart ≥ 128 do return ← appendLine n line
  match n with
  | .num _ | .op .. | .ite .. | .read _ | .word _ =>
    if let some i := (← get).words[line]? then
      if (← get).nodes[i]? == some n then return i
    let i ← appendLine n line
    modify fun g => {g with words := g.words.insert line i}
    return i
  | _ => appendLine n line

private def scalar (ctx : Trie Nat) (x : E) : Emit Nat := do
  let base := (← get).lines.size
  let r := ecomp x ctx 0 base
  unless r.ok do throw "unsupported scalar in ordered Ap"
  let atNode (ids : Array Nat) (i : Nat) := if i < base then i else ids.getD (i-base) i
  let mut ids := #[]
  for n in r.nodes do
    let f := atNode ids
    let n := match n with
      | .ite p a b => Kernel.Node.ite (f p) (f a) (f b)
      | _ => Tidying.rename f n
    ids := ids.push (← scalarNode n)
  return atNode ids r.at_

private def effect (op : String) (xs : List Nat) : Emit Nat := do
  let prev := (← get).last.map toString |>.getD "-"
  let i ← appendLine (.wvar (← get).nodes.size) (String.intercalate " " (["effect", op, prev] ++ xs.map toString))
  -- Outside a fixed table the next run can belong to a sibling method.
  modify fun g => {g with last := some i, runStart := i+1, words := if g.list.any (·.size.isSome) then g.words else {}}
  return i

-- Each test has its own straight-line prefix. Only a leaf has a return ABI.
inductive Arms where
  /-- The bodies are in dependency order, including callees used only
      inside a branch or a loop turn. -/
  | program (definitions : List (String × Nat × Ap)) (entry : Arms)
  | leaf (body : Ap)
  | deploy (body : Ap)
  /-- The bytes of the last reply, returned or reverted with. -/
  | relay (ok : Bool) (body : Ap)
  /-- SELFDESTRUCT. The body ends in the account that takes the balance. -/
  | destroy (body : Ap)
  /-- Revert with a selector and the words after it. -/
  | abort (body : Ap)
  | sel (test : Ap) (yes no : Arms)
  /-- `pre` ends in the first values of the carried words and the count.
      The index is variable `slot`, the carried words come after it. -/
  | loop (pre : Ap) (slot : Nat) (body rest : Arms)
  /-- The words the next turn starts from. Behind those of the state come the
      ones for each list of the loop: how many, and whether the list starts
      again with them. -/
  | next (lists : List (Bool × Nat)) (body : Ap)
  /-- The same for the words that a loop is left with from inside a turn. -/
  | quit (lists : List (Bool × Nat)) (body : Ap)
  /-- Bytes returned. The body ends in what `shape` says. -/
  | bytes (shape : List Nat) (body : Ap)
  /-- Bytes that a revert has. -/
  | reverts (shape : List Nat) (body : Ap)
  /-- A loop with a fixed byte prefix and a carried byte cursor. -/
  | packed (pre : Ap) (slot : Nat) (widths : List Nat) (body rest : Arms)
  /-- The last step of a turn appends these fixed-width pieces. -/
  | append (widths : List Nat) (body : Ap)
  /-- As `loop`, where turns also write one list or two, which they or `rest`
      hand over. -/
  | grow (pre : Ap) (slot lists : Nat) (body rest : Arms)
  /-- The same for one list, where another one is there and needed later. -/
  | upon (pre : Ap) (slot : Nat) (table : Bool) (body rest : Arms)
  /-- As `loop`, where turns also add to a list that an earlier loop or the turn
      around writes. Before the count `pre` has `words` words that go behind that
      list first, and `kind` is 3 or 6 as in the shape of bytes. -/
  | more (pre : Ap) (slot kind words : Nat) (body rest : Arms)
  /-- `pre` ends in the test. Both sides can lead to `rest`, with `count`
      words in the variables from `slot` on. -/
  | join (pre : Ap) (slot count : Nat) (yes no rest : Arms)
  /-- The words that the join of this arm starts from. -/
  | pass (body : Ap)

/-! `Effect` is a pinned type. A LOG data count that no LOG has stands
for one of these: a read of the code's own words, ecrecover, a calldata
word at a computed offset, a hash of parts of words, a call of unknown code
with its kind and the form of its input, a creation with its salt or none
and the form of its initcode, a question about one word with
its kind, reads of a reply, a blob's hash, a copy of words of an account's
code followed by a bind for each word, a word of arithmetic that what
follows names, bytes that are hashed, logged or sent, and an entry of a
table of constants. -/
def argCount := 8
def closedCount := 9
def readCount := 10
def hashCount := 11
def askCount := 12
def lookCount := 13
def replySizeCount := 14
def replyWordCount := 15
def blobCount := 16
def copyCount := 17
def codeWordCount := 18
def createCount := 19
def namedCount := 20
/-- Who takes the bytes (0 a hash, 1 a log, 2 to 5 a call by its kind), how
    many topics or operands that has, and the shape of the bytes: 1 for a
    selector, how many words come before the first piece, how many pieces,
    and for each 0 for a word, 1 for bytes of the calldata with zeros up to
    whole words, 2 for those bytes alone, 3 for the list of a loop, 4 for
    bytes of the last reply with such zeros, 5 for those alone, 6 for the second
    list of a loop, 64 + slot for a nested list and
    32 + n for the last n bytes of a word. Then the topics or operands, the selector, the
    words, and the operands of each piece: a word or a length, for the
    calldata where it starts too, and for a list none. -/
def bytesCount := 21
/-- The index, then every entry. -/
def tableCount := 22
/-- A word of the table of a loop, by its index, and one that goes in its
    place. -/
def peekCount := 23
def pokeCount := 24
def sliceCount := 25
def probeCount := 26
def heldCount := 27

private def codeRead (op : Effect) (xs : List E) : Option Nat :=
  match op,xs with
  | .log, [.num n,.num i] => if n == argCount then some i else none
  | _, _ => none

private def hashOf : List E → Option (E × List (Nat × Nat))
  | [] => some (.last,[])
  | x :: .num start :: .num len :: rest => (hashOf rest).map fun (xs,cuts) => (.more x xs,(start,len)::cuts)
  | _ => none

-- A copy of words, and the words bound right after it.
private def copyRead (op : Effect) (xs : List E) : Option (Nat × E × E) :=
  match op,xs with
  | .log, [.num n,.num count,a,off] => if n == copyCount then some (count,a,off) else none
  | _, _ => none

private def copiedWords : Nat → Nat → Ap → Option (List Nat × Ap)
  | 0,_,p => some ([],p)
  | n+1,k,.word i (.effect .log [.num c,.num j]) p =>
    if c == codeWordCount && j == k then (copiedWords n (k+1) p).map fun (xs,p) => (i::xs,p) else none
  | _,_,_ => none

private def lookOf (kind : Nat) (xs : List Nat) : Option (String × (Nat → Flow → Flow)) :=
  match kind,xs with
  | 0,[] => some ("Gas",.look .gas)
  | 1,[a] => some ("Balance",.look (.balance a))
  | 2,[a] => some ("CodeSize",.look (.codeSize a))
  | 3,[a] => some ("CodeHash",.look (.codeHash a))
  | _,_ => none

-- What a bound word is when no effect makes it.
private def pureRead (op : Effect) (xs : List E) : Option E :=
  match op,xs with
  | .log, .num n :: xs =>
    if n == readCount then match xs with
      | [x] => some (.read x)
      | _ => none
    else if n == namedCount then match xs with
      | [x] => some x
      | _ => none
    else if n == hashCount then (hashOf xs).map fun (words,cuts) => .hashOf words cuts
    else none
  | _, _ => none

-- Kind, form of the input, then address, value, gas and the input's words.
private def askOf (kind form : Nat) (xs : List Nat) : Option (String × (Nat → Flow → Flow)) := do
  let (name,q,rest) ← match kind,xs with
    | 0,a::x::g::rest => some ("Call",Ask.call a x g,rest)
    | 1,a::x::g::rest => some ("CallCode",Ask.callcode a x g,rest)
    | 2,a::g::rest => some ("Delegate",Ask.delegate a g,rest)
    | 3,a::g::rest => some ("Static",Ask.static a g,rest)
    | _,_ => none
  let (form,x) ← match form,rest with
    | 0,ws => some ("Words",Input.words ws)
    | 1,sel::ws => some ("Typed",Input.typed sel ws)
    | 2,[n] => some ("Whole",Input.whole n)
    | 4,sel::off::len::stop::size::ws => some ("Tail",Input.tail sel ws off len stop size)
    | _,_ => none
  return (s!"{name}({form})",.ask q x)

-- One if there is a salt, form of the initcode, then value, salt and words.
private def createOf (kind form : Nat) (xs : List Nat) : Option (String × (Nat → Flow → Flow)) := do
  let (name,value,salt,rest) ← match kind,xs with
    | 0,v::rest => some ("Create",v,none,rest)
    | 1,v::salt::rest => some ("Create2",v,some salt,rest)
    | _,_ => none
  let (form,x) ← match form,rest with
    | 0,ws => some ("Words",Init.plain (.words ws))
    | 1,sel::ws => some ("Typed",Init.plain (.typed sel ws))
    | 2,[n] => some ("Whole",Init.plain (.whole n))
    | 3,ws => some ("Image",Init.image ws)
    | _,_ => none
  return (s!"{name}({form})",.create value salt x)

/-! ### Bytes in an open buffer

A buffer is opened by a line of its own, and each write is one that names the
node where the buffer ended. The nodes of the ends come between, since the
rules compare them by their numbers. -/

private def node (x : Kernel.Node) : Emit Nat := do appendLine x (← liftM (exportKernelNode x))

private def references (nodes : Array Kernel.Node) (lines : Array String) (i : Nat) : List Nat :=
  match nodes[i]? with
  | some (.op _ xs) | some (.keccak xs) | some (.hash xs _) => xs
  | some (.hashOf ps) => ps.filterMap fun | .word x .. => some x | _ => none
  | some (.read x) | some (.pick _ _ x) => [x]
  | some (.wvar _) => ((lines.getD i "").splitOn " ").drop 3 |>.filterMap String.toNat?
  | _ => []

/-- Estimate spill room before fixing the addresses in an open buffer.
    A read of a mutable lane cannot be repeated past a write. Count the
    results still in use along with expressions captured on entry. These
    can outnumber the words explicitly carried through a loop head. -/
private def spillRoom (nodes : Array Kernel.Node) (lines : Array String) (since : Nat) : Nat := Id.run do
  let mut live : Std.HashSet Nat := {}
  let mut peak := 0
  for k in [0:nodes.size - since] do
    let i := nodes.size - 1 - k
    live := live.erase i
    let args := references nodes lines i
    for x in args do
      if x ≥ i then continue
      if x < since then
        match nodes[x]? with
        | some (.num _) | some (.word _) => continue
        | _ => live := live.insert x
      else if (lines.getD x "").startsWith "effect Peek " then
        live := live.insert x
    peak := max peak live.size
  return if peak > 16 then 32 * peak else 0

/-- Room for hash inputs, table reads and wide loop states while a buffer
    is open, in bytes from address zero. -/
private def scratch (nodes : Array Kernel.Node) (lines : Array String) (since : Nat) : Nat := Id.run do
  let mut todo := (List.range (nodes.size - since)).map (· + since)
  let mut most := spillRoom nodes lines since
  for i in [since:nodes.size] do
    if let "effect"::op::_::xs := (lines.getD i "").splitOn " " then
      todo := xs.filterMap (·.toNat?) ++ todo
      -- A full loop state outside DUP reach may need a spill slot per
      -- carried word. Keep that space below the first fixed table.
      if op == "Head" && xs.length > 16 then most := max most (32 * xs.length)
      if op.startsWith "Data(" || op == "ReplyWord" then most := max most 32
  let mut seen : Array Bool := Array.replicate nodes.size false
  for _ in [0:nodes.size + 1] do
    let mut more := []
    for i in todo do
      if seen.getD i true then continue
      seen := seen.setIfInBounds i true
      match nodes[i]? with
      | some (.op _ xs) => more := xs ++ more
      | some (.read x) => more := x :: more
      | some (.keccak xs) => most := max most (32 * xs.length); more := xs ++ more
      | some (.hash xs _) => most := max most (32 * (xs.length + 1)); more := xs ++ more
      | some (.hashOf ps) =>
        most := max most (32 * (ps.length + 1))
        for p in ps do if let .word x _ _ := p then more := x :: more
      | _ => pure ()
    if more.isEmpty then break
    todo := more
  return most

/-- A buffer for bytes after `below` of a selector and words. -/
private def openAt (below : Nat) : Emit (Nat × Nat) := do
  let g ← get
  let base := max below (g.least.getD g.needs.size 0)
  modify fun g => {g with since := g.lines.size}
  discard <| effect s!"Open({base})" []
  return (base,← node (.num base))

private def closed (base : Nat) : Emit Unit :=
  modify fun g => {g with list := none, needs := g.needs.push (g.since,g.nodes.size,max base (scratch g.nodes g.lines g.since))}

/-- The end `n` bytes after `stop`: a number where that is one. -/
private def further (stop n : Nat) : Emit Nat := do
  match (← get).nodes[stop]? with
  | some (.num a) => node (.num (wadd a n))
  | _ => node (.op .add [stop,← node (.num n)])

/-- The end after `len` bytes from `stop` on and the zeros that fill them. -/
private def filledEnd (stop len : Nat) : Emit Nat := do
  let sum ← node (.op .add [len,← node (.num 31)])
  node (.op .add [stop,← node (.op .and [sum,← node (.num (W-32))])])

/-- Whether two nodes are written the same, `depth` operations down. A key is
    computed again for each test. -/
private def alike (nodes : Array Kernel.Node) : (depth : Nat) → Nat → Nat → Bool
  | 0,i,j => i == j
  | d+1,i,j => i == j || match nodes[i]?,nodes[j]? with
    | some (.num a),some (.num b) => a == b
    | some (.op f xs),some (.op g ys) => f == g && xs.length == ys.length && (xs.zip ys).all fun (x,y) => alike nodes d x y
    | _,_ => false

/-- A nested loop has its own slot. Tags below 64 are reserved for
    scalar pieces, packed words and the two lanes of a single loop. -/
def onKind (slot : Nat) := 64 + slot

private def listPart (k : Nat) := k == 3 || k == 6 || 64 ≤ k

private def Emission.stack (g : Emission) : List Listing :=
  g.list.toList ++ g.low.toList ++ g.under.flatMap fun (r,low) => r :: low.toList

/-- The pieces of a shape, each with its operands. -/
private def pieces : List Nat → List Nat → Except String (List (List Nat))
  | [],_ => return []
  | k::ks,xs => do
    let n := if k == 1 || k == 2 then 2 else if listPart k then 0 else 1
    if xs.length < n then throw "a piece misses its operands"
    return (k::xs.take n)::(← pieces ks (xs.drop n))

/-- Write pieces from node `stop` on: where they end, and the steps. -/
private def puts (stop : Nat) (parts : List (List Nat)) : Emit (Nat × (Grow → Grow)) := do
  let mut stop := stop
  let mut steps : Grow → Grow := id
  for part in parts do
    let old := stop
    let before := steps
    match part with
    | [0,x] =>
      stop ← further old 32
      let now := stop
      discard <| effect "Put" [old,x]
      steps := fun p => before (.put x now p)
    | [1,off,len] =>
      let last ← node (.op .add [old,len])
      stop ← filledEnd old len
      let now := stop
      discard <| effect "PutBytes" [last,old,off,len]
      steps := fun p => before (.bytes off len last now p)
    | [2,off,len] =>
      stop ← node (.op .add [old,len])
      let now := stop
      discard <| effect "PutRaw" [old,off,len]
      steps := fun p => before (.raw off len now p)
    | [_] => throw "a list must lie next to the bytes before it"
    | [4,len] =>
      let last ← node (.op .add [old,len])
      stop ← filledEnd old len
      let now := stop
      discard <| effect "PutReply" [last,old,len]
      steps := fun p => before (.reply true len last now p)
    | [5,len] =>
      stop ← node (.op .add [old,len])
      let now := stop
      discard <| effect "PutReplyRaw" [old,len]
      steps := fun p => before (.reply false len now now p)
    | [k,x] =>
      unless 32 < k && k < 64 do throw "a piece has a kind"
      let n := k - 32
      -- A whole word is written, of which the next piece covers the end.
      -- That of a number is one: the check of the code knows it as such.
      let y ← match (← get).nodes[x]? with
        | some (.num a) => node (.num (wshl (8*(32-n)) a))
        | _ => node (.op .shl [← node (.num (8*(32-n))),x])
      stop ← further old n
      let now := stop
      discard <| effect "Put" [old,y]
      steps := fun p => before (.part n x y now p)
    | _ => throw "a piece has a kind"
  return (stop,steps)

/-- Bring what lies behind the list to these pieces. -/
private def Listing.extend (r : Listing) (parts : List (List Nat)) : Emit (Listing × (Grow → Grow)) := do
  let nodes := (← get).nodes
  let same (a b : List Nat) := a.headD 0 == b.headD 0 && a.length == b.length && (a.zip b).tail.all fun (x,y) => alike nodes 64 x y
  unless r.put.length ≤ parts.length && (r.put.zip parts).all fun (a,b) => same a b do
    throw "a list was handed over with other bytes behind it before. Those lie there: hand it over with nothing behind it first"
  let (stop,steps) ← puts r.stop (parts.drop r.put.length)
  let r := {r with stop, put := parts}
  modify fun g => {g with list := some r}
  return (r,steps)

private structure Built where
  /-- The steps by which an open region hands the bytes over, or the buffer that
      is closed with that and its base, which the upper of two lists has none
      of. -/
  way : (Out → Grow → Grow) ⊕ (Option Nat × (Out → Flow → Flow))
  /-- What the line of who takes the bytes says of them, and its operands. -/
  span : String
  args : List Nat

/-- Bytes in a region of their own on the one that is open. Its words come last,
    right before the bytes. -/
private def over (r : Listing) (lead : Lead) (parts : List (List Nat)) : Emit Built := do
  let ws := lead.words
  let room := ws.length
  let start ← if room == 0 then pure r.stop else further r.stop (32*room)
  let (stop,steps) ← puts start parts
  let mut places := []
  for k in List.range room do places := places ++ [← if k == 0 then pure r.stop else further r.stop (32*k)]
  let off ← if lead.sel.isSome then further r.stop 28 else pure r.stop
  let size ← match (← get).nodes[stop]?,(← get).nodes[off]? with
    | some (.num a),some (.num b) => node (.num (a-b))
    | _,_ => node (.op .sub [stop,off])
  for (x,p) in (ws.zip places).reverse do discard <| effect "Put" [p,x]
  return ⟨.inl fun o p => .built start room none (steps (.done size)) {lead,places,off} o p,"Over",[off,size]⟩

/-- An effect can borrow the bytes immediately past a live list. Take
    the two adjacent spans together and leave the original cursor in place. -/
private def Listing.borrow (r : Listing) (parts : List (List Nat)) (stays : Bool) :
    Emit (Nat × (Front → Nat → Out → Grow → Grow) × (Grow → Grow)) := do
  if stays && r.put.isEmpty && !parts.isEmpty && parts.all (fun p => p.head?.any (· ≤ 2)) then
    let (last,steps) ← puts r.stop parts
    return (last,fun f size => .built r.stop 0 none (steps (.done size)) {f with across := true},steps)
  let (r,steps) ← r.extend parts
  return (r.stop,fun f size o p => steps (.take f size o p),steps)

/-- Hand over a list that lies on another. Its words stand right before it, in
    the room that the start of the list leaves. For the last time the flow has
    in place of a base which of `fronts` the words are. -/
private def topmost (stays : Bool) (r : Listing) (roof room : Nat) (lead : Lead) (parts : List (List Nat)) : Emit Built := do
  let ws := lead.words
  if room < ws.length then throw "a list has more words before it than there is room for"
  let (last,borrow,steps) ← r.borrow parts stays
  let at_ (n : Nat) := if n == 0 then pure roof else further roof n
  let first := 32 * (room - ws.length)
  let places ← (List.range ws.length).mapM fun k => at_ (first + 32*k)
  let off ← at_ (first + if lead.sel.isSome then 28 else 0)
  let size ← node (.op .sub [last,off])
  for (x,p) in (ws.zip places).reverse do discard <| effect "Put" [p,x]
  let front : Front := {lead,places,off}
  if stays then return ⟨.inl (borrow front size),"Over",[off,size]⟩
  let which := (← get).fronts.size
  modify fun g => {g with fronts := g.fronts.push front, list := g.low, low := none}
  if 64 ≤ r.kind then
    let (list,low)::under := (← get).under | throw "a list lies on no other"
    modify ({· with list := some list, low, under})
  return ⟨.inr (none,.built which r.ground (steps (.done size)) lead),"Over",[off,size]⟩

/-- Write bytes of a shape. `stays` says which lists are needed after them. -/
private def built (stays : Nat → Bool) (shape xs : List Nat) : Emit Built := do
  let typed::words::count::parts := shape | throw "bytes have a shape"
  unless parts.length == count do throw "bytes have a shape"
  let (sel,xs) ← match typed,xs with
    | 0,xs => pure (none,xs)
    | _,x::xs => pure (some x,xs)
    | _,[] => throw "the bytes miss their selector"
  let lead : Lead := ⟨sel,xs.take words⟩
  let below := 32 * (words + if sel.isSome then 1 else 0)
  let parts ← liftM (pieces parts (xs.drop words))
  let (r,parts,own) ← match (← get).list,parts with
    | some r,[k]::parts => do
      if k != r.kind then
        let g ← get
        let stack := g.stack
        let some (first,d) := stack.zipIdx.find? (·.1.kind == k) |
          throw "the requested list is no longer open"
        let suffix := parts.all (·.head? == some 0)
        let kinds := if suffix then [[k]] else [k] :: parts
        let count := kinds.length - 1
        unless g.low.isNone && count ≤ d && ((stack.take (d+1)).reverse.take kinds.length).map (fun l => [l.kind]) == kinds do
          throw "of two lists that a loop writes the one that is handed over last lies under the other: hand the other over for the last time before it"
        let mut last := (stack[d-count]?.getD r).stop
        let mut extra := []
        if suffix then
          for part in parts do
            let [0,x] := part | throw "a suffix takes whole words"
            discard <| effect "Put" [last,x]
            last ← further last 32
            extra := (x,last)::extra
        extra := extra.reverse
        if first.over.isSome then
          unless lead.words.isEmpty do throw "a slice starting at an inner list has no leading words"
          let size ← node (.op .sub [last,first.ground])
          return ⟨.inl (.take {lead,off := first.ground,span := (d-count,count),extra} size),"Over",[first.ground,size]⟩
        let off := first.base - below + if sel.isSome then 28 else 0
        let size ← if off == 0 then pure last else node (.op .sub [last,← node (.num off)])
        return ⟨.inl (.take {lead,span := (d-count,count),extra} size),s!"({first.base},{words},{if sel.isSome then 1 else 0})",size :: sel.toList ++ lead.xs⟩
      if let some (roof,room) := r.over then return ← topmost (stays k) r roof room lead parts
      pure (r,parts,false)
    | some r,_ => return ← over r lead parts
    | none,[_]::_ => throw "the list of a loop is handed over before another loop, and before an `if` whose sides meet"
    | none,_ => do
      let (base,start) ← openAt below
      pure ({base,ground := start,stop := start},parts,true)
  let (stop,borrow,steps) ← if own then do
    let (last,steps) ← puts r.stop parts
    pure (last,Grow.take,steps)
  else r.borrow parts (stays r.kind)
  let off := r.base - below + if sel.isSome then 28 else 0
  let size ← if off == 0 then pure stop else node (.op .sub [stop,← node (.num off)])
  return ⟨if !own && stays r.kind then .inl (borrow {lead} size)
      else .inr (some r.base,.built r.base r.ground (steps (.done size)) lead),
    s!"({r.base},{words},{if sel.isSome then 1 else 0})",size :: sel.toList ++ lead.xs⟩

/-- The line of who takes the bytes, with operands before and after them. -/
private def Built.line (b : Built) (who : String) (first last : List Nat := []) : Emit Nat :=
  effect ((if b.span == "Over" then who else who ++ "Bytes") ++ b.span) (first ++ b.args ++ last)

/-- Steps of an open region at this place of the flow. No word has number `W`. -/
private def aside (steps : Grow → Grow) : Emit (Flow → Flow) := do
  let k := (← get).asides.size
  modify fun g => {g with asides := g.asides.push steps}
  return .arg k W

/-- `o` has taken the bytes, and `rest` follows. -/
private def Built.then_ (b : Built) (o : Out) (rest : Emit (Nat × Flow)) : Emit (Nat × Flow) := do
  let on ← match b.way with
    | .inl steps => aside (steps o)
    | .inr (base,whole) => do base.forM closed; pure (whole o)
  let (r,p) ← rest
  return (r,on p)

/-- Space needed at a use, in words. The gap between two live regions
    can serve either one, since each handover restores the region. -/
private structure Use where
  kind : Nat
  before : Nat
  after : Nat

private def handing : List Nat → List Use
  | typed::words::_::k::ks => if listPart k then
      ⟨k,words + typed,if ks.all (· == 0) then ks.length else 0⟩ ::
        (ks.takeWhile listPart).map (⟨·,0,0⟩) else []
  | _ => []

/-- Each time that a list is handed over. -/
private partial def handings : Ap → List Use
  | .word _ (.effect .log (.num n :: .num _ :: .num _ :: .num typed :: .num words :: .num count :: xs)) rest =>
    let parts := (xs.take count).filterMap fun | .num k => some k | _ => none
    (if n == bytesCount then handing (typed::words::count::parts) else []) ++ handings rest
  | .word _ _ rest | .req _ _ _ _ rest | .call _ _ _ _ rest => handings rest
  | _ => []

/-- Whether an element of a table is read or written. The table has to be open
    there, as for a hand-over. -/
private partial def indexes (kind : Nat) : Ap → Bool
  | .word _ (.effect .log (.num n :: .num k :: _)) rest => (n == peekCount || n == pokeCount) && k == kind || indexes kind rest
  | .word _ _ rest | .req _ _ _ _ rest | .call _ _ _ _ rest => indexes kind rest
  | _ => false

/-- Reuse the address of an adjacent element for literal strides. The
    checker follows at most four such additions back to the table base. -/
private def cellAddress (ground fuel x : Nat) : Emit Nat := do
  let ns := (← get).nodes
  let parameters := (← get).parameters
  if let some (.num a) := ns[x]?.filter (fun _ => !parameters.contains x) then
    -- The layout may raise this table after discovering spill slots.
    -- An absolute address must move independently of equal scalar literals.
    if let some (.num b) := ns[ground]? then return ← node (.num (wadd (wshl 5 a) b))
    return ← scalarNode (.op .add [← scalarNode (.num (wshl 5 a)),ground])
  if let fuel+1 := fuel then
    if let some (.op .add [j,d]) := ns[x]? then
      if let some (.num n) := ns[d]?.filter (fun _ => !parameters.contains d) then
        let prev ← cellAddress ground fuel j
        return ← scalarNode (.op .add [prev,← scalarNode (.num (wshl 5 n))])
  let far ← scalarNode (.op .shl [← scalarNode (.num 5),x])
  scalarNode (.op .add [far,ground])

/-- Where word `x` of the open table lies, how many it has, and `x` as the test
    before it has it. -/
private def cell (kind x : Nat) : Emit (Nat × Nat × Nat × Nat) := do
  let g ← get
  let some (r,d) := g.stack.zipIdx.find? (·.1.kind == kind) | throw "an element is read or written of a table that is no longer there"
  let some size := r.size | throw "the requested region is not a table"
  unless r.put.isEmpty do throw "a table was handed over with other bytes behind it. Read and write its elements before that"
  let ns := (← get).nodes
  let x := (ns.findSomeRev? fun
    | .op .lt [y,n] => if n == size && alike ns 64 y x then some y else none
    | _ => none).getD x
  return (← cellAddress r.ground 4 x,size,x,d)

/-- What follows has no use for the table that is open. -/
private def unused (rest : Emit (Nat × Flow)) : Emit (Nat × Flow) := do
  let some r := (← get).list | throw "no table is open"
  if let (parent,low)::under := (← get).under then
    modify ({· with list := some parent, low, under})
  else closed r.base
  let (id,p) ← rest
  return (id,.built r.base r.ground (.done 0) {} .close p)

private def wordValues (ctx : Trie Nat) (xs : List Val) : Emit (List Nat) :=
  xs.mapM fun
    | .w x => scalar ctx x
    | _ => throw "expected word results"

/-- Instantiate a local graph in the caller's numbering for the source
    equality. Only earlier declarations are in scope inside a body. -/
private def callWords (ctx : Trie Nat) (f : Nat) (xs : List Val) (ks : List Bool) (slot : Nat) :
    Emit (Trie Nat) := do
  let some proc := (← get).procedures[f]? | throw "unknown or forward word call"
  unless proc.arity == xs.length && proc.outputs.length == ks.length && !ks.contains true do
    throw s!"wrong word signature for {proc.name}"
  let args ← wordValues ctx xs
  let mut ids := args.toArray
  for op in proc.body do
    ids := ids.push (← scalarNode (Tidying.rename (fun i => ids.getD i 0) op))
  let results ← proc.outputs.mapM fun i => do
    let some id := ids[i]? | throw s!"missing result of {proc.name}"
    pure id
  let sites := proc.sites.filterMap fun site => site.move fun i => ids[i]?
  modify fun g => {g with sites := (g.sites.push {procedure := f,args,results}) ++ sites}
  let mut result := ctx
  for id in results, j in [slot:slot+ks.length] do
    result := result.put (j+1) j id
  return result

private def wordBody (ctx : Trie Nat) : Ap → Emit (List Nat)
  | .ret xs => wordValues ctx xs
  | .word i (.of x) rest => do
    wordBody (ctx.put (i+1) i (← scalar ctx x)) rest
  | .call f xs ks slot rest => do
    wordBody (← callWords ctx f xs ks slot) rest
  | _ => throw "a scalar procedure must be effect free"

def wordProcedures (defs : List (String × Nat × Ap)) : Except String (Array WordProcedure) := do
  let mut procedures := #[]
  for (name,arity,body) in defs do
    let params := List.range arity
    let (outputs,g) ← (wordBody (index params) body).run
      {procedures, nodes := params.toArray.map Kernel.Node.wvar, lines := Array.replicate arity ""}
    procedures := procedures.push {name,arity,body := g.nodes.extract arity g.nodes.size,outputs,sites := g.sites}
  return procedures

private abbrev Exit := Trie Nat → List Nat → Emit (Nat × Flow)

private instance : Inhabited Flow := ⟨.pass⟩

/-- `stays` says which lists that are open are needed after all of this. -/
private partial def graph (stays : Nat → Bool) (done : Exit) (ctx : Trie Nat) : Ap → Emit (Nat × Flow)
  | .word i (.of x) rest => do
    let j ← scalar ctx x
    graph stays done (ctx.put (i+1) i j) rest
  | .word i (.effect op xs) rest => do
    if let some at_ := codeRead op xs then
      let j ← effect s!"CodeArg({at_})" []
      let (r,p) ← graph stays done (ctx.put (i+1) i j) rest
      return (r,.arg at_ j p)
    if let (.log,.num marker :: .num addr :: .num len :: input) := (op,xs) then
      if marker == probeCount then
        let some pc := Precompile.ofAddr addr | throw "invalid precompile address"
        unless len ≤ 32 * input.length && len < 65536 do throw "invalid precompile prefix"
        let args ← input.mapM (scalar ctx)
        let j ← effect s!"Probe({addr},{len})" args
        let some (vars,rest) := copiedWords 4 0 rest | throw "a precompile binds its output words"
        let ids ← (List.range 4).mapM fun k => effect s!"CodeWord({k})" []
        let ctx := (i::vars).zip (j::ids) |>.foldl (fun t (i,j) => t.put (i+1) i j) ctx
        let (r,p) ← graph stays done ctx rest
        return (r,.closed (.probe pc len) args j (ids.zipIdx.foldr (fun (x,k) p => .read (.padded k) x p) p))
    if let some (n,a,off) := copyRead op xs then
      let a ← scalar ctx a
      let off ← scalar ctx off
      discard <| effect s!"CodeCopy({n})" [a,off]
      let some (vars,rest) := copiedWords n 0 rest | throw "a copy of code binds its words"
      let ids ← (List.range n).mapM fun k => effect s!"CodeWord({k})" []
      let ctx := (i::vars).zip ((ids.headD 0)::ids) |>.foldl (fun t (i,j) => t.put (i+1) i j) ctx
      let (r,p) ← graph stays done ctx rest
      return (r,.code a off ids p)
    if let (.log,[.num marker,.num h,.num _,.num arg,x]) := (op,xs) then
      if marker == heldCount then
        -- A nested definition can be opened repeatedly. Number each
        -- instance at its first argument in the final caller traversal.
        let j ← match x with
          | .num c => node (.num c)
          | _ => scalar ctx x
        let g ← get
        let nextSite := g.nextSite + (arg == 0).toNat
        let site : WordSite := {procedure := h, args := [j], results := [], held := some (nextSite-1,arg)}
        set {g with nextSite, sites := g.sites.push site, parameters := g.parameters.insert j}
        return ← graph stays done (ctx.put (i+1) i j) rest
    if let some x := pureRead op xs then
      let j ← scalar ctx x
      return ← graph stays done (ctx.put (i+1) i j) rest
    if let (.log,.num n :: at_ :: entries) := (op,xs) then
      if n == tableCount then
        let entries ← entries.mapM fun | .num x => pure x | _ => throw "a table has an entry that is no number"
        let k ← scalar ctx at_
        let j ← effect (dataName entries) [k]
        -- The result can be a loop length or an array index. These
        -- comparison nodes are proof data and have no runtime users.
        let limit := entries.foldl max 0 + 1
        if limit < W then
          let hi ← node (.num limit)
          discard <| node (.op .lt [j,hi])
        let (r,p) ← graph stays done (ctx.put (i+1) i j) rest
        return (r,.read (.data entries k) j p)
    if let (.log,.num n :: xs) := (op,xs) then
      if n == peekCount || n == pokeCount then
        let .num kind::xs := xs | throw "a table access needs a region"
        let ids ← xs.mapM (scalar ctx)
        let x::ys := ids | throw "an element of a table has an index"
        let (at_,size,x,d) ← cell kind x
        let (j,on) ← match ys with
          | [y] => do
            let j ← effect "Put" [at_,y]
            pure (j,← aside (.poke d x size at_ y))
          | _ => do let j ← effect "Peek" [at_]; pure (j,← aside (.peek d x size at_ j))
        let after := graph stays done (ctx.put (i+1) i j) rest
        let (r,p) ← if d != 0 || stays kind || indexes kind rest || (handings rest).any (·.kind == kind) then after else unused after
        return (r,on p)
    if let (.log,.num n :: .num kind :: .num ops :: .num typed :: .num words :: .num count :: xs) := (op,xs) then
      if n == bytesCount then
        let parts ← (xs.take count).mapM fun | .num p => pure p | _ => throw "bytes have a shape"
        let ids ← (xs.drop count).mapM (scalar ctx)
        let needed := fun k => stays k || (handings rest).any (·.kind == k) || indexes k rest
        let b ← built needed (typed::words::count::parts) (ids.drop ops)
        let own := ids.take ops
        let (j,o) ← match kind,own with
          | 0,[] => do let j ← b.line "Hash"; pure (j,Out.hash j)
          | 1,ts => do let j ← b.line "Log" [] ts; pure (j,Out.log ts)
          | k,ops => do
            let some (name,_) := askOf (k-2) 0 ops | throw "invalid call operands"
            let q ← match k,ops with
              | 2,[a,x,g] => pure (Ask.call a x g)
              | 3,[a,x,g] => pure (Ask.callcode a x g)
              | 4,[a,g] => pure (Ask.delegate a g)
              | 5,[a,g] => pure (Ask.static a g)
              | _,_ => throw "invalid call operands"
            let j ← b.line ((name.splitOn "(").headD "") ops
            pure (j,Out.ask q j)
        let after := graph stays done (ctx.put (i+1) i j) rest
        -- A child may be the final reader of a fixed parent table. Drop
        -- that table before indexing a deeper one in the continuation.
        if let .inr (none,_) := b.way then
          if let some r := (← get).list then
            if r.size.isSome && !needed r.kind then return ← b.then_ o (unused after)
        return ← b.then_ o after
    let (count, call, xs) ← match op,xs with
      | .log, .num n :: rest =>
        if n == askCount || n == createCount then match rest with
          | .num kind :: .num form :: rest => pure (n,(kind,form),rest)
          | _ => throw "a call names its kind and its input"
        else if n == lookCount || n == closedCount || n == sliceCount then match rest with
          | .num kind :: rest => pure (n,(kind,0),rest)
          | _ => throw "a question names its kind"
        else pure (n,(0,0),rest)
      | .log, _ => throw "missing LOG data length"
      | _, _ => pure (0,(0,0),xs)
    let args ← xs.mapM (scalar ctx)
    -- What takes a few words has them in a region of its own while one is open.
    if let some r := (← get).list then
      if op matches .log then
        if count == askCount then
          let some (name,f) := askOf call.1 call.2 args | throw "invalid call operands"
          if let .ask q x _ _ := f 0 .pass then
            let lead : Option Lead := match x with
              | .words ws => some ⟨none,ws⟩
              | .typed sel ws => some ⟨some sel,ws⟩
              | _ => none
            if let some lead := lead then
              let b ← over r lead []
              let j ← b.line ((name.splitOn "(").headD "") (args.take q.args.length)
              return ← b.then_ (.ask q j) (graph stays done (ctx.put (i+1) i j) rest)
        else if count ≤ 7 && count ≤ args.length && args.length - count ≤ 4 then
          let b ← over r ⟨none,args.take count⟩ []
          let ts := args.drop count
          let j ← b.line "Log" [] ts
          return ← b.then_ (.log ts) (graph stays done (ctx.put (i+1) i j) rest)
    let (name, f) : String × (Nat → Flow → Flow) ← match op, args with
      | .caller, [] => pure ("Caller", Flow.read .caller)
      | .address, [] => pure ("Address", Flow.read .address)
      | .sload, [k] => pure ("SLoad", Flow.read (.slot k))
      | .tload, [k] => pure ("TLoad", Flow.read (.temp k))
      | .sstore, [k,v] => pure ("SStore", fun _ => .write false k v)
      | .tstore, [k,v] => pure ("TStore", fun _ => .write true k v)
      | .origin, [] => pure ("Origin", Flow.read .origin)
      | .gasprice, [] => pure ("GasPrice", Flow.read .gasprice)
      | .blockhash, [i] => pure ("BlockHash", Flow.read (.blockhash i))
      | .coinbase, [] => pure ("Coinbase", Flow.read .coinbase)
      | .timestamp, [] => pure ("Timestamp", Flow.read .timestamp)
      | .number, [] => pure ("Number", Flow.read .number)
      | .prevrandao, [] => pure ("PrevRandao", Flow.read .prevrandao)
      | .gaslimit, [] => pure ("GasLimit", Flow.read .gaslimit)
      | .chainid, [] => pure ("ChainId", Flow.read .chainid)
      | .selfbalance, [] => pure ("SelfBalance", Flow.read .selfbalance)
      | .basefee, [] => pure ("BaseFee", Flow.read .basefee)
      | .blobbasefee, [] => pure ("BlobBaseFee", Flow.read .blobbasefee)
      | .log, ds =>
        if count == sliceCount then
          let some pc := Precompile.ofAddr call.1 | throw "invalid precompile address"
          unless ds.length == 2 do throw "a calldata slice needs an offset and length"
          pure (s!"ClosedSlice({call.1})", Flow.closed (.slice pc) ds)
        else if count == closedCount then
          let some pc := Precompile.ofAddr call.1 | throw "invalid precompile address"
          unless 32 * ds.length < 65536 do throw "precompile input length exceeds PUSH2"
          pure (s!"Closed({call.1})", Flow.closed (.words pc) ds)
        else if count == askCount then
          let some x := askOf call.1 call.2 ds | throw "invalid call operands"
          pure x
        else if count == createCount then
          let some x := createOf call.1 call.2 ds | throw "invalid creation operands"
          pure x
        else if count == lookCount then
          let some x := lookOf call.1 ds | throw "invalid question operands"
          pure x
        else if count == blobCount then
          let [k] := ds | throw "BLOBHASH takes an index"
          pure ("BlobHash",Flow.read (.blobhash k))
        else if count == replySizeCount && ds.isEmpty then pure ("ReturnDataSize",Flow.read .retSize)
        else if count == replyWordCount then
          let [off] := ds | throw "a word of a reply takes an offset"
          pure ("ReplyWord",Flow.reply off)
        else if count ≤ ds.length && ds.length - count ≤ 4 then
          pure (if count == 1 then "Log" else s!"LogWords({count})",
            fun _ => .log (ds.take count) (ds.drop count))
        else throw "invalid LOG arity"
      | _, _ => throw "invalid Tx effect operands"
    let j ← effect name args
    let (r,p) ← graph stays done (ctx.put (i+1) i j) rest
    return (r,f j p)
  | .req rev c data [] rest => do
    let x ← scalar ctx (if rev then c.word else c.nword)
    unless data.isEmpty || data == Surface.panicPayload 0x11 do throw "unsupported Tx payload"
    discard <| effect (if data.isEmpty then "Check" else "Panic") [x]
    let (r,p) ← graph stays done ctx rest
    return (r,.require x data p)
  | .call f xs ks slot rest => do
    graph stays done (← callWords ctx f xs ks slot) rest
  | .ret vals => do done ctx (← wordValues ctx vals)
  | _ => throw "unsupported ordered Ap operation"

/-- Whether a call of unknown code is made. -/
private partial def asks : Ap → Bool
  | .word _ (.effect .log (.num n :: .num kind :: _)) rest => n == askCount || n == bytesCount && 2 ≤ kind || asks rest
  | .word _ _ rest | .req _ _ _ _ rest | .call _ _ _ _ rest => asks rest
  | _ => false

private def Arms.fails : Arms → Bool
  | .abort _ => true
  -- One that asks another contract first is a method that ends so.
  | .reverts _ body => !asks body
  | _ => false

-- Another choice, as a dispatcher makes. One with an error on a side is
-- where a method starts that checks something.
private def Arms.chooses : Arms → Bool
  | .sel _ yes no => !(yes.fails || no.fails)
  | _ => false

/-- The word that `p` begins by comparing with a number. -/
private def compared (nodes : Array Kernel.Node) : Flow → Option Nat
  | .choose x .. => match nodes[x]? with
    | some (.op .eq [k,c]) | some (.op .lt [k,c]) => match nodes[c]? with
      | some (.num _) => some k
      | _ => none
    | _ => none
  | _ => none

/-- An arm in which the ends at a join, `.next []`, name the words `js` that
    the join binds. -/
private def Flow.landing (js : List Nat) : Flow → Flow
  | .next [] ys => (ys.zip js).foldr (fun (y,j) p => .alias y j p) .pass
  | .read q j p => .read q j (p.landing js)
  | .write t x y p => .write t x y (p.landing js)
  | .log d ts p => .log d ts (p.landing js)
  | .branch i a b p => .branch i a b (p.landing js)
  | .require i d p => .require i d (p.landing js)
  | .choose i a b => .choose i (a.landing js) (b.landing js)
  | .arg i j p => .arg i j (p.landing js)
  | .closed pc xs j p => .closed pc xs j (p.landing js)
  | .ask q x j p => .ask q x j (p.landing js)
  | .look q j p => .look q j (p.landing js)
  | .code a o ids p => .code a o ids (p.landing js)
  | .create a s x j p => .create a s x j (p.landing js)
  | .reply o j p => .reply o j (p.landing js)
  | .loop h body rest => .loop h body (rest.landing js)
  | .built b i s l o p => .built b i s l o (p.landing js)
  | p => p

/-- As `DAG.handings`, up to where the list can be needed no more. -/
private def Arms.handings : Arms → List Use
  | .program _ a => a.handings
  | .bytes shape p | .reverts shape p => DAG.handings p ++ handing shape
  | .leaf p | .deploy p | .relay _ p | .destroy p | .abort p | .next _ p | .append _ p | .quit _ p | .pass p => DAG.handings p
  | .sel p a b => DAG.handings p ++ a.handings ++ b.handings
  -- The list of a `grow` is its own, and a join closes the one that is open.
  | .loop p _ a b | .more p _ _ _ a b => DAG.handings p ++ a.handings ++ b.handings
  | .upon p slot _ a b => DAG.handings p ++ (a.handings ++ b.handings).filter (·.kind != onKind slot)
  | .packed p .. | .grow p .. | .join p .. => DAG.handings p

/-- Whether an element of a table is read or written on some way. -/
private def Arms.indexes (k : Nat) : Arms → Bool
  | .program _ a => a.indexes k
  | .leaf p | .deploy p | .relay _ p | .destroy p | .abort p | .next _ p | .append _ p | .quit _ p | .pass p | .bytes _ p | .reverts _ p => DAG.indexes k p
  | .sel p a b | .loop p _ a b | .more p _ _ _ a b => DAG.indexes k p || a.indexes k || b.indexes k
  -- Like handings, indexes must respect the lifetime of a region.
  -- A fresh top-level table reuses kind 3. Only the initializer can
  -- still refer to its predecessor.
  | .packed p .. | .grow p .. => DAG.indexes k p
  | .upon p slot _ a b => DAG.indexes k p || (k != onKind slot && (a.indexes k || b.indexes k))
  | .join p _ _ a b c => DAG.indexes k p || a.indexes k || b.indexes k || c.indexes k

/-- Whether list `k`, or the table that is one, is needed on some way. -/
private def Arms.needs (arms : Arms) (k : Nat) : Bool := arms.handings.any (·.kind == k) || arms.indexes k

/-- The lists that a way through hands over, on the one with the most of them:
    each once, where it is last. -/
private def Arms.order : Arms → List Nat
  | .sel p a b =>
    let (a,b) := (a.order,b.order)
    once (DAG.handings p) (if a.length < b.length then b else a)
  | arms => once arms.handings []
where
  once (hs : List Use) (after : List Nat) : List Nat :=
    hs.foldr (fun u ks => if ks.contains u.kind then ks else u.kind::ks) after

/-- For each loop that writes two lists, in order, whether the second of them
    lies on the first. -/
def Arms.swaps : Arms → List Bool
  | .program _ a => a.swaps
  | .sel _ a b | .loop _ _ a b | .upon _ _ _ a b | .more _ _ _ _ a b => a.swaps ++ b.swaps
  | .join _ _ _ a b c => a.swaps ++ b.swaps ++ c.swaps
  | .packed _ _ _ a b => a.swaps ++ b.swaps
  | .grow _ _ lists body rest => (if lists == 2 then [rest.order.head? == some 6] else []) ++ body.swaps ++ rest.swaps
  | _ => []

/-- Whether each turn adds one word to the list and one that leaves adds none.
    Where the list ends then follows from the index. -/
private def Arms.steady : Arms → Bool
  | .next l _ => l == [(false,1)]
  | .quit l _ => l == [(false,0)]
  | .sel _ a b => a.steady && b.steady
  | .loop _ _ _ p | .upon _ _ _ _ p => p.steady
  | .more .. => false
  | _ => true

/-- Whether a turn leaves its loop for what follows it. A loop in the turn has
    turns of its own. -/
private def Arms.quits : Arms → Bool
  | .quit .. => true
  | .sel _ a b => a.quits || b.quits
  | .loop _ _ _ p | .upon _ _ _ _ p | .more _ _ _ _ _ p | .packed _ _ _ _ p | .grow _ _ _ _ p | .join _ _ _ _ _ p => p.quits
  | _ => false

/-- What the ends of these turns do with list `k` of their loop. -/
private def Arms.adds (k : Nat) : Arms → List (Bool × Nat)
  | .next ls _ | .quit ls _ => ls[k]?.toList
  | .sel _ a b => a.adds k ++ b.adds k
  | .loop _ _ _ p | .upon _ _ _ _ p | .more _ _ _ _ _ p => p.adds k
  | _ => []

/-- Whether the loop of these turns carries where its list ends, as one with
    two lists does for both. -/
def Arms.carries (turn : Arms) : Bool := !(turn.handings.isEmpty && turn.steady)

private def openly : String := "while a loop writes a list or a table, and until that is handed over or indexed for the last time, a method can " ++
  "read, write storage, check, choose, loop, hash, log, call and end. No two of its paths meet"

/-- A flow as steps of an open region, with what takes the bytes at the end and
    what follows that, if the flow comes to it. Where each turn adds one word,
    that is the last of those the turn ends with, and `last` the end after it. -/
private def Flow.steps (asides : Array (Grow → Grow)) (last : Option Nat) : Flow → Except String (Grow × Option (Nat × Lead × Out × Flow))
  | .write t x y p => return (← p.steps asides last).map (.write t x y) id
  | .read q j p => return (← p.steps asides last).map (.read q j) id
  | .look q j p => return (← p.steps asides last).map (.look q j) id
  | .reply off j p => return (← p.steps asides last).map (.said off j) id
  | .require i d p => return (← p.steps asides last).map (.require i d) id
  | .choose i a b => do
    let (a,x) ← a.steps asides last
    let (b,y) ← b.steps asides last
    return (.fork i a b,x <|> y)
  | .next js ys => match last with
    | none => return (.next js ys,none)
    | some last => if ys.length == js.length then return (.leave js ys,none) else match ys.getLast? with
      | some x => return (.put x last (.next js ys.dropLast),none)
      | none => throw "a turn adds no word"
  | .built b _ g l o p => return (g,some (b,l,o,p))
  | .relay ok => return (.relay ok,none)
  | .pass => return (.done 0,none)
  | .arg k w p => do
    let some steps := if w == W then asides[k]? else none | throw openly
    return (← p.steps asides last).map steps id
  | _ => throw openly

/-- The most bytes that the way through a turn adds, after `n`. A loop in it
    counts as one of 2^64 turns. -/
private def Grow.adds (n : Nat) : Grow → Nat
  | .put _ _ p | .part _ _ _ _ p => p.adds (n+32)
  | .bytes _ _ _ _ p | .reply _ _ _ _ p => p.adds (n+(2^160+32))
  | .raw _ _ _ p => p.adds (n+2^160)
  | .write _ _ _ p | .under _ _ p => p.adds n
  | .clear _ p => p.adds 0
  | .fork _ a b => max (a.adds n) (b.adds n)
  | .loop _ _ pace _ p => p.adds (n + (2^64+1) * pace.room)
  | .read _ _ p | .look _ _ p | .said _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .require _ _ p | .built _ _ _ _ _ _ p | .take _ _ _ p => p.adds n
  | .next .. | .leave .. | .done _ | .relay _ => n

/-- The code of a `Panic` that `p` reverts with. -/
private def Arms.panics : Arms → Option Nat
  | .abort (.ret [.w (.num 0x4e487b71),.w (.num n)]) => if n < 256 then some n else none
  | _ => none

/-- What a turn has of the loop around: the words it carries, the next index
    and, where turns write a list, whether the first of those words is where
    the list ends. Where turns that write none can leave, the first word says
    whether one did, and `quits` are the nodes of zero and one. `beside` is
    where an open list ends that the turns leave alone, and `kind` that of the
    list on top. -/
private structure Around where
  js : List Nat
  up : Nat
  carries : Option Bool := none
  quits : Option (Nat × Nat) := none
  beside : Option Nat := none
  kind : Option Nat := none

/-- A list that is open and that the turns leave alone is as they found it. -/
private partial def Around.finish (t : Around) (rest : Emit (Nat × Flow)) : Emit (Nat × Flow) := do
  if let some r := (← get).list then
    unless t.kind == some r.kind do
      -- A table local to this turn may still be on top because the
      -- last read of a branch kept it live. No table escapes a back
      -- edge. Close each local one before testing the parent cursor.
      if r.size.isSome && !(← get).under.isEmpty then return ← unused (t.finish rest)
      throw "a list that a loop in a turn writes is handed over for the last time before the turn ends and before an `if` where a side goes on"
  if let some stop := t.beside then
    unless (← get).list.any (·.stop == stop) do
      throw "a turn that does not write a list hands it over with nothing behind it"
  rest

/-- Bring the lists to what a turn leaves, new words behind what each was or
    alone. Gives the words of the loop with the new ends before them. -/
private def left (lists : List (Bool × Nat)) (ys : List Nat) : Emit (List Nat × (Grow → Grow)) := do
  let some r := (← get).list | throw "a turn has no list to add to"
  let n := ys.length - lists.foldl (fun n l => n + l.2) 0
  let top (anew : Bool) (xs : List Nat) : Emit (Nat × (Grow → Grow)) := do
    let r' := if anew then {r with stop := r.ground, put := []} else r
    let (r',steps) ← r'.extend (xs.map fun x => [0,x])
    return (r'.stop,if anew then fun p => .clear r.ground (steps p) else steps)
  match (← get).low,lists with
  | _,[l] =>
    let (stop,steps) ← top l.1 (ys.drop n)
    return (stop :: ys.take n,steps)
  | some low,[a,b] =>
    let (xs,zs) := (ys.drop n).splitAt a.2
    let (mine,other,xs,zs) := if r.kind == 3 then (a,b,xs,zs) else (b,a,zs,xs)
    if other.1 then throw under
    let (stop,steps) ← top mine.1 xs
    let mut end_ := low.stop
    let mut below : Grow → Grow := id
    for z in zs do
      let before := below
      let now ← further end_ 32
      discard <| effect "Put" [end_,z]
      below := fun p => before (.under z now p)
      end_ := now
    return (stop :: end_ :: ys.take n,fun p => steps (below p))
  | _,_ => throw "a turn has other lists than its loop"
where
  under := "of two lists that a loop writes the one that is handed over last lies under the other. A turn only adds words to it: it neither " ++
    "starts it again nor hands it over"

/-- A loop while a list lies open. `before` are steps that come first. From the
    words that the loop carries `on` says which are the source's, what a turn
    has and where the list is in one. -/
private def within (before : Grow → Grow) (on : List Nat → List Nat × Around × Listing) (ctx : Trie Nat) (slot : Nat)
    (inits : List Nat) (n : Nat) (body : Around → Trie Nat → Emit (Nat × Flow)) (rest : Trie Nat → Emit (Nat × Flow)) (fixed : Option Listing := none) : Emit (Nat × Flow) := do
  let start ← node (.num 0)
  let i ← effect "Carry" [start]
  let up ← node (.op .add [i,← node (.num 1)])
  let js ← inits.mapM fun x => effect "Carry" [x]
  let head ← effect "Head" (i::js)
  let test ← node (.op .lt [i,n])
  -- Fixed children need the same exit fact as the outer zero fill.
  if fixed.isSome then discard <| node (.op .iszero [test])
  let (own,around,there,last) ← match fixed with
    | none => do
      let (own,around,there) := on js
      pure (own,around,there,none)
    | some r => do
      let at_ ← node (.op .add [← node (.op .shl [← node (.num 5),i]),r.ground])
      pure (js,({js, up := 0, carries := some false, kind := some r.kind} : Around),
        {r with stop := at_, size := some i},some (← node (.op .add [at_,← node (.num 32)])))
  let ctx := ((i::own).foldl (fun (t : Trie Nat × Nat) j => (t.1.put (t.2+1) t.2 j,t.2+1)) (ctx,slot)).1
  let {low,under, ..} ← get
  let back : Emit Unit := modify ({· with last := some head, list := some there, low, under})
  back
  let (a,y) ← body {around with up} ctx
  let (turns,_) ← y.steps (← get).asides last
  back
  let (b,k) ← rest ctx
  modify fun g => {g with last := some head}
  let id ← effect "Select" [test,a,b]
  let room := if around.beside.isSome then 0 else turns.adds 0
  let pace := last.elim (.bytes room) Pace.words
  return (id,(← aside fun p => before (.loop {i, start, test, up, count := n, js, xs := inits} there.stop pace turns p)) k)

/-- A loop with a list of its own on the one that is open, which starts `room`
    words after the end of that. -/
private def upon (table : Bool) (room : Nat) (ctx : Trie Nat) (slot : Nat) (inits : List Nat) (n : Nat) (body : Around → Trie Nat → Emit (Nat × Flow))
    (rest : Trie Nat → Emit (Nat × Flow)) : Emit (Nat × Flow) := do
  let g ← get
  let some r := g.list | throw "a list lies on no other"
  let start ← if room == 0 then pure r.stop else further r.stop (32*room)
  modify ({· with under := (r,g.low) :: g.under, low := none})
  let own : Listing := {base := 0, ground := start, stop := start, kind := onKind slot, over := some (r.stop,room)}
  let (id,p) ← within id (fun js => (js.drop 1,{js, up := 0, carries := some true, kind := some own.kind},{own with stop := js.headD 0}))
    ctx slot (if table then inits else start::inits) n body rest (if table then some own else none)
  let (steps,end_) ← p.steps (← get).asides none
  let (front,o,next) ← match end_ with
    -- A close carries the base of the table, not a handover index.
    | some (_,_,.close,next) => pure ({},.close,next)
    | some (which,_,o,next) => pure ((← get).fronts.getD which {},o,next)
    | none =>
      -- A terminal take of several lists ends the frame inside the loop's
      -- continuation. There is no separate handover of the top list.
      if steps.goes then throw "a loop writes a list that nothing takes after it"
      pure ({},.ret,.pass)
  let outer ← if !o.ends && r.size.isSome && (← get).list.isSome && (next matches .pass) then
      pure (.built r.base r.ground (.done 0) {} .close next)
    else pure next
  return (id,(← aside (.built start room none steps front o)) outer)

/-- An end of the frame with a few words, in a region of its own. -/
private def leaving (r : Listing) (who : String) (o : Out) (lead : Lead) : Emit (Nat × Flow) := do
  let b ← over r lead []
  let id ← b.line who
  b.then_ o (pure (id,.pass))

private def putFixed (start : Nat) (widths values : List Nat) : Emit (Nat × (Grow → Grow)) := do
  unless widths.length == values.length do throw "a byte loop needs a value per piece"
  puts start ((widths.zip values).map fun (n,x) => [if n == 32 then 0 else 32+n,x])

private partial def finishWords (xs : List Nat) : Emit (Nat × Flow) := do
  if let some r := (← get).list then
    if r.size.isSome then return ← unused (finishWords xs)
    return ← leaving r "Return" .ret ⟨none,xs⟩
  let id ← effect "Return" xs
  return (id,.finish xs)

/-- Only the incoming arithmetic dominates a sibling branch or a loop
    exit. Keep the emitted nodes and procedure sites, but restore the
    incoming value numbers before lowering the next path. -/
private def onPath (emit : Emit (Nat × Flow)) : Emit (Nat × Flow) := do
  let words := (← get).words
  let result ← emit
  modify ({· with words})
  return result

-- `turn` is there inside a loop. A turn's arms end at the back edge, so none
-- of them is a method. Nor is one that ends at a join, `inner`. With `apart` an
-- open list of that kind is not closed here: a turn goes on with it, or another
-- arm does.
private def lowerArms (turn : Option Around) (inner : Bool) (apart : Nat → Bool) (env : Trie Nat) : Arms → Emit (Nat × Flow)
  | .program .. => throw "a procedure table belongs at the entry"
  | .leaf body => graph apart (fun _ xs => finishWords xs) env body
  | .deploy body => graph apart (fun _ xs => do
      let id ← effect "Deploy" xs
      return (id,.deploy xs)) env body
  | .relay ok body => graph apart (fun _ _ => do
      let id ← effect (if ok then "Relay" else "Bubble") []
      return (id,.relay ok)) env body
  | .abort body => graph apart (fun _ xs => do
      let sel::args := xs | throw "an error has a selector"
      if let some r := (← get).list then return ← leaving r "Revert" .revert ⟨some sel,args⟩
      let id ← effect "Revert" xs
      return (id,.revert (.typed sel args))) env body
  | .destroy body => graph apart (fun _ xs => do
      let [to] := xs | throw "SELFDESTRUCT takes an address"
      let id ← effect "SelfDestruct" [to]
      return (id,.destroys to)) env body
  | .append widths body => graph apart (fun _ ys => do
      let some t := turn | throw "a byte append ends outside a loop"
      t.finish do
        let some r := (← get).list | throw "a turn has no buffer"
        let (own,xs) := ys.splitAt (ys.length - widths.length)
        let (stop,steps) ← putFixed r.stop widths xs
        let ys := stop::own
        unless ys.length == t.js.length do throw "a byte loop changes its state shape"
        let up ← effect "Carry" [t.up]
        let zs ← ys.mapM fun y => effect "Carry" [y]
        let id ← effect "Next" (up::zs)
        return (id,(← aside steps) (.next t.js ys))) env body
  | .next list body => graph apart (fun _ ys => do
      let some t := turn | throw "a turn ends outside a loop"
      t.finish do
        let mut all := ys
        let mut ys := ys
        let mut on := id
        match t.carries,list,(← get).list with
          | none,_,_ => pure ()
          | some true,_::_,_ =>
            let (zs,steps) ← left list ys
            on ← aside steps
            (all,ys) := (zs,zs)
          | some false,_,some r =>
            let some x := ys.getLast? | throw "a turn adds no word"
            discard <| effect "Put" [r.stop,x]
            ys := ys.dropLast
          | _,_,_ => throw "a turn has no list to add to"
        if let some (stays,_) := t.quits then all := stays::all
        unless (if t.quits.isSome then all else ys).length == t.js.length do throw "a turn ends with other words than it starts from"
        -- Named again, so that the layout can hold old and new at once. The
        -- word that says whether the turn leaves has a line, which nothing reads:
        -- the code goes to another place for it.
        let up ← effect "Carry" [t.up]
        if let some (stays,_) := t.quits then discard <| effect "Carry" [stays]
        let zs ← ys.mapM fun y => effect "Carry" [y]
        let id ← effect "Next" (up::zs)
        return (id,on (.next t.js all))) env body
  | .quit list body => graph apart (fun _ ys => do
      let some t := turn | throw "a turn leaves outside a loop"
      let ⟨js,_,carries,quits,beside,_⟩ := t
      t.finish do
        if beside.isSome then
          unless ys.length == js.length do throw "a loop is left with other words than it carries"
          let id ← effect "Quit" (← ys.mapM fun y => effect "Carry" [y])
          return (id,(← aside fun _ => .leave js ys) .pass)
        if let some (_,out) := quits then
          unless ys.length + 1 == js.length do throw "a loop is left with other words than it carries"
          -- As many lines as `next` has. The first two are read by nothing.
          for _ in [0:2] do discard <| effect "Carry" [out]
          let id ← effect "Quit" (← ys.mapM fun y => effect "Carry" [y])
          return (id,.next js (out::ys))
        let some carries := carries | throw "a turn leaves a loop that has no way out"
        let (ys,steps) ← if carries then left list ys else pure (ys,id)
        unless ys.length == js.length do throw "a loop is left with other words than it carries"
        let zs ← ys.mapM fun y => effect "Carry" [y]
        let id ← effect "Quit" zs
        if carries then return (id,(← aside fun _ => steps (.leave js ys)) .pass)
        return (id,.next js ys)) env body
  | .loop pre slot body rest => graph (fun k => apart k || body.needs k || rest.needs k) (fun ctx xs => do
      let some n := xs.getLast? | throw "a loop has a count"
      let inits := xs.dropLast
      if let some r := (← get).list then
        return ← within id (fun js => (js,{js, up := 0, beside := some r.stop, kind := some r.kind},r)) ctx slot inits n
          (fun t ctx => onPath (lowerArms (some t) inner (fun _ => true) ctx body)) fun ctx => do
            let after := lowerArms turn inner apart ctx rest
            if r.size.isNone || body.handings.any (·.kind == r.kind) || apart r.kind || rest.needs r.kind then after else unused after
      let start ← appendLine (.num 0) (← liftM (exportKernelNode (.num 0)))
      let i ← effect "Carry" [start]
      -- The next index comes before the words it must not depend on.
      let one ← node (.num 1)
      let up ← node (.op .add [i,one])
      let quits := body.quits
      let gone ← if quits then pure [← effect "Carry" [start]] else pure []
      let js ← inits.mapM fun x => effect "Carry" [x]
      let head ← effect "Head" (i::js)
      let test ← node (.op .lt [i,n])
      let ctx := ((i::js).foldl (fun (t : Trie Nat × Nat) j => (t.1.put (t.2+1) t.2 j,t.2+1)) (ctx,slot)).1
      let (a,y) ← onPath (lowerArms (some {js := gone ++ js, up, quits := if quits then some (start,one) else none}) inner closes ctx body)
      modify fun g => {g with last := some head}
      let (b,k) ← lowerArms turn inner closes ctx rest
      modify fun g => {g with last := some head}
      let id ← effect "Select" [test,a,b]
      return (id,.loop ⟨i,start,test,up,n,gone ++ js,gone.map (fun _ => start) ++ inits,quits⟩ y k)) env pre
  | .more pre slot kind words body rest => graph (fun k => apart k || k == kind) (fun ctx xs => do
      let some n := xs.getLast? | throw "a loop has a count"
      let inits := xs.dropLast
      let some r := (← get).list | throw "a loop adds to a list that is no longer open"
      unless r.kind == kind do throw left.under
      let (own,xs) := inits.splitAt (inits.length - words)
      let (r,steps) ← r.extend (xs.map fun x => [0,x])
      within steps (fun js => (js.drop 1,{js, up := 0, carries := some true, kind},{r with stop := js.headD 0, put := []}))
        ctx slot (r.stop::own) n (fun t ctx => onPath (lowerArms (some t) inner (fun _ => true) ctx body))
        fun ctx => lowerArms turn inner apart ctx rest) env pre
  | .upon pre slot table body rest => graph (fun k => apart k || k != onKind slot && (body.needs k || rest.needs k)) (fun ctx xs => do
      let some n := xs.getLast? | throw "a loop has a count"
      let some parent := (← get).list | throw "a list lies on no other"
      let room := (body.handings ++ rest.handings).foldl (fun n u =>
        if u.kind == onKind slot then max n u.before else if u.kind == parent.kind then max n u.after else n) 0
      upon table room ctx slot xs.dropLast n (fun t ctx => onPath (lowerArms (some t) inner (fun _ => true) ctx body))
        fun ctx => lowerArms turn inner (fun k => k != onKind slot && apart k) ctx rest) env pre
  | .bytes shape body => graph (fun k => apart k || (handing shape).any (·.kind == k)) (fun _ xs => do
      let b ← built apart shape xs
      let id ← b.line "Return"
      b.then_ .ret (pure (id,.pass))) env body
  | .reverts shape body => graph (fun k => apart k || (handing shape).any (·.kind == k)) (fun _ xs => do
      let b ← built apart shape xs
      let id ← b.line "Revert"
      b.then_ .revert (pure (id,.pass))) env body
  | .packed pre slot widths body rest => graph apart (fun ctx xs => do
      if (← get).list.isSome then throw openly
      let some n := xs.getLast? | throw "a byte loop has a count"
      let (own,head) := xs.dropLast.splitAt (xs.length - 1 - widths.length)
      let (base,ground) ← openAt 0
      let (stop,steps) ← putFixed ground widths head
      let (id,f) ← within steps (fun js =>
          (js.drop 1,{js, up := 0, carries := some true, kind := some 3},{base, ground, stop := js.headD 0}))
        ctx slot (stop::own) n (fun t ctx => onPath (lowerArms (some t) inner (fun _ => true) ctx body))
        fun ctx => lowerArms turn inner closes ctx rest
      let (g,some (_,l,o,next)) ← f.steps (← get).asides none | throw "a byte loop must hand its buffer over"
      if (← get).list.isSome then closed base
      return (id,.built base ground g l o next)) env pre
  | .grow pre slot lists body rest => graph apart (fun ctx xs => do
      if (← get).list.isSome then throw openly
      let some n := xs.getLast? | throw "a loop has a count"
      let inits := xs.dropLast
      -- What follows may have no use for the list, if the turns have.
      let (inside,after) := (body.handings,rest.handings)
      let two := lists == 2
      let table := body.indexes 3 || rest.indexes 3
      if table && body.carries then throw "a turn that makes a table adds one element to it and does not hand it over"
      unless table || (if two then [3,6] else [3]).all fun k => (inside ++ after).any (·.kind == k) do throw "a loop writes a list that nothing takes"
      let below (k : Nat) := (inside ++ after).foldl (fun n h => if h.kind == k then max n (32*h.before) else n) 0
      -- Of two lists the one that is handed over last lies under the other.
      let (kind,under) ← if !two then pure (3,3) else match rest.order with
        | [a,b] => pure (a,b)
        | _ => throw "each of two lists that a loop writes is handed over after the loop"
      if two && inside.any (·.kind == under) then throw left.under
      let carries := two || body.carries
      let (base,ground) ← openAt (below under)
      -- The upper list starts behind all that the lower one can become.
      let each := 32 * (body.adds (if under == 3 then 0 else 1)).foldl (fun n l => max n l.2) 0
      let room := below kind / 32
      let roof ← if two then node (.op .add [ground,← node (.op .mul [← node (.num each),n])]) else pure ground
      let start_ ← if two && room != 0 then further roof (32*room) else pure roof
      let start ← node (.num 0)
      let i ← effect "Carry" [start]
      let up ← node (.op .add [i,← node (.num 1)])
      -- The places too: the end of a turn is where no carried word is read.
      let (at_,last) ← if carries then pure (0,0) else do
        let far ← node (.op .shl [← node (.num 5),i])
        let at_ ← node (.op .add [far,ground])
        pure (at_,← node (.op .add [at_,← node (.num 32)]))
      let inits := if two then start_::ground::inits else if carries then ground::inits else inits
      let js ← inits.mapM fun x => effect "Carry" [x]
      let head ← effect "Head" (i::js)
      let test ← node (.op .lt [i,n])
      -- A fixed table keeps the exit test for later index bounds. It is
      -- evidence in the graph and has no consumer in the emitted code.
      if table then discard <| node (.op .iszero [test])
      let (at_,own) := if carries then (js.headD 0,js.drop lists) else (at_,js)
      let ctx := ((i::own).foldl (fun (t : Trie Nat × Nat) j => (t.1.put (t.2+1) t.2 j,t.2+1)) (ctx,slot)).1
      let there : Emission → Emission := if two then
          ({· with list := some ⟨base,start_,at_,[],kind,some (roof,room),none⟩, low := some ⟨base,ground,js.getD 1 0,[],under,none,none⟩})
        else ({· with list := some {base, ground, stop := at_, size := if carries then none else some i}})
      modify there
      let (a,y) ← onPath (lowerArms (some {js, up, carries, kind := some kind}) inner (fun _ => true) ctx body)
      modify fun g => there {g with last := some head}
      let open_ := !table && after.isEmpty
      let (b,k) ← if table && !rest.needs 3 then unused (lowerArms turn inner closes ctx rest)
        else lowerArms turn inner (fun _ => open_) ctx rest
      -- A terminal take may consume the whole stack without a separate
      -- handover for each frame. No frame survives into the next method.
      if open_ || (← get).list.isSome then closed base
      modify fun g => {g with last := some head, low := none, under := []}
      let id ← effect "Select" [test,a,b]
      let asides := (← get).asides
      let (turns,_) ← y.steps asides (if carries then none else some last)
      let (g,end_) ← k.steps asides none
      let (which,l,o,next) := end_.getD (0,{},.ret,.pass)
      let pace := if carries then .bytes (turns.adds 0) else .words last
      if two then
        let (g',end_) ← next.steps asides none
        let (_,l,o',next) := end_.getD (0,{},.ret,.pass)
        let both := .built start_ room (some ⟨roof,each,n⟩) (.loop {i, start, test, up, count := n, js, xs := inits} at_ pace turns g)
          ((← get).fronts.getD which {}) o g'
        return (id,.built base ground both l o' next)
      return (id,.built base ground (.loop {i, start, test, up, count := n, js, xs := inits} at_ pace turns g) l o next)) env pre
  | .pass body => graph apart (fun _ ys => do
      if (← get).list.isSome then throw openly
      let id ← effect "Pass" ys
      return (id,.next [] ys)) env body
  | .join pre slot count yes no rest => graph apart (fun ctx xs => do
      let [x] := xs | throw "expected the test of an `if`"
      if (← get).list.isSome then throw openly
      let prev := (← get).last
      let (a,y) ← onPath (lowerArms none true closes ctx yes)
      modify fun g => {g with last := prev}
      let (b,n) ← onPath (lowerArms none true closes ctx no)
      modify fun g => {g with last := prev}
      discard <| effect "Join" [x,a,b]
      let js ← (List.range count).mapM fun _ => effect "Joined" []
      let ctx := (js.foldl (fun (t : Trie Nat × Nat) j => (t.1.put (t.2+1) t.2 j,t.2+1)) (ctx,slot)).1
      let (r,p) ← lowerArms turn inner closes ctx rest
      return (r,.branch x (y.landing js) (n.landing js) p)) env pre
  | .sel preludeAp yes no => graph (fun k => apart k || yes.needs k || no.needs k) (fun ctx xs => do
      let [x] := xs | throw "expected a selector predicate"
      if let some r := (← get).list then
        -- A panic while a list grows, or before it is handed over, is a check.
        if let some n := no.panics then
          discard <| effect s!"Panic({n})" [x]
          let (r,p) ← lowerArms turn inner apart ctx yes
          return (r,.require x (Surface.panicPayload n) p)
        -- One arm hands the list over for the last time. The other is a way out
        -- and stands first: what follows the hand-over ends with the choice.
        let prev := (← get).last
        let uses (arms : Arms) := if r.size.isSome then (arms.needs r.kind).toNat else arms.order.length
        let (a,b) := (uses yes,uses no)
        let first := a != 0 && b ≤ a
        let {low,under, ..} ← get
        let back : Emit Unit := modify ({· with last := prev, list := some r, low, under})
        let y := onPath (lowerArms turn inner (fun k => apart k || !first) ctx yes)
        let n := onPath (lowerArms turn inner (fun k => apart k || first) ctx no)
        let (y,n) ← if !apart r.kind && first then do let n ← n; back; pure (← y,n)
          else do let y ← y; back; pure (y,← n)
        modify ({· with last := prev, list := if apart r.kind then some r else none, low := if apart r.kind then low else none})
        let id ← effect "Select" [x,y.1,n.1]
        return (id,.choose x y.2 n.2)
      let prev := (← get).last
      let (a,y) ← onPath (lowerArms turn inner closes ctx yes)
      modify fun g => {g with last := prev}
      let (b,n) ← onPath (lowerArms turn inner closes ctx no)
      modify fun g => {g with last := prev}
      let id ← effect "Select" [x,a,b]
      -- An error is a way out of the arm it is in, and no arm of its own.
      if turn.isSome || inner || yes.fails || no.fails then return (id,.choose x y n)
      -- A table that splits its selectors goes on with the same word on both
      -- sides. Each is more of the table and no method.
      let nodes := (← get).nodes
      let on (p : Flow) := (compared nodes p).any fun k => (compared nodes (.choose x y n)).any (alike nodes 8 k)
      if on y && on n then return (id,.choose x y n)
      return (id,.choose x (.method y) (if no.chooses then n else .method n))) env preludeAp

where closes : Nat → Bool := fun _ => false

/-- A burst of final reads can feed the *next* buffer. Their uses are
    not visible when the first one closes. Count the words live across
    each such boundary before assigning addresses in the second pass. -/
private def Emission.bases (g : Emission) : List Nat := Id.run do
  let mut last := Array.replicate g.nodes.size 0
  for j in [:g.nodes.size] do
    for i in references g.nodes g.lines j do
      if i < j then last := last.setIfInBounds i j
  let mut out := #[]
  for (start,stop,base) in g.needs do
    let mut count := 0
    for i in [start:stop] do
      if last[i]! ≥ stop && g.lines[i]!.startsWith "effect Peek " then count := count+1
    out := out.push (if count > 16 then max base (32*count) else base)
  return out.toList

def lowerBodies (procedures : Array WordProcedure) (body : Arms) (arity := 0) :
    Except String (Entry × Tarn.Graph × Array WordSite) := do
  let inputs := List.range arity
  let state : Emission := {procedures, nodes := inputs.toArray.map Kernel.Node.wvar,
                           lines := inputs.toArray.map fun i => s!"WV {i}"}
  let emit := lowerArms none false (fun _ => false) (index inputs) body
  let first ← emit.run state
  -- Once more where a hash would write over a buffer.
  let ((out,p),g) ← if first.2.needs.isEmpty then pure first else
    emit.run {state with least := first.2.bases}
  -- Entry is also the input to a standalone proof replay. Keep the
  -- parameter references there, past the terminal effect, in site order.
  let mut nodes := g.nodes
  let mut lines := g.lines
  for site in g.sites do
    if let some j := site.parameter? then
      let mark := Tidying.parameterMark j
      nodes := nodes.push mark
      lines := lines.push (← exportKernelNode mark)
  return (⟨nodes.toList,p⟩,⟨P, [], lines.toList, [out], []⟩,g.sites)

def lowerProgram (body : Arms) (arity := 0) : Except String (Entry × Tarn.Graph × Array WordSite) := do
  match body with
  | .program defs entry => lowerBodies (← wordProcedures defs) entry arity
  | entry => lowerBodies #[] entry arity

def lowerMany (body : Arms) : Except String (Entry × Tarn.Graph) := do
  let (a,g,_) ← lowerProgram body
  return (a,g)

/-- The aliases in a forwarded flow, and for each write in the order of
    the graph whether it is covered. `l` is what `prune` goes by. -/
private def edits (c : Kernel.Ctx) (n : Nat) (l : Bool) : Flow → Array (Nat × Nat) × Array Bool
  | .alias y j p => let (a,w) := edits c n l p; (#[(j,y)] ++ a,w)
  | .write t x _ p => let gone := covered c n t x l p
    let (a,w) := edits c n (l || !gone) p; (a,#[gone] ++ w)
  | .log _ _ p => edits c n true p
  | .choose _ p q | .loop _ p q => both (edits c n l p) (edits c n l q)
  | .branch _ p q r => both (both (edits c n l p) (edits c n l q)) (edits c n l r)
  | .read _ _ p | .arg _ _ p | .require _ _ p | .method p | .closed _ _ _ p | .ask _ _ _ p
  | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p => edits c n l p
  | .built _ _ _ _ o p => edits c n (l || o matches .log _) p
  | _ => (#[],#[])
where
  both (x y : Array (Nat × Nat) × Array Bool) := (x.1 ++ y.1,x.2 ++ y.2)

/-- The text for the entry that `Tidying.find` gives. What followed an
    effect that is gone follows what was before it. -/
private partial def retell (r : Tidying.Result) (g : Tarn.Graph) : Except String Tarn.Graph := do
  let old := g.nodes.toArray.map (·.splitOn " ")
  let before := r.follows old
  let move (x : String) : Except String String := do
    let some i := x.toNat?.bind fun x => r.moved.getD x none | throw s!"node {x} is gone"
    return toString i
  let tell (n : Kernel.Node) (j : Option Nat) : Except String String := do
    let some j := j | exportKernelNode n
    r.tell old before move j
  let mut out := #[]
  for n in r.entry.nodes, j in r.lines do out := out.push (← tell n j)
  return {g with nodes := out.toList, outs := ← g.outs.mapM fun x => do
    let some i := r.moved.getD x none | throw "the end is gone"
    return i}

/-- The text for the entry that `fuse` leaves. An alias is a `Carry`. A
    write that is gone leaves a number, and what followed it follows what
    was before it. The buffers start at `under` or higher. -/
private def fusedGraph (a : Entry) (g : Tarn.Graph) : Except String Tarn.Graph := do
  unless a.plain do return g
  let c := bare a.nodes
  let n := a.nodes.length
  let (aliases,writes) := edits c n false (forward c n [] a.body)
  let zero ← exportKernelNode (.num 0)
  let mut out := #[]
  let mut at_ := 0
  let mut before : Array (String × String) := #[]
  for line in g.nodes do
    let i := out.size
    let mut line := line
    if let "effect"::op::prev::xs := line.splitOn " " then
      let prev := ((before.find? (·.1 == prev)).map (·.2)).getD prev
      line := " ".intercalate ("effect"::op::prev::xs)
      if op == "SStore" || op == "TStore" then
        if writes.getD at_ false then
          before := before.push (toString i,prev)
          line := zero
        at_ := at_+1
      -- The words of a join have a value in each arm.
      if op != "Joined" then
        if let some (_,y) := aliases.find? (·.1 == i) then line := s!"effect Carry {prev} {y}"
    out := out.push line
  unless at_ == writes.size do throw "the graph has other writes than the flow"
  return {g with nodes := out.toList}

/-- Draw the graph and retain the exact entry used to produce it. On a
    large program finding a layout for its buffers dominates graph export.
    A retry with different bases needs a new drawing. -/
def drawProgram (a : Entry) (g : Tarn.Graph) (sites : Array WordSite) (under : List Nat := []) :
    Except String (Entry × Tarn.Graph × Option String × Array WordSite) := do
  match Tidying.find a (under := under) with
  | .ok r =>
    let live := sites.filterMap fun site => site.move fun i => r.moved.getD i none
    return (r.entry,← retell r g,none,live)
  | .error why =>
    unless under.isEmpty do throw s!"no room below a buffer: {why}"
    return (a.fuse,← fusedGraph a g,some s!"tidy skipped: {why}",sites)

def draw (a : Entry) (g : Tarn.Graph) (under : List Nat := []) :
    Except String (Entry × Tarn.Graph × Option String) := do
  let (entry,graph,skipped,_) ← drawProgram a g #[] under
  return (entry,graph,skipped)

def redraw (a : Entry) (g : Tarn.Graph) (under : List Nat := []) : Except String Tarn.Graph := do
  return (← draw a g under).2.1

/-- A run starts immediately after the fill or at a named effect.
    An intervening nested allocation belongs to the caller. Count it
    once in the source, regardless of its lowered instruction count. -/
structure ArrayWindow where
  skip : Nat
  anchor : Option Nat
  steps : Nat

private def Grow.windows : Grow → Nat → Option Nat → Nat → List ArrayWindow
  | p,skip,anchor,n =>
    let done := if n == 0 then [] else [ArrayWindow.mk skip anchor n]
    match p with
    | .peek 0 _ _ _ j q | .read (.data ..) j q =>
      q.windows skip (if n == 0 && skip != 0 then some j else anchor) (n+1)
    | .loop h _ (.bytes 0) _ q =>
      q.windows skip (if n == 0 && skip != 0 then some h.i else anchor) (n+1)
    | .poke 0 _ _ _ _ q =>
      if n == 0 && skip != 0 then q.windows (skip+1) none 0
      else q.windows skip anchor (n+1)
    | .built _ _ _ _ _ _ q | .take _ _ _ q | .require _ _ q =>
      done ++ q.windows (skip+n+1) none 0
    | _ => done

structure ArrayRegion where
  fill : Nat
  base : Nat
  count : Nat
  top : Nat
  rest : Grow

def ArrayRegion.lines (r : ArrayRegion) : List String :=
  (r.rest.windows 0 none 0).map fun w =>
    let suffix := w.anchor.elim "" fun j => s!" {w.skip} {j}"
    s!"PROC ARRAY {r.fill} {w.steps}{suffix}"

/-- The zero-fill index names the open buffer after tidying. Only an
    outermost fixed buffer can own the scratch above its window. -/
def Flow.arrayProcedures (g : Nodes) : Flow → List ArrayRegion
  | .built base start (.loop h top pace turn rest) _ _ p =>
    let more := p.arrayProcedures g
    if let some (.num count) := g[h.count]? then
      if count > 0 && zeroTurn g h start top pace turn then
        ⟨h.i,base,count,top,rest⟩ :: more
      else more
    else more
  | .built _ _ _ _ _ p | .require _ _ p | .read _ _ p | .alias _ _ p | .loop _ _ p =>
    p.arrayProcedures g
  | _ => []

/-- A single-entry expansion in the ordered graph. A store leaves its
    result in the open buffer. The Rust planner checks all external uses
    and groups equal bodies after renumbering their scalar inputs. -/
structure EffectSite where
  first : Nat
  last : Nat
  reads : List Nat

def EffectSite.line (s : EffectSite) : String :=
  "PROC EFFECT " ++ " ".intercalate ((s.first :: s.last :: s.reads).map toString)

/-- Follow predecessor edges, never a textual range across two arms.
    Control joins and nested allocations start a new candidate. The
    numbering here is that of the graph after tidying and zero fills. -/
def effectSites (graph : Tarn.Graph) : Array EffectSite := Id.run do
  let mut active : Std.HashMap Nat (Nat × List Nat) := {}
  let mut sites := #[]
  for line in graph.nodes, i in [:graph.nodes.length] do
    unless line.startsWith "effect " do continue
    let "effect" :: op :: prev :: args := line.splitOn " " | continue
    let some p := prev.toNat? | continue
    let some xs := args.mapM String.toNat? | continue
    let (first,words) := active.getD p (i,[])
    if op == "Peek" || op.startsWith "Data(" then
      active := active.insert i (first, xs ++ words)
    else if op == "Put" && first < i then
      sites := sites.push {first, last := i, reads := (words.reverse ++ xs).filter (· < first)}
  return sites

scoped instance : Exports Arms where
  graph body := do
    let (a,g) ← lowerMany body
    redraw a g

end Tarn.Tx.DAG
