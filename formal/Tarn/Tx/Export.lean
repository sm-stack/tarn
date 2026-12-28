/- Extend Tarn's graph exporter with ordered edges. Scalar expressions
   compile through ecomp and exportKernelNode, including Cnd.word and hash2. -/
import Tarn.Tx.Tidying
import Tarn.Surface.DoArr
import Tarn.Surface.Checked
import Tarn.Surface.Export

namespace Tarn.Tx.DAG

private structure Emission where
  nodes : Array Kernel.Node := #[]
  lines : Array String := #[]
  last : Option Nat := none
  /-- The buffer that a loop has written: its base, the node that is that
      number and the node where it ends. -/
  buffer : Option (Nat × Nat × Nat) := none
  /-- How many lines there were where the last buffer was opened. -/
  since : Nat := 0
  /-- The least base of each buffer, in order, and what each turned out to
      need: a hash computed while one is open writes below it. -/
  least : List Nat := []
  needs : Array Nat := #[]

private abbrev Emit := StateT Emission (Except String)

private def appendLine (n : Kernel.Node) (line : String) : Emit Nat := do
  let i := (← get).lines.size
  modify fun g => { g with nodes := g.nodes.push n, lines := g.lines.push line }
  return i

private def scalar (ctx : Trie Nat) (x : E) : Emit Nat := do
  let r := ecomp x ctx 0 (← get).lines.size
  unless r.ok do throw "unsupported scalar in ordered Ap"
  for n in r.nodes do discard <| appendLine n (← liftM (exportKernelNode n))
  return r.at_

private def effect (op : String) (xs : List Nat) : Emit Nat := do
  let prev := (← get).last.map toString |>.getD "-"
  let i ← appendLine (.wvar (← get).nodes.size) (String.intercalate " " (["effect", op, prev] ++ xs.map toString))
  modify fun g => {g with last := some i}
  return i

-- Each test has its own straight-line prefix. Only a leaf has a return ABI.
inductive Arms where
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
  /-- The words the next turn starts from. -/
  | next (body : Ap)
  /-- The words that such a loop is left with from inside a turn, which then
      adds none to the list. -/
  | quit (body : Ap)
  /-- Bytes returned. The body ends in what `shape` says. -/
  | bytes (shape : List Nat) (body : Ap)
  /-- Bytes that a revert has. -/
  | reverts (shape : List Nat) (body : Ap)
  /-- As `loop`, where each turn ends in one word more, which it adds to a
      list, and `rest` hands the list over. -/
  | grow (pre : Ap) (slot : Nat) (body rest : Arms)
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
follows names, and bytes that are hashed, logged or sent. -/
def argCount := 8
def recoverCount := 9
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
    bytes of the last reply with such zeros, 5 for those alone and 32 + n for
    the last n bytes of a word. Then the topics or operands, the selector, the
    words, and the operands of each piece: a word or a length, for the
    calldata where it starts too, and for a list none. -/
def bytesCount := 21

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

/-- How far from 0 on the hashes write that the lines from `since` on need. -/
private def scratch (nodes : Array Kernel.Node) (lines : Array String) (since : Nat) : Nat := Id.run do
  let mut todo := (List.range (nodes.size - since)).map (· + since)
  for i in [since:nodes.size] do
    if let "effect"::_::_::xs := (lines.getD i "").splitOn " " then todo := xs.filterMap (·.toNat?) ++ todo
  let mut seen : Array Bool := Array.replicate nodes.size false
  let mut most := 0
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
  modify fun g => {g with buffer := none, needs := g.needs.push (max base (scratch g.nodes g.lines g.since))}

/-- The end `n` bytes after `stop`: a number where that is one. -/
private def further (stop n : Nat) : Emit Nat := do
  match (← get).nodes[stop]? with
  | some (.num a) => node (.num (wadd a n))
  | _ => node (.op .add [stop,← node (.num n)])

/-- The end after `len` bytes from `stop` on and the zeros that fill them. -/
private def filledEnd (stop len : Nat) : Emit Nat := do
  let sum ← node (.op .add [len,← node (.num 31)])
  node (.op .add [stop,← node (.op .and [sum,← node (.num (W-32))])])

private structure Built where
  base : Nat
  start : Nat
  steps : Grow
  lead : Lead
  /-- What the line of who takes the bytes says of them, and its operands. -/
  span : String
  args : List Nat

/-- Write bytes of a shape. -/
private def built (shape xs : List Nat) : Emit Built := do
  let typed::words::count::parts := shape | throw "bytes have a shape"
  unless parts.length == count do throw "bytes have a shape"
  let (sel,xs) ← match typed,xs with
    | 0,xs => pure (none,xs)
    | _,x::xs => pure (some x,xs)
    | _,[] => throw "the bytes miss their selector"
  let lead : Lead := ⟨sel,xs.take words⟩
  let below := 32 * (words + if sel.isSome then 1 else 0)
  let (base,start,steps,stop) ← match (← get).buffer with
    | some (base,start,stop) =>
      unless parts == [3] do throw "while a list grows and until it is handed over no other bytes can be written"
      pure (base,start,Grow.done,stop)
    | none => do
      let (base,start) ← openAt below
      let mut left := xs.drop words
      let mut stop := start
      let mut steps : Grow → Grow := id
      for part in parts do
        let old := stop
        let before := steps
        match part,left with
        | 0,x::rest =>
          stop ← further old 32
          let now := stop
          discard <| effect "Put" [old,x]
          steps := fun p => before (.put x now p)
          left := rest
        | 1,off::len::rest =>
          let last ← node (.op .add [old,len])
          stop ← filledEnd old len
          let now := stop
          discard <| effect "PutBytes" [last,old,off,len]
          steps := fun p => before (.bytes off len last now p)
          left := rest
        | 2,off::len::rest =>
          stop ← node (.op .add [old,len])
          let now := stop
          discard <| effect "PutRaw" [old,off,len]
          steps := fun p => before (.raw off len now p)
          left := rest
        | 3,_ => throw "the list of a loop is handed over right after it, and once"
        | 4,len::rest =>
          let last ← node (.op .add [old,len])
          stop ← filledEnd old len
          let now := stop
          discard <| effect "PutReply" [last,old,len]
          steps := fun p => before (.reply true len last now p)
          left := rest
        | 5,len::rest =>
          stop ← node (.op .add [old,len])
          let now := stop
          discard <| effect "PutReplyRaw" [old,len]
          steps := fun p => before (.reply false len now now p)
          left := rest
        | k,x::rest =>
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
          left := rest
        | _,_ => throw "a piece misses its operands"
      let all := steps
      pure (base,start,fun size => all (.done size),stop)
  let off := base - below + if sel.isSome then 28 else 0
  let size ← if off == 0 then pure stop else node (.op .sub [stop,← node (.num off)])
  return ⟨base,start,steps size,lead,s!"({base},{words},{if sel.isSome then 1 else 0})",size :: sel.toList ++ lead.xs⟩

private def Built.flow (b : Built) (o : Out) (next : Flow) : Flow := .built b.base b.start b.steps b.lead o next

private abbrev Exit := Trie Nat → List Nat → Emit (Nat × Flow)

private instance : Inhabited Flow := ⟨.pass⟩

private partial def graph (done : Exit) (ctx : Trie Nat) : Ap → Emit (Nat × Flow)
  | .word i (.of x) rest => do
    let j ← scalar ctx x
    graph done (ctx.put (i+1) i j) rest
  | .word i (.effect op xs) rest => do
    if let some at_ := codeRead op xs then
      let j ← effect s!"CodeArg({at_})" []
      let (r,p) ← graph done (ctx.put (i+1) i j) rest
      return (r,.arg at_ j p)
    if let some (n,a,off) := copyRead op xs then
      let a ← scalar ctx a
      let off ← scalar ctx off
      discard <| effect s!"CodeCopy({n})" [a,off]
      let some (vars,rest) := copiedWords n 0 rest | throw "a copy of code binds its words"
      let ids ← (List.range n).mapM fun k => effect s!"CodeWord({k})" []
      let ctx := (i::vars).zip ((ids.headD 0)::ids) |>.foldl (fun t (i,j) => t.put (i+1) i j) ctx
      let (r,p) ← graph done ctx rest
      return (r,.code a off ids p)
    if let some x := pureRead op xs then
      let j ← scalar ctx x
      return ← graph done (ctx.put (i+1) i j) rest
    if let (.log,.num n :: .num kind :: .num ops :: .num typed :: .num words :: .num count :: xs) := (op,xs) then
      if n == bytesCount then
        let parts ← (xs.take count).mapM fun | .num p => pure p | _ => throw "bytes have a shape"
        let ids ← (xs.drop count).mapM (scalar ctx)
        let b ← built (typed::words::count::parts) (ids.drop ops)
        let own := ids.take ops
        let (j,o) ← match kind,own with
          | 0,[] => do let j ← effect ("HashBytes" ++ b.span) b.args; pure (j,Out.hash j)
          | 1,ts => do let j ← effect ("LogBytes" ++ b.span) (b.args ++ ts); pure (j,Out.log ts)
          | k,ops => do
            let some (name,_) := askOf (k-2) 0 ops | throw "invalid call operands"
            let q ← match k,ops with
              | 2,[a,x,g] => pure (Ask.call a x g)
              | 3,[a,x,g] => pure (Ask.callcode a x g)
              | 4,[a,g] => pure (Ask.delegate a g)
              | 5,[a,g] => pure (Ask.static a g)
              | _,_ => throw "invalid call operands"
            let j ← effect ((name.splitOn "(").headD "" ++ "Bytes" ++ b.span) (ops ++ b.args)
            pure (j,Out.ask q j)
        closed b.base
        let (r,p) ← graph done (ctx.put (i+1) i j) rest
        return (r,b.flow o p)
    let (count, call, xs) ← match op,xs with
      | .log, .num n :: rest =>
        if n == askCount || n == createCount then match rest with
          | .num kind :: .num form :: rest => pure (n,(kind,form),rest)
          | _ => throw "a call names its kind and its input"
        else if n == lookCount then match rest with
          | .num kind :: rest => pure (n,(kind,0),rest)
          | _ => throw "a question names its kind"
        else pure (n,(0,0),rest)
      | .log, _ => throw "missing LOG data length"
      | _, _ => pure (0,(0,0),xs)
    let args ← xs.mapM (scalar ctx)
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
        if count == recoverCount then
          unless ds.length == 4 do throw "ecrecover takes four words"
          pure ("Recover", Flow.recover ds)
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
    let (r,p) ← graph done (ctx.put (i+1) i j) rest
    return (r,f j p)
  | .req rev c data [] rest => do
    let x ← scalar ctx (if rev then c.word else c.nword)
    unless data.isEmpty || data == Surface.panicPayload 0x11 do throw "unsupported Tx payload"
    discard <| effect (if data.isEmpty then "Check" else "Panic") [x]
    let (r,p) ← graph done ctx rest
    return (r,.require x data p)
  | .ret vals => do
    let xs ← vals.mapM fun
      | .w x => scalar ctx x
      | _ => throw "expected word results"
    done ctx xs
  | _ => throw "unsupported ordered Ap operation"

/-- Whether a call of unknown code is made. -/
private partial def asks : Ap → Bool
  | .word _ (.effect .log (.num n :: .num kind :: _)) rest => n == askCount || n == bytesCount && 2 ≤ kind || asks rest
  | .word _ _ rest | .req _ _ _ _ rest => asks rest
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

/-- Whether two nodes are written the same, `depth` operations down. A key is
    computed again for each test. -/
private def alike (nodes : Array Kernel.Node) : (depth : Nat) → Nat → Nat → Bool
  | 0,i,j => i == j
  | d+1,i,j => i == j || match nodes[i]?,nodes[j]? with
    | some (.num a),some (.num b) => a == b
    | some (.op f xs),some (.op g ys) => f == g && xs.length == ys.length && (xs.zip ys).all fun (x,y) => alike nodes d x y
    | _,_ => false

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
  | .recover xs j p => .recover xs j (p.landing js)
  | .ask q x j p => .ask q x j (p.landing js)
  | .look q j p => .look q j (p.landing js)
  | .code a o ids p => .code a o ids (p.landing js)
  | .create a s x j p => .create a s x j (p.landing js)
  | .reply o j p => .reply o j (p.landing js)
  | .loop h body rest => .loop h body (rest.landing js)
  | .built b i s l o p => .built b i s l o (p.landing js)
  | p => p

/-- The bytes that come before the list which `p` hands over. -/
private partial def beforeList : Ap → Option Nat
  | .word _ (.effect .log (.num n :: .num _ :: .num _ :: .num typed :: .num words :: .num 1 :: .num 3 :: _)) rest =>
    if n == bytesCount then some (32 * (words + typed)) else beforeList rest
  | .word _ _ rest | .req _ _ _ _ rest => beforeList rest
  | _ => none

private def Arms.beforeList : Arms → Option Nat
  | .bytes (typed::words::1::3::_) _ | .reverts (typed::words::1::3::_) _ => some (32 * (words + typed))
  | .bytes _ p | .reverts _ p | .leaf p | .deploy p | .relay _ p | .destroy p | .abort p | .next p | .quit p | .pass p => DAG.beforeList p
  | .sel p a b => DAG.beforeList p <|> a.beforeList <|> b.beforeList
  | .loop p .. | .grow p .. | .join p .. => DAG.beforeList p

private def openly : String := "while a loop writes a list, and until the list is handed over, a method can read, check and " ++
  "choose the word that a turn adds"

/-- An arm of a turn that adds a word, as steps of the buffer. The word is the
    last of those the turn ends with. One that leaves the loop has none. -/
private def Flow.adds (last : Nat) : Flow → Except String Grow
  | .read q j p => return .read q j (← p.adds last)
  | .look q j p => return .look q j (← p.adds last)
  | .require i d p => return .require i d (← p.adds last)
  | .choose i a b => return .fork i (← a.adds last) (← b.adds last)
  | .next js ys => if ys.length == js.length then return .leave js ys else match ys.getLast? with
    | some x => return .put x last (.next js ys.dropLast)
    | none => throw "a turn adds no word"
  | _ => throw openly

/-- What follows such a loop up to who takes the list. -/
private def Flow.takes : Flow → Except String (Grow × Lead × Out × Flow)
  | .read q j p => return (← p.takes).map (.read q j) id
  | .look q j p => return (← p.takes).map (.look q j) id
  | .require i d p => return (← p.takes).map (.require i d) id
  | .built _ _ g l o p => return (g,l,o,p)
  | _ => throw openly

/-- The code of a `Panic` that `p` reverts with. -/
private def Arms.panics : Arms → Option Nat
  | .abort (.ret [.w (.num 0x4e487b71),.w (.num n)]) => if n < 256 then some n else none
  | _ => none

-- `turn` holds, inside a loop, its carried words, the next index and, where
-- each turn adds a word to a list, where that goes. A turn's arms end at the
-- back edge, so none of them is a method. Nor is one that ends at a join,
-- `inner`.
private def lowerArms (turn : Option (List Nat × Nat × Option Nat)) (inner : Bool) (env : Trie Nat) : Arms → Emit (Nat × Flow)
  | .leaf body => graph (fun _ xs => do
      let id ← effect "Return" xs
      return (id,.finish xs)) env body
  | .deploy body => graph (fun _ xs => do
      let id ← effect "Deploy" xs
      return (id,.deploy xs)) env body
  | .relay ok body => graph (fun _ _ => do
      let id ← effect (if ok then "Relay" else "Bubble") []
      return (id,.relay ok)) env body
  | .abort body => graph (fun _ xs => do
      let sel::args := xs | throw "an error has a selector"
      let id ← effect "Revert" xs
      return (id,.revert (.typed sel args))) env body
  | .destroy body => graph (fun _ xs => do
      let [to] := xs | throw "SELFDESTRUCT takes an address"
      let id ← effect "SelfDestruct" [to]
      return (id,.destroys to)) env body
  | .next body => graph (fun _ ys => do
      let some (js,up,adds) := turn | throw "a turn ends outside a loop"
      let all := ys
      let ys ← match adds,ys.getLast? with
        | some at_,some x => do discard <| effect "Put" [at_,x]; pure ys.dropLast
        | _,_ => pure ys
      unless ys.length == js.length do throw "a turn ends with other words than it starts from"
      -- Named again, so that the layout can hold old and new at once.
      let zs ← (up :: ys).mapM fun y => effect "Carry" [y]
      let id ← effect "Next" zs
      return (id,.next js all)) env body
  | .quit body => graph (fun _ ys => do
      let some (js,_,some _) := turn | throw "a turn leaves outside a loop that writes a list"
      unless ys.length == js.length do throw "a loop is left with other words than it carries"
      let zs ← ys.mapM fun y => effect "Carry" [y]
      let id ← effect "Quit" zs
      return (id,.next js ys)) env body
  | .loop pre slot body rest => graph (fun ctx xs => do
      let some n := xs.getLast? | throw "a loop has a count"
      let inits := xs.dropLast
      let start ← appendLine (.num 0) (← liftM (exportKernelNode (.num 0)))
      let i ← effect "Carry" [start]
      -- The next index comes before the words it must not depend on.
      let one ← node (.num 1)
      let up ← node (.op .add [i,one])
      let js ← inits.mapM fun x => effect "Carry" [x]
      let head ← effect "Head" (i::js)
      let test ← node (.op .lt [i,n])
      let ctx := ((i::js).foldl (fun (t : Trie Nat × Nat) j => (t.1.put (t.2+1) t.2 j,t.2+1)) (ctx,slot)).1
      let (a,y) ← lowerArms (some (js,up,none)) inner ctx body
      modify fun g => {g with last := some head}
      let (b,k) ← lowerArms turn inner ctx rest
      modify fun g => {g with last := some head}
      let id ← effect "Select" [test,a,b]
      return (id,.loop ⟨i,start,test,up,n,js,inits⟩ y k)) env pre
  | .bytes shape body => graph (fun _ xs => do
      let b ← built shape xs
      let id ← effect ("ReturnBytes" ++ b.span) b.args
      closed b.base
      return (id,b.flow .ret .pass)) env body
  | .reverts shape body => graph (fun _ xs => do
      let b ← built shape xs
      let id ← effect ("RevertBytes" ++ b.span) b.args
      closed b.base
      return (id,b.flow .revert .pass)) env body
  | .grow pre slot body rest => graph (fun ctx xs => do
      if turn.isSome then throw "a loop that writes a list is in no other loop"
      let some n := xs.getLast? | throw "a loop has a count"
      let inits := xs.dropLast
      let some below := rest.beforeList | throw "a loop writes a list that nothing takes"
      let (base,ground) ← openAt below
      let start ← node (.num 0)
      let i ← effect "Carry" [start]
      let up ← node (.op .add [i,← node (.num 1)])
      -- The places too: the end of a turn is where no carried word is read.
      let far ← node (.op .shl [← node (.num 5),i])
      let at_ ← node (.op .add [far,ground])
      let last ← node (.op .add [at_,← node (.num 32)])
      let js ← inits.mapM fun x => effect "Carry" [x]
      let head ← effect "Head" (i::js)
      let test ← node (.op .lt [i,n])
      let ctx := ((i::js).foldl (fun (t : Trie Nat × Nat) j => (t.1.put (t.2+1) t.2 j,t.2+1)) (ctx,slot)).1
      let (a,y) ← lowerArms (some (js,up,some at_)) inner ctx body
      modify fun g => {g with last := some head, buffer := some (base,ground,at_)}
      let (b,k) ← lowerArms turn inner ctx rest
      modify fun g => {g with last := some head}
      let id ← effect "Select" [test,a,b]
      let turns ← y.adds last
      let (g,l,o,next) ← k.takes
      return (id,.built base ground (.loop ⟨i,start,test,up,n,js,inits⟩ at_ (.words last) turns g) l o next)) env pre
  | .pass body => graph (fun _ ys => do
      let id ← effect "Pass" ys
      return (id,.next [] ys)) env body
  | .join pre slot count yes no rest => graph (fun ctx xs => do
      let [x] := xs | throw "expected the test of an `if`"
      let prev := (← get).last
      let (a,y) ← lowerArms none true ctx yes
      modify fun g => {g with last := prev}
      let (b,n) ← lowerArms none true ctx no
      modify fun g => {g with last := prev}
      discard <| effect "Join" [x,a,b]
      let js ← (List.range count).mapM fun _ => effect "Joined" []
      let ctx := (js.foldl (fun (t : Trie Nat × Nat) j => (t.1.put (t.2+1) t.2 j,t.2+1)) (ctx,slot)).1
      let (r,p) ← lowerArms turn inner ctx rest
      return (r,.branch x (y.landing js) (n.landing js) p)) env pre
  | .sel preludeAp yes no => graph (fun ctx xs => do
      let [x] := xs | throw "expected a selector predicate"
      if (← get).buffer.isSome || turn.any (·.2.2.isSome) then
        -- A panic while a list grows, or before it is handed over, is a check.
        if let some n := no.panics then
          discard <| effect s!"Panic({n})" [x]
          let (r,p) ← lowerArms turn inner ctx yes
          return (r,.require x (Surface.panicPayload n) p)
      let prev := (← get).last
      let (a,y) ← lowerArms turn inner ctx yes
      modify fun g => {g with last := prev}
      let (b,n) ← lowerArms turn inner ctx no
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

def lowerMany (body : Arms) : Except String (Entry × Tarn.Graph) := do
  let first ← (lowerArms none false .nil body).run {}
  -- Once more where a hash would write over a buffer.
  let ((out,p),g) ← if first.2.needs.isEmpty then pure first else
    (lowerArms none false .nil body).run {least := first.2.needs.toList}
  return (⟨g.nodes.toList,p⟩,⟨P, [], g.lines.toList, [out], []⟩)

/-- The aliases in a forwarded flow, and for each write in the order of
    the graph whether it is covered. `l` is what `prune` goes by. -/
private def edits (c : Kernel.Ctx) (n : Nat) (l : Bool) : Flow → Array (Nat × Nat) × Array Bool
  | .alias y j p => let (a,w) := edits c n l p; (#[(j,y)] ++ a,w)
  | .write t x _ p => let gone := covered c n t x l p
    let (a,w) := edits c n (l || !gone) p; (a,#[gone] ++ w)
  | .log _ _ p => edits c n true p
  | .choose _ p q | .loop _ p q => both (edits c n l p) (edits c n l q)
  | .branch _ p q r => both (both (edits c n l p) (edits c n l q)) (edits c n l r)
  | .read _ _ p | .arg _ _ p | .require _ _ p | .method p | .recover _ _ p | .ask _ _ _ p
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
    let "effect"::op::prev::xs := old.getD j [] | throw s!"line {j} is no effect"
    return " ".intercalate ("effect"::op::before prev::(← xs.mapM move))
  let mut out := #[]
  for n in r.entry.nodes, j in r.lines do out := out.push (← tell n j)
  return {g with nodes := out.toList, outs := ← g.outs.mapM fun x => do
    let some i := r.moved.getD x none | throw "the end is gone"
    return i}

/-- The text for the entry that `fuse` leaves. An alias is a `Carry`. A
    write that is gone leaves a number, and what followed it follows what
    was before it. -/
def redraw (a : Entry) (g : Tarn.Graph) : Except String Tarn.Graph := do
  if let .ok r := Tidying.find a then return ← retell r g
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

scoped instance : Exports Arms where
  graph body := do
    let (a,g) ← lowerMany body
    redraw a g

end Tarn.Tx.DAG
