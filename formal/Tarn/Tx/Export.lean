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
code followed by a bind for each word, and a word of arithmetic that what
follows names. -/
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

private def Arms.fails : Arms → Bool
  | .abort _ => true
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
  | p => p

-- `turn` holds, inside a loop, its carried words and the next index. A
-- turn's arms end at the back edge, so none of them is a method. Nor is one
-- that ends at a join, `inner`.
private def lowerArms (turn : Option (List Nat × Nat)) (inner : Bool) (env : Trie Nat) : Arms → Emit (Nat × Flow)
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
      let some (js,up) := turn | throw "a turn ends outside a loop"
      unless ys.length == js.length do throw "a turn ends with other words than it starts from"
      -- Named again, so that the layout can hold old and new at once.
      let zs ← (up :: ys).mapM fun y => effect "Carry" [y]
      let id ← effect "Next" zs
      return (id,.next js ys)) env body
  | .loop pre slot body rest => graph (fun ctx xs => do
      let some n := xs.getLast? | throw "a loop has a count"
      let inits := xs.dropLast
      let start ← appendLine (.num 0) (← liftM (exportKernelNode (.num 0)))
      let i ← effect "Carry" [start]
      let node (x : Kernel.Node) : Emit Nat := do appendLine x (← liftM (exportKernelNode x))
      -- The next index comes before the words it must not depend on.
      let one ← node (.num 1)
      let up ← node (.op .add [i,one])
      let js ← inits.mapM fun x => effect "Carry" [x]
      let head ← effect "Head" (i::js)
      let test ← node (.op .lt [i,n])
      let ctx := ((i::js).foldl (fun (t : Trie Nat × Nat) j => (t.1.put (t.2+1) t.2 j,t.2+1)) (ctx,slot)).1
      let (a,y) ← lowerArms (some (js,up)) inner ctx body
      modify fun g => {g with last := some head}
      let (b,k) ← lowerArms turn inner ctx rest
      modify fun g => {g with last := some head}
      let id ← effect "Select" [test,a,b]
      return (id,.loop ⟨i,start,test,up,n,js,inits⟩ y k)) env pre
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
  let ((out,p),g) ← (lowerArms none false .nil body).run {}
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
  | _ => (#[],#[])
where
  both (x y : Array (Nat × Nat) × Array Bool) := (x.1 ++ y.1,x.2 ++ y.2)

/-- The text for the entry that `Tidying.find` gives. What followed an
    effect that is gone follows what was before it. -/
private partial def retell (r : Tidying.Result) (g : Tarn.Graph) : Except String Tarn.Graph := do
  let old := g.nodes.toArray.map (·.splitOn " ")
  let mut now : Array (Option Nat) := Array.replicate old.size none
  for j in r.lines, i in [0:r.lines.size] do if let some j := j then now := now.setIfInBounds j (some i)
  let rec before (p : String) : String := match p.toNat? with
    | none => p
    | some j => match now.getD j none,old[j]? with
      | some i,_ => toString i
      | none,some ("effect"::_::p::_) => before p
      | _,_ => p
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
