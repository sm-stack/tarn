/- Untrusted certificate discovery. Only the resulting graph and proposed
   span lengths and IDs cross into the kernel. -/
import Tarn.Tx.Export
import Tarn.Tx.Tidying
import Tarn.Tx.Parts
import Tarn.Tx.PathPlan
import Tarn.Tx.ArrayParts
import Tarn.Tx.Follows
import Tarn.Tx.Sharing
import Tarn.Tx.OrderedText

namespace Tarn.Tx.DAG
open Kernel

/-- A loop with one zero write. The graph still has all of the source
    positions, so the same upper certificate can name the final index. -/
private structure ZeroFill where
  i : Nat
  count : Nat
  dst : Nat

private def Grow.zeroFills (g : Nodes) : Grow → List Nat → List ZeroFill
  | .loop h at_ pace body rest,fs =>
    -- An enclosing turn can allocate a fresh table. Its index test is
    -- available inside the turn only, just as in certificate discovery.
    let facts := tallied g h (kept g h.ids fs)
    let more := body.zeroFills g (h.test :: facts) ++ rest.zeroFills g facts
    match (bare g).node at_ with
    | some (.op .add [_,dst]) =>
      if zeroTurn g h dst at_ pace body && few (bare g) fs h.count then
        ⟨h.i,h.count,dst⟩ :: more
      else more
    | _ => more
  | .built _ _ _ b _ _ p,fs => b.zeroFills g fs ++ p.zeroFills g fs
  | .fork i a b,fs => a.zeroFills g (learnt g true i fs) ++ b.zeroFills g (learnt g false i fs)
  | .require i _ p,fs => p.zeroFills g (learnt g true i fs)
  | .read _ j p,fs | .look _ j p,fs | .said _ j p,fs | .peek _ _ _ _ j p,fs => p.zeroFills g (kept g [j] fs)
  | .take _ _ _ p,fs | .raw _ _ _ p,fs | .write _ _ _ p,fs | .put _ _ p,fs | .poke _ _ _ _ _ p,fs
  | .part _ _ _ _ p,fs | .clear _ p,fs | .bytes _ _ _ _ p,fs | .reply _ _ _ _ p,fs | .under _ _ p,fs => p.zeroFills g fs
  | _,_ => []

private def Flow.zeroFills (g : Nodes) : Flow → List Nat → List ZeroFill
  | .method p,_ => p.zeroFills g []
  | .require i _ p,fs => p.zeroFills g (learn (bare g) 16 true i fs)
  | .choose i a b,fs => a.zeroFills g (learn (bare g) 16 true i fs) ++ b.zeroFills g (learn (bare g) 16 false i fs)
  | .branch i a b p,fs => a.zeroFills g (learn (bare g) 16 true i fs) ++ b.zeroFills g (learn (bare g) 16 false i fs) ++
      p.zeroFills g (kept g (a.binds ++ b.binds) fs)
  | .built _ _ b _ o p,fs => b.zeroFills g fs ++ p.zeroFills g (kept g (b.binds ++ o.binds) fs)
  | .loop h b p,fs => b.zeroFills g (kept g h.ids fs) ++ p.zeroFills g (kept g h.ids fs)
  | .read _ j p,fs | .arg _ j p,fs | .closed _ _ j p,fs | .ask _ _ j p,fs | .look _ j p,fs
  | .create _ _ _ j p,fs | .reply _ j p,fs | .alias _ j p,fs => p.zeroFills g (kept g [j] fs)
  | .code _ _ js p,fs => p.zeroFills g (kept g js fs)
  | .write _ _ _ p,fs | .log _ _ p,fs => p.zeroFills g fs
  | _,_ => []

private structure Footprint where
  endAt : Nat
  copy : Nat

private instance : Max Footprint where
  max a b := ⟨max a.endAt b.endAt,max a.copy b.copy⟩

/-- The peak of the same byte budget that Grow.check carries over each
    turn. A nested buffer can borrow its parent's unused suffix. The
    proposed prefix is only a layout hint. The flat witness must still
    prove every write and each packed page checks its destination. -/
private def Grow.peak (g : Nodes) (c : Ctx) : Grow → List Nat → Nat → Nat → Footprint
  | .fork i a b,fs,start,n => max (a.peak g c (learnt g true i fs) start n) (b.peak g c (learnt g false i fs) start n)
  | .require i _ p,fs,start,n => p.peak g c (learnt g true i fs) start n
  | .put _ _ p,fs,start,n | .part _ _ _ _ p,fs,start,n => p.peak g c fs start (n+32)
  | .raw _ len _ p,fs,start,n =>
    let amount := copyBound c fs len
    max ⟨n+amount,amount⟩ (p.peak g c fs start (n+amount))
  | .loop h _ pace body rest,fs,start,n =>
    let far := n + atMost c fs h.count * pace.room
    let facts := tallied g h (kept g h.ids fs)
    max (body.peak g c (h.test :: facts) far far) (rest.peak g c facts start (far+pace.room))
  | .built _ room none b f o p,fs,start,n =>
    let at_ := if f.across then n else n + 32*room
    max (b.peak g c fs at_ at_) (p.peak g c (kept g o.binds fs) start n)
  | .clear _ p,fs,start,n => max ⟨n,0⟩ (p.peak g c fs start start)
  | .read q j p,fs,start,n => p.peak g c (readFacts g q j fs) start n
  | .look _ j p,fs,start,n | .said _ j p,fs,start,n | .peek _ _ _ _ j p,fs,start,n =>
    p.peak g c (kept g [j] fs) start n
  | .take _ _ o p,fs,start,n => p.peak g c (kept g o.binds fs) start n
  | .write _ _ _ p,fs,start,n | .poke _ _ _ _ _ p,fs,start,n | .under _ _ p,fs,start,n => p.peak g c fs start n
  | .built _ _ (some _) ..,_,_,_ | .bytes ..,_,_,_ | .reply ..,_,_,_ => ⟨W,0⟩
  | _,_,_,n => ⟨n,0⟩

private def Flow.peak (g : Nodes) (c : Ctx) : Flow → List Nat → Footprint
  | .method p,_ => p.peak g c []
  | .require i _ p,fs => p.peak g c (learn c 16 true i fs)
  | .choose i a b,fs => max (a.peak g c (learn c 16 true i fs)) (b.peak g c (learn c 16 false i fs))
  | .branch i a b p,fs =>
    max (max (a.peak g c (learn c 16 true i fs)) (b.peak g c (learn c 16 false i fs)))
      (p.peak g c (kept g (a.binds ++ b.binds) fs))
  | .built base _ b _ o p,fs =>
    max (b.peak g c fs (base+1) (base+1)) (p.peak g c (kept g (b.binds ++ o.binds) fs))
  | .loop h b p,fs => max (b.peak g c (kept g h.ids fs)) (p.peak g c (kept g h.ids fs))
  | .read _ j p,fs | .arg _ j p,fs | .alias _ j p,fs => p.peak g c (kept g [j] fs)
  | .finish ..,_ | .revert ..,_ | .next ..,_ | .pass,_ => ⟨0,0⟩
  | _,_ => ⟨W,0⟩

/-- The two ceilings checked on a raw copy are independent. Reserve
    the largest possible copy after the largest destination, with at
    least one word for a partial store. Never truncate a dynamic size. -/
def Entry.remoteFrame (a : Entry) : Option (Nat × Nat) := do
  let peak := a.body.peak a.nodes (bare a.nodes) []
  let copy := max peak.copy 32
  let n := (peak.endAt+copy+31)/32*32
  unless n < 2^32 do return ← none
  return (n,copy)

def Entry.remotePrefix (a : Entry) : Option Nat := a.remoteFrame.map Prod.fst

/-- Bypass Head, Put, Carry, Next and the fork of a zero loop. Its index
    becomes the result of ZeroWords. The exit follows the copy directly. -/
def runtimeGraph (a : Entry) (graph : Tarn.Graph) : Tarn.Graph := Id.run do
  let fills := a.body.zeroFills a.nodes []
  if fills.isEmpty then return graph
  let lines := graph.nodes.toArray.map (·.splitOn " ")
  let mut nodes := graph.nodes.toArray
  let mut to : Std.HashMap String String := {}
  for row in lines, j in [:lines.size] do
    let ["effect","Select",hd,_,yes,no] := row | continue
    let some head := hd.toNat? | continue
    let ["effect","Head",i,k] := lines.getD head [] | continue
    let some f := fills.find? (fun f => i == toString f.i && k == i) | continue
    let ["effect","Carry",prev,_] := lines.getD f.i [] | continue
    let some turn := yes.toNat? | continue
    let ["effect","Next",up,x] := lines.getD turn [] | continue
    let some end_ := up.toNat? | continue
    let ["effect","Carry",put,_] := lines.getD end_ [] | continue
    let some write := put.toNat? | continue
    let ["effect","Put",before,_,_] := lines.getD write [] | continue
    unless before == hd && up == x && f.dst < f.i && f.count < f.i do continue
    nodes := nodes.setIfInBounds f.i s!"effect ZeroWords {prev} {f.count} {f.dst}"
    for id in [head,write,end_,turn,j] do nodes := nodes.setIfInBounds id "U 0"
    to := (to.insert hd i).insert (toString j) no
  -- Consecutive fills can exit through several removed Selects. A path
  -- without a cycle visits at most one edge per key.
  let rec resolve : Nat → String → String
    | 0,s => s
    | fuel+1,s => match to[s]? with
      | some next => resolve fuel next
      | none => s
  let move := resolve to.size
  nodes := nodes.map fun line => match line.splitOn " " with
    | "effect" :: op :: xs => " ".intercalate ("effect" :: op :: xs.map move)
    | _ => line
  return {graph with nodes := nodes.toList, outs := graph.outs.map fun n => ((move (toString n)).toNat?).getD n}

private def parse (src : Nodes) (gone : List Nat) (ir : String) : Except String Nodes := do
  let mut ids := src.filterMap fun | .wvar j => if gone.contains j then none else some j | _ => none
  let mut low := #[]
  for line in ir.splitOn "\n" do
    match OrderedText.words line with
    | [] | "O" :: _ | "PROC" :: _ | ["DYNAMIC_RETURN"] => continue
    | "effect" :: _ =>
      low := low.push (Kernel.Node.wvar (ids.headD (src.length + low.size)))
      ids := ids.drop 1
    | _ =>
      let some n := OrderedText.parseNode line | throw s!"invalid ordered IR {line}"
      low := low.push n
  return low.toList

-- The fact and the lowered node of word `r`. A constant, operation or
-- calldata read removed by simplification can still have a source ID.
private def word (mid : Nodes) (c : Ctx) (low : Array Kernel.Node) (entries : Array Kernel.Entry) :
    Nat → Nat → Except String (Nat × Nat × Array Kernel.Node × Array Kernel.Entry)
  | 0, r => throw s!"missing word fact for node {r}"
  | fuel+1, r => do
    let found : Option (Nat × Nat) := (List.range entries.size).findSome? fun (k : Nat) =>
      match (entries[k]? : Option Kernel.Entry) with
      | some (Kernel.Entry.node f) => if exactIs P c f.tag r then some (k,f.w) else none
      | _ => none
    if let some (k,id) := found then return (k,id,low,entries)
    match mid[r]? with
    | some (.num n) =>
      return (entries.size,low.size,low.push (.num n),entries.push (.node ⟨low.size,.lit n,[]⟩))
    | some (.read a) =>
      let (k,id,low,entries) ← word mid c low entries fuel a
      return (entries.size,low.size,low.push (.read id),entries.push (.node ⟨low.size,.is r,[k]⟩))
    | some (.op o args) =>
      let mut low := low
      let mut entries := entries
      let mut pre := #[]
      let mut ids := #[]
      for a in args do
        let (k,id,low',entries') ← word mid c low entries fuel a
        low := low'
        entries := entries'
        pre := pre.push k
        ids := ids.push id
      return (entries.size,low.size,low.push (.op o ids.toList),entries.push (.node ⟨low.size,.is r,pre.toList⟩))
    | _ => throw s!"missing word fact for node {r}"

-- Equal nodes stand for one value, but a tag names one of them. Have every
-- reader and every fact name the first, and leave a constant for the others.
private def merge (low : Array Kernel.Node) (entries : Array Kernel.Entry) (ids : Array Nat) :
    Array Kernel.Node × Array Kernel.Entry × Array Nat := Id.run do
  let mut to := #[]
  let mut out : Array Kernel.Node := #[]
  for n in low, i in [:low.size] do
    let f x := to.getD x x
    let n := match n with
      | .op o xs => .op o (xs.map f)
      | .read x => .read (f x)
      | .keccak xs => .keccak (xs.map f)
      | .hash xs cuts => .hash (xs.map f) cuts
      | .ite c x y => .ite (f c) (f x) (f y)
      | n => n
    let first := (out.idxOf? n).getD i
    to := to.push first
    out := out.push (if first < i then .num 0 else n)
  let entries := entries.map fun | .node f => .node {f with w := to.getD f.w f.w} | e => e
  return (out,entries,ids.map fun i => to.getD i i)

/-- What `upper` checks, with each index built once. The kernel keeps what
    it computes, and the interpreter does not. -/
private def certified (src : Nodes) (w : Witness) : Bool :=
  let mid := bare w.mid
  let facts := index w.facts
  let (ids,rewrite,links) := (index w.ids,index w.rewrite,index w.links)
  Kernel.graphOk src (index src) src.length && Kernel.graphOk w.mid mid.graph w.mid.length &&
  Kernel.graphOk w.low (index w.low) w.low.length && Simplify.checks (w.cert src) [] none 0 src.length &&
  factsOk P w.frame mid (bare w.low) facts 0 w.facts.length &&
  (List.range src.length).all fun n => outsOk P mid facts w.facts.length [mw rewrite n] [mw ids n] [mw links n]

-- Read the same rewrite and fact files as the stock proof generator.
-- An effect's incoming edges belong to Flow, so the upper graph sees
-- a parameter at its original source ID and no arithmetic premises.
-- `gone` are the effects that `fuse` left out. Their words have a node of
-- their own, since the text has none.
def propose (src : Nodes) (graph ir factsText : String) (gone : List Nat := []) : Except String Witness := do
  let (rewrite,midText) ← match graph.splitOn "\n" with
    | line::lines => match OrderedText.words line with
      | "MAP" :: "0" :: ns => do
        let some ids := ns.mapM String.toNat? | throw "invalid rewrite map"
        pure (ids.take src.length, String.intercalate "\n" lines)
      | _ => pure (List.range src.length,graph)
    | _ => throw "empty graph"
  let first ← parse src gone midText
  let mid := first ++ gone.map Kernel.Node.wvar
  let rewrite := rewrite.mapIdx fun i r => ((gone.idxOf? i).map (first.length + ·)).getD r
  let mut low := (← parse src gone ir).toArray
  let mut entries : Array Kernel.Entry := #[]
  for row in ← OrderedText.parseFacts factsText do
    match row with
    | .node f =>
      if let some (.wvar _) := low[f.w]? then
        let .is r := f.tag | throw "missing effect ID"
        let some (.wvar j) := mid[r]? | throw s!"effect does not match node {r}"
        low := low.set! f.w (.wvar j)
        entries := entries.push (Kernel.Entry.node {f with pre := []})
      else entries := entries.push row
    | _ => entries := entries.push row
  for j in gone, k in [0:gone.length] do
    entries := entries.push (.node ⟨low.size,.is (first.length+k),[]⟩)
    low := low.push (.wvar j)
  let mut ids := #[]
  let mut links := #[]
  let c := bare mid
  for r in rewrite do
    let (fact,id,low',entries') ← word mid c low entries (r+1) r
    low := low'
    entries := entries'
    ids := ids.push id
    links := links.push fact
  (low,entries,ids) := merge low entries ids
  let facts ← OrderedText.fillSums P c (bare low.toList) entries.toList
  let w := Witness.mk low.toList ids.toList mid rewrite facts links.toList
  unless certified src w do throw "invalid Tx rewrite or lowering facts"
  return w

/-- The same where each lowered node that reads no word of an effect comes before
    all of these, and any other right after the last one that it reads. A loop
    keeps on the stack what stands before the words that it binds. The optimizer
    writes a node where it is first read, which can be right behind them. -/
private def Witness.early (src : Nodes) (w : Witness) : Except String Witness := do
  let mut last : Array Nat := #[]
  for n in w.low, i in [0:w.low.length] do
    let at_ (xs : List Nat) := xs.foldl (fun m x => max m (last.getD x 0)) 0
    last := last.push <| match n with
      | .wvar _ => i
      | .num _ | .word _ => 0
      | .op _ xs | .keccak xs | .hash xs _ => at_ xs
      | .read x => at_ [x]
      | .ite c x y => at_ [c,x,y]
      | _ => i
  let order := (List.range w.low.length).mergeSort fun i j =>
    Nat.blt (last.getD i 0) (last.getD j 0) || Nat.beq (last.getD i 0) (last.getD j 0) && Nat.ble i j
  let mut to := Array.replicate w.low.length 0
  for i in order, k in [0:w.low.length] do to := to.set! i k
  let on (i : Nat) := to.getD i i
  let low := w.low.toArray
  let named : Kernel.Node → Kernel.Node
    | .ite c x y => .ite (on c) (on x) (on y)
    | n => Tidying.rename on n
  let w := {w with low := order.map fun i => named (low.getD i (.num 0)), ids := w.ids.map on,
                   facts := w.facts.map fun | .node f => .node {f with w := on f.w} | e => e}
  unless certified src w do throw "invalid order of the lowered nodes"
  return w

/-! ### Slots without a name

A slot of a loop's head can hold one of several words, as long as they start
alike. `headed` leaves it open until something shows which it is. Its tag is
then the word at an offset that no calldata has. To every rule that is a word
like any other, which no turn changes, and no node has it, so that nothing can
be computed from it. -/

/-- Why the search did not lead on. -/
structure Fault where
  said : String
  /-- The open slots that the instruction there would take. Where there are none
      no choice of theirs changes that it fails. None where it is not known. -/
  waits : Option (List Nat) := none
  /-- The stack where a turn ends, and the words of the loop with the node that
      each has to be there. -/
  ends : Option (List Tag × List (Nat × Nat)) := none
  /-- It is of the source, so no other state or place gets further. -/
  final : Bool := false
  deriving Inhabited

instance : Coe String Fault := ⟨fun said => {said}⟩
instance : MonadExceptOf String (Except Fault) where
  throw said := .error {said}
  tryCatch x f := match x with | .error e => f e.said | x => x
instance : ToString Fault := ⟨Fault.said⟩
instance : MonadLift (Except Fault) (Except String) := ⟨(·.mapError (·.said))⟩

/-- `a`, where `b` was another way that did not lead on either. -/
private def Fault.or (a b : Fault) : Fault :=
  {said := a.said, waits := do return (← a.waits) ++ (← b.waits)}

/-- The open slot that a tag stands for. -/
private def gap? : Tag → Option Nat
  | .word o => if 2^256 ≤ o then some o else none
  | _ => none

/-- How many words an instruction takes. -/
private def operandsOf : EVM.Instr → Nat
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .exp | .signextend | .lt | .gt | .slt | .sgt | .eq | .and | .or | .xor
  | .byte | .shl | .shr | .sar | .keccak | .mstore | .mstore8 | .sstore | .tstore | .jumpi | .ret | .revert => 2
  | .addmod | .mulmod | .cdcopy | .codecopy | .retcopy | .mcopy | .create => 3
  | .not | .iszero | .clz | .balance | .cdload | .extcodesize | .extcodehash | .blockhash | .blobhash | .pop | .mload | .sload
  | .tload | .jump | .selfdestruct => 1
  | .extcodecopy | .create2 => 4
  | .call | .callcode => 7
  | .delegatecall | .staticcall => 6
  | .log n => n + 2
  | _ => 0

/-- Whether an instruction reads a stretch of memory. MLOAD puts what it reads on
    the stack, where the next one takes it. -/
private def readsMemory : EVM.Instr → Bool
  | .keccak | .ret | .revert | .mcopy | .create | .create2 | .call | .callcode | .delegatecall | .staticcall | .log _ => true
  | _ => false

/-- The instruction at `s` did not do what the flow asks for. Where it takes no
    open slot, one in the memory that it reads can be why. -/
private def stopped (code : List Nat) (s : CState) (said : String) : Fault :=
  let op := (opcode code s.pc).map (·.1)
  let taken := (s.tags.take ((op.map operandsOf).getD 0)).filterMap gap?
  {said, waits := some (if taken.isEmpty && op.any readsMemory then s.mem.filterMap (gap? ·.tag) else taken)}

/-- The same where a rule reads more than one instruction, as that of a call with
    its arguments does. What the later ones take is on the stack at `s` or in
    memory, and any open slot there can be it. -/
private def halted (code : List Nat) (s : CState) (said : String) : Fault :=
  match stopped code s said with
  | why@{waits := some [], ..} => {why with waits := some ((s.tags ++ s.mem.map (·.tag)).filterMap gap?).eraseDups}
  | why => why

/-- The open slots where the words `xs` should lie in memory from `off` on. With
    another word at one of their places it is none of them. -/
private def unpaid (w : Witness) (mem : List Seg) (off : Nat) (xs : List Nat) : List Nat :=
  let bad := xs.zipIdx.filterMap fun (x,i) => match lookupWord mem (off+32*i) with
    | some t => if exactIs P (bare w.low) t (w.atN x) then none else some (gap? t)
    | none => some none
  if bad.contains none then [] else bad.filterMap id

/-- What a turn did not leave as the head has it. The JUMP takes the word on top. -/
private def unlike (t j : CState) (js ys : List Nat) (what : String) : Fault :=
  {said := s!"{what} at PC {t.pc}, {OrderedText.state t}, goes on at {OrderedText.state j}", ends := some (t.tags.drop 1,js.zip ys)}

/-- How often `span` goes back to an earlier choice. -/
private def retries := 64

/-- Only cword consumes a witness for arithmetic. If an operand is
    already named, try just the operations using it, in discovery order.
    Memory instructions and ways keep the full list. -/
private def candidates (low : Array Kernel.Node) (order : List Nat) : CState → Ctx → List Nat :=
  let uses := order.foldr (init := Array.replicate low.size []) fun j uses =>
    match low[j]? with
    | some (.op _ args) => args.eraseDups.foldl (fun a i => a.modify i (j :: ·)) uses
    | _ => uses
  fun s c =>
    match c.instr s.pc with
    | some (i,_) =>
      match i with
      | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .exp | .addmod | .mulmod
      | .lt | .gt | .slt | .sgt | .eq | .iszero | .or | .xor | .not | .shl | .shr | .sar | .clz =>
        match s.tags with
        | .is r :: _ => uses[r]?.getD []
        | _ :: .is r :: _ => if i == .iszero || i == .not || i == .clz then order else uses[r]?.getD []
        | _ => order
      | _ => order
    | _ => order

/-- Reject impossible witnesses before replaying a step. In a large
    region a single arithmetic operand can have thousands of candidates.
    Keep the full search for instructions with extra memory or selector
    rules. Every surviving candidate is still checked by cstep. -/
private def candidate (op : Instr) (tags : List Tag) (node : Kernel.Node) : Bool :=
  match op, node with
  | .mstore, _ | .mstore8, _ | .cdcopy, _ | .byte, _ => true
  | .cdsize, .size | .callvalue, .value | .cdload, .read _ | .mload, .pick .. |
    .keccak, .hash .. | .keccak, .keccak _ => true
  | _, .op o args =>
    let reversed := (op == .gt && o == .lt) || (op == .sgt && o == .slt)
    if !reversed && instrOf o != op then false else
      match tags, args with
      | .is i :: _, x :: xs => (!reversed && i == x) || ((o.comm || reversed) && xs.head? == some i)
      | _, _ => true
  | _, _ => false

-- Try a witness only on an operation that consumes one. crun independently
-- replays the entire span with the resulting list. Two nodes can say the same
-- of a word, as `a ^ b` and `b ^ a` do, and only one of them leads on. So where
-- no node fits, the last choice that had another way is taken again. It is too
-- where the end is not one that `takes` admits: what follows a span reads a word
-- by one name. If none does, keep the first end that replays.
def span (w : Witness) (code : List Nat) (start : CState) (endPc : Option Nat) (focus : Option Nat := none)
    (counts : Bool := false) (takes : CState → Bool := fun _ => true) :
    Except Fault (Span × CState) := do
  let bs := drop start.pc code
  -- An end that lies behind the start is reached by a JUMP. An end at 0 is
  -- wherever the source ends: `generateLoop` looks for it.
  let len := min (width bs.length bs) ((endPc.filter fun pc => pc == 0 || start.pc ≤ pc).getD code.length - start.pc)
  let c := context w.graph bs len
  -- Repeated calldata checks and mapping accesses can have identical
  -- operands. Try the nodes nearest this source boundary first. What the
  -- ISZERO there reads goes before them: `merge` can have it far below.
  let all := List.range w.low.length
  let order := match focus with
    | none => all
    | some i =>
      let near := (all.take (i+1)).reverse ++ all.drop (i+1)
      match w.low[i]? with
      | some (.op .iszero [x]) => i :: x :: near.filter fun j => j != i && j != x
      | _ => near
  let low := w.low.toArray
  let atStep := candidates low order
  let mut s := {start with pc := 0}
  let mut ids := #[]
  let mut count := 0
  let rec guessFor (s : CState) (op : Instr) : List Nat → Option (Array Nat × CState × List Nat)
    | [] => none
    | j::rest => do
      if let some node := low[j]? then
        unless candidate op s.tags node do return ← guessFor s op rest
      -- A hash of parts of words takes a second witness, unused here.
      let js := match low[j]? with | some (.hash ..) => [j,j] | _ => ([j] : List Nat)
      match cstep P c s js with
      | .next t [] => some (js.toArray,t,rest)
      | _ => guessFor s op rest
  let guess (s : CState) (js : List Nat) := (c.instr s.pc).bind fun (op,_) => guessFor s op js
  let literalOp (s : CState) := match c.instr s.pc, s.tags with
    -- A load can be hoisted before the span that calls a local child.
    -- Name a computed read here if no direct word can use its offset.
    | some (.cdload,_), .lit off :: _ => !low.contains (.word off)
    | some (.add,_), .lit _ :: .lit _ :: _
    | some (.shl,_), .lit _ :: .lit _ :: _
    | some (.lt,_), .lit _ :: .lit _ :: _
    | some (.not,_), .lit _ :: _ => true
    | _,_ => false
  -- The state before each choice and the nodes left to try, or a literal
  -- offset whose read node is looked up only if we come back to it.
  let mut choices : List (CState × Array Nat × Nat × (List Nat ⊕ Nat)) := []
  let mut left := retries
  let mut why : Option Fault := none
  let mut first := none
  for _ in [:len*(retries+1)+1] do
    let ended := s.pc == len || counts && (drop s.pc bs).take 2 == [0x5f,0x51]
    if ended then
      -- A literal CALLDATALOAD may consume the ID meant for a later
      -- load. Only the replay sees all the IDs together.
      let b := Span.mk count ids.toList
      if let some t := advance w.graph code start b then
        if takes t then return (b,t)
        first := first <|> some (b,t)
      else
        why := why <|> some (s!"span replay failed at PC {start.pc}" : Fault)
    -- Most instructions leave a witness where it is, whichever it is.
    -- Literal arithmetic can either synthesize a constant or name a
    -- source operation. A later use may require the operation's exact ID,
    -- even across an effect boundary. Prefer cword when it matches.
    let idle := ended || (!literalOp s && (cstep P c s [0] matches .next _ [_]))
    let mut found := if idle then none else guess s (atStep s c)
    if found.isNone then
      if !ended then
        if let .next t _ := cstep P c s [] then
          -- A computed offset can simplify to a literal. Prefer the direct
          -- calldata word until a later use needs the read node instead.
          if let .lit off :: _ := s.tags then
            if let some (.cdload,_) := c.instr s.pc then
              choices := (s,ids,count,.inr off)::choices
          (s,count) := (t,count+1)
          continue
        let fault := stopped code {s with pc := start.pc+s.pc}
        why := some <| match why with
          | none => fault s!"no witness at PC {start.pc+s.pc}, {OrderedText.state s}, focus {focus}"
          | some why => why.or (fault "")
      while found.isNone && left > 0 do
        let (s',ids',count',next)::more := choices | break
        choices := more
        let remaining := match next with
          | .inl rest => some rest
          -- Equal reads have one ID after merge. A plain word with no
          -- corresponding read costs no retry.
          | .inr off => (w.low.findIdx? fun | .read x => isNum c x off | _ => false).map fun j => [j]
        if let some rest := remaining then
          (s,ids,count,left) := (s',ids',count',left-1)
          found := guess s rest
          -- After trying all matching operations, retain the ordinary
          -- literal interpretation as a final alternative.
          if found.isNone && literalOp s then
            if let .next t [] := cstep P c s [] then
              found := some (#[],t,[])
    let some (js,t,rest) := found | break
    if !js.isEmpty then choices := (s,ids,count,.inl rest)::choices
    (s,ids,count) := (t,ids ++ js,count+1)
  if let some result := first then return result
  .error (why.getD "no witness")

/-- The first offset from `pc` on at which `p` holds, an instruction at a
    time. -/
private def seek (code : List Nat) (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, pc => if p pc then some pc else (opcode code pc).bind fun (_,q) => seek code p n q

/-- What each slot of a loop's head can be, from the top down: words of the loop
    that start as what it holds, or that itself where no turn changes it. One
    with a single choice left is settled. -/
structure Heads where
  slots : List (List Tag)
  /-- The names of the words. No two slots have the same one. -/
  names : List Tag

/-- Takes the name of a settled slot from all others, until that settles no
    more. None if it leaves a slot with nothing. -/
partial def Heads.settle (h : Heads) : Option Heads := do
  let own := h.slots.filterMap fun | [t] => if h.names.contains t then some t else none | _ => none
  _root_.guard (own.eraseDups.length == own.length)
  let slots := h.slots.map fun | [t] => [t] | can => can.filter (!own.contains ·)
  _root_.guard (slots.all (!·.isEmpty))
  if slots == h.slots then return h
  settle {h with slots}

/-- Slot `k` with each of its choices. -/
def Heads.pick (h : Heads) (k : Nat) : List Heads :=
  ((h.slots[k]?).getD []).filterMap fun t => {h with slots := h.slots.set k [t]}.settle

/-- The first slot that is not settled. -/
def Heads.open? (h : Heads) : Option Nat := h.slots.findIdx? (·.length != 1)

/-- The head state, where slot `k` has the tag `base + k` while it is open. -/
def Heads.tags (h : Heads) (base : Nat) : List Tag :=
  h.slots.mapIdx fun k can => match can with | [t] => t | _ => .word (base+k)

/-- What the end of a turn leaves of the choices. `fits a t` is whether a slot
    named `t` can hold `a` there. One that still is as it was is no word that a
    turn changes, and what another open slot has says nothing yet. -/
def Heads.narrow (h : Heads) (base : Nat) (fits : Tag → Tag → Bool) (stack : List Tag) : Heads :=
  if stack.length != h.slots.length then h else
    {h with slots := (h.slots.zip stack).mapIdx fun k (can,a) =>
      if can.length == 1 || (gap? a).any (· != base+k) then can
      else can.filter fun t => if a == .word (base+k) then !h.names.contains t || fits t t else h.names.contains t && fits a t}

/-- How often a loop is gone through to find its head state. -/
def Heads.limit : Nat := 1024

/-- What the slots can be: each of `ids` names one that holds its first value,
    or none. The last one comes first, since that is how the layout by the
    present scheduler has them. Below `n` no node changes in a turn. -/
private def heads (g : Nodes) (w : Witness) (n : Nat) (tags : List Tag) (ids : List (Nat × Nat)) : Option Heads :=
  -- Building the context once matters when many initial words are equal.
  let c := bare w.low
  let names := index w.ids
  let src := g.length
  let carried (a : Tag) := ids.filterMap fun (id,x) =>
    match a with
    | .val i b => if i == mw names x then some (Tag.val (mw names id) b) else none
    | _ => if x < src && exactIs P c a (mw names x) then some (Tag.is (mw names id)) else none
  let choices := tags.map carried
  Heads.settle {
    names := (ids.map fun p => Tag.is (mw names p.1)) ++ choices.flatten.filter (· matches .val ..)
    slots := tags.zipWith (fun a can => can.reverse ++ if lasting n a then [a] else []) choices}

/-- How a flow and its region know each other. -/
inductive Role where
  /-- What calls it has an `alias` for each of `params` words from node `base`
      on, and then `steps` steps of the region. -/
  | caller (base params steps : Nat)
  /-- It goes back to the address in node `link` of the kernel of words. -/
  | region (link : Nat)
  /-- The jump to a returning account. Only the outer continuation
      may stop here. Arm exits and back edges retain their own goals. -/
  | suspend (pc : Nat)
  | opening

structure Discovery where
  spans : Spans := []
  joins : Joins := []
  exit : Option CState := none
  /-- The same, where another copy of a word is the join's. After a
      `choose` its ways are followed again to see whether both come there. -/
  others : List CState := []
  methods : List CState := []
  /-- What the head of the loop says of memory and some turn does not leave. -/
  lost : List Seg := []
  /-- For each call of the region, the state at its JUMP and after it. -/
  calls : List (CState × CState) := []
  remaining : Option Nat := none

/-- The words a head may say that memory holds: no turn may bind what they
    are of. Whether every turn leaves them is found out after. -/
private def steadyWords (n : Nat) (mem : List Seg) : List Seg :=
  mem.foldl (init := []) fun known s =>
    match s.place with
    | .lit off => if lasting n s.tag && memSub [s] mem && !known.any (·.place == .lit off) then known ++ [s] else known
    | _ => known

private def focusId : Flow → Option Nat
  | .require i .. | .choose i .. | .read _ i _ | .arg _ i _ | .alias i .. => some i
  | .write _ x y _ => some (max x y)
  | .log xs .. => xs.head?
  | .ask _ (.words xs) .. => xs.head?
  | .ask _ (.typed _ xs) .. | .revert (.typed _ xs) => xs.head?
  | .create _ _ (.plain (.words xs)) .. | .create _ _ (.image xs) .. => xs.head?
  | .reply i .. | .code i .. | .destroys i | .create i .. => some i
  | .look q .. => q.args.head?
  | .loop h .. => h.xs.head?
  | _ => none

/-- The words that an arm leaves at a join, where only that is left of it. -/
private def landing : Flow → Option (List (Nat × Nat))
  | .alias y j .pass => some [(y,j)]
  | .alias y j p => (landing p).map ((y,j) :: ·)
  | _ => none

/-- The last instruction that starts from `pc` on and before `stop`. -/
private def lastBefore (code : List Nat) (stop : Nat) : Nat → Nat → Nat
  | 0, pc => pc
  | n+1, pc => match opcode code pc with
    | some (_,q) => if q < stop then lastBefore code stop n q else pc
    | none => pc

/-- The spans from `s` on through the JUMPs into shared code and out of it. -/
private partial def reach (w : Witness) (code : List Nat) (l : Layout) (s : CState) (focus : Option Nat := none)
    (takes : CState → Bool := fun _ => true) : Except Fault (Spans × CState) := do
  -- Only the final span supplies the call arguments. Retry ambiguous
  -- literal loads there when the site needs the exact read node.
  let (b,t) ← span w code s none focus (takes := fun t => l.sites.get t.pc == some 0 || takes t)
  if l.sites.get t.pc != some 0 then return ([(l.key s,b)],t)
  let some u := hop code t | return ([(l.key s,b)],t)
  let (xs,t) ← reach w code l u focus takes
  return ((l.key s,b)::xs,t)

/-- The span up to a JUMP into shared code or out of it and the state after
    it, where the code from `s` on comes to one before anything else, and
    before `goal`. A JUMP to a join in a body is an end of an arm. -/
private def cross (w : Witness) (code : List Nat) (l : Layout) (s : CState) (goal : Option CState) : Option (Spans × CState) := do
  let bs := drop s.pc code
  let last := s.pc + width bs.length bs
  if l.sites.get last != some 0 then none
  if (opcode code last).map (·.1) != some (EVM.ofStock .jump) then none
  if goal.any fun j => s.pc < j.pc && j.pc ≤ last then none
  let (b,t) ← (span w code s none).toOption
  return ([(l.key s,b)],← hop code t)

/-- The open slots that keep a stack from being that of a join: each lies where
    the other one has another word. `from_` is the stack before
    its words got their new names. A word that a loop binds and that is not there
    can be in any open slot, and then it is not known which. -/
private def parting (w : Witness) (names : List (Nat × Nat)) (from_ xs ys : List Tag) : Option (List Nat) :=
  let taken := (xs.zip ys).flatMap fun (x,y) => if x == y then [] else [x,y].filterMap gap?
  let sure := names.all fun p => from_.contains (.is (w.atN p.1)) || !(w.low[w.atN p.1]? matches some (.wvar _))
  if xs.length == ys.length && (sure || !taken.isEmpty) then some taken else none

/-- The end of an arm at a join, with the words named as late as can be:
    at the JUMP, or one instruction before the code falls into the join. -/
private def land (g : Nodes) (w : Witness) (code : List Nat) (l : Layout) (s : CState) (goal : Option CState)
    (names : List (Nat × Nat)) : Except Fault Discovery := do
  let named (t : CState) := names.foldl (fun ts (y,j) => ts.flatMap (rename g w · y j)) [t]
  -- A word that is nowhere can only be in a slot that is open.
  let hidden (t : CState) := if (named t).isEmpty then t.tags.filterMap gap? else []
  let focus := names.head?.map fun p => w.atN p.1
  let (b,t) ← span w code s (goal.map (·.pc)) focus
  if let some j := goal then
    if t.pc == j.pc then
      let q := lastBefore code j.pc code.length s.pc
      let (b,t) ← span w code s (some q) focus
      let mut waits := some (hidden t)
      for u in named t do
        if let .ok (f,r) := span w code u (some j.pc) then
          if cut r.pc r.tags == j then
            return {spans := if q == s.pc then [(l.key u,f)] else [(l.key s,b),(l.key u,f)], exit := goal}
          waits := do return (← waits) ++ (← parting w names t.tags r.tags j.tags)
        else waits := none
      .error {said := s!"no words at the join at PC {j.pc}", waits}
  let all ← (named t).mapM fun u => do
    let some j := jump u | throw s!"jump at PC {u.pc}"
    return j
  let j::others := all.filter fun j => goal.all (· == j)
    | .error {said := s!"no words for the join at PC {t.pc}, {OrderedText.state t}", waits := if all.isEmpty then some (hidden t) else do (← all.mapM (parting w names t.tags ·.tags (← goal).tags)).flatten}
  return {spans := [(l.key s,b),(l.key t,⟨0,[]⟩)], exit := some j, others}

/-- The scheduler names the carried words by their lowered positions. Recover
    the source IDs before reordering the witness. This is only a search hint,
    never part of the checked layout. -/
abbrev HeadHints := List (Nat × List (Option Nat))

private def headHints (path : String) (w : Witness) (original := false) : IO HeadHints := do
  unless ← System.FilePath.pathExists path do return []
  let low := w.low.toArray
  -- Returning array callers name carries in the original graph because
  -- their local schedule no longer contains the callee intervals.
  let source (i : Nat) := if original then (if i < w.ids.length then some i else none)
    else match low[i]? with | some (.wvar j) => some j | _ => none
  return ((← IO.FS.readFile path).splitOn "\n").filterMap fun row => do
    let i::stack ← (OrderedText.words row).mapM String.toNat? | none
    return (← source i, stack.map source)

/-- Distinguish equally initialized words without trying their permutations.
    Keep the ordinary search if any choice is missing or inconsistent. -/
private def Heads.suggest (h : Heads) (w : Witness) (loop : Head) (row : List (Option Nat)) :
    Except String Heads := do
  unless row.length == h.slots.length do
    throw s!"head {loop.i} expects {row.length} slots, found {h.slots.length}"
  let names := index w.ids
  let mut slots := []
  for can in h.slots, name in row, k in [:row.length] do
    let id := (name.filter loop.ids.contains).map (mw names)
    let fits := can.filter fun t => match id,t with
      | some j,.is r | some j,.val r _ => j == r
      | some _,_ => false
      | none,_ => !h.names.contains t
    let [t] := fits
      | throw s!"head {loop.i}, slot {k}, hint {name}, choices {can.map OrderedText.tag}"
    slots := [t] :: slots
  let some ready := {h with slots := slots.reverse}.settle
    | throw s!"head {loop.i} reuses a carried word"
  return ready

/-- A loop from `s` on, where `turn` goes through a turn from a head state and
    gives the state after the loop, and `rest` goes on from there. While a
    buffer is open a head state says nothing of the bytes in it. -/
partial def headed (hints : HeadHints) (g : Nodes) (w : Witness) (code : List Nat) (l : Layout) (h : Head) (binds : List Nat) (built : Bool) (s : CState)
    (turn : Option Resident → CState → Except Fault (Discovery × CState)) (rest : CState → Except Fault Discovery) : Except Fault Discovery := do
  -- A guard right before the loop ends at a JUMPDEST of its own.
  let dest pc := opcode code pc == some (.jumpdest,pc+1)
  -- Shared code can be last and go back to the loop, with no JUMPDEST behind it.
  let first := seek code dest code.length s.pc
  let later := if first == some s.pc then seek code dest code.length (s.pc+1) else none
  let mut failed : Fault := s!"no loop head after PC {s.pc}"
  let mut initial : Option String := none
  let mut mismatch : Option String := none
  let mut matched := false
  -- The open slots of the loops around this one that some way here waits for.
  let mut waits := if first.isSome then some [] else none
  -- A guard's landing pad may be followed by a long stack setup. Try
  -- the next destination first if this stack has the wrong height.
  let pads := first.toList ++ later.toList
  let wrongHeight := (hints.lookup h.i).any (·.length != s.tags.length)
  let adjacent := first == some s.pc && later == some (s.pc+1)
  for head in (if wrongHeight || adjacent then pads.reverse else pads) do
    let (b,t) ← match span w code s (some head) (h.xs.head?.map w.atN) with
      | .ok r => pure r
      | .error e =>
        failed := e
        waits := do return (← waits) ++ (← e.waits)
        continue
    -- A span can stop at a shared jump before it reaches the proposed
    -- label. Cross that jump before assigning any loop binders.
    if t.pc != head && l.sites.get t.pc == some 0 then continue
    let cache := if built then none else residentCopy code t
    let t := (cache.map Prod.snd).getD t
    let n := (w.low.takeWhile (avoids (h.ids ++ binds))).length
    let known := steadyWords n t.mem
    let known := if built then remember flat known else known
    let base := 2^256 + 1024*t.pc
    let slotOf (r : Nat) : Option Nat := if base ≤ r && r < base+1024 then some (r-base) else none
    -- The word that says whether a turn leaves is read by nothing in the code.
    let some start := heads g w n t.tags ((h.ids.zip (h.start::h.xs)).filter fun x => h.flag != some x.1)
      | failed := s!"no head state at PC {t.pc}, {OrderedText.state t}"
        waits := none
        continue
    let mut start := start
    if let some row := hints.lookup h.i then
      match start.suggest w h row with
      | .ok preferred =>
        matched := true
        start := preferred
      | .error why => mismatch := mismatch <|> some s!"at PC {t.pc}, {why}"
    let mut left := [start]
    -- Names for a slot that no failure asked for. They wait until none is left
    -- of a slot that one did, since a wrong name there can be all that failed.
    let mut guesses := []
    for _ in [:Heads.limit] do
      if left.isEmpty then (left,guesses) := (guesses.take 1,guesses.drop 1)
      let now::more := left | break
      left := more
      let mut mem := known
      -- Each turn that leaves less in memory has the head tried again.
      for _ in [:known.length+1] do
        let j : CState := ⟨t.pc,now.tags base,mem⟩
        if now.open?.isNone && !headOk g w h binds t j || built && !j.tags.all flat then
          failed := s!"no head state at PC {t.pc}, {OrderedText.state t}"
          break
        match turn (cache.map Prod.fst) j with
        | .error e =>
          if e.final then .error e
          initial := initial <|> some e.said
          failed := e
          let own := (e.waits.getD []).filterMap slotOf
          if let some k := own.head? then left := now.pick k ++ left
          else if let some rs := e.waits then waits := waits.map (· ++ rs)
          else if let some k := now.open? then
            let next := match e.ends with
              | none => now
              | some (stack,to) => now.narrow base (fun a t => ((h.i,h.up)::to).any fun p =>
                  residue g w p a t || (Tag.is (w.atN p.1) == t && operands g w [a] [p.2])) stack
            if next.slots == now.slots then guesses := guesses ++ now.pick k
            else left := next.settle.toList ++ left
          else waits := none
          break
        | .ok (inner,y) =>
          unless inner.lost.isEmpty do
            mem := mem.filter (!inner.lost.contains ·)
            continue
          if let some k := now.open? then
            -- A turn can pass a carry through unchanged. The continuation
            -- still refers to it by the loop binder, even if the first
            -- value remains live. Try the binder before the original name.
            left := now.pick k ++ left
            break
          let next ← rest y
          return {next with spans := (l.key s,b)::inner.spans ++ next.spans, joins := (l.key t,j)::inner.joins ++ next.joins}
    unless left.isEmpty && guesses.isEmpty do
      failed := {failed with said := s!"no head state for the loop at PC {t.pc} among the first {Heads.limit}, the last one: {failed.said}"}
      waits := none
  let said := initial.getD failed.said
  -- A guard landing pad can disagree with a hint accepted at the actual
  -- loop head. Backtracking to that pad does not invalidate the hint.
  let said := match mismatch with
    | some m => if matched then said else s!"{said} (head hint rejected: {m})"
    | none => said
  failed := {said, waits}
  -- A guard that ends in shared code goes back from there first.
  let some (xs,u) := cross w code l s none | .error failed
  if u.pc == s.pc then .error failed
  let next ← headed hints g w code l h binds built u turn rest
  return {next with spans := xs ++ next.spans}

/-- The first PC from `s` on at which `is` holds and that `rule` allows. A
    span goes through other writes of memory, so each is tried. -/
partial def placeAt {α : Type} (w : Witness) (code : List Nat) (l : Layout) (focus : Option Nat) (what : String)
    (is : Nat → Bool) (rule : CState → Option α) (s : CState) : Except Fault (Spans × α) := do
  let bs := drop s.pc code
  let last := s.pc + width bs.length bs
  let mut pc := s.pc
  for _ in [:code.length] do
    if pc > last then break
    let some q := seek code is (last+1-pc) pc | break
    if q > last then break
    -- The consuming effect distinguishes a named expression from an
    -- equal literal. Include it in the span's bounded search.
    if let .ok (b,t) := if q == s.pc then .ok (⟨0,[]⟩,s) else
        span w code s (some q) focus (takes := fun t => (rule t).isSome) then
      if let some x := rule t then return ([(l.key s,b)],x)
    let some (_,r) := opcode code q | break
    pc := r
  let some (xs,u) := cross w code l s none | throw s!"{what} from PC {s.pc} on, {OrderedText.state s}"
  let (ys,x) ← placeAt w code l focus what is rule u
  return (xs ++ ys,x)

private def findTableTurn (g : Nodes) (w : Witness) (code : List Nat) (l : Layout) (r : Resident) (back : CState) :
    Flow → List Nat → CState → Except Fault Discovery
  | .read (.data xs i) j p,fs,s => do
    let (f,u) ← placeAt w code l (some (w.atN i)) "resident table" (residentStart code)
      (fun t => residentAt g w code t fs xs i j r) s
    let next ← findTableTurn g w code l r back p (kept g [j] fs) u
    return {next with spans := f ++ next.spans}
  | .next js ys,_,s => do
    let (f,t) ← reach w code l s
    unless ends g w code t back js ys do .error (unlike t back js ys "resident table turn")
    return {spans := f}
  | _,_,_ => throw "effect inside a resident table turn"

/-- The same for an instruction. -/
def place {α : Type} (w : Witness) (code : List Nat) (l : Layout) (focus : Option Nat) (what : String)
    (op : EVM.Instr → Bool) : (CState → Option α) → CState → Except Fault (Spans × α) :=
  placeAt w code l focus what fun pc => (opcode code pc).any (op ·.1)

/-- The instruction that takes the bytes of an open buffer. None does at the
    end of one that is closed (`passed`). -/
private def Out.op : Out → EVM.Instr
  | .ret => EVM.ofStock .ret
  | .revert => EVM.ofStock .revert
  | .log ts => .log ts.length
  | .hash _ => EVM.ofStock .keccak
  | .ask q _ => q.op
  | .close => EVM.ofStock .jumpdest

/-- From `s` to where `o` takes the region that ends at node `stop`, and the
    state after it unless the run ends there. -/
private def passed (g : Nodes) (w : Witness) (code : List Nat) (l : Layout) (base : Nat) (over : Option (Nat × Nat)) (f : Front)
    (stop size : Nat) (fs : List Nat) (o : Out) (s : CState) : Except Fault (Spans × Option CState) := do
  let takes (ids : List Nat) (lies : CState → Tag → Tag → Bool) (s : CState) : Except Fault (Spans × Option CState) := do
    -- The last of all the words it takes, not of the length alone, which can
    -- stand for a constant from long before them.
    let (xs,t) ← place w code l (ids.map w.atN).max? s!"no {repr o} of node {size} bytes" (· == o.op)
      (fun t => if o.check g w code (lies t) (elem · fs) t fun _ => true then some t else none) s
    let some u := o.leads g w code (lies t) (elem · fs) t | return (xs,none)
    let some u := shut u | throw s!"a word on the stack at PC {u.pc} is of the open buffer, {OrderedText.state u}"
    return (xs,some u)
  if o == .close then
    let some u := shut s | throw s!"a word on the stack at PC {s.pc} is of the open buffer, {OrderedText.state s}"
    return ([],some u)
  if over.isNone then return ← takes (size::f.lead.words) (fun t => atLit (f.lead.lies g w base stop size t)) s
  let mut s := s
  let mut spans := []
  for (x,p) in (f.lead.words.zip f.places).reverse do
    let (xs,t) ← place (α := CState) w code l ([x,p].map w.atN).max? s!"no write of node {x} before the bytes" (fun i => i == EVM.ofStock .mstore || i == .dup 1)
      (putFront g w code base p x 0) s
    spans := spans ++ xs
    s := t
  let (xs,u) ← takes [f.off,size] (fun _ a l => operands g w [a,l] [f.off,size]) s
  return (spans ++ xs,u)

/-- What `Grow.check` asks of the counts of loops, before any code is looked at:
    the search for a head state would lose which count it is. -/
def uncounted (g : Nodes) (inner : Bool := false) : Grow → List Nat → Option String
  | .read _ j p,fs | .look _ j p,fs | .said _ j p,fs | .peek _ _ _ _ j p,fs => uncounted g inner p (kept g [j] fs)
  | .require i _ p,fs => uncounted g inner p (learnt g true i fs)
  | .fork i a b,fs => uncounted g inner a (learnt g true i fs) <|> uncounted g inner b (learnt g false i fs)
  | .write _ _ _ p,fs | .put _ _ p,fs | .poke _ _ _ _ _ p,fs | .under _ _ p,fs | .bytes _ _ _ _ p,fs | .raw _ _ _ p,fs | .part _ _ _ _ p,fs | .reply _ _ _ _ p,fs
  | .clear _ p,fs => uncounted g inner p fs
  | .loop h _ pace a p,fs =>
    let c := bare g
    let most := atMost c fs h.count
    let first := "check it first, as in `Core.req (decide (n < 2^64)) []`"
    if !(pace.free || few c fs h.count) then some s!"a loop that writes a list ends at a count the path knows nothing of: {first}"
    else if pace.room != 0 && most > (if inner then 2^64 else 2^160) then
      some s!"a loop {if inner then "in a turn of another " else ""}adds to a list up to a count that is not known to be small: {first}"
    -- What the turns of all loops add, one in another, has to fit the memory.
    else if most * pace.room > 2^240 then
      some s!"the turns of loops in loops can add more to a list than memory has room for. The count of each has to be small: {first}"
    else uncounted g true a (kept g h.ids fs) <|> uncounted g inner p (kept g h.ids fs)
  | .built _ _ wide b _ o p,fs => (if wide.any fun w => !few (bare g) fs w.count then
      some "two lists grow in a loop up to a count the path knows nothing of: check it first, as in `Core.req (decide (n < 2^64)) []`" else none) <|>
    uncounted g inner b fs <|> uncounted g inner p (kept g (b.binds ++ o.binds) fs)
  | .take _ _ o p,fs => uncounted g inner p (kept g o.binds fs)
  | .done _,_ | .next _ _,_ | .leave _ _,_ | .relay _,_ => none

/-- `discover` while a buffer is open from `base` on, where `stop` has the
    nodes of the ends and `over` what it lies on. `fin` goes on from the state in which
    the bytes are complete. -/
partial def grown (hints : HeadHints) (g : Nodes) (w : Witness) (code : List Nat) (l : Layout) (base : Nat)
    (fin : List Nat → Stop → Nat → CState → Except Fault Discovery) (over : Option (Nat × Nat)) :
    Grow → List Nat → Stop → CState → Option Turn → (parents : List (Nat × Option (Nat × Nat)) := []) → Except Fault Discovery
  | p,fs,stop,s,turn,parents => do
    let c := bare g
    let on (xs : Spans) (p : Grow) (fs : List Nat) (stop : Stop) (s : CState) := do
      let next ← grown hints g w code l base fin over p fs stop s turn parents
      return {next with spans := xs ++ next.spans}
    let to (i : Nat) := reach w code l s (some (w.atN i))
    let write (what : String) (op : Tarn.Instr) (ids : List Nat) := place (α := CState) w code l (ids.map w.atN).max? what (fun i => i == EVM.ofStock op || i == .dup 1)
    let known (len : Nat) : Except Fault Unit := do
      unless elem len fs do throw s!"node {len} says how many bytes to copy, and no test before the copy leaves it below 2^64"
    let within (d i n a : Nat) : Except Fault Unit := do
      let up : Stand := ⟨over,0,parents⟩
      unless up.cell g base fs stop d a i n do
        .error {said := s!"nothing on the way says that word {i} is one of the {n} of the table", final := true}
    let back (what : String) (head : CState) (goal : Stop) (js ys : List Nat) : Except Fault Discovery := do
      unless comes g stop.top goal.top js ys && heirs (comes g · · js ys) stop.low goal.low do
        throw s!"{what} with other bytes than node {goal.top} says"
      let (xs,t) ← reach w code l s
      let (held,lost) := head.mem.partition fun s => memSub [s] t.mem
      unless endsB g w stop goal code t {head with mem := held} js ys do .error (unlike t head js ys what)
      return {spans := xs, lost}
    match p with
    | .done size => fin fs stop size s
    | .read q@(.data _ i) j p => do
      let (xs,u) ← placeAt w code l (some (w.atN i)) "read of a table" (dataStart code) (loadB g w stop code base fs · q j) s
      on xs p (readFacts g q j fs) stop u
    | .read q j p => do
      let (xs,t) ← reach w code l s
      let some u := loadB g w stop code base fs t q j | .error (halted code t s!"read {repr q} at PC {t.pc} with a buffer open")
      on xs p (kept g [j] fs) stop u
    | .look q j p => do
      let (xs,t) ← reach w code l s (q.args.head?.map w.atN)
      let some u := lookB g w stop code t q j | .error (halted code t s!"question {repr q} at PC {t.pc} with a buffer open")
      on xs p (kept g [j] fs) stop u
    | .said off j p => do
      let (xs,t) ← reach w code l s (some (w.atN off))
      let some u := sayB g w stop code base t off j | throw s!"copy of a reply at PC {t.pc} with a buffer open"
      on xs p (kept g [j] fs) stop u
    | .require i data p => do
      let (xs,t) ← to i
      let some (u,v) := fork g w code t i | .error (stopped code t s!"guard {i} at PC {t.pc}, {OrderedText.state t}")
      let (ys,r) ← reach w code l v
      unless reverts w code r data do .error (stopped code r s!"revert payload at PC {r.pc}")
      on (xs ++ ys) p (learnt g true i fs) stop u
    | .fork i a b => do
      let (xs,t) ← to i
      let some (u,v) := fork g w code t i | .error (stopped code t s!"condition {i} at PC {t.pc}, {OrderedText.state t}")
      let yes ← on xs a (learnt g true i fs) stop u
      let no ← on [] b (learnt g false i fs) stop v
      -- What follows the last hand-over is in one of the two.
      return {no with spans := yes.spans ++ no.spans, joins := yes.joins ++ no.joins, lost := yes.lost ++ no.lost,
                      methods := yes.methods ++ no.methods, calls := yes.calls ++ no.calls}
    | .write temp x y p => do
      let (xs,t) ← reach w code l s (some (max (w.atN x) (w.atN y)))
      let some u := store g w code t temp x y | .error (stopped code t s!"write at PC {t.pc}")
      on xs p fs stop u
    | .put x stop' p => do
      let (xs,t) ← write s!"no write of node {x} to the buffer" .mstore [x,stop.top] (putWord g w code base stop.top stop' x 0) s
      on xs p fs {stop with top := stop'} t
    | .peek d i n a j p => do
      within d i n a
      let (xs,u) ← place (α := CState) w code l (some (w.atN a)) s!"no read of word {i} of a table" (· == EVM.ofStock .mload) (peekAt g w stop code a j) s
      on xs p (kept g [j] fs) stop u
    | .poke d i n a x p => do
      within d i n a
      let (xs,t) ← write s!"no write of node {x} to word {i} of a table" .mstore [x,a] (pokeAt g w code base a x 0) s
      on xs p fs stop t
    | .under x stop' p => do
      let some at_ := stop.low | throw s!"node {x} goes to a list that does not grow here"
      let (xs,t) ← write s!"no write of node {x} to the list under the buffer" .mstore [x,at_] (putUnder g w code base at_ stop' x) s
      on xs p fs {stop with low := some stop'} t
    | .bytes off len last stop' p => do
      known len
      let (xs,t) ← write s!"no copy of node {len} bytes to the buffer" .mstore [off,len,last] (putBytes g w code base stop.top stop' off len last) s
      on xs p fs {stop with top := stop'} t
    | .raw off len stop' p => do
      if base != 0 then known len
      let (xs,t) ← write s!"no plain copy of node {len} bytes to the buffer" .cdcopy [stop.top,off,len] (putRaw g w code base stop.top stop' off len 0 0) s
      on xs p fs {stop with top := stop'} t
    | .part n x y stop' p => do
      let (xs,t) ← write s!"no write of {n} bytes of node {x} to the buffer" .mstore [y,stop.top] (putPart g w code base stop.top stop' n x y 0) s
      on xs p fs {stop with top := stop'} t
    | .reply full len last stop' p => do
      known len
      let what := s!"no copy of node {len} bytes of the reply to the buffer"
      let put := putReply g w code base stop.top stop' full len last
      let (xs,t) ← if full then write what .mstore [len,last] put s
        else place (α := CState) w code l ([len].map w.atN).max? what (· == EVM.Instr.retcopy) put s
      on xs p fs {stop with top := stop'} t
    | .loop h at_ pace body rest => do
      let suffix := (l.way w code base).suffix
      if suffix.isSome && zeroTurn g h stop.top at_ pace body && few c fs h.count then
        if let .ok (xs,t) := placeAt w code l (some (w.atN h.count)) "zero fill"
            (fun pc => opcode code pc == some (.dup 2,pc+1)) (zeroCopy g w code suffix base stop h) s then
          return ← on xs rest (filledFacts g h fs) {stop with top := at_} t
      let head : Stop := {stop with top := at_, low := stop.low.map h.heir}
      unless stop.leads head g h body.binds pace do throw s!"the end of the buffer in the loop of word {h.i}"
      headed hints g w code l h body.binds true s (fun _ j => do
        let (f,u) ← reach w code l j (some (w.atN h.test))
        let some (x,y) := loopFork g w code u h.test | .error (stopped code u s!"loop test at PC {u.pc}, {OrderedText.state u}")
        let inner ← grown hints g w code l base fin over body (h.test :: tallied g h (kept g h.ids fs)) head x (some ⟨head.after pace,0,turned w h j,head,y,settles w h.js body.binds y⟩) parents
        return ({inner with spans := f ++ inner.spans},y)) fun y => on [] rest (tallied g h (kept g h.ids fs)) head y
    | .next js ys => do
      let some q := turn | throw "a turn ends outside a loop"
      back "end of a turn" q.head q.last js ys
    | .leave js ys => do
      let some q := turn | throw "a turn leaves outside a loop"
      unless q.free do throw s!"the state after the loop goes by a word of a turn, {OrderedText.state q.past}"
      back "way out of a loop" q.past q.at_ js ys
    | .built start room wide b f out p => do
      if wide.isNone && f.across then
        unless b.suffix do throw "a suffix may only append to its list"
        return ← grown hints g w code l base (fun _ stop' size t => do
          let (xs,u) ← passed g w code l base over f stop'.top size fs out t
          let some u := u | return {spans := xs}
          on xs p (kept g out.binds fs) stop u) over b fs stop s none parents
      let end_ := wide.elim stop.top (·.roof)
      if let some ⟨roof,each,count⟩ := wide then
        if stop.low.isSome then throw "a list grows under another that lies on one"
        unless reserved c roof stop.top each count do throw s!"node {roof} does not leave room for a list that grows under another"
      unless beyond c start end_ (32*room) do throw s!"bytes at node {start} do not start behind those that are open"
      unless s.tags.all flat do throw s!"a word on the stack at PC {s.pc} is of the open buffer, {OrderedText.state s}"
      grown hints g w code l base (fun fs' stop' size s => do
        let (ys,u) ← passed g w code l base (some (end_,room)) f stop'.top size fs' out s
        let some u := u | return {spans := ys}
        let stop ← if wide.isNone then pure stop else
          match stop'.low with
          | some l => pure (l : Stop)
          | none => throw "a list is lost under another"
        on ys p (kept g out.binds fs') stop u) (some (end_,room)) b fs {top := start, low := wide.map fun _ => stop.top} {s with mem := remember flat s.mem} none
          (if wide.isSome then [] else (stop.top,over) :: parents)
    | .take f size out p => do
      let some (last,origin) := Stand.range ⟨over,0,parents⟩ stop f.span.1 f.span.2 | throw "the lists do not touch"
      let mut last := last
      let mut s := s
      let mut writes := []
      for (x,end_) in f.extra do
        let (xs,t) ← place (α := CState) w code l ([last,x].map w.atN).max? s!"no suffix write of node {x}"
          (· == EVM.ofStock .mstore) (trailWord g w code base last end_ x) s
        writes := writes ++ xs
        s := t
        last := end_
      let (xs,u) ← passed g w code l base origin f last size fs out s
      let some u := u | return {spans := writes ++ xs}
      on (writes ++ xs) p (kept g out.binds fs) stop u
    | .relay ok => do
      let (xs,t) ← reach w code l s
      unless relays code t ok do .error (halted code t s!"relay at PC {t.pc}")
      return {spans := xs}
    | .clear stop' p => do
      unless Stand.starts ⟨over,0,parents⟩ g base stop' do throw s!"node {stop'} is not where the bytes start"
      on [] p fs {stop with top := stop'} {s with mem := remember flat s.mem}

private partial def linearSteps (p : Flow) : Nat :=
  match p.rest? with
  | none => 0
  | some t => 1 + linearSteps t

private partial def discoverWith (hints : HeadHints) (a : Entry) (w : Witness) (code : List Nat) (l : Layout) (role : Option Role) :
    Flow → CState → Option CState → (turn : Option (CState × Option (Nat × CState)) := none) → (fs : List Nat := []) → (entered : Bool := false) →
      Except Fault Discovery
  | p,s,goal,turn,fs,entered => do
    if let (some .opening,.pass,none,none) := (role,p,goal,turn) then return {exit := some s}
    if let some (.suspend pc) := role then
      if goal.isNone && turn.isNone then
        -- Follow any local helper calls before the proposed boundary.
        if let .ok (xs,t) := reach w code l s then
          if t.pc == pc then return {spans := xs, exit := some t, remaining := some (linearSteps p)}
    if let some (.caller base params steps) := role then
      if Sharing.begins base p then
        let rec past : Nat → Flow → Flow
          | 0,p => p
          | n+1,p => past n (p.onto true)
        let args := (List.range params).filterMap fun k => match past k p with | .alias y _ _ => some y | _ => none
        let (f,t) ← reach w code l s (args.map w.atN).max?
        let .lit _ :: .lit back :: tags := t.tags | throw s!"no call at PC {t.pc}, {OrderedText.state t}"
        let u : CState := ⟨back,tags.drop params,[]⟩
        let after := past (params+steps) p
        let bound := p.binds.take (p.binds.length - after.binds.length)
        let next ← discoverWith hints a w code l role after u goal turn (kept a.nodes bound fs)
        return {next with spans := f ++ next.spans, calls := (t,u) :: next.calls}
    let onward (xs : Spans) (u : CState) := do
      let next ← discoverWith hints a w code l role p u goal turn fs true
      return {next with spans := xs ++ next.spans}
    -- The head of a loop can stand right before a JUMP into shared code, so
    -- `headed` looks for it first and crosses by itself.
    let shared := if p matches .built .. | .loop .. then none else cross w code l s goal
    if let some (xs,u) := shared then
      unless p matches .method .. do
        match p,onward xs u with
        -- A word can have its name before the JUMP as well.
        | .alias ..,.error e => if e.final then .error e
        | _,r => return ← r
    if let some names := landing p then
      return ← land a.nodes w code l s goal names
    if let .built base start b xs o p := p then
      if let some why := uncounted a.nodes false b fs then .error {said := why, final := true}
      let some t := begin a.nodes base start s | throw s!"the buffer from byte {base} on at PC {s.pc}, {OrderedText.state s}"
      return ← grown hints a.nodes w code l base (fun fs stop size s => do
        let (f,u) ← passed a.nodes w code l base none {lead := xs} stop.top size fs o s
        let some u := u | return {spans := f}
        let next ← discoverWith hints a w code l role p u goal turn (kept a.nodes o.binds fs)
        return {next with spans := f ++ next.spans}) none b fs start t none
    if let .read q@(.data _ i) j p := p then
      let (f,u) ← placeAt w code l (some (w.atN i)) "read of a table" (dataStart code) (reads a.nodes w code · fs q j) s
      let next ← discoverWith hints a w code l role p u goal turn (kept a.nodes [j] fs)
      return {next with spans := f ++ next.spans}
    let c := bare a.nodes
    let stop (what : String) (p : Nat → Bool) : Except Fault (Option Nat) := do
      let some pc := seek code p code.length s.pc | throw s!"no {what} after PC {s.pc}"
      return some pc
    -- Whether what is next reads its words from this state. The end of a turn
    -- is not asked: its head state is a guess too, and mostly a wrong one.
    let takes (t : CState) : Bool := match p with
      | .require i .. | .choose i .. | .branch i .. => (fork a.nodes w code t i).isSome
      | .read q j _ => (reads a.nodes w code t fs q j).isSome
      | .write temp x y _ => (store a.nodes w code t temp x y).isSome
      | .log d ts _ => (record a.nodes w code t d ts).isSome
      | .look q j _ => (look a.nodes w code t q j).isSome
      | .code i off js _ => (codeCopy a.nodes w code t i off js).isSome
      | .reply i j _ => (copy a.nodes w code t i j).isSome
      | .closed pc xs j p => (callStep a.nodes w code t pc xs j p).isSome
      | .ask q x j _ => (ask a.nodes w code t q x j (elem · fs)).isSome
      | .create v salt x j _ => (make a.nodes w code l.image t v salt x j).isSome
      | .revert x => raises a.nodes w code t x
      | .destroys i => destroys a.nodes w code t i
      -- RETURN also has a literal on top. Only a real jump can defer
      -- checking the returned words to another span.
      | .finish xs => finish a.nodes w code t xs || (jump t).any (pass code t)
      | _ => true
    let (b,t) ← match p with
      | .method .. | .loop .. | .alias .. | .built .. => pure (⟨0,[]⟩,s)
      | .closed pre xs .. =>
        let n := 32 * xs.length
        let start pc := (inputCopy code ⟨pc,[],[]⟩).isSome || [0,3].any fun z =>
          let (at_,steps) := match pre with
            | .words p =>
              let b := wideCall p n
              (pc+(23+4*b),closedCode p n b (pc+(23+4*b+z)) z)
            | .slice p => (pc+27,sliceCode p (pc+(27+z)) z)
            | .probe p len => (pc,probeCode p len)
          isRoom code at_ z && steps.all fun (k,i,n) => opcode code (pc+k) == some (EVM.ofStock i,pc+n)
        span w code s (← stop "closed precompile" start) (takes := takes)
      | .ask q x .. =>
        let start pc := match x with
          | .tail .. => opcode code pc == some (EVM.ofStock .mstore,pc+1) &&
            opcode code (pc+1) == some (EVM.ofStock .cdcopy,pc+2) && opcode code (pc+2) == some (q.op,pc+3)
          | _ => (x.copied code pc).any fun pc => opcode code pc == some (q.op,pc+1)
        -- The last of its operands: two calls may take turned sums.
        span w code s (← stop "call" start) ((q.args ++ x.args).map w.atN).max? (takes := takes)
      | .create _ salt x .. =>
        let start pc := (x.start code pc).any fun pc => opcode code pc == some (createOp salt,pc+1)
        span w code s (← stop "creation" start) ((focusId p).map w.atN) (takes := takes)

      | _ => span w code s (if p matches .pass then goal.map (·.pc) else none) ((focusId p).map w.atN)
              (goal.isNone && p matches .buffer ..) takes
    let rest ← match p with
      | .built .. => throw "a buffer of any length is not handled here"
      | .method p => do
        -- `checkFrom` forgets `fs` here, and a block has no marks: where what
        -- follows needs one of them, `carve` makes one block of both parts.
        let inner ← discoverWith hints a w code l role p s goal turn fs
        return {inner with methods := s :: inner.methods}
      | .require i data p => do
        let some (u,v) := fork a.nodes w code t i | .error (stopped code t s!"guard {i} at PC {t.pc}, {OrderedText.state t}")
        let (f,r) ← reach w code l v
        unless reverts w code r data do .error (stopped code r s!"revert payload at PC {r.pc}")
        let next ← discoverWith hints a w code l role p u goal turn (learn c 16 true i fs)
        pure {next with spans := f ++ next.spans}
      | .revert x => do
        unless raises a.nodes w code t x do .error (halted code t s!"revert at PC {t.pc}, {OrderedText.state t}")
        pure {}
      | .choose i y n => do
        let some (u,v) := fork a.nodes w code t i | .error (stopped code t s!"condition {i} at PC {t.pc}, {OrderedText.state t}")
        let yes ← discoverWith hints a w code l role y u goal turn (learn c 16 true i fs)
        let no ← discoverWith hints a w code l role n v (goal <|> yes.exit) turn (learn c 16 false i fs)
        pure {spans := yes.spans ++ no.spans, joins := yes.joins ++ no.joins, lost := yes.lost ++ no.lost,
              exit := yes.exit <|> no.exit, others := yes.others ++ no.others,
              methods := yes.methods ++ no.methods, calls := yes.calls ++ no.calls}
      | .read q j p => do
        let some u := reads a.nodes w code t fs q j | .error (stopped code t s!"read {repr q} at PC {t.pc}, {OrderedText.state t}")
        discoverWith hints a w code l role p u goal turn (cond q.narrow (address c j (kept a.nodes [j] fs)) (kept a.nodes [j] fs))
      | .write temp x y p => do
        let some u := store a.nodes w code t temp x y | .error (stopped code t s!"write at PC {t.pc}")
        discoverWith hints a w code l role p u goal turn fs
      | .log d ts p => do
        let some u := record a.nodes w code t d ts | .error (stopped code t s!"log at PC {t.pc}")
        discoverWith hints a w code l role p u goal turn fs
      | .branch i y n p => do
        let some (u,v) := fork a.nodes w code t i | .error (stopped code t s!"fork at PC {t.pc}")
        -- The arm after the JUMPI jumps to the join, and the other one can
        -- fall into it.
        let arm (yes : Bool) (goal : Option CState) :=
          if yes then discoverWith hints a w code l role y u goal turn (learn c 16 true i fs)
          else discoverWith hints a w code l role n v goal turn (learn c 16 false i fs)
        let first := u.pc == t.pc+1
        -- A method that is asked for alone does not come to the join.
        let one ← arm first none
        let (first,left) ← if one.exit.isSome then pure (first,one) else pure (!first,← arm (!first) none)
        let some j := left.exit | throw "missing join"
        let mut failed : Option Fault := none
        let mut later : Option Fault := none
        -- A word that is open has to get a name wherever the paths meet. With one
        -- each join is tried again, so nothing is left out.
        let named (e : Fault) : Except Fault Unit := if e.final || e.waits.any (!·.isEmpty) then .error e else .ok ()
        for (j,again) in (j,false)::left.others.map (·,true) do
          let arms : Except Fault (Discovery × Discovery) := do
            -- A way inside the arm may have to leave the words as `j` has them.
            return (← if again then arm first (some j) else pure left,← arm (!first) (some j))
          match arms with
          | .error e =>
            named e
            failed := (failed.map (·.or e)).getD e
          | .ok (left,right) =>
            match discoverWith hints a w code l role p j goal turn (kept a.nodes (y.binds ++ n.binds) fs) with
            | .error e =>
              named e
              later := (later.map (·.or e)).getD e
            | .ok tail =>
              let (yes,no) := cond first (left,right) (right,left)
              return {tail with spans := (l.key s,b)::left.spans ++ right.spans ++ tail.spans,
                                methods := yes.methods ++ no.methods ++ tail.methods,
                                joins := (l.key t,j)::(left.joins ++ right.joins ++ tail.joins),
                                lost := left.lost ++ right.lost ++ tail.lost}
        -- Where both arms come to a join, what fails is behind it.
        .error (match later,failed with | some e,some e' => e.or e' | some e,none | none,some e => e | none,none => {said := "missing join"})
      | .pass => do
        let at_ := goal.map (·.pc)
        if let (some (.region link),.is r :: _) := (role,t.tags) then
          if r == link then return {spans := [(l.key s,b)], exit := some (cut t.pc t.tags)}
        let j ← if at_ == some t.pc || at_ == some 0 then pure (cut t.pc t.tags) else
          let some j := jump t | throw s!"jump at PC {t.pc}"
          pure j
        unless goal.all fun g => g.tags.isEmpty || g == j do
          .error {said := s!"another stack at the join at PC {t.pc}, {OrderedText.state j}", waits := goal.bind (parting w [] t.tags j.tags ·.tags)}
        pure {exit := some j}
      | .closed pc xs j p => do
        let some (ids,u) := callStep a.nodes w code t pc xs j p | .error (halted code t s!"precompile {pc.addr} at PC {t.pc}, {OrderedText.state t}")
        discoverWith hints a w code l role (afterClosed pc p) u goal turn (kept a.nodes ids fs)
      | .ask q x j p => do
        let some u := ask a.nodes w code t q x j (elem · fs) | .error (halted code t s!"call {repr q} at PC {t.pc}, {OrderedText.state t}")
        discoverWith hints a w code l role p u goal turn (kept a.nodes [j] fs)
      | .create v salt x j p => do
        let some u := make a.nodes w code l.image t v salt x j | .error (halted code t s!"creation at PC {t.pc}, {OrderedText.state t}")
        discoverWith hints a w code l role p u goal turn (address c j (kept a.nodes [j] fs))
      | .look q j p => do
        let some u := look a.nodes w code t q j | .error (stopped code t s!"question {repr q} at PC {t.pc}, {OrderedText.state t}")
        discoverWith hints a w code l role p u goal turn (kept a.nodes [j] fs)
      | .code i off js p => do
        let some u := codeCopy a.nodes w code t i off js | .error (halted code t s!"copy of code at PC {t.pc}, {OrderedText.state t}")
        discoverWith hints a w code l role p u goal turn (kept a.nodes js fs)
      | .destroys i => do
        unless destroys a.nodes w code t i do .error (stopped code t s!"SELFDESTRUCT at PC {t.pc}, {OrderedText.state t}")
        pure {}
      | .reply i j p => do
        let some u := copy a.nodes w code t i j | .error (halted code t s!"copy of a reply at PC {t.pc}, {OrderedText.state t}")
        discoverWith hints a w code l role p u goal turn (kept a.nodes [j] fs)
      | .relay ok => do
        unless relays code t ok do .error (halted code t s!"relay at PC {t.pc}")
        pure {}
      | .loop h body rest => do
        return ← headed hints a.nodes w code l h body.binds false s (fun cache j => do
          let (f,u) ← reach w code l j (some (w.atN h.test))
          let some (x,y) := loopFork a.nodes w code u h.test | .error (stopped code u s!"loop test at PC {u.pc}, {OrderedText.state u}")
          let inner ← match cache with
            | some r => findTableTurn a.nodes w code l r (turned w h j) body (kept a.nodes h.ids fs) x
            | none => discoverWith hints a w code l role body x none (some (turned w h j,h.flag.map (·,y))) (kept a.nodes h.ids fs)
          return ({inner with spans := f ++ inner.spans},y)) fun y =>
            discoverWith hints a w code l role rest y goal turn (kept a.nodes h.ids fs)
      | .alias y j p => do
        -- No instruction says where. Take the first place that leads on, and
        -- as the checker does, the first slot there.
        let bs := drop s.pc code
        let stopAt := s.pc + width bs.length bs
        let mut failed : Option Fault := none
        let mut pc := s.pc
        for _ in [:code.length] do
          if pc > stopAt then break
          if pc == s.pc && entered then
            pc := pc+1
            continue
          let here := if pc == s.pc then .ok (⟨0,[]⟩,s) else span w code s (some pc) (some (w.atN y))
          if let .ok (b,t) := here then
            for u in rename a.nodes w t y j do
              match discoverWith hints a w code l role p u goal turn (kept a.nodes [j] fs) with
              | .ok next => return if pc == s.pc then next else {next with spans := (l.key s,b)::next.spans}
              | .error e =>
                if e.final || e.waits.any (!·.isEmpty) then .error e
                failed := (failed.map (·.or e)).getD e
          let some (_,q) := opcode code pc | break
          pc := q
        .error (failed.getD {said := s!"node {y} has no slot after PC {s.pc}, {OrderedText.state s}", waits := some (s.tags.filterMap gap?)})
      | .next js ys => do
        let some (j,past) := turn | throw "a turn ends outside a loop"
        let j := match past with
          | some (_,b) => cond (isNum c (ys.headD 0) 1) b j
          | none => j
        let (held,lost) := j.mem.partition fun s => memSub [s] t.mem
        unless ends a.nodes w code t {j with mem := held} js ys do .error (unlike t j js ys "end of a turn")
        pure {lost}
      | .buffer dyn xs => do
        unless counted a.nodes w code t dyn xs do .error (halted code t s!"buffer at PC {t.pc}")
        pure {}
      | .arg i j p => do
        let some u := arg w code t l.image i j | .error (halted code t s!"argument {i} at PC {t.pc}, {OrderedText.state t}")
        discoverWith hints a w code l role p u goal turn (kept a.nodes [j] fs)
      | .deploy xs => do
        unless installs a.nodes w code t l.image xs do .error (halted code t s!"deploy at PC {t.pc}, {OrderedText.state t}")
        pure {}
      | .finish xs => do
        if finish a.nodes w code t xs then pure {}
        else
          if let (some (.ret,_),.lit off :: .lit _ :: _) := (opcode code t.pc,t.tags) then
            .error {said := s!"return at PC {t.pc}, {OrderedText.state t}", waits := some (unpaid w t.mem off xs)}
          let some j := jump t | .error (stopped code t s!"return at PC {t.pc}, {OrderedText.state t}")
          unless pass code t j do .error (stopped code t s!"return jump at PC {t.pc}")
          let (f,r) ← reach w code l j
          unless finish a.nodes w code r xs do
            let waits := match r.tags with | .lit off :: _ => some (unpaid w r.mem off xs) | _ => none
            .error {said := s!"joined return at PC {r.pc}, {OrderedText.state r}", waits}
          pure {spans := f}
    return {rest with spans := (l.key s,b)::rest.spans}

def discover (a : Entry) (w : Witness) (code : List Nat) (l : Layout) (role : Option Role)
    (p : Flow) (s : CState) (goal : Option CState) (turn : Option (CState × Option (Nat × CState)) := none)
    (fs : List Nat := []) (entered : Bool := false) : Except Fault Discovery :=
  discoverWith [] a w code l role p s goal turn fs entered

/-- Where the body of a block goes on to its exit. A state between blocks says
    nothing of memory. -/
private partial def ended (a : Entry) (w : Witness) (code : List Nat) (l : Layout) (p : Flow) (fs : List Nat) (s : CState) :
    Option CState :=
  match p with
  | .pass => (l.next w code s).map fun t => cut t.pc t.tags
  | _ => (strides none a.nodes w l code none none true p fs s).firstM fun x => ended a w code l (p.walkNext true) x.1 x.2

/-- The blocks of `p` from `s` on, with `n` blocks after them: one that ends at
    the first `choose` between methods, those of its two ways and those of a
    fallback after them, which start at `join` with its label. Where that does not hold, as when a way needs what memory had before, `p` is one block.
    `deaf` is that a block before these makes a call. -/
private partial def carve (a : Entry) (w : Witness) (code : List Nat) (l : Layout) (p : Flow) (s : CState) (n : Nat)
    (deaf : Bool) (join : Option (CState × Nat) := none) : Option (List (Exit × Info)) :=
  let holds (b : Flow) (out : Option CState) : Bool :=
    (!deaf || b.deaf) && checkFrom none a.nodes w l code b [] s out
  let cuts := do
    let (b,i,x,y,z) ← p.door
    let t ← ended a w code l b [] s
    _root_.guard (holds b (some t))
    let (u,v) ← fork a.nodes w code t i
    let deaf' := deaf || !b.still
    let (rest,join) ← match z with
      | none => pure ([],join)
      | some z => do
        let j ← l.join t
        let rest ← carve a w code l z (cut j.pc j.tags) n deaf'
        pure (rest,some (cut j.pc j.tags,n+rest.length-1))
    let n := n + rest.length
    let no ← carve a w code l y v n deaf' join
    let yes ← carve a w code l x u (n+no.length) deaf' join
    let at_ := n + no.length
    return (.branch i (at_+yes.length-1) (at_-1),{entry := s, out := some t, deaf}) :: yes ++ no ++ rest
  let falls := do
    let .pass := p | none
    let (t,label) ← join
    _root_.guard (holds .pass (some t))
    return [(.goto label,{entry := s, out := some t, deaf})]
  cuts <|> falls <|> do
    _root_.guard (holds (p.splice .pass) none)
    return [(.stop,{entry := s, deaf})]

/-- The blocks of an entry with methods. Were those that `carve` finds not the
    entry, the kernel would say so only in Statements. The entry is one block
    then. -/
private def blocksOf (a : Entry) (w : Witness) (code : List Nat) (l : Layout) : Option (List (Exit × Info)) :=
  a.firstBlocks (carve a w code l a.body (cut 0 []) 0 false).toList <|> do
    _root_.guard (checkFrom none a.nodes w l code (a.body.splice .pass) [] (cut 0 []) none)
    a.firstBlocks [[(.stop,{entry := cut 0 []})]]

/-- What a trie has, each with its position. -/
private def entries {α : Type} (at_ : Nat → Nat := id) : Trie α → List (Nat × α)
  | .nil => []
  | .node v l r => (v.map (at_ 0,·)).toList ++ entries (at_ <| 2*· + 1) l ++ entries (at_ <| 2*· + 2) r

/-- An exit and its `Info` as a witness has them. A field with its default is
    left out. All fields are named here, so that a new one is not forgotten. -/
def renderBlock : Exit × Info → String
  | (x,⟨entry,out,goal,link,params,binds,still,low,deaf,joins⟩) =>
    let exit := match x with
      | .branch c a b => s!".branch {c} {a} {b}"
      | .goto t => s!".goto {t}"
      | .call f r ps xs => s!".call {f} {r} {ps} {xs}"
      | .stop => ".stop"
      | .back => ".back"
    let given (name : String) (there : Bool) (value : String) := if there then s!", {name} := {value}" else ""
    let some_ {α : Type} (name : String) (v : Option α) (f : α → String) := given name v.isSome s!"some {(v.map f).getD ""}"
    s!"({exit},\{entry := {OrderedText.state entry}" ++ some_ "out" out OrderedText.state ++
      some_ "goal" goal (fun (ts,m) => s!"({OrderedText.list (ts.map OrderedText.tag)},{OrderedText.list (m.map OrderedText.segText)})") ++
      given "link" (link != 0) s!"{link}" ++ given "params" (!params.isEmpty) s!"{params}" ++
      given "binds" (!binds.isEmpty) s!"{binds}" ++ given "still" still "true" ++ given "low" (!low.isEmpty) s!"{low}" ++
      given "deaf" deaf "true" ++
      some_ "joins" joins (fun t => s!"(layout [] {OrderedText.list ((entries id t).map fun (k,s) => s!"({k},{OrderedText.state s})")}).joins") ++ "})"

/-- A flat witness can describe many deployed accounts. Keep literal
    lists shallow even when their aggregate exceeds one account. Each
    chunk points at the next so kernel lookups see the original cons
    spine without reducing a chain of appends. -/
private def literalList (stem type : String) (xs : List String) : String × String := Id.run do
  if xs.length ≤ 2048 then return ("",OrderedText.list xs)
  let items := xs.toArray
  let mut defs := ""
  let mut rest := "[]"
  for i in (List.range ((items.size+255)/256)).reverse do
    let name := s!"{stem}Part{i}"
    let terms := (items.extract (256*i) (256*i+256)).toList
    defs := defs ++ s!"def {name} : List {type} := {" :: ".intercalate terms} :: {rest}\n"
    rest := name
  return (defs,rest)

private def limits := "set_option maxRecDepth 131072\nset_option maxHeartbeats 1000000"

private def witnessText (stem : String) (w : Witness) : String × String :=
  let (lowDefs,low) := literalList s!"{stem}low" "Tarn.Kernel.Node" (w.low.map OrderedText.node)
  let (midDefs,mid) := literalList s!"{stem}mid" "Tarn.Kernel.Node" (w.mid.map OrderedText.node)
  let (factsDefs,facts) := literalList s!"{stem}facts" "Tarn.Kernel.Entry" (w.facts.map OrderedText.entry)
  let (idsDefs,ids) := literalList s!"{stem}ids" "Nat" (w.ids.map toString)
  let (rewriteDefs,rewrites) := literalList s!"{stem}rewrite" "Nat" (w.rewrite.map toString)
  let (linksDefs,links) := literalList s!"{stem}links" "Nat" (w.links.map toString)
  (lowDefs ++ idsDefs ++ midDefs ++ rewriteDefs ++ factsDefs ++ linksDefs, s!"⟨{low},{ids},\n  {mid},{rewrites},\n  {facts},{links}⟩")

def render (name : String) (code : List Nat) (hex : String) (w : Witness)
    (d : Discovery) (back := 0) (image := 0) (sites : List (Nat × Nat) := []) (blocks : List (Exit × Info) := [])
    (more := "") (data : Option Nat := none) (literals := "") : String :=
  let (words,term) := witnessText "" w
  let (joinDefs,joins) := literalList "joins" "(Nat × Tarn.Kernel.CState)" (d.joins.map fun (pc,j) =>
    if j.mem.isEmpty then s!"({pc},cut {j.pc} {OrderedText.list (j.tags.map OrderedText.tag)})" else s!"({pc},{OrderedText.state j})")
  -- Tests that fail alike lead to one stub, whose span is one.
  let (spanDefs,spans) := literalList "spans" "(Nat × Tarn.Tx.DAG.Span)" (d.spans.map fun (pc,b) => s!"({pc},⟨{b.steps},{b.witness}⟩)").eraseDups
  let suffix := data.elim "" fun n => s!" (data := some {n})"
  let lists := words ++ joinDefs ++ spanDefs ++ literals
  let runtime := if hex.isEmpty then "" else s!"@[irreducible] def code : List Nat := Tarn.bytesOf {code.length} 0x{hex}\n"
  s!"namespace {name}\n{limits}\n{runtime}def states : List Tarn.Kernel.CState := {OrderedText.list (d.methods.map OrderedText.state)}\n" ++
    (if lists.utf8ByteSize ≤ 147456 then lists else "/- Witness lists. -/\n" ++ lists ++ "/- End witness lists. -/\n") ++
    s!"def witness : Witness := {term}\n" ++
    s!"def back : Nat := {back}\ndef cuts : Layout := layout {spans} {joins}{if image == 0 && sites.isEmpty then "" else s!" {image}"}{if sites.isEmpty then "" else s!" {sites}"}{suffix}\n" ++
    (if blocks.isEmpty then "" else s!"def blocks : List (Exit × Info) := {OrderedText.list (blocks.map renderBlock)}\n") ++ more ++ s!"end {name}\n"

/-- The lines `<pc> <words above the return address>` that the optimizer wrote
    for the code it shares, if it did. -/
private def sitesOf (file : String) : IO (Except String (List (Nat × Nat))) := do
  unless ← System.FilePath.pathExists file do return .ok []
  return ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty) |>.mapM fun line =>
    match (OrderedText.words line).mapM String.toNat? with
    | some [pc,n] => .ok (pc,n)
    | _ => .error s!"invalid site {line}"

/-- The effects removed by fusion or a zero fill still have source nodes.
    Recover their positions from the graph before the optimizer rewrites it,
    both for a standalone entry and for the caller of a shared region. -/
private def proposal (nodes : Nodes) (source path : String) : IO Witness := do
  let original ← IO.FS.readFile (source ++ ".graph")
  let gone := (nodes.zip (original.splitOn "\n")).zipIdx.filterMap fun ((n,line),i) =>
    if n matches .wvar _ && !line.startsWith "effect " then some i else none
  let rew := path ++ ".rewrite"
  let graph ← if ← System.FilePath.pathExists rew then IO.FS.readFile rew else pure original
  IO.ofExcept (propose nodes graph (← IO.FS.readFile (path ++ ".ir")) (← IO.FS.readFile (path ++ ".facts")) gone)

/-- The same where the nodes `rets` are numbers, with the nodes `more` after
    the others and `extra` words that no node of the source reads. The callers
    have `split` nodes in the code. -/
private def Witness.placed (w : Witness) (split : Nat) (rets : List (Nat × Nat)) (more : Nodes) (extra : Nat) : Except String Witness := do
  let mut (low,ids,mid) := (w.low.toArray,w.ids.toArray,w.mid.toArray)
  let mut (rewrite,facts,links) := (w.rewrite.toArray,w.facts.toArray,w.links.toArray)
  for (e,r) in rets do
    let old := ids.getD e 0
    mid := mid.set! (rewrite.getD e 0) (.num r)
    facts := facts.set! (links.getD e 0) (.node ⟨old,.lit 0,[]⟩)
    ids := ids.set! e low.size
    links := links.set! e facts.size
    facts := facts.push (.node ⟨low.size,.lit r,[]⟩)
    low := (low.set! old (.num 0)).push (.num r)
  for n in more do
    let t ← match n with
      | .num c => pure (Tag.lit c)
      | .word o => pure (Tag.word o)
      | _ => throw "a word on the stack of a caller is no node"
    rewrite := rewrite.push mid.size
    mid := mid.push n
    ids := ids.push low.size
    links := links.push facts.size
    facts := facts.push (.node ⟨low.size,t,[]⟩)
    low := low.push n
  -- What is below the region is there before it and after the callers: a word
  -- that is bound keeps those of the stack that come before its own, and a
  -- caller has back what reads none of them.
  let on (i : Nat) := if i < split then i else i+extra
  let words := (Array.range extra).map fun k => Kernel.Node.wvar (rewrite.size+k)
  low := low.map (Tidying.rename on)
  low := low.extract 0 split ++ words ++ low.extract split low.size
  facts := facts.map fun | .node f => .node {f with w := on f.w} | e => e
  ids := ids.map on ++ words.mapIdx fun k _ => split+k
  let (nodes,said,at_) := merge low facts ids
  return ⟨nodes.toList,at_.toList,mid.toList,rewrite.toList,said.toList,links.toList⟩

/-- What the callers have on the stack at a call, as nodes of the source. -/
private def heldBy (a : Entry) (w : Witness) (t : Tag) : Option Nat :=
  let is (p : Nat → Bool) := (List.range a.nodes.length).find? p
  match t with
  | .is r => is fun x => w.atN x == r
  | .lit c => let g := a.nodes.toArray; is fun x => g[x]? == some (.num c)
  | .word o => let g := a.nodes.toArray; is fun x => g[x]? == some (.word o)
  | _ => none

/-! Returning word procedures. The layout supplies byte offsets and
    arities. Discover the instructions of a child in its first caller's
    graph, then renumber only the nodes reachable from its outputs. -/
namespace Returning

structure Frame where
  pc : Nat
  base : Nat
  addr : Nat
  arity : Nat
  results : Nat
  start : Nat
  done_ : Nat
  hex : String
  copy : Bool

def parse (row : String) : Except String Frame := do
  let [pc,base,addr,args,results,start,back,copy,hex] := OrderedText.words row | throw "invalid procedure frame"
  let some [pc,base,args,results,start,back] := [pc,base,args,results,start,back].mapM String.toNat?
    | throw "invalid procedure offset"
  unless copy == "true" || copy == "false" do throw "invalid procedure input mode"
  return ⟨pc,base,OrderedText.hexNat addr,args,results,start,back,hex,copy == "true"⟩

/-- Infer a child certificate in the local program's numbering. The
    prologue supplies the arguments, and every return reaches the
    epilogue with the selected outputs in order. -/
def discoverBody (a : Entry) (w : Witness) (code : List Nat) (start back arity : Nat)
    (outputs : List Nat) : Except String Discovery := do
  let initial := cut start (.lit back :: (List.range arity).map Tag.is)
  let goal := cut back ((outputs.map w.atN).map Tag.is)
  let found ← (discover a w code (layout [] []) none a.body initial (some goal)).mapError (·.said)
  unless Procedure.orderedBodyCheck a.nodes w (layout found.spans found.joins) code start back arity a.body outputs do
    throw s!"invalid ordered procedure at PC {start}"
  return found

/-- Follow each array effect in local memory and include the last span
    up to the jump back to the child's return wrapper. -/
def discoverArray (g : Nodes) (w : Witness) (code : List Nat)
    (home count cursor start back : Nat) (body : Grow) (params : List Nat := [])
    (sites : List (Nat × Nat) := []) (hints : HeadHints := []) : Except String Discovery := do
  let l := layout [] [] 0 sites (some 0)
  let finish := fun fs last size s => do
    let (xs,t) ← reach w code l s
    unless Procedure.ArrayCall.finish code back cursor fs last size t do
      throw s!"invalid array return at PC {t.pc}"
    return {spans := xs : Discovery}
  let found ← (grown hints g w code l home finish none body [] cursor (cut start (.lit back :: params.map Tag.is)) none).mapError (·.said)
  unless Procedure.ArrayCall.check g w (layout found.spans found.joins 0 sites (some 0)) code home count cursor start back body params do
    throw s!"invalid array procedure at PC {start}"
  return found

/-- A caller identifies its fixed buffer by the zero-fill index. The
    interval counts complete Grow steps, with the loop turn included. -/
structure ArrayFrame where
  frame : Frame
  fill : Nat
  skip : Nat
  steps : Nat
  home : Nat
  count : Nat
  params : List Nat
  sites : List (Nat × Nat)

def parseArray (row : String) : Except String ArrayFrame := do
  let [header,rest] := row.splitOn " frame " | throw "missing array frame"
  let "array" :: fields := OrderedText.words header | throw "missing array window"
  let f ← parse rest
  let some (fill::skip::steps::home::count::params) := (fields.take (5 + f.arity)).mapM String.toNat?
    | throw "invalid array window"
  let sites ← (fields.drop (5 + f.arity)).mapM fun field => do
    let some [pc,above] := (field.splitOn ":").mapM String.toNat? | throw "invalid array site"
    pure (pc,above)
  unless steps > 0 && count > 0 && f.arity == params.length && f.results == 0 && f.arity ≤ 15 do
    throw "invalid array signature"
  return ⟨f,fill,skip,steps,home,count,params,sites⟩

/-- The memory addresses in a child become constants when the open
    buffer starts at a fixed address. Lower conditional words to the
    same mask as the backend. The ordinary upper certificate checks
    both rewrites and every low node used by the body. -/
def arrayWords (nodes : Nodes) : Witness := Id.run do
  let mut low : Array Kernel.Node := #[]
  for n in nodes do
    let next := match n with
      | .op o [a,b] =>
        match low[a]?, low[b]? with
        | some (.num x), some (.num y) =>
          if o == .add || o == .shl || o == .lt then .num (o.eval [x,y]) else n
        | _, _ => n
      | _ => n
    low := low.push next
  let mid := low.toList
  let mut ir := #[]
  let mut facts := #[]
  let mut ids : Array Nat := #[]
  for n in mid, i in [:mid.length] do
    let tag := match n with
      | .num x => Tag.lit x
      | .word off => .word off
      | _ => .is i
    let mut node := Tidying.rename (fun x => ids.getD x x) n
    if let .ite c x y := node then
      let j := ir.size
      ir := ir.push (.op .iszero [c]) |>.push (.op .sub [y,x]) |>.push (.op .mul [j+1,j])
      node := .op .add [x,j+2]
    ids := ids.push ir.size
    facts := facts.push (Kernel.Entry.node ⟨ir.size,tag,n.wrefs⟩)
    ir := ir.push node
  let (out,proof,names) := merge ir facts ids
  let seq := List.range nodes.length
  return ⟨out.toList,names.toList,mid,seq,proof.toList,seq⟩

private def dependencies (g : Nodes) (roots : List Nat) : List Nat := Id.run do
  let nodes := g.toArray
  let mut needed := roots.foldl (fun (s : Std.HashSet Nat) i => s.insert i) {}
  let mut used := []
  for i in (List.range nodes.size).reverse do
    if !needed.contains i then continue
    for j in Tidying.args (nodes.getD i (.num 0)) do needed := needed.insert j
    used := i :: used
  return used

/-- Keep loop exit facts adjacent to their tests. A dynamic load uses
    the same saturating addition as the code in the child account. -/
private def localGraph (g : Nodes) (roots : List Nat) (fill count header : Nat) :
    Nodes × List (Nat × Nat) := Id.run do
  let src := g.toArray
  let exits := roots.filterMap fun i =>
    if src[i+1]? == some (.op .iszero [i]) then some (i+1)
    else if src[i+2]? == some (.op .lt [i,i+1]) then some (i+2) else none
  let used := dependencies g (roots ++ exits)
  let mut out : Array Kernel.Node := #[]
  let mut m : Std.HashMap Nat Nat := {}
  for i in used do
    let n := Tidying.rename (m.getD · 0) (src.getD i (.num 0))
    let mut node := n
    match n with
    | .word off => node := .word (off+header)
    | .wvar _ => node := if i == fill then .num count else .wvar out.size
    | .read x =>
      let j := out.size
      out := out.push (.num header) |>.push (.num 0) |>.push (.op .add [j,x])
        |>.push (.op .lt [j+2,j]) |>.push (.op .sub [j+1,j+3]) |>.push (.op .or [j+4,j+2])
      node := .read (j+5)
    | .size =>
      let j := out.size
      out := out.push (.num header) |>.push .size
      node := .op .sub [j+1,j]
    | _ => pure ()
    m := m.insert i out.size
    out := out.push node
    -- The false arm of a comparison can bound a later ROM index.
    -- Keep the complement directly after its test, as for a zero fill.
    if let .op .lt _ := node then
      if src[i+1]? != some (.op .iszero [i]) then
        out := out.push (.op .iszero [out.size-1])
  return (out.toList,used.map fun i => (i,m.getD i 0))

/-- The interval comes from the source. Only the local numbering
    and the witness for the deployed code come from the generator. -/
def arrayCertificate (a : Entry) (r : ArrayFrame) (caller : List Nat) (hints : HeadHints := []) :
    Except String (Nodes × Witness × Grow × List (Nat × Nat) × Discovery × Bool) := do
  let f := r.frame
  let some window := (a.body.arrayProcedures a.nodes).find? (·.fill == r.fill)
    | throw "missing fixed buffer"
  unless window.count == r.count && window.base == f.base && r.home == f.base &&
      r.params.all (· < a.nodes.length) do throw "invalid array boundary"
  let some (_,start) := window.rest.splitAt window.top r.skip | throw "invalid array start"
  let some (body,_) := start.splitAt window.top r.steps | throw "invalid array end"
  let code := OrderedText.fromHex f.hex
  let stub := fun reuse => Procedure.ArrayCall.crossing caller code f.pc f.base r.count f.addr f.copy f.arity reuse
  let reuse := f.copy && !stub false
  unless stub reuse do
    throw "invalid array call"
  let header := 32 * (r.count + f.arity)
  let (localNodes,names) := localGraph a.nodes (window.top :: r.params ++ body.names) r.fill r.count header
  let numbering := Procedure.ArrayCall.numbering names
  let move := numbering.move
  -- Only binders owned by this interval have a local number. Preserve
  -- unnamed slots such as the wrapper's return PC.
  let localHints : HeadHints := hints.filterMap fun (i,row) => do
    return (← numbering.forward.get i, row.map fun slot => slot.bind numbering.forward.get)
  let w := arrayWords localNodes
  unless certified localNodes w do throw "invalid array word certificate"
  let d ← (discoverArray localNodes w code
    r.home r.count (move window.top) f.start f.done_ (body.map move) (r.params.map (w.atN ∘ move)) r.sites localHints).mapError
      fun why => s!"array child {r.fill}, {r.skip}+{r.steps}: {why}"
  return (localNodes,w,body,names,d,reuse)

/-- Resolve all local spans and joins before emitting a deployment.
    The caller supplies the child program and its local result indices. -/
def certificate (f : Frame) (a : Entry) (outputs : List Nat) :
    Except String Procedure.Satellite := do
  unless outputs.length == f.results do throw "wrong procedure result count"
  let code := OrderedText.fromHex f.hex
  let d ← discoverBody a (Procedure.localWitness a.nodes) code f.start f.done_ f.arity outputs
  return ⟨code,f.addr,f.copy,f.arity,f.start,f.done_,a.nodes,outputs,d.spans,d.joins⟩

private def extract (f : Frame) (w : Witness) (params ys : List Nat) :
    Except String Procedure.Satellite := do
  let low := w.low.toArray
  let mut needed := ys.foldl (fun (s : Std.HashSet Nat) i => s.insert i) {}
  let mut used := []
  for i in (List.range low.size).reverse do
    if !needed.contains i || params.contains i then continue
    match low[i]? with
    | some (.op _ xs) => for x in xs do needed := needed.insert x
    | some (.num _) | some (.word _) => pure ()
    | _ => throw s!"procedure at {f.pc} depends on caller node {i}"
    used := i :: used
  let mut map : Std.HashMap Nat Nat := {}
  for x in params ++ used, j in [:params.length+used.length] do map := map.insert x j
  let rename (i : Nat) := map.getD i low.size
  let nodes := (List.range params.length).map Kernel.Node.wvar ++
    used.map fun j => Tidying.rename rename (low.getD j (.num 0))
  certificate f ⟨nodes,.pass⟩ (ys.map rename)

private def prefixLength (fill : Nat) : Flow → Option Nat
  | .built _ _ (.loop h ..) _ _ p =>
    if h.i == fill then some 0 else (prefixLength fill p).map Nat.succ
  | .built _ _ _ _ _ p | .require _ _ p | .read _ _ p | .alias _ _ p | .loop _ _ p =>
    (prefixLength fill p).map Nat.succ
  | _ => none

/-- The first prefix includes the fill. Later prefixes start at the
    preceding return PC, with only the facts that survived that call. -/
private def followUpdates (hints : HeadHints) (a : Entry) (w : Witness) (code : List Nat) (l : Layout)
    (base top fill : Nat) (fin : List Nat → Stop → Nat → CState → Except Fault Discovery) :
    List Procedure.ArrayCall.Interval → Grow → (Grow → Grow) → List Nat → Nat → CState → Except Fault Discovery
  | [],rest,pre,fs,start,s => grown hints a.nodes w code l base fin none (pre rest) fs start s none
  | c::cs,rest,pre,fs,start,s => do
    let some (before,mid) := rest.splitAt top c.skip | throw "invalid prefix"
    let some (body,after) := mid.splitAt top c.steps | throw "invalid continuation"
    unless c.site.valid a.nodes code base top fill body do throw "invalid child projection"
    grown hints a.nodes w code l base (fun facts _ _ t => do
      let (jump,v) ← reach w code l t
      let some u := c.site.after a.nodes w code body v | throw s!"invalid array call at {OrderedText.state v}"
      let next ← followUpdates hints a w code l base top fill fin cs after id (kept a.nodes body.binds facts) top u
      return {next with spans := jump ++ next.spans}) none (pre before) fs start s none

/-- Keep the sparse rows for the text witness. The checker only consumes
    the resulting lookup tables and checks each lookup at its use. -/
structure ArrayRows where
  spans : Spans
  joins : Joins
  names : List (Nat × Nat)

def discoverUpdates (a : Entry) (w : Witness) (code : List Nat) (frames : List ArrayFrame)
    (rets : List Nat) (sites : List (Nat × Nat)) (hints : HeadHints := []) :
    Except String (Procedure.ArrayCall.Plan × Discovery × List ArrayRows) := do
  let first::_ := frames | throw "missing array frame"
  unless frames.length == rets.length do throw "wrong array return count"
  let some n := prefixLength first.fill a.body | throw "missing array opening"
  let .built base start (.loop h top pace turn rest) xs o p := a.body.drop n
    | throw "invalid array opening"
  let mut calls := []
  let mut rows := []
  let mut pos := 0
  for r in frames, back in rets do
    unless r.fill == first.fill && pos ≤ r.skip do throw "unordered array calls"
    let f := r.frame
    let (nodes,words,body,names,child,reuse) ← arrayCertificate a r code hints
    let some ids := Procedure.ArrayCall.operands body | throw "not a fixed update"
    let site : Procedure.ArrayCall.Site := ⟨OrderedText.fromHex f.hex,f.addr,f.pc,back,r.count,r.params,
      f.copy,reuse,r.home,f.start,f.done_,nodes,words,dependencies a.nodes (ids ++ r.params),
      layout child.spans child.joins 0 r.sites (some 0),Procedure.ArrayCall.numbering names⟩
    rows := ArrayRows.mk child.spans child.joins names :: rows
    calls := Procedure.ArrayCall.Interval.mk site (r.skip-pos) r.steps :: calls
    pos := r.skip+r.steps
  let l := layout [] [] 0 sites (some 0)
  let front ← (discoverWith hints a w code l (some .opening) (a.body.take n) (cut 0 []) none).mapError (·.said)
  let some entry := front.exit | throw "unreachable array opening"
  let some init := begin a.nodes base start entry | throw "cannot open caller buffer"
  let plan : Procedure.ArrayCall.Plan := ⟨first.count,n,entry,calls.reverse⟩
  let follow ← (followUpdates hints a w code l base top first.fill (fun fs stop size end_ => do
    let (out,tail) ← passed a.nodes w code l base none {lead := xs} stop.top size fs o end_
    let some tail := tail | return {spans := out}
    let end_ ← discoverWith hints a w code l none p tail none (fs := kept a.nodes o.binds fs)
    return {end_ with spans := out ++ end_.spans}) plan.calls rest (.loop h top pace turn) [] start init).mapError (·.said)
  let d := {follow with spans := front.spans ++ follow.spans, joins := front.joins ++ follow.joins}
  unless plan.check a w (layout d.spans d.joins 0 sites (some 0)) code do throw "invalid returning array plan"
  return (plan,d,rows.reverse)

private def arrayText (plan : Procedure.ArrayCall.Plan) (frames : List ArrayFrame) (rows : List ArrayRows) : String × String := Id.run do
  let mut accounts := ""
  let mut defs := ""
  let mut intervals := []
  for c in plan.calls, frame in frames, row in rows, i in [:plan.calls.length] do
    let r := c.site
    let (nodeDefs,nodes) := literalList s!"localNodes{i}" "Tarn.Kernel.Node" (r.nodes.map OrderedText.node)
    let (wordDefs,words) := witnessText s!"child{i}" r.words
    let (spanDefs,spans) := literalList s!"child{i}Spans" "(Nat × Tarn.Tx.DAG.Span)"
      (row.spans.map fun (pc,b) => s!"({pc},⟨{b.steps},{b.witness}⟩)")
    let (joinDefs,joins) := literalList s!"child{i}Joins" "(Nat × Tarn.Kernel.CState)"
      (row.joins.map fun (pc,s) => s!"({pc},{OrderedText.state s})")
    let (siteDefs,sites) := literalList s!"child{i}Sites" "(Nat × Nat)" (frame.sites.map toString)
    let (mapDefs,names) := literalList s!"child{i}Names" "(Nat × Nat)" (row.names.map toString)
    let (usedDefs,used) := literalList s!"child{i}Used" "Nat" (r.used.map toString)
    let lists := nodeDefs ++ wordDefs ++ spanDefs ++ joinDefs ++ siteDefs ++ mapDefs ++ usedDefs
    let fields := s!"{r.addr},{r.pc},{r.back},{r.count},{r.params},{r.copy},{r.reuse},{r.home},{r.start},{r.done_}"
    let interval (name code graph cert used spans joins sites names : String) :=
      s!"def {name}{i} : Tarn.Tx.Procedure.ArrayCall.Interval := ⟨⟨{code},{fields},{graph},{cert},{used}," ++
      s!"layout {spans} {joins} 0 {sites} (some 0),Tarn.Tx.Procedure.ArrayCall.numbering {names}⟩,{c.skip},{c.steps}⟩\n"
    -- The caller needs only the return convention. The join substitutes
    -- the checked site, including its graph, code and operand projection.
    defs := defs ++ interval "frame" "[]" "[]" "⟨[],[],[],[],[],[]⟩" "[]" "[]" "[]" "[]" "[]"
    intervals := s!"frame{i}" :: intervals
    accounts := accounts ++ "/- Returning account. -/\n" ++ limits ++ "\n/- Witness lists. -/\n" ++
      lists ++ "/- End witness lists. -/\n" ++ s!"def runtime{i} : List Nat := Tarn.bytesOf {r.target.length} 0x{frame.frame.hex}\n" ++
      interval "interval" s!"runtime{i}" nodes words used spans joins sites names
  return (accounts, defs ++ s!"def arrayPlan : Tarn.Tx.Procedure.ArrayCall.Plan := ⟨{plan.count},{plan.prefixSteps}," ++
    s!"{OrderedText.state plan.entry},{OrderedText.list intervals.reverse}⟩\n")

private def childText (i : Nat) (hex : String) (p : Procedure.Satellite) :=
  let (spanDefs,spans) := literalList s!"child{i}Spans" "(Nat × Tarn.Tx.DAG.Span)"
    (p.spans.map fun (x : Nat × Span) => s!"({x.1},⟨{x.2.steps},{x.2.witness}⟩)")
  let (joinDefs,joins) := literalList s!"child{i}Joins" "(Nat × Tarn.Kernel.CState)"
    (p.joins.map fun (x : Nat × CState) => s!"({x.1},{OrderedText.state x.2})")
  s!"def runtime{i} : List Nat := Tarn.bytesOf {p.code.length} 0x{hex}\n" ++
  s!"def localNodes{i} : Nodes := {OrderedText.list (p.nodes.map OrderedText.node)}\n" ++
  spanDefs ++ joinDefs ++
  s!"def child{i} : Tarn.Tx.Procedure.Satellite := ⟨runtime{i},{p.addr},{p.copy},{p.arity},{p.start},{p.done_}," ++
  s!"localNodes{i},{p.outputs},{spans},{joins}⟩\n"

private def siteText (k : Nat) (b : Procedure.Binding) :=
  let s := b.site
  s!"def site{k} : Tarn.Tx.Procedure.Binding := ⟨⟨{s.pc},{s.base},{s.slot},{s.params},{s.results}," ++
  s!"{OrderedText.list (s.tail.map OrderedText.tag)}⟩,{b.positions}⟩\n"

def discoverFrames (source : Entry) (initial : Witness) (code : List Nat) (frames : List Frame)
    (rets : List Nat) (sites : List (Nat × Nat)) :
    Except String (Witness × Discovery × List (Exit × Info) × String) := do
  let extra := rets.map Kernel.Node.num
  let a := {source with nodes := source.nodes ++ extra}
  let link := a.nodes.length
  let w ← initial.placed (initial.low.length + extra.length) [] extra 1
  unless certified a.nodes w && w.low.all wordy do throw "invalid caller graph"
  let slot := w.atN link
  let count := rets.length
  let mut rest := a.body
  let mut facts := []
  let mut sizes := []
  let mut left := linearSteps rest
  let mut joins := []
  let mut spans := []
  let mut s := cut 0 []
  let mut callers := []
  let mut labels := []
  let mut calls := []
  let mut children : List (Nat × Procedure.Satellite) := []
  let l := layout [] [] 0 sites (some 0)
  for back in rets, k in [:count] do
    let found ← discover a w code l (some (.suspend (back-1))) rest s none (fs := facts)
    let (some t,some remaining) := (found.exit,found.remaining)
      | throw s!"no caller boundary for return PC {back}"
    let n := left - remaining
    let prefixBody := rest.take n
    sizes := n :: sizes
    rest := rest.drop n
    left := remaining
    joins := found.joins.reverse ++ joins
    let .lit pc :: .lit to :: args := t.tags | throw s!"expected a procedure at PC {t.pc}"
    let some i := frames.findIdx? (·.pc == pc) | throw s!"no satellite for PC {pc}"
    let some f := frames[i]? | throw "missing procedure frame"
    unless to == back do throw "procedure returns out of order"
    let some params := (args.take f.arity).mapM fun tag => do
        if let .is j := tag then return j
        return w.atN (← heldBy a w tag)
      | throw s!"unknown argument at PC {pc}"
    let tail := args.drop f.arity
    let input := params.map Tag.is
    -- The code reads from the child input. Keep the caller indices
    -- during discovery and let the binding check the offset change.
    let localView := if !f.copy then w else {w with low := w.low.map fun
      | .word off => .word (32*f.arity + off)
      | n => n}
    let (_,out) ← span localView (OrderedText.fromHex f.hex) ⟨f.start,.lit f.done_ :: input,[]⟩ none
    let .lit r :: results := out.tags | throw "lost procedure return address"
    let some ys := results.mapM (fun | .is j => some j | _ => none) | throw "unknown result"
    unless r == f.done_ && ys.length == f.results do throw "wrong procedure result count"
    unless children.any (·.1 == i) do children := (i,← extract f localView params ys) :: children
    let after := results ++ tail
    spans := found.spans.reverse ++ spans
    let exit := Exit.call (count-1-k) (2*count-1-k) [link] [source.nodes.length+k]
    callers := (exit,{entry := s, out := some t, low := facts, deaf := k > 0 : Info}) :: callers
    facts := kept a.nodes [link] (prefixBody.learnt a.nodes facts)
    let label : Info := {
      entry := ⟨pc,.is slot :: (input ++ tail),t.mem⟩,
      goal := some (after,t.mem), link, params := [link], deaf := true}
    labels := (Exit.back,label) :: labels
    calls := i :: calls
    s := ⟨back,after,t.mem⟩
  let end_ ← discover a w code l none rest s none (fs := facts)
  let d := {end_ with spans := spans.reverse ++ end_.spans, joins := joins.reverse ++ end_.joins}
  let layout := layout d.spans d.joins 0 sites (some 0)
  let xs := callers.reverse ++ [(.stop,{entry := s, low := facts, deaf := true})] ++ labels.reverse
  let info := index (xs.reverse.map (·.2))
  let bs := (Procedure.bodies a.body sizes.reverse).zipWith (fun p x => Block.mk p x.1) xs
  unless recalls bs a do throw "the returning blocks do not cover the source"
  for b in bs.take (count+1), k in [:count+1] do
    unless blockOk a.nodes w layout code info (2*count-k) b do throw s!"invalid caller block {k}"
  let mut text := ""
  let mut accounts := []
  for f in frames, i in [:frames.length] do
    let some p := children.lookup i | throw "unreferenced satellite"
    accounts := (p.addr,p.spans.foldl (fun n x => n + x.2.steps) 0) :: accounts
    text := text ++ childText i f.hex p
  for i in calls.reverse, k in [:count] do
    let some p := children.lookup i | throw "unknown satellite"
    let some f := frames[i]? | throw "unknown site"
    let label := count-1-k
    let some b := p.bind w info label f.base | throw s!"no projection at label {label}"
    unless b.check p w layout code info label do throw s!"invalid binding at label {label}"
    text := text ++ siteText k b
  let largest := frames.foldl (fun n f => if f.copy then max n (32*f.arity) else n) 0
  let plan := s!"def deployment : Tarn.Tx.Procedure.Plan := ⟨{OrderedText.list (extra.map OrderedText.node)},{accounts.reverse},{calls.reverse},{sizes.reverse},{largest}⟩\n"
  return (w,d,xs,text ++ plan)

namespace LocalText
open Procedure.ArrayCall.Local

structure Header where
  start : Nat
  base : Nat
  count : Nat
  cursor : Nat
  link : Nat
  params : List Nat
  quiet : List Nat
  results : List Nat
  nodes : Nodes

structure Call where
  id : Nat
  owner : Option Nat
  turns : List Nat
  pc : Nat
  back : Nat
  skip : Nat
  steps : Nat
  limit : Nat
  params : List Nat
  results : List Nat
  pairs : List (Nat × Nat)
  used : List Nat

structure File where
  fill : Nat
  children : Array Header
  calls : List Call

private def numbers (s : String) : Option (List Nat) :=
  if s == "-" then some [] else (s.splitOn ",").mapM String.toNat?

private def pairs (s : String) : Option (List (Nat × Nat)) := do
  if s == "-" then return []
  (s.splitOn ",").mapM fun t => do
    let [a,b] := t.splitOn ":" | none
    return (← a.toNat?,← b.toNat?)

def parse (text : String) : Except String File := do
  let head::rest := text.trimAscii.toString.splitOn "\n" | throw "missing local root"
  let ["local","root",n] := OrderedText.words head | throw "expected local root"
  let some fill := n.toNat? | throw "invalid local fill"
  let mut children := #[]
  let mut calls : List Call := []
  let rows := rest.toArray
  let mut next := 0
  for line in rows, i in [:rows.size] do
    if i < next then continue
    match OrderedText.words line with
    | ["local","child",id,start,base,count,cursor,link,ps,qs,rs,n] =>
      let some [id,start,base,count,cursor,link,n] := [id,start,base,count,cursor,link,n].mapM String.toNat?
        | throw "invalid local child"
      let some [ps,qs,rs] := [ps,qs,rs].mapM numbers | throw "invalid local signature"
      next := i+1+n
      unless calls.isEmpty && id == children.size && next ≤ rows.size do throw "unordered or truncated child"
      let some nodes := (rows.extract (i+1) next).toList.mapM OrderedText.parseNode | throw "invalid local graph"
      children := children.push (Header.mk start base count cursor link ps qs rs nodes)
    | ["local","site",id,owner,turns,pc,back,skip,steps,limit,ps,rs,map,used] =>
      let some [id,pc,back,skip,steps,limit] := [id,pc,back,skip,steps,limit].mapM String.toNat?
        | throw "invalid local site"
      let some [turns,ps,rs,used] := [turns,ps,rs,used].mapM numbers | throw "invalid local operands"
      let some names := pairs map | throw "invalid local mapping"
      let parent := owner.toNat?
      unless id < children.size && steps > 0 && (owner == "root" || parent.any (· < id)) do
        throw "invalid local owner, child or interval"
      -- Root comes first, followed by contiguous groups in child ID order.
      if let prev :: _ := calls then
        if prev.owner.elim 0 Nat.succ > parent.elim 0 Nat.succ then throw "out of order local owner"
      unless rs.all used.contains do throw "local result missing from used"
      calls := Call.mk id parent turns pc back skip steps limit ps rs names used :: calls
    | _ => throw "expected local child or site"
  if calls.isEmpty then throw "empty local plan"
  return ⟨fill,children,calls.reverse⟩

-- Descend only through a fixed loop. In particular never look through
-- a nested allocation for a loop belonging to another live buffer.
private partial def findTurn (top i : Nat) (p : Grow) (n := 0) : Except String (Nat × Grow × Grow) := do
  if let .loop h cursor (.bytes 0) body rest := p then
    if h.i == i && cursor == top then return (n,body,rest)
  let some (_,rest) := p.splitAt top 1 | throw s!"missing fixed turn {i}"
  findTurn top i rest (n+1)

private partial def turnLength (top : Nat) (p : Grow) (n := 0) : Except String Nat := do
  if let .next .. := p then return n
  let some (_,rest) := p.splitAt top 1 | throw "a local turn needs a straight back edge"
  turnLength top rest (n+1)

private def atSite (c : Call) (top : Nat) (p : Grow) : Except String Grow := do
  let mut p := p
  for i in c.turns do
    let (_,inside,_) ← findTurn top i p
    p := inside
  let some (_,mid) := p.splitAt top c.skip | throw "missing local prefix"
  let some (body,_) := mid.splitAt top c.steps | throw "incomplete local interval"
  return body.map (Procedure.ArrayCall.numbering c.pairs).move

private partial def route (kids : Array Child) (top : Nat) (p : Grow) (calls : List Call)
    (pos := 0) : Except String (Route × String) := do
  let c::cs := calls | return (.last,".last")
  if let i::_ := c.turns then
    let (skip,body,rest) ← findTurn top i p
    let n ← turnLength top body
    let group := calls.takeWhile (·.turns.head? == some i)
    let (inside,inner) ← route kids top body (group.map fun x => {x with turns := x.turns.drop 1})
    let (tail,more) ← route kids top rest (calls.drop group.length) (pos+skip+1)
    return (.before skip (.round n inside tail),s!".before {skip} (.round {n} ({inner}) ({more}))")
  let some child := kids[c.id]? | throw "missing local child"
  unless pos ≤ c.skip && c.results.length == child.results.length do throw "overlapping or invalid local sites"
  let skip := c.skip-pos
  let some (_,rest) := p.splitAt top (skip+c.steps) | throw "local interval crosses a branch"
  let (tail,str) ← route kids top rest cs (c.skip+c.steps)
  let r : Site := ⟨child,c.pc,c.back,c.params,Procedure.ArrayCall.numbering c.pairs,c.used,c.limit,c.results⟩
  let text := s!"⟨localChild{c.id},{c.pc},{c.back},{c.params},Tarn.Tx.Procedure.ArrayCall.numbering {c.pairs},{c.used},{c.limit},{c.results}⟩"
  return (.call skip c.steps r tail,s!".call {skip} {c.steps} {text} ({str})")

private partial def follow (hints : HeadHints) (g : Nodes) (w : Witness) (code : List Nat) (l : Layout) (base top : Nat)
    (fin : List Nat → Stop → Nat → CState → Except Fault Discovery) :
    Route → Grow → (Grow → Grow) → List Nat → Nat → CState → Except Fault Discovery
  | .last,p,pre,fs,start,s => grown hints g w code l base fin none (pre p) fs start s none
  | .call skip steps r more,p,pre,fs,start,s => do
    let some (before,mid) := p.splitAt top skip | throw "missing local prefix"
    let some (body,after) := mid.splitAt top steps | throw "missing local update"
    grown hints g w code l base (fun facts _ _ t => do
      let (jump,v) ← reach w code l t (takes := fun v => (r.after g w code body v).isSome)
      let some u := r.after g w code body v | throw s!"invalid local call at PC {r.pc}, got {OrderedText.state v}"
      let next ← follow hints g w code l base top fin more after id (kept g body.binds facts) top u
      return {next with spans := jump ++ next.spans}) none (pre before) fs start s none

  | .before n more,p,pre,fs,start,s => do
    let some (before,rest) := p.splitAt top n | throw "missing loop prefix"
    grown hints g w code l base (fun facts _ _ t =>
      follow hints g w code l base top fin more rest id facts top t) none (pre before) fs start s none
  | .round n inside more,.loop h cursor (.bytes 0) body rest,_,fs,_,s => do
    unless cursor == top do throw "loop changes the buffer cursor"
    let some (part,end_@(.next ..)) := body.splitAt top n | throw "invalid local back edge"
    let known := tallied g h (kept g h.ids fs)
    headed hints g w code l h body.binds true s (fun _ j => do
      let (f,u) ← reach w code l j (some (w.atN h.test))
      let some (x,y) := loopFork g w code u h.test | .error (stopped code u "local loop test")
      let inner ← follow hints g w code l base top (fun facts stop _ t =>
        grown hints g w code l base fin none end_ facts stop t
          (some ⟨top,0,turned w h j,top,y,settles w h.js body.binds y⟩)) inside part id (h.test :: known) top x
      return ({inner with spans := f ++ inner.spans},y)) fun y =>
        follow hints g w code l base top fin more rest id known top y
  | .round ..,_,_,_,_,_ => throw "invalid local loop"

private def childText (i : Nat) (c : Child) (d : Discovery) (path : String) (sites : List (Nat × Nat)) : String :=
  let (nd,nodes) := literalList s!"heldNodes{i}" "Tarn.Kernel.Node" (c.nodes.map OrderedText.node)
  let (wd,words) := witnessText s!"local{i}" c.words
  let (sd,spans) := literalList s!"localSpans{i}" "(Nat × Tarn.Tx.DAG.Span)"
    (d.spans.map fun (pc,b) => s!"({pc},⟨{b.steps},{b.witness}⟩)")
  let (jd,joins) := literalList s!"localJoins{i}" "(Nat × Tarn.Kernel.CState)"
    (d.joins.map fun (pc,s) => s!"({pc},{OrderedText.state s})")
  let ns := "Tarn.Tx.Procedure.ArrayCall.Local"
  nd ++ wd ++ sd ++ jd ++ s!"def localChild{i} : {ns}.Child := ⟨{nodes},{words}," ++
    s!"layout {spans} {joins} 0 {sites} (some 0),{c.base},{c.count},{c.cursor},{c.start},{c.link},{c.params},{c.quiet}," ++
    s!"{reprStr c.body},{reprStr c.lengthSlot},{c.results}⟩\ndef localRoute{i} : {ns}.Route := {path}\n"

-- Each remote boundary partitions the local sites into two independent
-- sequences. A local site within a turn belongs to its outermost loop.
private def partitionSites (top : Nat) (rest : Grow) (root : List Call)
    (frames : List ArrayFrame) : Except String (List (List Call)) := do
  let ordered ← root.mapM fun c => do
    let n ← match c.turns with
      | [] => pure c.skip
      | i::_ => return ((← findTurn top i rest).1,c)
    return (n,c)
  let mut pending := ordered
  let mut groups := []
  let mut pos := 0
  for f in frames do
    let group := pending.takeWhile (·.1 < f.skip)
    groups := (group.map fun (_,c) => if c.turns.isEmpty then {c with skip := c.skip-pos} else c) :: groups
    pending := pending.drop group.length
    pos := f.skip + f.steps
    if pending.any (·.1 < pos) then throw "local site overlaps a remote interval"
  let last := pending.map fun (_,c) => if c.turns.isEmpty then {c with skip := c.skip-pos} else c
  return (last :: groups).reverse

private def through (hints : HeadHints) (g : Nodes) (w : Witness) (code : List Nat) (l : Layout) (base top : Nat)
    (fin : List Nat → Stop → Nat → CState → Except Fault Discovery) :
    List Procedure.ArrayCall.Interval → List Route → Grow → (Grow → Grow) → List Nat → Nat → CState → Except Fault Discovery
  | [],[r],p,pre,fs,start,s => follow hints g w code l base top fin r p pre fs start s
  | c::cs,r::rs,p,pre,fs,start,s => do
    let some (before,mid) := p.splitAt top c.skip | throw "missing remote prefix"
    let some (body,after) := mid.splitAt top c.steps | throw "missing remote interval"
    follow hints g w code l base top (fun facts _ _ t => do
      let (jump,v) ← reach w code l t
      let some u := c.site.after g w code body v | throw "invalid remote stack"
      let next ← through hints g w code l base top fin cs rs after id (kept g body.binds facts) top u
      return {next with spans := jump ++ next.spans}) r before pre fs start s
  | _,_,_,_,_,_,_ => throw "wrong local route count"

/-- Derive each body from its first source occurrence, then discover
    instruction ranges bottom up. Only data enters the generated file. -/
def discoverLocal (a : Entry) (w : Witness) (code : List Nat) (file : File)
    (sites : List (Nat × Nat) := []) (hints : HeadHints := [])
    (frames : List ArrayFrame := []) (rets : List Nat := []) :
    Except String (Discovery × String) := do
  let some n := prefixLength file.fill a.body | throw "missing local opening"
  let .built base start (.loop h top pace turn rest) xs o p := a.body.drop n | throw "invalid local opening"
  let some (.num count) := nodeAt a.nodes h.count | throw "expected fixed length"
  let l := layout [] [] 0 sites (some 0)
  let mut kids : Array Child := #[]
  for hdr in file.children, i in [:file.children.size] do
    let some c := file.calls.find? (·.id == i) | throw "unused local child"
    let (src,cursor,slot) ← match c.owner with
      | none => pure (rest,top,file.fill)
      | some j => do
        let some parent := kids[j]? | throw "missing parent"
        let some slot := parent.lengthSlot | throw "missing parent length"
        pure (parent.body,parent.cursor,slot)
    let body ← atSite c cursor src
    let length := if file.calls.any (·.owner == some i) then
      some ((Procedure.ArrayCall.numbering c.pairs).move slot) else none
    unless hdr.base == base && hdr.count == count do throw "invalid child signature"
    kids := kids.push ⟨hdr.nodes,arrayWords hdr.nodes,l,base,count,hdr.cursor,hdr.start,hdr.link,hdr.params,hdr.quiet,body,length,hdr.results⟩
  let mut defs := ""
  let mut refs := []
  for i in (List.range kids.size).reverse do
    let some c := kids[i]? | throw "missing local body"
    let calls := file.calls.filter (·.owner == some i)
    let (r,path) ← route kids c.cursor c.body calls
    let d ← (follow [] c.nodes c.words code l base c.cursor (fun fs last size s => do
      let (ranges,t) ← reach c.words code l s
      unless Procedure.ArrayCall.Local.finish c code fs last size t do throw s!"wrong return stack at PC {t.pc}"
      return {spans := ranges}) r c.body id [] c.cursor (cut c.start (c.tags c.slots))).mapError (·.said)
    let child := {c with layout := layout d.spans d.joins 0 sites (some 0)}
    unless childCheck child code r do throw s!"invalid local child {i}"
    kids := kids.set! i child
    defs := defs ++ childText i child d path sites
    refs := calls.map (·.id) :: refs
  let root := file.calls.filter (·.owner.isNone)
  unless frames.length == rets.length do throw "wrong remote return count"
  let groups ← partitionSites top rest root frames
  let mut calls := []
  let mut rows := []
  let mut chunks := []
  let mut pos := 0
  let mut src := rest
  for f in frames, back in rets, group in groups do
    unless f.fill == file.fill && pos ≤ f.skip do throw "inconsistent mixed array opening"
    let (nodes,words,body,names,child,reuse) ← arrayCertificate a f code hints
    let some ids := Procedure.ArrayCall.operands body | throw "not a fixed update"
    let r := f.frame
    let site : Procedure.ArrayCall.Site := ⟨OrderedText.fromHex r.hex,r.addr,r.pc,back,f.count,f.params,
      r.copy,reuse,f.home,r.start,r.done_,nodes,words,dependencies a.nodes (ids ++ f.params),
      layout child.spans child.joins 0 f.sites (some 0),Procedure.ArrayCall.numbering names⟩
    let some (before,mid) := src.splitAt top (f.skip-pos) | throw "invalid mixed prefix"
    let some (_,after) := mid.splitAt top f.steps | throw "invalid mixed interval"
    chunks := (← route kids top before group) :: chunks
    rows := ArrayRows.mk child.spans child.joins names :: rows
    calls := Procedure.ArrayCall.Interval.mk site (f.skip-pos) f.steps :: calls
    pos := f.skip+f.steps
    src := after
  let (r,path) ← route kids top src (groups.getLast?.getD [])
  let routes := ((r,path) :: chunks).reverse
  let front ← (discoverWith hints a w code l (some .opening) (a.body.take n) (cut 0 []) none).mapError (·.said)
  let some entry := front.exit | throw "unreachable local opening"
  let some init := begin a.nodes base start entry | throw "cannot open local buffer"
  let plan : Procedure.ArrayCall.Plan := ⟨count,n,entry,calls.reverse⟩
  let body ← (through hints a.nodes w code l base top (fun fs stop size end_ => do
    let (out,tail) ← passed a.nodes w code l base none {lead := xs} stop.top size fs o end_
    let some tail := tail | return {spans := out}
    let end_ ← discoverWith hints a w code l none p tail none (fs := kept a.nodes o.binds fs)
    return {end_ with spans := out ++ end_.spans}) plan.calls (routes.map Prod.fst) rest (.loop h top pace turn) [] start init).mapError (·.said)
  let d := {body with spans := front.spans ++ body.spans, joins := front.joins ++ body.joins}
  unless plan.mixed (routes.map Prod.fst) a w (layout d.spans d.joins 0 sites (some 0)) code do
    throw "invalid local plan"
  defs := defs ++ s!"def localRefs : List (List Nat) := {root.map (·.id) :: refs}\n"
  if frames.isEmpty then
    defs := defs ++ s!"def localPlan : Tarn.Tx.Procedure.ArrayCall.Local.Plan := ⟨{count},{n},{OrderedText.state entry},{path}⟩\n"
  else
    let (accounts,_) := arrayText plan frames rows.reverse
    let intervals := (List.range frames.length).map fun i => s!"interval{i}"
    defs := defs ++ accounts ++
      s!"def mixedRoutes : List Tarn.Tx.Procedure.ArrayCall.Local.Route := {OrderedText.list (routes.map Prod.snd)}\n" ++
      s!"def mixedPlan : Tarn.Tx.Procedure.ArrayCall.Plan := ⟨{count},{n},{OrderedText.state entry},{OrderedText.list intervals}⟩\n"
  return (d,defs)

end LocalText

end Returning

-- Generate only data. Statements imports the compiler's actual runtime
-- independently and certifies every block against that same constant. The
-- certificate is of the entry that `tidied` gives, as the graph is. One with
-- methods has its blocks as well, and another is a block.
-- `more` is what else the witness defines.
def emitDrawn (graphName file : String) (a : Entry) (skipped : Option String) (image := 0) (ns := "Verified") (more := "")
    (under : List Nat := []) (data : Option Nat := none) (flat := false) : IO Unit := do
  let path := "../out/" ++ file
  if let some why := skipped then IO.println s!"  {why}"
  let code := OrderedText.fromHex (← IO.FS.readFile (path ++ ".hex")).trimAscii.toString
  let w ← proposal a.nodes ("../out/" ++ graphName) path
  let sites ← IO.ofExcept (← sitesOf (path ++ ".sites"))
  if ← System.FilePath.pathExists (path ++ ".local") then
    unless data == some 0 && image == 0 && a.body.methods.isEmpty do throw (IO.userError "expected a raw local caller")
    let file ← IO.ofExcept <| Returning.LocalText.parse (← IO.FS.readFile (path ++ ".local"))
    let hints ← headHints (path ++ ".heads") w true
    let (frames,rets) ← if ← System.FilePath.pathExists (path ++ ".satellites") then do
      let row::children := (← IO.FS.readFile (path ++ ".satellites")).trimAscii.toString.splitOn "\n"
        | throw (IO.userError "missing remote returns")
      let some rets := (OrderedText.words row).mapM String.toNat? | throw (IO.userError "invalid remote returns")
      pure (← IO.ofExcept (children.mapM Returning.parseArray),rets)
    else pure ([],[])
    let (d,defs) ← IO.ofExcept <| Returning.LocalText.discoverLocal a w code file sites hints frames rets
    let runtime := (← IO.FS.readFile (path ++ ".lean")).replace "Verified" ns
    let under := if under.isEmpty then "" else s!"def under : List Nat := {under}\n"
    return ← IO.FS.writeFile (path ++ ".lean") ("import Tarn.Tx.ArrayParts\n" ++ runtime ++ "open Tarn.Tx.DAG\n" ++
      render ns code "" w d (data := data) (sites := sites) (more := more ++ under ++ defs))
  if ← System.FilePath.pathExists (path ++ ".satellites") then
    unless data == some 0 && image == 0 && a.body.methods.isEmpty do throw (IO.userError "expected a raw caller")
    let rows := ((← IO.FS.readFile (path ++ ".satellites")).trimAscii.toString.splitOn "\n")
    let row::children := rows | throw (IO.userError "missing return addresses")
    let some rets := (OrderedText.words row).mapM String.toNat? | throw (IO.userError "invalid return address")
    let hints ← headHints (path ++ ".heads") w true
    let (w,d,blocks,(lists,plan)) ← IO.ofExcept <| do
      if children.any (·.startsWith "array ") then
        let frames ← children.mapM Returning.parseArray
        let (plan,d,rows) ← Returning.discoverUpdates a w code frames rets sites hints
        return (w,d,[],Returning.arrayText plan frames rows)
      let (w,d,b,p) ← Returning.discoverFrames a w code (← children.mapM Returning.parse) rets sites
      return (w,d,b,"",p)
    let runtime := (← IO.FS.readFile (path ++ ".lean")).replace "Verified" ns
    let under := if under.isEmpty then "" else s!"def under : List Nat := {under}\n"
    unless lists.isEmpty do
      let header := "import Tarn.Tx.ArrayCaller\n" ++ runtime ++ "open Tarn.Tx.DAG\n" ++
        s!"namespace {ns}\n{limits}\n" ++ more ++ under ++ plan ++ lists ++ s!"end {ns}\n"
      return ← IO.FS.writeFile (path ++ ".lean") (header ++ "/- Returning caller. -/\n" ++
        render ns code "" w d (data := data) (sites := sites))
    return ← IO.FS.writeFile (path ++ ".lean") ("import Tarn.Tx.ArrayCaller\n" ++ runtime ++ "open Tarn.Tx.DAG\n" ++
      render ns code "" w d (data := data) (sites := sites) (blocks := blocks) (literals := lists) (more := more ++ under ++ plan))
  let hints ← headHints (path ++ ".heads") w
  let found (w : Witness) := return (w,← discoverWith hints a w code (layout [] [] image sites data) none a.body (cut 0 []) none)
  -- The second order is for the few that need it: any other keeps its witness.
  let (w,d) ← IO.ofExcept <| match found w with
    | .ok x => .ok x
    | .error e => if e.final then .error e else match w.early a.nodes with
      | .ok w => (found w).mapError fun e' => if e'.final then e' else e
      | .error _ => .error e
  let named := (d.spans.map (·.1) ++ d.joins.map (·.1)).map (· % 65536)
  let sites := sites.filter fun (pc,_) => named.contains pc || (opcode code pc).any (·.1 == EVM.ofStock .jump)
  let l := layout d.spans d.joins image sites data
  let invalid := IO.userError s!"invalid certificate for {file}"
  let blocks ← if a.body.methods.isEmpty then
      if checkWith none a.nodes w l code a.body (cut 0 []) none then pure [] else throw invalid
    -- This checks all of the entry, a block at a time.
    else IO.ofExcept ((blocksOf a w code l).elim (.error invalid) .ok)
  let runtime := (← IO.FS.readFile (path ++ ".lean")).replace "Verified" ns
  let runtime := if blocks.isEmpty then runtime else runtime.replace "import Tarn.Tx.Flow\n" s!"import Tarn.Tx.Cfg\n{if more.isEmpty then "" else "import Tarn.Tx.Asking\n"}"
  let more := if flat && a.nodes.length > Obligation.stretch then
      more ++ PathPlan.render most a w l code blocks
    else more
  IO.FS.writeFile (path ++ ".lean") (runtime ++ "open Tarn.Tx.DAG\n" ++ render ns code "" w d (data := data) (image := image) (sites := sites) (blocks := blocks)
    (more := more ++ if under.isEmpty then "" else s!"def under : List Nat := {under}\n"))

/-- For callers that have only the original entry. -/
def emitEntry (graphName file : String) (a : Entry) (image := 0) (ns := "Verified") (more := "")
    (under : List Nat := []) (data : Option Nat := none) : IO Unit := do
  let (a,skipped) := a.tidied under
  emitDrawn graphName file a skipped image ns more under data

/-! ### An entry with a region

The optimizer gives its callers and the region a kernel of words each. The
certificate has one for both, and the nodes of the region come last. -/

/-- Both certificates as one, where the first is of `base` nodes. -/
private def Witness.beside (a b : Witness) (base : Nat) : Except String Witness := do
  let (low,mid,facts) := (a.low.length,a.mid.length,a.facts.length)
  let node (n : Nat) : Kernel.Node → Kernel.Node
    | .wvar j => .wvar (j+base)
    | x => Tidying.rename (· + n) x
  let said ← b.facts.mapM fun
    | .node ⟨w,t,pre⟩ => do
      let t ← match t with
        | .is r => pure (Tag.is (r+mid))
        | .val r b => pure (Tag.val (r+mid) b)
        | .lit _ | .word _ => pure t
        | _ => throw s!"a fact of a region is {OrderedText.tag t}"
      return Kernel.Entry.node ⟨w+low,t,pre.map (· + facts)⟩
    | .lin _ => throw "a sum in a region"
  return ⟨a.low ++ b.low.map (node low),a.ids ++ b.ids.map (· + low),a.mid ++ b.mid.map (node mid),
    a.rewrite ++ b.rewrite.map (· + mid),a.facts ++ said,a.links ++ b.links.map (· + facts)⟩

/-- What is there for each depth that the region is entered at. -/
private structure Depth where
  kept : Nat
  spans : Spans
  info : Info

/-- The blocks of the callers from `s` on, with `n` blocks after them. Each
    starts with nothing known of memory. Of `fs`, the nodes known to be below
    2^160, a block says that it needs those that a block after it does. Where it
    is not proved by them it says all. -/
private partial def carveCalls (made : Sharing.Split) (a : Entry) (w : Witness) (code : List Nat) (l : Layout)
    (depths : List Depth) (p : Flow) (s : CState) (n : Nat) (deaf : Bool) (fs : List Nat := []) :
    Except String (List (Exit × Info)) := do
  let holds (b : Flow) (out : Option CState) (later : List (List (Exit × Info))) : Option (List Nat) := do
    _root_.guard (!deaf || b.deaf)
    let needed := later.flatMap fun xs => (xs.head?.map (·.2.low)).getD []
    [fs.filter (elem · needed),fs].find? fun low => checkFrom none a.nodes w l code b low s out
  let all : Except String (List (Exit × Info)) := do
    let some low := holds (p.splice .pass) none [] | throw s!"the block at PC {s.pc} is not proved by itself"
    return [(.stop,{entry := s, low, deaf})]
  let some (b,q) := p.until made.cuts | all
  let cuts : Except String (List (Exit × Info)) := do
    let some t := ended a w code l b [] s | throw s!"the block at PC {s.pc} has no end"
    let proved (later : List (List (Exit × Info))) : Except String (List Nat) :=
      (holds b (some t) later).elim (.error s!"the block at PC {s.pc} is not proved by itself") .ok
    let deaf' := deaf || !b.still
    let known := b.learnt a.nodes fs
    match q with
    | .choose i x y => do
      let some (u,v) := fork a.nodes w code t i | throw s!"condition {i} at PC {t.pc}"
      let no ← carveCalls made a w code l depths y v n deaf' (learn (bare a.nodes) 16 false i known)
      let yes ← carveCalls made a w code l depths x u (n+no.length) deaf' (learn (bare a.nodes) 16 true i known)
      let at_ := n + no.length
      return (.branch i (at_+yes.length-1) (at_-1),{entry := s, out := some t, low := ← proved [yes,no], deaf}) :: yes ++ no
    | q => do
      let .lit _ :: .lit back :: tags := t.tags | throw s!"no call at PC {t.pc}"
      let kept := tags.drop made.params
      let some k := depths.findIdx? (·.kept == kept.length) | throw s!"no region for {kept.length} words at PC {t.pc}"
      let args := (List.range made.params).filterMap fun k =>
        match (List.range k).foldl (fun p _ => Flow.onto true p) q with | .alias y _ _ => some y | _ => none
      let some held := (Tag.lit back :: kept).mapM (heldBy a w) | throw s!"a word on the stack at PC {t.pc} is no node"
      let info := (depths[k]?.map (·.info)).getD {entry := s}
      let rest ← carveCalls made a w code l depths (made.after q) ⟨back,kept,[]⟩ n (deaf' || !info.still)
        (DAG.kept a.nodes (info.params ++ info.binds) known)
      let xs := held.headD 0 :: args ++ held.drop 1
      return (.call (depths.length-1-k) (n+rest.length-1) info.params xs,
        {entry := s, out := some t, low := ← proved [rest], deaf}) :: rest
  if Sharing.calls made.base p then cuts else match cuts with
    | .ok xs => return xs
    | .error _ => all

/-- The two numbers of `Sharing.Regions` that the code gives, the certificate
    and the blocks. `code` is that of the callers and of the region. -/
private def regional (made : Sharing.Split) (main region : Witness) (code : List Nat) (image : Nat) (sites : List (Nat × Nat)) (data : Option Nat) :
    Except String (List Nat × Nodes × Witness × Discovery × List (Exit × Info)) := do
  let w ← main.beside region made.base
  let l := layout [] [] image sites data
  let caller := Role.caller made.base made.params made.steps
  let start := cut 0 []
  let first := made.entry
  let d ← discover first w code l (some caller) first.body start none
  let rets := d.calls.map (·.2.pc)
  unless rets.length == made.enters.length do throw "a call is missing"
  -- Numbers and words of the calldata on a stack that are no node yet.
  let more := (d.calls.flatMap (·.2.tags)).eraseDups.filterMap fun t => match t with
    | .lit c => if (heldBy first w t).isSome then none else some (Kernel.Node.num c)
    | .word o => if (heldBy first w t).isSome then none else some (Kernel.Node.word o)
    | _ => none
  let a := made.placed rets more
  let sizes := (d.calls.map (·.2.tags.length)).eraseDups.mergeSort (· ≤ ·)
  let link := a.nodes.length
  let w ← w.placed main.low.length (made.enters.zip rets) more (1 + (sizes.getLast?.getD 0))
  unless certified a.nodes w do throw "the certificate of the callers and the region does not hold"
  let d ← discover a w code l (some caller) a.body start none
  let some (Tag.lit pc) := d.calls.head?.bind (·.1.tags.head?) | throw "no call"
  let depths ← sizes.mapM fun n => do
    let kept := (List.range n).map (link+1+·)
    let params := link :: (List.range made.params).map (made.base + ·) ++ kept
    let entry : CState := ⟨pc,params.map fun p => .is (w.atN p),[]⟩
    let found ← discover a w code l (some (.region (w.atN link))) made.body entry none
    let some out := found.exit | throw "the region does not go back"
    let info : Info := {
      entry, out := some out, goal := some (kept.map fun p => .is (w.atN p),[]), link, params
      binds := made.body.binds, still := made.body.still, deaf := made.body.deaf, joins := some (layout [] found.joins).joins}
    return {kept := n, spans := found.spans, info : Depth}
  let d := {d with spans := d.spans ++ depths.flatMap (·.spans)}
  let named := (d.spans.map (·.1) ++ d.joins.map (·.1)).map (· % 65536)
  let sites := sites.filter fun (pc,_) => named.contains pc || (opcode code pc).any (·.1 == EVM.ofStock .jump)
  let l := layout d.spans d.joins image sites data
  let main ← carveCalls made a w code l depths a.body start depths.length false
  let xs := main ++ depths.map fun d => (.back,d.info)
  let bs := made.blocks (xs.map (·.1))
  unless bs.length == xs.length && recalls bs a do throw "the blocks are not the entry"
  let info := index (xs.reverse.map (·.2))
  for b in bs, k in [0:bs.length] do
    unless blockOk a.nodes w l code info (bs.length-1-k) b do throw s!"block {k} does not hold"
  return (rets,more,w,d,xs)

/-- The graphs that the optimizer takes for a region: `<file>.graph` with its
    callers and `<file>.region.graph`. `g` is that of the entry. -/
def writeRegion (file : String) (g : Tarn.Graph) (made : Sharing.Made) : IO Unit := do
  for (name,lines) in [("",made.split.main),(".region",made.split.region)] do
    IO.FS.withFile s!"../out/{file}{name}.graph" .write fun h => do
      let out ← IO.setStdout (.ofHandle h)
      let graph := {g with nodes := lines.toList, outs := [lines.size-1]}
      try (if name.isEmpty then runtimeGraph made.split.entry graph else graph).print finally discard <| IO.setStdout out

/-- `emitEntry` for an entry that `Sharing.find` has a region for. -/
def emitRegion (file : String) (made : Sharing.Made) (image := 0) (ns := "Verified") (more := "") (data : Option Nat := none) : IO Unit := do
  let path := "../out/" ++ file
  let read (name : String) := IO.FS.readFile (path ++ name)
  let split := made.split
  let base := split.base
  let local_ : Kernel.Node → Kernel.Node
    | .wvar j => .wvar (j-base)
    | n => Tidying.rename (· - base) n
  let main ← proposal (split.entry.nodes.take base) path path
  let region ← proposal ((split.entry.nodes.drop base).map local_) (path ++ ".region") (path ++ ".region")
  let code := OrderedText.fromHex (← read ".hex").trimAscii.toString
  let sites ← IO.ofExcept (← sitesOf (path ++ ".sites"))
  let (rets,extra,w,d,blocks) ← IO.ofExcept (regional split main region code image sites data)
  let named := (d.spans.map (·.1) ++ d.joins.map (·.1)).map (· % 65536)
  let sites := sites.filter fun (pc,_) => named.contains pc || (opcode code pc).any (·.1 == EVM.ofStock .jump)
  let r := made.regions
  let runtime := (← read ".lean").replace "Verified" ns |>.replace "import Tarn.Tx.Flow\n" s!"import Tarn.Tx.Sharing\n{if more.isEmpty then "" else "import Tarn.Tx.Asking\n"}"
  let regions := s!"def regions : Sharing.Regions := \{joins := {r.joins}, forms := {r.forms}{if r.under.isEmpty then "" else s!", under := {r.under}"}, sites := ⟨{r.sites.starts},{r.sites.steps}⟩, rets := {rets}, more := {OrderedText.list (extra.map OrderedText.node)}}\n"
  IO.FS.writeFile (path ++ ".lean") (runtime ++ "open Tarn.Tx.DAG\n" ++
    render ns code "" w d (data := data) (image := image) (sites := sites) (blocks := blocks) (more := more ++ regions))

end Tarn.Tx.DAG
