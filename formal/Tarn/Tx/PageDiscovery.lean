/- The packer supplies basic block boundaries, never a trusted instruction
   map. Decode both programs locally. Page.check validates the proposed
   instruction groups, their exits and incoming stack heights separately. -/
import Tarn.Tx.PageCheck
import Tarn.Tx.Graph

namespace Tarn.Tx.PackedCall
open Kernel

private def window : Nat → List Nat → List Instr
  | 0,_ => []
  | n+1,bs => match decode bs with
    | none => []
    | some (i,len) => i :: window n (bs.drop len)

private def literalForm (v : Nat) (dst : List Instr) : Option Literal := do
  let .push x :: rest := dst | none
  if x == v then return .direct x
  match rest with
  | .not :: _ => return .inverted x
  | .push n :: .shl :: tail =>
    if (Literal.shifted x n none).value == v then return .shifted x n none
    let .push y :: .add :: _ := tail | none
    return .shifted x n (some y)
  | _ => none

private structure Step where
  rule : Rule
  src : List Instr
  dst : List Instr
  change : Nat → Nat

private def special (header : Nat) (src dst : List Instr) : Option Step := do
  match src with
  | .dup 1 :: .push upper :: .lt :: .push 0 :: .jumpi :: more =>
    match more with
    | .mstore :: _ => return ⟨.write upper,src.take 6,[.mstore],(·-2)⟩
    | .dup 3 :: .push n :: .lt :: .push 0 :: .jumpi :: .cdcopy :: _ =>
      return ⟨.copy upper n,src.take 11,inputCopy header,(·-3)⟩
    | .dup 2 :: .push 32 :: .xor :: .push 0 :: .jumpi :: .push base :: .add :: .push 0 :: .codecopy :: _ =>
      match dst with
      | .push off :: .add :: .push 0 :: .codecopy :: _ =>
        return ⟨.table base off upper,src.take 14,dst.take 4,(·-2)⟩
      | .push off :: .add :: .push 0 :: .push addr :: .extcodecopy :: _ =>
        return ⟨.rom base off upper addr,src.take 14,dst.take 5,(·-2)⟩
      | _ => none
    | _ => none
  | .push x :: .mstore :: _ => return ⟨.store x,src.take 2,src.take 2,(·-1)⟩
  | .push x :: .swap 1 :: .codecopy :: _ => return ⟨.fill x,src.take 3,src.take 3,(·-2)⟩
  | .push x :: .jump :: _ => return ⟨.jump x false,src.take 2,dst.take 2,id⟩
  | .push x :: .jumpi :: _ => return ⟨.jump x true,src.take 2,dst.take 2,(·-1)⟩
  | .push x :: _ =>
    let form ← literalForm x dst
    if form.ops == [.push x] then none else return ⟨.word x form,[.push x],form.ops,(·+1)⟩
  | .cdsize :: _ => return ⟨.size,[.cdsize],visibleSize header,(·+1)⟩
  | .cdload :: _ => return ⟨.load,[.cdload],inputLoad header,id⟩
  | .callvalue :: _ => return ⟨.value,[.callvalue],[.callvalue],(·+1)⟩
  | .ret :: _ => return ⟨.finish false,[.ret],[.ret],id⟩
  | .revert :: _ => return ⟨.finish true,[.revert],[.revert],id⟩
  | _ => none

private def block (code page : List Nat) (header first last pos : Nat) (depth : Option Nat)
    (lines : Array Line) : Except String (Array Line) := do
  let mut x : Point := ⟨first,pos,depth⟩
  if first == last then return lines.push ⟨x,first,pos,.send⟩
  let mut src := code.drop first
  let mut dst := page.drop pos
  let mut out := lines
  let mut plain := #[]
  let mut begin_ := x
  for _ in [first:last] do
    if x.pc == last then break
    let some (op,n) := decode src | throw s!"unknown flat instruction at {x.pc}"
    let step := match op with
      | .dup 1 | .push _ => special header (window 14 src) (window 5 dst)
      | _ => special header [op] []
    if plain.size > 0 && (step.isSome || plain.size ≥ 32) then
      out := out.push ⟨begin_,x.pc,x.pos,.plain plain.toList⟩
      plain := #[]
    if let some step := step then
      let some a := path src 0 step.src | throw s!"bad flat sequence at {x.pc}"
      let some b := path dst 0 step.dst | throw s!"bad packed sequence at {x.pc}, page offset {x.pos}"
      out := out.push ⟨x,x.pc+a,x.pos+b,step.rule⟩
      x := x.after (x.pc+a) (x.pos+b) step.change
      src := src.drop a
      dst := dst.drop b
    else
      let some (other,m) := decode dst | throw s!"unknown packed instruction at {x.pos}"
      unless op == other && stationary op do throw s!"unmatched instruction at {x.pc}, page offset {x.pos}"
      if plain.isEmpty then begin_ := x
      plain := plain.push op
      x := x.after (x.pc+n) (x.pos+m) (height · op)
      src := src.drop n
      dst := dst.drop m
  unless x.pc == last do throw s!"block at {first} crosses boundary {last}"
  if plain.size > 0 then out := out.push ⟨begin_,x.pc,x.pos,.plain plain.toList⟩
  return out

/-- A row describes a half-open interval of the flat code, its local PC
    and the required height, or a dash for a terminal failure. Empty
    intervals are stubs that call the next account. -/
def discoverPlan (code page : List Nat) (header : Nat) (bounds : String) : Except String Plan := do
  let number (s : String) : Except String Nat := match s.toNat? with
    | some n => .ok n
    | none => .error s!"expected a natural number, got {s}"
  let mut lines := #[]
  for row in bounds.splitOn "\n" do
    if row.isEmpty then continue
    let [start,stop,pos,depth] := row.splitOn " " | throw s!"bad page boundary {row}"
    let h ← if depth == "-" then pure none else some <$> number depth
    lines ← block code page header (← number start) (← number stop) (← number pos) h lines
  let mut index := Trie.nil
  for l in lines, i in [:lines.size] do
    let pc := l.point.pc
    if (index.get pc).isSome then throw s!"duplicate packed boundary at {pc}"
    index := index.put (pc+1) pc i
  return ⟨lines.size,DAG.index lines.toList,index⟩

end Tarn.Tx.PackedCall
