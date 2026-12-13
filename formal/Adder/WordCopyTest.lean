/-
Two calldata words moved down by one word, with a real back edge,
overlapping ranges and a return through the caller's continuation.
-/
import Adder.WordCopy
import Adder.Gen

namespace Adder.Kernel.WordCopy.Test

def code := bytesOf 85
  0x60405f6102403760406102406102206014601b565b6040610220f35b926101c0526101e05261020052610200516101c05101610200516101e05103610200515b8051828201526020018083141561003f5750505056

def context (bs : List Nat) : Ctx := ⟨.nil,0,(Gen.tableOf bs).1,bs.length,bs,[]⟩

theorem checked : CtxOk [] (context code) := ⟨by decide +kernel, by decide +kernel⟩

example : routine (context (setN code 69 0x51)) 27 = false := by decide +kernel
example : routine (context (setN code 71 31)) 27 = false := by decide +kernel
example : routine (context (setN code 80 0x56)) 27 = false := by decide +kernel
example : routine (context (setN code 84 0x50)) 27 = false := by decide +kernel

private def input (cd : Call) := copyData cd.data 0 576 64 (fun _ => 0)

private theorem word (cd : Call) (o : Nat) (h : o ≤ 32) :
    loadWord (input cd) (576+o) = cd o := by
  unfold Call.word loadWord
  apply congrArg (fun bs => beNat bs 0)
  apply bytesAt_congr
  intro i hi
  simp only [input, copyData, if_pos (show 576 ≤ 576+o+i ∧ 576+o+i < 576+64 from ⟨by omega,by omega⟩),
    show 576+o+i-576 = o+i by omega, Nat.zero_add, Nat.mod_mod]

theorem relocate (cd : Call) : Runs cd code (.returns [cd 0,cd 32]) := by
  have hq := back_reaches cd code (.returns [cd 0,cd 32])
  have start : Rom.Block cd code [.push 64,.push 0,.push 576,.cdcopy,.push 64,.push 576,
      .push 544,.push 20,.push 27] [] (fun _ => 0) [27,20,544,576,64] (input cd) := by
    let z := fun _ : Nat => 0
    exact .cons (t := [64]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [0,64]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [576,0,64]) (n := z) (fun _ _ => rfl) <|
      .cons (t := []) (n := input cd) (fun _ _ => rfl) <|
      .cons (t := [64]) (n := input cd) (fun _ _ => rfl) <|
      .cons (t := [576,64]) (n := input cd) (fun _ _ => rfl) <|
      .cons (t := [544,576,64]) (n := input cd) (fun _ _ => rfl) <|
      .cons (t := [20,544,576,64]) (n := input cd) (fun _ _ => rfl) <|
      .cons (t := [27,20,544,576,64]) (n := input cd) (fun _ _ => rfl) .nil
  refine start.back checked hq (pc := 0) (pc' := 19) (by decide +kernel) ?_
  refine hq _ ⟨27,[20,544,576,64],input cd⟩ (by rfl) ?_
  refine call checked hq (pc := 27) (ret := 20) (by decide +kernel) (by decide +kernel)
    1 576 544 [] (input cd) (by decide) (by decide) (by decide) (by decide) ?_
  intro m hm _
  have finish : Rom.Block cd code [.jumpdest,.push 64,.push 544] [] m [544,64] m :=
    .cons (t := []) (n := m) (fun _ _ => rfl) <|
      .cons (t := [64]) (n := m) (fun _ _ => rfl) <|
      .cons (t := [544,64]) (n := m) (fun _ _ => rfl) .nil
  refine finish.back checked hq (pc := 20) (pc' := 26) (by decide +kernel) (reaches_done ?_)
  change Adder.Step.done (.returns (readWords m 544 2)) = _
  rw [hm]
  change Adder.Step.done (.returns [loadWord (input cd) (576+0),loadWord (input cd) (576+32)]) = _
  rw [word cd 0 (by decide), word cd 32 (by decide)]

/-- info: 'Adder.Kernel.WordCopy.Test.relocate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms relocate

end Adder.Kernel.WordCopy.Test
