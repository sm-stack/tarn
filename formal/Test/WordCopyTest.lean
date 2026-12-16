/-
Two calldata words moved down by one word, with a real back edge,
overlapping ranges and a return through the caller's continuation.
-/
import Adder.Proof.HeapCall
import Adder.Proof.Reopen
import Adder.Gen.Gen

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

private theorem wordAt (cd : Call) (base o : Nat) (h : o ≤ 32) :
    loadWord (copyData cd.data 0 base 64 (fun _ => 0)) (base+o) = cd o := by
  unfold Call.word loadWord
  apply congrArg (fun bs => beNat bs 0)
  apply bytesAt_congr
  intro i hi
  simp only [copyData, ite_eq_left (show base ≤ base+o+i ∧ base+o+i < base+64 from ⟨by omega,by omega⟩),
    show base+o+i-base = o+i by omega, Nat.zero_add, Nat.mod_mod]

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
  unfold input
  rw [wordAt cd 576 0 (by decide), wordAt cd 576 32 (by decide)]

/-- info: 'Adder.Kernel.WordCopy.Test.relocate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms relocate

/-- Stage a length and two calldata words, retire the source and return
    the new packed image from a different address. -/
def packCode := bytesOf 227
  0x60405f6102a0376002610280526102e05f5261028061001c61003c565b6102e06101405261026061016052610220610035610064565b6060610260f35b60405260605260605151602002602001806060515f5161005a6100a9565b5f51015f52604051565b6040526060526101605160605152610140515160200260200180610140516101605161008e6100a9565b80610140510161014052610160510180610160525f52604051565b926101c0526101e05261020052610200516101c05101610200516101e05103610200515b805182820152602001808314156100cd5750505056

abbrev packCtx := context packCode
theorem valid : CtxOk [] packCtx := ⟨by decide +kernel, by decide +kernel⟩
theorem routineOk : routine packCtx 169 = true := by decide +kernel
theorem stageOk : saveOk packCtx 60 169 = true := by decide +kernel
theorem packOk : restoreOk packCtx 100 169 = true := by decide +kernel

example : saveOk (context (setN packCode 71 0x50)) 60 169 = false := by decide +kernel
example : saveOk (context (setN packCode 95 0x50)) 60 169 = false := by decide +kernel
example : restoreOk (context (setN packCode 114 0x50)) 100 169 = false := by decide +kernel
example : restoreOk (context (setN packCode 152 0x50)) 100 169 = false := by decide +kernel

theorem pack (cd : Call) : Runs cd packCode (.returns [2,cd 0,cd 32]) := by
  have hq := back_reaches cd packCode (.returns [2,cd 0,cd 32])
  let z := fun _ : Nat => 0
  let a := copyData cd.data 0 672 64 z
  let b := storeWord a 640 2
  let m := storeWord b 0 736
  have first : Rom.Block cd packCode [.push 64,.push 0,.push 672,.cdcopy,
      .push 2,.push 640,.mstore,.push 736,.push 0,.mstore,.push 640,.push 28,.push 60]
      [] z [60,28,640] m := by
    exact .cons (t := [64]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [0,64]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [672,0,64]) (n := z) (fun _ _ => rfl) <|
      .cons (t := []) (n := a) (fun _ _ => rfl) <|
      .cons (t := [2]) (n := a) (fun _ _ => rfl) <|
      .cons (t := [640,2]) (n := a) (fun _ _ => rfl) <|
      .cons (t := []) (n := b) (fun _ _ => rfl) <|
      .cons (t := [736]) (n := b) (fun _ _ => rfl) <|
      .cons (t := [0,736]) (n := b) (fun _ _ => rfl) <|
      .cons (t := []) (n := m) (fun _ _ => rfl) <|
      .cons (t := [640]) (n := m) (fun _ _ => rfl) <|
      .cons (t := [28,640]) (n := m) (fun _ _ => rfl) <|
      .cons (t := [60,28,640]) (n := m) (fun _ _ => rfl) .nil
  have header : loadWord m 640 = 2 := by
    unfold m b
    rw [loadWord_store_other _ _ rfl rfl (by decide),loadWord_store_same]; rfl
  have payload : readWords m 640 3 = [2,cd 0,cd 32] := by
    rw [readWords,header,unchanged 2 (640+32) (m := a) (by
      intro i hi _
      unfold m b
      rw [storeWord_out _ _ _ (by omega),storeWord_out _ _ _ (by omega)])]
    change 2 :: [loadWord a (672+0), loadWord a (672+32)] = _
    unfold a z
    rw [wordAt cd 672 0 (by decide), wordAt cd 672 32 (by decide)]
  refine first.back valid hq (pc := 0) (pc' := 27) (by decide +kernel) ?_
  refine hq _ ⟨60,[28,640],m⟩ (by
    simp only [step, show decode (drop 27 packCode) = some (.jump,1) by decide +kernel,
      execI, show isDest packCode 60 = true by decide +kernel, ite_true]) ?_
  refine save_call valid hq (floor := 608) (ret := 28) stageOk routineOk
    (by decide +kernel) (by decide) 2 640 736 [] m (by decide) (by decide) (by decide)
    (by decide) header (by unfold m; rw [loadWord_store_same]; rfl) ?_
  intro t h _ _
  let x := storeWord t 320 736
  let y := storeWord x 352 608
  have middle : Rom.Block cd packCode [.jumpdest,.push 736,.push 320,.mstore,
      .push 608,.push 352,.mstore,.push 544,.push 53,.push 100] [] t [100,53,544] y := by
    exact .cons (t := []) (n := t) (fun _ _ => rfl) <|
      .cons (t := [736]) (n := t) (fun _ _ => rfl) <|
      .cons (t := [320,736]) (n := t) (fun _ _ => rfl) <|
      .cons (t := []) (n := x) (fun _ _ => rfl) <|
      .cons (t := [608]) (n := x) (fun _ _ => rfl) <|
      .cons (t := [352,608]) (n := x) (fun _ _ => rfl) <|
      .cons (t := []) (n := y) (fun _ _ => rfl) <|
      .cons (t := [544]) (n := y) (fun _ _ => rfl) <|
      .cons (t := [53,544]) (n := y) (fun _ _ => rfl) <|
      .cons (t := [100,53,544]) (n := y) (fun _ _ => rfl) .nil
  have data : readWords y 736 3 = [2,cd 0,cd 32] := by
    refine (unchanged _ _ ?_).trans (h.words.trans payload)
    intro i hi _
    unfold y x
    rw [storeWord_out _ _ _ (by omega),storeWord_out _ _ _ (by omega)]
  refine middle.back valid hq (pc := 28) (pc' := 52) (by decide +kernel) ?_
  refine hq _ ⟨100,[53,544],y⟩ (by
    simp only [step, show decode (drop 52 packCode) = some (.jump,1) by decide +kernel,
      execI, show isDest packCode 100 = true by decide +kernel, ite_true]) ?_
  refine restore_call valid hq (floor := 608) (ret := 53) packOk routineOk
    (by decide +kernel) (by decide) 2 736 608 544 [] y (by decide) (by decide) (by decide)
    (by decide) (by decide) (List.cons.inj data).1 ?_ ?_ ?_
  · unfold y x
    rw [loadWord_store_other _ _ rfl rfl (by decide),loadWord_store_same]; rfl
  · unfold y
    rw [loadWord_store_same]; rfl
  intro u hu _ _ _ _ _
  have finish : Rom.Block cd packCode [.jumpdest,.push 96,.push 608] [] u [608,96] u :=
    .cons (t := []) (n := u) (fun _ _ => rfl) <|
      .cons (t := [96]) (n := u) (fun _ _ => rfl) <|
      .cons (t := [608,96]) (n := u) (fun _ _ => rfl) .nil
  refine finish.back valid hq (pc := 53) (pc' := 59) (by decide +kernel) (reaches_done ?_)
  rw [step, show decode (drop 59 packCode) = some (.ret,1) by decide +kernel]
  change Adder.Step.done (.returns (readWords u 608 3)) = _
  rw [hu.words,data]

/-- info: 'Adder.Kernel.WordCopy.Test.pack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pack

-- The first buffer needs no transfer. The second may already be in
-- place, or come from higher memory. Reject damage to a later source.
example : downward 544 [544,608] [[1],[]] = true := by decide +kernel
example : downward 544 [544,928] [[1],[3,4]] = true := by decide +kernel
example : downward 544 [544,576] [[1],[]] = false := by decide +kernel
example : downward 544 [544,W-32] [[1],[]] = false := by decide +kernel
example : downward 544 [544] [[1],[]] = false := by decide +kernel

/-- info: 'Adder.Kernel.WordCopy.slide_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms slide_turn

end Adder.Kernel.WordCopy.Test


namespace Adder.Kernel.WordCopy
/-- info: 'Adder.Kernel.WordCopy.compact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compact
/-- info: 'Adder.Kernel.WordCopy.save_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms save_call
/-- info: 'Adder.Kernel.WordCopy.restore_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms restore_call
end Adder.Kernel.WordCopy

namespace Adder.Kernel.WordCopy

/-- A zero-length payload consumes a header. The following payload moves
    on a change of order, and its previous base is no longer valid. -/
example (e : Env) (lo a b : Nat) :
    (layout lo [[],[a,b]] e).base 3 = lo + 64 ∧
    (layout lo [[a,b],[]] e).base 3 = lo + 128 ∧
    ¬ Shape (layout lo [[a,b],[]] e) 0 [[],[a,b]] := by
  simp [Shape,layout,withRegs,laid,layBase,caps,nth,Nat.add_assoc]

/-- info: 'Adder.Kernel.WordCopy.reclaim_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reclaim_state

end Adder.Kernel.WordCopy

namespace Adder.Kernel.WordCopy.Test

private def swap : Ctx :=
  ⟨Gen.ofList [.avar 0, .avar 1, .num 0, .anew 2 2],4,.nil,0,[],[]⟩

-- Physical slot 0 keeps parameter 1. Slot 1 takes the fresh result.
example : bindArrays swap [3,1] [1,0] [1,3] = true := by decide +kernel
example : bindArrays swap [3,1] [1,0] [3,1] = false := by decide +kernel
example : handoff swap [1,0] [0,1] = true := by decide +kernel
example : handoff swap [3,3] [0,1] = true := by decide +kernel
example : handoff swap [1,0] [1,0] = false := by decide +kernel
example : handoff swap [1,0] [0] = false := by decide +kernel
example : handoff swap [1,0] [0,3] = false := by decide +kernel
example : descriptors [77] 544 [[],[3,4],[1]] = [576,0,608,2,704,1,77] := by decide +kernel

/-- info: 'Adder.Kernel.WordCopy.reclaim_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reclaim_turn

end Adder.Kernel.WordCopy.Test
