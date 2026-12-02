/-
A branch on an input, proved on both sides.

`pick` is written in the kernel language: `x * x` where `c` is not zero, `x + x`
where it is. The bytecode is assembled by hand and computes only the side it
needs; the two sides join before the return, and the code after the join is
checked once.
-/
import Adder.Sound
import Adder.Gen

namespace Adder.IteToy

def pick : K (List V) := do
  let c ← arg 0
  let x ← arg 1
  let zero ← const 0
  -- The condition as a field element: zero exactly when `c` is zero mod p.
  let cond ← c + zero
  let square ← x * x
  let twice ← x + x
  let r ← ite cond.asWord square twice
  return [r]

/--
       0  PUSH32 p
      33  PUSH1 36, CALLDATALOAD          x
      36  DUP2, PUSH0, PUSH1 4, CALLDATALOAD, ADDMOD   the condition, reduced
      42  PUSH1 50, JUMPI                 to the square where it is not zero
      45  DUP1, ADDMOD                    x + x
      47  PUSH1 53, JUMP
      50  JUMPDEST, DUP1, MULMOD          x * x
      53  JUMPDEST                        the join: the result, either way
      54  PUSH0, MSTORE, PUSH1 32, PUSH0, RETURN
-/
def code : List Nat := bytesOf 60 0x7f30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001602435815f6004350860325780086035565b80095b5f5260205ff3

/-- Node 3 is the condition, 4 the square, 5 the double, 6 the `ite`. -/
abbrev ctx : Ctx :=
  ⟨Gen.ofList (compile pick).nodes, 7, (Gen.tableOf code).1, (Gen.tableOf code).2, code, [6]⟩

theorem ctx_ok : CtxOk (compile pick).nodes ctx := ⟨by decide +kernel, by decide +kernel⟩

/-! The checker states. Each lists the stack from the top. -/

/-- Where the square is computed. -/
def thenStart : CState := ⟨50, [.word 36, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- Where the double is computed. -/
def elseStart : CState := ⟨45, [.word 36, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- At the join, coming from the square. -/
def thenEnd : CState := ⟨53, [.val 4 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000], []⟩

/-- At the join, coming from the double. -/
def elseEnd : CState := ⟨53, [.val 5 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000], []⟩

/-- At the join, as both sides may read it: the `ite` node. -/
def joined : CState := ⟨53, [.val 6 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000], []⟩

theorem forks : forkValOk ctx 9 ⟨0, [], []⟩ 3 thenStart elseStart [3] = true := by decide +kernel

theorem then_side : segOk ctx 3 thenStart thenEnd [4] = true := by decide +kernel

theorem else_side : segOk ctx 4 elseStart elseEnd [5] = true := by decide +kernel

theorem then_joins : chooseOk ctx 3 true thenEnd joined = true := by decide +kernel

theorem else_joins : chooseOk ctx 3 false elseEnd joined = true := by decide +kernel

theorem returns_it : lastOk ctx 6 joined [] = true := by decide +kernel

/-- On every calldata the code returns what `pick` denotes, whichever side it takes. -/
theorem pick_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd code (denote pick cd) := by
  have h : Reaches cd ctx.code ⟨0, [], []⟩
      (.returns (ctx.outs.map (den cd (loopsOf cd (compile pick).bodies) noEnv (compile pick).nodes))) :=
    forkVal_sound ctx_ok hcd forks (start_ok cd _ noEnv _)
      (fun hnz _ hm => seg_sound ctx_ok hcd then_side hm fun _ hm' =>
        last_sound ctx_ok hcd returns_it (choose_sound ctx_ok hcd hnz then_joins hm'))
      (fun hz _ hm => seg_sound ctx_ok hcd else_side hm fun _ hm' =>
        last_sound ctx_ok hcd returns_it (choose_sound ctx_ok hcd hz else_joins hm'))
  have e : ctx.outs = (compile pick).outs := by decide +kernel
  rw [e] at h
  exact h

/-- A side that computes the wrong arm cannot be read as the `ite`. -/
example : chooseOk ctx 3 false thenEnd joined = false := by decide +kernel

end Adder.IteToy

/-- info: 'Adder.forkVal_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.forkVal_sound

/-- info: 'Adder.IteToy.pick_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.IteToy.pick_bytecode
