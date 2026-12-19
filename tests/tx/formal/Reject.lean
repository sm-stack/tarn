/- Mutation tests on real instructions. Skip PUSH payloads, including
   the 32-byte event topic. The mutations preserve the byte offsets. -/
import Statements

-- Keep Tx on the checked StdDo path even when no reader runs.
open Tarn hiding dispatch
open Tarn.TxProto

-- The same automatic helper checks apply to scalar operands in Tx actions.
def badSlot (n : Nat) := Nat.succ n

/-- error: tarn_do: 'badSlot' uses unsupported pure helper 'Nat.succ' -/
#guard_msgs in
example (n : Nat) : Tx (List Nat) := tarn_do
  let amount ← sload (badSlot n)
  return [amount]

/-- error: Tarn: checked indexing requires an explicit bind, use let x ← xs[i] -/
#guard_msgs in
example (xs : Array Nat) (i : Nat) : Tx (List Nat) := tarn_do
  let n := xs[i]
  return [n]

/-- error: Tarn: checked unary minus requires an explicit bind, use ← Checked.Arithmetic.sub 0 x -/
#guard_msgs in
example (x : U256) : Tx (List Nat) := tarn_do
  let n := -x
  return [n.val]

namespace Verified

set_option maxRecDepth 8000

private def changeFirst (op replacement : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, n+1 => x :: changeFirst op replacement xs n
  | x :: xs, 0 =>
    if x = op then replacement :: xs
    else x :: changeFirst op replacement xs (if 0x60 ≤ x ∧ x ≤ 0x7f then x - 0x5f else 0)

private def rejected (op replacement : Nat) : Bool :=
  let bad := changeFirst op replacement code 0
  (walk bad bad.length {pc := 0}).valid && !IR.accepts bad dispatch.read cut

theorem rejectAddress : rejected 0x33 0x30 = true := by decide +kernel
theorem rejectDebit : rejected 0x55 0x5d = true := by decide +kernel
theorem rejectTopics : rejected 0xa3 0xa2 = true := by decide +kernel
theorem rejectSelector : rejected 0x14 0x10 = true := by decide +kernel

-- Both bytes project to ADD. Only the original can supply a caller.
theorem rejectProjectedGap :
    IR.accepts (changeFirst 0x33 0xfe code 0) dispatch.read cut = false := by decide +kernel

theorem rejectMissingJoin :
    IR.accepts code dispatch.read none = false := by decide +kernel

theorem rejectWrongTarget :
    IR.accepts code dispatch.read (cut.map fun (pc, n) => (pc+1, n)) = false := by decide +kernel

theorem rejectShortSuffix :
    IR.accepts code dispatch.read (cut.map fun (pc, n) => (pc, n-1)) = false := by decide +kernel

-- The joined suffix cannot replace the returned word with a storage write.
theorem rejectSuffixWrite :
    IR.accepts (code.set (code.length-1) 0x55) dispatch.read cut = false := by decide +kernel

-- A missing entry must never fall back to walking that function.
theorem rejectWrongHistory :
    IR.dispatchOk code (cut.getD (0, 0)).1
      [({ transferArm.1 with retId := 1 }, transferArm.2), balanceOfArm] dispatch.read = false :=
  by decide +kernel

end Verified

-- Guard actual reuse. Merely importing a theorem would leave the claim
-- independent of the stock checker. Only traverse proof dependencies.
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := [`Verified.bytecode]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some (.thmInfo t) := env.find? n then
      pending := t.value.getUsedConstants.toList ++ pending
  for n in [`Verified.transferCheck, `Verified.balanceOfCheck, `Verified.checkedReturn,
      `Tarn.TxProto.IR.segmented, `Tarn.Kernel.cforkVal_sound, `Tarn.Kernel.all2_rel,
      `Tarn.Kernel.last_sound, `Tarn.TxProto.walkRegion_sound] do
    unless seen.contains n do throwError "missing {n} in the proof graph"
