/- Mutation tests on real instructions. Skip PUSH payloads, including
   the 32-byte event topic. The mutations preserve the byte offsets. -/
import Statements

-- Keep Tx on the checked StdDo path even when no reader runs.
open Tarn hiding dispatch
open Tarn.Tx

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

open DAG

private def lower (bytes : List Nat) (l := cuts) :=
  check tidied.nodes witness l bytes tidied.body (cut 0 []) none

private def rejected (op replacement : Nat) : Bool :=
  let bad := changeFirst op replacement code 0
  bad != code && !lower bad

theorem original : lower code = true := by decide +kernel
theorem rejectAddress : rejected 0x33 0x30 = true := by decide +kernel
theorem rejectDebit : rejected 0x55 0x5d = true := by decide +kernel
theorem rejectTopics : rejected 0xa3 0xa2 = true := by decide +kernel
theorem rejectSelector : rejected 0x14 0x10 = true := by decide +kernel
theorem rejectInvalidOpcode : rejected 0x33 0xfe = true := by decide +kernel
theorem rejectEmptyRevert : rejected 0xfd 0xf3 = true := by decide +kernel

-- Bypass the first require with an unconditional jump.
theorem rejectDroppedGuard : rejected 0x57 0x56 = true := by decide +kernel

-- Also remove the source guard while retaining the same runtime and graph.
theorem rejectMissingRequire :
    (match tidied.body with
     | .require _ [] p => check tidied.nodes witness cuts code p (cut 0 []) none
     | _ => true) = false := by decide +kernel

-- Mutate PUSH1 0x11 in a real Panic payload, keeping the revert and stack.
private def panicIndex := (code.zip code.tail).idxOf (0x60,0x11) + 1
theorem rejectPanic :
    code[panicIndex]? = some 0x11 ∧ lower (code.set panicIndex 0x12) = false := by decide +kernel

/-- The code ends with the empty revert and the Panic that all checks share. -/
private def stubs := code.length - 27

-- Exercise a standalone revert at the empty-payload exit as well.
theorem standaloneRevert :
    check tidied.nodes witness cuts code (.revert (.words [])) (cut stubs []) none = true ∧
    check tidied.nodes witness cuts code (.revert (.words [0])) (cut stubs []) none = false :=
  by decide +kernel

/-- The block of the table, where `f` changes what is said of `transfer`. -/
private def route (f : Info → Info) : Bool :=
  match program.at0Block.exit with
  | .branch _ yes _ => blockOk tidied.nodes witness cuts code (infos.put (yes+1) yes (f transferInfo)) 2 program.at0Block
  | _ => false

theorem originalRoute : route id = true := by decide +kernel
theorem rejectMissingBlock : ((List.range 3).all fun k => !follows (program.eraseIdx k) tidied) = true := by decide +kernel
theorem rejectWrongTarget : route (fun i => {i with entry := {i.entry with pc := i.entry.pc+1}}) = false := by decide +kernel
theorem rejectWrongStack : route (fun i => {i with entry := {i.entry with tags := [.lit 1]}}) = false := by decide +kernel

-- The last RETURN of a word stands before the stubs.
private def short : Layout := {cuts with
  spans := cuts.spans.put code.length (stubs - 8) ⟨4,[]⟩}

theorem rejectShortSuffix : lower code short = false := by decide +kernel
theorem rejectSuffixWrite : lower (code.set (stubs-1) 0x55) = false := by decide +kernel

end Verified
