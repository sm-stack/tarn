import Tarn
import Tarn.Tx.Spec.Sweep

namespace SpecChecks

private theorem hidden : True := True.intro

theorem visible : True := True.intro

/-- error: missing public theorem SpecChecks.visible in axioms_within -/
#guard_msgs in
axioms_within [propext, Quot.sound] for hidden

theorem extensional (x y : Prop) (h : x ↔ y) : x = y := propext h

/-- error: SpecChecks.extensional depends on propext, outside the allowed set -/
#guard_msgs in
axioms_within [Quot.sound] for visible extensional

theorem proof_1 (x y : Prop) (h : x ↔ y) : x = y := propext h

/-- error: missing public theorem SpecChecks.proof_1 in axioms_within -/
#guard_msgs in
axioms_within [propext, Quot.sound] for visible extensional

/-- error: SpecChecks.proof_1 depends on propext, outside the allowed set -/
#guard_msgs in
axioms_within [Quot.sound] for proof_1 visible extensional

-- Lean reserves this name only after the definition is added.
theorem f.eq_2 (x y : Prop) (h : x ↔ y) : x = y := propext h
def f (n : Nat) := n

/-- error: missing public theorem SpecChecks.f.eq_2 in axioms_within -/
#guard_msgs in
axioms_within [propext, Quot.sound] for visible extensional proof_1
  Tarn.Tx.SlotsApart.fits Tarn.Tx.SlotsApart.«exists»

/-- error: SpecChecks.f.eq_2 depends on propext, outside the allowed set -/
#guard_msgs in
axioms_within [Quot.sound] for f.eq_2 visible extensional proof_1

axioms_within [propext, Quot.sound] for visible extensional proof_1 f.eq_2
  Tarn.Tx.SlotsApart.fits Tarn.Tx.SlotsApart.«exists»

end SpecChecks

-- The tactic's early warning must agree with the actual pin inventory.
run_cmd do
  let source := include_str "../../../src/project/pins.rs"
  let mut names := #[]
  for entry in (source.splitOn "    (\n").drop 1 do
    let lines := entry.splitOn "\n"
    let role := lines[2]!.trimAscii.toString
    if ["Semantic,", "Optional,", "Plain,"].contains role then
      let path := (lines[0]!.splitOn "\"")[1]!
      names := names.push ("Tarn." ++ path.replace "/" ".")
  unless names.toList.mergeSort == Tarn.Tx.Spec.tiers.mergeSort do
    throwError "the tier warning and the pin inventory disagree"

open Tarn Tarn.Tx

example (a : Nat) (ha : a < W) : a ≠ wadd a 1 := by tx_apart

example (a b : Nat) (h : SlotsApart [⟨a,3⟩,⟨b,2⟩]) :
    wadd b 1 ≠ wadd a 2 := by tx_apart

example (key : Nat → Nat) (hs : List Nat) (a b : Nat) (h : ApartOn key 2 hs [])
    (ha : a ∈ hs) (hb : b ∈ hs) (ne : a ≠ b) : wadd (key a) 0 ≠ wadd (key b) 1 := by tx_apart

example : SlotsApart [⟨tableHash [[1],[2]] [1],3⟩,⟨tableHash [[1],[2]] [2],1⟩] := by
  tx_premises_hold

private def reader (s : Own) := s.slot (wadd 2 0) % W

example : Framed (fun s => reader s ≤ 10) [⟨2,1⟩] := by tx_framed [reader]

example (key : Nat → Nat) (hs : List Nat) (a b : Nat)
    (h : SlotsApart (hs.map fun k => ⟨key k,2⟩)) (ha : a ∈ hs) (hb : b ∈ hs) :
    wadd (key a) 0 ≠ wadd (key b) 1 := by tx_apart

example : Outside 7 [⟨3,1⟩,⟨2,1⟩] := by tx_apart

namespace SweepTest
open Tarn.Surface

def observe (a : U256) : Tx (List Nat) := pure [a.val]
def update (a : U256) : Tx (List Nat) := do
  sstore 3 a.val
  pure []

contract sample [observe "observe(uint256)(uint256)", update "update(uint256)()"]
tx_derive Plain for sample
tx_derive OnlyReads for observe

example (cd : TxCall) (s : Own) (P : Run → Prop) (fails : ∀ e, P (.reverts e))
    (h : ∀ x : Tx (List Nat), P (x cd s)) : P (sample cd s) := by
  tx_methods
  case observe => exact h _
  case update => exact h _

def bound (s : Own) := reader s ≤ 10
instance : Framed bound [⟨2,1⟩] := by tx_framed [bound, reader]

example (cd : TxCall) (s : Own) (i : bound s) :
    Run.wp (Preserves bound) (sample cd s) (Leaves bound) := by
  tarn_invariant

example : Upholds (fun _ => True) bound sample := by tarn_invariant

end SweepTest

namespace LiftChecks

def takeDigest (_ : Bytes32) : Tx (List Nat) := pure []
theorem digest (d : Bytes32) : Tx.Succeeds .any (fun _ _ => True) (takeDigest d)
    (fun _ _ out _ => out = []) := fun _ _ _ => rfl

/-- error: encoded Bytes32 arguments need an explicit method hit. Use calldata or supply a hit via tx_runtime -/
#guard_msgs in
tx_runtime_spec? runtime_digest from digest

def flag : Tx Bool := pure true
theorem flagResult : Tx.Succeeds .any (fun _ _ => True) flag
    (fun _ _ out _ => out = true) := fun _ _ _ => rfl

/-- error: unsupported runtime return type Bool. Expected List Nat, U256, Address or Bytes32 -/
#guard_msgs in
tx_runtime_spec? runtime_flag from flagResult

def deployment : Prop := ∀ (words : List Nat) (cd : TxCall) (s : Own),
    words.length = 1 → Runs cd s ([] ++ wordsBytes words) (SweepTest.sample cd s)

/-- error: tx_runtime_spec? needs plain Verified.code. Write the deployment premise and immutable bytes explicitly -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftTermElabM do
  let some type := (← Lean.getConstInfo ``deployment).value? | throwError "missing deployment type"
  Tarn.Tx.Spec.requirePlainDeployment type

end LiftChecks
