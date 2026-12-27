/- The raw Airbender verifier in a frame of EthLib, at Osaka.

   A frame that runs these bytes and ends without an error has returned what
   the Lean source computes on its calldata. The two runtimes are those of
   `Statements` and `ArtifactSat0`. What stays a premise is `Hosted`: the
   satellite is deployed where the code calls it. No bound on gas is asked. -/
import Statements
import Satellite

namespace AirFrame
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32
open Osaka Osaka.Tx

/-- The account of the satellite. -/
def sat : Nat := 0xb565f1bda372a69158b97e2d0445f839daf52786

/-- The satellite's instructions end here, and its tables begin. -/
def size : Nat := 2377

/-! ### The table of the satellite

`flowCode` asks for what is known of the stack at each JUMPDEST. This finds it
by running the code over known words. It is not trusted: the kernel runs the
pass with the table that comes out. -/

namespace Table

partial def walk (code : Array Nat) (seen : Array (List Label)) : List (Nat × Label) → Array (List Label)
  | [] => seen
  | (p,l) :: rest =>
    match code[p]? with
    | none => walk code seen rest
    | some 0x5b =>
      if (seen[p]?.getD []).contains l then walk code seen rest
      else walk code (seen.modify p (l :: ·)) ((p+1,l) :: rest)
    | some b =>
      let near := (code.extract p (p+33)).toList
      let word := Walk.putWord near
      let on := fun s => (p + 1 + width b,s)
      let to := fun s => ((Known.nth l.1 0).map fun d => (d,s)).toList
      match act b with
      | .jump => walk code seen (to (l.1.drop 1,l.2) ++ rest)
      | .jumpi => walk code seen (to (l.1.drop 2,l.2) ++ on (l.1.drop 2,l.2) :: rest)
      | a => walk code seen (((flow .nil code.size word a l).getD []).map on ++ rest)

/-- `Tarn.Trie`: 0 is at the root, odd places go left and even ones right. -/
def trie : (depth : Nat) → List (Nat × List Label) → Labels
  | 0, _ | _, [] => .nil
  | depth+1, entries =>
    let half := fun (r : Nat) => entries.filterMap fun (p,l) =>
      if p ≠ 0 ∧ p % 2 = r then some ((p-1)/2,l) else none
    .node ((entries.find? (·.1 == 0)).map (·.2)) (trie depth (half 1)) (trie depth (half 0))

open Lean in
partial def quote (t : Labels) : MetaM Expr := do
  let kind := toTypeExpr (List Label)
  match t with
  | .nil => return mkApp (mkConst ``Trie.nil) kind
  | .node v l r => return mkApp4 (mkConst ``Trie.node) kind (toExpr v) (← quote l) (← quote r)

end Table

open Lean Meta Elab Tactic in
/-- Found from the bytes of the satellite. -/
def labels : Labels := by
  run_tac
    let literal (name : Name) : MetaM Nat := do
      let some body := (← getConstInfo name).value? | throwError "{name} has no value"
      let some n ← getNatValue? body | throwError "{name} is no literal"
      return n
    let n ← literal ``ArtifactSat0.codeNat
    let len ← literal ``ArtifactSat0.codeLen
    let code := (Array.range size).map fun i => (n >>> (8*(len-1-i))) % 256
    let seen := Table.walk code (Array.replicate size []) [(0,([],false))]
    let entries := (List.range size).filterMap fun p =>
      match seen[p]! with | [] => none | l => some (p,l)
    closeMainGoalUsing `labels fun _ _ => Table.quote (Table.trie 16 entries)

/-! ### The two passes -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem main_guarded : guarded sat Verified.code 0 false 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem satellite_flow : flowCode labels false (ArtifactSat0.code.take size) false false = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem satellite_length : ArtifactSat0.code.length = 22153 := by decide +kernel

theorem satellite_plain {callee : ByteArray} (same : ArtifactSat0.code = bytes callee) :
    delegatedAddress callee = none := by
  have len : callee.size = 22153 := by rw [← length_bytes,← same]; exact satellite_length
  unfold delegatedAddress
  rw [dite_eq_right]
  intro h
  simp only [isValidDelegation,Bool.and_eq_true,decide_eq_true_eq] at h
  exact absurd (h.1.symm.trans len) (by decide)

/-! ### The frame -/

/-- The call that the message makes, on a chain that knows the satellite. -/
noncomputable def input (msg : Osaka.Msg) : Tarn.Call :=
  { inputOf msg with chain := { ethChain with codeAt := fun a => if a = sat then ArtifactSat0.code else [] } }

variable {msg : Osaka.Msg} {s : TransactionState} {u : Substate} {g : Nat} {z : Osaka.Frame} {callee : ByteArray}

/-- A frame that succeeds returned the words of the Lean verifier. -/
theorem frame_result (eth : Osaka.Executes msg s u g z) (code : Verified.code = bytes msg.code)
    (satellite : ArtifactSat0.code = bytes callee) (hosted : Hosted sat callee (start msg s u g) z)
    (success : z.error = none) :
    ∃ ws, _root_.verify.asWords (input msg) = .ok ws ∧ bytes z.output = wordsBytes ws := by
  have first : Here sat Verified.code (start (Meter := Nat) msg s u g) := ⟨rfl,code.symm,0,main_guarded,.none⟩
  have whole : bytes callee = ArtifactSat0.code.take size ++ ArtifactSat0.code.drop size := by
    rw [List.take_append_drop]; exact satellite.symm
  have plain := satellite_plain satellite
  have knows : (input msg).chain.codeAt sat = ArtifactSat0.code := by
    show (if sat = sat then ArtifactSat0.code else []) = _
    exact ite_eq_left rfl
  have out := successful_run_agrees g code
    (⟨rfl,rfl,rfl,(input_ok msg s u g).hash⟩ : Inputs (input msg) (start (Meter := Nat) msg s u g))
    (Verified.stock (input msg) knows) eth
    (matching main_guarded satellite_flow whole plain first hosted (by decide +kernel) (knows.trans satellite))
    (disciplined main_guarded satellite_flow whole plain first hosted) success
  cases he : _root_.verify.asWords (input msg) with
  | ok ws => rw [he] at out; exact ⟨ws,rfl,out.output⟩
  | error => rw [he] at out; exact absurd (out.error.symm.trans success) nofun

/-- info: 'AirFrame.frame_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_result

end AirFrame
