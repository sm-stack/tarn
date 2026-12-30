/- Claims about methods as a Spec writes them, `tarn_spec` that proves them, and
   what the claims do not say: a method that always reverts has every
   `OnSuccess`, and with no answer allowed a method that calls has every claim. -/
import Tarn
import Tarn.Tx.Spec.Auto

namespace Test.Claims
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

error! LimitReached (value : U256)
event! Incremented (indexed who : Address) (value : U256)

storage! Counter { value : U256, held : Mapping Address U256 }

def count : View U256 := Counter.value.get

/-- Adds `amount` and returns the new count. Past 100 it reverts. -/
def increase (amount : U256) : Tx U256 := tarn_do
  let sender ← caller
  let old ← Counter.value.get
  let new ← old + amount
  Core.req (new ≤ 100) (LimitReached old)
  Counter.value.set new
  Incremented.emit (Address.ofWord sender) new
  return new

/-- Never returns. -/
def stuck : Tx U256 := tarn_do
  let old ← Counter.value.get
  Core.req (old < old) (LimitReached old)
  return old

/-- Asks `token` for a word. -/
def ask (token : Address) : Tx U256 := tarn_do
  let _ ← Tx.call token.val 0 (W - 1) (callData 0x18160ddd [])
  let old ← Counter.value.get
  return old

/-- Moves `amount` from the sender to `to`. -/
def move (to : Address) (amount : U256) : Tx Unit := tarn_do
  let sender ← caller
  let mine ← Counter.held.get (Address.ofWord sender)
  Counter.held.set (Address.ofWord sender) (← mine - amount)
  let theirs ← Counter.held.get to
  Counter.held.set to (← theirs + amount)

contract dispatch [count "count()(uint256)", increase "increase(uint256)(uint256)", stuck "stuck()(uint256)", ask "ask(address)(uint256)", move "move(address,uint256)"]

/-! ### Claims and their proofs -/

def identity (x : U256) : Pure U256 := pure x
contract grades [identity, count, increase]

open scoped Std.WP in
example (n : Nat) : RefinesTotal (fun _ => True) (Core.ret n : Pure Nat) (fun _ => n) := by
  tarn_spec

example : Tx.RefinesTotal .any (fun _ _ => True) (liftM count)
    (fun _ s => Counter.value.field.value s) := by
  tarn_spec

/-- The count. -/
def value (s : Own) : Nat := (Counter.value.field.value s).val

/-- Where the balance of `who` lies. -/
def heldAt (cd : TxCall) (who : Nat) : Nat := Tx.slot (Counter.held who) cd

/-- The balance of `who`. -/
def held (cd : TxCall) (s : Own) (who : Nat) : Nat := (Counter.held.field (heldAt cd who)).value s |>.val

theorem increase_result (amount : U256) :
    Tx.OnSuccess .any (fun _ _ => True) (increase amount) fun _ s new t =>
      new.val = value s + amount.val ∧ value t = new.val ∧ new.val ≤ 100 := by
  tarn_spec [value]

theorem increase_succeeds (amount : U256) :
    Tx.Succeeds .any (fun cd s => cd.static = false ∧ value s + amount.val ≤ 100) (increase amount) fun _ s new t =>
      new.val = value s + amount.val ∧ value t = new.val := by
  tarn_spec [value]

theorem increase_limit (amount : U256) :
    Tx.RevertsWith .any (fun _ s => 100 < value s + amount.val ∧ value s + amount.val < W) (increase amount)
      fun _ s => LimitReached (Counter.value.field.value s) := by
  tarn_spec [value]

theorem increase_reverts (amount : U256) :
    Tx.Reverts .any (fun _ s => 100 < value s + amount.val) (increase amount) := by
  tarn_spec [value]

/-- A method that only reads. -/
theorem count_value : Tx.Succeeds .any (fun _ _ => True) (liftM count) fun _ s n t => n.val = value s ∧ t = s := by
  tarn_spec [value]

/-- The distance of two slots is a condition that the claim shows. -/
theorem move_result (to : Address) (amount : U256) :
    Tx.OnSuccess .any (fun cd _ => heldAt cd cd.sender ≠ heldAt cd to.val) (move to amount) fun cd s _ t =>
      held cd t cd.sender = held cd s cd.sender - amount.val ∧ amount.val ≤ held cd s cd.sender ∧
      held cd t to.val = held cd s to.val + amount.val := by
  tarn_spec [held, heldAt]

/-! ### Invariants -/

/-- With a call in the middle and whatever it does to the count within the
    limit. -/
theorem ask_keeps (token : Address) : Tx.Keeps (value · ≤ 100) (fun _ _ => True) (ask token) := by
  tarn_spec [value]

theorem increase_keeps (amount : U256) : Tx.Keeps (value · ≤ 100) (fun _ _ => True) (increase amount) := by
  tarn_spec [value]

theorem increase_plain (amount : U256) : (increase amount).Plain := by tarn_spec
theorem ask_plain (token : Address) : (ask token).Plain := by tarn_spec

/-! ### The entry on an encoded call -/

/-- `increase` by its selector and the encoding of its argument. -/
theorem increase_encoded (code : List Nat) (model : ∀ cd s, Runs cd s code (dispatch cd s)) (amount : U256) (cd : TxCall)
    (s : Own) (free : cd.value = 0) (writes : cd.static = false) (room : value s + amount.val ≤ 100) :
    let input := External.input dispatch.methods[1] [.num amount.val] cd
    ∃ r, Runs input s code r ∧ r.wp .any fun
      | .returns out t => ∃ new : U256, out = [new.val] ∧ new.val = value s + amount.val ∧ value t = new.val
      | _ => False :=
  (increase_succeeds amount).runs (fun new => [new.val]) (model _ _)
    (External.encoded_hit dispatch.distinct (List.getElem_mem _) [.word amount] (.inr free) rfl (ABI.Arg.decode [.word amount]) rfl)
    ⟨writes,room⟩

/-! ### What is not so -/

/-- A call and a state with the count at `n`. -/
def call : TxCall where
  data _ := 0
  size := 0
  value := 0
  chain := {hash := fun _ => 1}
  caller := 7
  static := false
  self := 8
  blockCtx := ⟨0,0,0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩
def holding (n : Nat) : Own := ⟨⟨fun _ => n,fun _ => 0,0⟩,[]⟩

theorem stuck_reverts : Tx.Reverts .any (fun _ _ => True) stuck := by tarn_spec

/-- A method that always reverts does not succeed. -/
theorem stuck_never_succeeds (Q : TxCall → Own → U256 → Own → Prop) :
    ¬ Tx.Succeeds .any (fun _ _ => True) stuck Q := by
  intro h
  have := RunWith.ends_iff.mp (h call (holding 0) trivial)
  simp only [stuck, tx_storage, tx_wp, tx_frame, Nat.lt_irrefl, and_false] at this

/-- Near the limit `increase` is no success, and the condition is needed. -/
theorem increase_can_fail :
    ¬ Tx.Succeeds .any (fun cd _ => cd.static = false) (increase 1) fun _ _ _ _ => True := by
  intro h
  have := RunWith.ends_iff.mp (h call (holding 100) rfl)
  simp only [increase, holding, Incremented.emit, tx_storage, tx_wp, tx_frame] at this
  exact absurd this.2.1 (by decide)

/-- The error has its own value in it. -/
theorem increase_other_error :
    ¬ Tx.RevertsWith .any (fun _ s => value s = 100) (increase 1) fun _ _ => LimitReached 99 := by
  intro h
  have := RunWith.ends_iff.mp (h call (holding 100) rfl)
  simp only [increase, holding, Incremented.emit, tx_storage, tx_wp, tx_frame] at this
  exact absurd ((this.1 (by decide)).2 (by decide)) (by decide)

/-- A storage write in a static frame halts, which is no revert. -/
theorem static_write_never_reverts : ¬ Tx.Reverts .any (fun cd _ => cd.static = true) (increase 1) := by
  intro h
  have := RunWith.ends_iff.mp (h {call with static := true} (holding 0) rfl)
  simp only [increase, holding, Incremented.emit, tx_storage, tx_wp, tx_frame] at this
  exact absurd (this (by decide)) (by decide)

/-- A method that returns bytes that are no whole words has no `OnSuccess`,
    which speaks of a value. -/
theorem raw_no_success (Q : TxCall → Own → List Nat → Own → Prop) :
    ¬ Tx.OnSuccess .any (fun _ _ => True) (returnBytes [1]) Q :=
  fun h => h call (holding 0) trivial

/-- Nor has one that ends with SELFDESTRUCT. -/
theorem destroy_no_success (Q : TxCall → Own → Unit → Own → Prop) :
    ¬ Tx.OnSuccess .any (fun cd _ => cd.static = false) (Tx.destroy 7) Q :=
  fun h => h call (holding 0) rfl

/-! ### What a claim leaves open -/

/-- `OnSuccess` of a method that never returns holds, whatever it says. Prove
    `Succeeds` beside it. -/
theorem trap_always_reverts (Q : TxCall → Own → U256 → Own → Prop) : Tx.OnSuccess .any (fun _ _ => True) stuck Q := by
  tarn_spec

/-- Where no answer is allowed, a method that calls has every claim, here that
    it returns and that it does not. -/
theorem trap_no_answer (token : Address) :
    Tx.Succeeds (fun _ _ _ => False) (fun _ _ => True) (ask token) fun _ _ _ _ => False := by
  tarn_spec

/-- Conditions that no call has allow every claim too. -/
theorem trap_no_call (amount : U256) :
    Tx.Succeeds .any (fun cd _ => cd.static = true ∧ cd.static = false) (increase amount) fun _ _ _ _ => False := by
  tarn_spec

/-! ### The tactic itself -/

/--
info: Try this:
  [apply] tx_open
    simp +contextual only [stuck, tx_storage, tx_wp, tx_frame, *]
    tx_close
-/
#guard_msgs in
example : Tx.Reverts .any (fun _ _ => True) stuck := by tarn_spec?

set_option linter.unusedSimpArgs false in
/-- What it prints is a proof. -/
example (amount : U256) : Tx.OnSuccess .any (fun _ s => value s = 7) (increase amount) fun _ _ new _ =>
    new.val = 7 + amount.val := by
  tx_open
  simp only [value, tx_storage, tx_field, tx_frame, tx_apart] at given_1
  simp +contextual only [increase, Incremented.emit, value, tx_storage, tx_wp, tx_frame, *]
  tx_close

/-- What is left is about numbers. -/
example (amount : U256) (small : amount.val ≤ 7) : Tx.OnSuccess .any (fun _ _ => True) (increase amount) fun _ s _ t =>
    value t * 2 ≤ value s * 2 + 14 := by
  tarn_spec [value]

/-- A result of a type that no words stand for. -/
structure Odd where
  n : Nat
/-- error: give an instance of Tarn.Tx.Shown, which says what words stand for a result of the type
  Odd -/
#guard_msgs in
example : Tx.OnSuccess .any (fun _ _ => True) (pure ⟨1⟩ : Tx Odd) fun _ _ _ _ => True := by tarn_spec

/-! ### What the proofs rest on -/

/-- info: 'Test.Claims.increase_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_result
/-- info: 'Test.Claims.increase_succeeds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_succeeds
/-- info: 'Test.Claims.increase_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_limit
/-- info: 'Test.Claims.increase_reverts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_reverts
/-- info: 'Test.Claims.count_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_value
/-- info: 'Test.Claims.move_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms move_result
/-- info: 'Test.Claims.ask_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ask_keeps
/-- info: 'Test.Claims.increase_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_keeps
/-- info: 'Test.Claims.increase_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_plain
/-- info: 'Test.Claims.ask_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ask_plain
/-- info: 'Test.Claims.increase_encoded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_encoded
/-- info: 'Test.Claims.stuck_reverts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stuck_reverts
/-- info: 'Test.Claims.stuck_never_succeeds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stuck_never_succeeds
/-- info: 'Test.Claims.increase_can_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_can_fail
/-- info: 'Test.Claims.increase_other_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_other_error
/-- info: 'Test.Claims.static_write_never_reverts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms static_write_never_reverts
/-- info: 'Test.Claims.raw_no_success' depends on axioms: [propext] -/
#guard_msgs in #print axioms raw_no_success
/-- info: 'Test.Claims.destroy_no_success' depends on axioms: [propext] -/
#guard_msgs in #print axioms destroy_no_success
/-- info: 'Test.Claims.trap_always_reverts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trap_always_reverts
/-- info: 'Test.Claims.trap_no_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trap_no_answer
/-- info: 'Test.Claims.trap_no_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trap_no_call

end Test.Claims
