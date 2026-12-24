/- What follows a call of `SafeERC20`, for a Spec: only an answer that
   `Counts` gets past it, and its input is the ABI encoding of the arguments.
   No statement of a contract reads this file. -/
import Tarn.Tx.Std.SafeERC20
import Tarn.Tx.FieldProof
import Tarn.Proof.AbiWords

namespace Tarn.Tx.Std.SafeERC20
open Surface

variable {allowed : Allowed} {post : Resolved → Prop} {cd : TxCall} {s : Own} {token : Address}
  {data input refusal : List Nat}

private theorem low (token : Address) : token.val % 2^160 = token.val := Nat.mod_eq_of_lt token.bound

/-- What `answered` does, whole. -/
theorem answered_apply : answered token data refusal cd s =
    if data.length % W = 0 then
      .ask (.codeSize token.val) s fun size => if size % W = 0 then .reverts refusal else .pure () s
    else if 32 ≤ data.length % W ∧ replyAt data 0 = 1 then .pure () s else .reverts refusal := by
  show (if data.length % W = 0 then _ else _ : Tx Unit) cd s = _
  by_cases empty : data.length % W = 0
  · rw [ite_eq_left empty,ite_eq_left empty]
    show RunWith.ask (.codeSize (token.val % 2^160)) s _ = _
    rw [low]
    refine congrArg (RunWith.ask (.codeSize token.val) s) (funext fun size => ?_)
    show (Core.req (m := Tx) (decide (size % W ≠ 0)) refusal) cd s = _
    rw [check_apply]
    by_cases h : size % W = 0
    · rw [decide_eq_false (not_not_intro h),ite_eq_left h]; rfl
    · rw [decide_eq_true h,ite_eq_right h]; rfl
  · rw [ite_eq_right empty,ite_eq_right empty]
    show Run.bind (Core.req (m := Tx) (decide (32 ≤ data.length % W)) refusal cd s) _ = _
    rw [check_apply]
    by_cases long : 32 ≤ data.length % W
    · have fits : 0 + 32 ≤ data.length := by have := Nat.mod_le data.length W; omega
      rw [decide_eq_true long]
      show Run.bind (replyWord data 0 cd s) _ = _
      unfold replyWord
      rw [ite_eq_left fits]
      show Core.req (m := Tx) (decide (replyAt data 0 = 1)) refusal cd s = _
      rw [check_apply]
      by_cases word : replyAt data 0 = 1
      · rw [decide_eq_true word]; exact (ite_eq_left ⟨long,word⟩).symm
      · rw [decide_eq_false word]; exact (ite_eq_right fun h => word h.2).symm
    · rw [decide_eq_false long]; exact (ite_eq_right fun h => long h.1).symm

/-- An answer that is there and is not a true word is refused, one that is
    too short for a word among them. -/
theorem untrue (size : data.length % W ≠ 0) (no : ¬ (32 ≤ data.length % W ∧ replyAt data 0 = 1)) :
    answered token data refusal cd s = .reverts refusal := by
  rw [answered_apply,ite_eq_right size,ite_eq_right no]

/-- What follows a check of the answer runs only for an answer that counts,
    and in the same state. -/
theorem wp_answered {k : Unit → Tx (List Nat)} (refused : post (.reverts refusal))
    (go : Counts allowed token s data → Run.wp allowed (k () cd s) post) :
    Run.wp allowed ((answered token data refusal >>= k) cd s) post := by
  show Run.wp allowed (Run.bind (answered token data refusal cd s) fun a => k a cd) post
  rw [answered_apply]
  by_cases empty : data.length % W = 0
  · rw [ite_eq_left empty]
    intro size ok
    show Run.wp allowed (Run.bind (if size % W = 0 then .reverts refusal else .pure () s) fun a => k a cd) post
    by_cases h : size % W = 0
    · rw [ite_eq_left h]; exact refused
    · rw [ite_eq_right h]; exact go (.inl ⟨empty,size,ok,h⟩)
  · rw [ite_eq_right empty]
    by_cases h : 32 ≤ data.length % W ∧ replyAt data 0 = 1
    · rw [ite_eq_left h]; exact go (.inr h)
    · rw [ite_eq_right h]; exact refused

/-- What follows a call of the token runs only after one that did not fail
    and whose answer counts, in the state that the token left. -/
theorem wp_confirmed {k : Unit → Tx (List Nat)} (refused : post (.reverts refusal))
    (failure : ∀ data, post (.reverts (replyBytes data)))
    (go : ∀ left data st added, allowed .gas s left → allowed (.call token.val 0 (left % W) input) s (.ok data st added) →
      Counts allowed token (s.afterCall st added) data → Run.wp allowed (k () cd (s.afterCall st added)) post) :
    Run.wp allowed ((confirmed token input refusal >>= k) cd s) post := by
  intro left gave
  have e : call token.val 0 (left % W) input cd s = .ask (.call token.val 0 (left % W) input) s fun
      | .failed d => .pure (false,d) s
      | .ok d st added => .pure (true,d) (s.afterCall st added) := by
    unfold call
    rw [low,ite_eq_right (by rw [decide_eq_false (Nat.lt_irrefl 0),Bool.and_false]; exact nofun)]
    exact congrArg _ (funext fun reply => by cases reply <;> rfl)
  show Run.wp allowed (Run.bind (Run.bind (call token.val 0 (left % W) input cd s) _) _) post
  rw [e]
  intro reply ok
  cases reply with
  | failed d => exact failure d
  | ok d st added => exact wp_answered refused (go left d st added gave ok)

/-! The input of each call is the ABI encoding of its arguments. -/

private theorem address (a : Address) : a.val < 2^256 ∧ decide (a.val < 2^160) = true :=
  ⟨Nat.lt_trans a.bound (by decide),decide_eq_true a.bound⟩
private theorem uint (x : U256) : x.val < 2^256 ∧ decide (x.val < 2^256) = true := ⟨x.bound,decide_eq_true x.bound⟩

theorem transfer_input (dst : Address) (amount : U256) :
    (SolidityABI.encodeCall 0xa9059cbb#32 [.address,.uint256] [.num dst.val,.num amount.val]).data.toList.map UInt8.toNat =
      callData transfer.selector [dst.val,amount.val] :=
  SolidityABI.encodeCall_words (ws := [dst.val,amount.val]) (cs := [SolidityABI.scalar (· < 2^160),SolidityABI.scalar (· < 2^256)]) rfl
    (SolidityABI.write_word (address dst) (SolidityABI.write_word (uint amount) rfl))

theorem transferFrom_input (src dst : Address) (amount : U256) :
    (SolidityABI.encodeCall 0x23b872dd#32 [.address,.address,.uint256]
        [.num src.val,.num dst.val,.num amount.val]).data.toList.map UInt8.toNat =
      callData transferFrom.selector [src.val,dst.val,amount.val] :=
  SolidityABI.encodeCall_words (ws := [src.val,dst.val,amount.val]) (cs := [SolidityABI.scalar (· < 2^160),SolidityABI.scalar (· < 2^160),SolidityABI.scalar (· < 2^256)]) rfl
    (SolidityABI.write_word (address src) (SolidityABI.write_word (address dst) (SolidityABI.write_word (uint amount) rfl)))

theorem approve_input (spender : Address) (amount : U256) :
    (SolidityABI.encodeCall 0x095ea7b3#32 [.address,.uint256] [.num spender.val,.num amount.val]).data.toList.map UInt8.toNat =
      callData approve.selector [spender.val,amount.val] :=
  SolidityABI.encodeCall_words (ws := [spender.val,amount.val]) (cs := [SolidityABI.scalar (· < 2^160),SolidityABI.scalar (· < 2^256)]) rfl
    (SolidityABI.write_word (address spender) (SolidityABI.write_word (uint amount) rfl))

end Tarn.Tx.Std.SafeERC20
