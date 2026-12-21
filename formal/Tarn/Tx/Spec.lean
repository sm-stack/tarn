/- Mapping and withdrawal specifications. Keep the open tree for universal safety
   and progress. Resolve replies only for a strategy-specific postcondition.
   Uses the Triple interface underlying Tarn.Spec. -/
import Tarn.Spec
import Tarn.Tx.Normalize
import Tarn.Tx.Contracts
import Tarn.Tx.Logs

namespace Tarn.Tx
open Std.WP

-- Every interaction in an executable tree preserves its observed log
-- prefix through all later successful returns, including raw returns.
theorem logs_append_only {cd pre code r} (h : Runs cd pre code r) :
    Run.KeepsLogs pre.logs r :=
  From.keepsLogs h _ (List.prefix_refl _)

theorem call_logs_prefix {cd code m q s k}
    (h : From cd code m (.ask q s k)) (reply : q.Answer) :
    Run.KeepsLogs s.logs (k reply) :=
  (From.keepsLogs h _ (List.prefix_refl _)).2 reply

-- Quantify over complete paths, retaining the original prefix across
-- any number of intervening interactions.
def Run.FinalLogs (ls : List Log) : Run → Prop
  | .pure _ s | .raw _ s | .destroys _ s => ls <+: s.logs
  | .reverts _ | .halts => True
  | .ask _ _ k => ∀ a, FinalLogs ls (k a)

theorem Run.KeepsLogs.final {r : Run} {ls initial : List Log}
    (h : KeepsLogs ls r) (p : initial <+: ls) : FinalLogs initial r := by
  induction r generalizing ls with
  | ask _ _ _ ih => exact fun a => ih a (h.2 a) (p.trans h.1)
  | pure | raw | destroys => exact p.trans h
  | reverts | halts => trivial

theorem call_final_logs {cd code m q s k}
    (h : From cd code m (.ask q s k)) (reply : q.Answer) :
    Run.FinalLogs s.logs (k reply) :=
  Run.KeepsLogs.final (call_logs_prefix h reply) (List.prefix_refl _)

def debited (cd : TxCall) (pre : Own) : Own :=
  (pre.tstore LOCK 1).sstore cd.sender (pre.slot cd.sender % W - cd.toCall 0)

-- The runtime passes all its gas. The model only records the operand.
abbrev payment (cd : TxCall) : Question := .call cd.sender (cd.toCall 0) (W-1) []

def afterPayment (s : Own) : Reply → Run
  | .failed _ => .reverts []
  | .ok _ st added => .pure [] ((s.afterCall st added).tstore LOCK 0)

theorem withdraw_tree (cd : TxCall) (pre : Own) :
    withdraw cd pre =
      if pre.temp LOCK % W = 0 then
        if cd.static then .halts
        else if cd.toCall 0 ≤ pre.slot cd.sender % W then
          .ask (payment cd) (debited cd pre) (afterPayment (debited cd pre))
        else .reverts []
      else .reverts [] := by
  simp only [withdraw, payment, debited]
  tx_spine
  repeat' first
    | rfl
    | apply And.intro
    | exact sender_lt _
    | (funext r; cases r)
    | (simp_all [Run.bind, tload, tstore, sload, sstore, write, req_apply, call, caller,
        Tx.bind_apply, Tx.map_apply, Own.tstore, Own.slot, word_apply])
    | split

def Run.allAsks (P : Question → Own → Prop) : Run → Prop
  | .ask q s k => P q s ∧ ∀ a, allAsks P (k a)
  | _ => True

theorem withdraw_safe (cd : TxCall) (pre : Own) :
    Run.allAsks (fun q s => q = payment cd ∧ s.temp LOCK = 1 ∧
      s.slot cd.sender = pre.slot cd.sender % W - cd.toCall 0) (withdraw cd pre) := by
  rw [withdraw_tree]
  repeat' split
  all_goals simp [Run.allAsks, debited, Own.tstore, Own.slot, Own.temp, Own.sstore, put]
  intro reply
  cases reply <;> trivial

def Enabled (cd : TxCall) (pre : Own) : Prop :=
  cd.static = false ∧ pre.temp LOCK % W = 0 ∧ cd.toCall 0 ≤ pre.slot cd.sender % W

-- Reaching the payment is unconditional under Enabled. Payment can fail.
theorem withdraw_live (cd : TxCall) (pre : Own) (h : Enabled cd pre) :
    withdraw cd pre = .ask (payment cd) (debited cd pre) (afterPayment (debited cd pre)) := by
  simp [withdraw_tree, h.1, h.2.1, h.2.2]

abbrev Strategy := (q : Question) → Own → q.Answer

inductive Resolved where
  | returns (out : List Nat) (s : Own)
  | raw (data : List Nat) (s : Own)
  | reverts (data : List Nat)
  | halts
  | destroys (to : Nat) (s : Own)

def Run.under (env : Strategy) : Run → Resolved
  | .pure a s => .returns a s
  | .raw d s => .raw d s
  | .reverts d => .reverts d
  | .halts => .halts
  | .destroys to s => .destroys to s
  | .ask q s k => under env (k (env q s))

-- A single exceptional postcondition suffices for total correctness.
-- Using Prop for both assertions avoids the generic Pi complete lattice.
-- An Outcome cannot name a SELFDESTRUCT, so it never meets the return
-- postcondition. State such a result on `Resolved` itself.
instance resolvedWP : WP Resolved (Outcome × Own) Prop Prop where
  trans x := ⟨fun post failure => match x with
    | .returns a s => post (.returns a, s)
    | .raw d s => post (.raw d, s)
    | .reverts _ | .halts | .destroys .. => failure⟩
  trans_monotone x := by
    intro p p' e e' he hp
    cases x <;> first | exact he | exact hp _

theorem withdraw_post (cd : TxCall) (pre : Own) (env : Strategy)
    (data : List Nat) (world : Store) (added : List Log) :
    Triple (Run.under env (withdraw cd pre))
      (Enabled cd pre ∧ env (payment cd) (debited cd pre) = .ok data world added)
      (fun r => r.1 = .returns [] ∧ r.2 = (pre.afterCall world added).tstore LOCK 0 ∧
        r.2.temp LOCK = 0 ∧ r.2.slot = world.slot ∧ r.2.logs = pre.logs ++ added) False := by
  refine ⟨fun h => ?_⟩
  rw [withdraw_live cd pre h.1, Run.under, h.2, afterPayment, Run.under]
  exact ⟨rfl, rfl, by simp [Own.tstore, Own.temp, put], rfl, rfl⟩

theorem withdraw_failed (cd : TxCall) (pre : Own) (env : Strategy) (data : List Nat)
    (h : Enabled cd pre) (hf : env (payment cd) (debited cd pre) = .failed data) :
    Run.under env (withdraw cd pre) = .reverts [] := by
  rw [withdraw_live cd pre h, Run.under, hf]
  rfl

-- The credit guard rules out arithmetic wrap on every successful transfer.
private theorem no_wrap {a b : Nat} (ha : a < W) (hb : b < W) (h : a ≤ (a+b) % W) :
    (a+b) % W = a+b := by
  by_cases fit : a+b < W
  · exact Nat.mod_eq_of_lt fit
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt fit), Nat.mod_eq_of_lt (by omega)] at h
  omega

def balance (cd : TxCall) (s : Own) (key : Nat) := s.slot (hashPair cd key 0) % W

-- Only require collision freedom for this pair of keys. Neither execution
-- nor translation validation assumes anything about the chain's hash.
theorem transfer_conserves (cd : TxCall) (pre post : Own) (out : List Nat)
    (distinct : cd.sender ≠ cd.toCall 0)
    (collisionFree : hashPair cd cd.sender 0 = hashPair cd (cd.toCall 0) 0 →
      cd.sender = cd.toCall 0)
    (ok : transfer cd pre = .pure out post) :
    balance cd post cd.sender + balance cd post (cd.toCall 0) =
      balance cd pre cd.sender + balance cd pre (cd.toCall 0) ∧
    ∀ i, i ≠ hashPair cd cd.sender 0 → i ≠ hashPair cd (cd.toCall 0) 0 →
      post.slot i = pre.slot i := by
  have sep := mt collisionFree distinct
  simp only [transfer, Tx.bind_apply, word_apply, mappingKey, caller,
    sload, Run.bind, req_apply, decide_eq_true_eq, sstore, emit] at ok
  split at ok <;> try contradiction
  rename_i enough
  simp only [Run.bind, Tx.bind_apply, write] at ok
  split at ok
  · contradiction
  rename_i nonstatic
  simp only [Run.bind, Tx.bind_apply, req_apply, sload,
    ite_false, decide_eq_true_eq, Own.sstore, Own.slot, put, Ne.symm sep] at ok
  split at ok <;> try contradiction
  rename_i fits
  simp only [Run.bind, Tx.bind_apply, Tx.pure_apply, write, ite_eq_right nonstatic,
    RunWith.pure.injEq] at ok
  obtain ⟨_, rfl⟩ := ok
  constructor
  · simp only [Own.slot] at enough
    have lt : ∀ k, pre.store.slot k % W < W := fun _ => Nat.mod_lt _ (by decide)
    have hw := no_wrap (cd.toCall.word_lt 32) (lt _) fits
    simp only [balance, Own.emit, Own.slot, put, sep, ite_false, ite_true,
      hw, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (lt _))]
    omega
  · intro i hi hj
    simp [Own.emit, Own.slot, put, hi, hj]

end Tarn.Tx
