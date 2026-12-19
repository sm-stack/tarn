/- Normalize standard do to trees. These lemmas only concern the source,
   independently of bytecode reflection. -/
import Tarn.TxProto.Sound

namespace Tarn.TxProto

variable {α β : Type}

theorem Tx.bind_apply (x : Tx α) (k : α → Tx β) (cd : TxCall) (s : Own) :
    (x >>= k) cd s = Run.bind (x cd s) (fun a => k a cd) := rfl

theorem Tx.map_apply (k : α → β) (x : Tx α) (cd : TxCall) (s : Own) :
    (k <$> x) cd s = Run.bind (x cd s) (fun a s => .pure (k a) s) := rfl

theorem Tx.pure_apply (a : α) (cd : TxCall) (s : Own) :
    (pure a : Tx α) cd s = .pure a s := rfl

theorem req_apply (b : Bool) (cd : TxCall) (s : Own) :
    (Core.req b [] : Tx Unit) cd s = if b then .pure () s else .reverts [] := by
  cases b <;> unfold Core.req <;> rfl

theorem word_apply (o : Nat) (cd : TxCall) (s : Own) :
    (Core.callWord o : Tx Nat) cd s = .pure (cd.toCall o) s := by
  unfold Core.callWord
  rfl

theorem word_debit {a b : Nat} (ha : a < W) (hb : b ≤ a) : (a + W - b) % W = a - b := by
  rw [show a + W - b = a - b + W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem sender_mask (cd : TxCall) : cd.sender % 2^160 = cd.sender := Nat.mod_mod _ _

theorem masked_debit {a b : Nat} (h : b ≤ a % W) : (a % W + W - b) % W = a % W - b :=
  word_debit (Nat.mod_lt _ (by decide)) h

theorem copied_word (data : List Nat) (dst : Nat) (mem : Nat → Nat)
    (enough : 32 ≤ data.length) :
    loadWord (copyBytes data dst 32 mem) dst = loadWord (fun i => data.getD i 0) 0 := by
  unfold loadWord
  rw [Kernel.bytesAt_congr (g := fun i => data.getD i 0) 32 dst 0]
  intro i hi
  simp [copyBytes, Nat.min_eq_left enough, hi]

-- A counted, zero-value call loop. The continuation is an independent
-- tree recurrence, with neither bytecode nor the source function in it.
def repeatCalls (addr : Nat) : Nat → Own → Run
  | 0, s => .pure [] s
  | n+1, s => .calls ⟨addr % 2^160, 0, []⟩ s fun
    | .failed _ => repeatCalls addr n s
    | .ok _ w added => repeatCalls addr n (s.afterCall w added)

def loopTail (addr : Nat) : Tail := fun m => repeatCalls addr (m.stack.headD 0) m.own

theorem turns_calls (addr n : Nat) (cd : TxCall) (s : Own) :
    Run.bind (turns (fun _ (_ : Unit) =>
      call ⟨addr, 0, []⟩ >>= fun _ => pure (.yield ())) n () cd s)
      (fun _ w => .pure [] w) = repeatCalls addr n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [turns, Tx.bind_apply, Run.bind_assoc, repeatCalls]
    simp [Tx.bind_apply, call, Run.bind]
    funext r
    cases r <;> exact ih _

theorem countedPlan_den (pc : Nat) (target : Sym) (cd : TxCall) (s : Own)
    (n : Nat) (d : List Nat) (hn : n < W)
    {addr : Nat} (ha : target.den (Env.start cd s n d) = addr) :
    (countedPlan pc target).den (loopTail addr) (Env.start cd s n d) =
      repeatCalls addr n s := by
  subst addr
  cases n with
  | zero => rfl
  | succ n =>
    have small := Nat.mod_eq_of_lt (show n < W by omega)
    simp [countedPlan, Plan.den, Plan.eval, loopTail, Frame.den, Sym.den, SymStore.den,
      small, Env.start, Env.success, Env.reply, SymStore.gen, Input.den, bytesAt, repeatCalls]
    funext r
    cases r <;> rfl

-- Reduce the monadic spine first, leaving loops opaque. The range rule
-- consumes a whole loop before the ordinary effects are unfolded.
macro "tx_spine" : tactic =>
  `(tactic| (
    simp only [forIn, Core.forLoop, MonadTarn.turns, Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Tx.bind_assoc, Tx.pure_bind,
      Tx.bind_apply, Tx.map_apply, Tx.pure_apply, caller, word_apply, Run.bind]))

theorem lt_zero (a b : Nat) : ((if a < b then 1 else 0 : Nat) = 0) = (b ≤ a) := by
  split <;> simp_all

macro "tx_effects" : tactic =>
  `(tactic| simp only [Plan.den, Plan.eval, Frame.den, loopTail,
    SymStore.load_den, SymStore.den, Sym.den, Mem.den, Input.den, Env.start, sender_mask,
    caller, word_apply, address, mappingKey, sload, tload, sstore, tstore, write, emit, req_apply, call,
    Tx.bind_apply, Tx.map_apply, Tx.pure_apply, Run.bind, pair_bytes,
    Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq, Nat.not_lt, lt_zero,
    List.map_cons, List.map_nil, Option.toList, show 1 % W = 1 from rfl])

theorem sender_lt (cd : TxCall) : cd.sender < 2^160 := Nat.mod_lt _ (by decide)

macro "tx_finish" : tactic =>
  `(tactic| repeat' first
    | rfl
    | (apply And.intro)
    | exact sender_lt _
    | (apply (lt_zero _ _).mpr; assumption)
    | (funext reply; cases reply)
    | (simp_all [Run.bind, masked_debit, Sym.den, sender_mask, Env.success, Env.reply,
        SymStore.gen, Input.den, Mem.den, copied_word, Tx.bind_apply, Tx.map_apply,
        Tx.pure_apply, write, req_apply, mappingKey, sload, tload, caller, word_apply,
        call, Own.tstore, Own.slot, Own.temp, bytesAt])
    | split)

macro "tx_normalize " src:ident " with " plan:ident "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    funext cd pre
    simp only [$src:term, $plan:term, $defs,*]
    tx_spine
    first
    | (erw [turns_calls]; symm; apply countedPlan_den _ _ _ _ _ _ (cd.toCall.word_lt _)
       simp only [Sym.den, Env.start, sender_mask])
    | (tx_effects; tx_finish)))

end Tarn.TxProto
