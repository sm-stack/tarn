import Test.Tx.Sound
import Tarn.Tx.Normalize

namespace Tarn.Tx

-- RETURNDATASIZE is the length modulo W, and a residue of 32 is enough.
private theorem copied_exact (data : List Nat) (dst : Nat) (mem : Nat → Nat)
    (enough : data.length % W = 32) :
    loadWord (copyBytes data dst 32 mem) dst = loadWord (fun i => data.getD i 0) 0 :=
  copied_word data dst mem (enough ▸ Nat.mod_le _ _)

-- A counted, zero-value call loop. The continuation is an independent
-- tree recurrence, with neither bytecode nor the source function in it.
def repeatCalls (addr : Nat) : Nat → Own → Run
  | 0, s => .pure [] s
  | n+1, s => .ask (.call (addr % 2^160) 0 (W-1) []) s fun
    | .failed _ => repeatCalls addr n s
    | .ok _ w added => repeatCalls addr n (s.afterCall w added)

def loopTail (addr : Nat) : Tail := fun m => repeatCalls addr (m.stack.headD 0) m.own

theorem turns_calls (addr n : Nat) (cd : TxCall) (s : Own) :
    Run.bind (turns (fun _ (_ : Unit) =>
      call addr 0 (W-1) [] >>= fun _ => pure (.yield ())) n () cd s)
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

macro "tx_effects" : tactic =>
  `(tactic| simp only [Plan.den, Plan.eval, Frame.den, loopTail,
    SymStore.load_den, SymStore.den, Sym.den, Mem.den, Input.den, Env.start, sender_mask,
    caller, word_apply, address, mappingKey, sload, tload, sstore, tstore, write, emit, req_apply, call,
    Tx.bind_apply, Tx.map_apply, Tx.pure_apply, Run.bind, pair_bytes,
    Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq, Nat.not_lt, lt_zero,
    List.map_cons, List.map_nil, Option.toList, show 1 % W = 1 from rfl])

macro "tx_finish" : tactic =>
  `(tactic| repeat' first
    | rfl
    | (apply And.intro)
    | exact sender_lt _
    | (apply (lt_zero _ _).mpr; assumption)
    | (funext reply; cases reply)
    | (simp_all [Run.bind, masked_debit, Sym.den, sender_mask, Env.success, Env.reply,
        SymStore.gen, Input.den, Mem.den, copied_exact, Tx.bind_apply, Tx.map_apply,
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

end Tarn.Tx
