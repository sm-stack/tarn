/- Change the representation of a loop state at its initial and back edges.
   The decoding need only be correct on values actually passed to the loop.
   In particular, there is no total embedding of Nat into a machine word. -/
import Tarn.Tx.Written
import Tarn.Tx.FromPure

namespace Tarn.Tx.FromPure
open Surface Link
variable {σ τ : Type}

theorem loop_eq (get : τ → σ) (n : Nat) (a : σ) (b : τ)
    (turn : Nat → σ → (σ → Own → Run) → Entry)
    (body : Nat → τ → (τ → Own → Run) → Entry) (rest : σ → Entry)
    (init : get b = a)
    (step : ∀ i x k, turn i (get x) k = body i x (via get k)) :
    Link.loop n a turn rest = Link.loop n b body (fun x => rest (get x)) := by
  subst a
  funext cd
  unfold Link.loop
  suffices ∀ r x, loopFrom n turn rest cd r (get x) =
      loopFrom n body (fun y => rest (get y)) cd r x from this n b
  intro r
  induction r with
  | zero => intro x; rfl
  | succ r ih =>
    intro x
    rw [loopFrom,loopFrom,step]
    exact congrArg (fun k => body _ x k cd) (funext ih)

theorem filled_eq (get : τ → σ) (n : Nat) (a : σ) (b : τ)
    (turn : Nat → σ → (σ → Own → Run) → (σ → Own → Run) → Entry)
    (body : Nat → τ → (τ → Own → Run) → (τ → Own → Run) → Entry) (rest : σ → Entry)
    (init : get b = a)
    (step : ∀ i x k q, turn i (get x) k q = body i x (via get k) (via get q)) :
    filled n a turn rest = filled n b body (fun x => rest (get x)) := by
  funext cd
  exact congrFun (loop_eq get n a b
    (fun i x k => turn i x k (fun y => rest y cd))
    (fun i x k => body i x k (fun y => rest (get y) cd))
    rest init (fun i x k => step i x k _)) cd


/-- A fixed number of passes over the same state. Specializing the pass
    number removes invariant arithmetic from the inner loop. -/
def passes (n m : Nat) (f : Nat → Nat → σ → (σ → Own → Run) → Entry)
    (rest : σ → Entry) : Nat → σ → Entry
  | 0 => rest
  | r+1 => fun a => Link.loop m a (f (n - min (r+1) n)) (passes n m f rest r)

private theorem continueAt (m : Nat) (f : Nat → σ → (σ → Own → Run) → Entry)
    (p q : σ → Entry) (cd : TxCall) (same : ∀ a, p a cd = q a cd) :
    ∀ r a, loopFrom m f p cd r a = loopFrom m f q cd r a := by
  intro r
  induction r with
  | zero => exact same
  | succ r ih =>
    intro a
    rw [loopFrom, loopFrom, funext ih]

theorem splitPasses (n m : Nat) (a : σ)
    (f : Nat → Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry) :
    Link.loop n a (fun i x k => Link.loop m x (f i) (fun y => leave k y)) rest =
      passes n m f rest n a := by
  funext cd
  suffices ∀ r a, loopFrom n (fun i x k => Link.loop m x (f i) (fun y => leave k y)) rest cd r a =
      passes n m f rest r a cd from this n a
  intro r
  induction r with
  | zero => intro a; rfl
  | succ r ih =>
    intro a
    rw [loopFrom,passes]
    exact continueAt m _ _ _ cd ih m a

theorem leave_eq (get : τ → σ) (k : σ → Own → Run) (a : σ) (b : τ)
    (same : get b = a) : leave k a = leave (via get k) b := by subst a; rfl

def values (xs : Array U256) := xs.map Word256.val

theorem replicated (n : Nat) (v : U256) :
    values (Array.replicate n v) = Array.replicate n v.val := Array.map_replicate

theorem set (a : Array U256) (xs : Array Nat) (i : Nat) (v : U256) (h : values a = xs) :
    values (a.set! i v) = xs.set! i v.val := by
  subst xs
  simp only [values,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds]

theorem get (a : Array U256) (i : Nat) :
    StdDo.uncheckedRead (values a) i = (a[i]!).val := by
  unfold values StdDo.uncheckedRead
  rw [getElem!_def,getElem!_def,Array.getElem?_map]
  cases a[i]? <;> rfl

theorem pair {α β : Type} (x a : α) (y b : β) (h : x = a) (g : y = b) :
    (x,y) = (a,b) := by rw [h,g]

theorem mod_lt (a b : Nat) (h : b < W) : wmod a b < W := by
  unfold wmod; split
  · decide
  · exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))) h

theorem mulmod_lt (a b c : Nat) (h : c < W) : wmulmod a b c < W := mod_lt _ _ h
theorem shl_lt (a b : Nat) : wshl a b < W := by
  unfold wshl; split
  · exact Nat.mod_lt _ (by decide)
  · decide

end Tarn.Tx.FromPure

namespace Tarn.Tx.FromPure
open Surface Link

theorem store (a : Array U256) (i : Nat) (x : U256) (k : Array U256 → Entry) :
    k (a.set! i x) = (poke a i x >>= k) := rfl

theorem load (a : Array U256) (i : Nat) (k : U256 → Entry) :
    k a[i]! = (peek a i >>= k) := rfl

theorem literal (a : Array Nat) (i : Nat)
    (small : a.toList.all (Nat.blt · W) = true) (k : Nat → Entry) :
    k (StdDo.uncheckedRead a i) = (entry a.toList i >>= k) := by
  have eq : StdDo.uncheckedRead a i = a.toList.getD i 0 := by
    rw [List.getD_eq_getElem?_getD,Array.getElem?_toList,StdDo.uncheckedRead,getElem!_def]
    cases a[i]? <;> rfl
  have fits : a.toList.getD i 0 < W := by
    by_cases h : i < a.toList.length
    · rw [Kernel.getD_of_lt _ h]
      exact Nat.blt_eq.mp (List.all_eq_true.mp small _ (List.getElem_mem h))
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      exact Nat.zero_lt_succ _
  funext cd s
  change _ = k (a.toList.getD i 0 % W) cd s
  rw [eq,Nat.mod_eq_of_lt fits]

theorem argument_eq {α : Type} (off : Nat) (k : Nat → Tx α) :
    (Core.callWord off >>= k) = (argument off >>= fun w => k w.val) := by
  unfold Core.callWord
  rfl

theorem packed {α : Type} [KeccakPart α] (v : α) :
    action (Surface.keccak v) = (Core.hashPacked (KeccakPart.parts v) >>= fun h =>
      pure (Word256.ofNat h : Bytes32)) := by
  funext cd s
  unfold Core.hashPacked
  change RunWith.pure (α := Bytes32) ⟨Surface.digest cd.toCall v,_⟩ s = RunWith.pure (Word256.ofNat (Surface.digest cd.toCall v)) s
  apply congrArg (fun x : Bytes32 => RunWith.pure x s)
  apply (Word256.eqVal _ _).mpr
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm

theorem slice (off len : Nat) (small : len < 2^64) :
    action (Pure.keccakBytes off len) = (copied off len >>= fun bs =>
      (hashBytes bs).toTx >>= fun h => pure (Word256.ofNat h : Bytes32)) := by
  funext cd s
  unfold copied Core.req
  rw [decide_eq_true small]
  let data := bytesAt cd.data off len
  change RunWith.pure (α := Bytes32) ⟨cd.chain.hash (data.map (· % 256)) % W,_⟩ s =
    RunWith.pure (Word256.ofNat (cd.chain.hash data % W)) s
  have same : data.map (· % 256) = data := by
    calc
      _ = data.map id := List.map_congr_left fun x h => Nat.mod_eq_of_lt (Kernel.bytesAt_lt cd.data _ _ _ h)
      _ = data := List.map_id data
  apply congrArg (fun x : Bytes32 => RunWith.pure x s)
  apply (Word256.eqVal _ _).mpr
  change cd.chain.hash (data.map (· % 256)) % W = cd.chain.hash data % W % W
  rw [same,Nat.mod_mod]

theorem shifted (base shift : Nat) (w : U256) (room : base + (W - 1) / 2^shift < 2^64) :
    wadd base (wshr shift w.val) < 2^64 := by
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.add_le_add_left ?_ _) room)
  unfold wshr
  split
  · exact Nat.div_le_div_right (Nat.le_sub_one_of_lt w.bound)
  · exact Nat.zero_le _

end Tarn.Tx.FromPure
