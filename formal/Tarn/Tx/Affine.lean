/- Strength reduction of a word address used in a turn. The source proof
   holds for modular addition. Comparing addresses additionally requires
   Stride.fits, since wraparound changes the order of two addresses. -/
import Tarn.Tx.Turns
import Tarn.Tx.Stride

namespace Tarn.Tx.Link
variable {σ : Type}

/-- Carry the address for this turn and update it once at the back edge.
    The continuation can still use the ordinary index. -/
theorem affine (n a c : Nat) (init : σ)
    (turn : Nat → Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry) :
    loop n init (fun i => turn i (wadd a (wmul i c))) rest =
    loop n ((⟨a % W,Nat.mod_lt _ (by decide)⟩ : U256), init) (fun i z next =>
      turn i z.1.val z.2 (fun x => next (⟨wadd z.1.val c,Nat.mod_lt _ (by decide)⟩,x))) (fun z => rest z.2) := by
  let addr (i : Nat) : U256 := Word256.ofNat (a + i*c)
  have val (i) : (addr i).val = wadd a (wmul i c) := by
    simp only [addr,Word256.ofNat,wadd,wmul,Nat.add_mod_mod]
  have step (i) : (⟨wadd (addr i).val c,Nat.mod_lt _ (by decide)⟩ : U256) = addr (i+1) := by
    simp only [addr,Word256.ofNat,wadd,Nat.mod_add_mod,Nat.succ_mul,Nat.add_assoc]
  funext cd
  let f := fun i => turn i (wadd a (wmul i c))
  let g := fun (i : Nat) (z : U256 × σ) (next : U256 × σ → Own → Run) =>
    turn i z.1.val z.2 (fun x => next (⟨wadd z.1.val c,Nat.mod_lt _ (by decide)⟩,x))
  have aux (r) (hr : r ≤ n) (x : σ) :
      loopFrom n f rest cd r x = loopFrom n g (fun z => rest z.2) cd r (addr (n-r),x) := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih =>
      rw [loopFrom,loopFrom,Nat.min_eq_left hr]
      simp only [f,g,step,show n-(r+1)+1 = n-r by omega]
      rw [val]
      exact congrArg (fun k => turn _ _ x k cd) (funext (ih (by omega)))
  have h := aux n (Nat.le_refl _) init
  simp only [Nat.sub_self,addr,Nat.zero_mul,Nat.add_zero] at h
  exact h

theorem affineLeft (n a c : Nat) (init : σ)
    (turn : Nat → Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry) :
    loop n init (fun i => turn i (wadd a (wmul c i))) rest =
    loop n ((⟨a % W,Nat.mod_lt _ (by decide)⟩ : U256), init) (fun i z next =>
      turn i z.1.val z.2 (fun x => next (⟨wadd z.1.val c,Nat.mod_lt _ (by decide)⟩,x))) (fun z => rest z.2) := by
  rw [← affine n a c init turn rest]
  simp only [wmul,Nat.mul_comm c]

end Tarn.Tx.Link

namespace Tarn.Tx.Link
variable {σ : Type}

/-- A shift, slice offset or cursor is a word just like an address.
    The carried value is never used as the trip test. -/
theorem inductionWord (n : Nat) (init : σ) (f : Nat → Nat) (a d : Nat)
    (law : DAG.Linear f a d) (small : ∀ i, f i < W)
    (turn : Nat → Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry) :
    loop n init (fun i => turn i (f i)) rest =
    loop n ((⟨f 0,small 0⟩ : U256), init) (fun i z next =>
      turn i z.1.val z.2 (fun x => next (⟨wadd z.1.val d,Nat.mod_lt _ (by decide)⟩,x))) (fun z => rest z.2) := by
  have start : f 0 = a % W := by
    rw [← Nat.mod_eq_of_lt (small 0),law,Nat.zero_mul,Nat.add_zero]
  have initEq : (⟨f 0,small 0⟩ : U256) = ⟨a % W,Nat.mod_lt _ (by decide)⟩ :=
    by congr
  rw [initEq,← affine]
  have eq (i) : f i = wadd a (wmul i d) := by
    rw [← Nat.mod_eq_of_lt (small i),law]
    simp only [wadd,wmul,Nat.add_mod_mod,W]
  simp only [eq]

/-- Keep the open buffer last in the carried tuple. -/
theorem inductionBuffer {β : Type} (n : Nat) (init : σ × β) (f : Nat → Nat) (a d : Nat)
    (law : DAG.Linear f a d) (small : ∀ i, f i < W)
    (turn : Nat → Nat → σ × β → (σ × β → Own → Run) → Entry) (rest : σ × β → Entry) :
    loop n init (fun i => turn i (f i)) rest =
    loop n (((⟨f 0,small 0⟩ : U256), init.1),init.2) (fun i z next =>
      turn i z.1.1.val (z.1.2,z.2) (fun x =>
        next ((⟨wadd z.1.1.val d,Nat.mod_lt _ (by decide)⟩,x.1),x.2))) (fun z => rest (z.1.2,z.2)) := by
  rw [inductionWord n init f a d law small]
  let l : Lane (U256 × σ × β) ((U256 × σ) × β) :=
    ⟨fun z => ((z.1,z.2.1),z.2.2),fun z => (z.1.1,z.1.2,z.2),fun _ => rfl⟩
  exact recoded l _ _ _ _

end Tarn.Tx.Link
