module
public import Scheme.Spec

@[expose] public section
open OracleComp OracleSpec leanXMSS leanXMSS.Model

namespace Bridge

-- Only forward calls arise in verification. Leave the other answers arbitrary.
variable (impl : QueryImpl RandomPermutationOracles Id)

def run {α : Type} (x : Spec.Perm α) : α := Id.run (simulateQ impl x)

theorem run_pure {α : Type} (a : α) : run impl (pure a) = a := by
  rw [run, simulateQ_pure]
  rfl

theorem run_bind {α β : Type} (x : Spec.Perm α) (f : α → Spec.Perm β) :
    run impl (x >>= f) = run impl (f (run impl x)) := by
  unfold run
  rw [simulateQ_bind]
  rfl

theorem run_map {α β : Type} (f : α → β) (x : Spec.Perm α) :
    run impl (f <$> x) = f (run impl x) := by
  unfold run
  rw [simulateQ_map]
  rfl

theorem run_mapM {α β : Type} (xs : List α) (f : α → Spec.Perm β) :
    run impl (xs.mapM f) = xs.map (fun a => run impl (f a)) := by
  induction xs <;> simp only [List.mapM_nil, List.mapM_cons, run_pure, run_bind,
    List.map_nil, List.map_cons, *]

theorem run_fold {α β : Type} (xs : List α) (f : β → α → Spec.Perm β)
    (b : β) : run impl (xs.foldlM f b) = xs.foldl (fun s i => run impl (f s i)) b := by
  induction xs generalizing b <;> simp only [List.foldlM_nil, List.foldlM_cons,
    run_pure, run_bind, List.foldl_nil, List.foldl_cons, *]

def Forward : Prop :=
  ∀ x, run impl (queryPermutation x) = Keccak.keccakF1600 x

theorem absorb (h : Forward impl) (count : Nat)
    (s : KeccakState) (bytes : Spec.Bytes) :
    run impl (Keccak.absorbWith (π := queryPermutation) (first := Keccak.padFirst) (wholeBlockCount := count) s bytes) =
    Id.run (Keccak.absorbWith (m := Id) (π := Keccak.keccakF1600)
      (first := Keccak.padFirst) (wholeBlockCount := count) s bytes) := by
  unfold Forward at h
  induction count generalizing s bytes with
  | zero => simp only [Keccak.absorbWith, Keccak.absorbBlockWith, h, Id.run]
  | succ _ ih =>
    rw [Keccak.absorbWith, run_bind]
    conv => rhs; rw [Keccak.absorbWith]
    simp only [Keccak.absorbBlockWith, h, ih]
    rfl

def hash (bytes : Spec.Bytes) := Keccak.digestBytes (Keccak.keccak256 bytes)

theorem run_hash (h : Forward impl) (bytes : Spec.Bytes) :
    run impl (Spec.keccak256 bytes) = hash bytes := by
  unfold hash Keccak.keccak256 Spec.keccak256 Keccak.keccak256With
  rw [run_map, run_bind, run_pure, absorb (impl := impl) (h := h)]
  rfl

theorem hash_length (bytes : Spec.Bytes) : (hash bytes).length = 32 := by
  unfold hash Keccak.digestBytes
  generalize Keccak.keccak256 bytes = d
  have aux (l : List UInt64) : (l.flatMap Keccak.wordBytes).length = l.length * 8 := by
    induction l <;> simp [Keccak.wordBytes, *, Nat.add_mul, Nat.add_comm]
  rw [aux, Vector.length_toList]

end Bridge
namespace Bridge
-- The verifier never requests a sample or a backward permutation.
def concrete : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n+1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

theorem concrete_forward : Forward concrete := by
  intro x
  simp only [run, queryPermutation, simulateQ_spec_query]
  rfl

end Bridge
