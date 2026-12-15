module
public import Layout

@[expose] public section
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp
namespace Bridge

structure Loc where
  level : Nat
  tree : Nat
  key : Nat

def addr (a : Loc) (tag : Nat)
    (i j : Nat) : Bytes :=
  adrs (layer := a.level) (tree := a.tree) (typ := tag) (keypair := a.key)
    (word2 := i) (word3 := j)

def compress (seed address payload : Bytes) : Bytes :=
  (hash (seed ++ address ++ payload)).take 20

def digit (d i : Nat) := d / 2^(256 - 4*(i+1)) % 16

def endValue (seed : Bytes) (a : Loc)
    (i start : Nat) (value : Bytes) : Bytes :=
  (List.range' start (15-start)).foldl (fun v j =>
    compress seed (addr (a := a) (tag := 0) (i := i) (j := j)) v) value

def pathValue (node : Nat → Nat → Bytes → Bytes)
    (index : Nat) (value : Bytes) (path : List Bytes) :=
  path.zipIdx.foldl (fun v p =>
    node (p.2 + 1) (index / 2^(p.2+1))
      (if index / 2^p.2 % 2 = 0 then v ++ p.1 else p.1 ++ v)) value

variable {impl : QueryImpl RandomPermutationOracles Id} (h : Forward impl)
include h

theorem run_th (p address x : Bytes) :
    run impl (th p address x) = compress p address x := by
  rw [th, run_map, run_hash impl h]
  rfl

theorem run_chain (p : Bytes) (a : Loc)
    (i start : Nat) (v : Bytes) :
    run impl (chain (P := p) (layer := a.level) (tree := a.tree) (leaf := a.key)
      (i := i) (value := v) (start := start) (stop := W-1)) =
    endValue (seed := p) (a := a) (i := i) (start := start) (value := v) := by
  simp only [chain, run_fold, run_th h]
  rfl

theorem run_digits (p : Bytes) (a : Loc)
    (msg counter : Bytes) :
    run impl (digits (P := p) (layer := a.level) (tree := a.tree) (leaf := a.key)
      (M := msg) (counter := counter)) =
    (List.range 40).map (digit (toNat (hash (p ++ addr (a := a) (tag := 7)
      (i := 0) (j := 0) ++ msg ++ counter)))) := by
  simp only [digits, run_bind, run_map, run_hash impl h, run_pure]
  rfl

theorem run_climb (p : Bytes) (address : Nat → Nat → Bytes)
    (value : Bytes) (index : Nat) (path : List Bytes) :
    run impl (climb (node := fun z i => th p (address z i))
      (value := value) (index := index) (path := path)) =
    pathValue (node := fun z i => compress p (address z i))
      (index := index) (value := value) (path := path) := by
  simp only [climb, run_fold, run_th h]
  rfl

def treeOf (d : Nat) := d / 2^48 % 2^25
def leafOf (d : Nat) := d / 2^40 % 32
def indexOf (d : Nat) := treeOf d * 32 + leafOf d
def selection (d i : Nat) := d / 2^(246 - 10*i) % 1024

theorem run_digest (r seed root msg : Bytes) :
    run impl (digest (R := r) (P := seed) (root := root) (m := msg)) =
      let d := toNat (hash (r ++ seed ++ root ++ FRAME ++ msg))
      (indexOf d, (List.range 17).map (selection d)) := by
  simp only [digest, run_bind, run_hash impl h, run_pure, indexOf, treeOf, leafOf,
    digest_indices _ (hash_length _)]
  refine Prod.ext rfl ?_
  apply List.map_congr_left
  intro i hi
  exact fors_bits _ (hash_length _) i (List.mem_range.mp hi)

omit h in
theorem positions (d : Nat) :
    position (indexOf d) 0 = (treeOf d, leafOf d) ∧
    position (indexOf d) 1 = (treeOf d / 32, treeOf d % 32) ∧
    position (indexOf d) 2 = (0, treeOf d / 32) := by
  change ((indexOf d / 1 / 32, indexOf d / 1 % 32) = _) ∧
    ((indexOf d / 32 / 32, indexOf d / 32 % 32) = _) ∧
    ((indexOf d / 1024 / 1048576, indexOf d / 1024 % 1048576) = _)
  simp only [indexOf, treeOf, leafOf, Prod.mk.injEq]
  omega

end Bridge
