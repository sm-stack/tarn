module
public import Predicates

@[expose] public section
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp
namespace Bridge

set_option maxHeartbeats 1000000

def encoded (seed : Bytes) (a : Loc)
    (msg counter : Bytes) :=
  toNat (hash (seed ++ addr (a := a) (tag := 7) (i := 0) (j := 0) ++ msg ++ counter))

def recovered (seed : Bytes) (a : Loc) (data : Data)
    (pos d : Nat) :=
  let ends := (List.range 40).map fun i =>
    endValue (seed := seed) (a := a) (i := i) (start := digit d i)
      (value := slice data (pos + 4 + 20*i) 20)
  compress seed (addr (a := a) (tag := 1) (i := 0) (j := 0)) ends.flatten

def digitSum (d : Nat) := ((List.range 40).map (digit d)).sum

variable {impl : QueryImpl RandomPermutationOracles Id} (h : Forward impl) (law : ChunkLaw)
include h law

theorem run_wots (p : Bytes) (a : Loc)
    (msg : Bytes) (data : Data) (pos : Nat) :
    run impl (wotsPkFromSig (P := p) (layer := a.level) (tree := a.tree)
      (leaf := a.key) (M := msg) (sig := slice data pos 804)) =
    let d := encoded (seed := p) (a := a) (msg := msg) (counter := slice data pos 4)
    if digitSum d = 375 then
      some (recovered (seed := p) (a := a) (data := data) (pos := pos) (d := d))
    else none := by
  rw [wotsPkFromSig, run_bind, take_slice _ _ (by decide), run_digits h p a]
  generalize hd : toNat _ = d
  unfold encoded digitSum
  simp only [hd, T, ne_eq]
  by_cases ok : ((List.range 40).map (digit d)).sum = 375
  · simp only [ok, not_true_eq_false, ite_false, ite_true, run_bind, run_mapM, run_map, run_th h, N]
    rw [drop_slice _ _ (by decide),
      chunks_slice (law := law) (data := data) (pos := pos + 4)
        (width := 20) (count := 40) (hw := by decide), zip_indices, List.map_map]
    unfold recovered
    apply congrArg some
    apply congrArg (compress p _)
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, get_digit _ _ (List.mem_range.mp hi)]
    exact run_chain (h := h) (p := p) (a := a) (i := i) (start := _) (v := _)
  · simp only [ok, not_false_eq_true, ite_true, ite_false, run_pure]

def openingRoot (p : Bytes) (a : Loc)
    (c s : Nat) (data : Data) (pos : Nat) :=
  let node := fun z i => compress p (addr (a := a) (tag := 3) (i := z) (j := c*2^(10-z)+i))
  let first := node 0 s (slice data pos 20)
  pathValue (node := node) (index := s) (value := first)
    (path := (List.range 10).map fun i => slice data (pos+20+20*i) 20)

def forestRoot (p : Bytes) (a : Loc)
    (data : Data) (pos d : Nat) :=
  let roots := (List.range 17).map fun c =>
    openingRoot (p := p) (a := a) (c := c) (s := selection d c)
      (data := data) (pos := pos + 220*c)
  compress p (addr (a := a) (tag := 4) (i := 0) (j := 0)) roots.flatten

theorem run_forest (p : Bytes) (tree leaf : Nat)
    (data : Data) (pos d : Nat) :
    run impl (forsPkFromSig (P := p) (tree := tree) (leaf := leaf)
      (indices := (List.range 17).map (selection d)) (sig := slice data pos 3740)) =
    forestRoot (p := p) (a := ⟨0,tree,leaf⟩) (data := data) (pos := pos) (d := d) := by
  rw [forsPkFromSig, run_bind, run_mapM, run_th h, A, N, show (10+1)*20 = 220 by decide,
    chunks_slice (law := law) (data := data) (pos := pos)
      (width := 220) (count := 17) (hw := by decide),
    zip_maps, zip_indices, List.map_map]
  unfold forestRoot
  apply congrArg (compress p _)
  apply congrArg List.flatten
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, run_bind, forsNode, run_th h]
  rw [take_slice _ _ (by decide), drop_slice _ _ (by decide),
    chunks_slice (law := law) (data := data) (pos := pos + 220*c + 20)
      (width := 20) (count := 10) (hw := by decide)]
  exact run_climb (h := h) (p := p) (address := fun z i =>
    adrs (layer := 0) (tree := tree) (typ := FORS_TREE) (keypair := leaf)
      (word2 := z) (word3 := c * 2^(A-z) + i)) (value := _) (index := _) (path := _)

end Bridge
