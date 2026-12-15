module
public import Recovery

@[expose] public section
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp
-- Keep every checksum in the final conjunction so the EVM may compute all
-- layers even when the oracle program would already have returned false.
namespace Bridge

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def layerValue (p : Bytes) (a : Loc)
    (data : Data) (pos height : Nat) (msg : Bytes) : Bytes × Nat :=
  let d := encoded (seed := p) (a := a) (msg := msg) (counter := slice data pos 4)
  let first := recovered (seed := p) (a := a) (data := data) (pos := pos) (d := d)
  let node := fun z i => compress p (addr (a := {a with key := 0}) (tag := 2) (i := z) (j := i))
  let root := pathValue (node := node) (index := a.key) (value := first)
    (path := (List.range height).map fun i => slice data (pos+804+20*i) 20)
  (root, digitSum d)

variable {impl : QueryImpl RandomPermutationOracles Id} (h : Forward impl) (law : ChunkLaw)
include h law

theorem run_layer (p : Bytes) (a : Loc) (index : Nat)
    (data : Data) (pos height : Nat) (msg : Bytes)
    (loc : position index a.level = (a.tree,a.key)) :
    run impl (verifyLayer (P := p) (index := index) (layer := a.level)
      (M := msg) (sig := slice data pos (804+20*height))) =
    let r := layerValue (p := p) (a := a) (data := data) (pos := pos)
      (height := height) (msg := msg)
    if r.2 = 375 then some r.1 else none := by
  rw [verifyLayer, loc]
  simp only [run_bind, V, N, Nat.reduceMul, Nat.reduceAdd]
  rw [take_slice _ _ (by omega), run_wots (h := h) (law := law) (p := p) (a := a)]
  unfold layerValue
  dsimp only
  by_cases ok : digitSum (encoded (seed := p) (a := a) (msg := msg) (counter := slice data pos 4)) = 375 <;> simp only [ok, ite_true, ite_false]
  · simp only [run_map]
    rw [drop_slice _ _ (by omega), Nat.add_sub_cancel_left,
      chunks_slice (law := law) (data := data) (pos := pos+804)
        (width := 20) (count := height) (hw := by decide)]
    exact congrArg some (run_climb (h := h) (p := p)
      (address := fun z i => addr (a := {a with key := 0}) (tag := 2) (i := z) (j := i))
      (value := _) (index := _) (path := _))
  · exact run_pure _ _

def decision (p root : Bytes) (data : Data)
    (pos d : Nat) :=
  let bottom : Loc := ⟨0, treeOf d, leafOf d⟩
  let m := forestRoot (p := p) (a := bottom) (data := data) (pos := pos+20) (d := d)
  let first := layerValue (p := p) (a := bottom) (data := data) (pos := pos+3760)
    (height := 5) (msg := m)
  let second := layerValue (p := p) (a := ⟨1, treeOf d / 32, treeOf d % 32⟩)
    (data := data) (pos := pos+4664) (height := 5) (msg := first.1)
  let third := layerValue (p := p) (a := ⟨2,0, treeOf d / 32⟩)
    (data := data) (pos := pos+5568) (height := 20) (msg := second.1)
  first.2 == 375 && second.2 == 375 && third.2 == 375 && third.1 == root

theorem run_verify (p root msg : Bytes)
    (data : Data) (pos : Nat)
    (hp : p.length = 20) (hr : root.length = 20) (hm : msg.length = 40) :
    run impl (Spec.verify (p ++ root) msg (slice data pos 6772)) =
    decision (p := p) (root := root) (data := data) (pos := pos)
      (d := toNat (hash (slice data pos 20 ++ p ++ root ++ FRAME ++ msg))) := by
  have len : SIG = 6772 := by decide
  rw [Spec.verify]
  simp only [len, List.length_append, hp, hr, hm, slice_length, N, MSG_LEN, V, K, A,
    Nat.reduceAdd, Nat.reduceMul, ne_eq, not_true_eq_false, or_self, ite_false,
    run_bind, List.take_left' hp, List.drop_left' hp]
  rw [take_slice _ _ (by decide), run_digest (h := h)]
  generalize toNat _ = d
  dsimp only
  obtain ⟨loc0,loc1,loc2⟩ := positions d
  rw [loc0, drop_slice _ _ (by decide), take_slice _ _ (by decide),
    run_forest (h := h) (law := law)]
  simp only [drop_slice _ _ (by decide : 3760 ≤ 6772), Nat.reduceSub,
    take_slice _ _ (by decide : 904 ≤ 3012), drop_slice _ _ (by decide : 904 ≤ 3012),
    take_slice _ _ (by decide : 904 ≤ 2108), drop_slice _ _ (by decide : 904 ≤ 2108),
    Nat.add_assoc, Nat.reduceAdd]
  rw [run_layer (h := h) (law := law) (p := p) (a := ⟨0, treeOf d, leafOf d⟩)
    (index := indexOf d) (height := 5) (loc := loc0)]
  unfold decision
  dsimp only
  generalize layerValue (p := p) (a := _) (data := data) (pos := _) (height := _) (msg := _) = r0
  by_cases eq0 : r0.2 = 375 <;> simp only [eq0, ite_true, ite_false]
  · simp only [run_bind]
    rw [run_layer (h := h) (law := law) (p := p) (a := ⟨1, treeOf d / 32, treeOf d % 32⟩)
      (index := indexOf d) (height := 5) (loc := loc1)]
    dsimp only
    generalize layerValue (p := p) (a := _) (data := data) (pos := _) (height := _) (msg := _) = r1
    by_cases eq1 : r1.2 = 375 <;> simp only [eq1, ite_true, ite_false]
    · simp only [run_bind]
      rw [run_layer (h := h) (law := law) (p := p) (a := ⟨2,0, treeOf d / 32⟩)
        (index := indexOf d) (height := 20) (loc := loc2)]
      dsimp only
      generalize layerValue (p := p) (a := _) (data := data) (pos := _) (height := _) (msg := _) = r2
      by_cases eq2 : r2.2 = 375 <;> simp only [eq2, ite_true, ite_false] <;> simp [run_pure, eq2]
    · simp [run_pure, eq1]
  · simp [run_pure, eq0]

end Bridge
