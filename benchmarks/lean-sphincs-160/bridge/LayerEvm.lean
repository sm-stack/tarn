import RecoverEvm

open leanSphincs.Spec Adder Adder.Surface
-- A layer first recovers the one-time public key and then authenticates it.
namespace Bridge

set_option maxRecDepth 4000

def asPair (r : Nat × Nat) := (high 20 r.1, r.2)

theorem layer_eq (cd : Call) (hc : Matches cd)
    (seed : Nat) (a : Loc) (ha : Small a)
    (h msg pos : Nat) (hh : h ≤ 20) (hp : pos < 2^72) :
    asPair (layer (cd := cd) (a := ⟨seed, base a⟩) (levels := h)
      (index := a.key) (msg := msg) (pos := pos)) =
    layerValue (p := high 20 seed) (a := a) (data := dataOf cd) (pos := pos)
      (height := h) (msg := high 20 msg) := by
  have path (v : Nat) := climb_eq (hc := hc) (seed := seed) (a := {a with key := 0})
    (ha := ⟨ha.level, ha.tree, show 0 < 2^32 by decide⟩) (t := 2) (ht := by decide)
    (h := h) (c := 0) (s := a.key) (pos := pos+804) (v := v) (hh := hh)
    (hx := by simpa using ha.key) (hp := by omega)
  have kb : keyed {a with key := 0} = base a := by
    unfold keyed
    rw [show wshl 144 0 = 0 by decide]
    change (base a ||| 0) = _
    simp
  simp only [kb, zero_mul, zero_add] at path
  have eq := wots_eq (hc := hc) (seed := seed) (ha := ha)
    (msg := msg) (pos := pos) (hp := by omega)
  unfold layer
  simp only [opOr, opShl, opAdd, show wadd S160.wotsBytes pos = pos+804 by
    unfold wadd S160.wotsBytes S160.chains S160.n; omega]
  unfold keyed at eq
  generalize wots (cd := cd) (seed := seed) (base := _) (msg := msg) (pos := pos) = pair at eq ⊢
  obtain ⟨v,s⟩ := pair
  simp only [asPair, path, layerValue]
  simp only [Prod.mk.injEq] at eq
  rw [eq.1, eq.2]

theorem frame_eq : high 20 S160.frame = FRAME := by decide +kernel

theorem bits_tree (d : Nat) : wand (wshr 48 d) 0x1ffffff = treeOf d := mask _ 25
theorem bits_leaf (d : Nat) : wand (wshr 40 d) 31 = leafOf d := mask _ 5

theorem root_eq (r x : Nat) (hr : wshl 96 (wshr 96 r) = r) :
    (wshl 96 (wshr 96 x) == r) = (high 20 x == high 20 r) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  have aux : high 20 x = high 20 r ↔ toNat (high 20 x) = toNat (high 20 r) :=
    ⟨congrArg _, be_inj (by rw [high_len _ (by decide), high_len _ (by decide)])⟩
  rw [aux, high_number, high_number]
  have pad (w : Nat) : wshl 96 (wshr 96 w) = w % 2^256 / 256^(32-20) * 2^96 := by
    simp only [wshl, wshr, show 96 < 256 by decide, ite_true]
    rw [show (2:Nat)^256 = 2^160 * 2^96 by decide, Nat.mul_mod_mul_right,
      show (256:Nat)^(32-20) = 2^96 by decide, Nat.mod_mul_left_div_self]
  rw [pad] at hr
  rw [pad]
  omega

end Bridge
