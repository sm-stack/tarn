import Paths
import Sum

open leanSphincs.Spec Adder Adder.Surface
-- Prove the packed checksum, WOTS+C leaf and FORS forest agree with the
-- byte-list calculations used to evaluate the oracle program.
namespace Bridge

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem checksum_eq (x : Nat) : checksum x = digitSum x := by
  have nibs (y : Nat) : wadd (wand y S160.nibbleMask) (wand (wshr 4 y) S160.nibbleMask) =
      pairs 10 y := by
    have h (a : Nat) : wand a S160.nibbleMask < 2^160 :=
      Nat.and_lt_two_pow a (y := S160.nibbleMask) (by decide)
    have lt : wand y S160.nibbleMask + wand (wshr 4 y) S160.nibbleMask < 2^256 := by
      have hy := h y
      have hz := h (wshr 4 y)
      omega
    rw [wadd, Nat.mod_eq_of_lt lt, pairs, show repeated 3855 10 = S160.nibbleMask by decide,
      wshr, ite_eq_left (by decide)]
    rfl
  have bytes (y : Nat) : wadd (wand (pairs 10 y) S160.byteMask)
      (wand (wshr 8 (pairs 10 y)) S160.byteMask) = lanes 10 y := by
    have h (a : Nat) : wand a S160.byteMask < 2^160 :=
      Nat.and_lt_two_pow a (y := S160.byteMask) (by decide)
    have lt : wand (pairs 10 y) S160.byteMask + wand (wshr 8 (pairs 10 y)) S160.byteMask < 2^256 := by
      have hy := h (pairs 10 y)
      have hz := h (wshr 8 (pairs 10 y))
      omega
    rw [wadd, Nat.mod_eq_of_lt lt, lanes, show repeated 255 10 = S160.byteMask by decide,
      wshr, ite_eq_left (by decide)]
    rfl
  simp only [checksum, opAdd, opAnd, opShr, opMul, nibs, bytes]
  rw [show 65535 = 2^16-1 by decide, mask, ← fast_sum,
    show repeated 1 10 = S160.laneSum by decide]
  simp only [wmul, wshr, show 96 < 256 by decide, show 144 < 256 by decide, ite_true]
  rfl

variable (cd : Call) (hc : Matches cd)
include hc

theorem wots_leaf (seed : Nat) (a : Loc) (ha : Small a)
    (d pos : Nat) (hd : d < Adder.W) (hp : pos < 2^80) :
    high 20 (wotsLeaf (cd := cd) (seed := seed) (base := keyed a) (d := d) (pos := pos)) =
      recovered (seed := high 20 seed) (a := a) (data := dataOf cd) (pos := pos) (d := d) := by
  have first (k : Nat) (hk : k < 40) :
      high 20 (endpoint cd seed (wor (keyed a) (wshl 112 k))
        (wadd (wadd 4 (wmul S160.n k)) pos) (wnot d) (wsub 252 (wmul 4 k))) =
      part cd seed a pos d k := by
    rw [show wadd (wadd 4 (wmul S160.n k)) pos = pos+4+20*k by
      unfold wadd wmul S160.n; omega]
    rw [show wsub 252 (wmul 4 k) = 252 - 4*k by unfold wsub wmul; omega]
    exact end_eq cd hc seed a ha pos d k hd hk
  have second (k : Nat) (hk : k+1 < 40) :
      high 20 (endpoint cd seed (wor (keyed a) (wshl 112 (wadd k 1)))
        (wadd (wadd (wadd 4 (wmul S160.n k)) pos) S160.n) (wnot d) (wsub 248 (wmul 4 k))) =
      part cd seed a pos d (k+1) := by
    rw [show wadd k 1 = k+1 by unfold wadd; omega,
      show wadd (wadd (wadd 4 (wmul S160.n k)) pos) S160.n = pos+4+20*(k+1) by
        unfold wadd wmul S160.n; omega]
    rw [show wsub 248 (wmul 4 k) = 252 - 4*(k+1) by unfold wsub wmul; omega]
    exact end_eq cd hc seed a ha pos d (k+1) hd hk

  have suffix : input (⟨wshr 92 (wnot d)⟩ : Bytes8) = be 4 0 ++ be 4 0 := by
    rw [← zero_suffix, Bytes8.zero, input_high, input_high]
    apply be_inj
    · rw [high_len _ (by decide), high_len _ (by decide)]
    rw [high_number, high_number, wshr, ite_eq_left (by decide), wnot]
    omega
  simp only [wotsLeaf, chainPair, opShr, opSub, suffix, hash_node cd hc, input_pair, input_node, opShl, opMul, opAdd, opOr,
    header_eq (ha := ha) (ht := (by decide : 1 < 256)),
    recovered, compress, addr, adrs, headBytes, List.append_assoc]
  apply congrArg (List.take 20)
  apply congrArg hash
  iterate 7 apply congrArg (List.append _)
  simp (disch := decide) only [first, second]
  rw [show List.range 40 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
       20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] by decide]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

theorem wots_eq (seed : Nat) (a : Loc) (ha : Small a)
    (msg pos : Nat) (hp : pos < 2^80) :
    let r := wots (cd := cd) (seed := seed) (base := keyed a) (msg := msg) (pos := pos)
    let d := encoded (seed := high 20 seed) (a := a) (msg := high 20 msg) (counter := slice (dataOf cd) pos 4)
    (high 20 r.1, r.2) =
      (recovered (seed := high 20 seed) (a := a) (data := dataOf cd) (pos := pos) (d := d), digitSum d) := by
  have small (x : Bytes) : toNat (hash x) < Adder.W := by
    have h := bound (hash x)
    rw [hash_length] at h
    exact h
  simp only [wots, hash_input cd hc, checksum_eq,
    input_pair, input_node, high4, input_high, read_high _ _ (by decide : 4 ≤ 32),
    header_eq (ha := ha) (ht := (by decide : 7 < 256)), zero_suffix,
    encoded, addr, adrs, headBytes, List.append_assoc]
  exact Prod.ext (wots_leaf cd hc seed a ha _ pos (small _) hp) rfl

theorem opening_eq (seed : Nat) (a : Loc) (ha : Small a)
    (c s pos : Nat) (hc' : c < 17) (hs : s < 1024) (hp : pos < 2^72) :
    high 20 (fors (cd := cd) (seed := seed) (base := keyed a) (index := c*2^10+s) (pos := pos)) =
      openingRoot (p := high 20 seed) (a := a) (c := c) (s := s) (data := dataOf cd) (pos := pos) := by
  have hx : c*2^10+s < 2^32 := by omega
  simp only [fors, opAdd, show wadd pos S160.n = pos+20 by unfold wadd S160.n; omega]
  rw [climb_eq (hc := hc) (ha := ha) (ht := by decide) (hh := by decide) (hx := hx) (hp := by omega)]
  simp only [openingRoot, hash_node cd hc, input_pair, input_node,
    header_eq (ha := ha) (ht := (by decide : 3 < 256)), fors_suffix _ hx,
    read_high _ _ (by decide : 20 ≤ 32), compress, addr, adrs, headBytes, List.append_assoc,
    Nat.sub_zero]

theorem forest_eq (seed : Nat) (a : Loc) (ha : Small a)
    (d pos : Nat) (hp : pos < 2^70) :
    high 20 (forest (cd := cd) (seed := seed) (base := keyed a) (d := d) (pos := pos)) =
      forestRoot (p := high 20 seed) (a := a) (data := dataOf cd) (pos := pos+20) (d := d) := by
  simp only [forest, hash_node cd hc, input_pair, input_node, input_map, S160.trees,
    header_eq (ha := ha) (ht := (by decide : 4 < 256)), zero_suffix,
    forestRoot, compress, addr, adrs, headBytes, List.append_assoc]
  apply congrArg (List.take 20)
  apply congrArg hash
  iterate 7 apply congrArg (List.append _)
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  replace hi := List.mem_range.mp hi
  have hs : selection d i < 1024 := Nat.mod_lt _ (by decide)
  have idx : wor (wshl 10 i) (wand (wshr (wsub 246 (wmul 10 i)) d) 1023) = i*2^10 + selection d i := by
    rw [wshl, ite_eq_left (by decide), Nat.mod_eq_of_lt (by omega),
      show wsub 246 (wmul 10 i) = 246-10*i by unfold wsub wmul; omega, wshr, ite_eq_left (by omega),
      show 1023 = 2^10-1 by decide, mask, join (x := _) (y := _) (n := _) (hy := hs)]
    rfl
  have off : wadd pos (wadd S160.n (wmul S160.opening i)) = pos+20+220*i := by
    unfold wadd wmul S160.opening S160.height S160.n; omega
  simp only [opAdd, opMul, opSub, opAnd, opOr, opShl, opShr, idx, off]
  exact opening_eq (hc := hc) (seed := seed) (ha := ha) (hc' := hi) (hs := hs) (pos := _) (hp := by omega)

end Bridge
