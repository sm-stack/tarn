import LayerEvm

open leanSphincs leanSphincs.Spec Adder Adder.Surface

-- Adder generates this wrapper for a Surface entry with five word arguments.
abbrev contract.entry := verify.asWords

namespace Bridge
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def message (m0 m1 : Nat) := be 32 m0 ++ high 8 m1

theorem accepts_eq (cd : Call) (hc : Matches cd)
    (seed root m0 m1 pos : Nat) (hp : pos < 2^65)
    (hr : wshl 96 (wshr 96 root) = root) :
    accepts (cd := cd) (seed := seed) (root := root) (m0 := m0) (m1 := m1) (pos := pos) =
    (decision (p := high 20 seed) (root := high 20 root) (data := dataOf cd) (pos := pos)
      (d := toNat (hash (slice (dataOf cd) pos 20 ++ high 20 seed ++ high 20 root ++
        FRAME ++ message m0 m1)))).toNat := by
  simp only [accepts, hash_input cd hc, input_pair, input_node, input_nat, input_high,
    read_high _ _ (by decide : 20 ≤ 32), frame_eq, message, List.append_assoc,
    opAnd, opShr, opOr, opShl, opAdd, bits_tree, bits_leaf]
  generalize toNat _ = d
  let a : Loc := ⟨0,treeOf d,leafOf d⟩
  let b : Loc := ⟨1,treeOf d/32,treeOf d%32⟩
  let c : Loc := ⟨2,0,treeOf d/32⟩
  have ht : treeOf d < 2^25 := Nat.mod_lt _ (by decide)
  have hl : leafOf d < 32 := Nat.mod_lt _ (by decide)
  have ha : Small a := by constructor <;> simp only [a] <;> omega
  have hb : Small b := by constructor <;> simp only [b] <;> omega
  have htop : Small c := by constructor <;> simp only [c] <;> omega
  have ba : base a = wshl 184 (treeOf d) := by
    simp only [base, a]
    rw [show wshl 248 0 = 0 by decide]
    change (0 ||| wshl 184 (treeOf d)) = _
    simp
  have bc : base c = wshl 248 2 := by
    simp only [base, c]
    rw [show wshl 184 0 = 0 by decide]
    change (wshl 248 2 ||| 0) = _
    simp
  unfold decision
  dsimp only
  rw [← forest_eq (hc := hc) (seed := seed) (ha := ha) (d := d) (pos := pos) (hp := by omega),
    ← layer_eq (hc := hc) (seed := seed) (ha := ha) (h := 5) (hh := by decide)
      (pos := pos+3760) (hp := by omega)]
  simp only [asPair]
  rw [← layer_eq (hc := hc) (seed := seed) (ha := hb) (h := 5) (hh := by decide)
      (pos := pos+4664) (hp := by omega)]
  simp only [asPair]
  rw [← layer_eq (hc := hc) (seed := seed) (ha := htop) (h := 20) (hh := by decide)
      (pos := pos+5568) (hp := by omega)]
  simp only [asPair, keyed, ba, bc, layer5, layer20, show wshr 5 (treeOf d) = treeOf d/32 by rfl,
    show wand (treeOf d) 31 = treeOf d%32 from mask _ 5, show base b =
      wor (wshl 248 1) (wshl 184 (treeOf d/32)) by rfl,
    show wadd S160.firstWots pos = pos+3760 by
      change wadd 3760 pos = _
      unfold wadd; omega,
    show wadd S160.secondWots pos = pos+4664 by
      change wadd 4664 pos = _
      unfold wadd; omega,
    show wadd S160.thirdWots pos = pos+5568 by
      change wadd 5568 pos = _
      unfold wadd; omega]
  dsimp only [a,b,c]
  generalize layer (cd := cd) (a := _) (levels := 5) (index := _) (msg := _) (pos := (pos+3760)) = r0
  cases r0
  generalize layer (cd := cd) (a := _) (levels := 5) (index := _) (msg := _) (pos := (pos+4664)) = r1
  cases r1
  generalize layer (cd := cd) (a := _) (levels := 20) (index := _) (msg := _) (pos := (pos+5568)) = r2
  cases r2
  simp only [root_eq _ _ hr, S160.target]

structure Canonical (cd : Call) : Prop where
  value : cd.value = 0
  size : cd.size = 6980
  selector : wshr 224 (cd.word 0) = S160.selector
  offset : cd.word 132 = 160
  length : cd.word 164 = 6772
  seed : wshl 160 (cd.word 4) = 0
  root : wshl 96 (wshr 96 (cd.word 36)) = cd.word 36
  tail : wshl 64 (cd.word 100) = 0

theorem decode (cd : Call) (h : Canonical cd) :
    contract.entry cd = .ok [accepts (cd := cd) (seed := cd.word 4) (root := cd.word 36)
      (m0 := cd.word 68) (m1 := cd.word 100) (pos := 196)] := by
  unfold contract.entry verify.asWords
  rw [h.offset]
  have value : (@Adder.Surface.callValue ⟨cd⟩ == 0) = true := by
    change decide (cd.value % 2^256 = 0) = true
    rw [h.value]
    decide
  simp only [_root_.verify, bind, pure, Except.bind, Except.pure,
    View.calldataLength, View.callValue, readU32, View.loadWord, View.context,
    Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, dataSize, h.size, value, h.selector, opAdd, opShl, h.seed, h.tail,
    show wadd 160 4 = 164 by decide, h.length, show S160.sigBytes = 6772 by decide,
    show 6980 % 2^256 = 6980 by decide, show decide (6980 ≥ 164) = true by decide,
    show decide (160 < 2^64) = true by decide, show decide (wadd 160 35 < 6980) = true by decide,
    show decide (6772 < 2^64) = true by decide,
    show decide (wadd (wadd 160 6772) 36 ≤ 6980) = true by decide]
  rfl

-- The EVM observes value and size as 256-bit words. Offsets are relative
-- to the argument block after the selector, then skip the length word.
def sigStart (cd : Call) := cd.word 132 + 36

structure ValidABI (cd : Call) : Prop where
  value : Adder.callValue cd = 0
  selector : wshr 224 (cd.word 0) = S160.selector
  head : 164 ≤ dataSize cd
  offset : cd.word 132 < 2^64
  lengthWord : cd.word 132 + 35 < dataSize cd
  length : cd.word (cd.word 132 + 4) = S160.sigBytes
  bounds : sigStart cd + S160.sigBytes ≤ dataSize cd
  seed : wshl 160 (cd.word 4) = 0
  root : wshl 96 (wshr 96 (cd.word 36)) = cd.word 36
  tail : wshl 64 (cd.word 100) = 0

theorem accepted_root (cd : Call) (seed root m0 m1 pos : Nat)
    (ok : accepts cd seed root m0 m1 pos = 1) :
    wshl 96 (wshr 96 root) = root := by
  simp only [accepts] at ok
  simp only [Bool.toNat_eq_one, Bool.and_eq_true, beq_iff_eq, opShl, opShr] at ok
  have pad (x : Nat) : wshl 96 (wshr 96 (wshl 96 x)) = wshl 96 x := by
    simp only [wshl, wshr, show 96 < 256 by decide, ite_true]
    omega
  exact (congrArg (fun x => wshl 96 (wshr 96 x)) ok.2.symm).trans ((pad _).trans ok.2)

private theorem revert_view (cd : Call) :
    (throw [] : View Unit) cd = .error [] := rfl

private theorem pass {p : Prop} [Decidable p] {x : May (List Nat)} :
    (if p then Except.error [] else x) = .ok [1] ↔ ¬ p ∧ x = .ok [1] := by
  split <;> simp_all

theorem decode_success (cd : Call) (ok : contract.entry cd = .ok [1]) :
    ValidABI cd ∧ accepts cd (cd.word 4) (cd.word 36) (cd.word 68) (cd.word 100)
      (sigStart cd) = 1 := by
  simp only [contract.entry, verify.asWords, _root_.verify, bind, pure, Except.bind, Except.pure,
    View.calldataLength, View.callValue, readU32, View.loadWord, View.context,
    revert_view, pass, not_not, Except.ok.injEq, List.cons.injEq, and_true, opAdd, opShl,
    ite_apply, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_false_iff_not] at ok
  obtain ⟨hv, hs, hh, ho, hw, _, hb, ok⟩ := ok
  split at ok
  · rename_i valid
    simp only [Bool.and_eq_true, beq_iff_eq] at valid
    have len := valid.1.1
    have off (k : Nat) (hk : k ≤ 36) : wadd (cd.word 132) k = cd.word 132 + k := by
      unfold wadd
      omega
    rw [len] at hb
    rw [off 4 (by decide)] at len
    rw [off 35 (by decide)] at hw
    rw [off 36 (by decide)] at ok
    refine ⟨⟨congrArg (fun v => v.val) hv, hs, hh, ho, hw, len, ?_,
      valid.1.2, accepted_root _ _ _ _ _ _ ok, valid.2⟩, ok⟩
    change wadd (wadd (cd.word 132) 6772) 36 ≤ dataSize cd at hb
    change cd.word 132 + 36 + 6772 ≤ dataSize cd
    unfold wadd at hb
    omega
  · cases ok

end Bridge
