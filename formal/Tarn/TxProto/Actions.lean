/- Checked source primitives and structural link steps for the Tx reader. -/
import Tarn.TxProto.IR
import Tarn.Surface.Forward

namespace Tarn.TxProto
open Surface

instance : HAdd U256 U256 (Tx U256) := ⟨Checked.add⟩
instance : HSub U256 U256 (Tx U256) := ⟨Checked.sub⟩

def argument (off : Nat) : Tx U256 := fun cd s =>
  .pure ⟨cd.toCall off, cd.toCall.word_lt off⟩ s

def readSlot (key : Nat) : Tx U256 := fun _ s =>
  .pure ⟨s.slot key % W, Nat.mod_lt _ (by decide)⟩ s

def mappingSlot (keys : List Nat) (base : Nat) : Tx Nat := fun cd s =>
  .pure (keys.foldl (fun acc key => hashPair cd key acc) base) s

def selector (x : Nat) : Tx Nat := pure (wshr 224 x)
def logWord (topics : List Nat) (word : U256) : Tx Unit :=
  emit ⟨topics, bytesOf 32 (word.val % W)⟩

namespace Link

abbrev Entry := Tx (List Nat)

def test (p : Prop) [Decidable p] := if p then 1 else 0
def invert (x : Nat) := if x = 0 then 1 else 0

-- Replay a read through any number of earlier writes. Address aliases
-- remain symbolic until evaluation, including debit then self-credit.
theorem baseSlot (s : Own) (q : Nat) : s.slot q % W = s.slot q % W := rfl

theorem stepSlot (s : Own) (q k v x : Nat) (h : s.slot q % W = x) :
    (s.sstore k v).slot q % W = if q = k then v % W else x := by
  rw [← h]
  change (if q = k then v else s.slot q) % W = _
  split <;> rfl

theorem sameSlot (s : Own) (k v : Nat) : (s.sstore k v).slot k % W = v % W := by
  simp only [Own.sstore, Own.slot, put, ite_true]

theorem readUsing (cd : TxCall) (s : Own) (q : Nat) (f : U256 → Entry)
    (x : Nat) (eq : s.slot q % W = x) {r : Run}
    (h : f ⟨x, eq ▸ Nat.mod_lt _ (by decide : 0 < W)⟩ cd s = r) :
    (readSlot q >>= f) cd s = r := by
  subst x
  exact h

theorem returned (cd : TxCall) (s : Own) (x : Nat) :
    (pure [x % W] : Entry) cd s = .pure [(x % W) % W] s := by
  rw [Nat.mod_mod]; rfl

theorem sender (cd : TxCall) (s : Own) (k : Nat → Entry) {r : Run}
    (h : k (cd.sender % 2^160) cd s = r) : (caller >>= k) cd s = r := by
  unfold TxCall.sender at h
  rw [Nat.mod_mod] at h
  exact h

theorem branch (cd : TxCall) (s : Own) (x y : Nat) (a b : Entry) {r t : Run}
    (ha : a cd s = r) (hb : b cd s = t) :
    (if x = y then a else b) cd s = if test (x = y) = 0 then t else r := by
  by_cases h : x = y <;> simp [test, h, ha, hb]

theorem elseFail (cd : TxCall) (s : Own) (x y : Nat) (a : Entry) {r : Run}
    (ha : a cd s = r) :
    (if x = y then a else (throw [] : Entry)) cd s =
      if test (x = y) = 0 then .reverts [] else r := by
  by_cases h : x = y
  · simpa [h, test] using ha
  · simp [h, test]; rfl

theorem le (cd : TxCall) (s : Own) (x y : Nat) (k : Unit → Entry) {r : Run}
    (h : k () cd s = r) :
    (Core.req (decide (x ≤ y)) [] >>= k) cd s =
      if invert (test (y < x)) = 0 then .reverts [] else r := by
  unfold Core.req
  by_cases ok : x ≤ y
  · simpa [ok, invert, test, Nat.not_lt.mpr ok, Tx.pure_bind] using h
  · simp [ok, invert, test, Nat.lt_of_not_ge ok]; rfl

theorem zero (cd : TxCall) (s : Own) (x : Nat) (k : Unit → Entry) {r : Run}
    (h : k () cd s = r) :
    (Core.req (decide (x = 0)) [] >>= k) cd s =
      if invert x = 0 then .reverts [] else r := by
  unfold Core.req
  by_cases ok : x = 0
  · simpa [ok, invert, Tx.pure_bind] using h
  · simp [ok, invert]; rfl

theorem eq (cd : TxCall) (s : Own) (x y : Nat) (k : Unit → Entry) {r : Run}
    (h : k () cd s = r) :
    (Core.req (decide (x = y)) [] >>= k) cd s =
      if test (x = y) = 0 then .reverts [] else r := by
  unfold Core.req
  by_cases ok : x = y
  · simpa [ok, test, Tx.pure_bind] using h
  · simp [ok, test]; rfl

theorem write (cd : TxCall) (s : Own) (f : Own → Own) (k : Unit → Entry) {r : Run}
    (h : k () cd (f s) = r) :
    (TxProto.write f >>= k) cd s = if cd.static then .halts else r := by
  change Run.bind (if cd.static then .halts else .pure () (f s)) (fun a => k a cd) = _
  split
  · rfl
  · exact h

def debit (a b : U256) : U256 := ⟨(a.val + W - b.val) % W, Nat.mod_lt _ (by decide)⟩
def credit (a b : U256) : U256 := ⟨(a.val + b.val) % W, Nat.mod_lt _ (by decide)⟩

private theorem wordEq {x y : U256} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem packSub (a b : U256) : Checked.Operand.pack (wsub a.val b.val) = debit a b := by
  apply wordEq
  change ((W + a.val - b.val) % W + 0) % W = (a.val + W - b.val) % W
  rw [Nat.add_zero, Nat.mod_mod, Nat.add_comm W]

theorem packAdd (a b : U256) : Checked.Operand.pack (wadd a.val b.val) = credit a b := by
  apply wordEq
  change ((a.val + b.val) % W + 0) % W = (a.val + b.val) % W
  rw [Nat.add_zero, Nat.mod_mod]

theorem sub (cd : TxCall) (s : Own) (a b : U256) (k : U256 → Entry) {r : Run}
    (h : k (debit a b) cd s = r) :
    (Checked.sub a b >>= k) cd s =
      if invert (test (a.val < b.val)) = 0 then .reverts (panicPayload 0x11) else r := by
  unfold Checked.sub
  change ((if a.val < b.val then throw (panicPayload 0x11) else
    pure (Checked.Operand.pack (wsub a.val b.val))) >>= k) cd s = _
  rw [packSub]
  by_cases ok : a.val < b.val
  · simp [ok, invert, test]; rfl
  · simpa [ok, invert, test, Tx.pure_bind] using h

theorem add (cd : TxCall) (s : Own) (a b : U256) (k : U256 → Entry) {r : Run}
    (h : k (credit a b) cd s = r) :
    (Checked.add a b >>= k) cd s =
      if invert (test (wadd a.val b.val < a.val)) = 0 then .reverts (panicPayload 0x11) else r := by
  unfold Checked.add
  change ((if wadd a.val b.val < a.val then throw (panicPayload 0x11) else
    pure (Checked.Operand.pack (wadd a.val b.val))) >>= k) cd s = _
  rw [packAdd]
  by_cases ok : wadd a.val b.val < a.val
  · simp [invert, test, ok]; rfl
  · simpa [invert, test, ok, Tx.pure_bind] using h

end Link
end Tarn.TxProto
