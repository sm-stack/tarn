import Adder.Plain
import Adder.Proof.WordBounds

namespace Adder

/-- The phantom domain distinguishes arithmetic words and digests. -/
inductive Domain where
  | uint | digest

structure Word256 (domain : Domain) where
  val : Nat
  bound : val < 2^256

abbrev U256 := Word256 .uint
abbrev Bytes32 := Word256 .digest

structure Address where
  val : Nat
  bound : val < 2^160

structure Fp (p : Nat) where
  val : Nat
  bound : val < p

namespace Word256
variable {d : Domain}

def read (cd : Call) (off : Nat) : Word256 d := ⟨cd off, cd.word_lt off⟩

instance (n : Nat) : OfNat (Word256 d) n := ⟨⟨n % 2^256, Nat.mod_lt _ (by decide)⟩⟩
instance : Inhabited (Word256 d) := ⟨0⟩
instance : Add (Word256 d) := ⟨fun a b => ⟨wadd a.val b.val, Nat.mod_lt _ (by decide)⟩⟩
instance : Sub (Word256 d) := ⟨fun a b => ⟨wsub a.val b.val, Nat.mod_lt _ (by decide)⟩⟩
instance : Mul (Word256 d) := ⟨fun a b => ⟨wmul a.val b.val, Nat.mod_lt _ (by decide)⟩⟩
instance : Div (Word256 d) := ⟨fun a b => ⟨wdiv a.val b.val, by
  unfold wdiv
  split
  · decide
  exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.bound⟩⟩
instance : Mod (Word256 d) := ⟨fun a b => ⟨wmod a.val b.val, by
  unfold wmod
  split
  · decide
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) a.bound⟩⟩
instance : AndOp (Word256 d) := ⟨fun a b => ⟨wand a.val b.val, Nat.and_lt_two_pow _ b.bound⟩⟩
instance : OrOp (Word256 d) := ⟨fun a b => ⟨wor a.val b.val, Nat.or_lt_two_pow a.bound b.bound⟩⟩
instance : XorOp (Word256 d) := ⟨fun a b => ⟨wxor a.val b.val, Nat.xor_lt_two_pow a.bound b.bound⟩⟩
instance : Complement (Word256 d) := ⟨fun a => ⟨wnot a.val, by unfold wnot; omega⟩⟩
instance : ShiftLeft (Word256 d) := ⟨fun a b => ⟨wshl b.val a.val, by
  unfold wshl
  split
  · exact Nat.mod_lt _ (by decide)
  decide⟩⟩
instance : ShiftRight (Word256 d) := ⟨fun a b => ⟨wshr b.val a.val, by
  unfold wshr
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.bound
  decide⟩⟩
def ofNat (x : Nat) : Word256 d := ⟨x % 2^256, Nat.mod_lt _ (by decide)⟩
instance (priority := low) : HAdd (Word256 d) Nat (Word256 d) := ⟨fun x n => x + ofNat n⟩
instance (priority := low) : HSub (Word256 d) Nat (Word256 d) := ⟨fun x n => x - ofNat n⟩
instance (priority := low) : HMul (Word256 d) Nat (Word256 d) := ⟨fun x n => x * ofNat n⟩
instance (priority := low) : HDiv (Word256 d) Nat (Word256 d) := ⟨fun x n => x / ofNat n⟩
instance (priority := low) : HMod (Word256 d) Nat (Word256 d) := ⟨fun x n => x % ofNat n⟩
instance (priority := low) : HShiftLeft (Word256 d) Nat (Word256 d) := ⟨fun x n => x <<< ofNat n⟩
instance (priority := low) : HShiftRight (Word256 d) Nat (Word256 d) := ⟨fun x n => x >>> ofNat n⟩
instance (priority := low) : HAnd (Word256 d) Nat (Word256 d) := ⟨fun x n => x &&& ofNat n⟩
instance (priority := low) : HOr (Word256 d) Nat (Word256 d) := ⟨fun x n => x ||| ofNat n⟩
instance (priority := low) : HXor (Word256 d) Nat (Word256 d) := ⟨fun x n => x ^^^ ofNat n⟩

instance : LT (Word256 d) := ⟨fun a b => a.val < b.val⟩
instance : LE (Word256 d) := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : Word256 d) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : Word256 d) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))
instance : BEq (Word256 d) := ⟨fun a b => decide (a.val = b.val)⟩

theorem eqVal (a b : Word256 d) : (a = b) ↔ (a.val = b.val) := by
  cases a; cases b; simp
instance : DecidableEq (Word256 d) := fun a b =>
  decidable_of_iff _ (eqVal a b).symm

theorem leVal (a b : Word256 d) : (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl
theorem gtVal (a b : Word256 d) : (a > b) ↔ b.val < a.val := Iff.rfl
theorem geVal (a b : Word256 d) : (a ≥ b) ↔ b.val ≤ a.val := Iff.rfl

theorem flag (a b : Word256 d) : (a == b).toNat = weq a.val b.val := by
  change (decide (a.val = b.val)).toNat = _
  by_cases h : a.val = b.val <;> simp [weq, h]
theorem valIf (p : Prop) [Decidable p] (a b : Word256 d) :
    (if p then a else b).val = if p then a.val else b.val := by split <;> rfl

end Word256

def Address.ofWord (n : Nat) : Address :=
  ⟨wand n (2^160 - 1), Nat.and_lt_two_pow _ (by decide)⟩
instance (n : Nat) : OfNat Address n := ⟨Address.ofWord n⟩
instance : BEq Address := ⟨fun a b => decide (a.val = b.val)⟩

instance : LT Address := ⟨fun a b => a.val < b.val⟩
instance : LE Address := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : Address) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : Address) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))
instance : Add Address := ⟨fun a b => Address.ofWord (wadd a.val b.val)⟩
instance : Sub Address := ⟨fun a b => Address.ofWord (wsub a.val b.val)⟩
instance : Mul Address := ⟨fun a b => Address.ofWord (wmul a.val b.val)⟩
instance : Div Address := ⟨fun a b => Address.ofWord (wdiv a.val b.val)⟩
instance : Mod Address := ⟨fun a b => Address.ofWord (wmod a.val b.val)⟩
instance : AndOp Address := ⟨fun a b => Address.ofWord (wand a.val b.val)⟩
instance : OrOp Address := ⟨fun a b => Address.ofWord (wor a.val b.val)⟩
instance : XorOp Address := ⟨fun a b => Address.ofWord (wxor a.val b.val)⟩
instance : ShiftLeft Address := ⟨fun a b => Address.ofWord (wshl b.val a.val)⟩
instance : ShiftRight Address := ⟨fun a b => Address.ofWord (wshr b.val a.val)⟩

instance (priority := low) : HAdd Address Nat Address := ⟨fun x n => x + Address.ofWord n⟩
instance (priority := low) : HSub Address Nat Address := ⟨fun x n => x - Address.ofWord n⟩
instance (priority := low) : HMul Address Nat Address := ⟨fun x n => x * Address.ofWord n⟩
instance (priority := low) : HDiv Address Nat Address := ⟨fun x n => x / Address.ofWord n⟩
instance (priority := low) : HMod Address Nat Address := ⟨fun x n => x % Address.ofWord n⟩
instance (priority := low) : HShiftLeft Address Nat Address := ⟨fun x n => x <<< Address.ofWord n⟩
instance (priority := low) : HShiftRight Address Nat Address := ⟨fun x n => x >>> Address.ofWord n⟩
instance (priority := low) : HAnd Address Nat Address := ⟨fun x n => x &&& Address.ofWord n⟩
instance (priority := low) : HOr Address Nat Address := ⟨fun x n => x ||| Address.ofWord n⟩
instance (priority := low) : HXor Address Nat Address := ⟨fun x n => x ^^^ Address.ofWord n⟩

namespace Fp
variable {p : Nat} [NeZero p]

def ofWord (x : Nat) : Fp p := ⟨wmod x p, by
  simp only [wmod, if_neg (NeZero.ne p)]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩
instance (n : Nat) : OfNat (Fp p) n := ⟨ofWord n⟩
instance : Add (Fp p) := ⟨fun a b => ⟨waddmod a.val b.val p, by
  simp only [waddmod, if_neg (NeZero.ne p)]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩⟩
instance : Mul (Fp p) := ⟨fun a b => ⟨wmulmod a.val b.val p, by
  simp only [wmulmod, if_neg (NeZero.ne p)]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩⟩
-- p must fit a word when compiling. The subtrahend is already canonical.
instance [NeZero (2^256 - p)] : Sub (Fp p) := ⟨fun a b => ⟨waddmod a.val (wsub p b.val) p, by
  simp only [waddmod, if_neg (NeZero.ne p)]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩⟩
instance : BEq (Fp p) := ⟨fun a b => decide (a.val = b.val)⟩
end Fp

/-- An instance argument, supplied once by the dispatcher. -/
class CallCtx where
  cd : Call

def currentCall [c : CallCtx] := c.cd

def hashTwo [CallCtx] (a b : Bytes32) : Bytes32 :=
  ⟨keccak currentCall [a.val, b.val], Nat.mod_lt _ (by decide)⟩

structure CallArray (α : Type) where
  off : Nat
  len : Nat

namespace CallArray
variable {d : Domain} [CallCtx]

class Reader (α : Type) (β : outParam Type) where
  read : CallCtx → CallArray α → Nat → β

instance : Reader (Word256 d) (Word256 d) :=
  ⟨fun ctx xs i => Word256.read ctx.cd (wadd xs.off (wmul 32 i))⟩

def get {α β : Type} [Reader α β] (xs : CallArray α) (i : Nat) : β :=
  Reader.read (inferInstance : CallCtx) xs i

def foldl (xs : CallArray (Word256 d)) (init : Word256 d)
    (step : Word256 d → Word256 d → Word256 d) : Word256 d :=
  (iterate xs.len (init, xs.off) fun _ s =>
    (step s.1 (Word256.read currentCall s.2), wadd s.2 32)).1

def foldWords (cd : Call) (n off init : Nat) (step : Nat → Nat → Nat) :=
  (iterate n (init, off) fun _ s => (step s.1 (cd s.2), wadd s.2 32)).1

theorem erase (xs : CallArray (Word256 d)) (init : Word256 d)
    (step : Word256 d → Word256 d → Word256 d) (raw : Nat → Nat → Nat)
    (h : ∀ a b, (step a b).val = raw a.val b.val) :
    (xs.foldl init step).val = foldWords currentCall xs.len xs.off init.val raw := by
  obtain ⟨off,n⟩ := xs
  unfold foldl foldWords
  induction n generalizing init off with
  | zero => rfl
  | succ n ih =>
    simp only [iterate]
    have hi := ih (step init (Word256.read currentCall off)) (wadd off 32)
    rw [h] at hi
    exact hi
end CallArray
end Adder
