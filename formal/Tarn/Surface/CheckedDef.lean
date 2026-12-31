/- Solidity failures and checked unsigned arithmetic on 256-bit words. -/
import Tarn.Surface.Types
import Tarn.Core

namespace Tarn.Surface

/-- ABI Error(string) uses the UTF-8 byte length and right-pads the tail. -/
def stringPayload (msg : String) : List Nat :=
  let bytes := msg.toUTF8.data.toList.map _root_.UInt8.toNat
  errorPayload 0x08c379a0 [32, bytes.length] ++ bytes ++
    List.replicate ((32 - bytes.length % 32) % 32) 0

namespace Checked

/-- Word-valued Nat lanes and nominal unsigned words share the same checks. -/
class Operand (α : Type) where
  val : α → Nat
  pack : Nat → α

instance : Operand Nat := ⟨id, id⟩
instance : Operand U256 := ⟨Word256.val, fun x => ⟨wadd x 0, Kernel.wadd_lt ..⟩⟩

open Operand
variable {m : Type → Type} [Monad m] [MonadExceptOf (List Nat) m] {α : Type} [Operand α]

def add (a b : α) : m α := do
  let c := wadd (val a) (val b)
  if c < val a then throw (panicPayload 0x11)
  else return pack c

def sub (a b : α) : m α := do
  if val a < val b then throw (panicPayload 0x11)
  else return pack (wsub (val a) (val b))

def mul (a b : α) : m α := do
  let c := wmul (val a) (val b)
  if wand (wiszero (wiszero (val a))) (wiszero (weq (wdiv c (val a)) (val b))) ≠ 0 then
    throw (panicPayload 0x11)
  else return pack c

def div (a b : α) : m α := do
  if val b = 0 then throw (panicPayload 0x12)
  else return pack (wdiv (val a) (val b))

def mod (a b : α) : m α := do
  if val b = 0 then throw (panicPayload 0x12)
  else return pack (wmod (val a) (val b))

section
variable {bits : Nat}
open scoped Tarn.Surface.Unchecked

-- Compare after sign extension so the same tests work at every lane width.
def signedAdd (a b : IntN bits) : May (IntN bits) := do
  let c := a + b
  if sltW c.val a.val ≠ sltW b.val 0 then throw (panicPayload 0x11)
  return c

def signedSub (a b : IntN bits) : May (IntN bits) := do
  let c := a - b
  if sltW a.val c.val ≠ sltW b.val 0 then throw (panicPayload 0x11)
  return c

private def minOverNegOne (a b : IntN bits) :=
  wand (weq a.val (wsub 0 (wshl (bits - 1) 1))) (weq b.val (W - 1))

def signedMul (a b : IntN bits) : May (IntN bits) := do
  let c := a * b
  -- SDIV itself wraps min / -1 at 256 bits.
  if wor (minOverNegOne b a)
      (wand (wiszero (wiszero a.val)) (wiszero (weq (sdivW c.val a.val) b.val))) ≠ 0 then
    throw (panicPayload 0x11)
  return c

def signedDiv (a b : IntN bits) : May (IntN bits) := do
  if b.val = 0 then throw (panicPayload 0x12)
  if minOverNegOne a b ≠ 0 then throw (panicPayload 0x11)
  return a / b

def signedMod (a b : IntN bits) : May (IntN bits) := do
  if b.val = 0 then throw (panicPayload 0x12)
  return a % b
end
class Arithmetic (α : Type) where
  add : α → α → May α
  sub : α → α → May α
  mul : α → α → May α
  div : α → α → May α
  mod : α → α → May α

instance : Arithmetic U256 := ⟨add, sub, mul, div, mod⟩
instance : Arithmetic (IntN bits) := ⟨signedAdd, signedSub, signedMul, signedDiv, signedMod⟩

end Checked

instance : MonadLift May Pure := ⟨fun x _ => x⟩

@[default_instance 110] instance (priority := 900) [Checked.Arithmetic α] : HAdd α α (May α) := ⟨Checked.Arithmetic.add⟩
@[default_instance 110] instance (priority := 900) [Checked.Arithmetic α] : HSub α α (May α) := ⟨Checked.Arithmetic.sub⟩
@[default_instance 110] instance (priority := 900) [Checked.Arithmetic α] : HMul α α (May α) := ⟨Checked.Arithmetic.mul⟩
@[default_instance 110] instance (priority := 900) [Checked.Arithmetic α] : HDiv α α (May α) := ⟨Checked.Arithmetic.div⟩
@[default_instance 110] instance (priority := 900) [Checked.Arithmetic α] : HMod α α (May α) := ⟨Checked.Arithmetic.mod⟩

def Checked.lift [MonadLiftT May m] (x : May α) : m α := monadLift x

end Tarn.Surface
