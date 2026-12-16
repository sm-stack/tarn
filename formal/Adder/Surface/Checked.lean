/- Solidity failures and checked unsigned arithmetic on 256-bit words. -/
import Adder.Surface.PreludeSpec
import Lean

namespace Adder.Surface

def panicPayload (code : Nat) : List Nat := errorPayload 0x4e487b71 [code]

/-- ABI Error(string) uses the UTF-8 byte length and right-pads the tail. -/
def stringPayload (msg : String) : List Nat :=
  let bytes := msg.toUTF8.data.toList.map _root_.UInt8.toNat
  errorPayload 0x08c379a0 [32, bytes.length] ++ bytes ++
    List.replicate ((32 - bytes.length % 32) % 32) 0

scoped macro "revert! " err:term : doElem => `(doElem| throw $err)
scoped macro "require! " flag:term ", " err:term : doElem =>
  `(doElem| if !($flag : Bool) then revert! $err)
scoped macro "require! " flag:term : doElem => `(doElem| require! $flag, [])
scoped macro "requireErr! " flag:term ", " err:term : doElem =>
  `(doElem| require! $flag, $err)

scoped macro "evmPanic! " code:term : doElem =>
  `(doElem| revert! (panicPayload $code))

-- Materialize static strings before the reader visits the contract.
open Lean in
scoped macro "revertString! " msg:str : doElem =>
  `(doElem| revert! $(quote (stringPayload msg.getString)))

namespace Checked

/-- Word-valued Nat lanes and nominal unsigned words share the same checks. -/
class Operand (α : Type) where
  val : α → Nat
  pack : Nat → α

instance : Operand Nat := ⟨id, id⟩
instance : Operand U256 := ⟨Word256.val, fun x => ⟨wadd x 0, Nat.mod_lt _ (by decide)⟩⟩

open Operand
variable {m : Type → Type} [Monad m] [MonadExceptOf (List Nat) m] {α : Type} [Operand α]

def add (a b : α) : m α := do
  let c := wadd (val a) (val b)
  if c < val a then evmPanic! 0x11
  else return pack c

def sub (a b : α) : m α := do
  if val a < val b then evmPanic! 0x11
  else return pack (wsub (val a) (val b))

def mul (a b : α) : m α := do
  let c := wmul (val a) (val b)
  if wand (wiszero (wiszero (val a))) (wiszero (weq (wdiv c (val a)) (val b))) ≠ 0 then
    evmPanic! 0x11
  else return pack c

def div (a b : α) : m α := do
  if val b = 0 then evmPanic! 0x12
  else return pack (wdiv (val a) (val b))

def mod (a b : α) : m α := do
  if val b = 0 then evmPanic! 0x12
  else return pack (wmod (val a) (val b))

end Checked
end Adder.Surface
