/- A field of storage as data, and what reads and writes it. `storage!` and
   `struct!` only say where a field lies and of what type it is: which slot,
   which bytes of it. What an access then means is said here, in ordinary
   definitions, and so are the operations a contract builds from accesses and
   where an element of a vector lies. `FieldProof` has what a write leaves. -/
import Tarn.Tx.Typed
import Tarn.Tx.Signed

namespace Tarn.Tx
open Surface

/-- Where a struct of `struct!` starts in storage. `S` names the struct, so
    that a handle of one is no handle of another, and no slot is one. -/
structure At (S : Type) where
  base : Nat

/-- `size` bytes of the storage word `slot`, from byte `offset` on, counted
    from the low end. A field that is not `shared` has the slot for itself and
    is written as a whole word. The code shifts by `shift` bits and masks with
    `mask` and `keep`: they are numbers here, and `numbers` says which. -/
structure Cell where
  slot : Nat
  offset : Nat
  size : Nat
  shared : Bool
  shift : Nat
  mask : Nat
  keep : Nat
  numbers : offset + size ≤ 32 ∧ (shared = true ∨ offset = 0) ∧
    shift = 8*offset ∧ mask = 2^(8*size)-1 ∧ keep = W-1-mask*2^shift

namespace Cell

/-- The storage word of a shared cell keeps its other bits. -/
def write : Cell → Nat → Tx Unit
  | ⟨slot,_,_,true,shift,_,keep,_⟩, v =>
    Tx.readSlot slot >>= fun old => sstore slot (withField shift keep old.val v)
  | ⟨slot,_,_,false,_,_,_,_⟩, v => sstore slot v

/-- Only 1 is true. Inherited dirty slots may differ from Solidity's nonzero
    test, so validate inherited storage separately. -/
def flag : Cell → U256 → Bool
  | ⟨_,_,_,true,shift,mask,_,_⟩, w => decide (wand (wshr shift w.val) mask = 1)
  | ⟨_,_,_,false,_,_,_,_⟩, w => decide (w.val = 1)

def address : Cell → U256 → Address
  | ⟨_,_,_,true,shift,_,_,_⟩, w => Address.ofWord (wshr shift w.val)
  | ⟨_,_,_,false,_,_,_,_⟩, w => Address.ofWord w.val

end Cell

/-- How a type is kept: its value in the storage word that has the cell, and
    what stores one. -/
structure Codec (α : Type) where
  load : Cell → U256 → α
  store : Cell → α → Tx Unit

namespace Codec

def uint256 : Codec U256 := ⟨fun _ w => w,fun c x => c.write x.val⟩
def bytes32 : Codec Bytes32 := ⟨fun _ w => ⟨w.val,w.bound⟩,fun c x => c.write x.val⟩
def int256 : Codec I256 := ⟨fun _ w => ⟨w.val,w.bound⟩,fun c x => c.write x.val⟩
def bool : Codec Bool := ⟨Cell.flag,fun c x => c.write (boolWord x)⟩
def address : Codec Address := ⟨Cell.address,fun c x => c.write x.val⟩

/-- A narrow number without a sign. One that does not fit reverts with empty
    data. -/
def uint : Codec U256 :=
  ⟨fun c w => U256.field c.shift c.mask w,fun c x => Core.req (decide (x.val ≤ c.mask)) [] >>= fun _ => c.write x.val⟩

/-- A narrow number with a sign has a type of its width, and its low bits are
    stored. -/
def int (bits : Nat) : Codec (IntN bits) :=
  ⟨fun c w => IntN.field bits c.shift w,fun c x => c.write (wand x.val c.mask)⟩

end Codec

/-- A field of type `α`: what `storage!` and `struct!` define. A field of a
    mapping's value has the hashed slot in its cell. -/
structure Field (α : Type) where
  cell : Cell
  codec : Codec α

namespace Field
variable {α : Type}

/-- The value of the field in a state, for a Spec. -/
def value (f : Field α) (s : Own) : α := f.codec.load f.cell ⟨s.slot f.cell.slot % W,Kernel.mod_W_lt _⟩

def get (f : Field α) : View α := View.readSlot f.cell.slot >>= fun w => pure (f.codec.load f.cell w)

def set (f : Field α) (x : α) : Tx Unit := f.codec.store f.cell x

/-- Reads the field, asks `g` for its next value and writes that. -/
def update (f : Field α) (g : α → Tx α) : Tx Unit := f.get.toTx >>= fun x => g x >>= fun y => f.set y

/-- Adds `n`. A sum that does not fit reverts: with Panic(0x11) past 256 bits,
    and with empty data past the width of a narrower field. -/
def add (f : Field U256) (n : U256) : Tx Unit := f.update fun x => Checked.add x n

/-- Subtracts `n`, and reverts with Panic(0x11) where the field has less. -/
def sub (f : Field U256) (n : U256) : Tx Unit := f.update fun x => Checked.sub x n

end Field

/-- `len` elements one after another in storage, each of `stride` slots, the
    first at slot `base`. The last one ends before slot 2^256. -/
structure StorageVector where
  base : Nat
  len : Nat
  stride : Nat
  fits : 0 < stride ∧ base + len*stride ≤ W

namespace StorageVector
variable {α : Type}

/-- Where element `i` starts: slot `base + i*stride`, which by `fits` is below
    2^256. An index past the end reverts with Solidity's Panic(0x32), before
    the slot of any element is read or written. -/
def slot (v : StorageVector) (i : U256) : View Nat :=
  if i.val < v.len then pure (wadd v.base (wmul i.val v.stride)) else throw (callData 0x4e487b71 [0x32])

/-- Reads a field of element `i`. `f` has the field for the slot where an
    element starts: the element itself, or one member of a struct. -/
def get (v : StorageVector) (f : Nat → Field α) (i : U256) : View α := v.slot i >>= fun q => (f q).get

/-- Writes `x` to that field and leaves what shares its slot. -/
def set (v : StorageVector) (f : Nat → Field α) (i : U256) (x : α) : Tx Unit := (v.slot i).toTx >>= fun q => (f q).set x

end StorageVector
end Tarn.Tx
