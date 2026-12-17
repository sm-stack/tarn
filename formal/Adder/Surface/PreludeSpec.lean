/- Runtime definitions used by contract entries. The syntax and entry
   generator live in Adder.Prelude. May comes from Adder.Plain. -/
import Adder.Surface.View
import Adder.Surface.For

def Adder.prefixBytes (xs : Array Nat) (byteLen : Nat) : List Nat :=
  (xs.toList.flatMap Adder.wordBytes).take byteLen

namespace Adder.ABI

-- The source sees a genuine Lean array. Reduce its observations to
-- calldata loads by equality, without allocating a heap on chain.
def tabulate {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  (List.ofFn fun i : Fin n => f i).toArray

end Adder.ABI

namespace Adder.Read

/-- Select the same big-endian byte slice from each packed word. -/
def packedPartsOf {α : Type} (xs : Array α) (word : α → Nat) (off width : Nat) :=
  xs.toList.map fun x => (word x, off, width)

def packedParts (xs : Array Nat) (off width : Nat) :=
  packedPartsOf xs id off width

/-- Generate a buffer in index order. Reducing the list spine avoids
    repeated reduction of a growing array in the kernel. -/
def tabulate {α : Type} (f : Nat → α) (i : Nat) : Nat → List α
  | 0 => []
  | n+1 => f i :: tabulate f (i+1) n

end Adder.Read

def Adder.errorPayload (code : Nat) (args : List Nat) :=
  Adder.selectorBytes code ++ args.flatMap Adder.wordBytes

def Adder.Call.byteAt (cd : Adder.Call) (o : Nat) := Adder.wbyte 0 (cd o)

namespace Adder.Prelude

export Adder (Call May Outcome wclz)

/-- ABI argument i after the four-byte selector, zero padded like CALLDATALOAD. -/
@[pure] def argWord (cd : Call) (i : Nat) := cd (wadd 4 (wmul 32 i))
def arg0 (cd : Call) := cd 4
def arg1 (cd : Call) := cd 36

def selector (cd : Call) := wshr 224 (cd 0)

/-- A word flag for a nonpayable call with at least n static argument words. -/
def matchSelector (cd : Call) (sig n : Nat) :=
  wand (weq (selector cd) sig)
    (wand (wiszero (callValue cd)) (wiszero (wlt (dataSize cd) (4 + 32 * n))))

/-- Require a nonzero word in a pure Outcome. -/
def ensure (flag : Nat) (rest : Outcome) := Outcome.require flag [] rest

/-- Revert payload of a Solidity custom error without arguments. -/
def customError (code : Nat) := Adder.selectorBytes code

structure BytesSlice where
  off : Nat
  len : Nat

structure ArraySlice where
  off : Nat
  len : Nat

def keccakSlice (cd : Call) (s : BytesSlice) := Adder.keccakBytes cd (Adder.dataBytes cd s.off s.len)

-- Check head and tail independently of any wrapped address. The head
-- must contain the slot, and the aligned offset must point past that slot
-- with a full length word remaining. Only a valid offset can reach success.
private def abiTail (cd : Call) (slot : Nat) (capacity : Nat → Nat) : May (Nat × Nat) :=
  let size := dataSize cd
  let rel := argWord cd slot
  let head := wand (wiszero (wlt size 36)) (wlt slot (wdiv (wsub size 4) 32))
  let aligned := wand (wiszero (wmod rel 32)) (wlt slot (wdiv rel 32))
  let valid := wand (wand head aligned) (wiszero (wlt (wsub size 36) rel))
  let start := wadd rel 36
  let len := cd (wadd rel 4)
  -- Count complete words of room. Never multiply an untrusted count.
  let room := capacity (wdiv (wsub size start) 32)
  let fits := wand valid (wiszero (wlt room len))
  if fits = 0 then throw []
  -- Branchless layouts can execute an unselected route's hash too.
  -- Mask invalid lengths even on paths that skip the requirement.
  else .ok (start, wmul len fits)

/-- Absolute byte offset and length. Require the entire padded tail. -/
def abiBytes (cd : Call) (slot : Nat) : May (Nat × Nat) := abiTail cd slot (fun n => wmul n 32)

/-- Absolute byte offset and number of complete elements. -/
def abiUintArray (cd : Call) (slot : Nat) : May (Nat × Nat) := abiTail cd slot (fun n => n)

def abiBytes32Array := abiUintArray

-- Validate the parent head before accepting a relative pointer. The
-- subtraction bounds the addition even for a malicious 256-bit offset.
private def withAbiPointer (cd : Call) (base slot width : Nat) (k : Nat → May α) : May α :=
  let size := dataSize cd
  let rel := cd (wadd base (wmul slot 32))
  let room := wsub size base
  let head := wand (wiszero (wlt size base)) (wlt slot width)
  let aligned := wand (wiszero (wmod rel 32)) (wiszero (wlt (wdiv rel 32) width))
  let valid := wand (wand head aligned) (wiszero (wlt room rel))
  if valid = 0 then .error [] else
  -- An unselected branch may still compute a hash. At the end of the
  -- input there is no length word, so the tail check masks its length.
  k (choose valid (wadd base rel) size)

def abiPointer (cd : Call) (base slot width : Nat) : May Nat :=
  withAbiPointer cd base slot width Except.ok

def abiTailAt (cd : Call) (base slot : Nat) (capacity : Nat → Nat)
    (width : Nat := wadd slot 1) : May (Nat × Nat) :=
  withAbiPointer cd base slot width fun ptr =>
  let size := dataSize cd
  let start := wadd ptr 32
  let len := cd ptr
  let fits := wand (wiszero (wlt (wsub size ptr) 32))
    (wiszero (wlt (capacity (wdiv (wsub size start) 32)) len))
  if fits = 0 then .error [] else .ok (start, wmul len fits)

def checkedSlice (n bound : Nat) (ws : List Nat) : May (List Nat) := do
  if wlt n bound = 0 then throw []
  return ws

def checkedPair (a boundA b boundB : Nat) (ws : List Nat) : May (List Nat) := do
  if wlt a boundA = 0 then throw []
  checkedSlice b boundB ws

def checkedBool (x : Nat) : May Nat := do
  if wlt x 2 = 0 then throw []
  return x

def checkedWord (x bound : Nat) : May Nat :=
  if wlt x bound = 0 then .error [] else .ok x

-- Bias the signed interval across zero into [0, 2^bits) modulo W.
-- Keep the constant on the left. Nat.add recurses on its right argument,
-- so reduction on a symbolic word stops before unfolding a huge literal.
def signedFits (w bits : Nat) : Nat :=
  wlt (wadd (1 <<< (bits - 1)) w) (1 <<< bits)

def checkedSigned (w bits : Nat) : May Nat :=
  if bits = 256 then .ok w
  else if signedFits w bits = 0 then throw []
  else .ok w

def checkedSignedElements (cd : Call) (start n bits : Nat) : May Nat := do
  let count := n
  let valid ← Core.rangeMay count 1 fun r valid =>
    pure (.yield (wand valid (signedFits (cd (wadd start (wmul (count - min r count) 32))) bits)))
  if valid = 0 then throw []
  return n

def checkedAddress (x : Nat) : May Nat := checkedWord x (1 <<< 160)

-- Check the entire tail before exposing the immutable array, even when
-- the handler observes only its length or a single element.
def checkedElements (cd : Call) (start n bound : Nat) : May Nat := do
  let count := n
  let valid ← Core.rangeMay count 1 fun r valid =>
    pure (.yield (wand valid (wlt (cd (wadd start (wmul (count - min r count) 32))) bound)))
  if valid = 0 then throw []
  return n

/-- Unchecked word access. The caller supplies an index below the slice
    length. Like CALLDATALOAD, the offset is absolute after adding the base. -/
def ArraySlice.get (xs : ArraySlice) (cd : Call) (i : Nat) :=
  cd (wadd xs.off (wmul 32 i))

/-- Carry the next address, so there is no index multiplication per turn. -/
def ArraySlice.foldl (xs : ArraySlice) (cd : Call) (init : Nat)
    (step : Nat → Nat → Nat) : Nat :=
  (iterate xs.len (init, xs.off) fun _ ((acc, pos) : Nat × Nat) =>
    (step acc (cd pos), wadd pos 32)).1

/-- Predicates return word flags. Any nonzero word counts as true. -/
def ArraySlice.all (xs : ArraySlice) (cd : Call) (p : Nat → Nat) :=
  xs.foldl cd 1 fun acc x => wand acc (wiszero (wiszero (p x)))

def ArraySlice.any (xs : ArraySlice) (cd : Call) (p : Nat → Nat) :=
  xs.foldl cd 0 fun acc x => wor acc (wiszero (wiszero (p x)))

def BytesSlice.keccak (bs : BytesSlice) (cd : Call) := keccakSlice cd bs

/-- Unchecked byte offset, including for word reads. A partial final word
    may include adjacent calldata. -/
def BytesSlice.wordAt (bs : BytesSlice) (cd : Call) (i : Nat) := cd (wadd bs.off i)
def BytesSlice.byteAt (bs : BytesSlice) (cd : Call) (i : Nat) := wbyte 0 (bs.wordAt cd i)

inductive Lane where
  | u64 | u32 | u16

attribute [adder_leaf] Lane.u64

def Lane.bits : Lane → Nat
  | .u64 => 64
  | .u32 => 32
  | .u16 => 16

@[adder_leaf] def Lane.count (w : Lane) := wdiv 256 w.bits
@[adder_leaf] def Lane.shift (w : Lane) (j : Nat) := wmul (wmod j w.count) w.bits

/-- Unchecked packed calldata, starting at a word index. Within each word
    the first lane occupies the least significant bits. -/
structure PackedSlice where
  width : Lane
  start : Nat

@[adder_leaf] def PackedSlice.get (xs : PackedSlice) (cd : Call) (j : Nat) :=
  let w := xs.width
  let x := cd (wadd (wmul 32 xs.start) (wmul 32 (wdiv j w.count)))
  wand (wshr (w.shift j) x) (wsub (2 ^ w.bits) 1)

def Fp.add (p a b : Nat) := waddmod a b p
def Fp.mul (p a b : Nat) := wmulmod a b p

/-- BabyScalar semantics: multiply and add as wrapping words, then reduce.
    For field arithmetic with wider intermediates use add and mul separately. -/
-- Keep argument order visible to the reader when lowering packed reads.
@[adder_leaf] def Fp.madd (p a s b : Nat) := wmod (wadd (wmul a s) b) p

end Adder.Prelude

/-- Number of leading zero bits in a 256-bit word, including 256 for zero. -/
def Adder.U256.clz (x : Adder.U256) : Adder.U256 :=
  ⟨Adder.wclz x.val, by
    have h : Adder.wclz x.val ≤ 256 := by
      unfold Adder.wclz Adder.clzW
      dsimp only
      split <;> omega
    exact Nat.lt_of_le_of_lt h (by decide)⟩

/-- EVM exponentiation, wrapping modulo 2^256. -/
@[adder_leaf] def Adder.U256.wexp (base exponent : Adder.U256) : Adder.U256 :=
  ⟨Adder.wexp base.val exponent.val, Nat.mod_lt _ (by decide)⟩

def Adder.U256.mulmod (a b m : Adder.U256) : Adder.U256 :=
  ⟨Adder.wmulmod a.val b.val m.val, by
    unfold Adder.wmulmod
    split
    · decide
    · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) m.bound⟩

def Adder.Word256.bitNot {d} (x : Adder.Word256 d) : Adder.Word256 d := ~~~x

namespace Adder.Surface
export Adder.U256 (clz)
export Adder (ChainCtx CallCtx hashTwo May U256 I256 I128 IntN Bytes32 Address CallArray)
namespace U256
export Adder.U256 (max wexp)
end U256

structure BytesSlice where
  off : Nat
  len : Nat

abbrev BytesArray := CallArray BytesSlice

def wordAt [CallCtx] (pos : Nat) : U256 := Word256.read currentCall pos
/-- Word operations for packed lanes and array indices in the WordOps scope. -/
@[pure] def loadWord [CallCtx] (pos : Nat) : Nat := currentCall pos
def calldataLength [CallCtx] : Nat := dataSize currentCall
class MulMod (α : Type) where
  mulmod : α → α → α → α

instance : MulMod Nat := ⟨wmulmod⟩
instance : MulMod U256 := ⟨U256.mulmod⟩
export MulMod (mulmod)
export Adder.Word256 (bitNot)
def leadingZeros (x : Nat) := wclz x

@[adder_leaf] def keccakNat [ChainCtx] (words : List Nat) : Nat := Adder.keccak oracleCall words

/-- Hash big-endian (word, byte offset, byte count) slices in order. -/
@[adder_leaf] def keccakPacked [ChainCtx] (parts : List (Nat × Nat × Nat)) : Nat :=
  keccakOf oracleCall parts

/-- Follow the header with the same slice of every word in a fixed buffer. -/
def keccakPrefixArray [ChainCtx] (header : List (Nat × Nat × Nat))
    (xs : Array Nat) (offset width : Nat) : Nat :=
  keccakPacked (header ++ Read.packedParts xs offset width)

/-- Hash a header and a fixed number of lanes starting at a word index.
    Like an ordinary array read, a missing lane contributes a zero word. -/
def keccakPrefixRange [ChainCtx] (header : List (Nat × Nat × Nat))
    (xs : Array Nat) (start count offset width : Nat) : Nat :=
  keccakPrefixArray header (Read.tabulate (fun i => xs[wadd start i]!) 0 count).toArray offset width

/-- Hash a full word and a variable-length, zero-padded calldata slice. -/
def keccakPrefixSlice [CallCtx] (word : Nat) (s : BytesSlice) : Nat :=
  Adder.keccakBytes currentCall (wordBytes word ++ dataBytes currentCall s.off s.len)

/-- Read a big-endian scalar of up to 32 bytes, right-aligned and zero
    padded. The caller validates the width and the enclosing slice. -/
def readScalar [CallCtx] (start size : Nat) : Bytes32 :=
  let shift : Bytes32 := ⟨wsub 256 (wmul 8 size), Nat.mod_lt _ (by decide)⟩
  Word256.read currentCall start >>> shift

def byteAt [CallCtx] (pos : Nat) : U256 :=
  ⟨wbyte 0 (currentCall pos), by simp [wbyte]; exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide)⟩
def calldataSize [CallCtx] : U256 := ⟨dataSize currentCall, Nat.mod_lt _ (by decide)⟩
def callValue [CallCtx] : U256 := ⟨Adder.callValue currentCall, Nat.mod_lt _ (by decide)⟩
def keccakBytes [CallCtx] (off len : Nat) : Bytes32 :=
  ⟨Adder.keccakBytes currentCall (dataBytes currentCall off len), Nat.mod_lt _ (by decide)⟩
def keccakWords [ChainCtx] (xs : List U256) : Bytes32 :=
  ⟨Adder.keccakOf oracleCall (xs.map fun x => (x.val, 0, 32)), Nat.mod_lt _ (by decide)⟩
def keccakWord [ChainCtx] (x : U256) : Bytes32 :=
  ⟨Adder.keccak oracleCall [x.val], Nat.mod_lt _ (by decide)⟩
def BytesSlice.wordAt [CallCtx] (s : BytesSlice) (i : Nat) := Surface.wordAt (wadd s.off i)
def BytesSlice.byteAt [CallCtx] (s : BytesSlice) (i : Nat) := Surface.byteAt (wadd s.off i)
def BytesSlice.keccak [CallCtx] (s : BytesSlice) := keccakBytes s.off s.len
def BytesSlice.slice [CallCtx] (s : BytesSlice) (i n : Nat) : May BytesSlice := do
  if i > s.len then throw []
  if n > wsub s.len i then throw []
  return ⟨wadd s.off i,n⟩

instance : CallArray.Reader BytesSlice (May BytesSlice) where
  read ctx xs i := do
    let p ← Prelude.abiTailAt ctx.cd xs.off i (fun n => wmul n 32) xs.len
    return ⟨p.1,p.2⟩

instance {d : Domain} : CallArray.Reader (CallArray (Word256 d)) (May (CallArray (Word256 d))) where
  read ctx xs i := do
    let p ← Prelude.abiTailAt ctx.cd xs.off i (fun n => n) xs.len
    return ⟨p.1,p.2⟩

end Adder.Surface

namespace Adder.Prelude.BytesSlice

/-- Typed digest using the dispatcher's instance. -/
def hash [CallCtx] (bs : BytesSlice) : Bytes32 :=
  ⟨bs.keccak currentCall, Nat.mod_lt _ (by decide)⟩

def readByte [CallCtx] (bs : BytesSlice) (i : Nat) := bs.byteAt currentCall i

end Adder.Prelude.BytesSlice

namespace Adder.Surface
export Adder (Call)

/-- A fixed-width slice of a big-endian word. The offset defaults to
    zero. A low counter byte can be packed directly at offset 31. -/
structure BytesN (n : Nat) (offset : Nat := 0) where
  word : Nat
  deriving Inhabited

@[pure] abbrev Bytes18 := BytesN 18
abbrev Bytes8 := BytesN 8
abbrev Bytes7 := BytesN 7
abbrev Bytes4 := BytesN 4
abbrev UInt8 := BytesN 1 31

@[pure] def Bytes8.zero : Bytes8 := ⟨0⟩
def Bytes8.ofU32 (x : Nat) : Bytes8 := ⟨wshl 192 x⟩
def Bytes8.tree (level index : Nat) : Bytes8 :=
  ⟨wor (wshl 224 level) (wshl (wsub 192 level) index)⟩
@[pure] def Bytes7.ofU32 (x : Nat) : Bytes7 := ⟨wshl 224 x⟩
def Bytes4.toNat (x : Bytes4) := wshr 224 x.word
@[pure] def Bytes18.padded (x : Bytes18) := wshl 112 (wshr 112 x.word)
def nibbleAt (x i : Nat) := wand (wshr (wsub 252 (wmul 4 i)) x) 15

def UInt8.ofNat (x : Nat) : UInt8 := ⟨x⟩
@[pure] def Bytes8.counter (x : Nat) : BytesN 8 24 := ⟨x⟩

/-- Each component contributes big-endian (word, offset, width) cuts. -/
class KeccakPart (α : Type) where
  parts : α → List (Nat × Nat × Nat)

open KeccakPart in
instance [KeccakPart α] [KeccakPart β] : KeccakPart (α × β) :=
  ⟨fun p => parts p.1 ++ parts p.2⟩
instance : KeccakPart Nat := ⟨fun x => [(x,0,32)]⟩
instance : KeccakPart (Word256 d) := ⟨fun x => [(x.val,0,32)]⟩
instance : KeccakPart Address := ⟨fun x => [(x.val,12,20)]⟩
instance : KeccakPart (BytesN n off) := ⟨fun x => [(x.word,off,n)]⟩
instance : KeccakPart _root_.UInt8 := ⟨fun x => [(x.toNat,31,1)]⟩
instance : KeccakPart (Array (BytesN n off)) :=
  ⟨fun xs => Read.packedPartsOf xs BytesN.word off n⟩

@[pure] def digest [KeccakPart α] (cd : Call) (x : α) := keccakOf cd (KeccakPart.parts x)

def keccak [KeccakPart α] (x : α) : View Bytes32 :=
  fun cd => pure ⟨digest cd x, Nat.mod_lt _ (by decide)⟩

def foldRange (lo hi : Nat) (init : α) (step : Nat → α → α) : α :=
  forIn (m := Id) [lo:hi] init fun i a => ForInStep.yield (step i a)

def mapRange (n : Nat) (f : Nat → α) : Array α :=
  (Read.tabulate f 0 n).toArray

namespace View
/-- Give pure helpers in a View the same calldata as its monadic reads. -/
def withCall (body : [CallCtx] → View α) : View α := fun cd => @body ⟨cd⟩ cd
def withChain (f : [ChainCtx] → α) : View α := fun cd => pure (@f ⟨cd.chain⟩)
def context : View Call := fun cd => pure cd
def fail {α : Type} (data : List Nat := []) : View α := throw data
def loadWord (pos : Nat) : View Nat := fun cd => pure (cd pos)
def wordAt (pos : Nat) : View U256 := fun cd => pure (Word256.read cd pos)
def byteAt (pos : Nat) : View Nat := fun cd => pure (cd.byteAt pos)
def callValue : View U256 := fun cd => pure (@Surface.callValue ⟨cd⟩)
def calldataLength : View Nat := fun cd => pure (dataSize cd)
def readScalar (start size : Nat) : View Bytes32 :=
  fun cd => pure (@Surface.readScalar ⟨cd⟩ start size)
def keccakBytes (off len : Nat) : View Bytes32 :=
  fun cd => pure (@Surface.keccakBytes ⟨cd⟩ off len)
def keccakWord (x : U256) := keccak x
def keccakWords (xs : List U256) : View Bytes32 := fun cd => pure (@Surface.keccakWords ⟨cd.chain⟩ xs)
def keccakNat (words : List Nat) : View Nat := fun cd => pure (Adder.keccak cd words)
def keccakArray (xs : Array Nat) (start count width : Nat) : View Nat :=
  fun cd => pure (Adder.keccakBytes cd (arrBytes xs start count width))
def keccakPacked (parts : List (Nat × Nat × Nat)) : View Nat :=
  fun cd => pure (keccakOf cd parts)
def keccakPrefixArray (header : List (Nat × Nat × Nat)) (xs : Array Nat) (off width : Nat) : View Nat :=
  fun cd => pure (@Surface.keccakPrefixArray ⟨cd.chain⟩ header xs off width)
def keccakPrefixRange (header : List (Nat × Nat × Nat)) (xs : Array Nat) (start count off width : Nat) : View Nat :=
  fun cd => pure (@Surface.keccakPrefixRange ⟨cd.chain⟩ header xs start count off width)
def keccakPrefixSlice (word : Nat) (s : BytesSlice) : View Nat :=
  fun cd => pure (@Surface.keccakPrefixSlice ⟨cd⟩ word s)

def foldRange (lo hi : Nat) (init : α) (step : Nat → α → View α) : View α :=
  fun cd =>
    let count := hi - lo
    Core.rangeMay count init fun r a => do return .yield (← step (hi - min r count) a cd)

def mapRange [Inhabited α] (n : Nat) (f : Nat → View α) : View (Array α) :=
  foldRange 0 n (Array.replicate n default) fun i xs => do return xs.set! i (← f i)

end View

def BytesSlice.readBytes18 (s : BytesSlice) (i : Nat) : View Bytes18 := do
  return ⟨← View.loadWord (wadd s.off i)⟩
def BytesSlice.readBytes4 (s : BytesSlice) (i : Nat) : View Bytes4 := do
  return ⟨← View.loadWord (wadd s.off i)⟩
def readU32 (pos : Nat) : View Nat := fun cd => pure (wshr 224 (cd pos))
def readU16 (pos : Nat) : View Nat := fun cd => pure (wshr 240 (cd pos))

end Adder.Surface

@[pure] def Adder.Bytes32.high18 (x : Adder.Bytes32) : Adder.Surface.Bytes18 := ⟨x.val⟩

-- When writing View algorithms on packed Nat lanes and array indices,
-- use word semantics. U256 and other types keep their own instances.
namespace Adder.Surface.View
scoped instance (priority := high) : Add Nat := ⟨wadd⟩
scoped instance (priority := high) : Sub Nat := ⟨wsub⟩
scoped instance (priority := high) : Mul Nat := ⟨wmul⟩
scoped instance (priority := high) : Div Nat := ⟨wdiv⟩
scoped instance (priority := high) : Mod Nat := ⟨wmod⟩
scoped instance (priority := high) : AndOp Nat := ⟨wand⟩
scoped instance (priority := high) : OrOp Nat := ⟨wor⟩
scoped instance (priority := high) : XorOp Nat := ⟨wxor⟩
scoped instance (priority := high) : ShiftLeft Nat := ⟨fun x i => wshl i x⟩
scoped instance (priority := high) : ShiftRight Nat := ⟨fun x i => wshr i x⟩
end Adder.Surface.View

namespace Adder.Surface
def bytes32At (pos : Nat) : View Bytes32 := fun cd => pure (Word256.read cd pos)
@[pure] def lane16 (x : Bytes32) (i : Nat) := wand (wshr (wsub 240 (wmul 16 i)) x.val) 65535
@[pure] def keyNibble (x : Bytes32) (i : Nat) := wshr 252 (wshl (wmul i 4) x.val)
@[pure] def pathBits (x : Bytes32) (depth shift : Nat) := wshl shift (wshr shift (wshl (wmul 4 depth) x.val))
end Adder.Surface

namespace Adder.Surface
@[pure] def high18 (x : Nat) : Bytes18 := ⟨x⟩
@[pure] def high4 (x : Nat) : Bytes4 := ⟨x⟩
end Adder.Surface
