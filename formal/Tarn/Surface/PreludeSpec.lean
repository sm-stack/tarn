/- Runtime definitions used by contract entries. The syntax and entry
   generator live in Tarn.Prelude. May comes from Tarn.Plain. -/
import Tarn.Surface.Pure
import Tarn.Surface.For

def Tarn.prefixBytes (xs : Array Nat) (byteLen : Nat) : List Nat :=
  (xs.toList.flatMap Tarn.wordBytes).take byteLen

namespace Tarn.ABI

-- The source sees a genuine Lean array. Reduce its observations to
-- calldata loads by equality, without allocating a heap on chain.
def tabulate {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  (List.ofFn fun i : Fin n => f i).toArray

end Tarn.ABI

namespace Tarn.Read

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

end Tarn.Read

def Tarn.errorPayload (code : Nat) (args : List Nat) :=
  Tarn.selectorBytes code ++ args.flatMap Tarn.wordBytes

def Tarn.Call.byteAt (cd : Tarn.Call) (o : Nat) := Tarn.wbyte 0 (cd o)

namespace Tarn.Prelude

export Tarn (Call May Outcome wclz)

/-- ABI bytes are a calldata offset and a length in bytes. -/
abbrev CallBytes := CallArray (Tarn.Fp 256)

/-- ABI argument i after the four-byte selector, zero padded like CALLDATALOAD. -/
def argWord (cd : Call) (i : Nat) := cd (wadd 4 (wmul 32 i))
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
def customError (code : Nat) := Tarn.selectorBytes code

structure ArraySlice where
  off : Nat
  len : Nat

def keccakSlice (cd : Call) (s : (CallArray (Tarn.Fp 256))) := Tarn.keccakBytes cd (Tarn.dataBytes cd s.off s.len)

-- Check head and tail independently of any wrapped address. The head
-- must contain the slot, and the aligned offset must point past that slot
-- with a full length word remaining. Only a valid offset can reach success.
def abiTail (cd : Call) (slot : Nat) (capacity : Nat → Nat) : May (Nat × Nat) :=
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
def withAbiPointer (cd : Call) (base slot width : Nat) (k : Nat → May α) : May α :=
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

def _root_.Tarn.CallArray.keccakAt (bs : (CallArray (Tarn.Fp 256))) (cd : Call) := keccakSlice cd bs

/-- Unchecked byte offset, including for word reads. A partial final word
    may include adjacent calldata. -/
def _root_.Tarn.CallArray.loadAt (bs : (CallArray (Tarn.Fp 256))) (cd : Call) (i : Nat) := cd (wadd bs.off i)
def _root_.Tarn.CallArray.octetAt (bs : (CallArray (Tarn.Fp 256))) (cd : Call) (i : Nat) := wbyte 0 (bs.loadAt cd i)

inductive Lane where
  | u64 | u32 | u16

attribute [tarn_leaf] Lane.u64

def Lane.bits : Lane → Nat
  | .u64 => 64
  | .u32 => 32
  | .u16 => 16

@[tarn_leaf] def Lane.count (w : Lane) := wdiv 256 w.bits
@[tarn_leaf] def Lane.shift (w : Lane) (j : Nat) := wmul (wmod j w.count) w.bits

/-- Unchecked packed calldata, starting at a word index. Within each word
    the first lane occupies the least significant bits. -/
structure PackedSlice where
  width : Lane
  start : Nat

@[tarn_leaf] def PackedSlice.get (xs : PackedSlice) (cd : Call) (j : Nat) :=
  let w := xs.width
  let x := cd (wadd (wmul 32 xs.start) (wmul 32 (wdiv j w.count)))
  wand (wshr (w.shift j) x) (wsub (2 ^ w.bits) 1)

def Fp.add (p a b : Nat) := waddmod a b p
def Fp.mul (p a b : Nat) := wmulmod a b p

/-- BabyScalar semantics: multiply and add as wrapping words, then reduce.
    For field arithmetic with wider intermediates use add and mul separately. -/
-- Keep argument order visible to the reader when lowering packed reads.
@[tarn_leaf] def Fp.madd (p a s b : Nat) := wmod (wadd (wmul a s) b) p

end Tarn.Prelude

/-- Number of leading zero bits in a 256-bit word, including 256 for zero. -/
def Tarn.U256.clz (x : Tarn.U256) : Tarn.U256 :=
  ⟨Tarn.wclz x.val, by
    have h : Tarn.wclz x.val ≤ 256 := by
      unfold Tarn.wclz Tarn.clzW
      dsimp only
      split <;> omega
    exact Nat.lt_of_le_of_lt h (by decide)⟩

/-- EVM exponentiation, wrapping modulo 2^256. -/
@[tarn_leaf] def Tarn.U256.wexp (base exponent : Tarn.U256) : Tarn.U256 :=
  ⟨Tarn.wexp base.val exponent.val, Nat.mod_lt _ (by decide)⟩

def Tarn.U256.mulmod (a b m : Tarn.U256) : Tarn.U256 :=
  ⟨Tarn.wmulmod a.val b.val m.val, by
    unfold Tarn.wmulmod
    split
    · decide
    · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) m.bound⟩

def Tarn.Word256.bitNot {d} (x : Tarn.Word256 d) : Tarn.Word256 d := ~~~x

namespace Tarn.Surface
export Tarn.Prelude (CallBytes)
export Tarn.U256 (clz)
export Tarn (ChainCtx CallCtx hashTwo May U256 I256 I128 IntN Bytes32 Address CallArray)
namespace U256
export Tarn.U256 (max wexp)
end U256

abbrev BytesArray := CallArray (CallArray (Tarn.Fp 256))

def wordAt [CallCtx] (pos : Nat) : U256 := Word256.read currentCall pos
/-- Word operations for packed lanes and array indices in the WordOps scope. -/
def loadWord [CallCtx] (pos : Nat) : Nat := currentCall pos
def calldataLength [CallCtx] : Nat := dataSize currentCall
class MulMod (α : Type) where
  mulmod : α → α → α → α

instance : MulMod Nat := ⟨wmulmod⟩
instance : MulMod U256 := ⟨U256.mulmod⟩
export MulMod (mulmod)
export Tarn.Word256 (bitNot)
def leadingZeros (x : Nat) := wclz x

@[tarn_leaf] def keccakNat [ChainCtx] (words : List Nat) : Nat := Tarn.keccak oracleCall words

/-- Hash big-endian (word, byte offset, byte count) slices in order. -/
@[tarn_leaf] def keccakPacked [ChainCtx] (parts : List (Nat × Nat × Nat)) : Nat :=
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
def keccakPrefixSlice [CallCtx] (word : Nat) (s : (CallArray (Tarn.Fp 256))) : Nat :=
  Tarn.keccakBytes currentCall (wordBytes word ++ dataBytes currentCall s.off s.len)

/-- Read a big-endian scalar of up to 32 bytes, right-aligned and zero
    padded. The caller validates the width and the enclosing slice. -/
def readScalar [CallCtx] (start size : Nat) : Bytes32 :=
  let shift : Bytes32 := ⟨wsub 256 (wmul 8 size), Nat.mod_lt _ (by decide)⟩
  Word256.read currentCall start >>> shift

def byteAt [CallCtx] (pos : Nat) : U256 :=
  ⟨wbyte 0 (currentCall pos), by simp [wbyte]; exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide)⟩
def calldataSize [CallCtx] : U256 := ⟨dataSize currentCall, Nat.mod_lt _ (by decide)⟩
def callValue [CallCtx] : U256 := ⟨Tarn.callValue currentCall, Nat.mod_lt _ (by decide)⟩
def keccakBytes [CallCtx] (off len : Nat) : Bytes32 :=
  ⟨Tarn.keccakBytes currentCall (dataBytes currentCall off len), Nat.mod_lt _ (by decide)⟩
def keccakWords [ChainCtx] (xs : List U256) : Bytes32 :=
  ⟨Tarn.keccakOf oracleCall (xs.map fun x => (x.val, 0, 32)), Nat.mod_lt _ (by decide)⟩
def keccakWord [ChainCtx] (x : U256) : Bytes32 :=
  ⟨Tarn.keccak oracleCall [x.val], Nat.mod_lt _ (by decide)⟩
def _root_.Tarn.CallArray.wordAtCtx [CallCtx] (s : (CallArray (Tarn.Fp 256))) (i : Nat) := Surface.wordAt (wadd s.off i)
def _root_.Tarn.CallArray.byteAt [CallCtx] (s : (CallArray (Tarn.Fp 256))) (i : Nat) := Surface.byteAt (wadd s.off i)
def _root_.Tarn.CallArray.keccak [CallCtx] (s : (CallArray (Tarn.Fp 256))) := keccakBytes s.off s.len
def _root_.Tarn.CallArray.sliceCtx [CallCtx] (s : (CallArray (Tarn.Fp 256))) (i n : Nat) : May (CallArray (Tarn.Fp 256)) := do
  if i > s.len then throw []
  if n > wsub s.len i then throw []
  return ⟨wadd s.off i,n⟩

instance : CallArray.Reader (CallArray (Tarn.Fp 256)) (May (CallArray (Tarn.Fp 256))) where
  read ctx xs i := do
    let p ← Prelude.abiTailAt ctx.cd xs.off i (fun n => wmul n 32) xs.len
    return ⟨p.1,p.2⟩

instance {d : Domain} : CallArray.Reader (CallArray (Word256 d)) (May (CallArray (Word256 d))) where
  read ctx xs i := do
    let p ← Prelude.abiTailAt ctx.cd xs.off i (fun n => n) xs.len
    return ⟨p.1,p.2⟩

end Tarn.Surface

namespace Tarn.CallArray

/-- Typed digest using the dispatcher's instance. -/
def hash [CallCtx] (bs : (CallArray (Tarn.Fp 256))) : Bytes32 :=
  ⟨bs.keccakAt currentCall, Nat.mod_lt _ (by decide)⟩

def readByte [CallCtx] (bs : (CallArray (Tarn.Fp 256))) (i : Nat) := bs.octetAt currentCall i

end Tarn.CallArray

namespace Tarn.Surface
export Tarn (Call)

/-- A fixed-width slice of a big-endian word. The offset defaults to
    zero. A low counter byte can be packed directly at offset 31. -/
structure BytesN (n : Nat) (offset : Nat := 0) where
  word : Nat
  deriving Inhabited

abbrev Bytes18 := BytesN 18
abbrev Bytes8 := BytesN 8
abbrev Bytes7 := BytesN 7
abbrev Bytes4 := BytesN 4
abbrev UInt8 := BytesN 1 31

def Bytes8.zero : Bytes8 := ⟨0⟩
def Bytes8.ofU32 (x : Nat) : Bytes8 := ⟨wshl 192 x⟩
def Bytes8.tree (level index : Nat) : Bytes8 :=
  ⟨wor (wshl 224 level) (wshl (wsub 192 level) index)⟩
def Bytes7.ofU32 (x : Nat) : Bytes7 := ⟨wshl 224 x⟩
def Bytes4.toNat (x : Bytes4) := wshr 224 x.word
def Bytes18.padded (x : Bytes18) := wshl 112 (wshr 112 x.word)
def nibbleAt (x i : Nat) := wand (wshr (wsub 252 (wmul 4 i)) x) 15

def UInt8.ofNat (x : Nat) : UInt8 := ⟨x⟩
def Bytes8.counter (x : Nat) : BytesN 8 24 := ⟨x⟩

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

def digest [KeccakPart α] (cd : Call) (x : α) := keccakOf cd (KeccakPart.parts x)

def keccak [KeccakPart α] (x : α) : Pure Bytes32 :=
  fun cd => pure ⟨digest cd x, Nat.mod_lt _ (by decide)⟩

def foldRange (lo hi : Nat) (init : α) (step : Nat → α → α) : α :=
  forIn (m := Id) [lo:hi] init fun i a => ForInStep.yield (step i a)

def mapRange (n : Nat) (f : Nat → α) : Array α :=
  (Read.tabulate f 0 n).toArray

namespace Pure
/-- Give pure helpers in a Pure the same calldata as its monadic reads. -/
def withCall (body : [CallCtx] → Pure α) : Pure α := fun cd => @body ⟨cd⟩ cd
def withChain (f : [ChainCtx] → α) : Pure α := fun cd => pure (@f ⟨cd.chain⟩)
def context : Pure Call := fun cd => pure cd
def fail {α : Type} (data : List Nat := []) : Pure α := throw data
def loadWord (pos : Nat) : Pure Nat := fun cd => pure (cd pos)
def wordAt (pos : Nat) : Pure U256 := fun cd => pure (Word256.read cd pos)
def byteAt (pos : Nat) : Pure Nat := fun cd => pure (cd.byteAt pos)
def callValue : Pure U256 := fun cd => pure (@Surface.callValue ⟨cd⟩)
def calldataLength : Pure Nat := fun cd => pure (dataSize cd)
def readScalar (start size : Nat) : Pure Bytes32 :=
  fun cd => pure (@Surface.readScalar ⟨cd⟩ start size)
def keccakBytes (off len : Nat) : Pure Bytes32 :=
  fun cd => pure (@Surface.keccakBytes ⟨cd⟩ off len)
def keccakWord (x : U256) := keccak x
def keccakWords (xs : List U256) : Pure Bytes32 := fun cd => pure (@Surface.keccakWords ⟨cd.chain⟩ xs)
def keccakNat (words : List Nat) : Pure Nat := fun cd => pure (Tarn.keccak cd words)
def keccakArray (xs : Array Nat) (start count width : Nat) : Pure Nat :=
  fun cd => pure (Tarn.keccakBytes cd (arrBytes xs start count width))
def keccakPacked (parts : List (Nat × Nat × Nat)) : Pure Nat :=
  fun cd => pure (keccakOf cd parts)
def keccakPrefixArray (header : List (Nat × Nat × Nat)) (xs : Array Nat) (off width : Nat) : Pure Nat :=
  fun cd => pure (@Surface.keccakPrefixArray ⟨cd.chain⟩ header xs off width)
def keccakPrefixRange (header : List (Nat × Nat × Nat)) (xs : Array Nat) (start count off width : Nat) : Pure Nat :=
  fun cd => pure (@Surface.keccakPrefixRange ⟨cd.chain⟩ header xs start count off width)
def keccakPrefixSlice (word : Nat) (s : (CallArray (Tarn.Fp 256))) : Pure Nat :=
  fun cd => pure (@Surface.keccakPrefixSlice ⟨cd⟩ word s)

def foldRange (lo hi : Nat) (init : α) (step : Nat → α → Pure α) : Pure α :=
  fun cd =>
    let count := hi - lo
    Core.rangeMay count init fun r a => do return .yield (← step (hi - min r count) a cd)

def mapRange [Inhabited α] (n : Nat) (f : Nat → Pure α) : Pure (Array α) :=
  foldRange 0 n (Array.replicate n default) fun i xs => do return xs.set! i (← f i)

end Pure

def _root_.Tarn.CallArray.readBytes18 (s : (CallArray (Tarn.Fp 256))) (i : Nat) : Pure Bytes18 := do
  return ⟨← Pure.loadWord (wadd s.off i)⟩
def _root_.Tarn.CallArray.readBytes4 (s : (CallArray (Tarn.Fp 256))) (i : Nat) : Pure Bytes4 := do
  return ⟨← Pure.loadWord (wadd s.off i)⟩
def readU32 (pos : Nat) : Pure Nat := fun cd => pure (wshr 224 (cd pos))
def readU16 (pos : Nat) : Pure Nat := fun cd => pure (wshr 240 (cd pos))

end Tarn.Surface

def Tarn.Bytes32.high18 (x : Tarn.Bytes32) : Tarn.Surface.Bytes18 := ⟨x.val⟩

-- When writing Pure algorithms on packed Nat lanes and array indices,
-- use word semantics. U256 and other types keep their own instances.
namespace Tarn.Surface.Pure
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
end Tarn.Surface.Pure

namespace Tarn.Surface
def bytes32At (pos : Nat) : Pure Bytes32 := fun cd => pure (Word256.read cd pos)
def lane16 (x : Bytes32) (i : Nat) := wand (wshr (wsub 240 (wmul 16 i)) x.val) 65535
def keyNibble (x : Bytes32) (i : Nat) := wshr 252 (wshl (wmul i 4) x.val)
def pathBits (x : Bytes32) (depth shift : Nat) := wshl shift (wshr shift (wshl (wmul 4 depth) x.val))
end Tarn.Surface

namespace Tarn.Surface
def high18 (x : Nat) : Bytes18 := ⟨x⟩
def high4 (x : Nat) : Bytes4 := ⟨x⟩
end Tarn.Surface
