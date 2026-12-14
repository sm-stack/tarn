import Adder.Prelude
open Adder.Surface
open scoped Adder.Surface.WordOps
open Adder (currentCall keccakOf)

namespace Broadcaster

error! InvalidRlp()
error! InvalidRoot()
error! WrongHeader()
error! InvalidProof()
error! WrongNode()
error! InvalidPath()
error! MissingAccount()
error! InvalidValue()

structure Frame where
  start : Nat
  stop : Nat
  deriving Inhabited

-- All positions are absolute. Reject nonminimal lengths and single-byte
-- strings that should have been encoded as their payload.
def decodeItem [CallCtx] (pos limit : Nat) : May Frame := do
  let tag := (byteAt pos).val
  let base := if tag < 192 then 128 else 192
  let short := tag - base
  let width := short - 55
  let next := pos + 1
  let longLen := currentCall next >>> (256 - 8 * width)
  let start := if tag < 128 then pos else if short < 56 then next else next + width
  let size := if tag < 128 then 1 else if short < 56 then short else longLen
  let first := (byteAt next).val
  let canonical := tag < 128 || (if short < 56 then tag != 129 || first >= 128
    else first != 0 && longLen >= 56)
  let stop := start + size
  require! pos < limit && stop <= limit && canonical, InvalidRlp
  return ⟨start, stop⟩

@[plain_fn] def item [CallCtx] (pos limit : Nat) := decodeItem pos limit

structure Scan where
  count : Nat
  selected : Nat

-- Branches contain sixteen references and an empty value. Accounts
-- contain two canonical scalars followed by two hashes.
@[plain_fn] def fields [CallCtx] (start limit index capacity : Nat) : May Scan := do
  let mut pos := start
  let mut count := 0
  let mut selected := start
  for _ in [0:capacity] do
    if pos == limit then break
    let frame ← decodeItem pos limit
    let tag := (byteAt pos).val
    let reference := tag == 128 || (count < 16 &&
      (tag == 160 || (tag >= 192 && frame.stop - pos < 32)))
    let scalar := tag < 192 && frame.stop - frame.start <= 32 &&
      (frame.start == frame.stop || byteAt frame.start != 0)
    let account := if count < 2 then scalar else tag == 160
    let shape := if capacity == 17 then reference else
      if capacity == 4 then account else capacity == 2 || tag < 192
    require! shape, InvalidRlp
    selected := if count == index then pos else selected
    count := count + 1
    pos := frame.stop
  require! pos == limit, InvalidRlp
  return ⟨count, selected⟩

def rootAt [CallCtx] (pos limit index capacity : Nat) : May Nat := do
  let frame ← decodeItem pos limit
  require! frame.stop == limit && byteAt pos >= 192, InvalidRoot
  let scan ← fields frame.start limit index capacity
  require! scan.count >= 4 && byteAt scan.selected == 160, InvalidRoot
  return currentCall (scan.selected + 1)

structure Path where
  length : Nat
  bits : Nat
  wanted : Nat

-- Compact paths have a flag nibble and, for even lengths, zero padding.
-- Only two-field nodes carry paths. Branches consume one nibble directly.
@[plain_fn] def compact [CallCtx] (pos start stop key depth count : Nat) : May Path := do
  let head := (byteAt start).val
  let flag := head >>> 4
  let odd := flag &&& 1
  let n := 2 * (stop - start) + odd - 2
  let shift := 256 - 4 * n
  let bits := currentCall (stop - 32) <<< shift
  let wanted := ((key <<< (4 * depth)) >>> shift) <<< shift
  let valid := byteAt pos < 192 && stop > start && flag < 4 &&
    (odd == 1 || (head &&& 15) == 0) && n <= 64 - depth &&
    (if flag >= 2 then depth + n == 64 else n != 0)
  require! count == 17 || valid, InvalidPath
  return ⟨n, bits, wanted⟩

-- Proof strings wrap encoded nodes. Once the list ends, follow any
-- remaining embedded children in place.
def walk [CallCtx] (proof : BytesSlice) (key root : Nat) : May (Option Frame) := do
  let limit := proof.off + proof.len
  let outer ← item proof.off limit
  require! outer.stop == limit && byteAt proof.off >= 192, InvalidProof
  let mut cursor := outer.start
  let mut depth := 0
  let mut expected := root
  let mut embedded := 0
  let mut result : Option Frame := none
  for _ in [0:65] do
    let direct := embedded != 0 && cursor == limit
    let wrapper ← item (if direct then embedded else cursor) limit
    let pos := if direct then embedded else wrapper.start
    let last := wrapper.stop
    require! direct || byteAt cursor < 192, InvalidProof
    let size := last - pos
    require! depth == 0 || (if size < 32 then embedded != 0 else embedded == 0), WrongNode
    require! (keccakBytes pos size).val == expected, WrongNode
    cursor := if direct then cursor else last
    let node ← item pos last
    require! node.stop == last && byteAt pos >= 192, InvalidProof
    let nibble := (key <<< (depth * 4)) >>> 252
    let first ← item node.start last
    let second ← item first.stop last
    let scan ← fields node.start last nibble (if second.stop == last then 2 else 17)
    let branch := scan.count == 17
    require! branch || scan.count == 2, InvalidProof
    let path ← compact node.start first.start first.stop key depth scan.count
    let child := if branch then scan.selected else first.stop
    let target ← item child last
    let tag := (byteAt child).val
    let leaf := byteAt first.start >= 32 && !branch
    require! !branch || depth < 64, InvalidPath
    let absent := (branch && tag == 128) || (!branch && path.bits != path.wanted)
    let inlineSize := target.stop - child
    let small := tag >= 192 && inlineSize < 32
    require! small || tag == 160 || leaf || (branch && absent), InvalidProof
    if leaf || absent then
      require! cursor == limit && (!leaf || tag < 192), InvalidProof
      if !absent then result := some target
      break
    embedded := if small then child else 0
    let digest := (keccakBytes child inlineSize).val
    expected := if small then digest else currentCall target.start
    depth := depth + (if branch then 1 else path.length)
  return result

end Broadcaster

open Broadcaster

@[abi "getSlotFromBlockHeader(bytes32,bytes,address,uint256,bytes,bytes)(bytes32)"]
def getSlotFromBlockHeader [CallCtx] (expected : Bytes32) (header : BytesSlice)
    (account : Address) (slot : U256) (accounts storage : BytesSlice) : May Bytes32 := do
  require! header.keccak == expected, WrongHeader
  let state ← rootAt header.off (header.off + header.len) 3 32
  let accountKey := keccakOf currentCall [(account.val,12,20)]
  let some found ← walk accounts accountKey state | revert! MissingAccount
  let trie ← rootAt found.start found.stop 2 4
  let some range ← walk storage (keccakWord slot).val trie | return 0
  let value ← decodeItem range.start range.stop
  require! value.stop == range.stop && byteAt range.start < 192, InvalidValue
  let size := range.stop - value.start
  require! size <= 32 && (size == 0 || byteAt value.start != 0), InvalidValue
  return readScalar value.start size
