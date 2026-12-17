import Adder.Prelude
open Adder.Surface
open Adder.Surface.View
open scoped Adder.Surface.WordOps
set_option adder.coreOnly true

@[adder_pure] private abbrev rlpString : Nat := 0x80
@[adder_pure] private abbrev rlpSingle : Nat := 0x81
@[adder_pure] private abbrev rlpHash : Nat := 0xa0
@[adder_pure] private abbrev rlpList : Nat := 0xc0
@[adder_pure] private abbrev shortLimit : Nat := 55
@[adder_pure] private abbrev longStart : Nat := 56
@[adder_pure] private abbrev branchArity : Nat := 17
@[adder_pure] private abbrev keyNibbles : Nat := 64
@[adder_pure] private abbrev accountFields : Nat := 4
@[adder_pure] private abbrev stateRootIdx : Nat := 3
@[adder_pure] private abbrev storageRootIdx : Nat := 2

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
def decodeItem (pos limit : Nat) : View Frame := adder_do
  -- The tag distinguishes a raw byte, string or list.
  let tag ← View.byteAt pos
  let base := if tag < rlpList then rlpString else rlpList
  let short := tag - base
  let width := short - shortLimit
  let next := pos + 1
  -- Long forms store the payload length in the next width bytes.
  let longLen := (← View.loadWord next) >>> (256 - 8 * width)
  let start := if tag < rlpString then pos else if short < longStart then next else next + width
  let size := if tag < rlpString then 1 else if short < longStart then short else longLen
  let first ← View.byteAt next
  -- Reject a redundant wrapper, a leading zero or an unnecessary long form.
  let canonical := tag < rlpString || (if short < longStart then tag != rlpSingle || first >= rlpString
    else first != 0 && longLen >= longStart)
  let stop := start + size
  require! pos < limit && stop <= limit && canonical, InvalidRlp
  return ⟨start, stop⟩

def item (pos limit : Nat) := decodeItem pos limit

structure Scan where
  count : Nat
  selected : Nat

-- Branches contain sixteen references and an empty value. Accounts
-- contain two canonical scalars followed by two hashes.
def fields (start limit index capacity : Nat) : View Scan := adder_do
  let mut pos := start
  let mut count := 0
  let mut selected := start
  for _ in [0:capacity] do
    if pos == limit then break
    let frame ← decodeItem pos limit
    let tag ← View.byteAt pos
    -- A child is empty, a hash or an embedded node shorter than a hash.
    let reference := tag == rlpString || (count < 16 &&
      (tag == rlpHash || (tag >= rlpList && frame.stop - pos < 32)))
    -- Nonce and balance use minimal big-endian integers. Zero is empty.
    let leading ← View.byteAt frame.start
    let scalar := tag < rlpList && frame.stop - frame.start <= 32 &&
      (frame.start == frame.stop || leading != 0)
    let account := if count < 2 then scalar else tag == rlpHash
    let shape := if capacity == branchArity then reference else
      if capacity == accountFields then account else capacity == 2 || tag < rlpList
    require! shape, InvalidRlp
    -- Keep the requested field’s tag offset and validate the rest of the list.
    selected := if count == index then pos else selected
    count := count + 1
    pos := frame.stop
  require! pos == limit, InvalidRlp
  return ⟨count, selected⟩

def rootAt (pos limit index capacity : Nat) : View Bytes32 := adder_do
  let frame ← decodeItem pos limit
  let tagByte ← View.byteAt pos
  require! frame.stop == limit && tagByte >= rlpList, InvalidRoot
  let scan ← fields frame.start limit index capacity
  let tagByte ← View.byteAt scan.selected
  require! scan.count >= accountFields && tagByte == rlpHash, InvalidRoot
  return ← bytes32At (Adder.wadd scan.selected 1)

structure Path where
  length : Nat
  bits : Nat
  wanted : Nat

-- Compact paths have a flag nibble and, for even lengths, zero padding.
-- Only two-field nodes carry paths. Branches consume one nibble directly.
def compact (pos start stop : Nat) (key : Bytes32) (depth count : Nat) : View Path := adder_do
  let head ← View.byteAt start
  let flag := head >>> 4
  let odd := flag &&& 1
  let n := 2 * (stop - start) + odd - 2
  let shift := 256 - 4 * n
  let bits := (← View.loadWord (Adder.wsub stop 32)) <<< shift
  let wanted := pathBits key depth shift
  let valid := (← View.byteAt pos) < rlpList && stop > start && flag < 4 &&
    (odd == 1 || (head &&& 15) == 0) && n <= keyNibbles - depth &&
    (if flag >= 2 then depth + n == keyNibbles else n != 0)
  require! count == branchArity || valid, InvalidPath
  return ⟨n, bits, wanted⟩

-- Proof strings wrap encoded nodes. Once the list ends, follow any
-- remaining embedded children in place.
def walk (proof : BytesSlice) (key root : Bytes32) : View (Option Frame) := adder_do
  let limit := proof.off + proof.len
  let outer ← item proof.off limit
  let tagByte ← View.byteAt proof.off
  require! outer.stop == limit && tagByte >= rlpList, InvalidProof
  let mut cursor := outer.start
  let mut depth := 0
  let mut expected := root
  let mut embedded := 0
  let mut result : Option Frame := none
  for _ in [0:65] do
    -- After the last wrapper, read embedded children from their parent.
    let direct := embedded != 0 && cursor == limit
    let wrapper ← item (if direct then embedded else cursor) limit
    let pos := if direct then embedded else wrapper.start
    let last := wrapper.stop
    let tagByte ← View.byteAt cursor
    require! direct || tagByte < rlpList, InvalidProof
    -- Authenticate the encoded node before interpreting its fields.
    let size := last - pos
    require! depth == 0 || (if size < 32 then embedded != 0 else embedded == 0), WrongNode
    require! (← View.keccakBytes pos size) == expected, WrongNode
    cursor := if direct then cursor else last
    let node ← item pos last
    let tagByte ← View.byteAt pos
    require! node.stop == last && tagByte >= rlpList, InvalidProof
    -- A branch selects by key nibble. Extensions and leaves have two fields.
    let nibble := keyNibble key depth
    let first ← item node.start last
    let second ← item first.stop last
    let scan ← fields node.start last nibble (if second.stop == last then 2 else branchArity)
    let branch := scan.count == branchArity
    require! branch || scan.count == 2, InvalidProof
    let path ← compact node.start first.start first.stop key depth scan.count
    let child := if branch then scan.selected else first.stop
    let target ← item child last
    let tag ← View.byteAt child
    let leaf := (← View.byteAt first.start) >= 32 && !branch
    require! !branch || depth < keyNibbles, InvalidPath
    -- An empty edge or a mismatched compact path proves absence.
    let absent := (branch && tag == rlpString) || (!branch && path.bits != path.wanted)
    let inlineSize := target.stop - child
    let small := tag >= rlpList && inlineSize < 32
    require! small || tag == rlpHash || leaf || (branch && absent), InvalidProof
    if leaf || absent then
      require! cursor == limit && (!leaf || tag < rlpList), InvalidProof
      if !absent then result := some target
      break
    -- Carry the child commitment forward and consume the matched nibbles.
    embedded := if small then child else 0
    let digest ← View.keccakBytes child inlineSize
    let stored ← bytes32At target.start
    expected := if small then digest else stored
    depth := depth + (if branch then 1 else path.length)
  return result

@[external]
def getSlotFromBlockHeader (expected : Bytes32) (header : BytesSlice)
    (account : Address) (slot : U256) (accounts storage : BytesSlice) : View Bytes32 := adder_do
  require! (← View.keccakBytes header.off header.len) == expected, WrongHeader
  let state ← rootAt header.off (Adder.wadd header.off header.len) stateRootIdx 32
  let accountKey ← keccak account
  let some found ← walk accounts accountKey state | revert! MissingAccount
  let trie ← rootAt found.start found.stop storageRootIdx accountFields
  let some range ← walk storage (← keccak slot) trie | return 0
  let value ← decodeItem range.start range.stop
  let tagByte ← View.byteAt range.start
  require! value.stop == range.stop && tagByte < rlpList, InvalidValue
  let size := range.stop - value.start
  let tagByte ← View.byteAt value.start
  require! size <= 32 && (size == 0 || tagByte != 0), InvalidValue
  return ← View.readScalar value.start size
