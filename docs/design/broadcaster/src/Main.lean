import Adder.Prelude
open Adder
open Adder.Prelude (BytesSlice)

namespace Broadcaster

def readScalar (cd : Call) (start size : Nat) : Bytes32 :=
  let shift : Bytes32 := ⟨wsub 256 (wmul 8 size), Nat.mod_lt _ (by decide)⟩
  Word256.read cd start >>> shift

open Adder.Prelude

-- Absolute payload and exclusive end. Zero end signals invalid framing.
@[plain_fn] def item (cd : Call) (pos limit : Word) : Word × Word :=
  let tag := cd.byteAt pos
  let base := choose (tag < 192) 128 192
  let short := tag - base
  let width := short - 55
  let next := pos + 1
  let longLen := cd next >>> (256 - 8 * width)
  let start := choose (tag < 128) pos (choose (short < 56) next (next + width))
  let size := choose (tag < 128) 1 (choose (short < 56) short longLen)
  let canonical := choose (tag < 128) 1 (choose (short < 56)
    ((tag != 129) ||| (cd.byteAt next >= 128))
    ((cd.byteAt next != 0) &&& (longLen >= 56)))
  let stop := start + size
  (start, choose ((pos < limit) &&& (stop <= limit) &&& canonical) stop 0)

-- Validate the list and locate one field. A failed cursor stays failed.
@[plain_fn] def fields (cd : Call) (start limit index capacity : Word) : May (Word × Word) := do
  let mut pos := start
  let mut count := 0
  let mut selected := 0
  let mut valid := 1
  for _ in [0:capacity] do
    let active := (pos != 0) &&& (pos < limit)
    let frame := item cd pos limit
    let stop := frame.2
    let tag := cd.byteAt pos
    -- Branch values are empty for fixed-width keys. Each other field
    -- is empty, a hash, or a short inline list.
    let reference := (tag == 128) ||| ((count < 16) &&&
      ((tag == 160) ||| ((tag >= 192) &&& (stop - pos < 32))))
    let scalar := (tag < 192) &&& (stop - frame.1 <= 32) &&&
      ((frame.1 == stop) ||| (cd.byteAt frame.1 != 0))
    let account := choose (count < 2) scalar (tag == 160)
    let shape := choose (capacity == 17) reference
      (choose (capacity == 4) account ((capacity == 2) ||| (tag < 192)))
    valid := valid &&& (wiszero active ||| shape)
    selected := choose ((count == index) &&& active) pos selected
    count := count + active
    pos := choose active stop pos
  return (choose ((pos == limit) &&& valid) count 0, selected)

inductive RootKind where
  | state
  | storage

def rootAt (cd : Call) (pos limit : Word) (kind : RootKind) : May Word := do
  let index := match kind with | .state => 3 | .storage => 2
  let capacity := match kind with | .state => 32 | .storage => 4
  let frame := item cd pos limit
  if frame.2 != limit then revert! 1
  if cd.byteAt pos < 192 then revert! 1
  let scan ← fields cd frame.1 limit index capacity
  if scan.1 < 4 then revert! 2
  if cd.byteAt scan.2 != 160 then revert! 2
  return cd (scan.2 + 1)

-- Compact hex paths have one flag nibble and, for even lengths, zero padding.
-- Align both prefixes to the high end of a word, including 33-byte paths.
@[plain_fn] def compact (cd : Call) (pos limit key depth : Word) : Word × Word × Word :=
  let path := item cd pos limit
  let head := cd.byteAt path.1
  let flag := head >>> 4
  let odd := flag &&& 1
  let n := 2 * (path.2 - path.1) + odd - 2
  let shift := 256 - 4 * n
  let bits := cd (path.2 - 32) <<< shift
  let wanted := ((key <<< (4 * depth)) >>> shift) <<< shift
  let leaf := flag >= 2
  let valid := (cd.byteAt pos < 192) &&& (path.2 > path.1) &&& (flag < 4) &&&
    (odd ||| ((head &&& 15) == 0)) &&& (n <= (64 - depth)) &&&
    (choose leaf (depth + n == 64) (n != 0))
  (choose valid path.2 0, n, bits == wanted)

-- The proof wraps each encoded node in a string. Inline children may also
-- be followed in place once the supplied node list is exhausted.
def walk (cd : Call) (proof : BytesSlice) (key root : Word) : May (Word × Word) := do
  let limit := proof.off + proof.len
  let outer := item cd proof.off limit
  if outer.2 != limit then revert! 4
  if cd.byteAt proof.off < 192 then revert! 4
  let mut cursor := outer.1
  let mut depth := 0
  let mut expected := root
  let mut embedded := 0
  let mut found := 0
  let mut finish := 0
  for _ in [0:65] do
    let direct := (embedded != 0) &&& (cursor == limit)
    let wrapper := item cd cursor limit
    let pos := choose direct embedded wrapper.1
    let last := choose direct (item cd embedded limit).2 wrapper.2
    if last == 0 then revert! 5
    if (wiszero direct &&& (cd.byteAt cursor >= 192)) != 0 then revert! 5
    let size := choose (last > pos) (last - pos) 0
    if ((depth != 0) &&& ((size < 32) != (embedded != 0))) != 0 then revert! 6
    if keccakBytes cd (dataBytes cd pos size) != expected then revert! 6
    cursor := choose direct cursor last
    let node := item cd pos last
    if node.2 != last then revert! 7
    if cd.byteAt pos < 192 then revert! 7
    let nibble := (key <<< (depth * 4)) >>> 252
    let first := item cd node.1 last
    let pair := (item cd first.2 last).2 == last
    let scan ← fields cd node.1 last nibble (choose pair 2 17)
    let branch := scan.1 == 17
    if (branch ||| (scan.1 == 2)) == 0 then revert! 8
    let path := compact cd node.1 last key depth
    let child := choose branch scan.2 path.1
    if child == 0 then revert! 9
    let target := item cd child last
    let tag := cd.byteAt child
    let leaf := (cd.byteAt first.1 >= 32) &&& (wiszero branch)
    if (branch &&& (depth >= 64)) != 0 then revert! 9
    let absent := choose branch (tag == 128) (wiszero path.2.2)
    let inlineSize := choose (target.2 > child) (target.2 - child) 0
    let small := (tag >= 192) &&& (inlineSize < 32)
    let reference := small ||| (tag == 160)
    if (reference ||| leaf ||| (branch &&& absent)) == 0 then revert! 11
    if (leaf ||| absent) != 0 then
      if cursor != limit then revert! 10
      if (leaf &&& (tag >= 192)) != 0 then revert! 10
      found := choose absent 0 target.1
      finish := choose absent 0 last
      break
    embedded := choose small child 0
    let digest := keccakBytes cd (dataBytes cd child inlineSize)
    expected := choose small digest (cd target.1)
    depth := depth + choose branch 1 path.2.1
  return (found, finish)

def presence (range : Word × Word) : Option (Word × Word) :=
  if range.1 = 0 then none else some range

def verify (cd : Call) (header accounts storage : BytesSlice) (account slot : Word) : May Bytes32 := do
  let state ← rootAt cd header.off (header.off + header.len) .state
  let a ← walk cd accounts (keccakOf cd [(account,12,20)]) state
  if a.1 == 0 then revert! 12
  let trie ← rootAt cd a.1 a.2 .storage
  let s ← walk cd storage (keccak cd [slot]) trie
  match presence s with
  | none => return 0
  | some range =>
    let start := range.1
    let stop := range.2
    let value := item cd start stop
    if value.2 != stop then revert! 13
    if cd.byteAt start >= 192 then revert! 13
    let size := stop - value.1
    if size > 32 then revert! 13
    if ((size != 0) &&& (cd.byteAt value.1 == 0)) != 0 then revert! 13
    return readScalar cd value.1 size
end Broadcaster

@[abi "getSlotFromBlockHeader(bytes32,bytes,address,uint256,bytes,bytes)(bytes32)"]
def getSlotFromBlockHeader [CallCtx] (expected : Bytes32) (header : BytesSlice)
    (account : Address) (slot : U256) (accounts storage : BytesSlice) : May Bytes32 := do
  if header.keccak currentCall ≠ expected.val then revert! 3
  Broadcaster.verify currentCall header accounts storage account.val slot.val
