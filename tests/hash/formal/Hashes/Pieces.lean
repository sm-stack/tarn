/-
Two pieces of the leanSPHINCS verifier (EthLib's scheme at its layered
parameters, as `LeanSphincsLayeredAsm.sol` computes it), as ordinary
functions of words, kept as tests: each takes rules on bytes of memory
that the whole verifier of `examples/sphincs` takes inside functions, in
a kernel's own code. The definitions are those of that example's
`Sphincs/Pieces.lean`, written again here: a test reads no example.

The scheme's hash is `Th(P, A, M) = keccak256(P ‖ A ‖ M)[0:16]`: a seed and
an address of 16 bytes each, a payload, and the high 16 bytes kept. Here a
hash takes bytes of words (`keccakOf`): the seed and the first half of the
address are bytes 8 to 31 of one word, as the verifier lays them out, the
second half of the address is the first 8 bytes of another, and a value of
16 bytes is the first 16 of a word, whatever its other 16 are. So a hash
is kept as the whole word KECCAK256 leaves, and nothing is masked until
the end.

`climb` is a tree's climb from a leaf to its root, the side of each level
the bit of the leaf's index: a node's hash takes 64 bytes, a word stored
at the place a bit gives it and a copy of calldata at the other. Its
height is an input, so it is a loop, taken one, four or eight turns at a
time. `climb8` is the same with the height known, written out as the
verifier writes it.

`chain3` is three steps of a WOTS chain in a straight line: a step's hash
takes 48 bytes, and the step is one byte of the address, stored alone.

`leaf4` is not the verifier's: four walks of a hash, each a loop of the
steps two bits say, and the hash of their ends, written here for what the
checker says of memory around a loop. With `walk` kept a function the
loop is in a function that may write at an address; with `walk` written
out where it is called (`leaf4.placing.walk`) the kernel's own code has
four loops, and an end stored before a loop is read after it.
-/
import Adder.Read

open Adder

namespace Hashes

/-- The high 16 bytes of a word. -/
def high : Nat := (2 ^ 128 - 1) * 2 ^ 128

/-- The first word of a tree node's hash, without the fields that change:
    the seed's high 24 bytes from byte 8 on, as the verifier takes them (16
    of seed, 8 that a valid key has zero), and the address's type, 3. -/
def nodeWord (pkSeed : Nat) : Nat := wor (wshr 64 pkSeed) 3

/-- One level of a tree: the node and its sibling, the node on the right
    where the low bit of its index is 1, under the address of a node at
    `level` with half the index. The sibling is the 16 bytes of the call's
    data at `at_`; the address's bytes 8 to 15, the layer and the tree,
    are the first 8 of `treeWord`. -/
def level (cd : Call) (base treeWord : Nat) (s : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (cur, idx, at_, lvl) := s
  let bit := wand idx 1
  let j := wshr 1 idx
  let sibling := cd at_
  let fields := wor (wor (wshl 56 (wand j 255)) (wshl 48 (wshr 8 j))) (wshl 24 lvl)
  (keccakOf cd [(wor base fields, 8, 24), (treeWord, 0, 8), (choose bit sibling cur, 0, 16), (choose bit cur sibling, 0, 16)],
    j, wadd at_ 16, wadd lvl 1)

/-- `climb(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur,
    uint256 height, bytes path)`: the root `height` levels above the node
    `cur` at index `leaf`. -/
def climb (cd : Call) (pkSeed treeWord leaf cur height off : Nat) : Nat :=
  let base := nodeWord pkSeed
  wand (iterate height (cur, leaf, wadd off 36, 1) fun _ s => level cd base treeWord s).1 high

/-- `climb8(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur,
    bytes path)`: the same eight levels up, each written out. -/
def climb8 (cd : Call) (pkSeed treeWord leaf cur off : Nat) : Nat :=
  let base := nodeWord pkSeed
  wand (iterate 8 (cur, leaf, wadd off 36, 1) fun _ s => level cd base treeWord s).1 high

/-- One step of a chain, from position `k`: `a` is the word whose bytes 8 to
    31 are the seed and the first half of the chain's address at step 0,
    the second half's first 8 bytes are those of `tw`, and the address's
    last byte of the first half is the step: `32 * k + 1`, which at step 0
    is `a`'s own. -/
def stepIn (cd : Call) (a tw : Nat) (k : Nat) (value : Nat) : Nat :=
  match k with
  | 0 => keccakOf cd [(a, 8, 24), (tw, 0, 8), (value, 0, 16)]
  | k + 1 => keccakOf cd [(a, 8, 23), (32 * (k + 1) + 1, 31, 1), (tw, 0, 8), (value, 0, 16)]

/-- The same step with the second half of the address zero. -/
def step (cd : Call) (a : Nat) (k : Nat) (value : Nat) : Nat := stepIn cd a 0 k value

/-- `chain3(uint256 a, bytes32 sigma)`: three steps of a chain, from
    position 0. -/
def chain3 (cd : Call) (a sigma : Nat) : Nat := step cd a 2 (step cd a 1 (step cd a 0 sigma))

/-- `n` steps of a hash of two words from `value`, under `a`: a function
    that holds a loop. -/
@[plain_fn] def walk (cd : Call) (a value n : Nat) : Nat :=
  iterate n value fun _ v => keccakOf cd [(a, 0, 32), (v, 0, 32)]

/-- `leaf4(uint256 a, uint256 h, bytes32 x0, bytes32 x1, bytes32 x2,
    bytes32 x3)`: the hash of `a` and the ends of four walks, each of the
    steps two bits of `h` say. -/
def leaf4 (cd : Call) (a h x0 x1 x2 x3 : Nat) : Nat :=
  keccakOf cd [(a, 0, 32), (walk cd a x0 (wand h 3), 0, 32), (walk cd (wadd a 1) x1 (wand (wshr 2 h) 3), 0, 32),
    (walk cd (wadd a 2) x2 (wand (wshr 4 h) 3), 0, 32), (walk cd (wadd a 3) x3 (wand (wshr 6 h) 3), 0, 32)]

/-- `hops(uint256 a, uint256 h, bytes32 x0, bytes32 x1)`: the hash of `a`
    and the ends of two walks, each of at most five steps: a remainder,
    and five less a mask. -/
def hops (cd : Call) (a h x0 x1 : Nat) : Nat :=
  keccakOf cd [(a, 0, 32), (walk cd a x0 (wmod h 6), 0, 32),
    (walk cd (wadd a 1) x1 (wsub 5 (wand (wshr 8 h) 5)), 0, 32)]

plain_kernel climb unrolled 4 8
plain_kernel climb8
plain_kernel chain3
-- With `walk` called, and with it written out where it is called: four
-- loops in the kernel's own code, each end stored before the next loop.
plain_kernel leaf4 called
plain_kernel leaf4 placing

-- A walk of `hops` is of at most five steps wherever it is called. With
-- the bound taken one less the function by cases is not the function at
-- those places, and nothing is declared.
/-- error: Hashes.hops: a count is not shown to be within its bound (Hashes.walk at most 4): the proof that it is the function fails -/
#guard_msgs in
run_cmd discard <| Adder.Read.uptoForm ``hops (less := 1)

-- With `walk` by cases of its steps, none to five (`hops.upto`): no loop
-- is left, and the cases are entered by a table.
plain_kernel hops placing

end Hashes
