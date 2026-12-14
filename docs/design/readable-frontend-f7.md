# Stage f-7 — Readable contracts and nested calldata

## Choosing a surface

Import `Adder.Prelude` and open `Adder.Surface` in typed contracts. Existing
`open Adder.Prelude` files keep their word-valued operators and explicit call
arguments. Use one of the two scopes per section.

For example, the legacy spelling of the header check and hash uses word flags
and passes the call through to both reads.

```lean
def checkedHash (cd : Call) (header node : BytesSlice) : May Word := do
  let first := header.byteAt cd 0
  let valid := weq first 1 &&& wiszero (wiszero node.len ||| wiszero header.len)
  require! valid
  return node.keccak cd
```

The [showcase](../../examples/highlevel/f7/src/Main.lean) reads the first node
on demand and gives callers the offending digest on failure.

```lean
open Adder.Surface
error! InvalidNode(uint256 index, bytes32 got)

structure Proof where
  header : BytesSlice
  nodes : BytesArray

@[abi "inspect((bytes header,bytes[] nodes) proof)(bytes32)"]
def inspect [CallCtx] (proof : Proof) : May Bytes32 := do
  let node ← proof.nodes.get 0
  let first := byteAt proof.header.off
  let valid : Bool := first == 1 && !(node.len == 0 || proof.header.len == 0)
  require! valid, InvalidNode 0 node.keccak
  return keccakBytes node.off node.len
```

Lean inserts `decide` for ordered propositions in Boolean positions. Lowering
proves the conversion of Boolean operators to operations on zero and one.
Address arithmetic truncates to 160 bits. Offsets, lengths and indices use
`Nat`, so an ABI index of type `U256` is passed as `i.val`.

## Counted loops

A concrete bound allowed the scalar reader to reduce the range while linking
the program. The old 64-turn probe expanded to 257 nodes and no loop body.
The reader now selects the counted path before lowering for literal ranges
of at least 64 without early exits. A loop accumulating `n := n + byteAt i`
over `[0:821]` has four outer nodes and one body. PreludeTest checks that
both 512 and 821 retain a single body. The source equation still requires
a kernel-checked proof of the transition.

## ABI views and errors

Tuple fields use offsets relative to the tuple start. Dynamic array offsets
start immediately after the length word. The decoder checks head width,
alignment and available bytes before following a pointer. Array construction
validates space for the offset table in constant time. Each nested `.get`
validates its own index and tail. A malformed sibling can remain unread.
Views carry only offset and length. Hashing a view still requires the EVM
to copy the selected bytes into memory for KECCAK256.

Both parsers strip names for selector hashing and preserve tuple boundaries.
The JSON ABI keeps field names and components. Solidity uses generated
`Tuple1` and positional fields. Tuple arrays are supported by the signature
parser. The typed nested array readers cover `bytes[]` and `uint256[][]`.

A typed error carries a four-byte selector and up to eight word references
(`uint256`, `bytes32`, `address`). The graph keeps these reads live even
when the successful return ignores them. The failure path stores the selector
at offset zero, then each argument at successive 32-byte boundaries. REVERT
starts at byte 28 and returns 4 + 32N bytes. `InvalidNode` returns 68 bytes,
starting with `0x6dc30f14`. The eight-operand Rust test checks all 260 bytes.
`crevertArgs_sound` (in namespace `Adder.Kernel`) connects the memory
slice to the evaluated arguments using the existing word and byte lemmas.

## Measurements

The fast runtime is 2,197 bytes. These are execution gas measurements from
`adder test` in `examples/highlevel/f7`, excluding transaction costs.

| Case | Gas |
| --- | ---: |
| Read first word of a nested row | 4,281 |
| Inspect a valid proof | 3,984 |
| Reject header with InvalidNode | 2,052 |
| Hash second node | 4,136 |
| Reject offset into head, unaligned pointer or invalid index | 3,002 |
| Reject truncated row | 4,021 |
| Sum 64 calldata bytes | 7,780 |
| Hash first node with malformed unread sibling | 4,136 |

## Verification

From the showcase directory, with the release binary on PATH, run
`adder test`, `adder build --fast`, `adder verify -j 4`, `adder audit -j 4`
and `forge test`. The Solidity tests deploy through the generated library
and check the complete ABI-encoded error against the generated interface.

The audit compared the runtime byte for byte to `Verified.code` (SHA-256
`935e0e6ca6d44be5f9b061aa5b9bd2f82d50f83ff4aad6a0fad416d5e03a4c3e`).
Kernel replay and both tamper checks passed. The bytecode theorem uses
only `propext` and `Quot.sound`. The diff against `55f6ba9` has zero lines
in Lang, Plain, Evm and Check.

The default optimized build selected the same runtime. Both Forge tests
passed. The workspace test run passed 292 tests, including the gas ratchet.
The full check passed all six suites and seven example directories. Lake
built 86 jobs. Individual leanchecker runs replayed all 15 changed modules,
and a collectAxioms scan of their 2,447 theorems found no other dependencies.

## Scope

The argument-bearing refusal proof covers entry-level requirements. The
turn-specific proof generator still handles fixed error bytes inside loops.
The cold block can duplicate live arguments within DUP16 reach. Layout can
fail when a required operand is deeper. A tuple-array signature can be
exported, but there is no generic typed reader for arrays of user structures.
