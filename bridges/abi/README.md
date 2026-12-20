# Strict Solidity ABI

[SolidityABI.lean](../../formal/Tarn/SolidityABI.lean) is the shared codec specification
(148 physical lines, including comments and blanks). It uses only implicit
Lean 4.36.0 core imports. This package imports it through a local Tarn dependency and re-exports it as `SolidityABI`.
[Proofs.lean](SolidityABI/Proofs.lean) contains the proofs and regression checks.

## Representation

Pass a schema (`List AbiType`) and values (`List AbiValue`) of matching arity.
The top-level list may be empty. Use nonempty tuple types and positive
fixed-array lengths, as in the Solidity compiler's supported surface.

| Schema | Value and validation |
| --- | --- |
| `uint n`, `int n` | `.num` holds the complete unsigned 256-bit word. Widths are multiples of 8 from 8 to 256. Unsigned high bits must vanish. Signed high bits must extend the sign bit, so -1 is represented by 2^256 - 1. |
| `address`, `bool` | `.num` below 2^160, or `.flag` encoded as 0 or 1 |
| `fixedBytes n` | `.bytes` of exactly 1 to 32 bytes, right-padded with zeros |
| `bytes`, `string` | `.bytes` with length prefix and zero padding. Strings are raw bytes without UTF-8 validation. |
| `tuple`, `fixedArray`, `dynArray` | `.seq` in field order. Dynamic arrays prefix an element count. |

`encode?` returns the tuple body or `none`. `WellFormed ts vs` means this
checked encoder succeeds. Use `encodeTuple` and `encodeCall` with well-formed
values. For invalid inputs their total fallback is an empty body (selector
only for calls). The caller supplies a four-byte selector as a `BitVec 32`.
No hash implementation is required.

The codec does not enforce enum member bounds, model Solidity `function`
types or validate UTF-8. A `string` carries the same raw bytes as `bytes`.

## Choosing the direction of a contract theorem

For dynamic arguments, `solc`-generated ABI decoders accept strictly more
inputs than `SolidityABI.decodeCall`. They can accept non-canonical offsets,
trailing bytes or nonzero tail padding for `bytes`. Successful execution
alone therefore does not imply canonical calldata.

- For contracts with strict canonical guards, such as the XMSS verifier,
  prove those guards enforce the wire format before putting
  `decodeCall sel ts msg.data = some vs` in the conclusion.
- For general contracts, assume `WellFormed ts vs` and
  `msg.data = encodeCall sel ts vs` in the hypotheses. The resulting
  theorem covers canonical calls and leaves other inputs unspecified.

## Strictness and proofs

Each tuple head contains static encodings inline and one offset word per
dynamic field. Offsets start at the head size and advance by actual tail
lengths. Array element offsets are relative to the element block after
any length prefix. Readers walk sequentially without following untrusted
offsets. Dynamic array counts are capped by the available body byte count
before allocating element schemas. A decode succeeds only if the checked
encoder reproduces the entire input, rejecting gaps, aliasing, reordered
tails, truncation, nonzero padding, invalid words and trailing bytes.

`decodeTuple_encodeTuple` and `decodeCall_encodeCall` prove round trips
for all well-formed values. `decodeTuple_eq_some_iff` and
`decodeCall_eq_some_iff` characterize success as well-formedness and exact
byte equality. The proofs establish these laws for this implementation.
Equivalence with any particular contract's guards requires a separate
proof. All four theorem guards expect `[propext, Quot.sound]`.

## Checks

From the repository root, `make check-abi` builds the package and runs
fresh replay of `SolidityABI.Proofs`, including its import `SolidityABI`.
It also runs as part of `make check`. The build checks pinned Foundry
`cast abi-encode` vectors for a nested tuple, signed int8 and bytes3.
The reference commands are beside the literals in `Proofs.lean`. Running
the checks requires only Lean and Lake.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cd bridges/abi
lake build
lake env leanchecker --fresh SolidityABI.Proofs
```
