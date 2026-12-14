# Osaka precompiles and failure handling

Import `Adder.Precompiles` and open `Adder.Surface`. Each public wrapper uses
the current `[CallCtx]` and returns a `May` result. For example, the pairing
entry point in `examples/highlevel/p2/groth` checks the number of pairs
before asking the chain to evaluate the product.

```lean
@[abi "groth16(bytes)(bool)"]
def groth16 [CallCtx] (pairs : BytesSlice) : May Bool := do
  require! pairs.len == 768
  bn254Pairing pairs
```

## Wire formats

Words are big-endian. Tuple leaves occur in wire order. `G1` is a pair of
U256 words, `BlsG1` contains two such pairs, and `BlsG2` contains two
`BlsG1` values. The two-word shape also carries non-point results.

| Address | Function | Input | Successful result |
| --- | --- | --- | --- |
| 01 | ecrecover | bytes32 digest, v, r, s | nonzero Address or revert |
| 02 | sha256 / sha256Words | slice / U256 array | Bytes32 |
| 03 | ripemd160 | slice | right-aligned digest in U256 |
| 04 | identityWord / datacopy | slice | first padded word / full byte list in Lean |
| 05 | modexp | base, exponent, modulus | U256 |
| 05 | modexpLimbs / modexp512 | U256 array / slice | first two words |
| 06 | bn254Add | two G1 points | G1 |
| 07 | bn254Mul | G1, scalar | G1 |
| 08 | bn254Pairing / bn254PairingWords | slice / U256 array | Bool |
| 09 | blake2f | exactly 213 bytes | two words |
| 0a | kzgPointEval | exactly 192 bytes | two words |
| 0b | bls12G1Add | two BlsG1 points | BlsG1 |
| 0c | bls12G1MSM | U256 array of point/scalar records | BlsG1 |
| 0d | bls12G2Add | two BlsG2 points | BlsG2 |
| 0e | bls12G2MSM | U256 array of point/scalar records | BlsG2 |
| 0f | bls12Pairing | slice of G1/G2 records | Bool |
| 10 | bls12MapFpToG1 | two words | BlsG1 |
| 11 | bls12MapFp2ToG2 | four words | BlsG2 |
| 100 | p256Verify | bytes32 digest, r, s, x, y | Bool |

Both multi-limb modular exponentiation functions take the EIP-198 length
header followed by the three operands. Use a 64-byte modulus for a full
two-word result. Short results are padded on the right and longer results
are truncated. A slice permits an unaligned operand such as a one-byte
exponent. The compiled ABI supports fixed output words. Arbitrary-length
`datacopy` list results are limited to Lean evaluation.

## Failure and success

The reader inspects the failure arm of the raw option match before creating
symbolic projections. It must reduce to an error. Raw defaulting and a
successful return of false on failure are rejected by the regression
examples in `PrecompileTest.lean`. A failed STATICCALL therefore reverts
through each wrapper, including when EIP-150 leaves enough gas for the
caller to continue after the callee runs out.

A successful call can return no bytes. Clearing the output first makes
that result zero even if earlier computations wrote to scratch memory.
P-256 and pairing accept only the word 1. Recovery rejects zero after
conversion to the address width. Other successful outputs follow the
chain model, which does not guarantee that a given chain implements a
particular precompile. Applications must select an appropriate chain.

## Compilation and proof

The existing chain function supplies the optional byte string. Lane zero
keeps the original word semantics. Lanes 1 through 8 select successive
32-byte windows. The exported graph uses projection 0 for the original
word, 1 for status and 2 through 9 for the indexed words. Source modes
0, 1 and 2 represent individual words, calldata and live memory.

The compiler groups projections by call and emits one STATICCALL with a
32, 64, 128 or 256 byte result buffer. Whole live arrays supply their base
and byte length directly. The typed word projection is erased during
lowering for supported array producers. A calldata slice needs one
CALLDATACOPY because STATICCALL reads memory. Its original byte count
is preserved. Wide calls stage those bytes 256 bytes above the scratch
base. Dynamic scratch before a later allocation and partial memory
regions are rejected.

`MemoryCall`, `WideBlock` and `WideProof` establish input agreement,
clear the output with out-of-range CODECOPY, and relate each MLOAD and
the status flag to the same chain result. The proof checks live region
preservation and the emitted instruction sequence. Cryptographic behavior
and gas availability remain external to the execution theorem. The four
trusted files Lang, Plain, Evm and Check are unchanged.

## Reproduction

Build the release CLI and run `lake build` in `formal`. Run
`make -C examples/highlevel/p2 check` with Lean and Cargo limited to two
threads and CHECK_JOBS set to one. Each project runs its Osaka revm tests,
build, verification and audit. Audit invokes leanchecker with `--fresh`
and checks the compiled theorem. Foundry then deploys the generated
runtimes and compares them with Osaka calls. Separate projects keep
expensive precompiles out of unrelated entry points.

Vector names in the Solidity tests identify the
[go-ethereum fixtures](https://github.com/ethereum/go-ethereum/tree/master/core/vm/testdata/precompiles).
The short hash and copy examples use the bytes of `abc`. The four-pair
example uses a proof generated with the
[snarkjs Groth16 fixture](https://github.com/iden3/snarkjs/tree/master/test/groth16).
It evaluates the product of e(−A,B), e(alpha,beta), e(vk_x,gamma) and
e(C,delta). The fixture supplies the prepared points. Computing vk_x and
binding public signals are outside this pairing example.
