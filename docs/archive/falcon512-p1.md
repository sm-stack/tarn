# Wave 5 p-1 · Falcon-512 verification on Osaka

[Verifier source](../../benchmarks/falcon512/src/Main.lean) · [Reproduction](../../benchmarks/falcon512/Makefile) ·
[Scalar proof](../../benchmarks/falcon512/Parameters.lean) · [Differential tests](../../benchmarks/falcon512/vectors.rs)

One **3,691-byte** contract verifies the full Falcon-512 equation with
[ZKNOX ETHFALCON Keccak-CTR](https://github.com/ZKNoxHQ/ETHFALCON/blob/70ba38a006fd1d4b7cb916cdc6cc13b898fe02a3/src/ZKNOX_HashToPoint.sol).
It uses a prepared key and decodes the Falcon compressed signature body on
chain. **Standard SHAKE-256 signatures are incompatible.** This is an
experimental verifier with its own envelope and no FIPS conformance claim.

## Wire contract

Send zero value and the concatenation below, without a selector or ABI padding.
Integers are unsigned, big-endian. The caller must authenticate the key and
bind the message to the intended domain, account and nonce. An equation
check against a key chosen by the submitter cannot establish identity.

| Byte offset | Length | Contents |
|---|---:|---|
| 0 | 4 | Raw message length m, 0 through 65,535 |
| 4 | 1,024 | 512 consecutive u16 NTT values in [0, 12288] |
| 1,028 | 40 | Salt |
| 1,068 | m | Raw message |
| 1,068 + m | remainder | Minimal compressed s2, 512 coefficients, no tag |

Key entry i is the ordinary residue `h(49^(2*rev9(i)+1)) mod 12289`,
where rev9 reverses nine bits. From the 897-byte Falcon public key, drop
the checked 0x09 header, unpack 512 MSB-first 14-bit values and transform
once. The [KAT adapter](../../benchmarks/falcon512/vectors.rs) also checks the signed-message
length and 0x29 tag before extracting the body.

Each MSB-first Golomb-Rice code has one sign bit, seven low magnitude bits,
then 0–15 zero bits followed by one. The zero count gives the high magnitude
bits. Osaka CLZ counts them. Reject negative zero, magnitudes above 2,047
and nonzero unused bits. `Cursor.requireEnd` rejects truncation and extra
bytes, even zero. `Adder.Swar.inRange16` checks 16 key residues per word.

Only accept a successful call returning exactly the 32-byte integer **1**.
Malformed data, nonzero value, sampler exhaustion and an s2-only squared
norm above the bound revert with empty data. An excessive combined norm
after those checks returns the word **0**.

## Arithmetic

* Set K to EVM Keccak-256 and seed to K(salt ‖ message). For counters
  0 through 63, read K(seed ‖ u64(counter)) as sixteen successive u16
  samples. Take the first 512 below 61,445 and reduce modulo 12,289.
  Each residue has five accepted preimages. The 64-block limit is local
  to this verifier. It fails closed if fewer than 512 samples pass.
* In the ring modulo 12,289 and X^512 + 1, compute
  `s1 = c − INTT(NTT(s2) · h_ntt)`, with pointwise multiplication.
  Four paired Cooley–Tukey passes precede a fused ninth stage, product
  and first inverse stage. Four paired Gentleman–Sande passes follow.
  Reflecting a stage gives negative inverse roots, so the code swaps
  children and reverses differences. Scale by 12,265 while consuming c.
* Center residues in [−6,144, 6,144]. Decoded s2 already lies inside this
  interval. Accept iff the sum of squares over **both** vectors is at most
  **34,034,726**. With σ = 165.7366171829776 this is
  `floor(1.1² × 2 × 512 × σ²)`. Using only 512 terms gives 17,017,363.

## Osaka measurements

Anvil 1.7.1 receipts and revm 43.0.3 agreed exactly. Each row is one
transaction. Total gas includes 21,000 plus 4 per zero byte and 16 per
nonzero byte plus execution. The EIP-7623 floor was inactive. Deployment
includes the deterministic proxy, 32-byte zero salt, 3,701 bytes of init
code and code deposit. The single runtime leaves 20,885 bytes under EIP-170.

| Input | Bytes sent | Execution | Calldata gas | Tx gas | Result |
|---|---:|---:|---:|---:|---|
| CREATE2 | 3,733 | 772,669 | 55,240 | 848,909 | deployed |
| KAT 0 | 1,716 | 1,139,805 | 27,312 | 1,188,117 | 1 |
| KAT 16 | 2,240 | 1,139,576 | 35,636 | 1,196,212 | 1 |
| Norm 34,034,726 | 1,676 | 1,139,428 | 25,808 | 1,186,236 | 1 |
| Norm 34,034,727 | 1,676 | 1,139,417 | 25,904 | 1,186,321 | 0 |

Across 100 signed KATs, revm execution ranged from 1,138,715 to 1,144,060
gas, mean 1,141,166.53. These are sample costs. Length and rejection
counts vary. The `adder profile` breakdown for KAT 16 follows.

| Compute | Copies | Control | Memory | Calls | Hash | Total |
|---:|---:|---:|---:|---:|---:|---:|
| 313,243 | 689,102 | 77,280 | 58,379 | 0 | 1,572 | 1,139,576 |

Copies includes PUSH, DUP, SWAP and POP. Hash counts the hash opcodes.
The sampling and norm loop used 140,294 gas. The forward, fused and
inverse loops used 333,944, 99,840 and 393,336 gas respectively.

The inline tables occupy 2,048 bytes (128 packed triples and 256 pairs).
The same source with external ROM used 1,706 bytes plus a 2,049-byte ROM
and cost 1,270,076 gas on KAT 16. The 1,280 EXTCODECOPY operations added
130,500 gas including cold access. The audited build uses inline data.

[Published ZKNOX figures](https://github.com/ZKNoxHQ/ETHFALCON/blob/70ba38a006fd1d4b7cb916cdc6cc13b898fe02a3/README.md#benchmarks)
are about 1.4M gas for ETHFALCON and 3.8M for SHAKE on that revision.
Their Solidity ABI takes packed 16-bit s2 and key arrays. The separately
reported experimental 340,168-gas SHAKE variant uses a partial NTT key,
a permutation helper and different compiler settings. These comparisons
give context only.

[Measure.sol](../../benchmarks/falcon512/Measure.sol) timed upstream code separately with
solc 0.8.34, via IR, 500 optimizer runs, Osaka. The gasleft deltas were
153,217 for f1600 on zero state and 2,592,627 for SHAKE-256 hash-to-point
on KAT 0 (nine squeeze blocks). These include work inside the probes.
All 512 outputs matched Node SHAKE-256. Neither probe runs in the verifier.

## Proof and tests

`adder verify` proved the following statement without ROM assumptions.

```lean
∀ cd, Adder.Runs cd Verified.code (Adder.Outcome.of (verify cd))
```

`adder audit` matched Anvil eth_getCode at
`0x9971b9e22d4392fda80ea98299f91c2fcf101223` to the literal code,
rechecked the statement and ran leanchecker on Export, seven artifact
modules and Statements. The dependencies are exactly `[propext, Quot.sound]`.
The instruction table rejected empty and INVALID-prefixed code. Two extra
audits detected a missing final byte and a flipped final bit at offset 3,690.

| SHA-256 | Digest |
|---|---|
| Runtime bytes | `7c7c5f4ebca716d966177d17054ed9350f7273ef853c40fd05f4b2f20cb16e90` |
| Theorem statement from adder audit | `1aedf142cd2ed088be1e9e5038685fe57d4f86792f4e1eb4acaf4cfd780a1dd4` |
| Full Statements.lean file | `db3283733d52804d532804a48a1269a26a497553787ded066a9b95ab77eaa7da` |

The theorem establishes runtime equivalence to the Lean function in Adder's
EVM model. Review the source, Prelude, Plain, the Call and word semantics
in Lang, and Evm. The model takes the chain hash as a parameter and omits
gas and physical resource limits. Deployment and cryptographic security
are outside the theorem. The only library edit is in the untrusted GenArr
generator. It uses the existing WordCopy.capacity_ok proof to identify
scratch just past a live array before hashing a calldata slice. Lang,
Plain, Evm and Check have a zero-line diff against `5eef71b`.

Separately, Lean checks `49^512 ≡ −1`, `49^1024 ≡ 1`, `512 × 12265 ≡ 1`
modulo 12,289 and every packed twiddle. It proves exact inversion modulo
12,289 for all inputs to a nine-level scalar NTT. The connection between
that model, polynomial multiplication and the fused loops is tested
empirically. There is no end-to-end proof against a Falcon standard.

* The pinned C generator reproduced all 100 ETHFALCON signatures byte for
  byte. Only public fields enter the tests. KAT 16 in Adder.toml derives
  from [ZKNOX](../../benchmarks/falcon512/ZKNOX-LICENSE.txt). Squared norms for KATs 0 and
  16 were 28,187,637 and 28,470,583.
* The independent radix-2 reference matched direct evaluation and inversion
  on all 512 basis vectors. revm also accepted all 512 monomial cases and
  the extreme message lengths and signed magnitudes. The two norm edges
  use s2 = 1 and a key constructed from c − s1. These are synthetic
  equations, separate from the signed KATs.
* All 44 explicit mutations failed, including changes to key, salt, message
  and s2, zero s2, invalid lengths, trailing data, unary overflow and
  negative zero. So did one-wei calls, nonzero padding and adding q at
  each of 512 key positions. In 5,000 deterministic differential cases
  against schoolbook negacyclic multiplication, 1,250 accepted and 3,750
  rejected with no disagreement. Lean also replayed four cases with
  concrete Keccak and checked exhaustion with a constant hash.

## Reproduce from the repository root

Use Lean 4.33.0, Rust 1.99.1, Node 24.22.1 and Anvil 1.7.1. The project
uses `adder build --fast` for both layouts. Generated proofs, bytecode
and measurements stay under the ignored .adder directory. The root
`make test` passed 246 tests with 11 ignored by default. The root
`make check` passed all six test and six example directories. Run the
showcase check separately as shown below.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make build
make test
make check
make -C benchmarks/falcon512 fetch
make -C benchmarks/falcon512 check
make -C benchmarks/falcon512 rom
SOLC=solc make -C benchmarks/falcon512 shake  # solc 0.8.34
```

To regenerate the signed fixtures independently, use the upstream
deterministic test generator only for test data.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
git clone https://github.com/ZKNoxHQ/ETHFALCON.git .context/tmp/p1-signer
cd .context/tmp/p1-signer
git checkout --detach 70ba38a006fd1d4b7cb916cdc6cc13b898fe02a3
cd falcon/nistfalcon
make -j1 build build/kat512int_eth
./build/kat512int_eth
cmp PQCsignKAT_falcon512int_eth.rsp ../../test/ethfalcon512-KAT.rsp
```
