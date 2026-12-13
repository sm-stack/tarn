# Ziren CompactShrink on Osaka

Stage f-2c is a **mixed verifier** for one `CompactShrink<Keccak256Suite>`
profile. Fifteen Adder runtimes have universal bytecode proofs. The entire
transaction fits the Osaka cap and costs slightly less than the pinned
Solidity/Yul build. **The end-to-end Lean port remains incomplete.**

The comparator is [ProjectZKM/OPSuccinct at f7fcb145](https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9).
Both entries implement `verify(bytes,bytes32)`. Both receive the same
proof and the caller's expected output digest. No proof hash or decision
from the fixture is supplied to the verifier.

## Receipts

The two Anvil runs use solc 0.8.30, Osaka, ordinary code size checks and
a 16,777,216 gas limit on the verification transaction. Anvil rejected a
transaction over the cap. The run compared the entire ABI input from
each transaction with the other entry's input, including the selector,
length and padding. Each successful receipt was followed by an
`eth_call` returning the word 1.

| Entry and transport | Packet B | ABI B | Calldata gas | Execution gas | Tx gas | Deployment gas |
|---|---:|---:|---:|---:|---:|---:|
| OPSuccinct raw | 206,726 | 206,852 | 3,174,224 | 10,580,055 | 13,775,279 | 144,547,882 |
| Mixed raw | 206,726 | 206,852 | 3,174,224 | 10,480,208 | 13,675,432 | 93,934,871 |
| OPSuccinct zero runs | 181,514 | 181,636 | 2,835,220 | 10,790,610 | 13,646,830 | 144,547,882 |
| Mixed zero runs | 181,514 | 181,636 | 2,835,220 | 10,690,761 | 13,546,981 | 93,934,871 |

Execution is receipt gas less 21,000 and ordinary calldata gas. Each
receipt exceeds its EIP-7623 floor (7,956,560 raw, 7,109,050 compressed).
Mode 3 uses a minimum run of eight zero fields and a lossless dictionary
of full hashes. Its 99,849 gas saving and the raw saving of 99,847 gas
apply to this fixture. Other proofs can take different branches.

Deployment includes the table, proof cache and closing driver created by
constructors. The mixed deployment used 92,642,190 gas in the stock meter
and 1,292,681 gas for eight separately deployed auxiliaries. This saved
50,613,011 gas (35.01%) with the same total count of 49 contracts. The
mixed entry is 9,619 B and its largest scheduled runtime is 23,414 B.
A second deployment used 93,934,907 gas with different addresses in
constructor calldata. Both verification receipts reproduced exactly.

## Statement and provenance

The supplied prover finished its shrink computation and exited before
export because the guest returned an empty public stream. For the
bundled guest, the recovery driver serialized the string `hello world`
with bincode. It checked all 32 compressed commitment elements against
the hash of those 19 bytes before shrinking. The unmodified Ziren
`verify_shrink_with` check then passed. The driver saved the proof,
application key and public values for replay. The comparison uses the
resulting `--derived` packet on both sides. The locally derived verifier
key and program still require independent approval before production use.

| Item | Digest |
|---|---|
| Guest ELF SHA-256 | `46a55000841716edcbecb44ec2460d8bf3206e4ffe1cede9a213e74e6e022cf6` |
| Raw packet SHA-256 | `3c1956176355f969d4be61c99d43448a4e3b957f7b3677d545c88c99f2c264aa` |
| KVE2 program Keccak-256 | `3690663e35f0b4fd054c87befaecca4ffba28103d6cb490e0033f1023afa1e96` |
| Expected output | `9fbc31964e86c79e0e3fffbcf8afafcedfbdd2a9e189cf93bdc608df5bcaa0a8` |
| Raw ABI SHA-256 | `b751006a076add2f541de6e265cf2f7e845e11641c385bbc927dba2c53623361` |
| Mode 3 ABI SHA-256 | `f953e380eb33c96d1150cf29bda5145f3765d16a1a002eee77d7958f95ff02af` |

## What Lean checks

Each [source](ziren-compact/) builds as an independent Adder project.
The generated `Statements.lean` pins the exact byte list and checks the
axioms of the corresponding theorem, with `entry` replaced by the
indicated function.

```lean
∀ cd : Adder.Call, Adder.Runs cd Verified.code (Adder.Outcome.of (entry cd))
```

| Entry | Runtime B | Generated refusals | Scope |
|---|---:|---:|---|
| `verifyBinding` | 5,151 | 59 | Decoded header, 20,992 canonical fields, fixed bindings, 32 output bytes and the Poseidon2 public digest |
| `verifyAbsorb` | 1,345 | 55 | Keccak transcript prefix, public inputs, commitment conversion, chip data and witness |
| `verifyStart` | 1,166 | 72 | Initial 22-bit grinding check, four extension challenges and LogUp weights |
| `verifyFractions` | 1,308 | 18 | Cross-multiply 256 LogUp fractions, require zero sum and nonzero denominator product |
| `verifySeed` | 841 | 76 | Absorb 8,192 bytes of fraction data and draw eight extension coordinates |
| `verifyMle` | 1,040 | 53 | Evaluate each 256-element plane at the sampled point |
| `verifyRounds` | 2,315 | 81 | GKR layers 0–20, 378 cubic sumcheck steps, challenge sampling and final reductions |
| `verifyComplements` | 431 | 11 | Three batches of seven trace-coordinate complements reused by chip constraints |
| `verifyPaths` | 604 | 57 | Six batches of 171 total Keccak Merkle paths, with exact frame lengths and bounded indices |
| `verifyPowers` | 668 | 7 | Fixed-domain generator powers for the five WHIR query sets |
| `verifyLambdas` | 440 | 15 | Transpose initial interpolation weights for two lambda powers |
| `verifyBasis` | 423 | 15 | Eight multilinear weights for a full cube or one half of a cube |
| `verifyMatrix` | 209 | 7 | Two multiplication matrices over the degree-four extension |
| `verifyFolds` | 787 | 53 | Fold five initial or extension rows against shared weights |
| `verifyOpenings` | 475 | 52 | Compare 14 final folds with the evaluations of the 32-coefficient polynomial |

The proofs use only `propext` and `Quot.sound`. The 631 generated refusals
are in addition to two built-in tamper checks per module. For every
runtime, `adder audit` replayed the proof with `leanchecker` and compared
the bytes read from Anvil with the theorem literal. Foundry fork tests
checked the [SHA-256 list](ziren-compact/modules.txt), EIP-170 and all 15
immutable code hashes on each entry. SHA-256 is over decoded bytes.
The EVM code hash checked by Solidity is Keccak-256.

These theorems connect the bytecode to ordinary Lean functions for every
call, including malformed calls. They assume Adder's EVM and hash model.
They do not prove cryptographic soundness, gas bounds, the fixed constants
or equivalence of the source to Ziren. For example, the GKR sampler
fails closed after 64 candidate draws for one extension challenge.
Equivalence to unbounded rejection sampling is unproved.

## Integration and remaining work

The [patch](ziren-compact/opsuccinct.patch) and [profile](ziren-compact/adder_profile.py)
pin the KVE2 program. Seven Adder modules in the schedule replace its first
13,517 instructions. The half-open ranges are [0,319), [319,892),
[892,909), [909,1933), [1933,2453), [2453,3983) and [3983,13517).
The driver invokes the MLE code once per plane. The MLE subtracts the last
coefficient as a constant polynomial, skips blocks whose eight values all
equal that constant and adds it back once. This avoids assuming anything
about the length or contents of a padding suffix.

The GKR frame contains both evaluations, eight coordinates, the digest
and unread word count before the round data. The result contains the
numerator, denominator, line challenge, digest and unread word count.
The entry obtains 21 more live complements from three calls to the
complements module. The proof cache now loads 1,546 operands instead of
3,808. Both the new call boundaries and reduced cache are included in
the gas comparison.

The WHIR tail calls seven more Adder modules. The first set of 45 queries
uses seven pairs of base values and one zero-weight pair. Later queries
use eight or sixteen extension elements. Each transposed matrix row fits
four canonical 32-bit coefficients in lanes spaced 64 bits apart, so
the dot product is below 2^64. The powers and folds modules return seven
and five results per call respectively. A partial final batch overlaps
the preceding one. The harness compares every batch with the original
Solidity return data, including overlaps. Each transport matched all
126 powers and all 126 folds. The native query evaluator was removed
from the deployed closing contract.

The constructor checks an ordered kernel commitment and 15 immutable
Adder code hashes. Calls are static, with return size checks and exact
success words for predicates. Adder code totals 17,203 B across the
15 runtimes. The entry still decodes transport and manages frames.
There are **28 native kernels** in the 35-entry schedule. They cover the
remaining LogUp and chip identities [13517,15711), zerocheck and AIR
[15711,24192), and jagged PCS [24192,35058). The native WHIR tail retains
its transcript, grinding, claim updates and closing constraints. The
entry, generator, cache and remaining native code have no Adder proof.
The Solidity integration has had no independent security audit.

## Decision comparison

| Transport | Calls | Both accepted | Both rejected | Disagreements |
|---|---:|---:|---:|---:|
| Raw | 435 | 14 | 421 | 0 |
| Zero runs | 439 | 14 | 425 | 0 |

The corpus includes range boundaries, profile and output changes,
paired output and commitment substitution, application and recursion
digests, transcript and grinding inputs, all GKR layers, chip openings,
zerocheck and reduction polynomials, WHIR folds, leaves, siblings, final
openings, truncations, suffixes and malformed transport commands.
One original packet and 13 mutated controls per transport were accepted.
The controls change seven local cumulative sum slots and six slots in
the jagged and preprocessed original commitments. Ziren also accepted
those mutations. They are excluded from the negative counts.

The native Rust checker took 432 raw cases with the fixture's fixed
output. It accepted 14, rejected 377 during verification and rejected
37 in decoding. Four zero-denominator cases panicked on inversion.
Both EVM entries rejected all four. The 428 explicit Rust decisions
matched the EVM results. The comparison establishes agreement on the
corpus only. The upstream Foundry suite passed 59 tests and the compiler
suite passed three. Direct path tests accepted six batches and refused
42 mutations. Constructor simulation accepted the ordered deployment
and refused 38 incorrect frames. Direct tests checked both MLE planes,
a dense synthetic plane, all 21 GKR layers together and 20 domain-power
cases. The [comparison](ziren-compact/compare_adder.py) distinguishes
reverts from RPC failures. The [attestation](ziren-compact/attest.py)
also checks receipt gas, return values and deployed bytes. It replayed all
104 internal Adder calls from the raw receipt, compared every result and
confirmed reverts on 208 one-byte truncations and extensions.

## Replay

From the Adder root, with the release CLI and Lean library built, run
`bash docs/design/ziren-compact/replay.sh`. It reconstructs projects
under `.context/ziren-compact-replay/`, checks each SHA-256, verifies
each theorem and tests certificate refusal. For binding, absorption and
openings the default word rewrite certificates failed to replay. The script
selects the lower-level `--simplify 0` path and regenerates the creation
wrapper. The checker and trusted files are unchanged.

The private fixture and pinned checkout live under
`.context/heldout/ziren-compact/`. The following commands use the
existing proof, local Python environment, pinned solc and a disposable
Anvil instance. Start Anvil only if the test node is absent. Reuse
existing stock receipts on the same node when available.

```sh
anvil --host 127.0.0.1 --port 18947 --hardfork osaka --enable-tx-gas-limit \
  --gas-limit 60000000 --no-request-size-limit --silent
```

In a separate shell, from the repository root, run the following.

```sh
export LEAN_NUM_THREADS=3 CHECK_JOBS=2
export PATH=/tmp/adder-dx/f2c/venv/bin:$PATH
export SOLC=/tmp/adder-dx/u3/forge/home/.svm/0.8.30/solc-0.8.30
bash docs/design/ziren-compact/measure.sh
```

The command reuses the clean stock build and receipts in this workspace.
Pass `--stock` to rebuild and measure the stock contracts on a fresh node.
The candidate is built in a separate archive of the pinned revision.
The first output line names the run directory. Run
`bash docs/design/ziren-compact/audit.sh RUN_DIRECTORY` to compare
the deployed bytes to each Lean theorem with kernel replay.

The original reports, case digests, Foundry assertions and audit log
are archived locally under `.context/heldout/ziren-compact/results/`.
The progress log is `/tmp/adder-dx/f2c/status.md`. The Lean replay is
independent of the private proof, Rust driver and local Anvil state.
