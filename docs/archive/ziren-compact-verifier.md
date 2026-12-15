# Ziren CompactShrink on Osaka

> Commands using the old Ziren source directories require the [historical checkout](ziren-sources.md).

Stage f-2c covers one fixed `CompactShrink<Keccak256Suite>` profile.
The 58 Adder runtimes implement the KVE2 computation and the WHIR
arithmetic, transcript and checks. The Solidity entry and a Yul dispatcher
handle transport and call frames. **Each Adder runtime has a universal
bytecode proof. The composition and equivalence to Ziren remain unproved.**

The comparator is [ProjectZKM/OPSuccinct at f7fcb145](https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9).
Both entries expose `verify(bytes calldata proofPacket, bytes32 expectedOutputDigest)`.
They receive the same proof and the caller's expected output digest.
Neither verifier receives a proof hash or decision from the fixture.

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
| Adder raw | 206,726 | 206,852 | 3,174,224 | 10,378,619 | 13,573,843 | 23,574,708 |
| OPSuccinct zero runs | 181,514 | 181,636 | 2,835,220 | 10,790,610 | 13,646,830 | 144,547,882 |
| Adder zero runs | 181,514 | 181,636 | 2,835,220 | 10,597,083 | 13,453,303 | 23,574,708 |

Execution is receipt gas less 21,000 and ordinary calldata gas. Each
receipt exceeds its EIP-7623 floor (7,956,560 raw, 7,109,050 compressed).
Mode 3 uses a minimum run of eight zero fields and a lossless dictionary
of full hashes. The raw transaction saves 201,436 gas and mode 3
saves 193,527 gas. Identical calldata gives the same savings on execution.
These figures describe this proof. Rejection sampling and other branches
can change the cost on another proof.

`measure.sh` recorded 17,586,250 deployment gas in the upstream meter
and 5,988,458 for 34 separately deployed Adder auxiliaries. The total
includes the 23 scheduled modules, the final predicate, both dispatchers
and the address table created by the constructor. It saves 120,973,174
gas (83.69%) across the deployment transactions. A second deployment
reproduced both verification costs with 23,574,852 and 23,574,864 gas
for deployment respectively. Addresses change constructor calldata and
embedded constants.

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

Each [source](ziren-sources.md#compact-modules) builds as an independent Adder project.
The generated `Statements.lean` pins the exact byte list and checks the
axioms of the corresponding theorem, with `entry` replaced by the
indicated function.

```lean
∀ cd : Adder.Call, Adder.Runs cd Verified.code (Adder.Outcome.of (entry cd))
```

The first 23 entries partition the 35,058 KVE2 instructions. Ranges
are half-open. The remaining entries are called by the dispatchers.

| Lean entry | KVE2 range | Runtime B | Refusals | Scope |
|---|---|---:|---:|---|
| [`verifyBinding` (`Binding.lean`)](ziren-sources.md#compact-modules) | [0,319) | 5,151 | 59 | Decoded header, 20,992 canonical fields, fixed bindings, output bytes and Poseidon2 digest |
| [`verifyAbsorb` (`Absorb.lean`)](ziren-sources.md#compact-modules) | [319,892) | 1,345 | 55 | Initial Keccak transcript, public inputs, chip metadata and grinding witness |
| [`verifyStart` (`Start.lean`)](ziren-sources.md#compact-modules) | [892,909) | 1,166 | 72 | 22-bit grinding check, extension challenges and LogUp weights |
| [`verifyFractions` (`Fractions.lean`)](ziren-sources.md#compact-modules) | [909,1933) | 1,308 | 18 | 256 fraction identities, zero sum and nonzero denominator product |
| [`verifySeed` (`Seed.lean`)](ziren-sources.md#compact-modules) | [1933,2453) | 841 | 76 | Observe the fraction planes and draw eight coordinates |
| [`verifyMle` (`Mle.lean`)](ziren-sources.md#compact-modules) | [2453,3983) | 1,040 | 53 | Evaluate each 256-element plane |
| [`verifyRounds` (`Rounds.lean`)](ziren-sources.md#compact-modules) | [3983,13517) | 2,301 | 81 | 21 layers of GKR and 378 cubic sumcheck steps |
| [`verifyLink` (`Link.lean`)](ziren-sources.md#compact-modules) | [13517,13540) | 359 | 11 | Bind the line challenge and 21 trace coordinates to the chip point |
| [`verifyBus` (`Bus.lean`)](ziren-sources.md#compact-modules) | [13540,14763) | 1,397 | 43 | Recover 107 LogUp interactions using fixed selectors |
| [`verifyEndpoints` (`Endpoints.lean`)](ziren-sources.md#compact-modules) | [14763,15131) | 1,033 | 60 | Check both final LogUp planes |
| [`verifyChipset` (`Chipset.lean`)](ziren-sources.md#compact-modules) | [15131,15714) | 725 | 80 | Check chip headers, absorb observations and draw three challenges |
| [`verifyCombine` (`Combine.lean`)](ziren-sources.md#compact-modules) | [15714,17233) | 1,701 | 65 | Combine seven chip opening vectors and check the claimed sum |
| [`verifyGates` (`Gates.lean`)](ziren-sources.md#compact-modules) | [17233,18607) | 2,240 | 62 | Equality polynomial and first four chip constraints |
| [`verifyConstraints` (`Constraints.lean`)](ziren-sources.md#compact-modules) | [18607,22173) | 1,440 | 61 | Evaluate the 311 Poseidon2 residuals and the constant polynomial |
| [`verifyResidual` (`Residual.lean`)](ziren-sources.md#compact-modules) | [22173,22956) | 1,921 | 64 | Mix AIR residuals and the 376-term opening |
| [`verifySelect` (`Select.lean`)](ziren-sources.md#compact-modules) | [22956,23127) | 1,055 | 60 | Public value and selection constraints |
| [`verifyQuartic` (`Quartic.lean`)](ziren-sources.md#compact-modules) | [23127,23612) | 1,486 | 75 | 22 degree-four sumcheck rounds |
| [`verifyJagged` (`Jagged.lean`)](ziren-sources.md#compact-modules) | [23612,24203) | 873 | 73 | Bind the zerocheck result and draw ten PCS coordinates |
| [`verifyInner` (`Inner.lean`)](ziren-sources.md#compact-modules) | [24203,27380) | 1,477 | 63 | Two partial sums for the jagged opening |
| [`verifyReduction` (`Reduction.lean`)](ziren-sources.md#compact-modules) | [27380,28679) | 1,936 | 72 | 24 and 50 quadratic sumcheck rounds |
| [`verifyWalk` (`Walk.lean`)](ziren-sources.md#compact-modules) | [28679,33026) | 3,942 | 58 | Evaluate 567 weighted monomials in 49 buckets |
| [`verifyTerminal` (`Terminal.lean`)](ziren-sources.md#compact-modules) | [33026,35032) | 1,252 | 50 | 24 steps of the four-state jagged recurrence |
| [`verifyClosing` (`Closing.lean`)](ziren-sources.md#compact-modules) | [35032,35058) | 814 | 28 | Three final PCS identities before WHIR |
| [`verifyComplements` (`Complements.lean`)](ziren-sources.md#compact-modules) | — | 431 | 11 | Seven coordinate complements per call |
| [`verifyEnable` (`Enable.lean`)](ziren-sources.md#compact-modules) | — | 615 | 30 | 21 transitions per chip enable mask |
| [`verifySeries` (`Series.lean`)](ziren-sources.md#compact-modules) | — | 305 | 7 | Eight consecutive powers for chip and WHIR batching |
| [`verifyArithmetic` (`Arithmetic.lean`)](ziren-sources.md#compact-modules) | — | 1,039 | 25 | Five residuals per base ALU row |
| [`verifyConvolution` (`Convolution.lean`)](ziren-sources.md#compact-modules) | — | 1,417 | 31 | Project the extension ALU using T⁴ = 3 |
| [`verifyMix` (`Mix.lean`)](ziren-sources.md#compact-modules) | — | 393 | 7 | Poseidon2 external M4 blocks |
| [`verifyDiffuse` (`Diffuse.lean`)](ziren-sources.md#compact-modules) | — | 505 | 22 | External cross-block diffusion and residuals |
| [`verifyCubes` (`Cubes.lean`)](ziren-sources.md#compact-modules) | — | 705 | 28 | Four external S-box residuals |
| [`verifyPartial` (`Partial.lean`)](ziren-sources.md#compact-modules) | — | 1,094 | 26 | Internal S-box and linear layer inputs |
| [`verifyDiagonal` (`Diagonal.lean`)](ziren-sources.md#compact-modules) | — | 618 | 22 | Internal diagonal scaling |
| [`verifyUnpack` (`Unpack.lean`)](ziren-sources.md#compact-modules) | — | 309 | 7 | Decode eight LE128 extension values |
| [`verifyTensor` (`Tensor.lean`)](ziren-sources.md#compact-modules) | — | 321 | 7 | Scale eight low tensor weights |
| [`verifyBasis` (`Basis.lean`)](ziren-sources.md#compact-modules) | — | 423 | 15 | Eight weights for a three-dimensional cube with an optional scale |
| [`verifyJoin` (`Join.lean`)](ziren-sources.md#compact-modules) | — | 355 | 13 | Products of two five-dimensional basis entries |
| [`verifyGrind` (`Grind.lean`)](ziren-sources.md#compact-modules) | — | 174 | 6 | Absorb the batch or a quadratic and check the 27-bit witness |
| [`verifyBatch` (`Batch.lean`)](ziren-sources.md#compact-modules) | — | 471 | 25 | Initial seven-term WHIR claim |
| [`verifyStep` (`Step.lean`)](ziren-sources.md#compact-modules) | — | 482 | 15 | Check p(0) + p(1) and evaluate at the sampled point |
| [`verifyChallenge` (`Challenge.lean`)](ziren-sources.md#compact-modules) | — | 417 | 18 | One extension challenge with rejection sampling |
| [`verifyWitness` (`Witness.lean`)](ziren-sources.md#compact-modules) | — | 146 | 6 | Root or out-of-domain observation and optional grinding |
| [`verifyFast` (`Fast.lean`)](ziren-sources.md#compact-modules) | — | 398 | 10 | Four extension draws on an all-canonical window |
| [`verifySample` (`Sample.lean`)](ziren-sources.md#compact-modules) | — | 649 | 74 | Four extension draws with rejection sampling |
| [`verifyIndices` (`Indices.lean`)](ziren-sources.md#compact-modules) | — | 277 | 9 | Eight masked LE32 indices and next digest |
| [`verifyPaths` (`Paths.lean`)](ziren-sources.md#compact-modules) | — | 604 | 57 | 171 Keccak paths in six batches |
| [`verifyPowers` (`Powers.lean`)](ziren-sources.md#compact-modules) | — | 668 | 7 | Seven domain powers per call |
| [`verifyLambdas` (`Lambdas.lean`)](ziren-sources.md#compact-modules) | — | 440 | 15 | Initial interpolation weights for two lambda powers |
| [`verifyMatrix` (`Matrix.lean`)](ziren-sources.md#compact-modules) | — | 209 | 7 | Two extension multiplication matrices |
| [`verifyFolds` (`Folds.lean`)](ziren-sources.md#compact-modules) | — | 787 | 53 | Fold five initial or extension rows per call |
| [`verifyClaim` (`Claim.lean`)](ziren-sources.md#compact-modules) | — | 522 | 17 | Add weighted observations and query folds to the claim |
| [`verifyFinal` (`Final.lean`)](ziren-sources.md#compact-modules) | — | 214 | 5 | Absorb 32 coefficients and check the last witness |
| [`verifyExpand` (`Expand.lean`)](ziren-sources.md#compact-modules) | — | 381 | 13 | Spread eight coefficients into 64-bit lanes |
| [`verifyOpenings` (`Openings.lean`)](ziren-sources.md#compact-modules) | — | 475 | 52 | Check 14 final folds against the final polynomial |
| [`verifyPairs` (`Pairs.lean`)](ziren-sources.md#compact-modules) | — | 472 | 15 | Transpose two-coordinate factors for monomial queries |
| [`verifyMono` (`Mono.lean`)](ziren-sources.md#compact-modules) | — | 1,167 | 60 | Evaluate and sum one group of monomial requests |
| [`verifyAffine` (`Affine.lean`)](ziren-sources.md#compact-modules) | — | 1,985 | 61 | Equality on the randomness suffix and a five-variable MLE |
| [`verifyAggregate` (`Aggregate.lean`)](ziren-sources.md#compact-modules) | — | 151 | 17 | Check the last claim against nine affine values and four group sums |

The 58 runtimes total 56,422 B. The largest is 5,151 B. Each theorem
uses only `propext` and `Quot.sound`. The 2,132 generated certificate
refusals are additional to 116 built-in tamper checks. `adder audit`
replayed each proof with `leanchecker` against deployed code. Audits ran
in batches. Results from earlier deployments were reused only after a
byte-for-byte comparison with the final deployment. In particular, an
older Gates deployment failed the hash check after a rebuild. The updated
Gates runtime passed its own replay.

Foundry fork tests checked the [SHA-256 list (`modules.txt`)](ziren-sources.md#compact-modules)
over decoded runtime bytes, EIP-170 and the immutable code hashes on
both entries. The on-chain code hash uses Keccak-256.

These theorems connect the bytecode to ordinary Lean functions for every
call, including malformed calls. They assume Adder's EVM and hash model.
They do not prove cryptographic soundness, gas bounds, the fixed constants
or equivalence of the source to Ziren. For example, the GKR sampler
fails closed after 64 candidate draws for one extension challenge.
Equivalence to unbounded rejection sampling is unproved.

## Implementation and integration review

The [compiler patch (`opsuccinct.patch`)](ziren-sources.md#compact-modules) applies to a separate
archive of the pinned revision. The [profile (`adder_profile.py`)](ziren-sources.md#compact-modules)
checks the KVE2 program hash, the contiguous schedule and register writes.
It derives the bus and monomial selectors from the program and compares
them with the Lean tables. No stock KVE2 kernel, proof cache, query
evaluator or closing driver is deployed in the candidate.

The two LogUp planes use the last coefficient as a constant polynomial.
The MLE skips an eight-element block only after comparing every element
with that constant. GKR compares a masked first draw with canonical
little-endian point bytes and falls back to the sampler on mismatch.
The chip check evaluates 311 Poseidon2 residuals in program order. The
jagged reduction factors ten shared complements out of 567 monomials.
Grouping these terms by the first pair of basis indices gives 49 sums.

The [WHIR dispatcher (`adder_whir.py`)](ziren-sources.md#compact-modules) takes fixed offsets
from the approved wire layout. Each observation resets the unread word
count. A grinding witness consumes the first word, leaving seven for
sampling. Fast handles four extension draws when every lane is canonical.
A rejection restarts Sample from the original digest and cursor. The
five query groups have 45, 29, 21, 17 and 14 rows. The initial group
uses two roots. Powers and Folds process seven and five rows per call,
overlapping the last batch when needed. The closing calculation combines
nine affine evaluations and 112 monomial evaluations.

The first complete version cost 13,975,961 gas raw. Removing the first
multiply by one in each monomial product and batching draws reduced that
to 13,812,812. Decoding two LE128 values per word in the shared product
accumulator brought it to 13,573,843. The tower uses 128-bit lanes for
unreduced sums. In the transposed query products each extracted 64-bit
lane is bounded by four products of canonical residues.

### Entry review and limits

- The 20,876 B Solidity entry checks module count, code size and the
  ordered hash commitment at construction. It records all 58 code hashes
  and the 15,716 B Yul dispatcher's hash in immutable fields. The table
  contains a STOP followed by the scheduled addresses. The remaining
  targets are fixed at build time or supplied by the constructor.
- The entry decodes transport into a fixed buffer. Binding checks the
  decoded header, field range and public inputs before arithmetic.
  Register updates and the digest occupy a separate prefix. The caller
  supplies neither intermediate registers nor a closing claim.
- Static calls check success and return sizes. Predicate frames require
  the word one. The closing dispatcher compares the sum via Aggregate.
  The public interface can revert on an invalid packet.
- This is an implementation review and local differential test. The
  Solidity decoder, memory offsets, dispatch, constants, code generators
  and composition are trusted. There has been no independent security
  audit. The tests exercise raw and mode 3. They give no separate
  coverage claim for other upstream transport modes.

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
and refused 26 incorrect frames for the final schedule. Earlier direct
tests checked both MLE planes, a dense synthetic plane, all 21 GKR layers
together and 20 domain-power cases.

The [comparison (`compare_adder.py`)](ziren-sources.md#compact-modules) distinguishes reverts
from RPC failures. The [attestation (`attest.py`)](ziren-sources.md#compact-modules) checks both
receipts and compares chip, AIR and PCS checkpoints with the original
KVE2 interpreter, including the input vector of 311 residuals. For each
transport it compares 126 powers and 126 folds with the stock trace.
It independently evaluates the stock closing call's 121 requests using
scalar extension operations and compares all nine affine values, four
group totals and the final claim. It also checks a wrong claim.

In both deployments, each transport made 804 leaf `STATICCALL`s to
the 58 certified modules. The traces matched the schedule, including
two MLE calls, 54 bus calls and two endpoint calls. Only the WHIR
dispatcher made nested calls, ending with the entry's Aggregate module.
All 804 internal Adder frames in the raw trace replayed successfully.
All 1,608 one-byte truncations and extensions reverted. For 108 draw
cases covering every unread count, 77 took the fast path and 31 needed
the fallback. Both paths agreed with the scalar transcript.

## Replay

From the Adder root, with the release CLI and Lean library built, run
`bash docs/design/ziren-compact/replay.sh`. It reconstructs projects
under `.context/ziren-compact-replay/`, checks each SHA-256, verifies
each theorem and tests certificate refusal. The
[source staging helper (`project.py`)](ziren-sources.md#compact-modules) checks the Lean imports
before measurement and audit. For binding, absorption, openings and
monomial evaluation the default word rewrite certificates failed to
replay. The script selects the lower-level `--simplify 0` path and
regenerates the creation wrapper. The checker and trusted files are
unchanged.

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
export LEAN_NUM_THREADS=2 CHECK_JOBS=2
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

The final reports, case digests, generated contracts, Foundry assertions
and audit log are archived locally under
`.context/heldout/ziren-compact/results/final/`. The corpus files match
the earlier measurements byte for byte. `make test` and `make check`
both passed with two Lean threads and two check jobs. The local watchdog
used 6 GB per process and 9 GB for the group. Builds that reached the
limit were split or changed to use symbolic loop bounds.
The progress log is `/tmp/adder-dx/f2c/status.md`. The Lean replay is
independent of the private proof, Rust driver and local Anvil state.
