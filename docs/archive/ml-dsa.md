# ML-DSA-44 verification on Adder

Stage f-3 compares a Lean implementation with
[Fireblocks at cca262b5](https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566).
The held-out project, reference checkout, measurements and proof inputs
live under `.context/heldout/ml-dsa/` in the San Juan workspace.

**The warm seed call costs 1,162,457 gas including the address bridge.**
This saves 55,607 gas (4.57%) against Fireblocks in the same harness
and clears the requested 1,224,368 ceiling by 61,911. Direct revm gas
fell from 1,222,945 to 1,167,338. All 3,163 decisions matched in both
meters. Adder won every one of the 1,123 accepted calls by 49,820 to
102,716 gas. Of the 2,040 rejections, Adder won 1,448 and lost 592.
There were no ties in either meter.

Lean proves the 18,775-byte verifier for every modeled call with a
prepared key supplied as bytes. This leaves 5,801 bytes under EIP-170.
The public address ABI needs a separate 579-byte Solidity bridge because
the frozen model has no account code lookup. The proof excludes that
bridge, key registration and mathematical conformance to FIPS 204.

## Measured gas and deployed code

The first seven rows show individual inputs. The last three of these
show the largest rejection loss and the smallest and largest acceptance
wins by row ID. Group rows give arithmetic means
rounded to the nearest gas. The win columns count strictly cheaper
Adder calls. Both sides include every contract called through the public
ABI. The separate key data contract is common to both deployments.
The held-out project's `results.tsv` gives every measurement, including
every losing row. To see only the losses, run
`awk -F '\t' 'NR>1 && ($7>$5 || $8>$6)' results.tsv` there.

| Input or group | Calls | Fireblocks warm | Fireblocks direct | Adder warm | Adder direct | Warm wins | Direct wins |
|---|---:|---:|---:|---:|---:|---:|---:|
| seed | 1 | 1,218,064 | 1,222,945 | 1,162,457 | 1,167,338 | 1 | 1 |
| kat | 1 | 1,217,915 | 1,222,796 | 1,162,717 | 1,167,598 | 1 | 1 |
| shortKey | 1 | 1,047 | 5,928 | 883 | 3,264 | 1 | 1 |
| sig310 | 1 | 1,218,064 | 1,222,945 | 1,162,457 | 1,167,338 | 1 | 1 |
| 2868 · norm rejection | 1 | 87,580 | 92,461 | 211,342 | 216,223 | 0 | 0 |
| 3143 · closest win | 1 | 1,211,830 | 1,216,711 | 1,162,010 | 1,166,891 | 1 | 1 |
| 2326 · 8,192 bytes | 1 | 3,706,273 | 3,711,154 | 3,603,557 | 3,608,438 | 1 | 1 |
| extra accept | 18 | 1,279,986 | 1,284,867 | 1,221,480 | 1,226,361 | 18 | 18 |
| ah accept | 18 | 2,498,715 | 2,503,596 | 2,419,455 | 2,424,336 | 18 | 18 |
| at accept | 5 | 2,005,778 | 2,010,659 | 1,935,290 | 1,940,171 | 5 | 5 |
| fs accept | 800 | 1,376,318 | 1,381,199 | 1,317,389 | 1,322,270 | 800 | 800 |
| kat accept | 100 | 1,725,836 | 1,730,717 | 1,660,628 | 1,665,509 | 100 | 100 |
| kg accept | 25 | 1,218,867 | 1,223,748 | 1,162,802 | 1,167,683 | 25 | 25 |
| wp accept | 75 | 1,218,570 | 1,223,451 | 1,162,588 | 1,167,469 | 75 | 75 |
| wpc accept | 74 | 1,218,489 | 1,223,370 | 1,162,566 | 1,167,447 | 74 | 74 |
| forge accept | 8 | 1,213,094 | 1,217,975 | 1,160,803 | 1,165,684 | 8 | 8 |
| all accept | 1,123 | 1,401,087 | 1,405,968 | 1,341,735 | 1,346,616 | 1,123 | 1,123 |
| extra reject | 146 | 386,739 | 391,586 | 375,575 | 380,319 | 56 | 56 |
| ah reject | 147 | 2,236,188 | 2,241,069 | 2,165,519 | 2,170,400 | 134 | 134 |
| at reject | 115 | 2,464,396 | 2,469,277 | 2,385,774 | 2,390,655 | 115 | 115 |
| fm reject | 1,380 | 615,053 | 619,608 | 592,027 | 596,256 | 990 | 990 |
| wp reject | 101 | 602,482 | 607,289 | 614,362 | 619,095 | 52 | 52 |
| wpc reject | 131 | 733,775 | 738,599 | 732,912 | 737,678 | 81 | 81 |
| forge reject | 20 | 730,574 | 735,455 | 697,556 | 701,437 | 20 | 20 |
| all reject | 2,040 | 827,916 | 832,567 | 802,226 | 806,631 | 1,448 | 1,448 |
| all | 3,163 | 1,031,416 | 1,036,149 | 993,774 | 998,349 | 2,571 | 2,571 |

The largest loss, 123,762 gas, came from a rejected response coefficient
in Wycheproof WP109. Fireblocks checks the norm before hashing. Adder decodes the
response and the sampled challenge into one packed array, so it pays for
both hashes before detecting the same error. The seed ceiling applies
to the seed. Longer messages can cost more than 1,224,368 on either side.

| Runtime | Bytes | SHA-256 of deployed bytes |
|---|---:|---|
| Fireblocks verifier | 24,032 | `a027e4bebe4beb73ee09ba75df56da685bad2a17fab3588b052afa9f65823f8f` |
| Fireblocks Keccak helper | 21,622 | `4e5d23b7ceb7f06dcec538fb4c038f8ad04f133d46e57ea27b219a6eb68bce3b` |
| Solidity bridge | 579 | `89b09de7b19ce33a9483058d64e423a3218136dc1ce0bb6cab1053d35080f7c7` |
| Adder kernel | 18,775 | `3372f9fd84c1ddc7989722ec9279f039be7671a55a30b45619fd107a397d2db0` |

## How profiling changed the implementation

The first verified kernel (v14) cost 2,342,950 warm on the seed.
Checking hints early, stopping after 39 challenge positions and
simplifying NTT indices brought v15 to 2,173,903 warm at 10,791 bytes.
The final build (v32) spends 7,984 more bytes and saves 1,011,446 warm
gas (46.53%) relative to v15. Both totals include the bridge.

`adder profile` measured the prepared-byte kernel on the seed and
a changed challenge. The loop rows below are averages over these two
calls. Each row uses the outermost loop for that operation to avoid
double counting nested iterations. The last row is a single call and
includes the rest of the kernel.

| Gas by operation | v15 | v32 | Saved |
|---|---:|---:|---:|
| Keccak rounds across three sites | 823,230 | 343,656 | 479,574 |
| Forward NTT | 383,096 | 170,688 | 212,408 |
| Inverse NTT | 360,752 | 156,416 | 204,336 |
| Matrix product | 228,096 | 227,584 | 512 |
| Response unpacking | 125,696 | 91,648 | 34,048 |
| UseHint and encoding | 176,420 | 117,730 | 58,690 |
| Whole seed call without bridge | 2,157,935 | 1,155,741 | 1,002,194 |

The final Keccak loop costs 1,591 gas per round at each site.
That cost matters most for long messages. An intermediate build at
17,964 bytes already beat the seed but won only 1,038 accepted calls.
It lost by up to 74,697 gas at 8,192 bytes. Reordering the five theta
columns to shorten live ranges and inlining the round code at each
site brought all of the long inputs below the reference.

## What the public interface can verify

The pinned [IMLDSAVerifier](https://github.com/fireblocks-labs/evm-ml-dsa-verifier/blob/cca262b537a5ac2ee55efb427e5c61de0308e566/src/IMLDSAVerifier.sol)
accepts `verify(address,bytes,bytes)` (selector `0x5ade6633`). The first
argument points to a data contract. Both benchmarks use the same 20,545
bytes of code, consisting of a leading zero byte, 64 bytes of SHAKE256
output over the public key, four transformed public-key polynomials and
sixteen expanded matrix polynomials. The prefix is skipped. Validating
the key and the preparation procedure is a registration responsibility.
Checking the size alone cannot establish that a key is genuine.

An address by itself does not determine the answer in Adder's current
model. Two EVM worlds can supply identical calldata, value, hash function
and precompiles, yet have different code at that address. For example,
replace the seed key with an empty account and the accepting call fails.
`Adder.Call` and `Chain` in `formal/Adder/Lang.lean` cannot distinguish
those two worlds. The instruction model also lacks `EXTCODECOPY`.

The Solidity bridge in `meter/src/Adapter.sol` checks both lengths, copies
the 20,544-byte payload from offset one directly into a single ABI
buffer, and calls the Adder runtime via
`verify(bytes,bytes,bytes)` (selector `0xde8f50a1`). It maps a reverted
kernel call to false. This split preserves the external signature and
includes the bridge in both gas measurements. The kernel alone can be
called directly with prepared bytes. Fireblocks uses a separate contract
for the Keccak permutation. Adder computes that permutation inside Lean.

## Implementation

* `Prepare.lean` reads exactly 1,312 bytes offline. It decodes 10-bit
  coefficients, shifts by 13, runs the forward NTT and computes ExpandA
  by SHAKE128 rejection sampling over the seed, column and row. It packs
  eight coefficients into each word in the order expected by the
  reference. We compared all 20,545 bytes for the seed, KAT,
  a second generated key and all-zero and all-one raw encodings.
  Both 1,311 and 1,313 bytes were rejected.
* `mldsa/src/Main.lean` decodes the three tails with `Adder.Prelude` and
  passes their locations in an `Input` structure. `Keccak.lean` implements
  24 rounds on a `Lanes` structure. Each of ten words holds two rows
  of a column at bit offsets 0 and 128. Five words hold the last row.
  Multiplication by 2⁶⁴ + 1 duplicates lanes into the gaps so fixed
  shifts and masks implement rho and pi. Chi operates on both rows
  together. `Hash.lean` swaps bytes in four lanes at once and absorbs
  `tr || 00 00 || message`, samples 39 signed challenge positions with
  two bit masks and hashes the 64-byte digest followed by 768 bytes of
  encoded high bits. SampleInBall continues squeezing after a block
  runs out. The finite Lean loop rejects on exhaustion of 16,777,216
  blocks, far beyond what fits in an Ethereum transaction.
* `Decode.lean` checks the 2,420-byte signature's packed coefficients
  against the strict norm bound 130,994. It checks hint counts,
  strictly increasing positions within each polynomial and unused
  padding. It computes UseHint on four rows together and packs 32
  six-bit digits into three lanes per row.
* `Transform.lean` combines pairs of stages into four radix-four loops
  per direction. Forward words hold the four responses and challenge in
  five 51-bit lanes. A bias allows lazy sums and differences. The
  unmultiplied side is folded once per pair after the first. Inverse
  words hold four 64-bit lanes. Both directions use Shoup multiplication.
  Each 165-bit ROM entry packs three 23-bit roots with 32-bit scaled
  quotients. Forward multiplication takes the high 25 bits of each
  quotient. The inverse reuses the table in reverse order. `tables.rb`
  regenerates `Twiddles.lean` from 1753 and checks the first group,
  which is a literal in both directions. The matrix product reads the
  prepared coefficients directly from calldata.
* The opt-in `bounded_layout` manifest flag limits the search at wide
  joins and enables spill space. Release builds compare the development
  layout, loop alignment with counter fusion, and a combined trial with
  pinning, stride bounds, lanes, lazy modular arithmetic and cascade.
  The two training calls use the seed signature and a changed challenge.
  All three layouts passed the two calls. The measured winner uses
  inline code throughout.
* With bounded joins, the scheduler follows cycles through the top
  stack slot to restore loop order using SWAP1 through SWAP16. It falls
  back to the original ordering routine when it cannot find a route.
  For hot loop segments longer than 48 operations with more than 16
  stack places, it also tries scheduling by register pressure and
  spilling at depth 16. The test replays emitted instructions on all
  720 six-word permutations and checks wide and invalid layouts.
  Default code generation is unchanged.

The pinned interface implements pure ML-DSA with empty context only.
A nonempty context cannot be passed in calldata. Context-bound signatures
are rejection tests, including two signed contexts one bit apart and the
Wycheproof context cases. The offline `Prepare.expandMask` implements
the signing component separately. It reads a 64-byte seed, appends each
of four successive 16-bit nonces in little-endian order, squeezes 576
SHAKE256 bytes per polynomial and unpacks signed 18-bit samples.
`masks.sh` compared all 12,288 coefficients against the pinned Python
sampler for three seeds and counters 0, 254, 256 and 65,532. The verifier
has no signing or general context API.

## Measurement protocol

The reference's own `test_e2e_10_seed_vector_accepts_and_gas` measured
**1,226,311 gas**, exactly the constant in that checkout. All 320 tests
in 39 upstream suites passed. The requested 1,224,368 figure differs
from both this bracket and the warm bracket below.

As a cross-check, `bracket.sh` runs the high-level seed call twice in
a separate copy of the pinned test. The same compiled test uses either
the original verifier or the captured Adder runtimes selected in
`setUp`. It retains the acceptance and gas ceiling assertions and
applies the published two-sided gas band only to Fireblocks. In that
copy, Fireblocks measured 1,226,322 (11 gas above the untouched test)
and Adder measured 1,170,715. The 55,607 difference was identical to
the warm and direct differences. These single-call numbers do not
enter the corpus averages.

The build used Lean 4.33.0 and Cargo 1.99.1 on Apple silicon.
The harness in `meter/` uses Forge 1.7.1, solc 0.8.30, via IR, 10,000
optimizer runs and Osaka. It deploys the reference constructor with its
helper at `0xf160`, or the bridge with the kernel at the same address.
Each call addresses the key at `0xbeef`. For each row the harness runs
one untimed static call, then measures a second static call with
`gasleft` around the call instruction and a 32-byte output buffer. This
warms the accounts actually used and excludes caller-side ABI encoding.
The original upstream test uses a high-level call with a different
bracket. Gas is independent of key registration and deployment here.

`direct.rs` installs the captured deployed bytes in an Osaka revm
`World` and makes a fresh transaction per input. The inner accounts
start cold. As in `evmrun`, the reported gas subtracts 21,000 and
4/16 gas per zero/nonzero calldata byte from total spent. The calldata
floor can still affect very cheap rejections. `driver.sh` raises the
local block and transaction ceilings to 300 million to run long messages.
This is a measurement environment. It does not establish that all inputs
fit the live transaction limit.

Both runners require successful public calls and exact expected Boolean
words. `results.tsv` records the label, message length, decision and all
four gas measurements for every row. The corpus includes ACVP (ah, at),
KAT, ACVP key generation (kg), deterministic signatures and mutations
(fs, fm), Wycheproof (wp) and its class shards (wpc). The latter overlap
the full shards. The four key-length rows use the fixture's canonicalized
key and measured verdict. Extra cases include rate boundaries, key and
message splices, altered challenges, malformed cached fields, length
errors, norm endpoints, hint order and count errors, and all 80 padding
positions. Counts include repeats.

To cover calls outside the verification shards, `collect.sh` unpacks a
separate Git archive of the pinned commit and adds test-only logging of
the actual key code, message, signature and Boolean returned by the
public verifier. It collects 133 completed calls from 73 tests across
nine suites. The collector skips the gas assertion. Its seed
is row zero in the main corpus. After deduplication against the corpus, 28 further
inputs remain under `forge_` labels. The recorder supplies no bytecode
or gas figures to the comparison. Both meters execute the original
compiled reference and check every result against the expected word.

The resulting 3,163 rows cover the public verification vectors. In
addition, `shake.sh` checks the Lean permutation with the offline sponge
on all 656 SHAKE256 component cases in `sk` and `sr` (251 ACVP and 405
oracle vectors). All output bytes matched. These component cases,
deliberate helper-integrity reverts and out-of-gas attempts have no
public Boolean verdict to compare. The differential run fixes addresses and gas
limits, so it does not reproduce all caller or gas conditions of the
upstream suites. Only empty context is expressible. In particular, a
256-byte context length cannot be tested via this ABI.

A separate Lean test, `arithmetic.sh`, compares the packed transforms
with scalar radix-two NTTs computed from the primitive root. It checks
zeros, q − 1, alternating norm endpoints, impulses and deterministic
pseudorandom inputs. All 40,960 forward lanes matched modulo q and
32,768 inverse lanes recovered the inputs after scaling. Another 20,160
UseHint comparisons covered rounding boundaries and wraparound across
all 16 combinations of hint bits. These are finite checks outside the
universal compilation theorem.

## What Lean proves

The generated `mldsa/.adder/Statements.lean` gives the following theorem
after qualifying the name of the runtime.

```lean
∀ cd : Adder.Call, Adder.Runs cd Verified.code (Adder.Outcome.of (entry cd))
```

This covers every modeled input, including malformed calldata and
reverts. Starting at PC zero with empty stack and zeroed memory, there
exists enough interpreter fuel to reach the return words or revert bytes
specified by the Lean entry. The proof connects the Lean program to its
lowered graph, instruction table and exact runtime literal. Adder's
generator now keeps known constant-pool words across static call frames
and conditional array updates, just as it does for dynamic layouts.
Each retained word is checked on the incoming and outgoing edges by
existing rules. No changes were made to `Lang.lean`, `Plain.lean`,
`Evm.lean` or `Check.lean` relative to `1318efc`.

`adder verify` checked 44 generated proof modules. The exact guarded
axiom list for `Verified.bytecode` is `[propext, Quot.sound]`. The
instruction table rejected both empty code and code with byte zero
replaced by `INVALID`. In a separate copy, `refuse.sh` zeroed the
`REQUIRE` offsets in the plan. Generation failed at the first branch,
node 38 at PC 0. Changing the supplied first runtime byte from `0x67`
to `0xfe` also caused `adder audit` to refuse it at byte zero.

`check.rb` decoded the literals in the split artifact and in
`Statements.lean` and compared them with the release hex, the exported
Solidity constructor and both Foundry deployments. The kernel hash in
the table is common to all of them. The full `Statements.lean` file has SHA-256
`a77b0c94aedd30ce4304d79553f04ccc81f1ab96a6b0b267fec91962219fc64c`.
The separate `adder audit` against the captured deployment passed source
scanning, re-elaboration and kernel replay. Its statement hash covers
only the theorem declaration through the type, excluding the proof and
runtime literal. That hash is
`4715cf946249d0d26d7a4c3a12b4518e4b54e8c0413781655e6d99f3fc358c1e`.
The SHA-256 of the 3,163-row `results.tsv` is
`656e5402d2007539b64305fada35e5d9de2daf3cb2b45c0f48ab5451af5a17a1`.

`make test` passed with 184 tests and one ignored. `make check` passed
all six test directories and four examples, including the negative
certificate suites. Default layout selection is unchanged, so
`make rerun` was skipped.

The source program implements the verification algorithm. The theorem
does **not** prove the source correct against a mathematical specification
of FIPS 204, the SWAR lane bounds, cryptographic security, or equivalence
to the reference contract. Offline preparation, ExpandMask, key registration,
Solidity bridge, its conversion of failed calls to false, and the EVM
environment outside the model are outside the theorem. Neither gas nor
physical memory is bounded by `Runs`. In particular, a call with
insufficient gas can fail even when the modeled execution succeeds.

## Reproduction

Run from the workspace root with the held-out directory present.
Like the earlier held-out ports, the Lean project, scripts, certificates
and row-level measurements are local to this workspace. Git tracks the
compiler and generator changes, tests and documentation.
The local `.context/heldout/ml-dsa-f3.zip` can restore the project by
extracting it under `.context/heldout/`. It excludes upstream, installed
dependencies and build caches. Inside the extracted `ml-dsa/` directory,
`ruby check.rb --archive` reconciles the archived gas logs with the row
table, checks the gas thresholds and compares the runtime literals
with both deployments. This offline check uses the recorded evidence.
To rerun the benchmarks and kernel checks, use the commands below.

The watchdog in `run` samples process trees every 250 ms. Its stop
thresholds are 5,500,000 KiB per process and 8,400,000 KiB combined.
An early check overlapping layout experiments stopped at a combined
8,812,608 KiB (8.40 GiB). The final standalone `make check` peaked at
1,349,472 KiB, and the kernel audit peaked at 2,071,936 KiB. Run the
large jobs in sequence with Track A sharing the machine. Keep the Lake
build cache.

```bash
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
F=/tmp/adder-dx/f3
M="$PWD/.context/heldout/ml-dsa"
A="$PWD/target/release/adder"
mkdir -p "$F" "$M/vectors"
cp "$M/run" "$F/run"
"$F/run" cargo build --release
(cd formal && "$F/run" lake build)
cd "$M"
# Initial setup only
git clone https://github.com/fireblocks-labs/evm-ml-dsa-verifier upstream
git -C upstream checkout --detach cca262b537a5ac2ee55efb427e5c61de0308e566
(cd upstream && uv venv --python 3.10 pythonref/myenv && \
  uv pip install --python pythonref/myenv/bin/python -r pythonref/requirements.txt)
(cd upstream && "$F/run" forge test -j 2 -vv > "$F/forge.log" 2>&1)
./collect.sh
"$F/run" upstream/pythonref/myenv/bin/python vectors.py --manifest --collect
"$F/run" bash driver.sh
./measure.sh fire
ruby tables.rb
./build.sh
(cd mldsa && "$F/run" "$A" profile > "$F/profile.log" 2>&1)
./prepare.sh
./shake.sh
./masks.sh
./arithmetic.sh
./measure.sh adder
./bracket.sh
./prove.sh
./export.sh
./audit.sh
./refuse.sh
ruby check.rb
cd ../../..
"$F/run" make test
"$F/run" make check
```

The two PGO inputs are deterministic. `vectors.py --manifest --collect` writes
the manifest cases and builds the batch files from the fixture shards
generated by the reference suite. Skip the initial clone and virtual
environment setup when using the existing checkout. The direct driver
compiles the repository's runner with the ceiling adjustments in a
scratch directory. It does not patch the workspace runner or the
upstream verifier. The scripts store logs in `/tmp/adder-dx/f3/`.
