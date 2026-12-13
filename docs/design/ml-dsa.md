# ML-DSA-44 verification on Adder

Stage f-3 compares a Lean implementation with
[Fireblocks at cca262b5](https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566).
The held-out project, reference checkout, measurements and proof inputs
live under `.context/heldout/ml-dsa/` in the San Juan workspace.

**The gas target was missed.** The warm seed call costs 2,173,903 gas
including the bridge, 949,535 above the requested 1,224,368 and 955,839
above the reference in the same harness. All 3,163 decisions matched in
both Foundry and revm. Adder lost all 1,123 accepted calls and 1,824 of
the 2,040 rejections in both measurements. There were no ties. The
10,791-byte kernel leaves 13,785 bytes under EIP-170. The 887-byte
bridge is deployed separately.

## Measured gas and deployed code

The first four rows show individual inputs, including a short key blob
and a flip in signature byte 310. Group rows give arithmetic means
rounded to the nearest gas. The win columns count strictly cheaper
Adder calls. Both sides include every contract called through the public
ABI. The separate key data contract is common to both deployments.
The unrounded measurements, including every losing row, are in
`results.tsv` in the held-out project.

| Input or group | Calls | Fireblocks warm | Fireblocks direct | Adder warm | Adder direct | Warm wins | Direct wins |
|---|---:|---:|---:|---:|---:|---:|---:|
| seed | 1 | 1,218,064 | 1,222,945 | 2,173,903 | 2,178,784 | 0 | 0 |
| kat | 1 | 1,217,915 | 1,222,796 | 2,174,247 | 2,179,128 | 0 | 0 |
| shortKey | 1 | 1,047 | 5,928 | 885 | 3,266 | 1 | 1 |
| sig310 | 1 | 1,218,064 | 1,222,945 | 2,173,903 | 2,178,784 | 0 | 0 |
| extra accept | 18 | 1,279,986 | 1,284,867 | 2,319,060 | 2,323,941 | 0 | 0 |
| ah accept | 18 | 2,498,715 | 2,503,596 | 5,272,880 | 5,277,761 | 0 | 0 |
| at accept | 5 | 2,005,778 | 2,010,659 | 4,079,657 | 4,084,538 | 0 | 0 |
| fs accept | 800 | 1,376,318 | 1,381,199 | 2,555,458 | 2,560,339 | 0 | 0 |
| kat accept | 100 | 1,725,836 | 1,730,717 | 3,401,969 | 3,406,850 | 0 | 0 |
| kg accept | 25 | 1,218,867 | 1,223,748 | 2,174,274 | 2,179,155 | 0 | 0 |
| wp accept | 75 | 1,218,570 | 1,223,451 | 2,174,026 | 2,178,907 | 0 | 0 |
| wpc accept | 74 | 1,218,489 | 1,223,370 | 2,174,006 | 2,178,887 | 0 | 0 |
| forge accept | 8 | 1,213,094 | 1,217,975 | 2,172,219 | 2,177,100 | 0 | 0 |
| all accept | 1,123 | 1,401,087 | 1,405,968 | 2,615,565 | 2,620,446 | 0 | 0 |
| extra reject | 146 | 386,739 | 391,586 | 706,078 | 710,822 | 6 | 6 |
| ah reject | 147 | 2,236,188 | 2,241,069 | 4,711,530 | 4,716,411 | 0 | 0 |
| at reject | 115 | 2,464,396 | 2,469,277 | 5,189,824 | 5,194,705 | 0 | 0 |
| fm reject | 1,380 | 615,053 | 619,608 | 1,110,147 | 1,114,376 | 196 | 196 |
| wp reject | 101 | 602,482 | 607,289 | 1,147,403 | 1,152,136 | 3 | 3 |
| wpc reject | 131 | 733,775 | 738,599 | 1,369,926 | 1,374,693 | 3 | 3 |
| forge reject | 20 | 730,574 | 735,455 | 1,304,408 | 1,308,289 | 8 | 8 |
| all reject | 2,040 | 827,916 | 832,567 | 1,591,152 | 1,595,558 | 216 | 216 |
| all | 3,163 | 1,031,416 | 1,036,149 | 1,954,863 | 1,959,437 | 216 | 216 |

| Runtime | Bytes | SHA-256 of deployed bytes |
|---|---:|---|
| Fireblocks verifier | 24,032 | `a027e4bebe4beb73ee09ba75df56da685bad2a17fab3588b052afa9f65823f8f` |
| Fireblocks Keccak helper | 21,622 | `4e5d23b7ceb7f06dcec538fb4c038f8ad04f133d46e57ea27b219a6eb68bce3b` |
| Solidity bridge | 887 | `629c78a9438e1760e1cc8791eaf6cfad9ec45ba9d52d0dc16848e630162ea8d3` |
| Adder kernel | 10,791 | `a17f19c6e2186022592182c4df78d14e7a2446e34c0e70e79548209ed54f34db` |

The first verified layout used 10,693 bytes and cost 2,342,950 warm
and 2,347,831 direct on the seed. Moving the hint checks ahead of
hashing, exiting the sampling loop at 39 positions, and expressing NTT
offsets with shifts and masks saved 169,047 gas on that call. The
optimizer evaluated six passing layouts on the two configured calls.
It chose the graph with `dot` and `barrett` inlined.

In `adder profile`, the prepared-byte kernel alone used 2,157,935 gas
on the seed. Averaged over the two training inputs, the three Keccak
loop sites together account for 823,230 gas, the forward and inverse
NTT loops for 743,848 and the matrix product for 228,096. The first two
costs alone exceed the entire Fireblocks seed call. The difference
cannot be closed by eliminating the ABI bridge alone.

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
the 20,544-byte payload from offset one and calls the Adder runtime via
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
  24 rounds using a fixed rho/pi cycle. `Hash.lean` absorbs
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
* `Transform.lean` computes over 8,380,417. Each forward butterfly works
  on four response polynomials and the challenge in five 51-bit lanes.
  The code folds the high bits three times and carries lazy sums.
  The matrix product uses the cached coefficients. The inverse works
  on four 64-bit lanes with Barrett reduction. `Twiddles.lean` holds the
  roots in bit-reversed order. `tables.rb` reproduces them from 1753.
* The opt-in `bounded_layout` manifest flag limits the search at wide
  joins and enables spill space. Release builds compare the development
  layout, loop alignment with counter fusion, and a combined trial with
  pinning, stride bounds, lanes, lazy modular arithmetic and cascade.
  The two training calls use the seed signature and a changed challenge.
  Adder compares both calls on each eligible layout.

The pinned interface implements pure ML-DSA with empty context only.
A nonempty context cannot be passed in calldata. Context-bound signatures
are rejection tests, including two signed contexts one bit apart and the
Wycheproof context cases. ExpandMask belongs to signing. This verifier
does not implement signing or a general context API.

## Measurement protocol

The reference's own `test_e2e_10_seed_vector_accepts_and_gas` measured
**1,226,311 gas**, exactly the constant in that checkout. All 320 tests
in 39 upstream suites passed. The requested 1,224,368 figure differs
from both this bracket and the warm bracket below.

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
nine suites. The gas assertion runs on the original build only, and its
seed is row zero. After deduplication against the corpus, 28 further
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

`adder verify` checked 42 generated proof modules. The exact guarded
axiom list for `Verified.bytecode` is `[propext, Quot.sound]`. The
instruction table rejected both empty code and code with byte zero
replaced by `INVALID`. In a separate copy, `refuse.sh` zeroed the
`REQUIRE` offsets in the plan. Generation failed at the first branch,
node 29 at PC 0. Changing the supplied first runtime byte from `0x7b`
to `0xfe` also caused `adder audit` to refuse it at byte zero.

`check.rb` decoded the literals in the split artifact and in
`Statements.lean` and compared them with the release hex, the exported
Solidity constructor and both Foundry deployments. The kernel hash in
the table is common to all of them. The full `Statements.lean` file has SHA-256
`499acac6b135ad071d06296e66931962f932c9a35a8c2a8363449226522830c1`.
The separate `adder audit` against the captured deployment passed source
scanning, re-elaboration and kernel replay. Its statement hash covers
only the theorem declaration through the type, excluding the proof and
runtime literal. That hash is
`4715cf946249d0d26d7a4c3a12b4518e4b54e8c0413781655e6d99f3fc358c1e`.
The SHA-256 of the 3,163-row `results.tsv` is
`0f8bd1e8a8e3b562d0b96fa6ba1f55386bec90d6777f26ceb0a4ed56c7cf1585`.

`make test` passed with 183 tests and one ignored. `make check` passed
all six test directories and four examples, including the negative
certificate suites. Default layout selection is unchanged, so
`make rerun` was skipped.

The source program implements the verification algorithm. The theorem
does **not** prove the source correct against a mathematical specification
of FIPS 204, the SWAR lane bounds, cryptographic security, or equivalence
to the reference contract. The offline preparation, key registration,
Solidity bridge, its conversion of failed calls to false, and the EVM
environment outside the model are outside the theorem. Neither gas nor
physical memory is bounded by `Runs`. In particular, a call with
insufficient gas can fail even when the modeled execution succeeds.

## Reproduction

Run from the workspace root with the held-out directory present.
Like the earlier held-out ports, the Lean project, scripts, certificates
and row-level measurements are local to this workspace. The Git commit
contains the compiler and generator changes, test and documentation.
The local `.context/heldout/ml-dsa-f3.zip` can restore the project by
extracting it under `.context/heldout/`. It excludes upstream, installed
dependencies and build caches.

The watchdog in `run` samples process trees. Run the large jobs in
sequence with Track A sharing the machine. Keep the Lake build cache.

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
./build.sh
(cd mldsa && "$F/run" "$A" profile > "$F/profile.log" 2>&1)
./prepare.sh
./shake.sh
./measure.sh adder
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
