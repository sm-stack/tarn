# Stage c-7 on the Ziren monolith

> Commands using the old Ziren source directories require the [historical checkout](ziren-sources.md).

The unchanged [Lean entry (`src/Main.lean`)](ziren-sources.md#monolith) used
**11,598,892 execution gas** on the pinned raw proof, down 680,743
(5.54%) from c-6 and 1,705,855 from z-1. Mode 3 saved the same 680,743
against c-6. Raw still costs 1,018,837 more than OPSuccinct and
1,556,578 more than f-2c. Copies fell by 457,777 gas and still account
for 54.56% of raw execution.

Main is 23,367 bytes, sat_0 is 9,004 and sat_1 is 18,812. Their proof
weights are 12,033, 2,656 and 6,703 instructions respectively. Compared
with c-6, the winner adds a contract, 4,107 runtime bytes and one call.
Deployment receipts total 11,175,925 gas, up 934,733 before the optional
decoder. The planner used only the raw proof for PGO.

## Fresh Osaka runs

The [measurement record](../../benchmarks/ziren/baselines/osaka-c7.json) includes contract
addresses, sizes, deployment receipts, route counts and rejected mutations.

| Build | Mode | Execution | Transaction | STATICCALLs | Contracts | Bytes |
|---|---|---:|---:|---:|---:|---:|
| z-1 | Raw | 13,304,747 | 16,499,971 | 8 | 2 | 44,745 |
| z-1 | 3 | 13,648,337 | 16,504,557 | 9 | 3 | 45,817 |
| c-6 | Raw | 12,279,635 | 15,474,859 | 8 | 2 | 47,076 |
| c-6 | 3 | 12,623,225 | 15,479,445 | 9 | 3 | 48,148 |
| c-7 | Raw | 11,598,892 | 14,794,116 | 9 | 3 | 51,183 |
| c-7 | 3 | 11,942,482 | 14,798,702 | 10 | 4 | 52,255 |
| OPSuccinct | Raw | 10,580,055 | 13,775,279 | 57 | 49 | 658,679 |
| OPSuccinct | 3 | 10,790,610 | 13,646,830 | 57 | 49 | 658,679 |
| f-2c | Raw | 10,042,314 | 13,237,538 | 805 | 61 | 93,447 |
| f-2c | 3 | 10,260,778 | 13,116,998 | 805 | 61 | 93,447 |

| Build | Mode | Compute | Copies | Control | Memory | Calls | Hash |
|---|---|---:|---:|---:|---:|---:|---:|
| z-1 | Raw | 4,221,477 | 7,364,529 | 1,053,323 | 442,398 | 3,300 | 219,720 |
| z-1 | 3 | 4,273,532 | 7,604,361 | 1,098,281 | 446,543 | 5,900 | 219,720 |
| c-6 | Raw | 4,200,795 | 6,786,220 | 745,703 | 323,897 | 3,300 | 219,720 |
| c-6 | 3 | 4,252,850 | 7,026,052 | 790,661 | 328,042 | 5,900 | 219,720 |
| c-7 | Raw | 4,071,587 | 6,328,443 | 667,287 | 305,955 | 5,900 | 219,720 |
| c-7 | 3 | 4,123,642 | 6,568,275 | 712,245 | 310,100 | 8,500 | 219,720 |
| OPSuccinct | Raw | 3,480,250 | 5,301,194 | 1,133,991 | 330,662 | 118,204 | 215,754 |
| OPSuccinct | 3 | 3,524,194 | 5,404,998 | 1,184,900 | 342,560 | 118,204 | 215,754 |
| f-2c | Raw | 3,234,669 | 5,682,433 | 676,527 | 79,568 | 149,841 | 219,276 |
| f-2c | 3 | 3,286,491 | 5,794,125 | 727,454 | 83,591 | 149,841 | 219,276 |

## What won

| Raw trial | Contracts | Execution |
|---|---:|---:|
| Bounded, no inlining | 2 | 13,140,206 |
| 12 pairs | 2 | 12,641,995 |
| 27 pairs | 3 | 11,997,798 |
| 13-pair rollback probe | 3 | 12,747,281 |
| 27 pairs, hot scheduling | 3 | 11,652,302 |
| 27 pairs, hot scheduling and simplification | 3 | 11,598,892 |

The search found no feasible cuts for 50 or 114 pairs. Combining the
best caller subsets reproduced the 27-pair plan. It retained both
`E4.mul@Whir.mono.counted` and `E4.mul@Whir.query.counted`. The
best hot simplified cut without optional replication cost 11,701,261.
The winning star shares five functions locally across Main and sat_0,
including `E4.reverse128`, `E4.mul`, `E4.plus`, `E4.minus` and
`FS.squeeze.counted`. Both satellites expose two routes to Main. The separate three-tier tests
exercise satellite-to-satellite calls.

Comparing the 27-pair bounded and winning objects before linking, the
argument counts for `E4.reverse128`, `E4.mul` and `Fold.mul` dropped
from 2/3/3 to 1/2/2. The number of `PUSH… SWAP1` sequences immediately
before MOD/SUB/SHR dropped from 96/42/10 to 35/17/2. Each multiply
still has two such MOD sites. Both multiply frames cost 314 gas per
entry on the measured path. The 398,906 gas saved over the bounded
27-pair trial includes all changes to scheduling, lowering and placement.
These measurements do not isolate a saving for any single flag.

## How the search works

The planner sums Osaka revm execution gas over the manifest cases. Every
case must produce the declared outcome. Exact ties go to fewer contracts,
then fewer total runtime bytes. Deployment gas has no weight. The default
limit is eight contracts including Main. Each runtime must fit 24,576 bytes
or the configured smaller limit, including its own glue and literals.
`max_proof_weight` counts decoded body instructions per bin, including each
local replica and excluding generated glue. Without tests the planner
uses static costs and has no measured gas claim.

* **Placement.** A pilot counts jumps by address and PC. The planner ranks
  scalar leaf expansions by expected call savings per added byte, then tries
  successively larger aggregate budgets. It recomputes the cut after each
  export. Source names carry earlier call rates across renumbering.
* **Rollback.** For each caller, compare exclusive gas against the pilot,
  crediting removed calls at the callee's measured mean cost. One extra
  trial drops the costliest callee in each multi-leaf caller of the widest
  successful plan. Combine the best observed subsets and measure again.
  This samples marginal costs and can miss interacting improvements.
* **Scheduling.** Sum opcode gas over each frame's linked PC ranges,
  including replicas. The best bounded placement gets two more trials
  for its top 16 non-entry frames. One also tries graph-wide simplification,
  landing and lane rewrites with their matching Lean witness. Within a
  lowering, compare whole schedules, carrying the winning plan, memory
  footprint and relocations together. The hot search uses shapes, deeper
  beams, pinning, turn alignment, counter fusion, immediate offsets and
  read scheduling. Leaf frames up to 256 bytes get beam 128 and six moves.
* **Word leaves.** The hot array lowering omits the cursor for a scalar
  leaf that needs no scratch. Such frames must be local. The emitter moves
  a literal under a preceding expression to remove `SWAP1` before `MOD`,
  `SUB`, `DIV`, `SHL` or `SHR`. It adjusts crossed DUP indices and stops
  at unsupported operations, control boundaries or DUP16 overflow.
* **Replication and DAGs.** The planner can place a stateless leaf smaller
  than 2,048 bytes in every calling bin, charging it once per bin. It tries
  shared and replicated layouts, plus mandatory local copies for cursor-free
  leaves. It orders the graph of contracts, rejects cycles, and tries
  coalescing hot paths as well as contiguous topological groups. Linking,
  CREATE2 deployment and proof generation start with the last satellite.
  Intermediate route proofs use the downstream code pins on the same chain.

The planner measures a shortlist of cuts for each layout. It makes no
global optimality claim. For the search bounds and proof interfaces see
[automatic partitioning](../design/auto-partitioning.md).

## Proof generation

The experimental layouts exposed several proof constraints. Scalar
rewrites must preserve failure and respect the bounds available on Lean
naturals. A satellite receives arbitrary payloads, so it cannot assume
its caller's literal array length. The caller can use only result bounds
justified at the stub. The length proof uses `aroot_len` to strip writes
and `retained_ok` to trace a borrowed input through a loop.
Equal words saved under a loop need distinct slot identities, and even a satellite that allocates nothing can have live
spills across calls. A word endpoint that allocates a private array must
start its layout at the wrapper's cursor. The result proof uses `den_regs`
to discard the private layout on return.
The optimizer checks linked trace generation before accepting either hot
trial. The kernel checks the winner separately.

`adder verify` and `adder audit` passed with only `[propext, Quot.sound]`.
The final theorem assumes both satellite code pins. The audit ran
`leanchecker` sequentially on `Planned`, all 230 generated modules
(15 for sat_0, 33 for sat_1 and 182 for Main) and `Statements`. Both
built-in tamper checks passed. The external script rejected 12 changes
to runtimes, addresses, hashes, sizes, manifest contents or the supplied
Main.

The four trusted files have zero changed lines relative to `318f68c`.
The reader evaluates closed values through Lean's kernel reduction and
typed configuration reader. The forbidden-token scan found no matches in
the formal or generated Lean sources.

The build took 1,140.3 seconds and verification took 1,135.3 seconds.
The audit took 767.0 seconds. Sampled per-process RSS peaked at 3,815 MiB
for the build, 4,971 MiB for verification and 2,094 MiB for the audit.

| SHA-256 input | Digest |
|---|---|
| Main runtime | `d18d107b3e3ea711f15bcb0ce5b90af1886c5ac0c049fe27530ffb5e9f74876d` |
| sat_0 runtime | `ce4e5970e86431a0156fb77c096e43769805beddcca1e59fe3bd61e766c0bc4b` |
| sat_1 runtime | `a7698d1d5cc8d568c12a635825469eacf11f39a1decc0943ab50e68347bd6aa3` |
| Theorem statement | `c736ff814d639a33caa37783ed26fde96290e8aa08d34b5984bb767170a8da97` |

## Measurement and regression checks

Each build used a separate fresh Osaka Anvil. Execution is receipt gas
minus 21,000 and calldata gas. All receipts exceed the EIP-7623 floor.
Replaying the deployed bytecode in Osaka revm gave the same execution
total in every row. The call tracer counts nested calls. Copies includes
PUSH, POP, DUP, SWAP and copy instructions. Calls counts opcode overhead,
with child execution charged to its own opcodes. Compute is the remainder.

Sizes sum deployed runtimes. The manual f-2c build has 58 modules and
three children. Adder mode 3 adds a 1,072-byte Solidity decoder outside
the Lean theorem. Its forwarded calldata matched the raw input byte for
byte. Each of the three Adder versions reverted on 16 raw and eight
mode 3 mutations. The reference runs used the valid inputs only.

`make test` passed 247 active tests. `make check` passed all ten test
and example directories, including the opcode comparison and the Lake
build. Nine separately selected integration tests passed. The five new
ones build, verify, audit and replay both replication layouts and three
DAGs. They corrupt the last satellite and require rejection. One DAG
sends an array allocated in the intermediate satellite to a downstream
transform. All six changed Lean modules passed separate kernel replay.

The five release fixtures passed build, profile, verify, audit, tamper
checks and kernel replay. These are single-contract results across the
merge and c-7 together. The two columns preserve manifest case order.

| Fixture | c-6 execution | c-7 execution |
|---|---:|---:|
| mix | 4,420 / 4,420 | 4,417 / 4,417 |
| routes | 109 / 105 | 106 / 102 |
| starter | 84 / 59 | 81 / 56 |
| ML-DSA v15 | 1,674,408 / 1,674,731 | 1,674,393 / 1,674,716 |
| ML-DSA v32 | 1,138,211 / 1,138,536 | 1,138,190 / 1,138,515 |

## Reproduction

Follow the [Ziren fixture instructions](ziren-monolith.md#replay) for
the inputs, tool versions, and reference directories. Set `Z1` and
`C6` to archived `.adder/out` directories for the respective builds.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
export RUST_MIN_STACK=33554432 PYTHONDONTWRITEBYTECODE=1
mkdir -p .context/tmp
export TMPDIR="$PWD/.context/tmp"
A=$PWD/target/release/adder
D=$PWD/docs/design/ziren-monolith
base=$PWD/.context/heldout/ziren-compact
P=$(mktemp -d "$TMPDIR/c7.XXXXXXXX")
cargo build --release --workspace
python3 "$D/project.py" "$P" --proof "$base/proof"
(cd "$P" && "$A" build && "$A" profile && "$A" verify && "$A" audit)
python3 "$D/tamper.py" "$P" --adder "$A"
python3 "$D/measure.py" "$P" --solc solc --proof "$base/proof" \
  --stock "$base/baseline" --manual "$base/recheck.8GMJWTyK" \
  --z1 "$Z1" --c6 "$C6"
cargo test --release --test project nested_ -- --ignored --test-threads=1
make test
make check
```
