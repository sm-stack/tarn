# Stage h-1 · Compiler hardening and Foundry interop

The reference is `d885154`. All changes are outside Lean. The compiler still
emits the same proof inputs for a given layout. The existing Lean checker
and replay process remain the authority for accepting a build.

## Module boundaries

Line counts include comments, tests and blank lines, measured with `wc -l`.

| Old file | Before | New directory | Files | Total | Largest file |
| --- | ---: | --- | ---: | ---: | ---: |
| `src/codegen/structured.rs` | 7,723 | `src/codegen/structured/` | 15 | 7,957 | `mod.rs` 1,387 |
| `src/project/split.rs` | 2,682 | `src/project/split/` | 8 | 2,703 | `mod.rs` 594 |

Structured emission keeps its public entry points, plan types and candidate
comparison in `mod.rs`. Layout builds a frame, regions determine where
operations run, and branches, guards, exits and loops emit control flow.
Stack operations, moves, peephole rewrites, frame discovery, ROM placement,
memory allocation and variant selection have separate modules. The
partitioner separates frame graph construction, search, expansion, call
stubs, linking and bundle publication. Both directories have a tests module.

### MemoryMap

`structured/memory.rs` owns byte offsets. Word slots use checked
multiplication and addition. The map checks aligned, half-open ranges
for every completed layout. Its rules depend on when a region is live.

* Array kernels keep `[0, 32)` zero for guarded reads. Ordinary hash work
  starts at 32 there and at zero otherwise. A packed ROM read uses a
  dedicated word above hash scratch.
* Final output words start at zero. Terminal writes can reuse the zero
  word and hash and ROM scratch after their last use. Spills and other
  persistent values start beyond the maximum of these ends.
* Each streamed hash gets its own aligned range. Loop tables follow
  `fed_top`. A private frame respects the previous memory high-water mark.
  Sibling frames may reuse scratch when their lifetimes allow it.
* The constant pool precedes the optional 128-word parking window at
  `park_from`. Transient slots begin at `kept_from`. An inherited floor
  keeps nested allocations above the caller's reserved storage.
* Simultaneously live regions must be disjoint. The final array base
  `lo` is word-aligned and covers all scratch and table ends. Layout can
  retry when search changes that end. Gas accounting uses the actual
  extent touched so a reservation by itself costs no expansion gas.

New buffers should declare a range and lifetime here and participate in
the overlap and high-water checks.

## Pass checks and differential testing

`src/verify_ir.rs` checks parsed and shared graphs, flattened arrays,
lowered operations and frame placement. It checks dependencies in
definition order, including loop initial state and counts, so a cycle
must contain an invalid edge. It checks scalar and array operands, body
order, loop and function arities, projections, parameters, table IDs,
hash cuts, region owners, guards, required loops and result roots.
Lowered checks also cover metadata lengths, operation origins, omitted
slots, frame numbering and placement offsets. A discarded loop can have
dead inputs marked by `u32::MAX` until certificate generation diagnoses a
missing live projection. Live projections always require real inputs.

Checks run in Rust unit tests and debug builds. Use `adder build --verify-ir`
or `adder lean ... --verify-ir` for release builds. The option bypasses
project caches and reaches each compiler subprocess through
`ADDER_VERIFY_IR`. Verification errors include the pass and offending
index or region. Negative tests corrupt edges, kinds, tables, loop targets,
origins, output arity, join regions and memory intervals.

`make test` runs 100 deterministic programs by default. The generator
combines word arithmetic, modular operations, comparisons, shifts, bit
operations and CLZ with nested choices, nonempty revert data, counted
loops, conditional array writes, reads, lengths, hashes and shared calls.
The reference interpreter handles loop state and functional arrays before
rewrites and uses `FGraph::eval` for scalar operations. Every program runs
through three verified compiler configurations and four calldata vectors.
The comparison checks the revert flag and every returned or reverted byte.

The deep run covered seeds 0–999, 3,000 compilations and 12,000 revm
comparisons with no mismatches. Seed 0 exposed a layout refusal with a
single stack move. The fast configuration uses the project's development
retry settings (beam 2, five moves, swap depth 6) with simplification off.
The other two use hot search with simplification, and expansion with
forwarding. A failed compilation fails the test.

```sh
ADDER_FUZZ_SEEDS=1000 cargo test --release --test differential
ADDER_FUZZ_START=42 ADDER_FUZZ_SEEDS=1 cargo test --release --test differential
```

## Gas and bytecode gate

`src/regression/gas.json` records execution gas per case and runtime bytes
measured on `d885154`. Each limit is independent. A cheaper case cannot
hide a regression elsewhere. The test also compares workload names.
`make test` rebuilds eight projects in temporary directories with
`--fast --verify-ir`, profiling all 40 correctness cases independently
of benchmark selection. `make check` also checks the optimized high-level
builds in the project suite. Gas below is the unweighted sum of the
individual limits in each group.

| Project under examples | Fast bytes | Fast gas | Optimized bytes | Optimized gas |
| --- | ---: | ---: | ---: | ---: |
| highlevel | 247 | 729 | 246 | 704 |
| highlevel/merklePath | 345 | 2,530 | 343 | 2,269 |
| tests/fixtures/f5/pair | 72 | 257 | 72 | 257 |
| highlevel/combinators | 490 | 8,420 | 470 | 6,962 |
| highlevel/baby | 1,344 | 56,935 | 955 | 51,197 |
| tests/fixtures/f6 | 1,115 | 33,592 | 1,039 | 32,801 |
| clz | 14 | 90 | — | — |
| rom | 144 + 513 ROM | 2,968 | — | — |

The optimized Merkle column covers the three named benchmarks. Adding
the 253-gas truncated input brings the total for all four tests to 2,522.
With equal weights on successful calls, the winning layout grew by two
bytes and cost more on empty and truncated paths. Both Merkle examples
now weight empty proofs four times as often as each longer proof. This
retains the 343-byte trunk runtime without feeding reverts to PGO.

The four graph fixtures come from the straight-line and hash suites'
Lean exports. The gate compiles them with `--beam 2 --moves 3 --again 0`
and calls them with the four big-endian words 1, 2, 3 and 4.

| Kernel | Bytes | Gas |
| --- | ---: | ---: |
| mix | 831 | 957 |
| sixteen | 791 | 1,028 |
| wide | 787 | 2,083 |
| chain3 | 52 | 224 |

### Verification against trunk

`make test`, `lake build` and `make check` passed, including all six test
directories and seven example directories. The gas and size gates reported
no regressions. Optimized creation and runtime bytecode for all 17 example
projects matched the trunk builds, including the external ROM. A separate
rebuild with `--verify-ir` covered 86 low-level
runtimes. Of these, 81 matched the checked-in hex files byte for byte.
Five differed from the snapshots but matched fresh builds with the
`d885154` compiler using the same graph and flags. These were `scan-rows`
and `filter-pair` in `tests/array`, and `ask-twice`, `two-picks` and
`pick-apart` in `tests/control`. The snapshots remain unchanged.

## Workloads and ABI names

```toml
[[test]]
name = "two words"
fn = "pair"
args = [7, 8]
returns = [15, 56]

[[bench]]
name = "hot pair"
fn = "pair"
args = [3, 7]
weight = 9
```

* With any `[[bench]]` entries, only those cases supply measured PGO.
  Each contributes execution gas times its unsigned weight, default 1.
  Zero contributes no gas. The sum of weights must fit in a u64.
  A benchmark without an expectation must return successfully. It may
  instead specify `returns` or `revert` to check the result.
* With no benchmarks, PGO uses successful `[[test]]` cases. If every
  test expects a revert, all are retained. With neither list the model
  supplies the cost. `adder test` runs every correctness test. Weights
  belong only on benchmarks.
* `adder profile` reports raw gas per benchmark and weighted totals,
  or all tests including negative cases when there are no benchmarks.
  The optimizer also weights frame calls, loop costs and partition samples.
* `fn` and its alias `call` select a unique function by ABI name. The
  compiler takes the first four bytes of Keccak-256 of the canonical
  signature. A fresh build uses the ABI JSON generated from its export.
  Profiling reads the published ABI. Unknown or overloaded names fail
  with a diagnostic. Use `selector = "0x9280bddf"` for an explicit
  selector, omitting `fn`. Raw selector-free inputs still work.
  Arguments remain ABI words, including dynamic offsets and lengths.

## Foundry

`adder build` emits a Solidity interface and deployment library beside the
runtime, creation hex and ABI JSON. For project `mixed` the files are
`.adder/out/IMixed.sol` and `.adder/out/MixedDeploy.sol`. Solidity names
capitalize the first letter, replace hyphens with underscores and prefix
a leading digit with C. The interface renderer preserves ABI types and
view or pure mutability. It uses calldata for dynamic inputs, memory for
dynamic results, multiple outputs for a result list and structs for ABI
tuple components.

```sh
cargo build --release
cd tests/fixtures/f6
../../../target/release/adder build --verify-ir -j 1
forge test --root . -vv
```

The checked-in `test/Mixed.t.sol` imports both generated files and calls
`next`, `pair`, `ping`, `equal`, `words` and `echo`. Both tests passed with
Solidity 0.8.34 targeting Osaka, including empty arrays and a partial final
word. The fixture needs Forge and the pinned solc version. The Rust gate
also needs Lake and the repository's Lean toolchain.

A standalone helper uses CREATE on the compiled init code. Bundles and
external ROM use the canonical deterministic proxy and zero salt, installing
dependencies before the main contract and checking each runtime hash.
On an empty Forge chain the helper can install the proxy with the
`etch` cheatcode. Deployed code is reused only after a hash match.
The two-satellite test deploys twice, checks the address is stable, calls
the nested route and runs proof verification and audit.

```sh
cargo test --release --test project nested_satellites -- --ignored --exact --nocapture
```
