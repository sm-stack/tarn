# Testing the compiler and project workflow

Each check answers a separate question. A Lean theorem relates bytecode
to a specification. Executing that bytecode tests agreement with an EVM
implementation. A negative test checks that the intended failure is
detected. A gas comparison measures the selected workload.

## Choose a gate

Run these from the repository root. The default Rust tests need neither
Lean nor Forge. Install Lean v4.36.0 and Foundry for the full CLI suites.

| Command | Coverage |
| --- | --- |
| `cargo test` | Fast Rust tests in the root crate |
| `make test-units` | The same tests in release mode |
| `cargo test --lib --quiet` | Library unit tests |
| `cargo test --release --features project-tests --test project --no-run` | Compile project integration tests |
| `make lean` | Build the formal library and imported proof tests |
| `make test` | Release workspace tests including the CLI suites |
| `make test-project` | Non-ignored tests in the project integration target |
| `make test-ci-units` | Workspace tests outside the project target, plus the Smith slice |
| `make rules` | Build, test, compare opcode tables and check rule suites |
| `make check` | Rules, the example Makefiles, `benchmarks/erc20` and the tutorial |
| `make check-morpho` | The build and the proofs of `benchmarks/morpho-blue`, outside `make check` |
| `make check-seaport`, `make audit-seaport` | The build and the proofs of `benchmarks/seaport`, and with its audit, outside `make check`. The nightly runs the audit and compares it with the original |
| `make check-bridge` | The [EthLib bridge](../../bridges/ethlib/README.md) and its examples, built and replayed |
| `make check-ethlib`, `make check-ethlib-glamsterdam` | `tarn audit --ethlib` on the small stateful projects. CI runs both at night, with `make check-ethlib-mutants` |
| `make check-ethlib-morpho`, `make check-ethlib-morpho-glamsterdam` | The same on `benchmarks/morpho-blue`. No job runs them |
| `make check-tutorial` | Each command of the stateful tutorial in the user guide |
| `make check-tx` | The stateful projects alone, without Rust unit tests or examples |
| `make check-scout` | What the scout says of each stateful project that is built beside the full search. CI runs it on the small ones and the nightly on the large ones |
| `make check-smith` | The generated methods of [the ledger](../../tests/smith/ledger.txt), at night. `make test-ci-units` runs a slice of it |
| `make check-smoke` | Ignored smoke tests excluding the tutorial and EthLib invariants |
| `make rerun` | Re-run layouts against previously exported graphs |

The root Makefile discovers example and test Makefiles.
`tests/fixtures` has its own driver reached from the high-level example.
Per-directory check logs go under `target/check`.
A rerun needs the exported graphs left by regeneration.

The `project-tests` feature enables three integration targets. `project`
exercises the CLI, `regression` builds real projects with Lean and Forge,
and `differential` runs a Rust CLI search with a default 60-second budget.

## Project smoke tests

[smoke.rs](../../src/project/smoke.rs) is the Cargo integration target
`project`. The ignored cases exercise the release CLI, Lake, revm and
where needed Forge. Install the pinned toolchain before timing the suite.

`make check-smoke` builds the shared library once through `lean`.
The project tests use `CHECK_JOBS` workers (default 2). The Cargo invocation
sets `CARGO_BUILD_JOBS=2` and `RAYON_NUM_THREADS=2`.
Set those variables in the parent shell to apply them to the prerequisite
as well. The thread setting applies per process.

Each directory in the queue of `make check` is built with `TARN_STRICT_TRIALS=1`, so an
internal error in a trial or a refusal that a proof generator does not expect
fails it. In a stateful project that is code which the checker does not follow.
`src/project/faults.rs` has an optimizer fail at each call of such a build.
The queue also searches the log of each for `Not the cheapest layout`,
since an expected refusal leads to a dearer layout in a strict build as well.
The source that is meant to take one, `handed` in `tests/fixtures/control-arrays`,
is built by a test of `src/regression.rs`.

Run an individual test after building the library.

```sh
make lean
cargo test --release --features project-tests --test project -- \
  --exact low_level_commands_refuse_bad_arguments_without_a_panic
```

Check the number of tests that ran. An exact filter that matches
nothing can exit successfully. Use the full module path.

The following test names are also interfaces used by example Makefiles.

| Exact test | Owner | Work |
| --- | --- | --- |
| `highlevel_frontend` | [High-level examples](../../examples/highlevel) | Five projects and refinement checks |
| `osaka_clz` | [CLZ](../../examples/clz) | Full differential and Solidity comparisons |
| `osaka_rom` | [ROM](../../examples/rom) | Full deployment and table comparisons |
| `lifecycle::the_tutorial_works_to_the_letter` | `make check-tutorial` | The tutorial's commands and code as they stand in the guide. Of the vault at its end it runs `tarn check` and compares the rest with `examples/vault/Makefile` |

Smoke excludes those four by name. `osaka_features` checks fast CLZ
and EXTCODECOPY execution, ROM length and rejection of mismatched bytes.
The typed, mixed-return and region fixtures still exercise CLI behavior.

## Generated methods and the ledger of gaps

[smith.rs](../../src/smith.rs) makes small stateful methods from four axes: what
a method holds in memory (9 atoms), how it goes on (8), what it does while that
is still needed (9) and where the count of its loops comes from (4). Every pair
of atoms of two axes is in some case. Six more cases are picked at random, always
the same ones, and eleven are patterns of real contracts that the axes do not make.

| Stage | Question | Cases |
| --- | --- | --- |
| O1 | Does `contract` read it? | all |
| O2 | Is there a layout that the checker follows? | those read |
| O3 | Does the kernel prove `tarn build` of it in less than 4,000 MB? | those with `rss:` |
| O4 | Does the code do what the atoms say, for seven counts? | those with `rss:` |

The expected answer of O4 comes from the atoms in Rust and not from the Lean
source. It covers the result, the logs, the calls and all of the storage, with
the slots that no case writes.
[ledger.txt](../../tests/smith/ledger.txt) has a line for each case:

- `proves` alone means O1 and O2. No kernel has checked that case.
- `proves rss:<MB>` means all four. The peak is that of the build of up to four
  cases together, so it is no figure of one method.
- `refused:<message>` is what the reader, the export or the search for a witness
  said, without the state of the stack. The head of the file counts the causes.
- `inherent:R2:<message>` is a limit that the design keeps.

Only what the reader, the export, the checker or the optimizer's exit code 1
refuses is a status, as in a build. A panic, a crash, a file that is not there
or a message that no cause in `CAUSES` knows fails the test. A change that words
a refusal anew gives it a cause there. The cases with `rss:` stay with O3 and O4
when others start to prove, and a run fails that leaves one out.

A case that proved may not be refused later. Where one is, the test puts the
first atom of each axis in place of the others and names the fewest atoms that
are still refused. Those first atoms are `word`, `seq`, `sload` and `literal`, and
one that causes the refusal itself is not named. A change that lets more cases
prove runs `make smith-ledger` and commits the file. `make smith-show
SMITH=table/for` prints the source of the cases with that in their names.

A `refused` says that one source has no code. It does not say that no other
source for the same behavior has one.

## Isolation

Each worker owns its temporary project, manifest, generated modules,
case files, output bytes and Forge project. A fixture copied into a
temporary directory needs a Lake dependency on Tarn. Copy additional
source modules and data files if a fixture begins to use them.

Treat the imported formal build as read-only during a smoke run.
Add new imports to the prebuild before allowing concurrent use.
Ordinary tests that can run without the prerequisite retain their
shared Lake guard. A process-local mutex cannot coordinate two separate
Cargo invocations.

To check isolation, run a small set of exact cases with four workers.
Compare the files and modification times in the shared package before
and after. Inspect failure logs for shared paths and lock waits.
Never depend on a generated artifact left by another test.

## Project coverage

| Case | Evidence |
| --- | --- |
| `projects::router` | Initialization, doctor, routing, audit mismatch and Solidity calls |
| `projects::field` | Straight witness and supplied runtime bytes |
| `projects::records` | Imported helpers, records and source locations |
| `projects::dynamic` | Dynamic arguments and malformed inputs |
| `projects::array` | Array lowering and length diagnostics |
| `projects::guard` | Guard elimination, early return and cascade proof |
| `highlevel_types` | Typed fixtures, library selection and missing equations |
| `highlevel_returns` | Mixed ABI results and damaged exits |
| `region_return` | Return encoding after region operations |
| `mixed_static_returns` | Different static return widths |
| `borrowed_array_results` | Lifetime of arrays across calls |
| `view_frames` | Calls represented through views |

Keep separate assertions for the rejection reason and the exit status.
A missing compiler executable must never count as a rejected program.
For user-facing errors check the diagnostic code, location and suggested
fix where stable.

The Rust layout uses [site.rs](../../src/site.rs) to report
`TARN_SITE unit=<u> node=<n> pc=<p>` before a diagnostic. Unknown values
appear as `?`. Unit 0 is the entry and unit `b+1` is body `b`.

## What a setting is worth

The price of the workload ranks the layouts. It is a sum, so one case can get
dearer while it falls, and a `[[test]]` beside a `[[profile]]` is in no sum. To
take a setting out of a manifest asks for more: no case may cost more. A build
leaves what that needs in `out/<name>.costs.json`
([costs.rs](../../src/project/costs.rs)): for the cheapest layout of each plan and
for the one taken, the gas of every `[[test]]` and `[[profile]]`, the bytes of each
contract, the gas of deployment and whether a proof was refused. Under
`discarded` is a [set of frames](reader.md#a-set-that-no-one-asked-for) that was
tried beside the manifest's, and why it was not taken. The record is written
after the search and changes nothing that the search chose. The record is of the
manifest that the build read. `--proof-only` does not run the cases again.

[gate.rs](../../src/regression/gate.rs) compares two builds. It fails where

- a case returned and costs any more, or reverted and costs over 16 more;
- a case halted, answered wrongly or is missing in either build. It has no gas in
  the record, and never a zero;
- a case has another input under the same name, or there is no case at all;
- the bytes of the later build have no proof.

It says nothing of a path that no case takes. The methods that no case calls are
under `uncalled`. Sizes, satellites and deployment are printed and not held to
anything. Build both projects with their proofs, then

```sh
TARN_BEFORE=<dir> TARN_AFTER=<dir> cargo test --release --features project-tests --test regression -- \
  --ignored --exact one_build_may_stand_for_another --nocapture
```

`gas_ratchet_and_foundry` holds its projects to `src/regression/gas.json` by the
same record. `the_costs_of_every_case_on_both_sides_of_the_frame_limit` builds 32
and 33 frames.

## Proof and cache regressions

- `cached_build_and_proof_replay` distinguishes reused build products
  from a newly checked proof.
- `a_build_takes_the_cheapest_layout_that_has_a_proof` builds `handed`, whose
  cheapest layout `GenArr` refuses, and has the next one proved, taken again from
  the cache and audited. `a_bundle_without_a_proof_leads_to_the_next` does it for
  a bundle with a `lake` that refuses the first one.
  `a_pilot_past_the_shortlist_is_checked_and_wins` is the same for the cuts of a
  bundle, up to the workload.
- `a_proof_takes_the_frames_of_the_bytes` edits `frames` in the manifest after a
  build and has the same bytes proved and audited. The tests of
  [plan.rs](../../src/project/plan.rs) read each plan back from its record and
  hold `[]` apart from a list that is missing.
- `proof_shards_are_siblings` checks the dependency structure of generated
  modules. `scalar_chain_kernel_replay` checks replay through a long chain.
- `bounded_continuation_proofs` exercises large continuations against
  prebuilt imports.
- `scalar_inline_certificate_binds_actual_arguments` protects the link
  between an invocation and its argument values.
- `optimizer_jobs_preserve_release_sha256` compares selected bytes across
  worker counts.

[Cache keys](../../src/project/cache.rs) include the executable, manifest,
input file contents, sources and library fingerprint.
Change a file's contents without changing its path to exercise invalidation.
A cache hit cannot substitute for statement checking or kernel replay.

- `a_comment_edit_reuses_the_search` compares the output of a reused
  [search](../../src/project/reuse.rs) with that of a build with no cache,
  including the moved lines, and damages an entry. Its winner is an inlined
  export. `a_reused_search_restores_every_kind_of_winner` does the same for
  the library's equations and for an inlined bundle.
- The tests in [`store.rs`](../../src/project/store.rs) let two projects
  ask for one library at once and change each kind of file in an entry.
  They compile nothing. `a_stored_library_serves_two_packages` has Lake
  read a small package from a read-only entry.

Successful smoke audits use `--test-reuse-lib` to replay project modules
against the prebuilt library. Ordinary audits use fresh replay.
See [kernel checking](kernel-check.md) for the distinction.

## Split and large cases

The large scalar case forces EIP-170 partitioning and relocations past
64 KiB. It checks the rejection with splitting disabled, hot placement,
module sizes, profiles, the Lean answer and a deployed Forge call.
The compact array/hash case forces several modules with a lower byte cap.
It checks optimized selection, the statement, kernel replay and rejection
after changing a satellite opcode.

The nested scalar and array cases check call order, replicated helpers,
preserved regions, route counts and damaged dependencies.
`split_pgo_replays_and_pins_each_winner` checks the selected linked files.
A split without manifest cases must also work using static costs.
`a_profile_adds_up_over_every_contract` profiles two bundles and a single
contract: the exclusive gas of the frames, and that of the listing, is the gas
of the call.
`satellite_loop_passes_scratch_to_a_word_leaf` proves a satellite whose loop
passes scratch with no calldata hash to ask for it, compares 5,262 calls with
closed forms and refuses a plan without the cursor. `gates` of the array
suite takes the same path in one code, with a mutant of the address passed.

The `claim` tests of `src/project/security.rs` build theorems whose
statements hide a condition in a definition, an instance or a notation, and
theorems that rest on a missing proof, compiled code or an axiom. The latter
must fail. They live in a temporary package, and no test names a line count
of a library file. Others edit a pinned file of a copied library, one that
the statement reaches and one that is only imported, name or run another
toolchain, put a module named `Lean`, `Init` or `Std` or a stray object file
into a package, and hide a definition and a missing proof in a file that begins
with `module`. One states a claim with a module that has no pin, and one holds
the compiler's own claims about tests/batch, tests/erc721 and tests/permit to
having no such module and no edited pin.

Keep CLI coverage for `tarn audit --summary`, `calldata_file` in tests and
benchmarks, a returned allocation and a prefix product without explicit
frames or a profile. The `h1a_` cases include resource wraparound,
precompile and hash ordering, wrong answers and split helper placement.

## Precompiles and fuzzing

Exercise each failure policy where it occurs. A use of
`Precompiles.tryWord` cannot authorize a different raw failure arm.
Test a successful empty result separately from a failing call.
Check the trace when the selected method should make no precompile call.

`tarn test --fuzz N` generates reproducible calldata, including malformed
ABI heads, dynamic offsets and calls with value.
When the source requests no precompile, compare the Lean result and
all output bytes and check for unexpected precompile execution.
The local evaluator has no independent precompile implementation.
Use known vectors and compare fast and current release code where present.

## Rule suites and mutants

| Suite | Useful cases |
| --- | --- |
| [straight](../../tests/straight) | Arithmetic, alternative readings and identical bytes |
| [control](../../tests/control) | Calls, switches, grouped choices and memory preservation |
| [do](../../tests/do) | Early exit and throw in counted loops |
| [array](../../tests/array) | Region reads, updates, copies and refinement |
| [hash](../../tests/hash) | Hash input bytes, store overlap and windows of an array |
| [meaning](../../tests/meaning) | Handwritten kernels related to functions |

For a checker rule, keep a successful artifact and a targeted mutant.
An instruction mutation needs a correct table for the changed code
when the intended check concerns execution. Otherwise failure can
occur at decoding before the rule is reached.

`tarn mutants` and `tarn inject` exercise the independent Rust check.
The Lean generator can change code, facts or call evidence.
See [the worked example guide](../user-guide.md#starting-an-example)
for the Makefile targets and generator inputs.

No input is known that fails a check of `verify_ir::hold`, the ones that
only a bug of a pass fails. `TARN_FAULT="<rule> <flag>"` fails one in the
layouts that are given the flag. `src/regression.rs` shows with it that a
default build ends there although other layouts pass. The rule `killed`
kills the layout instead, and `src/project/smoke.rs` shows with it that the
next build makes up for the missing trial. `TARN_FAULT="trial-memory <MB>"` lowers the
memory that a trial may take to read the source, and `src/regression.rs` shows with
it that the build goes on without the trial and that the next one tries it again.
Each can only take a layout away.

## Cost model and measurements

Dedicated examples run `evmrun diff` on generated calls and explicit
vectors. Compare status, return and revert bytes. Run known-answer
vectors first when random words rarely reach the interesting path.

The `.gas` file can describe a base path, memory, loop turns, branch
adjustments and revert paths. Interpret each adjustment at the recorded
PC. A table jump can have several destinations with different costs.
Dynamic expansion, copying and hashing require attention to actual length.

`evmrun cost` checks coverage of the modeled expensive path and loop
turns. Use `path:any` for mutually incompatible expensive arms.
Individual executions still need to agree with their path prices.
Check which branches the workload actually reached.

Execution gas excludes transaction intrinsic gas. State compiler version,
optimizer settings, fork, input distribution and call boundary.
A direct call and a Solidity wrapper can have different copy costs.
Report deployment cost separately from execution.

## Reproducing failures

1. Save the manifest, sources, input bytes and exact command.
2. Reproduce with one exact case and inspect the first failing subprocess.
3. Compare fast and optimized bytecode under identical calls.
4. If the optimizer disagrees, inspect the selected graph and evidence.
5. If Lean rejects it, find the first failing declaration or segment.
6. If only concurrent execution fails, compare shared and private paths.
7. Keep a regression at the smallest layer that exposes the failure.

## File-backed cases

Give `calldata_file` the entire byte sequence, selector included.
Check binary and hex fixtures independently. A file containing only
ASCII hex digits is still binary when its extension is `.bin`.
Test the same path with changed bytes to detect stale cache entries.
Check that paths resolving outside the project are refused.
See [the manifest example](../user-guide.md#load-complete-calldata).

## Large replay

Set `TARN_SMOKE_LARGE_PROOF=1` for an exact `large_project` run to
also replay the full scalar stress bundle and reject a corrupted module.
The default suite checks the same audit assertions on the smaller
array/hash partition and nested contracts.
