# s-3 · Verification trees and inferred Solidity interfaces

## Continuation proofs

The driver selects `Adder.GenTree` for a single scalar contract with more
than 200 plan segments or more than 8,192 bytes of runtime. It counts plan
lines containing ` :`, as in the existing module split. Straight witnesses
use the byte threshold. Bundles and array programs keep their existing
generators. This leaves the earlier splitting policy in effect below the
gate, including the configurable `proof_split_segments` setting.

Each intermediate theorem takes a continuation at the end of a segment
or group of segments and returns a continuation at its start. The
parameters carry the machine state relation, known branch outcomes and,
inside a function, its return condition and memory region. The generator
splits the list of summaries at the midpoint and joins the two halves by
function application. A final return or branch callback stays in the scope
that supplies it. All segment checks and soundness rules come from the
existing library.

In a structured plan, a slice ends after 16 steps down the plan or once
the generator has allocated 72 names since the slice began. The latter
keeps consecutive wide switches apart. Each branch arm can split again.
The cut is between plan operations, so one large operation can exceed the
budget. Loop turns retain their local proof. The module writer groups
independent decisions and adjacent independent continuation proofs under
a common import. The ordinary `-j` limit applies to those siblings.

For graph, instruction and fact tries the renderer visits the children
first. If adding the parent would exceed 512 inline nodes, it names the
nonempty children with private definitions in the same module. Looking
up a node still reduces through the original constructors. The generated
proof uses the existing `graphOk` and `tableOk` checks. Above 8,192
graph nodes, [a lemma](../../formal/Adder/GraphSplit.lean) combines
two checks of adjacent halves of the list and the same length check.
The equality identifying a large source body uses the existing
`kernel_rfl` command to compare lists by conversion.

The [generator regression](../../formal/Adder/GenTreeTest.lean) checks
tables with 511 and 513 entries, confirms the default path stays intact
and checks that four full segments compose as two pairs. Separate local
tests compiled a 1,325-step straight witness and verified an 80-branch
scalar program with both tamper checks.

## Measurements

### Method

The baseline was `df6ec75`. I used release CLIs, Lean 4.33.0, a shared
24 GB Mac and `LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2`.
Each cold project had the built Adder library and matching optimizer
output, with no project Lean build, generated modules or proof cache.
The baseline SPHINCS build took 920.57 s. I compared the runtime, IR,
facts, plan and frames byte for byte before timing proof generation.
The optimizer time is excluded.

I timed `adder verify -j 2` and started independent cold runs of
`adder audit -j 2` for SPHINCS. I also started audits immediately after
verify, reusing compiled imports as in [s-2](verify-speed-s2.md).
Both audit modes run `leanchecker --fresh`. Elapsed seconds and maximum
per-process resident size come from `/usr/bin/time -l`. Module estimates
use `ps` samples at two-second intervals and can miss short peaks.
Memory compression and swap can make RSS much smaller than a process's
footprint. Other work on the same machine included a second copy of the
old continuation. These are shared-machine observations.

### leanSPHINCS

The runtime was 23,667 bytes with SHA-256
`0283227c32aa22cd62b1cd5b15270be0d66a76cebc960c97e508f942ccc59fd1`.
The plan contained 1,185 segment lines.

| Cold verify | df6ec75 | s-3 |
| --- | ---: | ---: |
| Elapsed seconds | 3,830.30 | 893.42 |
| Seconds excluding manual pauses | 3,207.30 | 893.42 |
| User CPU seconds | 2,365.52 | 1,050.29 |
| Peak per-process RSS across the command | 7.51 GiB | 7.84 GiB |
| Largest sampled continuation shard RSS | 4.29 GiB | 3.27 GiB |
| Proof modules | 27 | 108 |
| Largest theorem block in characters | 608,949 | 17,283 |
| Largest inline trie in nodes | 17,314 | 512 |

**Cold verification was 3.59× faster** after subtracting two baseline
pauses of 322 s for source export and 301 s for the continuation.
Both runs passed with `[propext, Quot.sound]` and two tamper checks.
The new proof distributes 58 continuation summaries over 42 modules
and combines them with 55 binary joins. The old `ArtifactPart25` reached
a 12 GB footprint in macOS `top`, much of it compressed. The overall RSS
peak still came from source export. The 3.27 GiB figure applies only
to continuation shards.

The 893.42 s run preceded the final split of the large graph decision.
That separate decision sampled at 4.80 GiB and passed at 2.93 GiB in
an isolated split test. Source conversion sampled at 4.31 GiB.
The user requested a stop during the full rerun with the split decision,
the baseline cold audit and the baseline fresh replay. Earlier s-3 audit
attempts were retired during tuning to reduce paging. The replacement
cold audit was stopped before launch. No SPHINCS audit completed in
this stage, so there is no audit speedup to report.

### Smaller projects

Both projects used the existing array generator. The generated
`Artifact*.lean`, `Artifact.modules` and `Statements.lean` matched
byte for byte. Each verification and audit reported only
`[propext, Quot.sound]` and passed both tamper checks.

| Project | Bytes | Modules | First cold verify, before / after (s) | Audit after verify, before / after (s) |
| --- | ---: | ---: | ---: | ---: |
| f7 | 2,095 | 5 | 44.25 / 49.89 | 143.69 / 146.70 |
| Falcon-512 | 4,853 | 7 | 57.88 / 61.15 | 171.39 / 188.08 |

These runs showed no extra proof modules or changes in proof text.
Elapsed verify times rose by 5.64 s and 3.27 s respectively in this
single shared-machine sample. It does not establish zero timing overhead.

## Inferred interfaces

[`@[external]`](../user-guide.md#infer-a-solidity-interface) registers a
route in the same table as `@[abi]`. It derives the selector from the
unqualified declaration name and canonical input types. Static records
keep field order. A result product gives multiple outputs, a record gives
one tuple and `Unit` gives no outputs. An initial call context and the
`May` wrapper do not appear in the ABI. A bare `Nat` produces E003 at the
attribute with a suggestion to use `U256` or give the signature explicitly.

The source can observe the size and elements of an immutable one-word
calldata array. Before invoking the reader, the dispatcher rewrites those
observations using proved equalities and composes the equality with the
reader's result. The final claim still refers to the original entry.
Computed array results use the existing `adder.returnWords` bound.
Dynamic tuples as results and general Lean array operations remain outside
this interface.

The [Inbox project](../../examples/highlevel/s3/) has a single inferred
route, `inspect(address,bytes32,bool,bytes,bytes32[],uint256)`. It returns
a tuple containing an address, a digest and a Boolean, followed by a
second digest. The Lean source and tests contain no signature strings.
The [Foundry test](../../examples/highlevel/s3/test/Inbox.t.sol) deploys
the generated creation code, calls the generated interface, checks both
array indices and the returned record, and tests an empty-array revert.

From that directory, `adder check`, `adder test` (4/4), `adder build -j 2`,
`adder verify -j 2`, `adder audit -j 2` and `forge test` (2/2) passed.
The 366-byte runtime has SHA-256
`5445e2f9481b09070851d01de5cf90e746bd0f169759a45d16ae3a281f03adcb`.
The default audit ran `leanchecker --fresh`, checked the compiled type and
byte equality, and reported `[propext, Quot.sound]` and two successful
tamper checks. The claim is `∀ cd, Adder.Runs cd Verified.code
(Adder.Outcome.of (contract.entry cd))`.

Separate local probes verified a typed array round trip and a dispatcher
combining an explicit route with a static record, a product parameter
and an inferred no-result route. The [Lean regression tests](../../formal/Adder/SurfaceAbiTest.lean)
cover signature inference, the ambiguous word diagnostic and the proof
dependencies of the array rewrites.

## Repository checks

`cd formal && lake build` passed all 96 jobs and `make build` passed.
The completed `make test` run had 317 passes, zero failures and 25
ignored tests. It preceded the last graph changes. The repeat suite
was stopped at the user's request. Lang, Plain and Evm have zero diff
against `55f6ba9`. Check and `build.rs` have zero diff against `df6ec75`.

The [documentation index](../README.md) separates reference material,
recent milestones and active projects. The [archive](../archive/) holds
26 historical reports and design notes. A search of non-Markdown files
found no consumers of the old report paths before the move. Broadcaster,
Falcon-512 and leanSPHINCS remain in place.
