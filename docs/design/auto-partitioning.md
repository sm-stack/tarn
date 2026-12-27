# Automatic contract partitioning

A project keeps one Lean entry and one external Solidity ABI. Main validates
the arguments and handles reverts. It can call independently verified,
stateless satellites through `STATICCALL`. Clients need only Main's address.

## Choosing a layout

`[build].split` defaults to `"auto"`. The normal single-contract competition
runs first. A layout up to 24,576 bytes stays eligible unless an explicit
`max_module_bytes` or `max_proof_weight` excludes it. A split uses the smaller
of 24,576 bytes and the configured cap for **each** runtime, including Main.
An explicit `max_contracts` includes Main. The automatic search allows up
to eight contracts, or twelve at 1,000 or more optimizer runs.
The proof budget defaults to unlimited. `"never"` ignores the tuning limits
and requires a deployable single runtime.

### Frame layout

The [structured backend](../../src/codegen/structured/mod.rs) emits the entry
and each lowered `FN` as an independent unit at PC zero. It knows their sizes
before rebasing jumps or resolving calls. For an oversized project it keeps
a relocatable object archive and a plan. The archive has no executable hex
file. Its offsets are host integers, so a frame can start beyond 65,535.
The `monolithic_bytes` field reports the aggregate object size before adding
stubs and dispatchers. It does not imply that this buffer was executable.

The [planner](../../src/project/split/mod.rs) uses one vertex per frame and a
directed edge per call site. The byte estimate includes literal data, stubs,
dispatch and return wrappers. Proof weight counts decoded body instructions,
excluding data and generated glue. It predicts neither elapsed proof time
nor peak memory. A single frame that exceeds a budget needs a smaller
source-level boundary.

Each candidate gets a separate layout per module. The linker resolves local
branches, continuations, calls and table references using backend relocation
records. Only module-local offsets need to fit `PUSH2`. The planner orders
the contracted graph topologically and rejects cycles.
The linker works backwards from the last satellite, so each cross-module
call has a known CREATE2 destination. It rechecks the final runtime sizes.

### Search and measurement

1. Coalesce mandatory local edges. Assign each call a floor of `8^d` for its
   deepest enclosing counted-loop depth, including enclosing callers. A
   non-loop call has floor one. Array and slice calls under loops stay local.
2. Seed with heavy-edge, topological, reverse-topological and descending
   frame-size order. Kernighan–Lin / FM refinement tries legal pair exchanges
   and single moves, locks touched vertices during a pass and keeps the best
   prefix. Converging seeds can also contribute distinct feasible neighbors.
3. For up to 14 coarsened vertices, branch and bound enumerates placements
   once up to satellite renaming. It prunes illegal directed cuts, capacity
   violations and partial costs worse than the third incumbent. A completed
   search proves the minimum **of the surrogate** for these frames and
   constraints. Each search stops after 200,000 visits and reports when
   capped. Capped searches and larger graphs have no global guarantee.
4. With manifest tests, execute a feasible pilot bundle on Osaka revm.
   Map `(contract address, jump PC)` back to the original call site.
   Re-score with `max(measured calls, floor)` and the largest observed
   array length. Re-run the search and consider the original candidates
   under the new costs. `tarn test --profile` warns about selected cuts that no
   manifest case exercised.
5. Take the three cheapest cuts by estimate for each number of contracts,
   and in any case the pilot. It ran already, and the counts can put it
   behind three cuts that fail here. Each goes through the same steps:
   linking, the scan for copies, the tests and the workload. A cut that one
   of them refuses is passed over. A wrong answer, a broken invariant and a
   step that did not finish end the search, since the cuts share their code
   and the next may only not show it (`checked` and `cheapest` in
   [split/mod.rs](../../src/project/split/mod.rs)).
   The bundle objective includes
   deployment gas plus `optimizer_runs` times weighted mean execution gas.
   The implementation compares totals without rounding that mean.
   Explicit `[[profile]]` cases take priority. Otherwise use successful test
   cases, falling back to all tests if every case expects a revert.
   Without a workload, the graph estimate stands for one invocation.

The surrogate charges 100 gas for each warm access and another 2,500 for
the first access to a satellite per transaction. It estimates dispatch
and dense marshaling at 60 gas plus 15 per input or output word, adds
6 per copied array or slice word. It estimates memory expansion with
`C(w) = 3w + floor(w² / 512)`, once to the caller's estimated high-water
mark and separately for each child. Before profiling, array sizes use
allocation bounds where available and 256 words otherwise. Scratch locations,
dispatch paths and input distributions can differ from the estimate.

## Protocol and deployment

The dense input starts with a 32-byte function ID. A satellite rejects an
unknown ID. The protocol has no Solidity selector. An `@[external]` method
still uses the normal Solidity selector.

* **Word helpers** take consecutive words and return fixed-width words.
  The scalar backend keeps scratch at byte 4096. In an array project the
  split pass threads GenArr's scratch cursor above live regions. Whether a
  loop or a function takes the cursor is read from its line of the plan, one
  word past its own, so a satellite with no satellite below it and no
  calldata hash has a proof too. The child
  shares `cd.chain`, so memory hashes and Osaka precompiles see the same
  chain functions. Raw calldata reads, size and value stay local.
* **Array transforms** accept one fixed or bounded `Array Word` and return
  the same length through updates of that argument. The caller packs
  `[id, length, elements…]` above live arrays, bypassing the copy loop at
  length zero. The satellite reads a 32-bit length and uses `CALLDATACOPY`
  into its own first region. It returns exactly the element bytes. The caller
  writes them directly into the destination region. Additional parameters,
  multiple arrays and resizing are outside this convention.
* **Calldata slices** used by a hash or precompile need a literal offset.
  The length can be a literal or a word masked with a literal, for example
  `calldataSlice cd 68 (x &&& 31)`. The offset must follow the dense prefix
  (32 bytes per word, including the ID), and the maximum end must be at
  most 65,504 bytes. The caller uses `CALLDATACOPY` to preserve the entire bounded
  window at its original byte offsets, rounding its end up to a whole word.
  Dynamic offsets and slices that overlap the prefix remain local.

Main is `.tarn/out/<name>.hex`. Satellite files use `sat_N.hex`; each runtime
has a matching creation file and plan. `bundle.json` records frame membership,
routes, sizes, weights, Keccak-256 digests and addresses. Tarn derives each
satellite address from the standard CREATE2 proxy, a zero salt and the hash
of the exact creation code. It then links those addresses into their callers.

`Deploy.s.sol` reads the creation files through Forge, checks the proxy and
init-code hashes, deploys satellites before Main and checks each runtime's
`EXTCODEHASH`. Already deployed identical modules can be reused. Plain
`tarn deploy` verifies and simulates locally. Broadcasting requires
`--rpc-url URL --broadcast` and a configured Foundry signer. Check the code
at all recorded addresses when auditing an actual chain. The library in
`<Name>Codes.sol` does that in Solidity for Main and every satellite, and
[its test](../../tests/foundry/test/Codes.t.sol) changes each of them. The optional hex
argument of `tarn audit` supplies Main. The satellites come from local files.

## Proof boundary

The checker's model uses a default-empty `Chain.codeAt` in
[Lang](../../formal/Tarn/Lang.lean) and a nested `STATICCALL` step in
[Evm](../../formal/Tarn/Evm.lean). The final theorem is on
[Machine](../../formal/Tarn/Machine.lean), where empty code is unknown code.
There `copiesKnown` proves for each code of the bundle that an EXTCODECOPY in
reach names a pinned account. The existing Osaka precompile lookup
takes priority, including addresses 11 through 17 and 256. Empty code still
fails outside the precompile cases. The nested call has zero value, fresh
stack and memory, bounded input bytes and the same chain. Both recursive
calls use strictly smaller fuel. Return and revert copy at most the requested
bytes and push one and zero respectively. A failed execution propagates
failure. The model remains stateless and does not bound gas, physical memory
or EVM call depth.

[Check](../../formal/Tarn/Check.lean) compares endpoint code, address, ID
and both word widths. [Sound](../../formal/Tarn/Proof/Sound.lean) proves
`satellite_sound` by increasing the callee and continuation fuel witnesses
to their sum. [Satellite](../../formal/Tarn/Proof/Satellite.lean) proves dense
packing, dispatch, exact result width, preservation outside scratch and the
local frame convention over arbitrary hidden stack tails. The compiler,
partition choices, reported hashes and generated proof text are untrusted.

Each satellite imports the endpoints that follow it in the manifest.
An intermediate endpoint takes `[Pins cd.chain]` for their runtime bytes.
The final satellite needs no further pins and has this statement, on the
checker's machine.

```lean
theorem runs (cd : Call) : Runs cd code (Outcome.of (entry cd))
```

For word helpers, `sameEval` uses equality of the chains. `windowEval`
checks the bounds of the byte operands against the already evaluated
prefix and proves equality over the copied window. Leaf functions ignore
unrelated earlier bodies. A function containing calls or loops conservatively
requires all earlier bodies to be calldata-independent.
`Dense.stubArr` restores the full memory view outside scratch.
[SatelliteArray](../../formal/Tarn/Proof/SatelliteArray.lean) proves packing,
unpacking, exact length, and preservation of every neighboring region
when `copyBytes` updates the destination.

The satellite entry dispatches to the corresponding lowered functions.
Each caller uses a proved route lemma per remote frame. It imports the satellite's
`runs` and result bounds through that lemma, with a separate nonempty-code
certificate. This is a constant number of lemma applications per boundary
regardless of callee runtime size. There is no evaluation of the satellite
bytecode in Main's proof. Main still checks the lowering against the entire
original source. For a two-satellite ABI entry the public statement is
equivalent to the following, with concrete addresses in the generated file.

```lean
∀ (cd : Tarn.Tx.TxCall) (own : Tarn.Tx.Own),
  cd.chain.codeAt addr0 = ArtifactSat0.code →
  cd.chain.codeAt addr1 = ArtifactSat1.code →
  Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (add.entry cd.toCall)))
```

These are exact code equalities. The proof assumes neither hash injectivity
nor a correct deployer. A deployment must satisfy the premises. Every
satellite endpoint and `Verified.bytecode` guard the exact axiom list
`[propext, Quot.sound]`. Audit recomputes code hashes and CREATE2 addresses,
checks the generated statement, and replays the source, satellite modules,
Main and statement with `leanchecker`. [Negative tests](../../formal/Test/SatelliteTest.lean)
cover changes to each descriptor field. The integration test also replaces
the first satellite opcode and requires audit to fail.

## Frame and proof controls

Explicit `split = "auto"` can enable automatic frame discovery. An empty
`frames = []` keeps the explicit source boundaries. Named lists select
definitions to mark. The optimizer can replicate leaves or inline calls
selectively, so check the winning routes and frame assignments in
`bundle.json`. A profile records the workload's execution through the
linked modules. A missed route still needs a proof.

A proof split divides generated declarations among Lake modules. It can
apply to a single runtime. A contract split changes bytecode, deployment
and theorem premises. See [kernel checks](kernel-check.md) for the former
and [packaging](packaging.md) for verification of deployed dependencies.
