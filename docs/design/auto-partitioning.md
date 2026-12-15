# Automatic contract partitioning

A project keeps one Lean entry and one external Solidity ABI. Main validates
the arguments and handles reverts. It can call independently verified,
stateless satellites through `STATICCALL`. Clients need only Main's address.

## Choosing a layout

`[build].split` defaults to `"auto"`. The normal single-contract competition
runs first. A layout up to 24,576 bytes stays eligible unless an explicit
`max_module_bytes` or `max_proof_weight` excludes it. A split uses the smaller
of 24,576 bytes and the configured cap for **each** runtime, including Main.
The default `max_contracts = 8` includes Main. See the [c-7 search](../archive/multi-contract-c7.md)
for the inline and replication trials.
The proof budget defaults to unlimited. `"never"` ignores the tuning limits
and requires a deployable single runtime.

### Stage s-2 frame layout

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
   under the new costs. `adder profile` warns about selected cuts that no
   manifest case exercised.
5. Rank by estimated overhead, then satellite count and stable placement
   order. For each layout and sharing policy, execute up to three finalists
   on every case. Check the declared results and select the lowest total
   measured execution gas, breaking ties by contract count, then bytes.
   With no cases, use the best static placement. This competition measures only the supplied inputs
   and finalists. Deployment gas is reported separately.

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
unknown ID. The protocol has no Solidity selector. The external `@[abi]`
still uses the normal Solidity selector.

* **Word helpers** take consecutive words and return fixed-width words.
  The scalar backend keeps scratch at byte 4096. In an array project the
  split pass threads GenArr's scratch cursor above live regions. The child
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

Main is `.adder/out/<name>.hex`. Satellite files use `sat_N.hex`; each runtime
has a matching creation file and plan. `bundle.json` records frame membership,
routes, sizes, weights, Keccak-256 digests and addresses. Adder derives each
satellite address from the standard CREATE2 proxy, a zero salt and the hash
of the exact creation code. It then links those addresses into their callers.

`Deploy.s.sol` reads the creation files through Forge, checks the proxy and
init-code hashes, deploys satellites before Main and checks each runtime's
`EXTCODEHASH`. Already deployed identical modules can be reused. Plain
`adder deploy` verifies and simulates locally. Broadcasting requires
`--rpc-url URL --broadcast` and a configured Foundry signer. Check the code
at all recorded addresses when auditing an actual chain. The optional hex
argument of `adder audit` supplies Main. The satellites come from local files.

## Proof boundary

Stage s-2 reuses the s-1 model unchanged. Its two additions were a default-empty `Chain.codeAt` in
[Lang](../../formal/Adder/Lang.lean) and a nested `STATICCALL` step in
[Evm](../../formal/Adder/Evm.lean). The existing Osaka precompile lookup
takes priority, including addresses 11 through 17 and 256. Empty code still
fails outside the precompile cases. The nested call has zero value, fresh
stack and memory, bounded input bytes and the same chain. Both recursive
calls use strictly smaller fuel. Return and revert copy at most the requested
bytes and push one and zero respectively. A failed execution propagates
failure. The model remains stateless and does not bound gas, physical memory
or EVM call depth. `Plain.lean` is unchanged.

[Check](../../formal/Adder/Check.lean) compares endpoint code, address, ID
and both word widths. [Sound](../../formal/Adder/Sound.lean) proves
`satellite_sound` by increasing the callee and continuation fuel witnesses
to their sum. [Satellite](../../formal/Adder/Satellite.lean) proves dense
packing, dispatch, exact result width, preservation outside scratch and the
local frame convention over arbitrary hidden stack tails. The compiler,
partition choices, reported hashes and generated proof text are untrusted.

Each satellite imports the endpoints that follow it in the manifest.
An intermediate endpoint takes `[Pins cd.chain]` for their runtime bytes.
The final satellite needs no further pins and has this statement.

```lean
theorem runs (cd : Call) : Runs cd code (Outcome.of (entry cd))
```

For word helpers, `sameEval` uses equality of the chains. `windowEval`
checks the bounds of the byte operands against the already evaluated
prefix and proves equality over the copied window. Leaf functions ignore
unrelated earlier bodies. A function containing calls or loops conservatively
requires all earlier bodies to be calldata-independent.
`Dense.stubArr` restores the full memory view outside scratch.
[SatelliteArray](../../formal/Adder/SatelliteArray.lean) proves packing,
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
∀ cd : Adder.Call,
  cd.chain.codeAt addr0 = ArtifactSat0.code →
  cd.chain.codeAt addr1 = ArtifactSat1.code →
  Adder.Runs cd Verified.code (Adder.Outcome.of (add.entry cd))
```

These are exact code equalities. The proof assumes neither hash injectivity
nor a correct deployer. A deployment must satisfy the premises. Every
satellite endpoint and `Verified.bytecode` guard the exact axiom list
`[propext, Quot.sound]`. Audit recomputes code hashes and CREATE2 addresses,
checks the generated statement, and replays the source, satellite modules,
Main and statement with `leanchecker`. [Negative tests](../../formal/Adder/SatelliteTest.lean)
cover changes to each descriptor field. The integration test also replaces
the first satellite opcode and requires audit to fail.

## Measurements

### Stage s-2 fixtures

The [project tests](../../src/project/smoke.rs) generate two single-source
Lean projects. Both call `add(2, 8)` with default byte limits. Measurements
exclude transaction intrinsic gas.

| Project | Aggregate FN bytes | Main bytes | Satellite bytes | Execution gas | CREATE2 gas |
| --- | ---: | ---: | --- | ---: | ---: |
| arrayhash | 26,138 | 21,960 | 4,395 | 14,559 | 5,353,610 |
| large | 73,457 | 21,332 | 21,843 + 21,843 + 10,923 | 45,776 | 15,369,924 |

`arrayhash` writes an array, feeds its second element through twelve
arithmetic and KECCAK256 stages and reads its first element after the
remote calls. `large` keeps the loop helper local and runs 34 arithmetic
stages. The tests enforce aggregate sizes above 25 KiB and 70 KiB, respectively.
Three distinct finalists tied on each workload. Both passed
verification, kernel replay, satellite mutation refusal and a local Osaka
Anvil broadcast through Forge. The deployed runtimes matched the bundle.
The ABI results matched direct Lean evaluation.

The smaller `cold_boundaries` fixtures force a split by proof weight.
The array transform used 4,059 gas for seven elements and 3,161 for zero.
A fixed nine-element array with seven populated entries used 4,147 gas.
A 32-byte slice at offset 68 used 3,545 gas. A masked three-byte slice at
the same offset used 3,551 gas. With a live array in Main,
SHA-256 used 3,699 gas, modexp 4,242, ecrecover 6,697 and P-256 verification
10,617. The last two use invalid signature inputs to exercise the zero
result. These figures include Main and its satellite.

### Explicit byte cap

The oversized fixture in [smoke.rs](../../src/project/smoke.rs) uses an ABI
entry, a loop calling `hot` and twelve cold arithmetic stages. The monolith
was 25,981 bytes. With a 10,500-byte cap the measured layout was as follows.

| Runtime | Functions | Bytes | Body weight | Calls from Main for (2, 8) |
| --- | --- | ---: | ---: | ---: |
| Main | entry, hot, cold0–3 | 9,301 | 1,054 | — |
| sat_0 | cold4–7 | 8,739 | 944 | 4 |
| sat_1 | cold8–11 | 8,739 | 944 | 4 |

The eight-turn call used 18,543 execution gas. CREATE2 deployment used
5,469,785 execution gas. A Forge broadcast to local Osaka Anvil with normal
size checks produced three exact `eth_getCode` matches. `eth_call` returned
`0xd30cf879ffe269e5da4066f30c335d1d3ca4a2e8b8161549a78574bffef47246`,
the same word as Lean's `add 2 8`.

### WHIR helper workload

[The benchmark](../archive/ziren-sources.md#whir-workload) uses `power` from
[Ziren Powers (`Powers.lean`)](../archive/ziren-sources.md#compact-modules) inside a loop, then calls the
lane-spreading helper from [Folds (`Folds.lean`)](../archive/ziren-sources.md#compact-modules) on the sum.
This measures the two scalar helpers in isolation from the rest of the
verifier. The same 641-byte source layout was forced into two placements
by changing the proof cap. The inputs were `(count, shift) = (7, 7)` and
`(64, 0)`. Each transaction starts with a cold satellite.

| Osaka revm measurement | Local power, remote spread | Remote power, local spread |
| --- | ---: | ---: |
| Proof cap | 174 | 132 |
| Main + satellite bytes | 614 + 129 | 248 + 504 |
| Calls for 7 / 64 powers | 1 / 1 | 7 / 64 |
| Execution gas for 7 powers | 6,746 | 8,300 |
| Execution gas for 64 powers | 34,733 | 50,879 |
| CREATE2 deployment execution gas | 213,294 | 215,102 |
| First verify, seconds | 6.99 | 5.97 |
| Maximum RSS, bytes | 1,589,116,928 | 1,566,490,624 |

With the 174-instruction cap, branch and bound completed in eight visits.
The three finalists cost 41,479, 59,179 and 59,709 gas across the two
transactions. With the tighter cap it completed in six visits and revm
priced the two finalists at 59,179 and 64,661 gas. In both searches the
surrogate ranked the measured winner first.

Keeping `power` local saved 16,146 gas for 64 iterations. The gas figures
exclude transaction intrinsic gas. The profiler charges child steps
separately from the caller's net STATICCALL overhead. Timings are single
macOS `/usr/bin/time -l` observations on fresh project proofs after build,
with the library already built and other checks running. Both audits passed.

## Reproduce

Run from the checkout with the pinned Lean toolchain, Rust and Foundry.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
cargo build --release
make test
make check
cargo test --release --test project -- --ignored --nocapture
```

For the historical helper measurement, follow the [WHIR workload instructions](../archive/ziren-sources.md#whir-workload).

The project test deploys through Forge and compares the ABI result with
an independently evaluated Lean result. For an RPC test on a retained build,
start `anvil --hardfork osaka` on localhost. In its project directory run
the following with an unlocked local Anvil sender.

```sh
cd .adder
rpc=http://127.0.0.1:8545
forge script out/Deploy.s.sol:Deploy --root . --rpc-url "$rpc" --broadcast --unlocked --sender "$ANVIL_SENDER"
main=0x$(jq -r .main.address out/bundle.json)
cast call "$main" 'add(uint256,uint256)(uint256)' 2 8 --rpc-url "$rpc"
```
