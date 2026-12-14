# Automatic contract partitioning

A project has one source entry and one external ABI. A large build can put
fixed-width helpers in independently verified, stateless contracts. Main
keeps the original dispatcher, argument checks and revert behavior. A caller
only needs Main's address.

## Choosing a layout

`[build].split` defaults to `"auto"`. The normal single-contract competition
runs first. A layout up to 24,576 bytes remains eligible unless an explicit
`max_module_bytes` or `max_proof_weight` excludes it. Once a split is needed,
the default byte budget is 22,500 per contract. The proof budget is unlimited
by default. `"never"` ignores both tuning limits and requires a deployable
single runtime.

The planner in [split.rs](../../src/project/split.rs) uses a scalar layout
with stack arguments and results. The backend records jump, return-address,
function-call and literal-data relocations while emitting the original
layout. The linker patches these offsets when it moves a frame. Arbitrary
bytes inside a PUSH immediate are never treated as relocation sites.

* Vertices are the entry and the `FN` bodies. The byte budget includes
  literal data, stubs, dispatch and return wrappers. Proof weight estimates
  the work of checking the original frame bodies, one unit per decoded
  instruction. Shared protocol lemmas and generated glue have zero weight.
  This estimate does not bound peak memory or elapsed proof time.
* The allowed cut goes from Main to a satellite. A satellite's own callees
  must be local to it. The planner groups these dependencies and can move
  callers and their ancestors home to Main. External calldata reads, call
  value and array state cannot cross this boundary. The independence proof
  conservatively checks all earlier bodies in the lowered loop environment.
  A project using the array lowering path stays atomic. Extract word-only
  routines before attempting to split such a workload.
* Each edge costs `calls × (100 + 3 × (input_words + output_words))`.
  The prior is eight turns per nesting level. Heavy edges are coarsened
  first subject to both budgets. Disconnected groups can share a satellite.
  Kernighan–Lin refinement tries swaps and moves, locks touched vertices
  during a pass and commits the best prefix. The objective minimizes cut
  cost first and satellite count second. Stable frame and site order break
  ties. This is a heuristic and can miss a feasible or cheaper layout.
* With manifest cases, the second pass injects the uncut code in an Osaka
  revm account and counts executed call-site jumps. This measures even an
  oversized layout without trying to deploy it. Adder retains a new cut only
  when it improves the measured objective and checks every case again on
  the linked bundle. The cost proxy omits cold access and memory expansion.
  Use `adder profile` for actual gas.

A single oversized frame needs a source-level boundary. The current linker
also inherits the backend's PUSH2 limit on the initial layout. A layout
that cannot be emitted in the first place cannot be partitioned.

## Protocol and deployment

The input is a 32-byte function ID followed by consecutive 32-byte words.
The result contains only the fixed number of output words. Main uses scratch
memory starting at byte 4096, preserves the return PC and the rest of the
stack, and jumps back with the results. A satellite compares the first word
against each exported frame ID and reverts on an unknown ID. The protocol
has no dynamic offsets or Solidity selector. The external `@[abi]` continues
to use the normal Solidity selector.

Main is `.adder/out/<name>.hex`. Satellite files use `sat_N.hex`; each runtime
has a matching creation file and plan. `bundle.json` records frame membership,
routes, sizes, weights, Keccak-256 digests and addresses. Adder derives each
satellite address from the standard CREATE2 proxy, a zero salt and the hash
of the exact creation code. It then links those addresses into Main.

`Deploy.s.sol` reads the creation files through Forge, checks the proxy and
init-code hashes, deploys satellites before Main and checks each runtime's
`EXTCODEHASH`. Already deployed identical modules can be reused. Plain
`adder deploy` verifies and simulates locally. Broadcasting requires
`--rpc-url URL --broadcast` and a configured Foundry signer. Check the code
at all recorded addresses when auditing an actual chain. The optional hex
argument of `adder audit` supplies Main. The satellites come from local files.

## Proof boundary

The changes to the model are a default-empty `Chain.codeAt` in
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

Each independent satellite proof chain can build in parallel through Lake.
Its endpoint statement has the following form.

```lean
theorem runs (cd : Call) : Runs cd code (Outcome.of (entry cd))
```

The satellite entry dispatches to the corresponding lowered word functions.
Main uses a proved route lemma per remote frame. It imports the satellite's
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

[The benchmark](whir-partition.sh) uses `power` from
[Ziren Powers](ziren-compact/Powers.lean) inside a loop, then calls the
lane-spreading helper from [Folds](ziren-compact/Folds.lean) on the sum.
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
| First verify, seconds | 6.69 | 5.92 |
| Maximum RSS, bytes | 1,604,435,968 | 1,535,213,568 |

Keeping `power` local saved 16,146 gas for 64 iterations. The gas figures
exclude transaction intrinsic gas. The profiler charges child steps
separately from the caller's net STATICCALL overhead. Timings are single
macOS `/usr/bin/time -l` observations on fresh project proofs after build,
with the library already built and other checks running. Both audits passed.

## Reproduce

Run from the checkout with the pinned Lean toolchain, Rust and Foundry.

```sh
export LEAN_NUM_THREADS=3 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
cargo build --release
make test
make check
cargo test --release --test project -- --ignored --nocapture
sh docs/design/whir-partition.sh
```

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
