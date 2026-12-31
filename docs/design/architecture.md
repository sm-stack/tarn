# Compiler architecture

Tarn compiles a Lean function to an Osaka runtime.
A successful verification relates those exact bytes to the elaborated
entry for every modeled call. Start with the [user guide](../user-guide.md)
to build a project. Read the statement before interpreting its scope.

## Trace a project

1. The project driver reads `Tarn.toml`, resolves the library from
   `src/lakefile.toml`, and prepares the project's Lake package in `src/`.
   The toolchain is Lean v4.36.0.
2. The unified reader elaborates `src/Main.lean` (`import Tarn`, `Pure ⊂ View ⊂ Tx`,
   `contract [...]`), proves its source equation, and exports the graph via
   `.lake/TxExport.lean`. For large (`Main.olean >= 16 MiB`) or staged entries,
   `src/project/tx.rs` compiles `TxExport` through Lake's native executable
   cache (`--rehash`, `-O0`) instead of `lean --run`, falling back to the
   interpreter only on native build failure (zero TCB impact).
3. Rust searches representations, stack schedules, and layouts. Each candidate
   includes the witness needed to verify its bytecode.
4. For contracts exceeding EIP-170 (24,576 B), the driver automatically shares
   code, packs page/ROM accounts (`Witness.packed`), or splits methods into
   `DELEGATECALL` facets behind a router (`facets.rs`), with no manifest knobs.
5. [Verification](kernel-check.md) shards proof declarations in source order
   under the unified obligation protocol (`Tx/Obligation.lean`) and checks them
   in Lean's kernel (`src/Statements.lean`), stating the final theorem against
   the original entry.
6. [Audit and deployment](packaging.md) check all 105 pins across the two
   semantic reading tiers, replay every proof in a fresh `leanchecker` kernel,
   and compare supplied runtime bytes against `Verified.code`.

The graph commands also work independently. A worked example can export
a named kernel, invoke `tarn lean` directly and provide its own statements.
This route is useful for comparing representations of the same function.

## Repository map

| Location | Responsibility |
| --- | --- |
| [formal/Tarn](../../formal/Tarn) | Semantics, frontend, checker, proofs and generators |
| [src](../../src) | Graph transformations, layout and CLI |
| [src/project](../../src/project) | Manifest, Lake workspace, proof orchestration and deployment |
| [evmrun](../../evmrun) | Osaka revm execution, measurement and differential tests |
| [examples](../../examples) | Worked projects and Solidity comparisons |
| [tests](../../tests) | Kernels and fixtures exercising individual rules and integrations |
| [benchmarks](../../benchmarks) | Verifiers and packed arithmetic workloads |
| [bridges/ethlib](../../bridges/ethlib) | Separate frame refinement against Ethereum's executable spec |

Core compilation uses Rust and Lean. Optional measurement and fixture
scripts are outside the compiler and formal library. The pinned Cargo
lockfile matters for repeatable revm measurements.

## What to review

The theorem depends on the meaning of the entry and the model.
The following modules answer different review questions.

| Question | Source |
| --- | --- |
| Which entry, imports and handlers participate? | Project manifest, user modules and `tarn audit --summary` |
| What does a surface operation compute? | `PreludeSpec`, `Types`, `Pure`, `Cursor` |
| What input checks run? | Expanded wrapper and `PreludeABI` |
| What output reaches the caller? | Entry, `asWords` or `response`, `Surface/Return.lean` (`DynamicReturn`, `RawReturn`) |
| Can subcall failure be accepted? | `Precompiles` and each explicit `tryWord` |
| What constitutes a call and its result? | `Lang`, `Plain` |
| How do the bytes execute? | `Machine` over `Tx/Tree`, including chain inputs and fuel |
| Which equalities are assumptions? | The generated statement and its dependencies |

`Prelude` provides syntax and elaboration. A macro can generate a valid
but unintended specification. Compare the printed entry with the desired
ABI, especially value checks, narrowing conversions and dynamic lengths.

`build.rs` pins the sources of Lang, Plain, Tx/Tree, Machine, Core and Check in the CLI.
An audit compares these pins. Surface definitions, user code and the
selected toolchain still require review. Lake and Lean can execute code
while preparing a project. Isolate untrusted inputs.

## Why the optimizer can search freely

The generator and the optimizer are untrusted. The [two checks](layers.md)
join at a kernel of words or an array-aware copy.
One connects execution to that representation.
The other connects the lowered computation to the specification. The proofs check
facts about the actual result of optimization, so trying an extra
candidate changes no theorem when the same candidate wins.

The Rust lifter independently checks a narrower arithmetic subset.
Keep it independent of lowering and emission. A shared mistake in an
instruction helper would reduce the value of this cross-check.
[Fragments](verbatim.md) use this narrower path.

For generated project theorems, check the exact axiom list
`[propext, Quot.sound]`. The formal package uses Lean core without
Mathlib. Replaying the kernel verifies proof terms. Running examples in
revm checks model agreement on selected inputs.

## EthLib bridge

The [bridge guide](../../bridges/ethlib/README.md) specifies the upstream
pin, build and theorem signatures. Its Lake package builds separately
without Mathlib. It relates Tarn to EthLib at `Fork.fusaka` and
`Fork.glamsterdam`, with one proof for both. The latter takes two more
premises for a stateful frame.

- With matching inputs and `Paid`, forward refinement covers the halt,
  error and output bytes, including a revert.
- With `Discipline`, a successful Osaka run and a verified word entry,
  `verified_bytecode` identifies a successful Lean answer at the given gas.
- Reflection of arbitrary successful code additionally needs `Covered`.
  Osaka can execute instructions outside the Tarn decoder.

The bridge inherits `Classical.choice` from EthLib alongside `propext`
and `Quot.sound`. Its results concern execution starting at a frame.
They do not verify transaction admission or the deployment process.

## Where changes belong

Keep generic operations in the compiler or library. Put a contract's
tables, generators, reference implementation and callers beside that
contract. Add a minimal rule witness under `tests/` when a change would
otherwise depend on a single example. See [testing](testing.md).

The project examples exercise CLZ, ROM and high-level entry generation, and
`examples/vault` is the stateful one.
The dedicated Lake examples cover calldata, math, Merkle and exp64.
The [packed input example](../../examples/highlevel/baby) uses the
[SWAR library](swar-library.md). Paired measurements live under
[examples/swar](../../examples/swar).

The eight verifier directories are `airbender`, `broadcaster`, `falcon512`,
`lean-sphincs-144` (144-bit), `lean-sphincs-160`, `mldsa`, `ziren` and
`zklighter`. Read each project for its input format, assumptions,
fixture origin and benchmark scope.

## Third-party code

Preserve the credit of the yieldspace-tv constants in the
[fixtures](../../tests/fixtures/README.md) and the
[licence of leanSPHINCS](../../tests/hash/baseline/LICENSE-leanSPHINCS)
beside the test statements that come from it. The deterministic deployment
proxy bytes in `evmrun` come from Arachnid's deterministic-deployment-proxy
(Unlicense).
`benchmarks/erc20` compares with OpenZeppelin Contracts (MIT), Solmate
(AGPL-3.0-only) and Solady (MIT). Their sources are fetched at pinned commits
and not committed. The wrapper that extends Solmate's token is AGPL-3.0-only:
`make fetch` writes it there and git ignores it. The notices are in that
directory's LICENSE.
`benchmarks/morpho-blue` is a port of Morpho Blue and so is under
GPL-2.0-or-later, not under the licence of the repository. Its LICENSE has the
notices. The Solidity is fetched at a pinned commit and not committed.
`benchmarks/uniswap-v3` is a port of libraries of Uniswap v3-core, whose
Business Source License turned into GPL-2.0-or-later on 2023-04-01, and is
under that licence too. Its FullMath is under MIT, as the original is. The
Solidity and the published bytecode are fetched and not committed.
`benchmarks/safe` is a port of Safe v1.4.1 and so is under LGPL-3.0-only. Its
LICENSE has the notices. The Solidity and the published bytecode are in the npm
package of its authors, which is fetched and not committed.
`benchmarks/seaport` is a port of the basic-order path of Seaport 1.6 and is under
its licence, MIT. Its LICENSE has the notice. The Solidity is fetched at pinned
commits and not committed.
`benchmarks/solady` is a port of eight libraries and six stateful contracts
of Solady and is under its licence, MIT. Its LICENSE has
the notice. The Solidity is fetched at a pinned commit and not committed.
Check benchmark-specific licenses and the EthLib pin independently.
Keep the repository private unless publication is explicitly authorized.
