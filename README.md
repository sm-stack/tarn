# Adder

Adder is an optimizing compiler from Lean 4 to Osaka EVM bytecode.
Write a stateless function, compile it, and get a Lean theorem that the
exact runtime bytes implement your function for every modeled call.

[Quickstart](#quickstart) · [User guide](docs/user-guide.md) ·
[Examples](examples/README.md) · [Benchmarks](benchmarks/README.md) ·
[Documentation](docs/README.md)

```lean
import Adder.Prelude
open Adder.Prelude

@[abi "add(uint256 a, uint256 b)(uint256 result)"]
def add (a b : Word) : Word := a + b
```

The annotation supplies the Solidity signature. Adder generates a selector
check, decodes the two arguments and encodes the result. A short call,
unknown selector or nonzero call value reverts. The proof covers those
paths too.

## Where it fits

Use Adder for computation that a contract can call with data and a value.
Examples include signature verification, storage proofs, Merkle paths and
fixed-point arithmetic. A project can expose several entry points.

- Read words, byte slices and nested arrays from calldata.
- Use 256-bit operations, modular arithmetic, bounded loops and local arrays.
- Hash packed data, call supported precompiles and return custom errors.
- Deploy one runtime or split a large verifier across pinned contracts.

Adder targets stateless computation. Keep state transitions, access control
and protocol integration in the calling application.

## Six verified Osaka benchmarks

Each project below has a checked compilation theorem and a recorded fresh
kernel audit. Gas measures execution on the named input, excluding the
transaction base charge and calldata. Bytes count deployed Adder runtimes.

| Verifier and input | Gas | Bytes | Result |
| --- | ---: | ---: | --- |
| [Broadcaster](benchmarks/broadcaster/README.md) · mainnet slot 2 | 209,839 | 3,762 | Solidity used 796,502 gas (3.80×). Five expected differences in 45 vectors. |
| [Falcon-512](benchmarks/falcon512/README.md) · KAT 16 | 831,082 | 4,678 | 100 known-answer tests and 5,000 differential cases with the ETHFALCON Keccak-CTR variant. |
| [leanSPHINCS](benchmarks/lean-sphincs/README.md) · key0_0 | 71,160 | 22,675 | 13.0% below official Solidity at 81,822. All 696/696 outcomes matched. |
| [ML-DSA-44](benchmarks/mldsa/README.md) · seed | 1,140,923 | 19,400 | 160,231,596 gas over 100 KATs vs Fireblocks at 172,581,722. Lower on every call. |
| [Lighter BLS12-381 PLONK](benchmarks/zklighter/README.md) · two batches, both keys | 355,673 | 10,604 | Lighter used 357,074 gas and 8,073 bytes. Adder saves 0.39% gas. |
| [Ziren STARK](benchmarks/ziren/README.md) · raw CompactShrink | 9,994,005 | 46,872 | 5.54% below OPSuccinct. Deployment costs 10,248,344 gas for 3 contracts vs 144,547,894 for 49. |

### What changes the comparison

**Input mix.** On valid signatures leanSPHINCS trails hand-tuned ZeroDev
by 479 gas. The mixed corpus includes malformed inputs. Adder averaged
72,577 gas there, above the official verifier's 59,409.

**Proof boundary.** ML-DSA fits in a single verified kernel. The gas
figures include a separate 483-byte Solidity adapter outside its proof.
Both systems require prepared keys.

**Precompiles.** On Lighter batch 293213, about 95% of Adder gas goes
to precompiles. Two fewer Modexp calls save 4,564 gas while EVM logic
costs 3,163 more. Both real proofs pass with the Ethereum mainnet key
and fail with the GitHub key, matching each Solidity build.

**Ziren CompactShrink.** Adder saves 586,050 gas on the raw proof and
493,474 gas on [Mode 3](docs/reports/ziren-wave5b.md#osaka-comparison)
compared with OPSuccinct. Mode 3 uses 10,297,136 gas including a separate
Solidity decoder outside the Lean theorem. The raw bundle uses Main and
two automatically selected satellites.

See the [comparison and reproduction guide](benchmarks/README.md) for
the baselines, input provenance, audit hashes and per-project commands.

## Quickstart

Install Rust with Cargo and [elan](https://github.com/leanprover/elan).
Lake uses the [pinned Lean 4.33.0 toolchain](formal/lean-toolchain).
The first build downloads the toolchain if needed and compiles the library.

From the repository root, build the CLI and create a project named `sum`.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
cargo build --release -p adder
export PATH="$PWD/target/release:$PATH"
adder doctor
make lean
adder init sum
cd sum
```

The starter contains the `add` function above in `src/Main.lean`.
Its `Adder.toml` defines a successful call and a short call that must revert.

```sh
adder test
adder build
adder profile
adder verify
adder audit
```

| Command | What to look for |
| --- | --- |
| `adder test` | Two passing calls in revm using a fast build. |
| `adder build` | The selected release runtime and its deployed size. |
| `adder profile` | Execution gas per input for the selected runtime. |
| `adder verify` | The theorem, runtime digest and rejection of two altered runtimes. |
| `adder audit` | A byte comparison, compiled theorem type check and fresh kernel replay. |

### Output forms

The generated project lives under `.adder/`. Edit the source and manifest
and rebuild after changes. Keep the proof inputs with the selected runtime.

| File | Purpose |
| --- | --- |
| `.adder/out/sum.hex` | Runtime bytes covered by the theorem |
| `.adder/out/sum.creation.hex` | Creation code for deployment |
| `.adder/out/sum.abi.json` | ABI for callers |
| `.adder/Statements.lean` | Generated proof statement |

Run `adder export --sol` to generate a standalone Solidity integration file.
For a deployed contract, retrieve its runtime and pass it to the auditor.

```sh
cast code "$ADDRESS" --rpc-url "$RPC_URL" > deployed.hex
adder audit deployed.hex
```

Use the implementation address when a proxy delegates execution. For a
bundle, also [check each satellite](docs/user-guide.md#build-and-deploy-a-bundle)
at the same block. Adder audits local files and supplied bytes offline.

## How it is trusted

The Rust optimizer searches for inexpensive layouts. Lean checks a witness
for the chosen bytes using a [proved checker](formal/Adder/Check.lean).
A compiler bug can prevent a proof from succeeding. The optimizer has no
authority to certify its own output.

The **1,415-line semantic trusted computing base** spans three Lean files.

| File | Lines | Meaning |
| --- | ---: | --- |
| [Lang.lean](formal/Adder/Lang.lean) | 714 | Calls, kernel operations and outcomes |
| [Plain.lean](formal/Adder/Plain.lean) | 245 | Source arithmetic and ordinary Lean functions |
| [Evm.lean](formal/Adder/Evm.lean) | 456 | Machine instructions, memory, returns and reverts |

Lean's kernel, the selected toolchain and the reviewed definitions matter.
The verified path uses no `native_decide`. The allowed dependencies are
exactly `[propext, Quot.sound]`. **solc is outside the trusted computing
base** for the runtime. Review Solidity callers and adapters separately.

For the starter, `Verified.bytecode` states the following proposition.

```lean
∀ cd : Adder.Call, Adder.Runs cd Verified.code (Adder.Outcome.of (add.entry cd))
```

The [kernel checks](docs/design/kernel-check.md) and
[audit procedure](docs/user-guide.md#audit-a-deployment) explain how to
inspect the statement and compare the runtime and core file digests.

### Limits

The theorem relates the runtime to the Lean entry under Adder's EVM model.
You still need to establish that the source implements the intended protocol.
Hashes and precompiles come from the modeled chain. External code dependencies
require the specified bytes at the specified addresses.

Gas sufficiency, physical memory bounds and the EVM stack limit sit outside
the theorem. Benchmark gas depends on the inputs and optimizer workload.
Review projects before building them. Lake and Lean elaboration can run code.

## Repository layout

| Path | Contents |
| --- | --- |
| [src/](src/) | Rust CLI, project driver, optimizer and code generation |
| [formal/](formal/) | Lean semantics, frontend, checker and soundness proofs |
| [evmrun/](evmrun/) | Osaka execution and measurement with revm |
| [benchmarks/](benchmarks/README.md) | Six verifiers and packed arithmetic microbenchmarks |
| [examples/](examples/README.md) | Small contracts and worked kernels |
| [tests/](tests/) | Six kernel suites and [compiler fixtures](tests/fixtures/README.md) |
| [docs/](docs/README.md) | User guide, design reference, reports and archive |

## Kernel reference

The former front page now lives in the [archive](docs/archive/kernel-reference.md).
These sections explain the lower-level API and the optimizer.

- <a name="a-kernel-as-an-ordinary-function"></a>[Write a kernel as an ordinary function](docs/archive/kernel-reference.md#a-kernel-as-an-ordinary-function)
- <a name="a-loop-several-turns-at-a-time"></a>[Run several loop iterations at a time](docs/archive/kernel-reference.md#a-loop-several-turns-at-a-time)
- <a name="functions"></a>[Share a function across call sites](docs/archive/kernel-reference.md#functions)
- <a name="layout"></a>[Choose a stack layout](docs/archive/kernel-reference.md#layout)

## Run

For repository checks, install [Foundry](https://getfoundry.sh/) and run
these commands from the checkout with the thread limits above.

```sh
make build
make check
make -C tests/fixtures bench
```

The last command compares graphs, bytes, results and gas for the high-level
examples after the checks have built them. The six application benchmarks
have separate reproduction instructions.

See [how to add an example](docs/starting-an-example.md) and the
[third-party source credits](docs/archive/kernel-reference.md#third-party-source-credits).
