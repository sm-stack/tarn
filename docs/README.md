# Adder documentation

[User guide](user-guide.md) · [Examples](../examples/README.md) · [Osaka benchmarks](../benchmarks/README.md)

## Start here

- [Build your first contract](user-guide.md#five-minute-quickstart) and [test boundary cases](user-guide.md#test-a-boundary).
- [Infer a Solidity interface](user-guide.md#infer-a-solidity-interface), [deploy with Foundry](user-guide.md#deploy-from-foundry) and [audit deployed bytes](user-guide.md#audit-a-deployment).
- [Read a typed entry](../tests/fixtures/s3/src/Main.lean) alongside its [Solidity callers](../tests/fixtures/s3/test/Inbox.t.sol).
- [Add a worked example](starting-an-example.md) to the compiler test suite.

## Compiler design

| Topic | Guides |
| --- | --- |
| Semantics and trust | [Architecture](design/architecture.md) · [Layers](design/layers.md) · [Kernel check](design/kernel-check.md) |
| Source programs | [Language](design/language.md) · [Reader](design/reader.md) · [Surface DSL](design/ux-surface-dsl.md) · [SWAR](design/swar-library.md) |
| Execution | [Memory](design/memory.md) · [Calls](design/calls.md) · [Control flow](design/control-flow.md) |
| Bytecode | [Layout](design/layout.md) · [Automatic partitioning](design/auto-partitioning.md) · [Verbatim](design/verbatim.md) |
| Integration | [Testing](design/testing.md) · [Packaging](design/packaging.md) |

## Benchmark reports

Use the [comparison table](../benchmarks/README.md) for the measured release
of each project. Earlier reports describe different compiler revisions.

- [Broadcaster, Falcon-512 and leanSPHINCS release measurements and hashes](reports/compiler-opt-c12.md)
- [leanSPHINCS corpus and Solidity baselines](reports/lean-sphincs.md)
- [ML-DSA-44 against Fireblocks](reports/mldsa-fireblocks.md)
- [Lighter PLONK with two verification keys](reports/zklighter-bls12381-plonk.md)
- [ML-DSA and PLONK opcode analysis](reports/evmopt-xray-mldsa-zklighter.md)
- [Ziren CompactShrink deployment and execution](reports/ziren-wave5b.md)

## Development reports

| Area | Reports in development order |
| --- | --- |
| Build and proof times | [Build measurements](reports/build-speed-s1.md) · [Verification speed](reports/verify-speed-s2.md) · [Verification trees and inferred ABI](reports/verify-tree-s3.md) · [Parallel builds](reports/build-speed-s4.md) |
| Frontend | [Readable contracts](reports/readable-frontend-f7.md) · [Hash chains and indices](reports/readability-gaps-f8.md) · [Surface migration](reports/surface-polish-f9.md) |
| Optimization | [Guarded arithmetic](reports/compiler-opt-c11.md) · [Layout and code generation](reports/compiler-opt-c12.md) · [Split bundles](reports/split-opt-c12b.md) |
| Execution and audit | [Precompiles](reports/precompiles-p2.md) · [Security hardening](reports/security-hardening-h2.md) |

## Archive

The [historical kernel reference](archive/kernel-reference.md) preserves the
former README, including worked examples, optimization results and source
credits. See the [Ziren source guide](archive/ziren-sources.md) for retired
harnesses and the [archive](archive/) for other experiments and stage reports.
