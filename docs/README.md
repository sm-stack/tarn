# Tarn documentation

[User guide](user-guide.md) · [Examples](../examples/README.md) · [Osaka benchmarks](../benchmarks/README.md)

## Start here

- [Build your first contract](user-guide.md#five-minute-quickstart) and [test boundary cases](user-guide.md#test-a-boundary).
- [Build a contract with storage, events, and Foundry tests](user-guide.md#tutorial-your-first-stateful-contract), then read [the vault example](../examples/vault/README.md).
- Read [Idiomatic Tarn](idiomatic-tarn.md) for contract structure and style, and [Say what a method does](user-guide.md#say-what-a-method-does) for stating and proving functional specs.
- [Infer a Solidity interface](user-guide.md#infer-a-solidity-interface), [deploy with Foundry](user-guide.md#deploy-from-foundry) and [audit deployed bytes](user-guide.md#audit-a-deployment).
- [Read a typed entry](../tests/fixtures/nested-calldata/src/Main.lean) alongside its [Solidity callers](../tests/fixtures/nested-calldata/test/Proof.t.sol).
- [Add a worked example](user-guide.md#starting-an-example) to the compiler test suite.

- [Load complete calldata](user-guide.md#load-complete-calldata) for tests and benchmarks.
- Review the expanded entry with `tarn audit --expanded` and read the
  [precompile failure policy](user-guide.md#call-an-osaka-precompile).
- Audit a contract: [TCB reading guide](tcb-guide.md) (which files give a theorem its meaning, in reading order).
- Read [Tarn guarantees and version policy](policies.md) covering ABI input, gas and call depth, and reproducibility.
- Check [the EthLib bridge](../bridges/ethlib/README.md) for frame refinement at Osaka and Glamsterdam.

## Compiler design

The core uses Rust and Lean v4.36.0. Start with architecture for the
specification boundary and testing for the parallel `make check-smoke` gate.

| Topic | Guides |
| --- | --- |
| Semantics and trust | [What a proof rests on](tcb-guide.md) · [Architecture](design/architecture.md) · [Layers](design/layers.md) · [Kernel check](design/kernel-check.md) |
| Source programs | [Language](design/language.md) · [Reader](design/reader.md) · [Surface DSL](design/ux-surface-dsl.md) · [SWAR](design/swar-library.md) |
| Execution | [Memory](design/memory.md) · [Calls](design/calls.md) · [Control flow](design/control-flow.md) |
| Bytecode | [Layout](design/layout.md) · [Automatic partitioning](design/auto-partitioning.md) · [Verbatim](design/verbatim.md) · [Gas of the Tx projects](design/tx-gas.md) · [Baseline of the stateless benchmarks](design/stateless-baseline.md) |
| Integration | [Testing](design/testing.md) · [Packaging](design/packaging.md) |
