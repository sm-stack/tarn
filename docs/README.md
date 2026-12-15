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
