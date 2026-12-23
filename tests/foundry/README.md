# The Solidity export of stateful projects

`make check` runs `tarn export --sol` in eight projects, copies what it wrote to
`out/src` and uses it as any Foundry project would.

| Project | What the test covers |
| --- | --- |
| [erc20](../erc20/README.md) | Constructor with two arguments and its event, `nonpayable`, `view`, two events |
| [vault](../vault/README.md) | Constructor with four arguments, immutable words, an event |
| [errors](../errors/README.md) | No constructor, `payable`, three custom errors |
| [factory](../factory/README.md) | No constructor, embedded initcode after the runtime, the wallet that it creates |
| [deployer](../deployer/README.md) | A constructor, embedded initcode and an immutable word after the runtime |
| [market](../market/README.md) | A struct as an argument, in an event, in an error and hashed as `abi.encode` has it, structs in storage where solc puts them, `bytes` in a callback, and calls of a `view`, with a struct and with `tryCall` |
| [flash](../flash/README.md) | `transfer`, `transferFrom` and a callback with `bytes`, each to a contract written in Solidity |
| [calls](../calls/README.md) | `receive`, `fallback`, a `Query` as `view` |

[evmrun/tests/foundry.rs](../../evmrun/tests/foundry.rs) then holds each JSON
ABI to the one that solc gives for the interface. That an export needs a proof
of the exact bytes is tested in `src/project/security.rs`.
