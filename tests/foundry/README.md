# The Solidity export of stateful projects

`make check` runs `tarn build --proof-only` in thirteen projects, copies what it wrote to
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
| [signed](../signed/README.md) | Signed operators, casts, storage and structs with narrow members beside the same contract in Solidity: answers, reverts, logs and slots |
| [ticks](../ticks/README.md) | A swap that crosses ticks in a loop beside the same contract in Solidity, and its callback |
| [calls](../calls/README.md) | `receive`, `fallback`, a `Query` as `view` |
| [places](../places/README.md) | Structs with lists, `bytes` and structs in them and lists of those, as solc encodes them |
| [zones](../zones/README.md) | Structs and lists in each other as arguments of a call, in an event and in an answer, each beside what solc encodes |
| [replies](../replies/README.md) | Structs and lists in the answer of a call, from solc and read as solc reads them, and replies that both refuse |

It also builds one stateless bundle,
[satellite-loop](../fixtures/satellite-loop), and deploys it from its export.
`test/Codes.t.sol` changes a byte of Main or of the satellite, removes the
satellite's code or moves it to another address, and `TableSumsCodes.verify`
refuses each with the exact data of `CodeMismatch`. To run this part
alone, `make bundle` and then
`forge test --match-path test/Codes.t.sol --skip Export.t.sol --skip Signed.t.sol --skip Places.t.sol --skip Zones.t.sol --skip Replies.t.sol`.

[evmrun/tests/foundry.rs](../../evmrun/tests/foundry.rs) then holds each JSON
ABI to the one that solc gives for the interface. That an export needs a proof
of the exact bytes is tested in `src/project/security.rs`.
