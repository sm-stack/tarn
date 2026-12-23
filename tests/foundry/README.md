# The Solidity export of stateful projects

`make check` runs `tarn export --sol` in four projects, copies what it wrote to
`out/src` and uses it as any Foundry project would.

| Project | What the test covers |
| --- | --- |
| [erc20](../erc20/README.md) | Constructor with two arguments and its event, `nonpayable`, `view`, two events |
| [vault](../vault/README.md) | Constructor with four arguments, immutable words, an event |
| [errors](../errors/README.md) | No constructor, `payable`, three custom errors |
| [calls](../calls/README.md) | `receive`, `fallback`, a `Query` as `view` |

[evmrun/tests/foundry.rs](../../evmrun/tests/foundry.rs) then holds each JSON
ABI to the one that solc gives for the interface. That an export needs a proof
of the exact bytes is tested in `src/project/security.rs`.
