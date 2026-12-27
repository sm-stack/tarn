# Packaging a verified runtime

A Solidity client needs an interface, deployed code and a way to
identify that code. The theorem concerns the runtime. Keep creation
bytes, runtime bytes and the ABI distinct throughout release review.

## Project outputs

Run these commands from the directory containing `Tarn.toml`.

```sh
tarn test
tarn build
tarn audit --summary
tarn audit
```

Use `tarn deploy` for deployment workflows, including bundles.
Check the [user guide](../user-guide.md#deploy-from-foundry) for
the corresponding Solidity caller.

| Output | Use |
| --- | --- |
| `.tarn/out/<name>.hex` | Runtime for execution and byte comparison |
| `.tarn/out/<name>.creation.hex` | Creation transaction data |
| JSON ABI | Selector, argument and result descriptions |
| `.tarn/out/<name>.sol` | Standalone Solidity export for a single runtime |
| `.tarn/out/<name>.export.json` | The export that the bytes are of: its [plan](reader.md#shared-definitions), its frames and the digest of its graph |
| `.tarn/out/<name>.unverified` | There while no proof of the bytes beside it was checked |
| `.tarn/out/<name>.costs.json` | What every case of the manifest [costs under each plan](testing.md#what-a-setting-is-worth) of the build |
| `.tarn/Statements.lean` | The final Lean statement |
| `bundle.json` | Linked modules, routes, digests and addresses |
| `.tarn/out/<Name>Codes.sol` | For a bundle or a runtime with a ROM, `verify` of every code hash that the theorem assumes |

A project with `kind = "tx"` writes `out/<Name>.abi.json`, `out/I<Name>.sol`
and `out/<Name>Deploy.sol` instead. [TxProbe.lean](../../src/project/TxProbe.lean)
reads what they declare in the process that checks the claim. It loads the
project as data and imports only [Tables.lean](../../formal/Tarn/Tx/Tables.lean)
of the frontend, since Lean copies into memory what a process maps twice. The
library holds the bytes that were checked in memory. See
[interface.rs](../../src/project/interface.rs).

`tarn build` makes a layout in a directory of its own (`.tarn/stage-*`) and
moves it to `.tarn/out/` once its proof is checked. The output of the build
before is removed ahead of the first proof, so a build that finds none leaves no
output. With `--fast` or `--no-verify` the layout is moved without a proof, and
`<name>.unverified` stays beside it until `tarn build --proof-only` has checked
one. For a single runtime the Solidity export `<name>.sol` is missing until then.
What deploys a bundle or a runtime with a ROM (creation code, `<Name>Codes.sol`
and the script) is written with or without a proof, so there the marker alone
says that nothing was proved.
Preserve the manifest and sources needed to reconstruct the proof.

## Creation code

[pack.rs](../../src/pack.rs) constructs a ten-byte prefix for an
ordinary runtime. The length fits in two bytes under EIP-170.

```text
61 LLLL   PUSH2 runtime length
80        DUP1
60 0a     PUSH1 runtime offset
5f        PUSH0
39        CODECOPY
5f        PUSH0
f3        RETURN
```

CODECOPY places the runtime at memory offset zero.
RETURN uses the saved length. The prefix uses PUSH0.
The target chain must also implement every opcode in the runtime.
For dependencies, inspect the actual generated creation files for
additional deployment checks.

Deploying runtime bytes as creation code would execute the entry
during creation. Comparing creation bytes to a theorem literal would
include the prefix and fail even for a correct deployment.

## Selector and type agreement

Canonical selectors use Keccak-256 over the function name and input
types. Parameter names and return types do not enter the selector.
A selector match alone cannot establish a correct return decoder.

An annotated entry includes the generated dispatcher in its meaning.
Inspect the expanded checks for short calls, value, offsets and widths.
A manual entry with manifest signatures needs separate review.
The interface cannot enforce an omitted check on a raw caller.

For static results, check the number of words and their order.
For dynamic results, check offsets, lengths, payloads and padding.
Compare exact revert data when the caller depends on custom errors.

## Calling from Solidity

A read-only interface can issue STATICCALL to the runtime.
A high-level caller encodes arguments and decodes results.
A low-level caller also needs to inspect the status bit and length.
An empty successful answer cannot supply a required word.

Test both a direct call and the generated interface.
They exercise different boundaries and have different costs.
An initial account access can cost more than later accesses in the
same transaction.

## External ROM

`external_rom = true` under `[build]` moves live packed tables into
one STOP-prefixed runtime. The main runtime reads through EXTCODECOPY.
Use this option for a single main runtime without satellites.

[copies.rs](../../src/copies.rs) runs the kernel's `copiesKnown` over each
candidate runtime, with the ROM or the satellites as the known accounts, and
drops those it refuses. Its opcodes are tested against the mask `passes` in
[Proof/Machine](../../formal/Tarn/Proof/Machine.lean).

[rom.rs](../../src/project/rom.rs) derives the address from the proxy,
zero salt and creation bytes. The ROM has its own code identity.
Fetch both contracts at the same block and supply both runtime files.

```sh
tarn audit deployed.hex deployed.rom.hex
```

The [ROM example](../../examples/rom) exercises lookup and deployment.
A changed data byte can change a result even if Main is identical.

## Satellites

The [partitioner](auto-partitioning.md) links a directed graph of
modules. A caller embeds the addresses of its callees.
Deploy dependencies before callers and check the generated route order.
A repeated deployment may reuse an identical runtime.

The deployment script checks the proxy, creation inputs and code
hashes. Plain `tarn deploy` performs a local simulation.
Broadcasting needs an explicit request, RPC endpoint and signer.
Check the selected account and chain before broadcasting.

The generated `<Name>Codes.verify` compares `EXTCODEHASH` of Main and of each
dependency with the build and reverts with `CodeMismatch`. Main can be at any
address, so the caller names it. A dependency must be at the one address that
Main's code calls: the right code elsewhere is a mismatch too. The library is
not part of any proof.

The theorem assumes exact code at the dependency addresses on every
call. A deployment-time check observes one point in time.
For a chain audit, compare every satellite at the same block.
The supplied runtime argument to `tarn audit` covers Main.
The local satellite files still need comparison to the chain.

## Dedicated examples

The graph-oriented `tarn pack` command accepts a runtime, signatures,
name, output directory, code hash and address. It can include theorem
and statement information. See [exp64](../../tests/fixtures/legacy/exp64) for the
Forge integration and [the guide](../user-guide.md#starting-an-example)
for regeneration.

## Release evidence

Record the chain, block, addresses, exact runtime SHA-256, statement
digest and dependency code. Ethereum code hashes use Keccak-256.
A statement digest alone does not identify the referenced runtime.
Compare the pinned core sources and review the frontend definitions
and imported user modules separately.

The proof does not establish the correctness of solc, the deployment
proxy, the client's ABI choices or gas sufficiency.
The [EthLib bridge](../../bridges/ethlib/README.md) supplies additional
frame-level results with explicit premises. `tarn audit --ethlib` writes and
replays them for one stateful project.
