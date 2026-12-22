# A vault, a router and who calls back

Two contracts that send each other ether and calls of unknown code, one of
them a proxy. Each is a Tx project of its own.

| | [vault/](vault/formal/Safe.lean) | [router/](router/formal/Main.lean) |
| --- | --- | --- |
| Open CALL | `withdraw` pays the caller, all gas forwarded | `put` and `take` call the vault, `take` pays the caller |
| Open STATICCALL, gas `W - 2` | `across` asks another vault | `backing` asks the vault |
| EXTCODESIZE | `across` | `backing` |
| DELEGATECALL | none | `fallback` passes all calldata to `code` and returns the reply |
| `receive()` | a deposit | from the vault only |
| `fallback()` | a deposit, if it brings value | the proxy |

`make check` proves both runtimes, `Safe.locks` and the changed codes in the
two `Negative.lean`, then runs both contracts in revm
([router.rs](../../evmrun/tests/router.rs)): a callee that tries to come back
while it is paid, the same callee on a vault whose lock is patched out, ether
without calldata, the proxy, the queries, and 2,000 random calls against a
model of the storage and the balances.

The vault debits before it pays, so a second withdrawal could not take more
than the caller has even without the lock. The lock gives more: nothing at all
changes under a payment, which is what the theorems below rest on.

## What is proved

- `Verified.bytecode` in each project: the runtime does what the source does,
  for every answer of every callee.
- `Safe.locks`: while the transient lock is 1, every call of the vault leaves
  its storage as it was and logs nothing, provided that its own callees do.
- `Osaka.Tx.Vault.untouched` in the [bridge](../../bridges/ethlib/README.md)
  drops that proviso. In EthLib no message changes the vault's storage while
  the lock is taken, at any depth.
- `Osaka.Tx.Vault.withdrawal`: a `withdraw` that did not fail took the amount
  from the caller's balance and from the total once, opened the lock and
  logged one event, whoever was paid.
- `Osaka.Tx.Vault.reopened`: a message that finds the lock open leaves it
  open, whatever the vault's callees do.

## What is not

- The vault's ether. That it covers `total` is only tested. A payment that
  the balance does not cover fails and reverts.
- That the hash keeps the mapping's slots apart from slot 0. `withdrawal`
  has it as a premise.
- Anything about the storage of the router. Its fallback runs foreign code on
  it, and `locked_sound` excludes a contract that does so.
- Gas, and the messages' setup before a frame starts.
