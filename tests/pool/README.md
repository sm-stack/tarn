# A constant product pool

[Main.lean](formal/Main.lean) is a pool of two tokens with shares, a fee on
swaps of which the owner gets a sixth, and the two price sums that a
time-weighted average is taken from. It is a held-out project: it was written
to see what the optimizer makes of a method with many live words and of two
slots with three fields each, and no rule was written for it.

| Slot | Fields, from the low end |
| ---: | --- |
| 0 | `reserve0` uint112, `reserve1` uint112, `stamp` uint32 |
| 1, 2 | `price0`, `price1` uint256 |
| 3 | `supply` uint256 |
| 4 | `owed0` uint112, `owed1` uint112, `fee` uint16, two bytes unused |
| 5 | `shares` mapping |

`token0`, `token1` and `owner` are immutable words after the runtime, and the
transient word 0 is the lock. `swap` takes either direction with one code: it
picks the reserves and the tokens by a word that is 0 or 1. The code has up to
22 words on the stack.

What the pool does not do: it believes a token that answers 1, so a token
that takes a fee of its own leaves it with less than its reserves say. The
first shares are as many as the first amount of token 0, and nothing guards
the first depositor against rounding. Do not deploy it.

## What is proved

`Verified.bytecode` in [Statements](formal/Statements.lean) states that the
runtime followed by any three words behaves as `dispatch` **if the account's
code is exactly that**, for every answer of the tokens. `Created.bytecode`
covers the creation frame for any argument bytes. Both depend on
`[propext, Quot.sound]` alone.

There is no Spec: nothing is proved here of the invariant, of the shares, of
rounding or of the lock. The theorems say nothing of gas.

## Checks

```sh
make -C tests/pool check audit
```

[Negative](formal/Negative.lean) has changed codes that the checker refuses:
a field at another shift, another fee, the directions swapped, another token,
a failed call that is ignored and a lock that is kept.
[evmrun/tests/pool.rs](../../evmrun/tests/pool.rs) sends 5,000 random calls to
40 pools in revm and compares the output, the calls to the tokens, the logs
and the whole storage with a model in Rust. It also has tokens that refuse,
that answer nothing and that call back.

The same calls go to two more builds of the graph, for limits of 3,040 and 2,860 B
that the 3,238 B of this one are over: such a build shares code until it fits.
They are held to the gas that the build says a method pays, and to 35 more where
only the layouts for size fit. They have no proof here.

What each path costs is in [the gas page](../../docs/design/tx-gas.md), and
what its stack costs is printed by

```sh
cargo run --release -p evmrun --example txgas -- --stack
```
