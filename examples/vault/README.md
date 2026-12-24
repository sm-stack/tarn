# Vault

A contract with storage, events, custom errors and calls of another contract:
many depositors, one ERC-20 token. A deposit makes shares, the owner adds
rewards that raise what each share is worth, and a redemption gives the part of
the assets back that the shares stand for.

| File | Contents |
| --- | --- |
| [formal/Main.lean](formal/Main.lean) | The contract |
| [formal/Spec.lean](formal/Spec.lean) | What is proved of it, the runtime and the constructor among it |
| [formal/Statements.lean](formal/Statements.lean) | That the bytecode computes Main.lean |
| [test/Vault.t.sol](test/Vault.t.sol) | Foundry tests of the exported contract, with tokens that misbehave |

The [tutorial](../../docs/user-guide.md#tutorial-your-first-stateful-contract)
starts with a counter and ends here.

## Run it

From the root run `make build lean` once and put `target/release` on the path.
Then here:

```sh
tarn check
tarn build && forge test
tarn audit
(cd formal && lake build +Spec)
```

`tarn build` proves that the bytecode computes `Main.lean`, and `tarn audit`
replays the proofs. The last line checks `Spec.lean`, which `tarn audit` reads
but does not build. `make check` runs all four.

## What to look for

- `immutables!` holds the asset and the owner in the code, as `immutable` does.
  `cap` and `paused` share a slot, as Solidity packs them.
- Every write comes before the call of the token, and a transient lock refuses
  each method that writes while that call is on its way.
- A reply is taken as OpenZeppelin's SafeERC20 takes it: the word 1, or no data
  from an account that has code. So a token without return values works.
- Shares are priced as if a thousand of them stood for one unit from the start,
  and tokens sent to the vault without `deposit` do not count. The first
  depositor so cannot make a share too dear for the next.
- `redeem` looks at neither `paused` nor `cap`.

## What is proved

With axioms `[propext, Quot.sound]` alone, and whatever the token answers or
calls meanwhile:

| Theorem | Says |
| --- | --- |
| `locked`, `token_keeps` | While the vault waits for the token, no call of the vault changes its storage |
| `deposit_result`, `redeem_result`, `distribute_result` | The exact storage after a call that returns, and that every other slot is as it was |
| `deposit_price`, `redeem_price`, `reward_price` | None of the three lowers the price of a share |
| `round_trip` | Shares redeemed right after their deposit bring back no more than was paid |
| `fresh_sound`, `deposit_sound`, `redeem_sound`, `reward_sound` | The supply is the sum of what all accounts hold in a new vault, and still is after each of the three |
| `deposit_paid`, `redeem_paid` | Unless the token accepts exactly the right transfer, the call reverts |
| `redeem_open` | Neither the pause nor the cap keeps a holder from redeeming, for a token that pays |
| `deposit_open`, `distribute_open` | With such a token a deposit under the cap that is worth a share returns while deposits are open, and so does a reward by the owner |
| `owner_only`, `settings_keep` | Only the owner reaches the settings, and those change nothing that a holder owns |
| `runtime_deposit`, `runtime_redeem`, `runtime_create` | The same of the deployed bytes |

What this does not cover:

- Whether the token moves any balance. The proofs speak of what the vault asks
  for and of the reply. A token that takes a fee on transfers or changes
  balances by itself does not fit this vault.
- The theorems speak of one method each. No single one says of every call of
  `dispatch`, or of a sequence of calls, that the supply stays the sum.
- That a token is called only once in a deposit is in the source to read, and
  no theorem says it.
- That slots of the mapping are distinct is a hypothesis, `Apart`. Gas and the
  exported Solidity files are outside the theorems.
- It is an example, and nobody outside this repository has audited it.
