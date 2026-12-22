# A wallet factory

[factory/](factory/formal/Factory.lean) makes ether wallets. The
[wallet](wallet/formal/Wallet.lean) is a contract of its own with a proved
runtime and a proved constructor, and the factory embeds the initcode it
builds to.

| Method of the factory | What it does |
| --- | --- |
| `deploy(uint256,address)` | CREATE2 of a wallet for an owner. Counts it, writes down its owner and logs the gas before and after with the first blob hash |
| `spawn(address)` | the same with CREATE and without the event |
| `collect(uint256,address)` | makes a wallet of the factory's own at the caller's deposit address and ends it in the same transaction. The heir gets its ether, and the address can be used again |
| `inspect(address)` | BALANCE, EXTCODEHASH, the first word by EXTCODECOPY and the owner written down |

| Method of the wallet | What it does |
| --- | --- |
| `receive` | takes ether |
| `owner()` | the owner |
| `pay(address,uint256)` | the owner sends ether with all gas |
| `close(address)` | the owner ends it with SELFDESTRUCT |

`deploy` refuses the factory itself as owner. Otherwise anyone could put a
lasting wallet at another's deposit address, and what arrives there would be
stuck.

## What is proved

| Theorem | What it says |
| --- | --- |
| `Verified.bytecode` in each | The runtime does what its source does, for every answer of the chain |
| `Created.bytecode` | The wallet's initcode does what `Wallet.create` does |
| [`Wallet.created`](wallet/formal/WalletSpec.lean) | The constructor returns the runtime and writes the owner to slot 0 |
| `Wallet.owner_only`, `Wallet.closed` | Nobody else pays or ends it. The owner's `close` ends it and names the heir |
| [`Factory.deploy_entry`](factory/formal/FactorySpec.lean) | A `deploy` that returns gives the created address, writes the owner under it and logs once at the end. What is known of the chain's answer is known of that address |
| `Factory.collect_own` | `collect` makes only the factory's own wallet at a salt hashed with the caller, and sends no value |
| [`Osaka.Tx.Deploy.deployed`](../../bridges/ethlib/Bridge/Deploy.lean) | In EthLib that address is keccak(0xff ++ factory ++ salt ++ keccak(initcode)), and right after CREATE2 it has the wallet's proved runtime and its owner |

The last one takes a `deploy` that did not fail, and assumes `Discipline` of
the frame and `Builds` of the constructor's frame. It speaks of the state
right after CREATE2. No theorem here follows a wallet to the end of the
transaction or says how much ether anyone has. That `collect` finds the
caller's own address relies on the hash.

The [Negative](factory/formal/Negative.lean) [files](wallet/formal/Negative.lean)
have the changed codes that the checker refuses. `evmrun/tests/factory.rs`
runs both contracts in revm, with a wallet that ends in the transaction that
made it and one that ends later (EIP-6780).

After a change of the wallet run `make code`, then copy the three witnesses
that `make check` names to `bridges/ethlib/`.
