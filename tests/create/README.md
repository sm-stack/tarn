# CREATE and CREATE2

| Method | Instruction | Initcode | When it fails |
| --- | --- | --- | --- |
| `plain` | CREATE with the call's value | two words of the caller | reverts with the data |
| `salted` | CREATE2 between a store and a load | one word of the caller | reverts with the data |
| `child` | CREATE2 | `Child.code` and one word | reverts with the data |
| `twins` | CREATE, then CREATE2 | `Child.code` and one word, twice | answers 0 and the size of the data |
| fallback | CREATE with the call's value | all of the calldata | reverts with the data |

`Child.code` is behind the runtime and CODECOPY brings it to memory before
each creation. The build writes both to `out/Witness.hex`, and the theorem is
about both: `Verified.bytecode` says that they do what `dispatch` in
[Main.lean](formal/Main.lean) does for every answer. The answer to a creation
is an address, the storage after it and the balance it added, or a failure
with its data. Initcode may have called back, so nothing read before a
creation is taken to hold after it.

The theorem does not say which address the answer has, what code is there or
whether a creation succeeds. The [bridge](../../bridges/ethlib/README.md) has
what Osaka says: the CREATE2 address, and the code and storage a child with a
proved constructor leaves.

A creation halts in a static call and with more than 49,152 bytes of
initcode. The other failures answer 0. The return data is empty after a
success and after every failure but a revert of the initcode.

[Negative.lean](formal/Negative.lean) has the changed codes and sources that
the checker refuses. `evmrun/tests/create.rs` runs the bytes in revm: both
addresses, the nonce, the balance, the limits of EIP-170, EIP-3541 and
EIP-3860, a taken address, a revert with data and a call back into the
contract.
