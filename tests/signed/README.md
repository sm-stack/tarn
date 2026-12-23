# Signed words and narrow members

Every operator, comparison and cast of `I8` to `I256`, one method for each, so
that a call shows what it does and nothing else.

**Arithmetic.** `+`, `-`, `*`, `/` and `%` on `I24` and `I256` in a `View`, with
`Panic(0x11)` for a result that does not fit, `MIN / -1` among them, and
`Panic(0x12)` for a zero divisor. `constants` has operands that are known: a
constant leaves out the part of the test that it answers.

**Storage.** `TickInfo` is the struct of Uniswap V3, under a key of type `I24`.
A signed field is read with SHL and SAR and written with its high bits cut off,
so its neighbours in the slot keep theirs. [storage.lock.json](storage.lock.json)
lists the slots.

**In the ABI.** A word that is no `int24` reverts with no data, in the calldata
and in the answer of `spacing`. `abi_struct!` has members of type `U8`, `U24` and
`U128`: `Signature(uint8,bytes32,bytes32)` and the
`Market(uint128,..)` of Morpho Blue. A word too large for one reverts with no
data. `price` takes a `uint160` and a `uint24` as they are.
`Core.req .. (stringPayload "..")` is Solidity's `Error(string)`.

`Verified.bytecode` states the runtime against these definitions. That the
definitions are Solidity's is not proved but compared:
[tests/foundry](../foundry/README.md) has the same contract in Solidity and
holds the answer, the logs and the slots of both side by side, on words next to
every limit and on random ones. [Spec.lean](formal/Spec.lean) proves of `owe`
that the sum is that of the integers.
[Negative.lean](formal/Negative.lean) takes the sign out of an instruction, and
the check refuses each such code.
