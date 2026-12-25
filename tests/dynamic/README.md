# Arrays and bytes of any length

The contract does nothing useful.

| Method | What it takes | Returns |
| --- | --- | --- |
| `total` | slots of storage, read one at a time | the sum of their words |
| `fill` | slots of storage and a word that goes to each | nothing |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does, for calldata of any length. The exported
ABI and interface have `bytes32[]` as the source does. `Verified.encodedCall`
speaks of the words of the array and not of their type.

`evmrun/tests/dynamic.rs` runs the bytes in revm.
