# Calls of unknown code

One method for each kind of call and each thing the source can read of a
reply. The contract does nothing useful.

| Method | Call | Input | Reply |
| --- | --- | --- | --- |
| `pay` | CALL with value and constant gas | empty | reverts with the callee's bytes |
| `send` | CALL without value | two words | size, then the word at 0 |
| `borrow` | CALLCODE with value | selector and words | returned as it is |
| `sum` | EXTCODESIZE, STATICCALL with `W - 2` | selector | size, then the word at an offset the caller picks |
| `around` | STATICCALL between two reads of a slot | selector | size, then the word at 0 |
| fallback | DELEGATECALL | all of calldata | returned as it is |
| `receive()` | none | | stores the value |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does **for every answer** of every callee, one
that changes this account's storage on the way included. It says nothing of
which answers a chain can give, of gas, or of what a callee does. The
[bridge](../../bridges/ethlib/README.md) ties an answer to a run of Osaka.

`around` runs one SLOAD, since nobody can write under a STATICCALL. `pay` runs
two: its callee may call back and write the slot. The test counts both.

[Negative.lean](formal/Negative.lean) has the changed codes that the checker
refuses: another opcode, other operands, the gas `W - 1` of a closed call, a
copy or a length that is off, a size bound to another word, and a read or a
write on the other side of a call. It also has the sources that read a reply
after a loop or another call replaced it.
