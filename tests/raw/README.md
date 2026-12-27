# Methods that read their calldata themselves

`raw f` in the list of `tx_dispatch` is a method whose signature gives its
selector and nothing else. The table decodes no argument, so the handler has
none and reads the calldata with `argument` or `View.argument`. In
[Main.lean](formal/Main.lean) `fill` takes a struct with a list and bytes in it
and refuses any offset but the usual one, with an error of its own. A decoder
would follow the offset, or revert with no data.

What the table still does for such a method is to ask for the four bytes of the
selector and, where the method has no `@[payable]`, to refuse value. That there
are arguments at all, that an address has no high bits and where a list ends is
for the method to test or to leave open.

[Statements.lean](formal/Statements.lean) says that the entry has
`method selector payable [] f` in its table, and proves the runtime for every
calldata. `Verified.encodedCall` says nothing of the arguments of a raw method:
its call is the selector alone. `tarn audit --summary` marks each such method
with `no argument decoded`, and `tarn audit --claim` of that theorem lists their
selectors. `version` has no argument at all, and neither names it.

`make check` also runs the runtime in revm with what Solidity encodes and with
other offsets, lengths and short calldata
([test](../../evmrun/tests/raw.rs)). [Negative.lean](formal/Negative.lean) has
changed codes that the checker refuses.
