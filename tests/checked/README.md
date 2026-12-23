# Checked arithmetic and comparisons

`*`, `/` and `%` on `U256`, the six comparisons of `U256` and `Address`, and
helpers of the same file, in a `Tx`, a `View` and a `Query`.
[Main.lean](formal/Main.lean) is written as a first contract is: no
`set_option` and no `tx_inline`. [Statements.lean](formal/Statements.lean) has
no list of names.

`Verified.bytecode` says that the runtime does what `dispatch` does. That
`a * b` in the source reverts with `Panic(0x11)` where the product does not fit
is `Tarn.Tx.Link.mul_checked` with `Tarn.Surface.Checked.mul_eq`. `make check`
also runs the code in revm on words of every size, against the arithmetic of
`U256` in Rust, and compares each panic byte for byte
([test](../../evmrun/tests/checked.rs)).

What the frontend refuses, and where it says so, is in
[Frontend.lean](../../formal/Test/Tx/Frontend.lean).
