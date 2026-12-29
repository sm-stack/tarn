# Words with a name, computed slots and throws

What the reader takes as it is written, in
[Main.lean](formal/Main.lean):

- A row of `let`s that each use the one before twice is computed once: in
  straight-line code, on one side of an `if`, after both sides and in the body
  of a loop.
  `chain` has 16 of them one after another. Written out at each use they are
  65,536 products. A word that a helper returns is named in the same way.
- `named` and `written` are one method with names and without. The test asks
  that each path costs the same gas from the start of the method.
- `readSlot`, `sload` and `tload` take a slot that the method computed, as
  `sstore` and `tstore` do.
  `brief` takes `100 + i` and `i + 100`, which are two nodes of one word, and
  `itemSeen` the first alone. The code has the methods by halves of their
  selectors and `brief` before `itemSeen`, so the witness has to take the node
  that each read asks for.
- `throw []` and `throw` of an `error!` stand on either side of an `if`, as a
  term or as an early exit of a `do`.

[Statements.lean](formal/Statements.lean) proves the runtime. `make check` also
runs it in revm against the same methods in Rust, with the storage after each
call and each revert byte for byte ([test](../../evmrun/tests/names.rs)).

A word used twice or more gets a name, be it a `U256`, a `Bytes32` (`digest`) or
an `int256` (`signed`), and also as the key of a mapping (`entry`). An `Address`
and a `Bool` get none, since the name would cost their mask or their test again.
[DESIGN.md](../../formal/Tarn/Tx/DESIGN.md#words-that-a-let-names) has the reasons,
and what is not named.
