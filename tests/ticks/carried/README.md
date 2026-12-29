# A loop that carries eight words

`cross` carries eight words from turn to turn and reads four more, as many as
the `swap` of Uniswap V3 does. What it computes means nothing.

The witness says which slot of the stack holds which word at the head of the
loop. Where several slots start with the same word there are thousands of ways.
The generator leaves such a slot open and goes through the turn. An instruction
that takes an open slot says what it wants there, and `headed` in
[Generate](../../../formal/Tarn/Tx/Generate.lean) tries the words for that slot
alone. [zeros](../zeros/README.md) has ten words that all start alike.

`keyed` has a hash of packed parts, of which the check of a loop has to know
that it is a word: it asks so of every node of the contract.
[Negative](formal/Negative.lean) adds a node that may be none, and the loop is
refused.

`make -C .. carried` builds and proves this project, and
[the test in revm](../../../evmrun/tests/ticks.rs) runs it beside the same loop
in Rust.
