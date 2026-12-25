# A loop that carries eight words

`cross` carries eight words from turn to turn and reads four more, as many as
the `swap` of Uniswap V3 does. What it computes means nothing.

The witness says which slot of the stack holds which word at the head of the
loop, and the generator finds that by trying. Where several slots start with the
same word there are thousands of ways. `Heads` in
[Generate](../../../formal/Tarn/Tx/Generate.lean) makes one at a time and
begins with those that name the most words, and
[a test](../../../formal/Test/Tx/Heads.lean) compares their order with a list of
all of them. Before, that list was made first, and the ways that name every word
came late in it.

`make -C .. carried` builds and proves this project, and
[the test in revm](../../../evmrun/tests/ticks.rs) runs it beside the same loop
in Rust.
