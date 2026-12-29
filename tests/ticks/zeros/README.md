# A loop whose words all start as zero

`sums` carries ten words from turn to turn and reads four more. All ten start as
zero, so each of ten slots at the head of the loop can hold each of them: there
are 3,628,800 ways. What it computes means nothing.

The generator does not try them one after the other. It leaves a slot open until
an instruction takes it, a turn ends or the words are returned, and then tries
the words for that slot alone. A wrong one fails at the same place at once.
[A test](../../../formal/Test/Tx/Heads.lean) compares the namings that can be
reached with a list of all of them. The search that tried whole orders stopped
here after 1,024 of them.

`make -C .. zeros` builds and proves this project, and
[the test in revm](../../../evmrun/tests/ticks.rs) runs it beside the same loop
in Rust.
