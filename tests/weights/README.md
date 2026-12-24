# Which calls pay for fewer bytes

Three methods begin with `accrue`, so the code holds it three times.
[Tarn.toml](Tarn.toml) lets a call that returns pay 40 gas for bytes, and says
that `stake` is called twenty times for each call of another method:

```toml
max_regress = 40

[weights]
stake = 20
```

`leave` and `setRate` then share the end of `accrue`, which writes the log, and
`stake` keeps a copy of its own. Bytes, and the most gas over the first line that
a call which returns pays, with 5,000 optimizer runs under Osaka:

| Keys | Bytes | `stake` | `leave` | `setRate` |
| --- | ---: | ---: | ---: | ---: |
| neither | 599 | 0 | 0 | 0 |
| `max_regress` | 575 | 0 | 0 | 0 |
| both, as proved | 550 | 0 | 30 | 30 |
| neither, under a limit of 500 B | 485 | 63 | 63 | 30 |

With `max_regress` alone only the jump to a revert is shared: were all three
called alike, the bytes would not be worth 30 gas a call. The last line is what a
contract over the EIP-170 limit gets, with a limit made up for the test. Under
400 B no layout fits, and the build is that of the first line.

`make check` proves the build of the third line. [Negative.lean](formal/Negative.lean)
changes the shared code, which the checker refuses for the two methods that enter
it and not for `stake`, and then the copy that `stake` has, the other way round.
[The test in revm](../../evmrun/tests/weights.rs) makes the other three builds
and compares results, logs and storage. Those three have no proof here.
