# A loop that carries signed words

A pool in the shapes of Uniswap V3, without its prices: a tick costs what the
liquidity there is.

`swap` crosses at most sixteen ticks. It carries an `I256`, an `I24` and a
`U256` from turn to turn, leaves the loop where the rest does not pay for the
next tick, and changes the liquidity only at a tick that is initialized.
`richest` carries an `Address`, an `I256` and a `Bool` over an array. The
theorems see each of these as a word: `Link.recoded` says that the loop over
words is the loop as written.

`zeroForOne` picks between two values five times. Such an `if` is no jump: both
values are computed, and the flag takes one. `settle` calls
`uniswapV3SwapCallback(int256,int256,bytes)` on its sender.

[tests/foundry](../foundry/README.md) runs it beside the same contract written in
Solidity. [Negative.lean](formal/Negative.lean) changes the loop's code and what
the witness says of its head.

**Limits.** A loop keeps all that it needs on the stack, and the search for a
layout takes most of the three and a half minutes of this build. With a price
limit, a recipient, the prices and the `bytes` of the callback as well the
optimizer found none. The real `swap` has to be split, or needs the memory for
what it carries.
