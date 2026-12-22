# Gas of the Tx projects

What each method of the projects under [tests](../../tests) costs on every
path that ends in another way, those that revert too. The two columns are the
two forks an optimization is judged by:

- **Osaka**: a byte of deployed code costs 200 gas.
- **Glamsterdam**: a byte costs 1,530 gas, and a new slot or account costs
  more as well (EIP-8037, with the prices of EIP-2780 and EIP-8038 that revm
  has under `AMSTERDAM`). State gas is counted in the figure.

The figures are execution gas before refunds, measured by revm: the
transaction's gas less that of the same transaction to a code that is only
STOP. The rows of a creation are whole transactions. The deposit is what the
bytes of the runtime cost once.

```bash
cargo run --release -p evmrun --example txgas                  # print the tables
cargo run --release -p evmrun --example txgas -- --against docs/design/tx-gas.md
cargo run --release -p evmrun --example txgas -- --stack       # what the code itself spends, by kind of opcode
```

The second compares with this page and fails where a call that succeeds costs
more. `make check-tx` ends with it, and an optimization goes in only if none
does. Build the projects first.

| Project | Path | Ends | Osaka | Glamsterdam |
| --- | --- | --- | --- | --- |
| erc20 | creation transaction | ok | 322093 | 1964227 |
| erc20 | transfer, new holder | ok | 29276 | 124496 |
| erc20 | transfer, old holder | ok | 12176 | 26576 |
| erc20 | transfer, to the sender | ok | 7376 | 14576 |
| erc20 | transfer, all of it | ok | 12176 | 26576 |
| erc20 | transfer, too much | reverts | 2410 | 2410 |
| erc20 | approve, new | ok | 24227 | 112147 |
| erc20 | approve, again | ok | 7127 | 14227 |
| erc20 | transferFrom, new holder | ok | 34525 | 136945 |
| erc20 | transferFrom, old holder | ok | 17425 | 39025 |
| erc20 | transferFrom, over the allowance | reverts | 2562 | 2562 |
| erc20 | approve, infinite | ok | 7127 | 14227 |
| erc20 | transferFrom, infinite | ok | 14496 | 28896 |
| erc20 | transferFrom, infinite, too much | reverts | 4730 | 4730 |
| erc20 | totalSupply | ok | 2203 | 2203 |
| erc20 | balanceOf | ok | 2308 | 2308 |
| erc20 | allowance | ok | 2409 | 2409 |
| erc20 | name | ok | 260 | 260 |
| erc20 | symbol | ok | 282 | 282 |
| erc20 | decimals | ok | 280 | 280 |
| erc20 | initialize, a second time | reverts | 2214 | 2214 |
| erc20 | unknown selector | reverts | 241 | 241 |
| erc20 | a byte short | reverts | 177 | 177 |
| erc20 | value where none is taken | reverts | 177 | 177 |
| erc20 | initialize | ok | 68285 | 332145 |
| vault | creation transaction | ok | 258728 | 1618710 |
| vault | deposit, first | ok | 49702 | 232842 |
| vault | deposit, later | ok | 15502 | 37002 |
| vault | deposit, the same words | ok | 12702 | 27002 |
| vault | deposit, over the cap | reverts | 12591 | 26891 |
| vault | deposit, a sum past 256 bits | reverts | 5339 | 12539 |
| vault | setOwner | ok | 5232 | 12432 |
| vault | setFee | ok | 6686 | 13886 |
| vault | setPaused | ok | 5263 | 12463 |
| vault | deposit, paused | reverts | 2345 | 2345 |
| vault | setOwner, by another | reverts | 209 | 209 |
| vault | setFee, by another | reverts | 232 | 232 |
| vault | setPaused, by another | reverts | 231 | 231 |
| vault | admin | ok | 107 | 107 |
| vault | cap | ok | 123 | 123 |
| vault | fields | ok | 6586 | 6586 |
| vault | unknown selector | reverts | 178 | 178 |
| vault | a byte short | reverts | 206 | 206 |
| vault | value where none is taken | reverts | 206 | 206 |
| permit | creation transaction | ok | 306143 | 1894943 |
| permit | permit, expired | reverts | 279 | 279 |
| permit | permit, another signer | reverts | 6042 | 6042 |
| permit | permit | ok | 50076 | 226016 |
| permit | permit, used | reverts | 6042 | 6042 |
| permit | transferFrom, new holder | ok | 34516 | 136936 |
| permit | transferFrom, old holder | ok | 17416 | 39016 |
| permit | transferFrom, to the owner | ok | 12616 | 27016 |
| permit | transferFrom, over the allowance | reverts | 2542 | 2542 |
| permit | totalSupply | ok | 2187 | 2187 |
| permit | balanceOf | ok | 2292 | 2292 |
| permit | allowance | ok | 2398 | 2398 |
| permit | nonces | ok | 2336 | 2336 |
| permit | DOMAIN_SEPARATOR | ok | 294 | 294 |
| permit | unknown selector | reverts | 181 | 181 |
| permit | a byte short | reverts | 248 | 248 |
| permit | value where none is taken | reverts | 248 | 248 |
| erc721 | creation transaction | ok | 214884 | 1360478 |
| erc721 | mint, new holder | ok | 46558 | 222598 |
| erc721 | mint, old holder | ok | 29458 | 124678 |
| erc721 | mint, by another | reverts | 250 | 250 |
| erc721 | mint, a second time | reverts | 2468 | 2468 |
| erc721 | mint, to nobody | reverts | 272 | 272 |
| erc721 | transferFrom, by the owner | ok | 36864 | 139284 |
| erc721 | transferFrom, to the owner | ok | 12164 | 19364 |
| erc721 | approve | ok | 26441 | 114361 |
| erc721 | approve, by another | reverts | 2384 | 2384 |
| erc721 | approve, no token | reverts | 2361 | 2361 |
| erc721 | getApproved | ok | 4487 | 4487 |
| erc721 | transferFrom, by another | reverts | 4665 | 4665 |
| erc721 | transferFrom, approved | ok | 22564 | 51364 |
| erc721 | transferFrom, not the owner | reverts | 2430 | 2430 |
| erc721 | transferFrom, to nobody | reverts | 2452 | 2452 |
| erc721 | transferFrom, no token | reverts | 2407 | 2407 |
| erc721 | ownerOf | ok | 2298 | 2298 |
| erc721 | ownerOf, no token | reverts | 2291 | 2291 |
| erc721 | getApproved, no token | reverts | 2313 | 2313 |
| erc721 | balanceOf | ok | 2286 | 2286 |
| erc721 | balanceOf, nobody | reverts | 109 | 109 |
| erc721 | unknown selector | reverts | 153 | 153 |
| erc721 | a byte short | reverts | 201 | 201 |
| erc721 | value where none is taken | reverts | 201 | 201 |
| router/vault | vault deposit, first | ok | 45971 | 222011 |
| router/vault | vault deposit, new holder | ok | 28871 | 124091 |
| router/vault | vault deposit, old holder | ok | 11771 | 26171 |
| router/vault | vault receive | ok | 11679 | 26079 |
| router/vault | vault receive, no value | ok | 6079 | 6079 |
| router/vault | vault fallback | ok | 11850 | 26250 |
| router/vault | vault fallback, no value | reverts | 197 | 197 |
| router/vault | vault withdraw | ok | 18848 | 35548 |
| router/vault | vault withdraw, all of it | ok | 18848 | 35548 |
| router/vault | vault withdraw, too much | reverts | 2590 | 2590 |
| router/vault | vault total | ok | 2263 | 2263 |
| router/vault | vault balanceOf | ok | 2374 | 2374 |
| router/vault | vault across | ok | 7604 | 8104 |
| router/vault | vault across, no code | reverts | 2861 | 3361 |
| router/vault | vault across, a revert | reverts | 3043 | 3543 |
| router/vault | vault, a byte short | reverts | 143 | 143 |
| router/vault | vault, value where none is taken | reverts | 143 | 143 |
| router/vault | router init | ok | 44386 | 220326 |
| router/vault | router init, a second time | reverts | 2283 | 2283 |
| router/vault | router put, new holder | ok | 64109 | 250049 |
| router/vault | router put, old holder | ok | 29909 | 54209 |
| router/vault | router take | ok | 37295 | 63895 |
| router/vault | router take, too much | reverts | 2397 | 2397 |
| router/vault | router shares | ok | 2379 | 2379 |
| router/vault | router backing | ok | 7499 | 7999 |
| router/vault | router proxy | ok | 4941 | 5341 |
| router/vault | router receive, by another | reverts | 2162 | 2162 |
| router/vault | router, a byte short | reverts | 170 | 170 |
| router/vault | router, value where none is taken | reverts | 170 | 170 |
| factory/factory | deploy, first | ok | 140320 | 828502 |
| factory/factory | deploy, later | ok | 123220 | 730582 |
| factory/factory | deploy, a taken address | reverts | 16494371 | 16499964 |
| factory/factory | deploy, for the factory | reverts | 107 | 107 |
| factory/factory | spawn | ok | 120846 | 728208 |
| factory/factory | collect | ok | 101947 | 430989 |
| factory/factory | collect, nothing there | ok | 101947 | 614589 |
| factory/factory | inspect, a wallet | ok | 5190 | 5690 |
| factory/factory | inspect, nobody | ok | 5190 | 5690 |
| factory/factory | unknown selector | reverts | 106 | 106 |
| factory/factory | a byte short | reverts | 86 | 86 |
| factory/factory | value where none is taken | reverts | 86 | 86 |
| factory/factory | wallet receive | ok | 21 | 21 |
| factory/factory | wallet owner | ok | 2222 | 2222 |
| factory/factory | wallet pay | ok | 11619 | 14319 |
| factory/factory | wallet pay, by another | reverts | 2283 | 2283 |
| factory/factory | wallet pay, a revert | reverts | 11654 | 14354 |
| factory/factory | wallet close, by another | reverts | 2304 | 2304 |
| factory/factory | wallet close | ok | 9901 | 10301 |
| factory/factory | wallet, unknown selector | reverts | 127 | 127 |
| payouts | payAll, none | ok | 2653 | 2653 |
| payouts | payAll, 1 | ok | 33430 | 124150 |
| payouts | payAll, 4 | ok | 43961 | 61161 |
| payouts | payAll, the second refuses | reverts | 20752 | 26152 |
| payouts | payAll, two lengths | reverts | 371 | 371 |
| payouts | payOne | ok | 14520 | 24420 |
| payouts | payOne, told | ok | 14682 | 24582 |
| payouts | payOne, told in vain, first | ok | 36853 | 134773 |
| payouts | payOne, told in vain, later | ok | 19753 | 36853 |
| payouts | payOne, refused | reverts | 9491 | 12191 |
| payouts | makeAll, none | ok | 2277 | 2277 |
| payouts | makeAll, 1 | ok | 78270 | 428356 |
| payouts | makeAll, 3 | ok | 173150 | 966748 |
| payouts | makeAll, the second is taken | reverts | 16495408 | 16211449 |
| payouts | unknown selector | reverts | 84 | 84 |
| errors | deposit, new holder | ok | 24434 | 112454 |
| errors | deposit, old holder | ok | 7334 | 14534 |
| errors | withdraw | ok | 14199 | 23699 |
| errors | withdraw, too much | reverts | 4476 | 4476 |
| errors | withdrawPlain | ok | 14223 | 23723 |
| errors | withdrawPlain, too much | reverts | 4470 | 4470 |
| errors | sum, 1 | ok | 22579 | 110499 |
| errors | sum, 3 | ok | 5723 | 12823 |
| errors | sum, the second is over | reverts | 539 | 539 |
| errors | range | ok | 298 | 298 |
| errors | range, low is zero | reverts | 202 | 202 |
| errors | range, below | reverts | 274 | 274 |
| errors | range, above | reverts | 319 | 319 |
| errors | close, by another | reverts | 2253 | 2253 |
| errors | close | ok | 5153 | 12353 |
| errors | deposit, closed | reverts | 2231 | 2231 |
| errors | withdraw, closed | reverts | 2258 | 2258 |
| errors | withdrawPlain, closed | reverts | 2267 | 2267 |
| errors | unknown selector | reverts | 159 | 159 |
| errors | a byte short | reverts | 109 | 109 |
| errors | value where none is taken | reverts | 109 | 109 |
| deployer | creation transaction | ok | 167054 | 969588 |
| deployer | operator | ok | 101 | 101 |
| deployer | make, by the operator | ok | 83289 | 440675 |
| deployer | make, by another | reverts | 2287 | 2287 |
| deployer | make, zero | reverts | 2310 | 2310 |
| deployer | make, a taken address | reverts | 16494707 | 16500413 |
| deployer | open, by another | reverts | 159 | 159 |
| deployer | open | ok | 5180 | 12380 |
| deployer | make, opened | ok | 66189 | 342755 |
| deployer | open, off | ok | 5180 | 12380 |
| deployer | unknown selector | reverts | 84 | 84 |
| deployer | a byte short | reverts | 112 | 112 |
| deployer | value where none is taken | reverts | 112 | 112 |
| pool | creation transaction | ok | 799102 | 5488542 |
| pool | swap, no shares yet | reverts | 2588 | 2588 |
| pool | seed | ok | 75082 | 339942 |
| pool | seed, a second time | reverts | 2544 | 2544 |
| pool | swap, new price sums | ok | 63755 | 254995 |
| pool | swap, later | ok | 29555 | 59155 |
| pool | swap, in the same second | ok | 23955 | 39155 |
| pool | swap, the other way | ok | 23955 | 39155 |
| pool | swap, expired | reverts | 464 | 464 |
| pool | swap, less than asked | reverts | 9732 | 9732 |
| pool | swap, nothing out | reverts | 9731 | 9731 |
| pool | mint, new holder | ok | 45802 | 149022 |
| pool | mint, old holder | ok | 28702 | 51102 |
| pool | mint, more than allowed | reverts | 9597 | 9597 |
| pool | burn | ok | 28683 | 51083 |
| pool | burn, less than asked | reverts | 14622 | 21822 |
| pool | burn, too much | reverts | 11568 | 11568 |
| pool | burn, all of it | ok | 28683 | 51083 |
| pool | collect | ok | 11229 | 19229 |
| pool | collect, nothing there | ok | 8429 | 9229 |
| pool | collect, by another | reverts | 327 | 327 |
| pool | setFee | ok | 6248 | 13448 |
| pool | setFee, too high | reverts | 210 | 210 |
| pool | setFee, by another | reverts | 199 | 199 |
| pool | reserves | ok | 2263 | 2263 |
| pool | sharesOf | ok | 2303 | 2303 |
| pool | swap, the token refuses | reverts | 18781 | 33581 |
| pool | unknown selector | reverts | 220 | 220 |
| pool | a byte short | reverts | 195 | 195 |
| pool | value where none is taken | reverts | 195 | 195 |

| Project | Runtime bytes | Deposit, Osaka | Deposit, Glamsterdam |
| --- | --- | --- | --- |
| erc20 | 920 | 184000 | 1407600 |
| vault | 776 | 155200 | 1187280 |
| permit | 946 | 189200 | 1447380 |
| erc721 | 713 | 142600 | 1090890 |
| router/vault | 680 | 136000 | 1040400 |
| router/router | 616 | 123200 | 942480 |
| factory/factory | 754 | 150800 | 1153620 |
| factory/wallet | 196 | 39200 | 299880 |
| payouts | 697 | 139400 | 1066410 |
| errors | 734 | 146800 | 1123020 |
| deployer | 389 | 77800 | 595170 |
| pool | 3247 | 649400 | 4967910 |

## What the stack costs

`--stack` splits a call that succeeds in two. *Fixed* is storage, logs, calls,
creations and precompiles, which no arrangement of the stack changes. *The
rest* is what the code decides on, by kind of opcode. These are hot methods of
four projects and two views, under Osaka:

| Project | Path | Gas | Fixed | The rest | SWAP, POP | DUP | PUSH | Memory | Jumps | Computing | SWAP, POP of the rest |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| erc20 | transfer, old holder | 12176 | 11756 | 420 | 21 | 51 | 102 | 24 | 81 | 141 | 5.0% |
| erc20 | transferFrom, old holder | 17425 | 16756 | 669 | 28 | 84 | 148 | 36 | 121 | 252 | 4.2% |
| vault | deposit, later | 15502 | 15000 | 502 | 27 | 66 | 143 | 6 | 151 | 109 | 5.4% |
| vault | fields | 6586 | 6300 | 286 | 35 | 21 | 92 | 42 | 41 | 55 | 12.2% |
| payouts | payAll, 4 | 43961 | 42724 | 1237 | 79 | 243 | 314 | 18 | 257 | 326 | 6.4% |
| payouts | payOne, told | 14682 | 14400 | 282 | 12 | 39 | 95 | 15 | 74 | 47 | 4.3% |
| payouts | makeAll, 3 | 173150 | 172562 | 588 | 41 | 84 | 176 | 18 | 175 | 94 | 7.0% |
| pool | swap, in the same second | 23955 | 22300 | 1655 | 169 | 342 | 356 | 54 | 310 | 424 | 10.2% |
| pool | swap, later | 29555 | 27900 | 1655 | 169 | 342 | 356 | 54 | 310 | 424 | 10.2% |
| pool | swap, new price sums | 63755 | 62100 | 1655 | 169 | 342 | 356 | 54 | 310 | 424 | 10.2% |
| pool | mint, old holder | 28702 | 27300 | 1402 | 138 | 252 | 344 | 69 | 278 | 321 | 9.8% |
| pool | burn | 28683 | 27400 | 1283 | 107 | 222 | 332 | 60 | 257 | 305 | 8.3% |
| pool | seed | 75082 | 74100 | 982 | 65 | 129 | 290 | 66 | 227 | 205 | 6.6% |
| pool | collect | 11229 | 10532 | 697 | 32 | 75 | 242 | 45 | 176 | 127 | 4.6% |
| pool | reserves | 2263 | 2100 | 163 | 17 | 15 | 58 | 18 | 21 | 34 | 10.4% |

The figures decide whether the layout needs a second layer that plans the
stack across a whole method. It is worth its cost if SWAP and POP take more
than 15% of the rest, or if no layout reaches a word. Neither holds. The
largest share of all 110 paths that `--stack` prints is 12.2%, in `fields` of
tests/vault. A swap in tests/pool has up to 22 words on the stack and a mint
26. The kept layouts reach each word they use and spill none to memory. One
kind of candidate, which keeps local words in memory, does fail there for want
of reach, and another is taken.

`--against` does not read this table. Print it again after a change to the
layout.
