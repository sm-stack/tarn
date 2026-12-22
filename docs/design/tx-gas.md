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
| erc20 | creation transaction | ok | 330622 | 2024632 |
| erc20 | transfer, new holder | ok | 29298 | 124518 |
| erc20 | transfer, old holder | ok | 12198 | 26598 |
| erc20 | transfer, to the sender | ok | 7398 | 14598 |
| erc20 | transfer, all of it | ok | 12198 | 26598 |
| erc20 | transfer, too much | reverts | 2419 | 2419 |
| erc20 | approve, new | ok | 24246 | 112166 |
| erc20 | approve, again | ok | 7146 | 14246 |
| erc20 | transferFrom, new holder | ok | 34553 | 136973 |
| erc20 | transferFrom, old holder | ok | 17453 | 39053 |
| erc20 | transferFrom, over the allowance | reverts | 2580 | 2580 |
| erc20 | approve, infinite | ok | 7146 | 14246 |
| erc20 | transferFrom, infinite | ok | 14524 | 28924 |
| erc20 | transferFrom, infinite, too much | reverts | 4748 | 4748 |
| erc20 | totalSupply | ok | 2203 | 2203 |
| erc20 | balanceOf | ok | 2314 | 2314 |
| erc20 | allowance | ok | 2427 | 2427 |
| erc20 | name | ok | 260 | 260 |
| erc20 | symbol | ok | 282 | 282 |
| erc20 | decimals | ok | 280 | 280 |
| erc20 | initialize, a second time | reverts | 2217 | 2217 |
| erc20 | unknown selector | reverts | 241 | 241 |
| erc20 | a byte short | reverts | 180 | 180 |
| erc20 | value where none is taken | reverts | 180 | 180 |
| erc20 | initialize | ok | 68298 | 332158 |
| vault | creation transaction | ok | 274609 | 1731693 |
| vault | deposit, first | ok | 49853 | 233093 |
| vault | deposit, later | ok | 15653 | 37253 |
| vault | deposit, the same words | ok | 12853 | 27253 |
| vault | deposit, over the cap | reverts | 12742 | 27142 |
| vault | deposit, a sum past 256 bits | reverts | 5361 | 12561 |
| vault | setOwner | ok | 5246 | 12446 |
| vault | setFee | ok | 6695 | 13895 |
| vault | setPaused | ok | 5269 | 12469 |
| vault | deposit, paused | reverts | 2345 | 2345 |
| vault | setOwner, by another | reverts | 209 | 209 |
| vault | setFee, by another | reverts | 232 | 232 |
| vault | setPaused, by another | reverts | 231 | 231 |
| vault | admin | ok | 107 | 107 |
| vault | cap | ok | 123 | 123 |
| vault | fields | ok | 6611 | 6611 |
| vault | unknown selector | reverts | 178 | 178 |
| vault | a byte short | reverts | 206 | 206 |
| vault | value where none is taken | reverts | 206 | 206 |
| permit | creation transaction | ok | 312510 | 1939886 |
| permit | permit, expired | reverts | 280 | 280 |
| permit | permit, another signer | reverts | 6061 | 6061 |
| permit | permit | ok | 50100 | 226040 |
| permit | permit, used | reverts | 6061 | 6061 |
| permit | transferFrom, new holder | ok | 34551 | 136971 |
| permit | transferFrom, old holder | ok | 17451 | 39051 |
| permit | transferFrom, to the owner | ok | 12651 | 27051 |
| permit | transferFrom, over the allowance | reverts | 2568 | 2568 |
| permit | totalSupply | ok | 2187 | 2187 |
| permit | balanceOf | ok | 2298 | 2298 |
| permit | allowance | ok | 2413 | 2413 |
| permit | nonces | ok | 2342 | 2342 |
| permit | DOMAIN_SEPARATOR | ok | 294 | 294 |
| permit | unknown selector | reverts | 181 | 181 |
| permit | a byte short | reverts | 251 | 251 |
| permit | value where none is taken | reverts | 251 | 251 |
| erc721 | creation transaction | ok | 217298 | 1377522 |
| erc721 | mint, new holder | ok | 46564 | 222604 |
| erc721 | mint, old holder | ok | 29464 | 124684 |
| erc721 | mint, by another | reverts | 250 | 250 |
| erc721 | mint, a second time | reverts | 2474 | 2474 |
| erc721 | mint, to nobody | reverts | 278 | 278 |
| erc721 | transferFrom, by the owner | ok | 36879 | 139299 |
| erc721 | transferFrom, to the owner | ok | 12179 | 19379 |
| erc721 | approve | ok | 26449 | 114369 |
| erc721 | approve, by another | reverts | 2384 | 2384 |
| erc721 | approve, no token | reverts | 2361 | 2361 |
| erc721 | getApproved | ok | 4487 | 4487 |
| erc721 | transferFrom, by another | reverts | 4683 | 4683 |
| erc721 | transferFrom, approved | ok | 22579 | 51379 |
| erc721 | transferFrom, not the owner | reverts | 2439 | 2439 |
| erc721 | transferFrom, to nobody | reverts | 2470 | 2470 |
| erc721 | transferFrom, no token | reverts | 2407 | 2407 |
| erc721 | ownerOf | ok | 2298 | 2298 |
| erc721 | ownerOf, no token | reverts | 2291 | 2291 |
| erc721 | getApproved, no token | reverts | 2313 | 2313 |
| erc721 | balanceOf | ok | 2292 | 2292 |
| erc721 | balanceOf, nobody | reverts | 118 | 118 |
| erc721 | unknown selector | reverts | 153 | 153 |
| erc721 | a byte short | reverts | 201 | 201 |
| erc721 | value where none is taken | reverts | 201 | 201 |
| router/vault | vault deposit, first | ok | 45981 | 222021 |
| router/vault | vault deposit, new holder | ok | 28881 | 124101 |
| router/vault | vault deposit, old holder | ok | 11781 | 26181 |
| router/vault | vault receive | ok | 11687 | 26087 |
| router/vault | vault receive, no value | ok | 6087 | 6087 |
| router/vault | vault fallback | ok | 11934 | 26334 |
| router/vault | vault fallback, no value | reverts | 275 | 275 |
| router/vault | vault withdraw | ok | 18883 | 35583 |
| router/vault | vault withdraw, all of it | ok | 18883 | 35583 |
| router/vault | vault withdraw, too much | reverts | 2613 | 2613 |
| router/vault | vault total | ok | 2307 | 2307 |
| router/vault | vault balanceOf | ok | 2439 | 2439 |
| router/vault | vault across | ok | 7779 | 8279 |
| router/vault | vault across, no code | reverts | 2951 | 3451 |
| router/vault | vault across, a revert | reverts | 3153 | 3653 |
| router/vault | vault, a byte short | reverts | 160 | 160 |
| router/vault | vault, value where none is taken | reverts | 160 | 160 |
| router/vault | router init | ok | 44394 | 220334 |
| router/vault | router init, a second time | reverts | 2279 | 2279 |
| router/vault | router put, new holder | ok | 64159 | 250099 |
| router/vault | router put, old holder | ok | 29959 | 54259 |
| router/vault | router take | ok | 37381 | 63981 |
| router/vault | router take, too much | reverts | 2441 | 2441 |
| router/vault | router shares | ok | 2444 | 2444 |
| router/vault | router backing | ok | 7659 | 8159 |
| router/vault | router proxy | ok | 5029 | 5429 |
| router/vault | router receive, by another | reverts | 2162 | 2162 |
| router/vault | router, a byte short | reverts | 208 | 208 |
| router/vault | router, value where none is taken | reverts | 208 | 208 |
| factory/factory | deploy, first | ok | 145760 | 869852 |
| factory/factory | deploy, later | ok | 128660 | 771932 |
| factory/factory | deploy, a taken address | reverts | 16494371 | 16499965 |
| factory/factory | deploy, for the factory | reverts | 122 | 122 |
| factory/factory | spawn | ok | 126272 | 769544 |
| factory/factory | collect | ok | 107432 | 472384 |
| factory/factory | collect, nothing there | ok | 107432 | 655984 |
| factory/factory | inspect, a wallet | ok | 5196 | 5696 |
| factory/factory | inspect, nobody | ok | 5196 | 5696 |
| factory/factory | unknown selector | reverts | 106 | 106 |
| factory/factory | a byte short | reverts | 89 | 89 |
| factory/factory | value where none is taken | reverts | 89 | 89 |
| factory/factory | wallet receive | ok | 21 | 21 |
| factory/factory | wallet owner | ok | 2224 | 2224 |
| factory/factory | wallet pay | ok | 11651 | 14351 |
| factory/factory | wallet pay, by another | reverts | 2300 | 2300 |
| factory/factory | wallet pay, a revert | reverts | 11686 | 14386 |
| factory/factory | wallet close, by another | reverts | 2340 | 2340 |
| factory/factory | wallet close | ok | 9943 | 10343 |
| factory/factory | wallet, unknown selector | reverts | 163 | 163 |
| payouts | payAll, none | ok | 2658 | 2658 |
| payouts | payAll, 1 | ok | 33521 | 124241 |
| payouts | payAll, 4 | ok | 44310 | 61510 |
| payouts | payAll, the second refuses | reverts | 20913 | 26313 |
| payouts | payAll, two lengths | reverts | 374 | 374 |
| payouts | payOne | ok | 14558 | 24458 |
| payouts | payOne, told | ok | 14729 | 24629 |
| payouts | payOne, told in vain, first | ok | 36900 | 134820 |
| payouts | payOne, told in vain, later | ok | 19800 | 36900 |
| payouts | payOne, refused | reverts | 9517 | 12217 |
| payouts | makeAll, none | ok | 2302 | 2302 |
| payouts | makeAll, 1 | ok | 78301 | 428387 |
| payouts | makeAll, 3 | ok | 173193 | 966791 |
| payouts | makeAll, the second is taken | reverts | 16495408 | 16211449 |
| payouts | unknown selector | reverts | 103 | 103 |
| errors | deposit, new holder | ok | 24445 | 112465 |
| errors | deposit, old holder | ok | 7345 | 14545 |
| errors | withdraw | ok | 14235 | 23735 |
| errors | withdraw, too much | reverts | 4492 | 4492 |
| errors | withdrawPlain | ok | 14259 | 23759 |
| errors | withdrawPlain, too much | reverts | 4484 | 4484 |
| errors | sum, 1 | ok | 22613 | 110533 |
| errors | sum, 3 | ok | 5791 | 12891 |
| errors | sum, the second is over | reverts | 587 | 587 |
| errors | range | ok | 301 | 301 |
| errors | range, low is zero | reverts | 205 | 205 |
| errors | range, below | reverts | 277 | 277 |
| errors | range, above | reverts | 322 | 322 |
| errors | close, by another | reverts | 2277 | 2277 |
| errors | close | ok | 5167 | 12367 |
| errors | deposit, closed | reverts | 2234 | 2234 |
| errors | withdraw, closed | reverts | 2261 | 2261 |
| errors | withdrawPlain, closed | reverts | 2270 | 2270 |
| errors | unknown selector | reverts | 162 | 162 |
| errors | a byte short | reverts | 112 | 112 |
| errors | value where none is taken | reverts | 112 | 112 |
| deployer | creation transaction | ok | 168820 | 981994 |
| deployer | operator | ok | 101 | 101 |
| deployer | make, by the operator | ok | 83303 | 440689 |
| deployer | make, by another | reverts | 2290 | 2290 |
| deployer | make, zero | reverts | 2313 | 2313 |
| deployer | make, a taken address | reverts | 16494707 | 16500413 |
| deployer | open, by another | reverts | 159 | 159 |
| deployer | open | ok | 5186 | 12386 |
| deployer | make, opened | ok | 66203 | 342769 |
| deployer | open, off | ok | 5186 | 12386 |
| deployer | unknown selector | reverts | 84 | 84 |
| deployer | a byte short | reverts | 112 | 112 |
| deployer | value where none is taken | reverts | 112 | 112 |
| pool | creation transaction | ok | 869233 | 5986993 |
| pool | swap, no shares yet | reverts | 2596 | 2596 |
| pool | seed | ok | 75395 | 340255 |
| pool | seed, a second time | reverts | 2544 | 2544 |
| pool | swap, new price sums | ok | 64175 | 255415 |
| pool | swap, later | ok | 29975 | 59575 |
| pool | swap, in the same second | ok | 24375 | 39575 |
| pool | swap, the other way | ok | 24375 | 39575 |
| pool | swap, expired | reverts | 464 | 464 |
| pool | swap, less than asked | reverts | 9823 | 9823 |
| pool | swap, nothing out | reverts | 9813 | 9813 |
| pool | mint, new holder | ok | 46021 | 149241 |
| pool | mint, old holder | ok | 28921 | 51321 |
| pool | mint, more than allowed | reverts | 9630 | 9630 |
| pool | burn | ok | 28920 | 51320 |
| pool | burn, less than asked | reverts | 14713 | 21913 |
| pool | burn, too much | reverts | 11629 | 11629 |
| pool | burn, all of it | ok | 28920 | 51320 |
| pool | collect | ok | 11274 | 19274 |
| pool | collect, nothing there | ok | 8474 | 9274 |
| pool | collect, by another | reverts | 336 | 336 |
| pool | setFee | ok | 6273 | 13473 |
| pool | setFee, too high | reverts | 213 | 213 |
| pool | setFee, by another | reverts | 208 | 208 |
| pool | reserves | ok | 2282 | 2282 |
| pool | sharesOf | ok | 2312 | 2312 |
| pool | swap, the token refuses | reverts | 19179 | 33979 |
| pool | unknown selector | reverts | 220 | 220 |
| pool | a byte short | reverts | 195 | 195 |
| pool | value where none is taken | reverts | 195 | 195 |

| Project | Runtime bytes | Deposit, Osaka | Deposit, Glamsterdam |
| --- | --- | --- | --- |
| erc20 | 959 | 191800 | 1467270 |
| vault | 849 | 169800 | 1298970 |
| permit | 975 | 195000 | 1491750 |
| erc721 | 724 | 144800 | 1107720 |
| router/vault | 748 | 149600 | 1144440 |
| router/router | 684 | 136800 | 1046520 |
| factory/factory | 811 | 162200 | 1240830 |
| factory/wallet | 223 | 44600 | 341190 |
| payouts | 867 | 173400 | 1326510 |
| errors | 787 | 157400 | 1204110 |
| deployer | 397 | 79400 | 607410 |
| pool | 3569 | 713800 | 5460570 |

## What the stack costs

`--stack` splits a call that succeeds in two. *Fixed* is storage, logs, calls,
creations and precompiles, which no arrangement of the stack changes. *The
rest* is what the code decides on, by kind of opcode. These are hot methods of
four projects and two views, under Osaka:

| Project | Path | Gas | Fixed | The rest | SWAP, POP | DUP | PUSH | Memory | Jumps | Computing | SWAP, POP of the rest |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| erc20 | transfer, old holder | 12198 | 11756 | 442 | 31 | 57 | 102 | 24 | 81 | 147 | 7.0% |
| erc20 | transferFrom, old holder | 17453 | 16756 | 697 | 38 | 93 | 148 | 36 | 121 | 261 | 5.5% |
| vault | deposit, later | 15653 | 15100 | 553 | 30 | 75 | 157 | 6 | 161 | 124 | 5.4% |
| vault | fields | 6611 | 6300 | 311 | 38 | 30 | 96 | 42 | 41 | 64 | 12.2% |
| payouts | payAll, 4 | 44310 | 42724 | 1586 | 121 | 303 | 387 | 18 | 345 | 412 | 7.6% |
| payouts | payOne, told | 14729 | 14400 | 329 | 24 | 36 | 115 | 15 | 74 | 65 | 7.3% |
| payouts | makeAll, 3 | 173193 | 172562 | 631 | 50 | 81 | 192 | 18 | 175 | 115 | 7.9% |
| pool | swap, in the same second | 24375 | 22500 | 1875 | 223 | 399 | 390 | 54 | 320 | 489 | 11.9% |
| pool | swap, later | 29975 | 28100 | 1875 | 223 | 399 | 390 | 54 | 320 | 489 | 11.9% |
| pool | swap, new price sums | 64175 | 62300 | 1875 | 223 | 399 | 390 | 54 | 320 | 489 | 11.9% |
| pool | mint, old holder | 28921 | 27400 | 1521 | 172 | 279 | 365 | 69 | 288 | 348 | 11.3% |
| pool | burn | 28920 | 27500 | 1420 | 153 | 255 | 353 | 60 | 267 | 332 | 10.8% |
| pool | seed | 75395 | 74300 | 1095 | 85 | 159 | 310 | 66 | 237 | 238 | 7.8% |
| pool | collect | 11274 | 10532 | 742 | 35 | 84 | 254 | 45 | 176 | 148 | 4.7% |
| pool | reserves | 2282 | 2100 | 182 | 22 | 18 | 63 | 18 | 21 | 40 | 12.1% |

The figures decide whether the layout needs a second layer that plans the
stack across a whole method. It is worth its cost if SWAP and POP take more
than 15% of the rest, or if no layout reaches a word. Neither holds. The
largest share of all 110 paths that `--stack` prints is 12.2%, in `fields` of
tests/vault. A swap in tests/pool has up to 24 words on the stack and a mint
28. The kept layouts reach each word they use and spill none to memory. One
kind of candidate, which keeps local words in memory, does fail there for want
of reach, and another is taken.

`--against` does not read this table. Print it again after a change to the
layout.
