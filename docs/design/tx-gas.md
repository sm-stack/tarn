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

In `market`, `flash` and `ticks` a row that sends `bytes` on includes what the callee
spends: a supplier that is an EIP-7702 account with a STOP for its code, or a
token and a borrower that only answer.

`region` is tests/region as its Tarn.toml builds it, for size. `region, for gas`
is the same source with `opt = "gas"`, from the `out/Gas.hex` that
`make -C tests/region check` leaves.

```bash
cargo run --release -p evmrun --example txgas                  # print the tables
cargo run --release -p evmrun --example txgas -- --against docs/design/tx-gas.md
cargo run --release -p evmrun --example txgas -- --stack       # what the code itself spends, by kind of opcode
```

The second compares with this page. It fails where a call that succeeds costs
more, or one that reverts costs over 16 more, under either fork. Each revert
that costs more is listed below the table, also one within the 16.
`make check-tx` ends with it, and an optimization goes in only if it passes.
Build the projects first.

| Project | Path | Ends | Osaka | Glamsterdam |
| --- | --- | --- | --- | --- |
| erc20 | creation transaction | ok | 313041 | 1899309 |
| erc20 | transfer, new holder | ok | 29267 | 124487 |
| erc20 | transfer, old holder | ok | 12167 | 26567 |
| erc20 | transfer, to the sender | ok | 7367 | 14567 |
| erc20 | transfer, all of it | ok | 12167 | 26567 |
| erc20 | transfer, too much | reverts | 2410 | 2410 |
| erc20 | approve, new | ok | 24227 | 112147 |
| erc20 | approve, again | ok | 7127 | 14227 |
| erc20 | transferFrom, new holder | ok | 34516 | 136936 |
| erc20 | transferFrom, old holder | ok | 17416 | 39016 |
| erc20 | transferFrom, over the allowance | reverts | 2562 | 2562 |
| erc20 | approve, infinite | ok | 7127 | 14227 |
| erc20 | transferFrom, infinite | ok | 14487 | 28887 |
| erc20 | transferFrom, infinite, too much | reverts | 4730 | 4730 |
| erc20 | totalSupply | ok | 2203 | 2203 |
| erc20 | balanceOf | ok | 2308 | 2308 |
| erc20 | allowance | ok | 2409 | 2409 |
| erc20 | name | ok | 260 | 260 |
| erc20 | symbol | ok | 282 | 282 |
| erc20 | decimals | ok | 276 | 276 |
| erc20 | initialize, a second time | reverts | 2211 | 2211 |
| erc20 | unknown selector | reverts | 239 | 239 |
| erc20 | a byte short | reverts | 177 | 177 |
| erc20 | value where none is taken | reverts | 177 | 177 |
| erc20 | initialize | ok | 68282 | 332142 |
| vault | creation transaction | ok | 253964 | 1584680 |
| vault | deposit, first | ok | 49692 | 232832 |
| vault | deposit, later | ok | 15492 | 36992 |
| vault | deposit, the same words | ok | 12692 | 26992 |
| vault | deposit, over the cap | reverts | 12581 | 26881 |
| vault | deposit, a sum past 256 bits | reverts | 5329 | 12529 |
| vault | setOwner | ok | 5228 | 12428 |
| vault | setFee | ok | 6685 | 13885 |
| vault | setPaused | ok | 5259 | 12459 |
| vault | deposit, paused | reverts | 2338 | 2338 |
| vault | setOwner, by another | reverts | 207 | 207 |
| vault | setFee, by another | reverts | 233 | 233 |
| vault | setPaused, by another | reverts | 229 | 229 |
| vault | admin | ok | 107 | 107 |
| vault | cap | ok | 123 | 123 |
| vault | fields | ok | 6583 | 6583 |
| vault | unknown selector | reverts | 176 | 176 |
| vault | a byte short | reverts | 202 | 202 |
| vault | value where none is taken | reverts | 202 | 202 |
| permit | creation transaction | ok | 302251 | 1867105 |
| permit | permit, expired | reverts | 279 | 279 |
| permit | permit, another signer | reverts | 6040 | 6040 |
| permit | permit | ok | 50072 | 226012 |
| permit | permit, used | reverts | 6040 | 6040 |
| permit | transferFrom, new holder | ok | 34496 | 136916 |
| permit | transferFrom, old holder | ok | 17396 | 38996 |
| permit | transferFrom, to the owner | ok | 12596 | 26996 |
| permit | transferFrom, over the allowance | reverts | 2538 | 2538 |
| permit | totalSupply | ok | 2187 | 2187 |
| permit | balanceOf | ok | 2292 | 2292 |
| permit | allowance | ok | 2398 | 2398 |
| permit | nonces | ok | 2336 | 2336 |
| permit | DOMAIN_SEPARATOR | ok | 294 | 294 |
| permit | unknown selector | reverts | 179 | 179 |
| permit | a byte short | reverts | 244 | 244 |
| permit | value where none is taken | reverts | 244 | 244 |
| erc721 | creation transaction | ok | 204323 | 1284735 |
| erc721 | mint, new holder | ok | 46550 | 222590 |
| erc721 | mint, old holder | ok | 29450 | 124670 |
| erc721 | mint, by another | reverts | 244 | 244 |
| erc721 | mint, a second time | reverts | 2460 | 2460 |
| erc721 | mint, to nobody | reverts | 264 | 264 |
| erc721 | transferFrom, by the owner | ok | 36843 | 139263 |
| erc721 | transferFrom, to the owner | ok | 12143 | 19343 |
| erc721 | approve | ok | 26433 | 114353 |
| erc721 | approve, by another | reverts | 2385 | 2385 |
| erc721 | approve, no token | reverts | 2361 | 2361 |
| erc721 | getApproved | ok | 4479 | 4479 |
| erc721 | transferFrom, by another | reverts | 4653 | 4653 |
| erc721 | transferFrom, approved | ok | 22543 | 51343 |
| erc721 | transferFrom, not the owner | reverts | 2428 | 2428 |
| erc721 | transferFrom, to nobody | reverts | 2448 | 2448 |
| erc721 | transferFrom, no token | reverts | 2407 | 2407 |
| erc721 | ownerOf | ok | 2298 | 2298 |
| erc721 | ownerOf, no token | reverts | 2291 | 2291 |
| erc721 | getApproved, no token | reverts | 2310 | 2310 |
| erc721 | balanceOf | ok | 2286 | 2286 |
| erc721 | balanceOf, nobody | reverts | 109 | 109 |
| erc721 | unknown selector | reverts | 151 | 151 |
| erc721 | a byte short | reverts | 201 | 201 |
| erc721 | value where none is taken | reverts | 201 | 201 |
| router/vault | vault deposit, first | ok | 45971 | 222011 |
| router/vault | vault deposit, new holder | ok | 28871 | 124091 |
| router/vault | vault deposit, old holder | ok | 11771 | 26171 |
| router/vault | vault receive | ok | 11679 | 26079 |
| router/vault | vault receive, no value | ok | 6079 | 6079 |
| router/vault | vault fallback | ok | 11847 | 26247 |
| router/vault | vault fallback, no value | reverts | 194 | 194 |
| router/vault | vault withdraw | ok | 18848 | 35548 |
| router/vault | vault withdraw, all of it | ok | 18848 | 35548 |
| router/vault | vault withdraw, too much | reverts | 2590 | 2590 |
| router/vault | vault total | ok | 2263 | 2263 |
| router/vault | vault balanceOf | ok | 2374 | 2374 |
| router/vault | vault across | ok | 7601 | 8101 |
| router/vault | vault across, no code | reverts | 2858 | 3358 |
| router/vault | vault across, a revert | reverts | 3040 | 3540 |
| router/vault | vault, a byte short | reverts | 143 | 143 |
| router/vault | vault, value where none is taken | reverts | 143 | 143 |
| router/vault | router init | ok | 44386 | 220326 |
| router/vault | router init, a second time | reverts | 2283 | 2283 |
| router/vault | router put, new holder | ok | 64109 | 250049 |
| router/vault | router put, old holder | ok | 29909 | 54209 |
| router/vault | router take | ok | 37289 | 63889 |
| router/vault | router take, too much | reverts | 2397 | 2397 |
| router/vault | router shares | ok | 2379 | 2379 |
| router/vault | router backing | ok | 7496 | 7996 |
| router/vault | router proxy | ok | 4938 | 5338 |
| router/vault | router receive, by another | reverts | 2160 | 2160 |
| router/vault | router, a byte short | reverts | 170 | 170 |
| router/vault | router, value where none is taken | reverts | 170 | 170 |
| factory/factory | deploy, first | ok | 135314 | 790240 |
| factory/factory | deploy, later | ok | 118214 | 692320 |
| factory/factory | deploy, a taken address | reverts | 16494371 | 16499964 |
| factory/factory | deploy, for the factory | reverts | 107 | 107 |
| factory/factory | spawn | ok | 115840 | 689946 |
| factory/factory | collect | ok | 96933 | 392719 |
| factory/factory | collect, nothing there | ok | 96933 | 576319 |
| factory/factory | inspect, a wallet | ok | 5186 | 5686 |
| factory/factory | inspect, nobody | ok | 5186 | 5686 |
| factory/factory | unknown selector | reverts | 104 | 104 |
| factory/factory | a byte short | reverts | 86 | 86 |
| factory/factory | value where none is taken | reverts | 86 | 86 |
| factory/factory | wallet receive | ok | 21 | 21 |
| factory/factory | wallet owner | ok | 2222 | 2222 |
| factory/factory | wallet pay | ok | 11615 | 14315 |
| factory/factory | wallet pay, by another | reverts | 2281 | 2281 |
| factory/factory | wallet pay, a revert | reverts | 11650 | 14350 |
| factory/factory | wallet close, by another | reverts | 2298 | 2298 |
| factory/factory | wallet close | ok | 9893 | 10293 |
| factory/factory | wallet, unknown selector | reverts | 125 | 125 |
| batch | creation transaction | ok | 192640 | 1083094 |
| batch | batchTransfer, none | ok | 2762 | 2762 |
| batch | batchTransfer, 1, new holder | ok | 29656 | 124876 |
| batch | batchTransfer, 1, old holder | ok | 12556 | 26956 |
| batch | batchTransfer, 4, old holder | ok | 19138 | 33538 |
| batch | batchTransfer, 20, old holder | ok | 54242 | 68642 |
| batch | batchTransfer, over the balance | reverts | 9666 | 16866 |
| batch | batchTransfer, two lengths | reverts | 414 | 414 |
| batch | balanceOf | ok | 2280 | 2280 |
| batch | totalSupply | ok | 2175 | 2175 |
| batch | unknown selector | reverts | 79 | 79 |
| payouts | payAll, none | ok | 2646 | 2646 |
| payouts | payAll, 1 | ok | 33406 | 124126 |
| payouts | payAll, 4 | ok | 43886 | 61086 |
| payouts | payAll, the second refuses | reverts | 20713 | 26113 |
| payouts | payAll, two lengths | reverts | 371 | 371 |
| payouts | payOne | ok | 14514 | 24414 |
| payouts | payOne, told | ok | 14678 | 24578 |
| payouts | payOne, told in vain, first | ok | 36849 | 134769 |
| payouts | payOne, told in vain, later | ok | 19749 | 36849 |
| payouts | payOne, refused | reverts | 9485 | 12185 |
| payouts | makeAll, none | ok | 2265 | 2265 |
| payouts | makeAll, 1 | ok | 78253 | 428339 |
| payouts | makeAll, 3 | ok | 173123 | 966721 |
| payouts | makeAll, 8 | ok | 453048 | 2557476 |
| payouts | makeAll, 20 | ok | 1124868 | 6375288 |
| payouts | makeAll, the second is taken | reverts | 16495408 | 16211449 |
| payouts | unknown selector | reverts | 79 | 79 |
| errors | deposit, new holder | ok | 24428 | 112448 |
| errors | deposit, old holder | ok | 7328 | 14528 |
| errors | withdraw | ok | 14196 | 23696 |
| errors | withdraw, too much | reverts | 4473 | 4473 |
| errors | withdrawPlain | ok | 14220 | 23720 |
| errors | withdrawPlain, too much | reverts | 4467 | 4467 |
| errors | sum, 1 | ok | 22569 | 110489 |
| errors | sum, 3 | ok | 5699 | 12799 |
| errors | sum, the second is over | reverts | 538 | 538 |
| errors | range | ok | 298 | 298 |
| errors | range, low is zero | reverts | 201 | 201 |
| errors | range, below | reverts | 276 | 276 |
| errors | range, above | reverts | 320 | 320 |
| errors | close, by another | reverts | 2250 | 2250 |
| errors | close | ok | 5150 | 12350 |
| errors | deposit, closed | reverts | 2228 | 2228 |
| errors | withdraw, closed | reverts | 2255 | 2255 |
| errors | withdrawPlain, closed | reverts | 2264 | 2264 |
| errors | unknown selector | reverts | 160 | 160 |
| errors | a byte short | reverts | 109 | 109 |
| errors | value where none is taken | reverts | 109 | 109 |
| deployer | creation transaction | ok | 162346 | 935614 |
| deployer | operator | ok | 101 | 101 |
| deployer | make, by the operator | ok | 83279 | 440665 |
| deployer | make, by another | reverts | 2277 | 2277 |
| deployer | make, zero | reverts | 2300 | 2300 |
| deployer | make, a taken address | reverts | 16494706 | 16500413 |
| deployer | open, by another | reverts | 157 | 157 |
| deployer | open | ok | 5176 | 12376 |
| deployer | make, opened | ok | 66179 | 342745 |
| deployer | open, off | ok | 5176 | 12376 |
| deployer | unknown selector | reverts | 82 | 82 |
| deployer | a byte short | reverts | 108 | 108 |
| deployer | value where none is taken | reverts | 108 | 108 |
| checked | average, nothing sold | reverts | 2409 | 2409 |
| checked | mul | ok | 139 | 139 |
| checked | mul, by zero | ok | 139 | 139 |
| checked | mul, a product past 256 bits | reverts | 154 | 154 |
| checked | div | ok | 132 | 132 |
| checked | div, by zero | reverts | 136 | 136 |
| checked | mod | ok | 154 | 154 |
| checked | mod, by zero | reverts | 158 | 158 |
| checked | mix | ok | 322 | 322 |
| checked | mix, by zero | reverts | 276 | 276 |
| checked | literals | ok | 304 | 304 |
| checked | product, 3 | ok | 733 | 733 |
| checked | product, the second is over | reverts | 585 | 585 |
| checked | rank, less | ok | 335 | 335 |
| checked | rank, equal | ok | 340 | 340 |
| checked | rank, greater | ok | 338 | 338 |
| checked | within | ok | 2438 | 2438 |
| checked | within, the owner | ok | 2438 | 2438 |
| checked | sell, first | ok | 28370 | 116390 |
| checked | sell, later | ok | 11270 | 18470 |
| checked | sell, too many | reverts | 2438 | 2438 |
| checked | sell, by another | reverts | 2396 | 2396 |
| checked | average | ok | 2405 | 2405 |
| checked | discount | ok | 2488 | 2488 |
| checked | discount, over a hundred | reverts | 349 | 349 |
| checked | unknown selector | reverts | 267 | 267 |
| checked | a byte short | reverts | 68 | 68 |
| checked | value where none is taken | reverts | 68 | 68 |
| pool | creation transaction | ok | 790866 | 5429760 |
| pool | swap, no shares yet | reverts | 2588 | 2588 |
| pool | seed | ok | 75067 | 339927 |
| pool | seed, a second time | reverts | 2544 | 2544 |
| pool | swap, new price sums | ok | 63725 | 254965 |
| pool | swap, later | ok | 29525 | 59125 |
| pool | swap, in the same second | ok | 23925 | 39125 |
| pool | swap, the other way | ok | 23925 | 39125 |
| pool | swap, expired | reverts | 464 | 464 |
| pool | swap, less than asked | reverts | 9723 | 9723 |
| pool | swap, nothing out | reverts | 9722 | 9722 |
| pool | mint, new holder | ok | 45754 | 148974 |
| pool | mint, old holder | ok | 28654 | 51054 |
| pool | mint, more than allowed | reverts | 9594 | 9594 |
| pool | burn | ok | 28662 | 51062 |
| pool | burn, less than asked | reverts | 14616 | 21816 |
| pool | burn, too much | reverts | 11568 | 11568 |
| pool | burn, all of it | ok | 28662 | 51062 |
| pool | collect | ok | 11203 | 19203 |
| pool | collect, nothing there | ok | 8403 | 9203 |
| pool | collect, by another | reverts | 326 | 326 |
| pool | setFee | ok | 6248 | 13448 |
| pool | setFee, too high | reverts | 210 | 210 |
| pool | setFee, by another | reverts | 199 | 199 |
| pool | reserves | ok | 2263 | 2263 |
| pool | sharesOf | ok | 2303 | 2303 |
| pool | swap, the token refuses | reverts | 18767 | 33567 |
| pool | unknown selector | reverts | 221 | 221 |
| pool | a byte short | reverts | 195 | 195 |
| pool | value where none is taken | reverts | 195 | 195 |
| market | supply, no market | reverts | 2696 | 2696 |
| market | createMarket, first | ok | 47053 | 222993 |
| market | createMarket, later | ok | 29953 | 125073 |
| market | createMarket, a second time | reverts | 2536 | 2536 |
| market | supply, first | ok | 49726 | 225766 |
| market | supply, later | ok | 15526 | 29926 |
| market | supply, 32 bytes sent on | ok | 18509 | 33409 |
| market | supply, 1000 bytes sent on | ok | 18697 | 33597 |
| market | supply, the supplier refuses | reverts | 18528 | 33428 |
| market | supply, the supplier has no code | reverts | 15657 | 30157 |
| market | supply, past 128 bits | reverts | 10108 | 17308 |
| market | supplyCollateral, first | ok | 24842 | 112862 |
| market | supplyCollateral, later | ok | 7742 | 14942 |
| market | supplyCollateral, no market | reverts | 2547 | 2547 |
| market | market | ok | 6643 | 6643 |
| market | position | ok | 4568 | 4568 |
| market | latest | ok | 2332 | 2332 |
| market | collateralPrice | ok | 2951 | 3351 |
| market | borrowRate | ok | 5351 | 5751 |
| market | borrowRate, the model refuses | ok | 5313 | 5713 |
| market | unknown selector | reverts | 195 | 195 |
| market | a byte short | reverts | 353 | 353 |
| market | value where none is taken | reverts | 353 | 353 |
| flash | flashFee | ok | 150 | 150 |
| flash | flashLoan, no bytes | ok | 6289 | 7089 |
| flash | flashLoan, 32 bytes | ok | 6295 | 7095 |
| flash | flashLoan, 1000 bytes | ok | 6484 | 7284 |
| flash | flashLoan, not accepted | reverts | 5995 | 6795 |
| flash | flashLoan, the borrower refuses | reverts | 5939 | 6739 |
| flash | flashLoan, the token refuses | reverts | 3025 | 3425 |
| flash | flashLoan, a token without code | reverts | 3019 | 3419 |
| flash | unknown selector | reverts | 60 | 60 |
| flash | a byte short | reverts | 279 | 279 |
| flash | value where none is taken | reverts | 279 | 279 |
| signed | add, int24 | ok | 241 | 241 |
| signed | add, int256 | ok | 294 | 294 |
| signed | add, int24, too large | reverts | 256 | 256 |
| signed | add, int256, too large | reverts | 309 | 309 |
| signed | sub, int24 | ok | 263 | 263 |
| signed | sub, int256 | ok | 316 | 316 |
| signed | sub, int24, too large | reverts | 278 | 278 |
| signed | sub, int256, too large | reverts | 331 | 331 |
| signed | mul, int24 | ok | 330 | 330 |
| signed | mul, int256 | ok | 389 | 389 |
| signed | mul, int24, too large | reverts | 345 | 345 |
| signed | mul, int256, too large | reverts | 406 | 406 |
| signed | div, int24 | ok | 326 | 326 |
| signed | div, int256 | ok | 383 | 383 |
| signed | div, int256, by zero | reverts | 343 | 343 |
| signed | mod, int24 | ok | 295 | 295 |
| signed | mod, int256 | ok | 361 | 361 |
| signed | mod, int256, by zero | reverts | 365 | 365 |
| signed | div, int256, the least by -1 | reverts | 390 | 390 |
| signed | add, no int24 | reverts | 178 | 178 |
| signed | toI24 | ok | 455 | 455 |
| signed | toI24, too large | reverts | 447 | 447 |
| signed | toU160 | ok | 465 | 465 |
| signed | setTick, first | ok | 67229 | 331289 |
| signed | setTick, later | ok | 10329 | 17529 |
| signed | ticks | ok | 7098 | 7098 |
| signed | owe, first | ok | 22782 | 110802 |
| signed | owe, later | ok | 5682 | 12882 |
| signed | move | ok | 2894 | 2894 |
| signed | move, no range | reverts | 750 | 750 |
| signed | store, first | ok | 67366 | 331226 |
| signed | rate | ok | 9873 | 10273 |
| signed | spacing | ok | 3501 | 3901 |
| signed | unknown selector | reverts | 641 | 641 |
| signed | a byte short | reverts | 563 | 563 |
| signed | value where none is taken | reverts | 563 | 563 |
| ticks | swap, locked | reverts | 2353 | 2353 |
| ticks | initialize | ok | 22317 | 110337 |
| ticks | mint, new ticks | ok | 113444 | 553544 |
| ticks | mint, old ticks | ok | 22344 | 43944 |
| ticks | mint, no multiple of the spacing | reverts | 340 | 340 |
| ticks | swap, no tick | ok | 9577 | 9577 |
| ticks | swap, one tick, a new account | ok | 34689 | 129909 |
| ticks | swap, back | ok | 17589 | 31989 |
| ticks | swap, four ticks, one initialized | ok | 58712 | 80312 |
| ticks | swap, nothing | reverts | 227 | 227 |
| ticks | settle, no bytes | ok | 8509 | 16209 |
| ticks | settle, 32 bytes sent on | ok | 8515 | 16215 |
| ticks | settle, more than is owed | reverts | 2565 | 2565 |
| ticks | richest of 1 | ok | 2742 | 2742 |
| ticks | richest of 10 | ok | 23406 | 23406 |
| ticks | unknown selector | reverts | 173 | 173 |
| ticks | a byte short | reverts | 215 | 215 |
| ticks | value where none is taken | reverts | 215 | 215 |
| std | creation transaction | ok | 302034 | 1865658 |
| std | deposit, first | ok | 51892 | 228332 |
| std | deposit, later | ok | 17692 | 32492 |
| std | withdraw, a part | ok | 15558 | 30358 |
| std | withdraw, the rest | ok | 15558 | 30358 |
| std | withdraw, more than the credit | reverts | 2674 | 2674 |
| std | deposit, the token says nothing | ok | 51934 | 228474 |
| std | deposit, the token refuses | reverts | 7388 | 7788 |
| std | deposit, the token has no code | reverts | 7512 | 8012 |
| std | owner | ok | 2187 | 2187 |
| std | credit | ok | 2444 | 2444 |
| std | setPaused, another caller | reverts | 2352 | 2352 |
| std | setPaused | ok | 5253 | 12453 |
| std | deposit, paused | reverts | 2572 | 2572 |
| std | transferOwnership | ok | 6761 | 13961 |
| std | unknown selector | reverts | 192 | 192 |
| std | a byte short | reverts | 203 | 203 |
| std | value where none is taken | reverts | 203 | 203 |
| names | chain | ok | 303 | 303 |
| names | sides, one side | ok | 22491 | 110411 |
| names | sides, the other | ok | 27369 | 122389 |
| names | turns, 3 | ok | 743 | 743 |
| names | returned | ok | 577 | 577 |
| names | returned, refused | reverts | 159 | 159 |
| names | masked | ok | 324 | 324 |
| names | seen | ok | 2466 | 2466 |
| names | signed, below | ok | 22390 | 110310 |
| names | signed | ok | 5288 | 12388 |
| names | digest, one side | ok | 5288 | 12388 |
| names | digest, the other | ok | 278 | 278 |
| names | put, first | ok | 22379 | 110299 |
| names | put, later | ok | 5279 | 12379 |
| names | put, past the last slot | reverts | 311 | 311 |
| names | item | ok | 2405 | 2405 |
| names | itemSeen | ok | 2405 | 2405 |
| names | bump | ok | 5342 | 12542 |
| names | brief | ok | 685 | 685 |
| names | entry, first | ok | 22556 | 110576 |
| names | entry, later | ok | 5456 | 12656 |
| names | noneThen | ok | 409 | 409 |
| names | noneThen, thrown | reverts | 401 | 401 |
| names | noneElse | ok | 432 | 432 |
| names | noneElse, thrown | reverts | 422 | 422 |
| names | lowThen | ok | 453 | 453 |
| names | lowThen, thrown | reverts | 479 | 479 |
| names | lowElse | ok | 476 | 476 |
| names | lowElse, thrown | reverts | 500 | 500 |
| names | early | ok | 22689 | 110609 |
| names | early, thrown after a write | reverts | 27652 | 24752 |
| names | nested | ok | 22705 | 110625 |
| names | nested, the inner side | reverts | 540 | 540 |
| names | nested, the outer side | reverts | 523 | 523 |
| names | nestedSeen | ok | 2666 | 2666 |
| names | nestedSeen, thrown | reverts | 589 | 589 |
| names | stop, 3 | ok | 864 | 864 |
| names | stop, thrown in the turn | reverts | 1274 | 1274 |
| names | named, one side | ok | 22717 | 110637 |
| names | named, the other | ok | 621 | 621 |
| names | named, thrown | reverts | 645 | 645 |
| names | unknown selector | reverts | 541 | 541 |
| names | a byte short | reverts | 65 | 65 |
| names | value where none is taken | reverts | 65 | 65 |
| region | sync, later | ok | 53223 | 236363 |
| region | sync, same block | ok | 2324 | 2324 |
| region | save, later | ok | 38820 | 141140 |
| region | save, same block | ok | 12621 | 27021 |
| region | take, later | ok | 38858 | 141178 |
| region | take, same block | ok | 12659 | 27059 |
| region | setCap, later | ok | 38477 | 140797 |
| region | setCap, same block | ok | 4678 | 4678 |
| region | save, past 2^256 | reverts | 4655 | 4655 |
| region | take, too much | reverts | 2409 | 2409 |
| region | unknown selector | reverts | 101 | 101 |
| region | a byte short | reverts | 65 | 65 |
| region | value where none is taken | reverts | 65 | 65 |
| region, for gas | sync, later | ok | 53185 | 236325 |
| region, for gas | sync, same block | ok | 2284 | 2284 |
| region, for gas | save, later | ok | 38724 | 141044 |
| region, for gas | save, same block | ok | 12570 | 26970 |
| region, for gas | take, later | ok | 38754 | 141074 |
| region, for gas | take, same block | ok | 12607 | 27007 |
| region, for gas | setCap, later | ok | 38429 | 140749 |
| region, for gas | setCap, same block | ok | 4632 | 4632 |
| region, for gas | save, past 2^256 | reverts | 4602 | 4602 |
| region, for gas | take, too much | reverts | 2418 | 2418 |
| region, for gas | unknown selector | reverts | 119 | 119 |
| region, for gas | a byte short | reverts | 80 | 80 |
| region, for gas | value where none is taken | reverts | 80 | 80 |

| Project | Runtime bytes | Deposit, Osaka | Deposit, Glamsterdam |
| --- | --- | --- | --- |
| erc20 | 878 | 175600 | 1343340 |
| vault | 754 | 150800 | 1153620 |
| permit | 928 | 185600 | 1419840 |
| erc721 | 664 | 132800 | 1015920 |
| router/vault | 658 | 131600 | 1006740 |
| router/router | 593 | 118600 | 907290 |
| factory/factory | 711 | 142200 | 1087830 |
| factory/wallet | 171 | 34200 | 261630 |
| batch | 421 | 84200 | 644130 |
| payouts | 672 | 134400 | 1028160 |
| errors | 726 | 145200 | 1110780 |
| deployer | 367 | 73400 | 561510 |
| checked | 2020 | 404000 | 3090600 |
| pool | 3209 | 641800 | 4909770 |
| market | 1446 | 289200 | 2212380 |
| flash | 632 | 126400 | 966960 |
| signed | 2902 | 580400 | 4440060 |
| ticks | 1906 | 381200 | 2916180 |
| std | 927 | 185400 | 1418310 |
| names | 1939 | 387800 | 2966670 |
| region | 544 | 108800 | 832320 |
| region, for gas | 1034 | 206800 | 1582020 |

## What the stack costs

`--stack` splits a call that succeeds in two. *Fixed* is storage, logs, calls,
creations and precompiles, which no arrangement of the stack changes. *The
rest* is what the code decides on, by kind of opcode. These are hot methods of
four projects and two views, under Osaka:

| Project | Path | Gas | Fixed | The rest | SWAP, POP | DUP | PUSH | Memory | Jumps | Computing | SWAP, POP of the rest |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| erc20 | transfer, old holder | 12167 | 11756 | 411 | 21 | 51 | 96 | 21 | 81 | 141 | 5.1% |
| erc20 | transferFrom, old holder | 17416 | 16756 | 660 | 28 | 84 | 142 | 33 | 121 | 252 | 4.2% |
| vault | deposit, later | 15492 | 15000 | 492 | 18 | 66 | 143 | 6 | 150 | 109 | 3.7% |
| vault | fields | 6583 | 6300 | 283 | 32 | 21 | 92 | 42 | 41 | 55 | 11.3% |
| payouts | payAll, 4 | 43886 | 42724 | 1162 | 85 | 240 | 275 | 18 | 256 | 288 | 7.3% |
| payouts | payOne, told | 14678 | 14400 | 278 | 11 | 33 | 98 | 15 | 74 | 47 | 4.0% |
| payouts | makeAll, 3 | 173123 | 172562 | 561 | 27 | 75 | 173 | 18 | 174 | 94 | 4.8% |
| pool | swap, in the same second | 23925 | 22300 | 1625 | 151 | 336 | 353 | 51 | 310 | 424 | 9.3% |
| pool | swap, later | 29525 | 27900 | 1625 | 151 | 336 | 353 | 51 | 310 | 424 | 9.3% |
| pool | swap, new price sums | 63725 | 62100 | 1625 | 151 | 336 | 353 | 51 | 310 | 424 | 9.3% |
| pool | mint, old holder | 28654 | 27300 | 1354 | 117 | 231 | 341 | 66 | 278 | 321 | 8.6% |
| pool | burn | 28662 | 27400 | 1262 | 95 | 219 | 329 | 57 | 257 | 305 | 7.5% |
| pool | seed | 75067 | 74100 | 967 | 59 | 126 | 287 | 63 | 227 | 205 | 6.1% |
| pool | collect | 11203 | 10532 | 671 | 19 | 69 | 239 | 42 | 175 | 127 | 2.8% |
| pool | reserves | 2263 | 2100 | 163 | 17 | 15 | 58 | 18 | 21 | 34 | 10.4% |

The figures decide whether the layout needs a second layer that plans the
stack across a whole method. It is worth its cost if SWAP and POP take more
than 15% of the rest, or if no layout reaches a word. Neither holds. The
largest share of all 239 paths that `--stack` prints is 12.1%, in `richest` of
tests/ticks. The code of tests/pool has up to 22 words on the stack. The kept
layouts reach each word they use and spill none to memory. One kind of
candidate, which keeps local words in memory, does fail there for want of
reach, and another is taken.

`--against` does not read this table. Print it again after a change to the
layout.
