# Morpho Blue

18 of 28 selectors so far. The target is 27: `extSloads(bytes32[])` stays out,
as a method of Tarn returns no array.

[Main.lean](formal/Main.lean) is a port of
[Morpho Blue](https://github.com/morpho-org/morpho-blue) and is under
GPL-2.0-or-later, not under the licence of the repository. See
[LICENSE](LICENSE). It has the owner's methods but `setFee`, `createMarket`,
`supplyCollateral`, `flashLoan`, `setAuthorization` and the getters.

`make check` builds and proves the code and compares the storage layout with
[storage.lock.json](storage.lock.json). `make compare` fetches the original at
`019087435a57416792e0d6f074f65ca01c394a90`, whose code is that of `v1.0.0` but
for comments, pragma lines and white space. It builds the original with solc
and sends the same calls to both contracts: answers, events, the storage
written and what the rate model was sent have to agree.

| Runtime of the original | Bytes |
| --- | ---: |
| solc 0.8.19, via IR, Paris, 999,999 runs, as upstream builds it | 15,569 |
| solc 0.8.34, via IR, 200 runs | 12,746 |
| solc 0.8.34, via IR, 999,999 runs | 16,991 |

These have all 28 selectors, so they are not to be compared with the 4,474
bytes of the 18 here.
