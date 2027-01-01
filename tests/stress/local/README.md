# Local array call probe

The caller starts with eight zero words. It runs the same loop with
`(k,n) = (3,4)`, stores 7 in cell zero and calls again with `(5,6)`.
Each turn writes `s[i] * k + i`. The physical index is `i % 8`, equal to
`i` for both calls. A concrete EVM run checks all eight returned words.

At PC 32 the stack is `[back,k,n,42]`. The link and suspended word must
survive the loop in order. Both sites use the same `childOk`. They map
different caller literals to the same two child parameters. The stable
prefix ends before row 9, the first loop binder. `Verified.bytecode`
proves `Runs` against the caller's inline graph for any call and initial
account. The fixture covers hand assembly and the checker. It makes no
claim about compiler discovery, gas or source elaboration.

Run from the repository root with Lean 4.36.0. On systems without macOS
`time`, omit `/usr/bin/time -l`.

```sh
set -e
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=4 RAYON_NUM_THREADS=2
mkdir -p .context/tmp
out=$(mktemp -d "$PWD/.context/tmp/local-call.XXXXXX")
cd formal
lake build Tarn.Tx.LocalCall
for m in Probe CheckChild FirstSite SecondSite BadReturn BadQuiet BadBody Verified
do
  LEAN_PATH="$out" lake env /usr/bin/time -l lean -j1 -R ../tests/stress/local \
    -o "$out/$m.olean" "../tests/stress/local/$m.lean"
done
```

Each rejection proves that the relevant check returns false. The final
module also checks the exact axiom reports for `Site.call` and `bytecode`.

## Probe measurements

One serial run with the command above. Each process includes Lean startup
and imports. RSS is the process high-water mark. The first three proofs
normally share Probe.lean (1.17 s, 1504804864 B including the fixture and
execution check). Their individual measurements used one proof per process
importing just the same fixture definitions.

| Declaration | Wall seconds | Peak RSS in bytes |
| --- | ---: | ---: |
| innerValid | 0.68 | 1474019328 |
| outerValid | 0.71 | 1476640768 |
| words | 0.64 | 1457750016 |
| childOk | 0.75 | 1494908928 |
| firstOk | 0.63 | 1463648256 |
| secondOk | 0.65 | 1465499648 |
| badReturn | 0.63 | 1459126272 |
| badQuiet | 0.75 | 1500299264 |
| badBody | 0.63 | 1465237504 |
| Verified.bytecode | 0.99 | 1487110144 |
