# Falcon-512 with Keccak-CTR

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The ETHFALCON variant checks compressed signatures with a prepared NTT
key. KAT 16 costs **831,082 gas** in **4,678 bytes**. Its Keccak-CTR
hash-to-point operation is incompatible with standard SHAKE-256 signatures.
Callers must authenticate the key and bind the message to its domain.

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/falcon512
adder check
adder build -j 2
adder verify -j 2
adder audit -j 2
forge test -vv --gas-report
make fetch
make vectors tamper
```

[Forge](test/Falcon512.t.sol) checks KAT 16, a changed message and a
noncanonical key. The last two commands require curl and network
access to retrieve the [pinned inputs](upstream.sha256). The [Rust driver](vectors.rs)
checks 100 known answers and 5,000 differential cases. Of the latter,
1,250 were accepted and 3,750 rejected. Four cases also ran in Lean.
Run `cargo run --release -p bench -- falcon-measure` to repeat the Anvil
measurement after `make vectors`. For the upstream SHAKE probe, run
`make shake` with `SOLC` pointing to solc 0.8.34.
