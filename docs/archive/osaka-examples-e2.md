# Osaka examples · external tables and bit length

Both projects use the ordinary Adder CLI with its default 200 optimizer runs.
Each call starts with four ignored selector bytes followed by big-endian
32-byte arguments. Gas below is direct execution gas in Osaka revm, excluding
transaction intrinsic gas, deployment and caller overhead. The fixed cases
also matched the sums of opcode costs in local Anvil 1.7.1 Osaka traces.

## Two twiddle products

[products](../../examples/rom/src/Main.lean) takes `i, x, j, y` and returns
`x · table[i]` and `y · table[j]` modulo 12289. Both indices must be below
256. The table contains powers 0 through 255 of 3400, a primitive 512th
root of unity modulo 12289. This is a reusable NTT kernel. A full Falcon
implementation would also need its prescribed ordering, representation and
transform stages.

| Placement | Main runtime | ROM runtime | Success gas | First copy | Second copy | Bad i | Bad j |
|---|---:|---:|---:|---:|---:|---:|---:|
| Inline `CODECOPY` | 614 B | 0 B | 207 | 12 | 6 | 32 | 61 |
| Pinned `EXTCODECOPY` | 144 B | 513 B | 2,907 | 2,609 | 103 | 32 | 61 |

The successful example uses `(0, 7, 255, 13)` and returns `(7, 11989)`.
The main contract recovers **470 B (76.5%)** of EIP-170 space. Total runtime
grows by 43 B for two PUSH20 instructions and a leading STOP. Each read
copies two bytes. The first copy expands memory by two words (6 gas).
The external address costs 2,600 gas cold and 100 warm, plus 3 gas per
copied word. The compiler model prices the address warm (407 gas for this
call). The measured total includes the 2,500 cold surcharge. Invalid indices
revert with empty data before either copy.

Set `external_rom = true` in `[build]` to place the live packed literal arrays
in one deduplicated, STOP-prefixed data contract. The default is inline.
Both runtimes must individually fit 24,576 B. External placement requires
a live table lookup and a single main runtime. It cannot be combined with
satellite partitioning or standalone Solidity export. The generated
`.adder/out/Deploy.s.sol` installs the ROM first using the deterministic
deployment proxy and zero salt, checking creation and runtime hashes.

For this table the ROM address is
`0x6bf639b5dc37f508086d90e8cab05ca7c40661fd`. The public theorem
`Verified.bytecode` explicitly assumes `cd.chain.codeAt address = romBytes`
with the full address and all 513 bytes given literally. `Rom.imageOk`
checks the packed entries against the Lean array. `Rom.external_to` uses
the existing `extcodecopy_step` and the same index, scratch memory and
extraction proofs as the inline path. The theorem assumes the chain pin
on each call. It does not prove CREATE2 deployment or enforce a runtime
code hash check. A wrong image can change the result. Audit rejects altered
supplied bytes, and verification rejects a corrupted build even after
relinking the main runtime to the changed image's CREATE2 address.

## Bit length

[bitLength](../../examples/clz/src/Main.lean) computes `256 - wclz x`.
EIP-7939 CLZ costs 5 gas and gives 256 on zero. The baseline `scan256`
uses eight comparisons and right shifts, then a zero test. `scan_correct`
proves the search returns zero on zero and `x.log2 + 1` otherwise.
`same_length` proves equality for every `x < 2^256`, covering all calldata
words. Each implementation has its own bytecode theorem.

| Implementation | Runtime | 0 | 1 | 2^128 | 2^255 | 2^256 − 1 | All single bits | 256 pseudorandom words |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Binary search | 210 B | 351 | 362 | 373 | 450 | 450 | 362–450 | 417–450 |
| `CLZ` | 14 B | 30 | 30 | 30 | 30 | 30 | 30 | 30 |

The random sample uses Keccak-256 of eight-byte big-endian counters 0–255.
Both comparisons also run 5,000 deterministic inputs directly and through
a Solidity caller in revm. The ROM test independently recomputes every
twiddle and checks both invalid index positions with 256 and the maximum
word. Gas, transaction limits and physical resource usage are measurements
or execution assumptions outside the Lean functional proofs.

## Reproduce

From the repository root, with the pinned Lean toolchain, Cargo and Forge
(solc 0.8.34) installed, run the following commands.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make build
make -C examples/rom check
make -C examples/clz check
(cd formal && lake env leanchecker Adder.Rom && lake env leanchecker Adder.GenArr)
```

Each example check builds both variants in a temporary project, runs
`adder verify` and `adder audit`, then measures the audited bytes.
Audit replays the export, artifact modules and statement with `leanchecker`.
The public dependency guard requires exactly `[propext, Quot.sound]`.
The root `make check` includes both examples.

To retain the default builds for inspection, run the following commands.
For deployed code, supply the actual runtime hex from each address to
`audit` in main-then-ROM order. Omitting both arguments audits local files.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
export PATH="$PWD/target/release:$PATH"
(cd examples/rom && adder build && adder verify &&
  adder audit .adder/out/twiddle.hex .adder/out/twiddle.rom.hex && adder profile)
(cd examples/clz && adder build && adder verify &&
  adder audit .adder/out/length.hex && adder profile)
```
