# Packed arithmetic examples

The [default entry](src/Main.lean) imports [BinaryPacked](src/BinaryPacked.lean).
It multiplies 256 pairs of GF(16) elements in parallel. Each of the four
words for an operand holds one bit from every element. The ninth word
gives the lane count. The [manifest](Adder.toml) checks polynomial reduction
and rejection of a wrong lane count.

After [building Adder](../README.md), run the example from the repository root.

```sh
(cd examples/swar && adder test)
```

## Compare all six kernels

| Arithmetic | Scalar | Packed |
| --- | --- | --- |
| BabyBear | [BabyScalar](src/BabyScalar.lean) | [BabyPacked](src/BabyPacked.lean) |
| Falcon | [FalconScalar](src/FalconScalar.lean) | [FalconPacked](src/FalconPacked.lean) |
| GF(16) | [BinaryScalar](src/BinaryScalar.lean) | [BinaryPacked](src/BinaryPacked.lean) |

On macOS, run `bash examples/swar/run.sh` from the repository root for
the full comparison. The script builds, verifies and audits each kernel
in its own temporary project. The [driver](measure.rs) compares outputs
and execution gas over 16 paired calls per family.

The [SWAR guide](../../docs/design/swar-library.md) explains the lane proofs
and measurements. See the [application benchmarks](../../benchmarks/README.md)
for complete verifiers.
