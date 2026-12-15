# Packed arithmetic microbenchmarks

These three pairs compare scalar and packed kernels for BabyBear,
Falcon and binary arithmetic. They exercise individual operations.
The [application benchmarks](../README.md) measure complete verifiers.

On macOS, run `bash benchmarks/swar/run.sh` from the repository root.
The [driver](measure.rs) compares outputs and execution gas. The
[SWAR guide](../../docs/design/swar-library.md) explains the lane proofs,
test inputs and timing results.
