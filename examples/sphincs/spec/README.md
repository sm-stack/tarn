# EthLib's leanSPHINCS, as the verifier follows it

The Lean definition of leanSPHINCS verification that
`LeanSphincsLayeredAsm.sol` computes, kept here unchanged so that it does
not move: EthLib has since changed the scheme's byte layout and then
removed the module.

- Source: `github.com/ethereum/EthLib` at commit
  `cad48a9c8ff5521ac4c3c95570b679a32ab10a72` (2026-11-08), the last with
  the byte layout of PR #152 (an address of 16 bytes, 492 permutations a
  signature). At this commit the hash is a parameter: `verifyWith H`, in
  `EthLib/Cryptography/Sphincs/Verify.lean`, for any `H : ByteArray → m
  (Vector UInt8 32)`; `verify` is that at EthLib's own Keccak-256.
- Files: the 18 modules `Sphincs/Verify.lean` and
  `Sphincs/Serialization.lean` import, each at its path under `EthLib/`,
  byte for byte as at that commit, and the module's `README.md`. Nothing
  of EthLib's proofs, which need Mathlib.
- License: CC0 1.0 (`LICENSE`, EthLib's).
- Ours: `lakefile.toml`, `lean-toolchain` (EthLib's is Lean 4.35.0; the
  files build as they are on 4.33.0, with no dependency), this file, and
  `Run.lean`, which runs `verify` on one signature.

`make -C .. spec` builds the package and runs the verifier's six known
answers through `verify` and through the verifier's bytecode: both accept
each. Nothing here is proved about the verifier or about any code of ours.
