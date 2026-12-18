# Tarn Language, Types, ABI & Verifier Primitives

## Numeric Types & Checked Arithmetic

| Type | Width / Domain | ABI Type | Notes |
| --- | --- | --- | --- |
| `U256`, `U8`..`U128` | Unsigned | `uint256`, `uint8`..`uint128` | Checked `+ - * / %` (`Panic(0x11)` / `Panic(0x12)`) |
| `I8`..`I256` (`IntN bits`) | Signed two's complement | `int8`..`int256` | Checked including `-MIN` and `MIN / -1` (`Panic(0x11)`) |
| `Address` | 160-bit | `address` | Canonical top 96 zero bits enforced by decoder |
| `Bool` | 0 or 1 | `bool` | Non-0/1 values revert in decoder |
| `Bytes32`, `BytesN n` | Fixed bytes | `bytes32`, `bytesN` | Packed hashing takes leading `n` bytes |
| `Fp p` | Field element `< p` | `uint256` | Decoder rejects `>= p`; use `U256` + `Fp.ofWord` to reduce |

Opt into wrapping arithmetic only inside `unchecked do ...` (opens `scoped Tarn.Surface.Unchecked`) or via `Tarn.wadd`, `Tarn.wsub`, `Tarn.wmul`, `Tarn.wdiv`, `Tarn.wmod`.

## Arrays, Calldata Arrays & Strict ABI

### Memory arrays
- Allocate with `let mut a := Array.replicate N init`, read `a[i]!`, update `a[i] := x`.
- Inside `tarn_do` (`View`), indexing is bounds-checked (`Panic(0x32)`). No aliasing of memory arrays.

### `CallArray.get` vs `CallArray.getUnchecked`
```lean
def readCallAt (xs : CallArray U256) (i : Nat) : View U256 := tarn_do
  let x ← xs.get i   -- checked View U256, reverts Panic(0x32) if i >= xs.len
  return x
```
- `CallArray.getUnchecked` requires `[CallCtx]` (supplied via `View.withCall`) and performs a raw calldata word read without bounds checks. Use only when `i < xs.len` is already established.

### Strict ABI Decoder (stricter than `solc`)
- Rejects nonzero `msg.value`, unknown selectors, and truncated heads.
- Dynamic offsets must be multiples of 32 relative to their enclosing ABI base and point past the head.
- Dynamic `bytes` tails must include the length word and full 32-byte trailing padding (e.g., 5-byte payload requires 27 trailing padding bytes).

## Low-Level Binary Verifier Primitives

- **`packedLayout!`**: zero-ABI packed packets with `exact` length check and repeating counted groups:
  ```lean
  packedLayout! Header [n : u8, group keys : 2 * 4, group rows : n max 3 * 16, tag : le32] exact
  ```
- **`Cursor`**: sequential bounds-checked parsing (`Cursor.u8`..`u256`, `Cursor.takeBytes`, `Cursor.takeWords`, `Cursor.skip`, `Cursor.remaining`).
- **`buffer!`**: named word offsets inside one flat scratch array (`buffer! State [valid : 1, point : 4, cache : 128]`).
- **`table!`**: compile-time evaluated constant arrays with kernel-checked `*_eq` and `*_lt` bound theorems. Set `[build] external_rom = true` to serve tables via `EXTCODECOPY` from a pinned data contract.

## Precompiles (`import Tarn.Precompiles`)

- Requires `[ChainCtx]` (automatically supplied by the dispatcher; adds no ABI parameter).
- Covers 18 precompiles: `0x01` (`ecrecover`), `0x02` (`sha256*`), `0x03` (`ripemd160*`), `0x04` (`datacopy`), `0x05` (`modexp*`), `0x06`–`0x08` (`bn254*`), `0x09` (`blake2f*`), `0x0a` (`kzgPointEval*`), `0x0b`–`0x11` (`bls12*`), `0x100` (`p256Verify`).
- Status `0` reverts by default. `Precompiles.tryWord` opts into local fallback (caution: EIP-150 63/64 gas forwarding lets callers force `none` on valid input by under-supplying gas).
