# Tarn Language, Types, ABI & Verifier Primitives

## Surface Types & Arithmetic (`formal/Tarn/Surface/Types.lean`)

| Type | Width / Domain | ABI Type | Arithmetic |
| --- | --- | --- | --- |
| `U256` | Unsigned 256-bit (`Word256 .uint`) | `uint256` | Checked `+ - * / %` (`Panic(0x11)` / `Panic(0x12)`) |
| `Surface.Word` | Unsigned 256-bit (`Word256 .word`) | `uint256` | Wrapping modular arithmetic by default |
| `I128`, `I256`, `IntN bits` | Signed two's complement (multiple-of-8 ABI lane) | `int128`, `int256`, `int<bits>` | Checked including `-MIN` and `MIN / -1` (`Panic(0x11)`) |
| `Address` | 160-bit (`val < 2^160`) | `address` | Canonical top 96 zero bits enforced by decoder |
| `Bool` | `0` or `1` | `bool` | Non-0/1 values revert in decoder |
| `Bytes32`, `BytesN n` | Fixed bytes (`Word256 .digest` / `n`-byte value) | `bytes32`, `bytes<n>` | Packed hashing takes leading `n` bytes |
| `Fp p` | Unsigned value `< p` (modulus `p` need not be prime) | `uint256` | Decoder rejects `>= p`; accept `U256` + `Fp.ofWord` to reduce |

There are **no** `U8`..`U128` or `I8`..`I64` aliases in `Tarn.Surface`; use `U256` (with explicit range checks if needed) and `IntN bits` (e.g., `IntN 8`, `IntN 64`, `I128`, `I256`).

Wrapping arithmetic is available via:
- `Surface.Word` (wrapping by default),
- `unchecked do ...` (scoped inside a block),
- `open scoped Tarn.Surface.Unchecked`, or
- explicit `Tarn.wadd`, `Tarn.wsub`, `Tarn.wmul`, `Tarn.wdiv`, `Tarn.wmod`.

Use `let x := a + b` for wrapping arithmetic inside `unchecked do`. Checked negation uses `let y ← Checked.Arithmetic.sub 0 x`. Keep the right-hand operand of `&&` and `||` pure and guard right-hand actions with an explicit `if`.

Only use wrapping math or unchecked reads when the bound is established independently.

## Arrays, Calldata Arrays & Strict ABI

### Memory arrays
- Allocate with `let mut a := Array.replicate N init`, read `let x ← a[i]`, update `a[i] := x`.
- Inside `tarn_do` (`Pure`), indexing is bounds-checked (`Panic(0x32)`). Memory array aliasing is rejected.

### `CallArray.get` vs `CallArray.getUnchecked`
```lean
def readCallAt (xs : CallArray U256) (i : Nat) : Pure U256 := tarn_do
  let x ← xs.get i   -- checked Pure U256, reverts Panic(0x32) if i >= xs.len
  return x
```
- `CallArray.getUnchecked` requires `[CallCtx]` (supplied via `Pure.withCall`) and performs a raw calldata word read without bounds checks. Use only when `i < xs.len` is already established.

### Strict ABI Decoder (stricter than `solc`)
- Rejects nonzero `msg.value`, unknown selectors, and truncated heads.
- Dynamic offsets must be multiples of 32 relative to their enclosing ABI base and point past the head.
- Dynamic `bytes` tails must include the length word and full 32-byte trailing padding (e.g., 5-byte payload requires 27 trailing padding bytes).

## Loop Unrolling (`tarn.unroll`)

`set_option tarn.unroll 4` at the top of `src/Main.lean` unrolls dynamic-count `Pure` loops in groups of four iterations followed by a remainder loop. The factor must be a power of two (`1` by default). Source semantics and theorem statements stay unchanged.

- Constant-count loops need no option: the optimizer already unrolls them when cheaper.
- Short iteration counts can regress in gas and runtime size grows with body copies; measure on realistic inputs with `tarn test -- --gas-report` or `evmrun prof`.
- Skipped automatically: loops containing `break`, outer loops with nested inner loops (only the inner loop is unrolled), and loops reading their index when the bound is not known to fit in a word.
- If a build fails with `a loop whose turn requires`, remove the option for that contract.

## Low-Level Binary Verifier Primitives

- **`packedLayout!`**: zero-ABI packed packets with `exact` length check and repeating counted groups:
  ```lean
  packedLayout! Header [n : u8, group keys : 2 * 4, group rows : n max 3 * 16, tag : le32] exact
  ```
- **`Cursor`**: sequential bounds-checked parsing (`Cursor.u8`..`u256`, `Cursor.takeBytes`, `Cursor.takeWords`, `Cursor.skip`, `Cursor.remaining`).
- **`buffer!`**: named word offsets inside one flat scratch array (`buffer! State [valid : 1, point : 4, cache : 128]`).
- **`table!`**: compile-time evaluated constant arrays with kernel-checked `*_eq` and `*_lt` bound theorems. Tables lie behind the code by default; if the runtime exceeds 24,576 B, `tarn build` automatically packs constant tables into `STOP`-prefixed ROM accounts (`out/Witness.packed`) served via `EXTCODECOPY` with zero manifest knobs. In `Tx` methods, import `Tarn.Surface.Table` and read with `let x ← Core.tableGet T i.val`.

## Precompiles (`import Tarn.Precompiles`)

- Requires `[ChainCtx]` (automatically supplied by the dispatcher; adds no ABI parameter).
- Covers 18 precompiles: `0x01` (`ecrecover`), `0x02` (`sha256*`), `0x03` (`ripemd160*`), `0x04` (`datacopy`), `0x05` (`modexp*`), `0x06`–`0x08` (`bn254*`), `0x09` (`blake2f*`), `0x0a` (`kzgPointEval*`), `0x0b`–`0x11` (`bls12*`), `0x100` (`p256Verify`).
- Status `0` reverts by default. `Precompiles.tryWord` opts into local fallback (caution: EIP-150 63/64 gas forwarding lets callers force `none` on valid input by under-supplying gas).
