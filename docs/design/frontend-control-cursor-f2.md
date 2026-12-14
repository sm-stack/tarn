# Stage f-2 frontend control flow and packed calldata

## Control flow

The reader still emits the existing scalar `Dp` and array `Ap` programs.
The source equation and the checker validate the resulting program.

* A shared continuation after an `if` is read once. If just one arm
  returns, or the arms call different continuations, the reader retries
  both to their ends. This also works inside another branch. The remaining
  code can be duplicated. All successful exits still need the same
  result shape.
* Lean's `break` is lexically scoped. A named step passed to `forIn`
  signals it with `.done state` and continues with `.yield state`.
  The reader follows helper definitions and delayed local functions to
  choose the exiting loop layout, including for a literal range. A nested
  join preserves the break flag. The loop returns the state supplied to
  `.done`, and code after the loop still runs.
* A binding followed by a terminal `throw` in an array arm becomes a
  failing requirement under that arm's guard. Earlier requirements keep
  priority. Unreachable returns match the successful arm's word and array
  slots using zeros and an empty local array. Revert bytes are still fixed.
  Existing restrictions on scheduling failing loops under joins apply.

```lean
import Adder.Prelude
open Adder.Prelude

def advance (stop _i acc : Word) : May (ForInStep Word) := do
  if acc == stop then return .done (acc + 10)
  return .yield (acc + 1)

def run (n stop : Word) : May (List Word) := do
  let r ← forIn (m := May) [0:n] 0 (advance stop)
  if !r then return [0]
  require! r < 10 && !(r == 5)
  return [r * 2]
```

## Word logic

With `open Adder.Prelude`, `!`, `&&` and `||` treat zero as false and
every other word as true. They give a proposition in an `if` guard and
0 or 1 in a word context. Bitwise `&&&` and `|||` are unchanged.
Lean's ordinary Boolean operations remain available.

The source uses conditional evaluation. A syntactic conjunction in
`require!` or `requireErr!` expands into ordered checks with the same
payload. For example, `require! x < 10 && !(y > 7)` exposes both
comparisons to `Cnd.fails` and lets the checker bound a subsequent
`HAdd.hAdd x y`. A disjunction does not establish either bound alone.
Pure expressions can still execute on both paths in branchless bytecode.
There is no gas guarantee for short-circuiting.

## Packed cursors

Importing the Prelude brings in `Adder.Cursor`. Open `Adder.Prelude` for
the scoped macros. A position is an absolute byte offset. Start at
`Cursor.afterSelector` (4), 0, or another word. Validate any selector
separately. Use the returned position for the next operation.

```lean
def views (cd : Call) : May (List Word) := do
  let (n,pos) ← Cursor.u32 cd Cursor.afterSelector
  let ((off,len),pos) ← Cursor.takeBytes cd pos n 28
  let (count,pos) ← Cursor.readWord cd pos
  let ((base,k),pos) ← Cursor.takeWords cd pos count 8
  Cursor.requireEnd cd pos
  require! k != 0
  return [off, len, base, k, cd base]
```

* `u32`, `u64`, `u128`, `u256`, `bytes32` and `readWord` read 4, 8,
  16, 32, 32 and 32 bytes respectively, big endian. Each returns the
  value and next position. `Cursor.skip cd pos n` advances by n bytes.
  `Cursor.remaining cd pos` rejects a position past the end.
* Views contain an offset and a length in bytes or a count of 32-byte
  words. No array is allocated. A read checks the available space before
  advancing. The word count is checked against complete words of room
  before multiplication. The last argument to each view is its maximum
  length or count. An invalid length is masked to zero for speculative
  uses such as a hash in an unselected branch.
* `Cursor.requireEnd cd pos` reverts with empty data unless
  `Adder.dataSize cd = pos`. Omitting this check permits a suffix.
  The theorems `Adder.Cursor.requireEnd_iff` and
  `Adder.Cursor.requireEnd_revert` cover all calls and positions.
  Length is the model's word-sized calldata length. The check says
  nothing about ignored bytes, padding inside a field, selector validity,
  payment or application-specific constraints.

For fixed layouts, `readExact!` computes the offsets at expansion time,
rejects an end offset outside the word range and emits a single
`requireEnd`. Its fields are contiguous with no ABI padding.

```lean
def contract (cd : Call) : May (List Word) := do
  require! selector cd == 0x12345678
  let (version, market, expiry, amount, digest) ← readExact! cd 4 [u32,u32,u64,u128,bytes32]
  require! version == 1 && !(amount == 0)
  return [version, market, expiry, amount, digest]
```

## Measurements and proof boundary

The fixed order and a manual parser using offsets 4, 8, 12, 20 and 36
and an exact length check at 68 produced identical runtime bytecode.
The valid fields were 1, 2, 3, 4 and 5. Osaka revm execution gas excludes
transaction intrinsic gas. These measurements apply to the fixed macro.
Sequential checked reads can cost more.

| Input | Cursor gas | Manual gas | Result |
| --- | ---: | ---: | --- |
| 68 bytes | 203 | 203 | Five words |
| 67 bytes | 62 | 62 | Empty revert |
| 69 bytes, suffix 00 or ff | 62 | 62 | Empty revert |
| 100 bytes, extra zero word | 62 | 62 | Empty revert |

Both runtimes are 100 bytes with SHA-256
`9ff0c496b86fa4f1c99f9c37f2346adeef0e5bd10e4152da247ff22217d51afb`.

The other measured builds used the following Osaka totals across their
manifest cases. The loop demo sets `bounded_layout = true` to keep the
integration test quick.

| Demo | Calls | Execution gas | Runtime bytes |
| --- | ---: | ---: | ---: |
| Helper break and early return | 5 | 2,219 | 332 |
| Array branch with two possible errors | 3 | 255 | 71 |
| Bounded byte and word views | 3 | 1,032 | 166 |

The audited statement is `∀ cd, Adder.Runs cd Verified.code (Adder.Outcome.of (contract cd))`.
It covers all model calls, including malformed calldata. Exact consumption
comes from the source checks. The theorem does not prove gas, physical
resource bounds or a separate protocol specification. The trusted core
is unchanged. Audit checks the dependencies `[propext, Quot.sound]`,
performs two tamper checks and runs `leanchecker` on the export,
artifact modules and statement. Each project also runs 64 differential
cases against the Lean source using the fast test build. The random
packed inputs all reverted. Explicit examples exercise successful parses.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make test
make check
cargo test --release --test project frontend_control_cursor -- --ignored --nocapture
(cd formal && for m in Adder.Cursor Adder.Read Adder.Prelude Adder.ReadTest Adder.PreludeTest Adder
 do lake env leanchecker "$m" || exit 1
 done)
```
