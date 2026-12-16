# From a Lean contract to audited EVM bytecode

## Five-minute quickstart

With Rust, Cargo and [elan](https://github.com/leanprover/elan) installed,
run these commands from the Adder checkout. Lake uses the Lean version pinned
in `formal/lean-toolchain`. The initial toolchain download and library build
can take a few minutes.

```sh
cargo build --release -p adder
export PATH="$PWD/target/release:$PATH"
adder doctor
make lean
adder init sum
cd sum
adder inspect
adder test --fuzz 32
adder build
adder profile
adder verify
adder export --sol
adder audit .adder/out/sum.hex
```

Look for two passing calls with execution gas, a runtime at
`.adder/out/sum.hex`, and a certificate with the runtime's SHA-256.
Use `.adder/out/sum.creation.hex` for a creation transaction. The Solidity
interface and constructor are in `.adder/out/sum.sol`.

The last command checks a local runtime. After deployment, supply bytes
from your chain as described in [Audit a deployment](#audit-a-deployment).

`adder inspect` prints the elaborated specification entry, its axioms,
reachable definitions and ABI selectors. Check the handler, argument
checks and response against your intended interface. The runtime definitions
in `PreludeSpec.lean` are separate from the macros in `Prelude.lean`.

## Check your tools

Run `adder doctor` from the checkout or a project directory. It reports
elan, Lean, Lake, Cargo, optional Forge and the resolved Adder library.
A missing required tool, mismatched Lean version or unresolved library
causes a nonzero exit. If Lean differs from the project's pin, run
`elan toolchain install leanprover/lean4:v4.36.0` for this release, put
`~/.elan/bin` first on PATH and check for an `ELAN_TOOLCHAIN` override.
Forge is only needed to run Foundry tests.

## Edit two files

`src/Main.lean` defines the entry point for Solidity's
`add(uint256,uint256)`.

```lean
import Adder.Prelude
open Adder.Prelude
@[abi "add(uint256 a, uint256 b)(uint256 result)"]
def add (a b : Word) : Word := a + b
```

Lean computes the selector and generates `add.entry : Call → May (List Word)`.
It checks the selector, zero call value and at least two argument words,
then reads the arguments and encodes the result. Extra bytes are allowed.
A short call, unknown selector or nonzero call value reverts with empty data.
The same signature supplies the JSON ABI, fuzz inputs and Solidity interface.

`Adder.toml` names the output and the entry. The generated
`adder_path` points to the checkout used to build the CLI. You can change it
to a path relative to the project directory, as shown here.

```toml
name = "sum"
entry = "add"
optimizer_runs = 200
adder_path = ".."

[[test]]
name = "two plus three"
selector = "771602f7"
args = [2, 3]
returns = [5]

[[test]]
name = "short call"
selector = "771602f7"
revert = ""
```

Run commands in the directory containing `Adder.toml`. Adder generates the
Lake package, `plain_kernel`, graph, proof inputs and statements inside
`.adder/`. Edit the manifest and Lean files under `src/`.

The generated Lake package sets `maxHeartbeats` to 2,000,000,
`maxRecDepth` to 65,536 and `adder.kernelSeconds` to 30. For a larger
project, set `max_heartbeats` or `kernel_seconds` above the first
`[[test]]`. You can omit `entry` for annotated functions. The generated
wrapper then has the name `contract.entry`.

### Use Adder from another repository

You can run `adder init` anywhere. To make a project portable, replace
`adder_path` above the first `[[test]]` with these two fields. Substitute
a published commit that matches your CLI and toolchain.

```toml
adder_git = "https://github.com/sm-stack/Adder.git"
adder_rev = "<full commit SHA>"
```

Run `adder build` once to fetch the dependency, then `adder doctor`.
Lake uses the repository's `formal` subdirectory and records its revision
in `.adder/lake-manifest.json`. The CLI bootstraps the download with its
own Lean pin. With a local checkout, `adder_path` points to the repository
root and the checkout supplies the pin. Commit `Adder.toml` and `src/`.
Build output stays under `.adder/`.

### Keep the editor responsive

Ordinary projects can leave `plain_kernel` to the CLI. If you write it
explicitly for a manual `Call` entry, defer it in the Lean language server while editing a large
function.

```lean
set_option adder.deferKernel true in
plain_kernel add
```

This skips the whole declaration in the editor. References to generated
names such as `add.kernel` need the option turned off. Command-line builds
still check the equation. A declaration that fails in Lean cannot acquire
a proof through this option.

## Test a boundary

Append this case to `Adder.toml` and run `adder test` again.

```toml
[[test]]
name = "wraps at 256 bits"
selector = "771602f7"
args = ["0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", 1]
returns = [0]
```

Each case sends an optional four-byte hex selector followed by the arguments
as 32-byte big-endian words. Use quoted decimal or `0x` strings for large
values. Set `value = 1` to send one wei. Give exactly one expected result,
either `returns` as a list of words or `revert` as hex bytes. An unexpected
status or payload fails the command.

`adder test` builds fast code under `.adder/test/` and runs it in revm
under Osaka rules. Each gas figure excludes intrinsic transaction gas.
Your selected build in `.adder/out/` stays intact.

### Load complete calldata

Save the complete input, including any selector, in a project-relative
file. For example, put `771602f7` followed by the two 32-byte words for
2 and 3 in `add.hex`. Use it in either kind of case.

```toml
[[test]]
name = "recorded add"
calldata_file = "add.hex"
returns = [5]

[[bench]]
name = "frequent add"
calldata_file = "add.hex"
weight = 4
returns = [5]
```

The resolved path must stay inside the project. Use `.bin` for exact
bytes or `.hex` for trimmed hex with an optional `0x` prefix. Other
extensions use automatic detection. Omit `args`, `selector`, `fn` and
`call`. The build cache includes the loaded bytes. Only benchmarks take
a weight, which defaults to one. A benchmark without an expected answer
requires success but accepts any returned bytes.

### Compare Lean and revm

`adder test --fuzz 128` runs your examples first, then compares the status
and all output bytes of 128 calls against the original Lean definition.
Inputs use a fixed seed. Adder cycles through ABI signatures, trying all-zero,
all-one and maximum words, empty, short and wrong-selector calls, then random
words and small first arguments. Allow at least eight cases per signature to
reach the random inputs. Without signatures it uses your test selectors and
argument counts. Some calls send value. A mismatch prints replayable calldata.
The report separates execution gas for returns and reverts.

For `bytes`, `uint256[]` and `bytes32[]`, Adder generates ABI offsets,
lengths and padded tails. The first seven calls per dynamic signature use
lengths 0, 1, 31, 32, 33, 64 and 65. The next eight probe bad offsets,
an oversized length, missing or incorrect selectors and a truncated tail.
Allow at least 16 calls per dynamic signature to reach random lengths.
Without signatures only the head words can be inferred.

The Lean evaluator computes Ethereum Keccak-256 locally. When a source
call requests a precompile, the local oracle cannot supply its answer.
Adder checks for halts and compares the fast runtime with a current build
in `out/` when available. Keep explicit known-answer tests for these calls.
Bound user-controlled loops and allocations before executing them. A revm
halt fails the run.

## Share helpers across call sites

Set `frames = "auto"` under `[build]` in `Adder.toml` to discover reusable
and larger helpers reachable from the entry, including imported helpers.
You can also list qualified Lean names explicitly.

```toml
[build]
frames = ["Sphincs.wots", "Sphincs.forest"]
```

This has the same effect as marking each helper with `@[plain_fn]`.
The optimizer may still inline a frame. Set `inline = "never"` in the
same section to keep the shared layout. An explicit list replaces discovery.
Use `frames = []` to rely on source annotations alone.

## Infer a Solidity interface

Use `@[external]` with the nominal types exported by `Adder.Surface`.

```lean
import Adder.Prelude
open Adder.Surface

@[external]
def total (a b : U256) : U256 := a + b
```

This exports `total(uint256,uint256)` with one `uint256` result. The selector
uses the unqualified Lean name. An optional leading `Call` or `[CallCtx]`
supplies the call context. `May R` and `View R` have the same ABI return types as `R`.
`Unit` returns no words. A product returns multiple results and a static
record returns one tuple in field order.

A `View` reads the current call and can revert. The dispatcher supplies the
call to the entire computation, including nested helpers and loop bodies.

```lean
import Adder.Prelude
open Adder.Surface

@[external]
def commitment (owner : Address) (data : BytesSlice) : View Bytes32 := do
  require! (← View.callValue) == 0
  require! data.len >= 18
  let tag ← data.readBytes18 0
  keccak (owner, tag)
```

The hash input here contains 20 address bytes followed by the first 18
payload bytes. Slice reads use a relative offset and calldata zero padding.
Check the length first to keep reads inside the slice. A `U256` or `Bytes32`
contributes 32 bytes. A `BytesN n` contributes the leading `n` bytes of
a word by default. Fixed arrays of up to 64 such parts pack in index order.
Use `digest cd parts` for the same hash as a raw word in a pure helper.

`foldRange lo hi init step` visits indices from `lo` through `hi - 1`,
passing the index and accumulator to `step`. `mapRange n f` collects
`f 0` through `f (n - 1)`. Use `View.foldRange` or `View.mapRange` when
each iteration can read calldata or revert. The first failure ends the loop.

`U256` arithmetic and bitwise operators work directly. For packed `Nat`
lanes, `open Adder.Surface.View` also enables wrapping word arithmetic
on `Nat`. Keep that scope local to code which needs EVM semantics.

Use `Bytes32`, `Address`, `Bool` and `BytesSlice` for `bytes32`, `address`,
`bool` and `bytes`. An immutable `Array Bytes32` or `Array U256` parameter
exposes a dynamic array. Direct size and index observations become calldata
reads. Guard the index when an invalid index should revert. See the
[typed example](../tests/fixtures/nested-calldata/src/Main.lean) and its
[Solidity calls](../tests/fixtures/nested-calldata/test/Proof.t.sol).
For more complex calldata access, use the existing `CallArray` interface.
Bare `Nat` and the legacy word notation in `Adder.Prelude` need an explicit
`@[abi "..."]` signature.

## Expose two Solidity functions

Append a second annotated function to the four-line starter. Both routes
share the same generated entry.

```lean
@[abi "mul(uint256 a, uint256 b)(uint256 result)"]
def mul (a b : Word) : Word := a * b
```

Lean computes each selector from the function name and canonical input
types during compilation. Parameter names and return types stay in the
generated ABI. Adder checks the selector and ABI head width independently
and uses the routes in place of the manifest signatures. For manual
`dispatch!` and `dispatchMay!` entries, the numeric forms
`(selector, words, result)` and `(selector, words, result, "signature")`
still work. Include signatures on every route or supply them in the manifest.

Use distinct selectors. Each `@[abi]` route can declare its own result length.
The first match wins. Short calls, unknown selectors and calls carrying
value revert with empty data. Append a case for the second route and run
`adder test`, then `adder build` and `adder verify` to check both routes
in one runtime.

```toml
[[test]]
name = "multiply"
selector = "c8a4ac9c"
args = [2, 3]
returns = [6]
```

## Write typed contracts

A static argument takes one `Word`. You can return a word, a tuple or a
structure of words. Use `May` to allow a revert. Fields are encoded in
declaration order. Each static result must match the word count
in its own signature. Use `Unit` for no outputs. Use canonical ABI types and
return Lean `Bool` for ABI `bool` so the encoder emits 0 or 1.

### Mix static and dynamic results

A route can return a calldata slice directly or inside `May`. Use
`BytesSlice` for a single `bytes` result and `CallArray U256` or
`ArraySlice` for a single `uint256[]` result.

```lean
import Adder.Prelude
open Adder
open Adder.Prelude (BytesSlice)

@[abi "ping()()"]
def ping : Unit := ()

@[abi "words(uint256[])(uint256[])"]
def words (xs : CallArray U256) : CallArray U256 := xs

@[abi "echo(bytes)(bytes)"]
def echo (data : BytesSlice) : May BytesSlice := do
  return data
```

The slice offset is absolute in calldata. The length counts bytes for
`bytes` and elements for `uint256[]`. The encoder supplies the ABI offset,
length and zero padding. For example, a five-byte payload yields three
words in a manifest test, with 32 in the first word, 5 in the second and
the five bytes left-aligned in the third. Use a slice within the decoded
input when computing a subrange. Heap arrays and tuples containing
dynamic fields are outside this interface.

See the [six-route project](../tests/fixtures/mixed-returns/src/Main.lean) and its
[round-trip tests](../tools/bench/src/fixtures.rs).

### Guard a loop and update an array

Replace the starter definitions with the following function. For a test
use `selector = "b4bb58fb"`, `args = [7, 3]` and `returns = [7, 8]`.
Replace the short-call test selector too.

```lean
@[abi "mix(uint256 x, uint256 n)(uint256 a, uint256 b)"]
def mix (x n : Word) : May (Word × Word) := do
  require! n < 8
  let mut a := zeros 9
  for j in [0:n] do
    a[j] := x + j
  return (a[0], a[1])
```

The guard rejects 8 and above. For dynamic storage use a guard such as
`require! len < 4096` before `let mut a := zeros len`. Choose the limit
for your contract. A bit mask would change which inputs it accepts.
With `open Adder.Prelude`, indexing a word array uses `a[i]!` semantics
and assignment uses `a := a.set! i v`. Other collections, including
`List` and `ByteArray`, retain normal proof obligations.

### Work with packed coefficients

Import `Adder.Swar` and open `Adder.Swar` alongside `Adder.Prelude`.
Use `require! inRange8 Falcon x` to validate eight coefficients in a
single word. The [SWAR library guide](design/swar-library.md) covers
packed arrays, scalar multiply-adds, byte swaps, bitsliced binary fields
and the audited revm benchmarks.

### Decode dynamic inputs and declare errors

```lean
error! BadLength()

@[abi "first(bytes data)(uint256 value)"]
def first (cd : Call) (s : BytesSlice) : May Word := do
  requireErr! s.len != 0, BadLength
  return cd.byteAt s.off

@[abi "digest(bytes data)(bytes32 value)"]
def digest (cd : Call) (s : BytesSlice) : Word := keccakSlice cd s

@[abi "items(uint256[] data)(uint256 count)"]
def items (s : ArraySlice) : May Word := do
  return s.len
```

The optional leading `cd : Call` gives access to calldata and chain
operations. It takes no ABI slot. A slice's `off` is an absolute byte
offset. Its `len` counts bytes for `bytes` and elements for `uint256[]`
or `bytes32[]`. Read element `i` with `cd (s.off + 32 * i)` after checking
`i < s.len`. The decoder checks alignment, the full head and padded tail.
The low-level byte and word readers do not enforce slice boundaries.

### Use a manual entry that can revert

Without `@[abi]`, the CLI uses the exact declaration named by `entry`.
Existing `cd : Call` contracts can keep their selector checks and
`signatures` settings. `matchSelector cd sig n` checks the selector,
zero value and the minimum head length. A zero flag makes `require!`
revert with empty data.

Use `dispatchMay!` for handlers of type `May (List Word)`. For example,
replace the starter source with this file and replace the starter test
cases with the two below. Run `adder test --fuzz 64` to check both routes.

```lean
import Adder.Prelude
open Adder.Prelude

def digest (cd : Call) : May (List Word) := do
  let (off, n) ← abiBytes cd 0
  requireErr! n <= 256, 0x12345678
  return [Adder.keccakBytes cd (calldataSlice cd off n)]

def first (cd : Call) : May (List Word) := do
  let (off, count) ← abiUintArray cd 0
  require! count != 0
  return [cd off]

def add (cd : Call) : May (List Word) :=
  dispatchMay! cd [
    ("digest(bytes proof)(bytes32)", digest cd),
    ("items(uint256[] values)(uint256)", first cd)]
```

```toml
[[test]]
name = "empty digest"
selector = "1b27a36f"
args = [32, 0]
returns = ["0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"]

[[test]]
name = "two items"
selector = "b0367821"
args = [32, 2, 9, 7]
returns = [9]
```

The first word is a byte offset relative to the end of the selector.
The second is a length. The decoders return an **absolute calldata offset**
past that length and either a byte length (`abiBytes`) or an element count
(`abiUintArray`, `abiBytes32Array`). Pass the zero-based head slot to each
decoder. Read element `i` at `cd (off + 32 * i)` after checking `i < count`.

Malformed inputs revert with empty data. The decoder requires an aligned
offset beyond its slot, room for the length word and enough complete words
for the padded tail. It checks capacity before scaling a count. String
routes also guard against offsets into later head slots. With manual
dispatch, check each offset against the full head size yourself. These
are bounds checks. They allow aliasing, gaps, nonzero padding and extra
trailing bytes. Use explicit application limits for hashing and loops.

### Call an Osaka precompile

The raw calls below return `Option Word`. Match the result directly in
a `May` handler and throw on `none`. The standard `Precompiles` wrappers
already propagate failure as a revert.

```lean
def power (cd : Call) : May (List Word) := do
  match modexp cd (arg0 cd) (arg1 cd) (argWord cd 2) with
  | none => throw []
  | some v => return [v]
```

| Call | Input |
| --- | --- |
| `sha256 cd (calldataSlice cd off n)` | Calldata bytes, or use `(Adder.wordBytes x)` for one word |
| `modexp cd base exponent modulus` | Three 32-byte integers |
| `ecrecover cd digest v r s` | Message digest and Ethereum signature |
| `p256Verify cd digest r s x y` | Message digest, signature and public key coordinates |

A failed call gives `none`. A successful call with empty output gives
`some 0` because the output word starts at zero. Check that recovery
produced a nonzero address or that P-256 returned 1 before accepting a
signature. Fuzzing checks for unexpected precompile calls on routes
where the source requests none. Measure the whole workload with `adder profile`.

**Why failure reverts by default.** EIP-150 caps the gas forwarded by
`STATICCALL` at roughly 63/64 of the available gas. A caller can leave the
precompile short of gas while the calling contract retains enough gas to
continue. The reader requires `status = 0` (`none`) to lead to `REVERT`
for raw `precompileWord`, `Kernel.preAt` and `modexpWord` calls. You can
throw custom error data. Propagate errors from the standard wrappers.

Use `Precompiles.tryWord` at a specific call only when the fallback is
acceptable even for valid input. For example, this handler returns zero
both for a rejected pairing input and for a caller-induced out-of-gas
failure. Never treat that zero as proof that the input was invalid.

```lean
import Adder.Precompiles
open Adder

@[abi "pair(bytes)(uint256)"]
def pair (cd : Call) (s : Prelude.BytesSlice) : May Nat := do
  match Precompiles.tryWord cd .bn254Pairing (dataBytes cd s.off s.len) with
  | none => return 0
  | some w => return w
```

The opt-in applies only to this match. Look for `Precompiles.tryWord`
in the definitions reached from `contract.entry` when reviewing a contract.

## Unchecked Semantics & Spec Footguns

The proof preserves the behavior of the Lean entry, including any checks
you leave out. Review these boundaries before relying on a successful build.

- **Word arithmetic.** On `Adder.U256`, `+`, `-` and `*` wrap modulo
  2^256, as in Solidity's `unchecked` blocks. Both `x / 0` and `x % 0`
  give zero on the EVM. Solidity still reverts on a zero divisor inside
  `unchecked`. Guard the divisor and check for overflow when required.
- **Scopes and types.** Opening `Adder.Surface.View` gives ordinary `Nat`
  expressions the same wrapping operators, even in index calculations.
  Limit the scope with `open Adder.Surface.View in`. In `Adder.Prelude`,
  `U256` and `Word` are notation for `Nat`. The qualified type `Adder.U256`
  is a `Word256 .uint` structure with a proof that its value fits in 256 bits.
- **ABI inputs and results.** Use `@[abi]` with `uint256` or `bytes32` for
  raw `Nat` inputs. For `@[external]`, choose a type the dispatcher can infer.
  Use `Address` for `address` and `Bool` for `bool`, including results.
  The dispatcher and standalone typed entries revert with empty data for
  addresses at least 2^160 and `Fp p` inputs at least `p`. To deliberately
  reduce a full word, accept a word and call `Fp.ofWord` yourself.
- **Array access.** Prelude's `a[i]` and `a[i] := v` use unchecked reads
  and writes. An out-of-range read can give the default value and a write
  can leave the array unchanged. Use `require! i < a.size` first when
  out-of-bounds access should revert. Check for wraparound when deriving `i`.
- **Tree encoding.** `Bytes8.tree level index` packs the level and the
  shifted index with bitwise OR. The caller must check the protocol's level
  range and index bound. In particular, keep `level ≤ 192` and
  `index >>> level < 2^32` so the shift count is valid and index bits cannot
  overlap the level. Indices differing only in the low `level` bits have
  the same eight-byte encoding.
- **Precompile lengths.** `sha256Bytes xs n` hashes the first
  `min n (32 * xs.size)` bytes of big-endian words. Reject oversized
  requests yourself if truncation would change the message. `modexp` sets
  all three operand lengths to 32 bytes. For `modexpLimbs`, `modexp512`
  and `modexpBytes`, supply the EIP-198 header of three 32-byte byte counts
  followed by the base, exponent and modulus in big-endian order.
  `modexpBytes` also clamps its input prefix to the buffer size. Check
  the header against the actual payload because missing input reads as
  zeros and extra bytes are ignored. The modulus length sets the output
  length. These two-word helpers keep the first 64 bytes and right-pad
  shorter results with zeros. A 32-byte result occupies the first word.
- **Fixed-size results.** On Osaka, the fixed-width BN254, BLS12-381,
  KZG and BLAKE2F precompiles always return their full, nonempty output
  on success (`status = 1`). The abstract `Chain.precompile` oracle in
  `Lang.lean` imposes no `RETURNDATASIZE` constraint. Adder right-pads
  short successful results with zeros, including `some []`. An all-zero
  point can represent the point at infinity, so its coordinates cannot
  tell you whether the call failed. Check status and verify that the
  target chain implements these precompiles. Use `precompileWord` for a
  single word and constant lanes 1 through 8 for multiword results.
- **Failure and gas.** EIP-150 limits forwarded gas to roughly 63/64.
  With `Precompiles.tryWord`, a caller can force the fallback on valid
  input by leaving the child too little gas. Revert on failure unless the
  fallback is safe in that case too.
- **Delegated accounts.** Under EIP-7702 a pinned address can point to
  delegated code. Checking the address or the delegation marker alone
  does not establish which runtime executes. Verify the effective target
  and its code against the satellite pin at execution time, or exclude
  delegated accounts from the deployment assumptions.

## Write a branch or a loop

Opening `Adder.Prelude` scopes the word operators to your code. `Word` and
`U256` spell Lean's `Nat`. The operators `+`, `-`, `*` wrap at 256 bits.
Both `/` and `%` give zero for a zero divisor.
Use `&&&`, `|||`, `^^^`, `<<<` and `>>>` for bit operations. Comparisons
`<`, `<=`, `>`, `>=`, `==` and `!=` work in guards and produce 0 or 1 in word contexts.
`argWord cd i` reads argument `i` starting at zero. `selector cd` reads
the selector alone. `calldataSlice cd offset length` uses byte offsets.

Start with the original two test cases for the following examples.
For a pure branch, replace the attribute and definition of `add` with this one.
The two starter cases still pass. Try `args = [9, 3]` with `returns = [6]`.

```lean
def add (cd : Call) : Outcome :=
  let a := arg0 cd
  let b := arg1 cd
  ensure (matchSelector cd 0x771602f7 2)
    (if a < b then .returns [a + b] else .returns [a - b])
```

For an array example, keep the import and `open` and use these definitions
with the original two starter cases. The first argument bounds the loop.
For `[2, 3]` the second element is `1 * 1 + 1 + 3 = 5`.

```lean
@[plain_fn] def squarePlus (x y : Word) := x * x + x + y

def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  let n := arg0 cd
  if n ≥ 8 then throw []
  let mut a := Array.replicate n 0
  for i in [0:n] do
    a := a.set! i (squarePlus i (argWord cd 1))
  return [a[1]!]
```

For a nonzero initial value, use `Array.fill`. It generates a zero
allocation and a bounded loop. A single-sided return can handle a special
case before the final result.

```lean
def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  let n := arg0 cd
  require! n < 8
  let a := Array.fill n 5
  if n == 0 then return [7]
  return [a[1]!]
```

### Mix modular arithmetic

Use `Adder.Mod.add`, `mul`, `of` and `neg` with positive, compile-time
moduli below 2²⁵⁶. For example, the following function reduces both inputs
in the field of order 19 before adding in the field of order 17.

```lean
def mix (x y : Word) : Word :=
  Adder.Mod.add 17 (Adder.Mod.of 19 x) (Adder.Mod.of 19 y)
```

The first scalar modulus gets field optimizations. Adder lowers other
moduli to word operations such as ADDMOD, MULMOD and MOD. Array functions
use word operations throughout. Loop turn tables (`Mod.entry`) still
require the primary scalar field. For a runtime modulus, use
`Adder.waddmod`, `Adder.wmulmod` or `Adder.wmod` directly.

## Split a project and carry loop state

Save the following in `src/Field.lean`. Adder flattens nested, nondependent
records in declaration order. Updating a record creates no additional EVM
allocation. Internal records can carry arrays alongside words.

```lean
import Adder.Prelude
open Adder.Prelude

structure State where
  sum : Word
  buf : Array Word

error! TooLarge()

@[plain_fn] def checkSize (n : Word) : May Word := do
  requireErr! n < 8, TooLarge
  return n

@[plain_fn] def step (st : State) (i : Word) : State :=
  { st with sum := st.sum + 1, buf := st.buf.set! i i }
```

Replace `src/Main.lean` with this entry. Import `src/Math/Helpers.lean`
as `import Math.Helpers` in the same way. Lake follows the imports.
The starter manifest and tests still apply.

```lean
import Field
open Adder.Prelude

def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  let n ← checkSize (arg0 cd)
  let mut st : State := ⟨arg1 cd, Array.replicate n 0⟩
  for i in [0:n] do
    st := step st i
  return [st.sum]
```

A helper that throws or takes a record is inlined. Scalar helpers can also
run inside branches and loops with live arrays. Static word records at the
entry boundary use `entry.asWords`, a generated Lean definition that reads
arguments starting at byte 4 and flattens returned words. Check the selector
and length explicitly. Decode dynamic arrays from `Call` inside the entry.

`error! TooLarge()` computes the four-byte Keccak selector `0x218e0a07`
at elaboration time. `throw (customError TooLarge)` sends the same bytes as a
failed `requireErr!`. To test the example as written, append this case.

```toml
[[test]]
name = "too large"
selector = "771602f7"
args = [8, 0]
revert = "218e0a07"
```

Both test and profile report the payload and matching source location for
literal selectors and named numeric constants. Reusing a selector at several
sites lists the possible locations.

## Find expensive array accesses

Run `adder build` followed by `adder profile`. The profiler executes
`.adder/out/<name>.hex` against every `[[test]]` in revm and checks each
expected return or revert. A missing runtime triggers a build. After
editing the source, rebuild so the `.spans` file matches your code.

The total includes execution gas for expected reverts. **Copies** counts
stack moves, pushes, pops and copy instructions. **Control** counts jumps,
destinations and exits. **Memory**, **Calls** and **Hash** track memory
operations, EVM calls and Keccak. **Compute** covers the remaining opcodes.
The five most expensive opcodes are ranked by total gas. Each emitted loop
has a source line, measured gas and completed iteration count. Outer loops
include the work of inner loops, so avoid adding these rows together.
Code size splits the linked runtime at shared frame addresses. Inlined
helpers share their caller’s budget. Trailing data counts toward the last
range. Rebuild after changing any module under `src/`.

In the `squarePlus` example, the loop writes only at indices in
`[0:n]`. Its final read at index 1 needs a guard because `n` could be 0 or 1.
Look for a line like this in the report.

```text
  src/Main.lean:13  guarded array read (~8 gas per access)
```

If the contract should reject those lengths, add `require! 1 < n` before
allocating. For a variable index, use `require! i < n`. Bound dynamic
lengths below 2³² before allocating, preferably with an application limit
like `require! n < 8`. Keep only the updated array after `set!`.

Adding a requirement changes the contract. Out-of-bounds reads normally
give zero and writes leave the array unchanged. A failed requirement
reverts. Test both sides of the boundary and profile again. The guard
estimates count a comparison and one or two multiplications. Shared
checks, stack moves and the cost of a new requirement affect actual savings.

To measure this yourself, try the function below with the two starter
cases. Run `adder build --fast` and `adder profile` before and after
uncommenting the index requirement. With arguments `[2, 3]`, the two
guards disappeared and execution fell from 188 to 181 gas in our test.

```lean
def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  let n := arg1 cd
  let i := arg0 cd
  require! n < 8
  -- require! i < n
  let a := Array.replicate n 0
  let b := a.set! i 5
  return [b[i]!]
```

The warnings describe generated code, including paths your tests may skip.
Inlining and macros can leave some operations without a source location.
Stack errors point to the enclosing body or result when the failing
instruction has no direct Lean expression.

## Choose and verify a runtime

During development, `adder build --fast` uses a small search and retries
with more stack moves if needed. Run `adder build` again before release.
It compares the fast and baseline layouts with several optimization passes.
With tests, Adder profiles the first passing structured layout. It counts
calls to shared functions and measures gas in completed loop iterations.
It uses the remaining runtime space to try inlining frequently called
helpers, including helpers that return several words. Both the original
and expanded forms compete. When multiple loops include a state of at
least five slots, Adder keeps the initial source order and narrows the
search. Up to three hot inner loops get extra work to avoid copying
values at their last use. With no tests, nesting depth guides that choice.
Set `ADDER_BUILD_TRACE=1` to see profile counts, the proposed inline plan
and the size, price and elapsed time of each passing candidate.

For projects without explicit frames, the optimizer can also share a
repeated arithmetic helper defined in `src/Main.lean`. For split array
projects it can inline a leaf in one caller while keeping it shared
elsewhere. `adder profile` reports exclusive gas by linked frame, including
dispatch and call stubs. Set `inline = "never"` under `[build]` to disable
the alternative source placements.

Single-contract candidates must be nonempty and fit the EIP-170 limit of
24,576 bytes. If none fits, Adder tries [partitioning](#build-and-deploy-a-bundle). When `Adder.toml` contains tests, Adder runs each eligible candidate
in revm. A wrong result, unexpected revert or halt disqualifies that
candidate. Single-runtime competition minimizes weighted execution gas,
breaking ties by runtime length. Explicit `[[bench]]` cases determine the
workload. Otherwise Adder uses tests expecting success, or all tests if
every case expects a revert. `adder profile` reports the test workload,
which can have a different total. Fast builds skip this competition.

Without a workload, the ranking uses
`200 × runtime bytes + optimizer_runs × estimated execution gas`, with
eight trips per structured loop. Cascade must strictly improve this cost.
The summary shows the model for one turn per loop. The default is 200
runs. `adder build --runs 1000` changes the layout search for one build.
With no tests, `--runs 0` ranks by size alone. Builds with tests still
rank the resulting layouts by measured gas. Multiple precompile calls
use a narrower search to limit memory use.

For large nested loops, set `bounded_layout = true` above the first
`[[test]]` in `Adder.toml`. This fixes the initial loop order, limits
permutation searches at wide joins and enables spills for deep operands,
including in fast builds. The scheduler restores loop order by following
permutation cycles through the top stack slot. On long hot paths it also
compares two instruction orders and tries spilling at the DUP16 limit.
Release builds group optimizations into up to four trials per graph
alongside the development layout. The additional combinations try
literal pushes in loops and immediate array offsets. Bounded search
can reduce build time or find a layout where the default fails. It may
miss a cheaper layout. The same revm ranking and proof checks apply.

After changing the source, run `adder test`, `adder build`, then
`adder verify`. Verification checks the **existing** output against the
current source and builds if the hex file is missing. Adder selects the
straight-line witness, structured plan or array lowering proof and runs
Lake on `.adder/Statements.lean`. The theorem `Verified.bytecode` states
`Runs` or `Returns` for every call. For the starter it proves
`∀ cd : Adder.Call, Adder.Runs cd Verified.code (Adder.Outcome.of (add.entry cd))`,
including dispatch and decoding. Lean checks the exact axiom list
`[propext, Quot.sound]` and rejects two altered runtimes against the
instruction table. The printed SHA-256 hashes the decoded runtime bytes.

If the build reports `Selected cascade`, keep the generated rewrite witness
with the other proof inputs. The same `adder verify` command handles it.
Adder splits scalar and array proofs at 24 plan segments or 4,096 runtime
bytes. To split sooner, set
`proof_split_segments = 8` above the first `[[test]]` in `Adder.toml`.
The generator splits at declaration boundaries. The final theorem, axiom
check and tamper checks stay the same.

The theorem proves functional equivalence under a gasless EVM model.
`Evm.lean` omits gas accounting to keep the semantic core small. The model
takes hashes and precompiles from the chain. Check gas sufficiency, physical
memory bounds and the intended business rules separately.

For `@[external]`, inspect the generated `contract.entry` and the handlers
it calls. Compare selectors, decoding checks and return encoding with the
intended ABI. The [two layers of the specification](../README.md#how-it-is-trusted)
include the core semantics and the surface definitions used by the entry.
The macros and elaborators in `Prelude.lean` sit outside the specification
TCB. Review the terms they generate. The audit pins the three core files
and `Check.lean`. Review the surface library revision separately.

## Deploy from Foundry

`adder build` writes the runtime, creation code and standard JSON ABI under
`.adder/out/`. Annotated projects get the ABI directly from `@[abi]`.
For a manual entry, the optional top-level `signatures` array uses
`functionName(input types)(output types)`. Parameter names are optional.
Use canonical types such as `uint256`. Without any signatures the ABI is
empty. Check the declared types against the Lean logic. The theorem covers
runtime behavior, while signatures describe how clients encode calls.

`adder export --sol` verifies the current runtime, then writes a standalone
Solidity file with the Lean entry, theorem and SHA-256. For the starter
project, copy `sum.sol` into your Foundry source directory. A new build
removes the old Solidity export, so export again after rebuilding.

```solidity
pragma solidity ^0.8.20;
import {Sum, ISum} from "./sum.sol";

contract SumTest {
    function testAdd() public {
        ISum instance = ISum(address(new Sum()));
        require(instance.add(2, 3) == 5);
    }
}
```

The constructor returns the exact verified bytes. For direct deployment,
send the decoded `sum.creation.hex` as transaction data without a recipient.
The ten-byte creation prefix uses PUSH0. Select a chain supporting Shanghai
and every opcode used by the runtime.

## Move constant tables out of the main runtime

Set `external_rom = true` under `[build]` in `Adder.toml` to move packed literal
array lookups from inline CODECOPY to EXTCODECOPY. This saves main runtime
space at the cost of a cold account access on the first lookup. It requires
a live lookup and one main runtime without satellites. Use `adder deploy`
to install the data contract and main runtime together.

The bytecode theorem assumes the exact ROM bytes at the address printed
by `adder build`. To audit a deployment, fetch both runtimes at the same
block and run `adder audit deployed.hex deployed.rom.hex`. See the
[ROM example](../examples/rom/src/Main.lean) for a table lookup.

## Build and deploy a bundle

With the default settings, a contract that fits in 24,576 bytes stays in one
piece. If no single layout fits, Adder looks for functions marked
`@[plain_fn]` that can run in separate contracts. Calls from your client
still use the original Solidity ABI on Main.

These settings are optional. Put them in their own table in `Adder.toml`
(or `adder.toml`), after the top-level project settings.

```toml
[build]
split = "auto"
# max_contracts = 5
# max_module_bytes = 10500
# max_proof_weight = 1200
```

Writing `split = "auto"` enables `frames = "auto"` when you omit `frames`.
Projects that omit both settings retain their existing frame selection.
With no `max_contracts`, the planner tries increasing contract counts,
starting at two, and stops when another contract no longer improves the
score. The search allows up to eight contracts, or twelve when
`optimizer_runs` is at least 1,000. An explicit limit includes Main.

An explicit byte cap also triggers partitioning below the protocol limit.
Each module can use up to 24,576 bytes or the smaller configured cap.
Inlining can change the partition and increase the contract count.
The proof budget counts decoded instructions in the assigned function
bodies, including the entry and each local replica. It excludes generated
call stubs and dispatch. Use `split = "never"` to require one contract under
EIP-170 and ignore the optional caps. The separate top-level
`proof_split_segments` setting controls Lean file size only.

A program can exceed 64 KiB in total. Individual functions still have to
fit, so mark cold stages with `@[plain_fn]`. A word helper can hash memory
or use `sha256`, `modexp`, `ecrecover` and `p256Verify`. Propagate failure by reverting, as in
[the precompile example](#call-an-osaka-precompile). A helper that needs
local failure handling must use `Precompiles.tryWord` explicitly.

An array project can also offload a helper that takes one bounded or fixed
`Array Word` and returns that array with updated elements. Length must stay
the same. Hashes and precompiles can consume calldata slices at literal
offsets after the function ID and argument words. Use a constant length or
a length bounded by a literal mask, such as `calldataSlice cd 68 (x &&& 31)`.
The maximum end offset is 65,504. Keep dynamic offset decoding, validation
and resizing in Main. The planner keeps loop-nested array and slice calls local.

Include representative `[[test]]` cases. Adder uses their call counts,
then runs the best cuts for each layout in revm. It may duplicate a
small shared leaf to turn external calls into local jumps. Satellites can
call later satellites in the manifest. Deployment starts at the end of
that list and finishes with Main. Adder ranks passing bundles by CREATE2
deployment gas plus `optimizer_runs` times the weighted mean execution gas.
Without a workload it estimates execution from the call graph.
Run `adder profile` to see module sizes, calls and gas. An **unexecuted cut** warning means the tests missed that call site.
Add a case that reaches it to measure its cost.

`adder build` writes Main to `.adder/out/<name>.hex`. A bundle also has
`sat_0.hex` and subsequent satellite files, creation code, `bundle.json`
and `Deploy.s.sol`. Keep these files together. Run `adder verify` and
`adder audit` as usual. Each satellite gets its own proof. The theorem for
Main assumes the exact satellite bytes at each listed address. An audit
checks the local satellites even when you supply Main's runtime as an
argument. To check a live deployment, also compare `cast code` at every
satellite address in the manifest with its local runtime.

`adder deploy` verifies the selected output and simulates deployment in
Forge. For a bundle use this script in place of `export --sol`. For a real
deployment, configure a Foundry signer such as `ETH_KEYSTORE_ACCOUNT` and
run `adder deploy --rpc-url "$RPC_URL" --broadcast`. The chain must have
the standard deterministic deployment proxy. The script checks the proxy,
creation bytes and deployed code hashes and reuses matching contracts.

See [Automatic partitioning](design/auto-partitioning.md) for the protocol,
proof assumptions and reproducible benchmarks.

## Audit a deployment

Start from reviewed sources, pinned dependencies and a clean build directory.
Review the project before running it. Lean elaboration and Lake can execute
project code. The audit trusts your toolchain and the library you select.

```sh
adder doctor
adder build
adder verify
adder audit
cast code "$ADDRESS" --rpc-url "$RPC_URL" > deployed.hex
adder audit deployed.hex
adder audit "$(cat deployed.hex)"
```

Without an argument, Adder reads `.adder/out/<name>.hex`. Supply a file of
hex digits with an optional `0x` prefix or pass the `0x` string directly.
Use the runtime at the address of interest. Creation code includes a
constructor, and a proxy's runtime typically differs from its implementation.

A successful audit compares decoded bytes and SHA-256 with the length and
literal in `Verified.code`. It regenerates the proof, checks
`.adder/Statements.lean` again even on a warm build, and replays the
entry and generated proof modules with Lean's `leanchecker`. The certificate
shows the `Verified.bytecode` statement, the exact axiom list
`[propext, Quot.sound]`, both tamper checks, and SHA-256 for each of
`Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean`. Compare those four
file hashes against your reviewed checkout. The statement hash covers the
UTF-8 theorem header from `theorem bytecode` up to, excluding, ` := by`.
Record the runtime hash too, since the theorem names the code by reference.

The extra source scan checks Lean files under `src/` and the four core
files for prohibited tokens such as `sorry`, `axiom` and `native_decide`.
It is a lexical check. The theorem's transitive axiom check runs separately
inside Lean.

A single differing byte causes a nonzero exit with its zero-based offset,
both byte values and both digests. Check the address, chain, block, build
settings and source revision. If you've intentionally rebuilt the project,
inspect any changed statement and run `adder verify` to refresh it before
auditing again. The supplied bytes never replace the local runtime.

A normal audit checks the compiled theorem type and uses
`leanchecker --fresh AuditReplay` for the import closure. Run
`make check-smoke` for the parallel project suite and `make check` for
the examples. Smoke audits reuse the prebuilt library.

## Starting an example

For a dedicated Lake example with an independent Solidity comparison,
start from an existing package. Copy `tests/control` for the frame (one directory, several kernels, no
constants and no crate), and `tests/fixtures/legacy/exp64` for `make pack`.

### The files

A directory under `examples/` (something deployed elsewhere, with its
baseline) or `tests/` (a kernel written to take a rule of the checker or
a path of the optimizer), both at the same depth: the Makefile and the
Lake package read the root as `../..` and `../../../formal`.

| File | What it is for |
|---|---|
| `formal/lakefile.toml`, `lean-toolchain` | a Lake package that requires `../../../formal` |
| `formal/<Name>/<Function>.lean` | the source: an ordinary Lean function with `plain_kernel f` after it (README, "A kernel as an ordinary function"), or a kernel written with `Build` |
| `formal/Export.lean` | `lake env lean --run Export.lean <kernel>` prints the kernel's graph, the text `adder` reads |
| `formal/Gen.lean` | names each kernel for `Adder.Gen.main`: it runs both checks and writes the proof file and the tamper files |
| `formal/<Name>/<Function>Artifact.lean` | written by `Gen`, never by hand: the code, and one `decide +kernel` a segment |
| `formal/<Name>/Statements.lean` | the final theorem, what a reader has to read for it, and its axioms pinned |
| `artifacts/<kernel>.hex`, `.ir`, `.facts`, `.plan` or `.wit`, `.gas` | written by `adder lean`: the code, the kernel of words, the facts of the upper check, the plan (a kernel that branches, requires or loops) or the witness (straight code), and what the cost model says of the code |
| `baseline/` | a forge project with the Solidity the code is compared with: `foundry.toml` with solc 0.8.34, via-IR, 500 runs and `out = "out-r500"`; a library behind one external function, or the code as deployed |
| `pack/` | only where the code is packed: a forge project as a user's would be (`docs/design/packaging.md`) |
| `out/` | everything else derived; git ignores it |
| `Makefile` | the targets below |

### The Makefile's targets, in the order they are first run

1. `regen`: `lake build <Name>.<Function>`, then `Export` writes
   `out/<kernel>.graph`, then `adder lean out/<kernel>.graph artifacts
   <kernel>` writes the five files, then `proofs`.
2. `proofs`: `Gen <kernel> structured <Module> <hex> <ir> <facts> <plan>
   <out.lean>` (or `artifact ... <wit>` for straight code that has a
   `.wit`) writes the proof file. `Gen` fails here if either check does.
3. `lean`: `lake build`, the proof file and `Statements.lean` with it.
4. `tamper`: `Gen` writes corrupted copies and `lake env lean` checks
   that each is refused.
5. `diff`: `forge build` in `baseline/`, then `evmrun diff` on 5,000
   inputs, and on inputs of each kind random words do not reach.
6. `cost`: `evmrun cost`, the cost model beside the runs.
7. `pack`, where the code is packed.

`check` is `lean tamper diff cost` (and `pack`): what `make check` at the
root runs for every example. `regen` is run by hand after a change to
the source or to `src/`.

### The final theorem

State it in `Statements.lean` about the function as written, for every
call: `cd : Call` and no hypothesis. A function that requires nothing
returns a list of words and is stated with `Returns`; one that may
revert returns an `Outcome` and is stated with `Runs`. `plain_kernel f`
gives `f.kernel` and an equation, `f.denote` or `f.outcome`, that turns
what the artifact proves into the function:

    def powCode : List Nat := PowArtifact.code

    theorem pow_bytecode (cd : Call) :
        Runs cd powCode (pow (cd 4) (cd 36) (cd 68)) := by
      have h : Runs cd powCode (outcome pow.kernel cd) := PowArtifact.runs cd
      rwa [pow.outcome] at h

    /-- info: 'Exp.pow_bytecode' depends on axioms: [propext, Quot.sound] -/
    #guard_msgs in
    #print axioms pow_bytecode

With `Returns` the two lines are `Returns cd code (denote f.kernel cd)`
from `Artifact.returns cd` and `rwa [f.denote]`. A function of the call
itself (`def f (cd : Call) : Outcome`) is stated as `Runs cd code (f
cd)`. List the imported definitions and any pinned modulus in the statement
file. A raw kernel must implement selector, call value, length and narrow
argument checks explicitly where required. See `tests/fixtures/legacy/calldata` for
dynamic offset and length checks. Annotated projects generate their own
wrapper, which you can review with `adder inspect`.

### Tamper files

A tamper file states, for corrupted copies of the artifact, that the
checker refuses each (`docs/design/testing.md`). Three commands of `Gen`
write them, and a kernel has those its shape gives rise to:

- `tamper <namespace> <artifact module> <hex> <ir> <plan or wit>
  <out.lean>`: the lower check, the code against the kernel of words.
  From a witness, wrong instructions in straight code; from a plan, the
  cases of its first loop if it has one, else of its first requirement.
  `Gen` writes none for a kernel that branches or loops on an input
  before that requirement, or branches before that loop.
- `tamper-facts <namespace> <artifact module> <hex> <ir> <facts>
  [<plan>] <out.lean>`: the upper check, the kernel of words against the
  source. Wrong bounds of sums and products, a node said to be another,
  a branch with its sides exchanged, a calldata word at another offset,
  a requirement that reverts with other data. It applies to any kernel;
  give the plan too for one that loops. Have it where the kernel has
  arithmetic modulo the modulus, a loop or a requirement.
- `tamper-calls <namespace> <hex> <ir> <plan> <out.lean> [kinds]`: a
  kernel that calls functions, or has one branch for several choices of
  one test. Each kind named must be written, or `Gen` fails.

### Inputs for `evmrun diff` and `evmrun cost`

`evmrun diff <baseline> <code> <nwords> <count> [<selector>]` sends
random words. Most functions need more:

- `cap:<word>:<n>` keeps argument `<word>` below `<n>`, a word in
  decimal or `0x` and hex: `cap:0:0x100000000000000000000000000000000`
  for a `uint128`.
- `bits:<word>` shifts the argument right by 0 to 256 bits in turn:
  every size.
- `in:<file>` runs the file's inputs first, a line each as hex, with the
  answer expected after a space if there is one. The example's crate
  writes them where no random word reaches a path (a point on a curve).
- `value:<n>` sends that much with each call.
- `evmrun gas <code> <calldata>` and `evmrun prof <code> cd:<calldata>`
  are one call; a call that reverts is given with `err=`.

`evmrun cost <code> <gas file> <nwords> <count> ...` takes the same
arguments and asks more: some call that returns must take the model's
costlier path, and each loop a turn. Name inputs that do. Where no call
can take that path (the model adds up the dearer side of every branch,
and no one call takes them all), say `path:any`: every call is still
held to the price of the way it took.
