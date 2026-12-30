# From a Lean contract to audited EVM bytecode

Tarn is a language for verified contracts. Write one in Lean and get EVM
bytecode with a proof that it does what the source says. There are two kinds of
project:

- A stateless one is a verifier or a math kernel: a function of its calldata,
  as `pure` in Solidity. The quickstart below creates one, and most of this
  guide is about them.
- A stateful one has storage, events, `msg.sender` and calls of other
  contracts. Start with
  [the stateful tutorial](#tutorial-your-first-stateful-contract).

## Five-minute quickstart

Write each Solidity method as a Lean function in `Tarn.Surface`. Mark it
`@[external]` and return a `Pure`. Here is the entire `src/Main.lean` that
`tarn init sum` creates.

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : Pure U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum
```

With Rust, Cargo and [elan](https://github.com/leanprover/elan) installed,
run the following from the Tarn checkout.

```sh
cargo build --release -p tarn-lang
export PATH="$PWD/target/release:$PATH"
tarn doctor
tarn init sum --local
cd sum
tarn test
tarn build
tarn audit
tarn test --profile
```

`--local` takes the Lean library from this checkout. Leave it out with a
[release binary](#use-tarn-from-another-repository). Tarn builds the required
Lean libraries in `formal/` automatically through Lake. The first toolchain download and build can take a few minutes.
`tarn build` compiles the contract, checks in Lean's kernel that the bytes do
what the source says and writes the Solidity files. `tarn audit` replays that
proof afresh. Deployment is a separate step. While you edit, `tarn check` reads
the source alone, and `tarn build --fast` compiles a quick layout without a proof.

Check that both tests pass, the audit matches the runtime to `Verified.code`
and kernel replay succeeds. Use `.tarn/out/sum.creation.hex` to deploy and
`.tarn/out/sum.hex` to [check the installed code](#audit-a-deployment).
`.tarn/out/sum.sol` has the contract for Foundry.

`tarn --help` lists the six commands and `tarn doctor`, and `tarn <command> --help`
the options of one.

## Check your tools

Run `tarn doctor` from the checkout or a project directory. It reports
elan, Lean, Lake, Cargo, optional Forge and the resolved Tarn library.
A missing required tool, mismatched Lean version or unresolved library
causes a nonzero exit. If Lean differs from the project's pin, run
`elan toolchain install leanprover/lean4:v4.36.0` for this release, put
`~/.elan/bin` first on PATH and check for an `ELAN_TOOLCHAIN` override.
Forge is only needed to run Foundry tests.

## Edit two files

Edit `src/Main.lean` and `Tarn.toml`. The starter's `add` function takes
two unsigned 256-bit words. `Pure U256` means it can read the current call,
return one unsigned word or revert. All helpers in a `Pure` computation see
the same call. This example rejects a zero increment with a custom
message and reverts on overflow. Bind a computation with `←` and a pure value with `:=`.

Tarn derives `add(uint256,uint256)` from the Lean declaration. The wrapper
checks the selector, zero call value and a complete two-word head. Short
calls, unknown selectors and value transfers revert with empty data.
Trailing bytes are allowed. The same signature supplies the JSON ABI,
test routing, fuzz inputs and Solidity interface.

The starter manifest below uses a relative `tarn_path` for a project
immediately inside the checkout. `tarn init --local` writes the full path for you.

```toml
name = "sum"
entry = "add"
optimizer_runs = 200
tarn_path = ".."

[[test]]
name = "two plus three"
fn = "add"
args = [2, 3]
returns = [5]

[[test]]
name = "short call"
fn = "add"
revert = ""
```

Run the CLI beside the manifest. Tarn generates a Lake package, compiler
graph, proof inputs and statements under `.tarn/`. No key of the manifest
sets the limits of Lean, picks a search for layouts or keeps a frame from being
expanded. One that still has `kernel_seconds`, `max_heartbeats`,
`bounded_layout` or `inline` is refused: remove the line. Omitting `entry` lets
the CLI name the generated dispatcher `contract.entry`.

### Use Tarn from another repository

You can run `tarn init` anywhere. It says in one line where the new project
finds the Lean library:

| Command | The library |
| --- | --- |
| `tarn init sum` with a release binary | The commit that the binary was built from, from GitHub |
| `tarn init sum` with a `tarn` built from source | The tag `v<version>` of your `tarn`, from GitHub |
| `tarn init sum --rev <rev>` | Another release tag or full commit from there |
| `tarn init sum --local` | The checkout that your `tarn` was built in |
| `tarn init sum --local <path>` | The Tarn checkout at `<path>` |

A `tarn` built from a checkout can be ahead of the last release, and `tarn audit`
refuses a library whose pinned files are not its own: use `--local` there. Version
`0.0.0` is a dev version without a tag. With `--local`, a single directory is the
project: `tarn init --local sum` takes the checkout that `tarn` was built in, and
`tarn init --local <path> sum` the one at `<path>`. A project with `--local` holds a path of your
machine. To make it portable, replace `tarn_path` above the first `[[test]]` with
these two fields, for the revision of your `tarn`:

```toml
tarn_git = "https://github.com/sm-stack/tarn"
tarn_rev = "<full commit SHA>"
```

Run `tarn build` once to fetch the dependency, then `tarn doctor`.
Tarn takes the repository's `formal` subdirectory and builds it once for
all projects that pin the same sources, in the
[library store](#the-library-store). The CLI bootstraps the download with
its own Lean pin. With a local checkout, `tarn_path` points to the
repository root and the checkout supplies the pin. Commit `Tarn.toml` and `src/`.
Build output stays under `.tarn/`.

## Test a boundary

Append this case to `Tarn.toml` and run `tarn test` again.

```toml
[[test]]
name = "addition overflow"
fn = "add"
args = ["0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", 1]
revert = "0x4e487b710000000000000000000000000000000000000000000000000000000000000011"
```

The `fn` field selects a method by name. Tarn prefixes its selector to
the arguments, encoded as 32-byte big-endian words. Use quoted decimal
or `0x` strings for large values. Set `value = 1` to send one wei. Give exactly one expected result,
either `returns` as a list of words or `revert` as hex bytes. An unexpected
status or payload fails the command.

`tarn test` builds fast code under `.tarn/test/` and runs it in revm
under Osaka rules. Each gas figure excludes intrinsic transaction gas.
Your selected build in `.tarn/out/` stays intact.

A case that passes runs once. One that fails is run once more, without a flag,
to say where it reverted: the error by name, each function from the innermost
with its line and column, and the turn of each loop.

```text
  FAIL  overflow (791 gas)
    expected return 11
    got      revert with Panic(0x11), arithmetic overflow or underflow: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff * 3
    at scale (src/Main.lean:9:12)
       | let y ← x * 3
    at total (src/Main.lean:17:12), turn 2 of the loop at src/Main.lean:15:2
       | let q ← scale v d
    runtime: 0x4e487b710000000000000000000000000000000000000000000000000000000000000011, REVERT pc=0x191
```

Calldata that the ABI decoder refuses is told by its first fault, such as
`argument 2 (bool) is 7, which the type does not hold`. The lines come from
running the exported source, before any optimization, and Tarn names one only
if that reverts with the same bytes as the runtime. Where the export folded a
check away, a line can read `one of` with the lines that it can be.
`tarn test --trace` does this for each case that reverts, the expected ones
too, and adds the frames of every case with their gas.

### Test a stateful project

With `kind = "tx"`, `tarn test` runs `forge test`. It builds and proves the
contract first if the source changed since the last build, so the tests are
always of proved bytes. The source is `Tarn.toml` and what `Main.lean` and
`Statements.lean` import. An edit of a Spec that they do not import asks for no
build, and `tarn test` does not check that Spec either. What follows `--` goes to Forge, `--trace` is its
`-vvvv` and `--fuzz N` its `--fuzz-runs N`:

```sh
tarn test
tarn test -- --match-test testTransfer
```

Forge runs the tests that failed once more, for a trace. From it Tarn names
where the contract reverted in the last call that failed:

```text
  testBad() of test/A.t.sol:ATest
    transfer(address,uint256) → revert with ERC20InsufficientBalance(sender=0x7fa9385be102ac3eac297483dd6233d62b3e1496, balance=95, needed=500)
    at move (formal/Main.lean:74:31)
       | Core.req (amount ≤ balance) (ERC20InsufficientBalance src balance amount)
    at transfer (formal/Main.lean:85:2)
       | move (Address.ofWord sender) dst amount
```

It knows the contract by its creation in the test, so one whose code was put in
place with `vm.etch` is not found. Where several tests of one kind cannot be told
apart, as after an early return, the line reads `one of`, and `likely` where
the test can also be the library's. Code with shared parts, from `opt = "size"`,
`max_regress` or a contract over the limit, has no map of its jumps, and there the
bytes of the revert alone decide.

The optional case fields `state_before` and `state_after` are reserved for
stateful execution. Omit them or use `{}` or `[]`. Populated fields fail
in stateless mode so a test cannot silently skip a state assertion.

### Load complete calldata

Save the complete input, including any selector, in a project-relative
file. For example, run `cast calldata "add(uint256,uint256)" 2 3 > add.hex`
from the project directory. Use it in either kind of case.

```toml
[[test]]
name = "recorded add"
calldata_file = "add.hex"
returns = [5]

[[profile]]
name = "frequent add"
calldata_file = "add.hex"
weight = 4
returns = [5]
```

The resolved path must stay inside the project. Use `.bin` for exact
bytes or `.hex` for trimmed hex with an optional `0x` prefix. Other
extensions use automatic detection. Omit `args`, `selector`, `fn` and
`call`. The build cache includes the loaded bytes. Only a `[[profile]]` case
takes a weight, which defaults to one. Without an expected answer it
requires success but accepts any returned bytes.

### Say which calls count

A `[[profile]]` case is a call that stands for the use of the contract, and
`weight` says how often it is made against the others. `tarn build` ranks
layouts by the first of these that `Tarn.toml` has:

| `Tarn.toml` has | Layouts are ranked by | `tarn build` says |
| --- | --- | --- |
| `[[profile]]` | their measured gas, weighted | nothing |
| `[[test]]` alone | the measured gas of the tests that return, or of all where each reverts | one line |
| neither | what the compiler estimates of size and gas | a warning |

`tarn build --fast` runs no calls and says nothing. Tests are a fair start.
Add a `[[profile]]` where some calls matter more than others, since a test of a
rare path counts as much as one of the path that everyone takes.

Releases up to `v0.1.0-beta.1` know the table as `[[bench]]` alone. That name
still works, with a notice, but not beside `[[profile]]` in one file.

### Compare Lean and revm

`tarn test --fuzz 128` runs your examples first, then compares the status
and all output bytes of 128 calls against the original Lean definition.
Inputs use a fixed seed. Tarn cycles through ABI signatures, trying all-zero,
all-one and maximum words, empty, short and wrong-selector calls, then random
words and small first arguments. Allow at least eight cases per signature to
reach the random inputs. Without signatures it uses your test selectors and
argument counts. Some calls send value. A mismatch prints replayable calldata.
The report separates execution gas for returns and reverts.

For `bytes`, `uint256[]` and `bytes32[]`, Tarn generates ABI offsets,
lengths and padded tails. The first seven calls per dynamic signature use
lengths 0, 1, 31, 32, 33, 64 and 65. The next eight probe bad offsets,
an oversized length, missing or incorrect selectors and a truncated tail.
Allow at least 16 calls per dynamic signature to reach random lengths.
Without signatures only the head words can be inferred.

The Lean evaluator computes Ethereum Keccak-256 locally. When a source
call requests a precompile, the local oracle cannot supply its answer.
Tarn checks for halts and compares the fast runtime with a current build
in `.tarn/out/` when available. Keep explicit known-answer tests for these calls.
Bound user-controlled loops and allocations before executing them. A revm
halt fails the run.

## Choose a function attribute

Tarn has two public function attributes. Ordinary pure Lean helpers need
neither. Tarn checks their dependencies and inlines them automatically.

| Attribute | When to use it |
| --- | --- |
| `@[external]` | Expose a method through the Solidity dispatcher. Tarn infers its signature from the Lean types. |
| `@[internal]` | Keep a helper as a separate function that callers can share. |

## Infer a Solidity interface

To specify a wire signature explicitly, write
`@[external "add(uint256 a, uint256 b)(uint256 result)"]` above the Lean
definition. This also works for raw `Nat` parameters encoded as `uint256`
or `bytes32`. Use the corresponding typed parameters for addresses,
booleans and signed integers.

Omit `entry` in `Tarn.toml` and keep one `@[external]` declaration for
each method. Replace the starter source with the following.

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : Pure U256 := tarn_do
  let sum ← a + b
  return sum

@[external]
def less (a b : I128) : Pure Bool := tarn_do
  return decide (a < b)
```

By default the unqualified Lean names give the Solidity names. Tarn dispatches both
selectors in one runtime. A leading `[ChainCtx]` or legacy `[CallCtx]`
is supplied by the dispatcher and adds no ABI argument. Keep the two `add` tests
and append a signed case.

```toml
[[test]]
name = "minus one is less than zero"
fn = "less"
args = ["0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", 0]
returns = [1]
```

### Signed inputs and results

`I128` and `I256` are aliases for `IntN 128` and `IntN 256`. Use `IntN n`
for a Solidity `intN` width from 8 through 256 in multiples of eight. The
decoder checks sign extension. Minus one occupies 32 bytes of `ff` even
for `I128`. Setting only the low 128 bits to one would fail decoding.
Signed comparisons, division, remainder and arithmetic right shifts operate
on signed values. The `.val` projection exposes the unsigned, sign-extended
word. Checked arithmetic respects the declared width. For example, adding
one to 127 succeeds on `I128` and panics on `IntN 8`. Dividing the minimum
value by −1 or negating it with `let y ← Checked.Arithmetic.sub 0 x` in `tarn_do` also raises
`Panic(0x11)`. In `unchecked do`, signed results wrap to the lane width
and sign-extend back to 256 bits, so negating the minimum returns the
minimum. Outside checked syntax, unary minus on `IntN` requires the
`Tarn.Surface.Unchecked` scope.

The [StableSwap contract](../benchmarks/curve-stableswap/src/Main.lean)
uses signed indices and a signed exponential argument alongside unsigned
balances. Its upper bound on the unsigned index representation rejects
negative indices too.

### Choose an ABI type

| Lean | Solidity | Boundary to check |
| --- | --- | --- |
| `U256`, `Bytes32` | `uint256`, `bytes32` | Arithmetic and digests have distinct types |
| `Address`, `Bool` | `address`, `bool` | The decoder checks canonical values |
| `BytesSlice` | `bytes` | `off` is absolute and `len` counts bytes |
| `CallArray U256`, `CallArray Bytes32` | `uint256[]`, `bytes32[]` | `len` counts elements |
| `Unit`, `U256 × Bool` | No result, two results | A static record instead returns one tuple in field order |

An immutable `Array U256` or `Array Bytes32` input also exposes a dynamic
array. Direct size and index observations become calldata reads. See the
[nested calldata example](../tests/fixtures/nested-calldata/src/Main.lean)
and [Solidity tests](../tests/fixtures/nested-calldata/test/Proof.t.sol).
For `Fp p` inputs the decoder rejects values at least `p`. To reduce a full
word deliberately, accept `U256` and call `Fp.ofWord` on its value.

Tarn’s ABI decoder is stricter than `solc` for dynamic inputs. It rejects
unaligned offsets and unpadded `bytes` tails. Each dynamic offset must be
a multiple of 32 relative to its enclosing ABI base and point beyond the
head. The input must include the length word and enough trailing padding
to fill the last 32-byte word. For example, a five-byte payload needs
27 more bytes of padding.

### Read a calldata array

`CallArray.get` returns a checked `Pure β`, where `β` is the element
reader’s result type. Bind it directly in `tarn_do` with a zero-based
`Nat` index. If `i ≥ xs.len`, it reverts with Solidity `Panic(0x32)`,
even when more calldata follows the array.

```lean
import Tarn.Prelude
open Tarn.Surface

def readAt (xs : CallArray U256) (i : Nat) : Pure U256 := tarn_do
  let x ← xs.get i
  return x
```

`CallArray.getUnchecked` requires `[CallCtx]` and returns the raw reader
result without checking the index. Use it only when you have established
`i < xs.len`. A raw word read can return unrelated calldata or zero.

### Mix static and dynamic results

Methods returning fixed words can share a runtime with methods returning
calldata slices. A single `BytesSlice` or `CallArray U256` result can refer to the original
calldata. The encoder supplies the ABI offset, length and padding. For a
five-byte `bytes` result, the three words contain 32, 5 and the five
left-aligned bytes followed by 27 zero bytes. Keep
subranges inside the decoded input. See the [mixed results](../tests/fixtures/mixed-returns/src/Main.lean)
and [round-trip tests](../tools/bench/src/fixtures.rs) for supported shapes.

### Return a number of bytes

An entry without ABI methods can return a fixed number of bytes that need not
be a multiple of 32. Give it the type `Pure (RawReturn n)`, with a literal `n`,
and return the words that the bytes lie in, the first byte highest:

```lean
/-- A word and eight bytes. -/
def total : Pure (RawReturn 40) := tarn_do
  let sum ← Pure.loadWord 0
  let count ← Pure.loadWord 32
  return [sum, Tarn.wshl 192 count]
```

Name it as the `entry` in `Tarn.toml`. An `abbrev` for `RawReturn n` says the
same, and `RawReturn 0` returns no bytes for the list `[]`. The build refuses a
list that has not exactly the words for `n` bytes. The theorem states
`RawReturn.result n (Outcome.of (total ..))`: the first `n` bytes of the words,
and a revert as it is. The rest of the last word is not returned, whatever it
holds. A method with `@[external]` cannot return so, `returns` in a `[[test]]`
lists whole words only, and `Tarn.Spec` has no rule that lifts such a result.
See the [fixture](../tests/fixtures/raw-return/src/Main.lean).

## Write typed contracts

### Choose the least context a helper needs

A pure function can work entirely from its arguments. Add `[ChainCtx]`
when it needs a chain oracle for hashing or a precompile. This class has
one field, `chain`. It cannot supply the current calldata, size or value.
A pure calculation that can fail can return `May α`.

```lean
import Tarn.Prelude
open Tarn.Surface

def combine [ChainCtx] (x : U256) : Bytes32 := hashTwo (keccakWords [x]) 0

def combineHere (x : U256) : Pure Bytes32 := Pure.withChain (combine x)

def digest : Pure Bytes32 := tarn_do
  let x ← Pure.wordAt 4
  combineHere x
```

Move reads into `Pure α`, defined as `Call → May α`. Bind each read with
`←`. Use `Pure.calldataLength` for the byte count and `Pure.callValue` for
the amount sent. A raw word load pads missing bytes with zeros. The
dispatcher checks the head of a typed method for you. Diagnostic `E017`
points to a read or a `Pure` result used in the wrong context.

For packed inputs, `Pure.loadWord` reads a raw `Nat`. Use `Pure.keccakNat`
to hash a list of words and `Pure.keccakArray xs start count width` to
hash a range of fixed-width array elements. With a `width` of 32 any range
is proved, and one shown to end inside the array costs no clamp. A narrower
`width` compiles, but `tarn build` has no proof for it. If a calculation embeds
call-dependent helpers such as `CallArray.getUnchecked`, `Pure.withCall` supplies
their `[CallCtx]` inside the `Pure` block. This also supplies `[ChainCtx]`.
The intended progression is `Pure` → `View` → `Tx`.
`View` (storage reads) and `Tx` (state changes) belong to
[stateful projects](#stateful-projects). The rest of this guide is about stateless `Pure`.

### Choose a numeric type

| Type | Meaning |
| --- | --- |
| `U256`, `I128`, `I256` | Checked contract arithmetic. Overflow or underflow reverts with Solidity `Panic(0x11)`. Division or remainder by zero reverts with `Panic(0x12)`. |
| `Tarn.Surface.Word` | A wrapping unsigned 256-bit lane. Use it for modular algorithms, shifts and bit masks. Division and remainder by zero give zero. |
| `Nat` | Lean natural numbers. Subtraction saturates at zero. Runtime arithmetic needs a proof that the EVM operation agrees. |

With `open Tarn.Surface`, `Nat` retains its mathematical meaning. The
older `open Tarn.Surface.Pure` and `open scoped Tarn.Surface.Pure`
also opt into wrapping `Nat` lane operators. Use qualified names such
as `Pure.wordAt` to avoid opting in. The low-level `Tarn.Prelude`
dialect remains available for existing kernels.

### Checked arithmetic and failures

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def scale (a b c : U256) : Pure U256 := tarn_do
  require! c != 0, stringPayload "empty group"
  let product ← (a + b) * c
  return product

def difference (x y : U256) : May U256 := x - y

def next (x : U256) : Pure U256 := tarn_do
  unchecked do return x + 1
```

Use `checked!` for an arithmetic expression in `May` or `Pure`. It lifts
`+`, `-`, `*`, `/`, `%` and unary minus into binds and propagates the first
panic. Inside `tarn_do`, write `let z ← (a + b) * c`. A single
binary operator on typed inputs already returns `May`. The named helpers
`Checked.add`, `sub`, `mul`, `div` and `mod` also accept word-valued `Nat`
inputs. Use `unchecked do` locally or `open scoped Tarn.Surface.Unchecked`
for a whole kernel. Both opt into wrapping operators, including the EVM
zero result for a zero divisor. For example, `next U256.max` returns zero.

`require! cond, err` raises the byte list `err` if the condition fails.
`require! cond` uses empty data. Use `revert! err` to fail unconditionally.
`stringPayload` encodes Solidity `Error(string)` with a UTF-8 length and
padding. `evmPanic! code` emits `Panic(uint256)`.

### Write a forward block

Use `tarn_do` for imperative `Pure` functions. It checks arithmetic on
typed words bound with `←`, including operations inside loops.

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def mulDiv (x y den : U256) : Pure U256 := tarn_do
  let q ← (x * y) / den
  return q
```

On the right of `←`, checked instances sequence arithmetic operations on
`U256` and `IntN` in evaluation order. In `mulDiv`, multiplication overflow
takes precedence over division by zero. Keep both operands of `&&` and `||`
pure. Use an explicit `if` statement to guard an action or checked operation. `Nat` keeps
Lean's natural-number arithmetic even with `Tarn.Surface.Pure` open.
Compilation still requires bounds for operations that could exceed a word.
Inside `unchecked do`, use pure bindings such as `let z := a + b` or
`let z := -a` for wrapping arithmetic. Reserve `←` for actions, which
still propagate reverts. For checked negation use
`let z ← Checked.Arithmetic.sub 0 a`.

For `let y ← if cond then f x else g x`, only the selected action runs.
Its revert propagates even with `let _ ← …`. The `| revert!` fallback is
supported on `let some y ← …` and rejected on tuple and constructor patterns.

Use `let mut`, `for i in [0:n] do`, `if`, `require!` and `break` to express
control flow. Put `return` in tail position outside loops. The elaborator
rejects `while`, `try`, assignment to immutable bindings and aliases of
memory arrays. Allocate with `Array.replicate`, read with `let x ← a[i]` and update
with `a[i] := x`. Both indexing operations check the bound. See the
[array example](../tests/array/forward/src/Main.lean) and
[Curve solvers](../benchmarks/curve-stableswap/src/Main.lean).

Write arithmetic helpers as ordinary Lean definitions. If a helper calls
an unsupported operation such as `List.foldl`, `tarn_do` reports the call
chain leading to it. Use `tarn audit --expanded` to see the elaborated
Lean definitions.

### Prove a property of a contract

In a separate proof file, import the contract and `Tarn.Spec`, open
`Tarn.Spec Std.WP` and enable `set_option experimental.vcgen true` on
Lean 4.36. Each claim applies to calls satisfying `P cd`.

* `OnSuccess P x Q` proves `Q result cd` on success. Even a function that
  always reverts satisfies this partial correctness claim.
* `Succeeds P x Q` requires a return satisfying `Q result cd`, like the
  standard triple `⦃P⦄ x ⦃Q⦄`. Use `h.onSuccess` to recover the partial
  claim from a proof `h`.
* `Refines P x spec` requires successful results to equal `spec cd`.
  `RefinesTotal P x spec` also rules out reverts.
* `RevertsWhen P x` requires a revert. Supply a predicate such as
  `(· = [42])` as the last argument to check the payload.

For a loop, run `plain_kernel f` once and rewrite with `rw [f.stdCore]`.
Supply `vcgen invariants` with a predicate over the index,
loop state and call. A `break` continues directly into the code after
the loop. On success, [`newton_spec`](../formal/Test/NewtonSpecTest.lean)
proves the exact final integer step
`y = (prev² + coeff) / (2 * prev + linear - d)`, the no-overflow bounds,
a positive denominator and the stopping condition `|y - prev| ≤ 1`.
The proof allows reverts and makes no claim of global convergence to a
real-valued root.

`Tarn.Spec`’s `OnSuccess.returns` and `Succeeds.runs` take a theorem of
the form `Computes code fun cd => Outcome.of (entry cd)`: for every
`cd : TxCall` and `own : Own`, the code runs to that outcome and leaves the
account as it was. For satellite-pinned
theorems, first supply the required code assumptions. For an entry that
returns a slice or two tails, use `returns_slice`, `runs_slice`,
`returns_pair` and `runs_pair`. There `Q` speaks of the words that describe
the result, and `DynamicReturn.encode` of the words returned.

Given `h : OnSuccess P contract.entry Q` and the generated bytecode
theorem, `h.returns Verified.bytecode cd own hp res t run` proves
`Q res cd.toCall` from `hp : P cd.toCall` and
`run : Tarn.EVM.Runs cd own Verified.code (.pure res t)`.
The same lemma applies to `Refines`.

With `h : Succeeds P contract.entry Q`, use
`h.runs Verified.bytecode cd own hp` to obtain
`∃ res, Tarn.EVM.Runs cd own Verified.code (.pure res own) ∧ Q res cd.toCall`.
[The echo example](../formal/Test/SpecTest.lean) uses `Succeeds.runs` for
`RefinesTotal`, so the result equals `spec cd`. For `RevertsWhen`, the
corresponding `.runs` gives a reverting execution and its payload predicate.

`Verified.bytecode` uses only `[propext, Quot.sound]`. The optional
`Tarn.Spec` proofs, including lifted theorems, inherit `Classical.choice`
from the `Std.WP` instance for `ReaderT`. Generated bytecode proofs do
not import `Tarn.Spec` or `Tarn.CoreSpec`.

### How imperative code compiles

Use `tarn_do` for imperative `Pure` functions. Lean elaborates branches,
assignments and loops with standard `do`. The reader proves that the
result equals its normalization into `Tarn.Core` operations.
The reader builds an array program (`Ap`) and proves its interpreter
equation against the original function. No compiler option is needed.
A straight-line `do` can still sequence reads and return a value. For
a range loop in an entry point or helper, use `tarn_do`.

An `@[internal]` helper may return an array or multiple words. Use
`let a ← build n` for a `Pure` result and `let (x, y) := pair n` for a pure
pair. Mutable tuples and records can cross branches and loop boundaries.
A `break` skips the remaining statements in the innermost loop.
Allocate a `buffer!` workspace with `let mut a := Scratch.zeros`. A
`table!` read such as `let v ← Tarn.Core.tableGet roots i` uses `roots_lt` to bound the
value on success and still checks the index.

Use `Tarn.Core.hashData off len` for calldata bytes and
`Tarn.Core.hashArray a start count width` for the low `width` bytes of
each array word. `hashPrefix` prepends a word to a calldata slice.
For precompiles, `preData` takes a calldata range, `preArray` takes a
range of full words and `prePrefix` takes a byte count from the start
of an array. Lane zero uses the single-word interface. Lanes 1 through 8
select a word of the returned bytes. Handle failure with
`let some d ← Tarn.Core.preData .sha256 off len 0 | revert! Missing`.
See the [compiled examples](../formal/Test/ForwardTest.lean).

### Take several turns of a loop at a time

A turn of a `for` pays about 24 gas for its test, its jump and its counter. A
loop of a written count is unrolled by the optimizer where that saves gas. For a count
that the call gives, ask for it at the top of `src/Main.lean`:

```lean
set_option tarn.unroll 4
```

The number is a power of two and the default is 1, a turn at a time. Each such
loop of the project then runs its groups first and then the turns that remain. The
source stays as it is, and so does the theorem: the reader proves that the groups are
the loop, for every count.

It is worth it for loops that run often enough. Of the
[fixture](../tests/fixtures/unrolled-loop/), `power(x, n, m)` with one factor
to a turn, in execution gas:

| Turns | A turn at a time | Four at a time |
| ---: | ---: | ---: |
| 0 | 151 | 219 |
| 3 | 316 | 384 |
| 4 | 371 | 333 |
| 8 | 591 | 447 |
| 16 | 1,031 | 675 |
| 128 | 7,191 | 3,867 |

A short run costs more, since it pays for the groups it does not have, and the
runtime grows by the copies of the body. Measure with `tarn test --profile` at the
counts that your callers send. These loops stay as they are:

- one with a `break`, or with another loop inside. The inner loop is taken;
- one whose turn reads the index and whose count is not seen to be a word. The
  length of a `CallArray`, an argument of the method and a mask such as
  `Tarn.wand n 255` are. A number that `Pure.loadWord` gave is not until you
  mask it;
- a `foldl` or another loop outside `Pure`.

If no loop of a `Pure` contract can be taken, the build says so. A turn that may
revert is taken too, but the proof does not follow every such loop: where it does
not, `tarn build` ends with `a loop whose turn requires` and gives no artifact.

### Check array indices

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def readAt (xs : Array U256) (i : U256) : Pure U256 :=
  Checked.get xs i.val

def fill (seed : Nat) : Pure Nat := tarn_do
  let mut xs := Array.replicate 8 seed
  for i in [0:xs.size] do
    let x ← xs[i]
    xs[i] := Tarn.wadd x i
  return ← xs[3]
```

Use `Checked.get xs i` and `Checked.set xs i x` in `Pure` or `May`. Both
check `i < xs.size` and revert with `Panic(0x32)` on failure. Keep the
updated array returned by `set`. ABI array arguments are immutable.
The compiler can erase the checks in a loop over `[0:xs.size]` when the
loop preserves the size. In a `Pure` block, `tarn_do` checks `let x ← xs[i]` and
`xs[i] := x`. It rejects `xs[i]!` and implicit reads such as `let x := xs[i]`. Only use `unchecked do` when you have an
independent bound.

The [sum example](../examples/highlevel/src/Main.lean) deliberately wraps
in a `CallArray` fold. For a dynamic `uint256[]` containing 2, 3 and 5,
the test arguments are `[32, 3, 2, 3, 5]`. The first word is the byte
offset and the second is the length.

### Hash calldata

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def commitment (owner : Address) (data : BytesSlice) : Pure Bytes32 := tarn_do
  require! data.len >= 18
  let tag ← data.readBytes18 0
  keccak (owner, tag)
```

This hashes 20 address bytes followed by 18 payload bytes. Slice offsets
are relative to the slice. Loads can reach beyond the slice and calldata
reads past the end yield zeros. Check lengths before reading. A `U256` or
`Bytes32` contributes 32 bytes and `BytesN n` takes the leading `n` bytes.
Fixed arrays of up to 64 parts pack in index order.

## Parse packed calldata

Use the same `@[external]` attribute with a single packed structure and a
`Pure` result. Omit `entry` from the manifest.

```lean
import Tarn.Prelude
open Tarn.Surface

packedLayout! Packet [a : u16, b : u8] exact

@[external] def verify (p : Packet) : Pure Bool := pure (p.a == p.b)
```

The selector is the first four bytes of Keccak-256 of `verify(bytes)`.
The payload follows immediately. For example, `0x8e760afe000101` returns
true. The dispatcher checks the selector and zero call value. The parser
checks the combined length once. Here `exact` requires seven bytes total.

**Wire format matters.** The `bytes` signature identifies the selector.
An ABI encoder would insert an offset, length and padding. Send raw bytes
instead and test complete packets with `calldata_file`. Use the default
layout start or `from 4` for this interface. Standalone `Packet.parse`
and `Packet.read` still start at the declared offset, zero by default.
For protocols with a different header, name a raw `Pure` entry in
`Tarn.toml` and enforce its own value, selector and size rules.

### Walk a packet with Cursor

```lean
import Tarn.Prelude
open Tarn.Surface Tarn.Surface.Pure

def packet : Pure (List Nat) := tarn_do
  let (count, pos) ← Cursor.u16 0
  let (slice, pos) ← Cursor.takeBytes pos count 1024
  let (off, len) := slice
  require! (← Pure.calldataLength) == pos
  return [off, len]
```

The cursor is an absolute byte position. This packet has a two-byte
big-endian count followed by exactly that many bytes. Truncation, an
excessive count and trailing data all revert. Start at `Cursor.afterSelector`
only after checking a four-byte selector. `Cursor.u8`, `u16`, `u32`, `u64`,
`u128` and `u256` return the value and the next position. `Cursor.remaining`
checks the position and returns the bytes left. `Cursor.skip pos n` advances
by `n` bytes. For `Cursor.takeWords pos count limit`, both the count and
limit are in 32-byte words. The returned offset and next position stay in bytes.

### Describe repeating groups

```lean
import Tarn.Prelude
open Tarn.Surface Tarn.Surface.Pure

packedLayout! Header [n : u8, group keys : 2 * 4, group rows : n max 3 * 16,
  tag : le32, tail : be32] exact

def firstRow : Pure (List Nat) := Header.parse fun h => tarn_do
  require! h.n > 0
  return [← le32 (h.keys 1), ← le128 (h.rows 0), h.tag, h.tail]
```

`Header.parse` checks the layout. There are two four-byte keys and at most
three 16-byte rows. `exact` rejects trailing data. The count must come from
an earlier scalar. Group accessors compute absolute offsets. Check each
index against its group count before use. Here `h.keys 1` is byte 5 and
`h.rows 0` is byte 9. One row makes the whole packet 33 bytes.

For an already loaded value, `ByteSwap.reverse32`, `reverse64`, `reverse128`
and `reverse256` reverse the bytes in the low bits of the named width.
`le32`, `le64`, `le128` and `be32` load at absolute calldata positions with
zero padding. Use a layout or a cursor to establish the span first.

## Name scratch space and generate tables

```lean
import Tarn.Prelude
open Tarn.Surface

buffer! State [valid : 1, point : 4, cache : 128]

def mark : Array Nat := State.set State.zeros State.valid 1

table! twiddles : Array Nat :=
  (Array.range 256).map fun i => (11^24 % 12289)^i % 12289
```

`buffer!` assigns word offsets in one flat array. `State.size` is 133 and
`State.point 3` is slot 4. `State.get mark State.valid` returns 1. Pin a field
with `cache : 128 @ 8` when a protocol requires an offset. Tarn rejects
overlaps and zero widths. The caller must still keep indices within each
field, even when a larger index fits the whole array.

`table!` evaluates a closed array expression at elaboration time. Entries
must fit in 256 bits and the array must have fewer than 2³² entries.
For a table named `twiddles`, Lean’s kernel checks the generated theorem
`twiddles_eq` equating the literal array to the original expression.
It also checks `twiddles_lt`, which proves `twiddles[i]! < bound` for every
`i < twiddles.size`. The bound is one plus the largest entry, or zero for
an empty table.
The [ROM example](../examples/rom/src/Main.lean) uses these powers of
11²⁴ modulo 12289 and checks each index before lookup. The exponentiations
do not run on chain.

## Call an Osaka precompile

```lean
import Tarn.Precompiles
open Tarn.Surface

@[external]
def power [ChainCtx] (a b m : U256) : May U256 :=
  modexp a b m
```

The context supplies the chain oracle. Helpers that consume calldata
slices still need access to the call. Use known
answers on the target chain and check these assumptions when reviewing calls.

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
  `Lang.lean` imposes no `RETURNDATASIZE` constraint. Tarn right-pads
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

## Share helpers across call sites

Set `frames = "auto"` under `[build]` in `Tarn.toml` to discover reusable
and larger helpers reachable from the entry, including imported helpers.
You can also list qualified Lean names explicitly.

```toml
[build]
frames = ["Sphincs.wots", "Sphincs.forest"]
```

This has the same effect as marking each helper with `@[internal]`.
The optimizer may still expand a frame at some of its calls where that is
cheaper. These trials take longer the more frames there are. To keep every frame,
run `tarn build --fast`, which tries none, and then `tarn build --proof-only`,
which proves those bytes. An explicit list replaces discovery.
Use `frames = []` to rely on source annotations alone.

With `frames = "auto"`, or when `frames` is omitted, `tarn build` also tries the
discovered helpers without those whose call overhead exceeds the code-size
savings. It accepts them only with a valid proof and only when no case regresses
in gas, and skips methods with no test or profile case. Any explicit list
(including `frames = []`) disables automatic frame discovery. `--no-verify` and
`--fast` skip these trials, so when discovered frames win, their output can
differ from `tarn build`.

## Profile gas and code size

Run `tarn build` followed by `tarn test --profile`. The profiler executes
`.tarn/out/<name>.hex` against the selected workload in revm and checks each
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

The last rows give each linked frame, for a bundle in Main and in every
satellite:

```text
tableSums · squareSum · 1 entries · 329 exclusive gas · 687 inclusive gas · guards 0 bounds, 0 overflow, 0 check (0 run)
sat_0 · cubeAt · 4 entries · 414 exclusive gas · 414 inclusive gas · guards 0 bounds, 0 overflow, 0 check (0 run)
```

**Exclusive** gas is what the frame's own instructions cost, a STATICCALL's
overhead among them, and adds up to the gas of the call. **Inclusive** gas
adds what the frame called, so these rows overlap. The guards are the tests in
the frame's code by what they revert with: `Panic(0x32)`, `Panic(0x11)` or
`Panic(0x12)`, and any other revert. A masked array access, which the profiler
lists above, counts as a bounds guard and never as one that ran. An inlined
helper is part of the frame that it was inlined into.

`tarn test --profile --disasm` adds the instructions of each frame that ran, with
the runs and gas of each. With a name after it, as in `--disasm squareSum`, it
shows one frame.

## Review what the compiler sees

Run `tarn audit --summary` after changing a handler, an imported helper or a
macro. Compare the printed ABI with the interface your callers use.
Read the expanded entry and its dependencies, including generated guards
and return encoders. Check the reported axioms.

For a theorem, `tarn audit --claim Main.scan_correct` lists every
definition and instance that its statement reaches, with the lines of each
module, and warns of each one outside the pinned library. Put the module
first: `Main`, a module under `src/`, or `Statements` for
`Statements.Verified.bytecode` after `tarn build`. The command exits with
an error if the proof rests on an axiom other than `propext`, `Quot.sound`
and `Classical.choice`. `--strict-axioms`, which claims in `Verified` always
have, refuses `Classical.choice` too, and also an edited pinned module among
the imports, a definition of Tarn in the statement that no pin covers and a
toolchain other than the library's. `lean-toolchain` has to name the pinned
Lean for every claim. It replays no proof, which a plain
`tarn audit` does for the theorems listed in `Tarn.toml`.

Name several theorems in one command, as in
`tarn audit --claim Spec.f --claim Spec.g --strict-axioms`. Each has a report of
its own and is judged by itself, and one that fails makes the command fail. In a
stateful project that saves time: a Spec that imports Statements has the proofs
of the bytecode compiled again by every command, since the objects of an earlier
one could be from anybody. The claims of one command do it once.

The report starts with what you grant when you use the theorem:

| Row | What it says |
| --- | --- |
| `for every`, `premise` | What stands before the last arrow of the statement. One inside a definition is not opened |
| `concludes` | The constant at the head of what is left. A definition such as `Tarn.Spec.OnSuccess` is marked as one and not opened: it may have premises of its own |
| `code` | The code that a premise gives an account, such as a ROM, a satellite or the runtime with its immutables. Bytes written in the statement come with their SHA-256, to compare with the deployed ones |
| `machine` | Whether the statement reaches `Tarn.EVM.Runs`, a run of bytecode in the model, or `Tarn.EVM.RunsBundle`, that of a router and its facets. It says no more than that: read how the statement uses it |
| `fork` | The fork of EthLib that a theorem of the bridge is at. One that only a definition under it names, such as the fork from which a rule holds, says so |
| `price fork` | The price of a deployed byte that ranked the layouts. No theorem depends on it, and it is not the fork of the bridge |
| `axioms` | All that the proof rests on, judged at the end of the report |

All rows but `price fork` are read from the compiled theorem.

The **Safety notes (unchecked & wrapping)** section points to source
locations for `unchecked do`, wrapping `Word` uses, wrapping operators and
unchecked reads.
For each read, find the guard that covers its whole span. For each wrapping
operation, establish a bound or confirm the protocol requires modular
arithmetic. Test the boundary on both sides. The list helps direct review.
An empty list does not establish safety, and a successful proof preserves
the behavior of the expanded program, including mistakes in that program.

## Choose and verify a runtime

During development, `tarn build --fast` uses a small search and retries
with more stack moves if needed. Run `tarn build` again before release.
It compares the fast and baseline layouts with several optimization passes.
With tests, Tarn profiles the first passing structured layout. It counts
calls to shared functions and measures gas in completed loop iterations.
It uses the remaining runtime space to try inlining frequently called
helpers, including helpers that return several words. Both the original
and expanded forms compete. When multiple loops include a state of at
least five slots, Tarn keeps the initial source order and narrows the
search. Up to three hot inner loops get extra work to avoid copying
values at their last use. With no tests, nesting depth guides that choice.
Set `TARN_BUILD_TRACE=1` to see profile counts, the proposed inline plan
and the size, price and elapsed time of each passing candidate.

The trial summary counts attempted and accepted optimization stages,
expected skips and internal compiler errors. An accepted trial can still
lose on price. A limit on counted work, of the layout search or of Lean,
is an expected skip: every machine reaches it at the same place. So is a
trial that takes more memory than `--trial-memory` allows, but that is no
answer to keep: the next build tries it again. A trial
that was stopped externally, such as an out-of-memory kill by the OS or a full
disk, is reported as `not finished`. After a trial of either kind, the build
keeps the best remaining candidate and reports that the search was incomplete.

Use `tarn build --strict-trials` or set `TARN_STRICT_TRIALS=1` to fail
on a trial that is `not finished` and on internal errors such as a rejected
proof, even if another plan works. A strict build goes on after an expected
skip, one over `--trial-memory` included.

A stateful project tries fewer codes: one with another order of its methods,
one with a region and, for size, one for gas. Tarn takes the next where the
optimizer has no layout or the checker does not follow the code, and the trace
says so. An internal error or a stopped process ends the build, strict or not.
A strict build ends as well where the checker does not follow the code.

A wrong answer always fails the build, strict or not, and so does a layout
that breaks a rule Tarn checks after each layout. When a runtime
differs from a `[[test]]` or `[[profile]]`, Tarn asks Lean what the source
gives on that input. If `Tarn.toml` contradicts the source, the build ends
in a workload error that names the field. If the runtime contradicts the
source, it ends in a miscompile, even if another layout passes. Two layouts
that answer differently are a miscompile too. This covers a profile that
declares no result and an input on which the source calls a precompile,
where Lean gives no answer, or takes longer than a minute. A call that runs
out of gas only rules out its layout, also where a bug of the compiler made
it loop: revm cannot tell that from an input that needs too much gas.

Lean is asked at the first difference and not before. A runtime that gives
what `Tarn.toml` declares, or a profile without a declared result whose
layouts all agree, is not compared with Lean here. The proof at the end of
`tarn build` compares the selected runtime with the source.

After a miscompile or an internal error the trial stays in
`.tarn/failed/<digest>/`: `graph`, `flags` and `error`, the `calldata.hex`
it failed on, and each file the layout wrote (`code.ir`, `code.facts`,
`code.plan` and `code.hex`, and `cut.*.hex` for a split). `--keep-failed` or
`TARN_KEEP_FAILED=1` keeps refused trials as well. A build keeps eight at
most, and a miscompile in any case. Its last line names them. Delete the
directory when you no longer need it, since no command does.

### Error classes

An error that Tarn can classify starts with its class:

| Class | Meaning | Codes |
| --- | --- | --- |
| usage | The command line. The only class with exit code 2, and it prints no label | |
| config | `Tarn.toml`, the toolchain or the library | `E012`, `E013`, `E015`, `E018` |
| source | The Lean source, or a limit it exceeds | `E001` to `E011`, `E014`, `E017`, `E019` |
| workload | A test or profile that contradicts the source or needs too much gas | |
| miscompile | A runtime that contradicts the source | |
| internal | A trial or proof that failed where it should not | `E016` |

Where the reader refuses a stateless source, the error names the statement
and the calls that lead to it:

```text
tarn: source error · [E001] src/Main.lean:7:2 in inner: the reader cannot compile Nat.pow on runtime values. Use wexp for wrapping exponentiation
  called at src/Main.lean:13:2 in outer
  called at src/Main.lean:23:4 in f
  Hint: `^` of two Nat has no bound. Write `Tarn.wexp a b` on words, which wraps.
  src/Main.lean:7:2 | let d := c.val ^ b.val
```

Tarn finds it by reading the function again, cut after one statement or
another, until it has the shortest that is refused for the same reason. That
takes a second or two, and a source that is accepted does not pay for it. A
value that nothing reads yet can be named at its first use. After 30 seconds
the search stops, and the error names the function alone.

`Tarn.toml` is checked before the first trial: the values of each test and
profile, their files, the methods they name and `build.frames`.

`make lean` also builds `formal/.lake/build/bin/tarn-gen-worker`. Tarn
uses the executable when present. Set `TARN_GEN_WORKER=1` to require it
and build it on demand, or `TARN_GEN_WORKER=0` to run the generator with
`lake env lean`. The reader exports the kernel as data once per source
placement. Each native process handles one request at a time and keeps
the last decoded kernel. Proof files still go through Lean verification.

The pool starts processes on demand, up to the smallest of `--opt-jobs`,
`-j` and two. Tarn retries a broken connection once and retires a worker
after a request if its resident memory exceeds `TARN_GEN_WORKER_RSS_MB`
(default 1536 MiB). This bounds retained memory between requests. Set
`TARN_BUILD_TRACE=1` to see worker PIDs, elapsed time and RSS. Changes to
the worker binary or the Lean library invalidate cached trials.

### What a rebuild repeats

`tarn build` keeps two kinds of results in `.tarn/cache`.

- With the same sources, `Tarn.toml`, compiler and library, and an intact
  `.tarn/out`, nothing runs (`cache hit`).
- With other sources that export the same graph, frames and ABI, the export
  runs and the trials, their measurements and the proof trials do not
  (`same graph, search reused`). A comment, a blank line, a lemma and a
  field of `Tarn.toml` that names a theorem are such edits. The spans in
  `.tarn/out` are written again, so that reports name the lines of now.

A search is kept only if each trial has its answer: a layout or proof, a
refusal, or the end of its budget. After one with an internal error or a
trial that did not finish, the next build searches again. It takes what the
others made from the cache, so only the missing trials run.

Where the cheapest layout had no proof, the cache keeps it for `--no-verify` and
the one that was taken for `tarn build`, which does not try the refused ones again.

After an edit outside comments, Tarn also repeats every export that the
search had read beside the plain one, for inlining and for the library's
equations. If one of them differs, the search runs in full. The output is
the one a build with `--no-cache` gives.

The build then takes over the proof text as well if the edit was of
comments and blank lines. Lean checks it again whenever the compiled export
changed, which it does when a declaration moves to another line. `tarn
audit` replays every module as before. Tarn itself keeps no result of a
check. Lake does: `tarn build` does not check a proof module again that
Lake finds up to date, and only `tarn audit` does.

### The library store

For a project with `tarn_git`, the library lives in `~/.cache/tarn/lib`, or
in `$XDG_CACHE_HOME/tarn/lib`. An entry is named by the digest of its
sources, built once under a file lock and then read-only. It takes some 420
MB, and more with the native proof generator that `TARN_GEN_WORKER=1` adds.
Each command hashes the sources against that name, and the compiled files
against a list made after the build. It stops at any difference and prints
how to remove the entry. Nothing is repaired or deleted by itself. Entries
of older revisions stay. Remove one of them, or the whole store, with

```bash
chmod -R u+w <store> && rm -r <store>
```

`TARN_STORE=<absolute path>` puts the store elsewhere. `TARN_STORE=0` has
Lake clone and build the library in `.tarn/.lake` of each project. That
directory is not used with the store, and you can delete an old one.

The check finds damage and edits. It cannot find a process of your own user
that replaces a compiled file and its line in the list, so keep the store
away from builds you do not trust. `tarn audit` still compares the sources
to its pins and replays the compiled files of the store in a fresh kernel.
It does not compile them again. For an audit that starts from the sources,
let `TARN_STORE` name an empty directory, or run with `TARN_STORE=0` in a
checkout without `.tarn`. Remove `.tarn` in any case where others built it: the
audit of a stateless project takes the objects there that Lake finds up to date.

Stateful projects declare the library in their own `formal/lakefile.toml`
and do not use the store. An entry has only those modules under `Tarn/Tx`
that others import, so a stateless project that imports another one needs
`TARN_STORE=0`.

In GitHub Actions, keep the store between runs. A new `tarn_rev` gets a new
cache:

```yaml
- uses: actions/cache@v4
  with:
    path: ~/.cache/tarn/lib
    key: tarn-lib-${{ runner.os }}-${{ runner.arch }}-${{ hashFiles('**/Tarn.toml') }}
```

Whoever can write that cache can replace the library and its list, so leave
it out of a job whose audit you rely on.

To compare proof generation, run `TARN_GEN_WORKER=1 tarn build` in
`benchmarks/curve-stableswap`, `benchmarks/nitro-p384/test/layout`,
`benchmarks/nitro-p384/hinted` and `tests/fixtures/control-arrays/bundle`.
From the repository root run
`cargo test --release --bin tarn worker::tests -- --ignored --nocapture --test-threads=1`.
The comparison checks all files produced by each bundle trial and reports
median latency over five runs per generator after one warmup each.

`make stress` runs six reproducible contracts with the native generator.
Use `make stress SEEDS=5` to reproduce one case, `SEEDS=2,5,9` for a list
or `SEEDS=0..11` for all twelve branch and loop combinations (inclusive).
Each case runs a strict build and verifies both the winning layout and
a second layout with explicit optimizer flags. Nested loops and expanded
reverting branches use split proofs. Seed 0 also compares the winning
proof byte for byte with `#eval`.
The Cargo target is `cargo test --release --test stress -- --ignored --nocapture`
and accepts the same values through `TARN_STRESS_SEEDS`.

For projects without explicit frames, the optimizer can also share a
repeated arithmetic helper defined in `src/Main.lean`. For split array
projects it can inline a leaf in one caller while keeping it shared
elsewhere. `tarn test --profile` reports gas by linked frame, including
dispatch and call stubs. `tarn build --fast` leaves these alternatives out.

Single-contract candidates must be nonempty and fit the EIP-170 limit of
24,576 bytes. If none fits, Tarn tries [partitioning](#build-and-deploy-a-bundle),
and [a flag for development](#measure-code-over-the-size-limit) keeps the code in
one piece. When `Tarn.toml` contains tests, Tarn runs each eligible candidate
in revm. A wrong result, unexpected revert or halt disqualifies that
candidate. Single-runtime competition minimizes weighted execution gas,
breaking ties by runtime length. Explicit `[[profile]]` cases determine the
workload. Otherwise Tarn uses tests expecting success, or all tests if
every case expects a revert. `tarn test --profile` reports the measured workload. Fast builds skip this competition.

Without a workload, the ranking uses
`200 × runtime bytes + optimizer_runs × estimated execution gas`, with
eight trips per structured loop. Cascade must strictly improve this cost.
The summary shows the model for one turn per loop. The default is 200
runs. `tarn build --runs 1000` changes the layout search for one build.
With no tests, `--runs 0` ranks by size alone. Builds with tests still
rank the resulting layouts by measured gas. Multiple precompile calls
use a narrower search to limit memory use.

A build searches for a layout in two ways and takes the cheapest by measured
gas, whichever way found it. The full search is wide. The bounded one fixes the
initial loop order, limits permutation searches at wide joins and spills deep
operands. It can find a layout where the full one fails, or a cheaper one. With
`--fast` it runs only if the full search has no layout.

A layout that takes far more work than the first is ended and named in the
output. The limit counts work and not time, so every machine builds the same
bytes. After three in a row the build leaves the rest of that search out.

After changing the source, run `tarn test`, then `tarn build`. Once the
layout is selected, the build checks its bytes against the source. If the
proof of that layout is refused, the build says why and tries the next one, so
`.tarn/out/` has the cheapest layout **with a proof**. It then says
`Not the cheapest layout` with the gas and the bytes of both. If none has one,
the build fails with the first refusal and leaves no output.
`--no-verify` stops before the proof, and `--fast` also skips the layout
search. Both take the cheapest layout, which may have no proof, and write
`.tarn/out/<name>.unverified` beside it.
`tarn build --proof-only` starts there: it checks the **existing** output
against the current source, and compiles only if the hex file is missing. It
never takes another layout: where it refuses the bytes of `--no-verify`, run
`tarn build`. It also keeps the frames and the inlining of that build, so an
edit of `frames` in `Tarn.toml` counts from the next `tarn build` on. Tarn
selects the straight-line witness, structured plan or array lowering proof and runs
Lake on `.tarn/Statements.lean`. The theorem `Verified.bytecode` states
`Tarn.EVM.Runs` for every call and every state of the account. For the
starter it proves `∀ cd own, Tarn.EVM.Runs cd own Verified.code
(Tarn.EVM.ended own (Tarn.Outcome.of (add.entry cd.toCall)))`,
including dispatch and decoding. `Verified.stock` before it is what the
checker proves on its own machine, a step of the proof.
`Verified.copies` checks that the code copies no code but that of its pinned
accounts. `tarn build` looks for this first and reports `E018` when bytes of
an inline table look like such a copy: move
the table to a ROM. Lean checks the exact axiom list
`[propext, Quot.sound]` and rejects two altered runtimes against the
instruction table. The printed SHA-256 hashes the decoded runtime bytes.

If the build reports `Selected cascade`, keep the generated rewrite witness
with the other proof inputs. The proof step handles it.
Tarn splits scalar and array proofs at 24 plan segments or 4,096 runtime
bytes. To split sooner, set
`proof_split_segments = 8` above the first `[[test]]` in `Tarn.toml`.
The generator splits at declaration boundaries. The final theorem, axiom
check and tamper checks stay the same.

The theorem proves functional equivalence under a gasless EVM model.
`Machine.lean` omits gas accounting to keep the semantic core small. The model
takes hashes and precompiles from the chain. A gasless `STATICCALL` sets
status 1 when a precompile or satellite returns successfully. A failed
precompile or reverting satellite sets status 0. Generated code enforces
**status 0 ⇒ REVERT** by default. Use `Precompiles.tryWord` only when
handling a failed precompile is safe even if the caller supplies too little
gas. Check gas sufficiency, physical memory bounds and the intended
business rules separately.

For `@[external]`, inspect the generated entry and the handlers
it calls. Compare selectors, decoding checks and return encoding with the
intended ABI. The [two layers of the specification](../CLAUDE.md#trust-boundary)
include the core semantics and the surface definitions used by the entry.
The macros and elaborators in [Forward.lean](../formal/Tarn/Surface/Forward.lean)
and [StdDo.lean](../formal/Tarn/Surface/StdDo.lean) sit outside the Core Semantic TCB. Review their output with
`tarn audit --expanded` or prove properties of the entry with `Tarn.Spec`.
The audit pins the Core Semantic TCB files and `Check.lean`. Review
the surface library revision separately.

### Measure code over the size limit

A contract under development can pass 24,576 bytes before it is optimized.
`tarn build --allow-oversize` and `tarn test --allow-oversize` take such a runtime,
so that you can run its tests and measure its gas:

```sh
tarn test --allow-oversize
tarn build --no-verify --allow-oversize
tarn test --profile --allow-oversize
```

A layout that fits the limit is still preferred, and so is a bundle. Set
`split = "never"` under `[build]` to measure one contract where Tarn would split
it. A jump in the code has 16 bits, so 65,536 bytes stay the limit. Without
`--no-verify` the proof is checked as for any other runtime.

This is for development alone. No chain deploys such code, so the build writes
the ABI and the interface, and no creation code or deployment library. `tarn audit`
and `tarn deploy` have no such flag, and they refuse the bytes. The flag is no key
of `Tarn.toml` and no environment variable.

### Large contracts and memory

A Lean process takes up to about 4 GB while it checks a large proof. Tarn runs
one job for every 8 GiB of RAM, and gives Lean two threads:

| Setting | Default |
| --- | --- |
| `-j N` or `CHECK_JOBS` | RAM / 8 GiB, from 1 to 8 and at most the CPUs. 2 where the RAM is unknown |
| `LEAN_NUM_THREADS` | 2, or 1 with one CPU |
| `--trial-memory MB` or `TARN_TRIAL_MEMORY_MB` | 3500, for each process of a trial with frames expanded or shared, or with a set of frames that the manifest did not ask for |

A trial over its limit is lost and the build goes on without it, which can cost
gas. The log then says `a process takes over 3500 MB with these frames`, and each
build tries again until none is lost, which takes its time each time. A higher limit
ends that. So does a list in `frames` if the lost trial is of another set of frames,
since no other set is tried then. On a machine with 32 or 64 GB, raise the limit to
keep such a trial, and `-j` to prove more at once:

```bash
tarn build --trial-memory 10000 -j 4
```

The option comes before the variable. The limit is for each process and not for the
build, and it is no key of `Tarn.toml`: it belongs to the machine. It does not bound
the proof of the frames that the manifest asks for.

If a build swaps, run `LEAN_NUM_THREADS=1 tarn build -j 1`. `--opt-jobs N` bounds
the layout searches, which take the CPUs up to eight. A stateful project has no
`-j` and no `--trial-memory`, and `LEAN_NUM_THREADS` bounds its proofs. The proof of
a stateful contract of 8 KB or more goes over several modules by itself, so that no
Lean process keeps all of it: `tarn build` writes them as `formal/Witness/`, and
`formal/Statements.lean` stays as it is. A contract that is split into a router and
facets is divided by those instead and has no `Witness/Part1.lean`. Put no file of
your own in `formal/Witness/` or `formal/Bundled/`: `tarn audit` refuses it. If
memory still runs out, change the shape of the source:

- **Do not unroll a large loop in the source.** A `for` is proved once for all its
  turns, while each written copy of its body is laid out and proved again. The
  optimizer unrolls a loop itself where that saves gas and fits the size limit.
- **Split a long method into frames.** Mark a stage that is used more than once, or
  that is long by itself, `@[internal]`. A frame is compiled and proved once, and
  each call of it is one step in the proof of its caller. Pass a frame few words:
  each one stays on the stack.
- **Keep the proof files small.** A `proof_split_segments` below 24 cuts the proof
  into more and smaller files.

## Deploy from Foundry

`tarn build` writes the runtime, creation code and standard JSON ABI under
`.tarn/out/`. `@[external]` supplies the method signatures and return types.

Once the proof is checked, it also writes a standalone Solidity file with the
Lean entry, theorem and SHA-256. For the starter project, copy `sum.sol` into
your Foundry source directory. A build removes the file of the one before, and
one that proves nothing (`--fast` or `--no-verify`) writes no new one. The other
files above are there without a proof too.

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

## Tutorial: your first stateful contract

This is for a Solidity developer who has not used Lean. You start with a
counter, add a method, test it with Foundry and prove one property of it. Then
you read a vault that holds an ERC-20 token.

You need [Foundry](https://getfoundry.sh/) and `tarn` on your path, built from
the checkout as in the [quickstart](#five-minute-quickstart): the release
`v0.1.0-beta.1` has no stateful projects yet. `tarn doctor` says what is missing.

### 1. Create and build it

In any directory:

```sh
tarn init --tx mycounter --local
cd mycounter
tarn check
tarn build
tarn test
tarn audit
```

- `tarn check` reads the contract. It is the quick one to run while you edit.
- `tarn build` compiles it, proves that the bytecode does what the source says
  and writes a Solidity interface and a deployment library to `out/`.
- `tarn test` runs `test/Mycounter.t.sol` with them in Forge. After an edit it
  builds first, and where a test fails it names the line of `formal/Main.lean`
  that reverted.
- `tarn audit` replays every proof afresh, which takes a minute or more. The last
  line says `fresh Tx replay passed`. Run it before you deploy or share the bytes.
  It first removes what Lake compiled of your project, except the generated
  modules and `Statements`, whose proofs it checks anyway. So the next build
  compiles your `Spec` again. If `Statements` is out of date, all of them are
  compiled again. `Main` and `Statements` may import your own modules and those
  of Tarn and Lean alone. The line above the last names the library. One from
  git is compared with its commit and compiled again, which takes minutes. One
  that is a path is used as it was built.

The first command that builds also compiles the Tarn library, if that was not
done yet. This may take a few minutes, and `tarn` shows each module as it is
done. `tarn init --tx` says whether the library is built already, and where it is:
with `--local` in the checkout that your `tarn` was built in, and with a release
binary at its commit on GitHub.

### 2. Read the contract

Open `formal/Main.lean`. In Solidity its middle would be this:

```solidity
uint256 value;
event Incremented(address indexed who, uint256 value);
error LimitReached(uint256 value);

function increment() external returns (uint256) {
    if (value >= 100) revert LimitReached(value);
    value += 1;
    emit Incremented(msg.sender, value);
    return value;
}
```

| Solidity | Here |
| --- | --- |
| `uint256 value;` | `storage! Counter { value : U256 }` |
| `mapping(address => uint256) shares;` | `shares : Mapping Address U256` among the fields |
| `uint256 old = value;` | `let old ← Counter.value.get` |
| `value = x;` | `Counter.value.set x` |
| `shares[who]`, `shares[who] = x` | `Vault.shares.get who`, `Vault.shares.set who x` |
| `a + b`, checked | `let c ← a + b` |
| `if (!ok) revert LimitReached(old);` | `Core.req ok (LimitReached old)` |
| `msg.sender` | `let sender ← caller`, then `Address.ofWord sender` |
| `address(this)` | `let self ← address`, a word |
| `emit Incremented(who, x);` | `Incremented.emit who x` |
| `address immutable owner;` | `immutables! Config { owner : Address }` |
| `external view returns (uint256)` | `@[external "count()(uint256)"]` and the result type `View U256` |
| `external returns (uint256)` | The same with `Tx U256` |
| `external` without a result | `@[external "distribute(uint256)()"]`, the result type `Tx (List Nat)` and `return []` at the end |
| `external payable` | `@[external "deposit()(uint256)", payable]` |
| `msg.value` | `let value ← received` |
| `block.timestamp` | `let now ← timestamp`, a word |
| `token.transfer(to, x)`, reverting if the call fails | `let reply ← Tx.call token.val 0 (W - 1) (callData 0xa9059cbb [to.val, x.val])`, then `succeed reply` |

`Tx.call` takes the address, the ether, the gas (`W - 1` is all of it) and the
calldata: a selector and its words. It does not look at the `bool` that a token
returns. `callAsset` in the vault below does.

`←` runs a step that can read, write or revert, and names its result. `:=`
only names a value. A method is part of the contract once `tx_dispatch` lists
it.

### 3. Add a method

In `formal/Main.lean`, replace the line that starts with `tx_dispatch` by this:

```lean
/-- Adds `amount` and returns the new count. Past 100 it reverts. -/
@[external "increase(uint256)(uint256)"]
def increase (amount : U256) : Tx U256 := tarn_do
  let sender ← caller
  let old ← Counter.value.get
  let new ← old + amount
  Core.req (new ≤ 100) (LimitReached old)
  Counter.value.set new
  Incremented.emit (Address.ofWord sender) new
  return new

tx_dispatch dispatch [count, increment, increase]
```

In `test/Mycounter.t.sol`, put a test of it before the last `}`:

```solidity
    function testIncrease() external {
        IMycounter counter = MycounterDeploy.deploy(41);

        require(counter.increase(9) == 50, "increase returns the new count");

        (bool ok,) = address(counter).call(abi.encodeCall(counter.increase, (51)));
        require(!ok && counter.count() == 50, "past 100 nothing changes");
    }
```

Build and test again:

```sh
tarn check
tarn build
tarn test
```

This leaves out the audit, for a quicker round while you edit. The build still
proves the bytes that it writes to the Solidity files.

Where the source has a mistake, `tarn check` names the line and says what to
write. The commonest is `let new ← old + 1`: give the literal its type, as in
`old + (1 : U256)`.

### 4. Prove something about it

`tarn build` has proved that the bytecode does what `Main.lean` says. Whether
`Main.lean` says what you meant is for you to state. Create `formal/Spec.lean`:

```lean
/- What the counter promises, proved of Main.lean. -/
import Statements
import Tarn.Tx.Spec.Auto

open Tarn hiding dispatch
open Tarn.Tx

/-- The count that is stored. -/
def stored (s : Own) : Nat := (Counter.value.field.value s).val

/-- An `increase` that returns added exactly `amount`, and the count is still
    at most 100. -/
theorem increase_result (amount : U256) :
    Tx.OnSuccess .any (fun _ _ => True) (increase amount) fun _ s new t =>
      new.val = stored s + amount.val ∧ stored t = new.val ∧ new.val ≤ 100 := by
  tx_spec [stored]

/-- Up to 100 it returns. -/
theorem increase_returns (amount : U256) :
    Tx.Succeeds .any (fun cd s => cd.static = false ∧ stored s + amount.val ≤ 100) (increase amount)
      fun _ _ _ _ => True := by
  tx_spec [stored]

/-- Past 100 it reverts, and the error has the count so far. -/
theorem increase_limit (amount : U256) :
    Tx.RevertsWith .any (fun _ s => 100 < stored s + amount.val ∧ stored s + amount.val < W) (increase amount)
      fun _ s => LimitReached (Counter.value.field.value s) := by
  tx_spec [stored]

/-- info: 'increase_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms increase_result
```

In `formal/lakefile.toml`, add the file to the last line:

```toml
roots = ["Main", "Statements", "Witness", "Creation", "Spec"]
```

```sh
tarn audit --claim Spec.increase_result
```

This checks the proof and lists what the theorem says and rests on. Each claim
names, in this order, what other contracts may answer, the calls it is about,
the method and what holds afterwards:

- `.any` lets other contracts answer whatever they like. The counter calls none.
- `fun cd s => ..` is a condition on the call `cd` and the state `s` before it.
  `cd.static = false` is one because a STATICCALL cannot write.
- `fun cd s new t => ..` is about the result `new` and the state `t` after it.

`Tx.OnSuccess` says what a call that returns has done, and nothing of one that
reverts. A counter that always reverts would pass too, so `Tx.Succeeds` stands
beside it: under its conditions the call does return. `Tx.RevertsWith` names the
exact error. `W` is 2^256, and a sum past that reverts with a panic instead.

`tx_spec` steps through the method for you. In brackets it gets the definitions
of the Spec, here `stored`. What it cannot close it leaves as a goal about
numbers. `tx_spec?` prints the steps it took.

`tarn build` does not build `Spec.lean`, so run the last command, or
`(cd formal && lake build +Spec)`, when you change either file. If the proof
breaks after you edit `increase`, first ask whether the theorem is still true,
then read in the error what is left to prove.

### 5. Read a vault

[examples/vault](../examples/vault) is a contract of the size you may want to
write: deposits of an ERC-20 token, shares, an owner, a cap, a pause and a lock
against reentrancy. The same commands build it. From the root of the Tarn
checkout:

```sh
cd examples/vault
tarn check
tarn build
tarn test
tarn audit
(cd formal && lake build +Spec)
```

Read these in order:

1. [formal/Main.lean](../examples/vault/formal/Main.lean), the contract. Start at
   `deposit`: the checks, then every write, then the call of the token.
2. [test/Vault.t.sol](../examples/vault/test/Vault.t.sol), which deploys it with
   `VaultDeploy.deploy(asset, owner, cap)` and calls it with tokens that return
   nothing, refuse or call back.
3. [formal/Spec.lean](../examples/vault/formal/Spec.lean), for whatever the token
   answers or calls. `redeem_open` says that neither the pause nor the cap
   keeps a holder from leaving. The [README](../examples/vault/README.md) lists
   every theorem and what none of them covers.

The next section is the reference for all of this. For an ERC-20 beside
OpenZeppelin, Solmate and Solady see
[benchmarks/erc20](../benchmarks/erc20/README.md).

## Stateful projects

A contract with storage, events or external calls is a project with
`kind = "tx"`. `tarn init --tx mycounter` writes one that is complete:

| File | Contents |
| --- | --- |
| `Tarn.toml` | The name, the entry and the constructor |
| `formal/lakefile.toml` | A Lake package. Its `[[require]]` is the one place that names the library. It may set no compiler options, each `srcDir` has to be inside `formal/`, and only `tarn` may come from git, at a release tag or a full commit of its `main` |
| `formal/Main.lean` | Your contract |
| `formal/Statements.lean` | The theorems about the generated code, each written out in an `example` |
| `test/Mycounter.t.sol` | A Foundry test of the exported contract |
| `foundry.toml` | Puts Foundry's output in `forge-out/`, so that `forge clean` leaves Tarn's `out/` alone |
| `.gitignore` | The generated files. Take out its last lines to commit the proved bytecode |

`tarn init --tx` replaces none of these files. It keeps a `.gitignore` that is
there and prints the lines to add. `lakefile.toml` names the library at the
commit of your release binary or, with a `tarn` built from source, at the tag of its
version. `--rev <rev>` names another release tag or full commit. With
`--local [path]` it holds the path of a Tarn checkout on this machine. Before you
share such a project, put the `git`, `rev` and `subDir` of the comment there in
its place.

- `tarn check` elaborates `Main.lean`, which includes the reader behind
  `tx_dispatch`. It generates no code and proves nothing.
- `tarn build` writes the Solidity files only for bytes that it has proved. A
  stateful project has no `[[test]]` cases: Foundry tests what the build wrote.
- An editor marks `Witness` and `Creation` in `Statements.lean` as missing until
  the first `tarn build`, which writes them.
- With `immutables` in `Tarn.toml` the theorem has two premises more, and with an
  embedded contract it is about more bytes. Write the `example` of `Statements.lean`
  as [the reading guide](tcb-guide.md#reading-one-contract) has it, or leave it out:
  the theorem is the same without it.
- After you add a method, name it in `tx_dispatch`. `Statements.lean` stays as
  it is: `tx_segments` calls each block of the code after its method, and a block
  after a call `<method>1`, `<method>2` and so on. Where a file of yours refers
  to such a block, give the names yourself with `states [first, second, ..]`,
  one for each block. The compiler tells you if their number is wrong.
- The build selects the selector dispatch order automatically. With 14 or more
  methods it uses binary search on selectors; with 6 to 13 methods it chooses
  binary search when gas savings over `optimizer_runs` calls outweigh the extra
  bytes. Otherwise it uses source order, where each earlier method check adds
  22 gas. A `[dispatch]` line notes when the build reorders dispatch. To move
  hot methods to the front regardless of method count, assign them weights under
  `[weights]` in `Tarn.toml`. The theorem is unaffected.
- `E019` marks source that the stateful reader does not take, and says what to
  write in its place. An error in a method that stands at `tx_dispatch` is at
  the method's name in the list.
- You need no `set_option`: these commands take the room they need, and leave
  the options of your file alone. A proof of your own can still need more.

`tarn build` compares layouts by their gas over `optimizer_runs` calls and by
what their bytes cost to deploy. Two keys of `Tarn.toml` set these prices:

```toml
optimizer_runs = 200
fork = "glamsterdam"
```

| `fork` | A deployed byte costs |
| --- | --- |
| `"glamsterdam"`, the default | 1,530 gas |
| `"osaka"` | 200 gas |

`fork` changes that price alone. It selects no opcodes, and the theorem is about
the same EVM model with either. By default the build never saves bytes at the
cost of a call that succeeds, unless the contract is [over the
limit](#a-contract-over-the-limit) of EIP-170, so both forks often give the same
bytecode. It passes the price to the optimizer as `--byte-gas`, an option of the
low-level `tarn lean` that `tarn build` itself does not take.

A call may pay a little for bytes if you say how much:

```toml
max_regress = 100
```

A way through the contract that returns then costs at most 100 gas more than in
the layout that gas alone would have, and only where the bytes saved are worth it
at the prices above. Code that is there more than once is shared: a method jumps
there and back, for 33 gas at most each time. A turn of a loop has the same limit
for its layout, and never enters code that is shared this way. A way that reverts
can pay more than the limit for what it shares. The default is 0.

Where some methods are called more than others, say so by name, or by signature
where one name has several methods:

```toml
[weights]
swap = 100
setFee = 0
"mint(address,uint256)" = 10
```

A method that is not listed has 1, so `swap` counts here as a hundred calls for
each call of such a method. Within a method each way that returns counts alike.
Weights choose between layouts and between code-sharing candidates. On their
own, weights never cause a successful call to regress in gas: that requires
`max_regress` or a contract exceeding the EIP-170 limit. Selector dispatch order
follows weights independently, so a method placed later than in source order
pays 22 gas for each earlier selector check.
[tests/weights](../tests/weights/README.md) shows what each of the two keys does.
`[weights]` is a table, so it goes after the other keys.

#### A contract over the limit

A runtime with its immutable words may have 24,576 bytes. If the build for gas
has more, it shares what the contract holds more than once, no more than it
takes to fit, and first where the fewest calls pay for it: code of methods with
a low weight, code outside of loops, and code that only leads to a revert, which
is free. Where that is not enough it shares code inside a loop too, and then a
call pays for it in every turn. Give the methods that matter a weight, and they
keep their code in place as long as the others have enough to give. The build
prints what each method pays at most:

```text
  [fit] 24498 B for 29105 B, over the limit of 24544 B. What a call that returns pays at most:
  [fit]   supply((address,address,address,address,uint256),uint256,uint256,address,bytes)(uint256,uint256): 180 gas, in 6 places
```

If at least three methods share a helper that reads, branches and writes, a
second build has it as [one stretch of code](#a-contract-that-is-to-be-small)
in all of them, whatever their weights. It is taken where it fits and the other
does not, or where both fit and it costs less by the same measure. The build
then says `[region] kept`.

Arithmetic that several methods inline, such as a price from a tick, is shared
too where each has its arguments elsewhere on the stack. That is tried only over
the limit, and taken only if the calls pay less with it.

A method with shared code in a loop has `, and 33 in each turn` behind its gas.
`max_regress` is no limit here. If the contract does not fit with everything
shared, the build starts again from the layouts of `opt = "size"`. What those
cost a call is counted too, with `, 33 of it for the layout` behind the gas. If
that is not enough either, the build fails with E009. Above the error it says how
far it got, the bytes of each method before any code is shared, and what is
shared. A line with `[region] none` names the methods with a loop or says that
another contract is embedded, where that is why there is no region.

If the runtime is over the limit after all of that, the build moves methods out
of it, those with the lowest weights first. They go into facets, contracts of
their own that the runtime calls with DELEGATECALL, so they read and write the
same storage and see the same caller. No key asks for this:

```text
  [facets] Facet0 at 0xd375…, 398 B, with a fork: 0x01681a62, 0x55b775ea, 0x6014cddf, 0x70a08231, 0xce7c2ac2, 0xa035b1fe
  [facets] Facet1 at 0x7b84…, 198 B: 0xb6b55f25
  [facets] the router, 436 B: 3 of 10 methods
```

Without `[weights]`, the build estimates each method's cost from its graph.
A forwarding call adds a larger fraction to a cheap method's gas, so cheap
methods get higher weights. Storage writes, external calls, logs and large
bodies tend to move out first. If you supply any weights, unlisted methods
keep weight 1. Selectors that share a body add their weights together.

Once the runtime fits, methods that left come back into the bytes it has left,
those with the most weight per byte first.
A view of one word takes about 40 bytes and saves its caller the 2,900 gas of a
facet. None comes back where the runtime shares code, as a build for size mostly
does, and none with the weight 0.

A fork is a test of the selector against a number between two methods. With
enough of them the runtime and the facets find theirs by halves, as a contract
of one code does.

The build proves in `Bundled/Theorem.lean` that the runtime and the facets
together do what the source says, given that each facet has been deployed at its
address. Statements has to import `Bundled`, and the library in
`formal/lakefile.toml` needs it as a root. A
call of a method that moved pays about 2,900 gas more, 2,600 of it for the first
use of an address in a transaction. A method that can end in SELFDESTRUCT or
that returns all of a reply stays in the runtime.

A call of an address without code succeeds and does nothing. So the facets come
first, and the constructor looks for them. The build writes `Bundled.create`: your
constructor, with a test before its body that the code of each facet has the hash
it should. It reverts if one is missing. State it in Statements in place of your own:

```lean
import Main
import Bundled
import Creation
import Tarn.Tx.Constructor

namespace Created
tx_deploys Bundled.create Verified.code code witness cuts
end Created
```

`tarn test`, `tarn deploy` and the Solidity export need nothing else. `deploy(..)`
of the library puts each facet that the chain does not have yet at its address,
through the usual CREATE2 deployer, and then creates the contract. Contracts
with the same code share their facets. `tarn audit` reads all of the codes in
`out/`, compares the theorem and the constructor with what they have to say, and
replays every proof. `tarn audit --ethlib` refuses such a contract: its bridge has
no rule for the call of a facet yet. If you deploy by hand, send the facets first.
`out/facets.json` has the address of each.

A contract of this size takes long to build, since the build looks for one code
that fits before it splits. It leaves that search out where a few layouts all
have more than 1.25 times what a code may have, and says so in the line
`[split] scout`. [tests/desk](../tests/desk/README.md), with 24 KB in
the runtime and 19 KB in a facet, takes 90 minutes to build and prove, in
3.4 GB of memory, and 25 minutes to audit.

#### A contract that is to be small

A contract that is deployed often and called rarely can ask for the fewest bytes
from the start:

```toml
opt = "size"
```

`tarn build --opt size` does the same once, and `"gas"` is the default. What the
code holds more than once, such as a helper that several methods inline, is then
there once, and each place that had a copy jumps to it and back. A helper that
at least three methods share is looked for in the source as well, where it
reads, branches and writes, and has one stretch of code in all of them
([tests/region](../tests/region/README.md)). The build has it only if that takes
fewer bytes. It takes one such region out of a contract, and none if the
contract has a loop or embeds another. What a call of a method can cost over the
build for gas:

- Up to 33 gas each time that it enters shared code. Nothing limits how many
  times one method does. A helper can end up in several parts, each entered by
  itself, where its copies were not laid out alike.
- Up to 35 gas once on a way that returns, and in each turn of a loop. That is
  for the layout, which is chosen by its bytes before anything is shared. Of
  two orders of the source's words the smaller one may cost a way more than
  that, if all ways together cost no more.
- 11 gas each time that it uses a mask of more than 40 bits, such as
  2^160 - 1 for an address. The code computes it in 6 bytes where a PUSH takes
  21. Nothing limits how many times one method does.
- A way that reverts has no limit of the second kind.
- A way through a region has none of these limits: what the method still needs
  after it is computed again. In tests/region that is up to 104 gas, and in
  [Morpho Blue](../benchmarks/morpho-blue/README.md) most ways got cheaper.

If the code is over the limit of a deployed contract in the end, the build is
the one for gas, which shares code until it fits, and `[size]` in the output
says so. Only where neither fits is the contract refused.

A turn of a loop can enter shared code or use a mask too, and then pays for it
every time.
Measure the methods that matter: [tests/outline](../tests/outline/README.md)
has the bytes and the gas of both builds, and
[the design](../formal/Tarn/Tx/DESIGN.md#code-that-is-shared) those of two
larger projects. If the checker cannot follow the shared code, the build says so
and gives the one for gas. The theorem is the same.
[`tarn audit --ethlib`](#carry-the-theorem-to-ethereums-ethlib) takes such code
too, also where immutable words or an embedded contract follow it.

What follows an `if` runs after either side. By default the code has it twice,
which saves the jumps. A method where that would repeat more than 256 steps
gets one copy, and both sides jump there. `join_after` is that number for all
methods of the project:

```toml
join_after = 0
```

With 0 every such `if` has one copy. That is less code for a few gas more at
each `if` on the way: [tests/join](../tests/join/README.md#what-a-join-costs)
has the figures. A larger number keeps more copies. The theorem is the
same with any. After a change of the key run `tarn build` again: the witness
of the last one may be of other code. `tarn` elaborates `Main` again by itself.
A plain `lake build` and an editor take the number that the last command of
`tarn` read, or 256 before the first.

The result type of a method says what it may do:

| Type | May | In Solidity |
| --- | --- | --- |
| `View` | Read storage and the environment, and compute | `view` |
| `Query` | The same, test with `Core.req` or `if`, and ask other accounts | `view` |
| `Tx` | Anything | `nonpayable` |

It also says what the method returns. `Tx Unit` returns nothing, and a `U256`,
`Address`, `Bool`, `Bytes32` or signed word is one result. The signature of a
method that returns nothing can end after its parameters, as in
`@[external "setFee(uint256)"]`. For several results return a `List Nat` with a
word for each, and write their types in the signature.

`+`, `-`, `*`, `/` and `%` on `U256` are checked as in Solidity: an overflow
reverts with `Panic(0x11)` and a zero divisor with `Panic(0x12)`. Bind each
result with `←`, since it can revert, and give a literal its type:

```lean
def feeOf (amount : U256) : Tx U256 := tarn_do
  let rate ← Vault.rate.get
  let all ← amount * rate
  let fee ← all / (10000 : U256)
  return fee
```

A step can also be bound in place, as in `let x ← (← a * b) + c`. Without the
inner `←` the product is an action and no `U256` yet.

They work in a `View`, a `Query` and a `Tx` alike. For arithmetic that wraps,
use `wadd`, `wsub` and `wmul` on words, which are the `.val` of a `U256`. There
`wdiv` and `wmod` give zero for a zero divisor.

Compare two `U256` or two `Address` as they are, with `<`, `≤`, `>`, `≥`, `=`
or `≠`, and join tests with `!`, `&&` and `||`. `Core.req` reverts where its
test does not hold, with the error you give or with no data for `[]`:

```lean
error! TooMuch (asked : U256) (limit : U256)

  Core.req (amount ≤ limit) (TooMuch amount limit)
  if owner ≠ Address.ofWord sender then throw (NotOwner owner)
```

`throw` stands on either side of an `if`, with an error or with `[]` for no data.
`stringPayload "not the owner"` is Solidity's `Error(string)`, for a text that is
written out: `Core.req (owner = sender) (stringPayload "not the owner")`.

An `if` between two values computes both and takes one without a jump:

```lean
  let amount0 := if zeroForOne then given else taken
```

The values may be numbers too, where each is a constant or the `val` of a word:
`Tx.call to.val x.val (if x = 0 then 2300 else 0) []`.

A `let` of a word in an action may be used as often as you like, and so may a word
that an action returns: neither costs gas for its name. A long row of `let`s that
each use the one before twice belongs in an action, not in a helper that returns
a plain `U256`: there Lean stops at its recursion limit. An `Address` and a `Bool` are
written out at each use before the code is made, which costs no gas either.
A `for` of an action changes nothing here. Only a stateless method, with its loops
and arrays, is laid out in the order of its source alone: there a name that one side
of a later `if` reads may still cost gas.

An `if` between two actions is a branch. The code has what follows it once for
each side, so put it late in a method, or choose a value.

A `for` carries each `let mut` from turn to turn, and `break` leaves it:

```lean
  let mut best : Address := 0
  let mut most : I256 := 0
  for i in [0:who.len] do
    let next ← who.item i
    let owed ← Pool.owed.get next
    if owed > most then
      best := next
      most := owed
```

Such a variable is a `U256`, `Address`, `Bool`, `Bytes32` or signed word. All
that a loop needs at once lies on the stack: with about a dozen of these
variables, arguments and values read before the loop, `tarn build` finds no
layout (`no stack arrangement within reach`) or takes minutes.

A loop may stand in the turn of another, and a `break` leaves the one it is
written in: [tests/nested](../tests/nested/README.md) searches checkpoints for each
of several times. The loop around may write a list, and so may the one inside
([Bytes and arrays that a method writes](#bytes-and-arrays-that-a-method-writes)).
A `return` inside a loop is refused.

Definitions of the same file that a method uses need no mark. For a helper from
another module write `tx_inline <helper>` before `tx_dispatch`. A helper that
reverts, loops or writes is a `Tx`, and one that calls itself has to become a
`for`.

### What `do` does for you

A method is ordinary Lean `do` notation, stateless ones too, and three of its
rules matter in a contract:

- **A result cannot be dropped by accident.** A step that gives anything but
  `Unit` has to be bound, so the answer of a call or of `credited` below is never
  lost silently, as with `must_use` in Rust. To drop it on purpose, write
  `let _ ← credited amount`.
- **`←` runs the step and passes a revert on.** If the step reverts, the method
  reverts with the same bytes, as with `?` in Rust, and nothing after it
  happens. No error code is there to forget.
- **`let x := step` does not run the step.** It names the action. Lean warns that
  `x` is not referenced, and an `x` used as a number does not typecheck. In a
  contract that warning is a bug: `let sent := IERC20.transfer token to amount`
  sends nothing.

```lean
def credited (amount : U256) : Tx U256 := do
  let all ← (← Bank.total.get) + amount
  Bank.total.set all
  return all

  credited amount             -- refused: the sum is not used
  let _ ← credited amount     -- runs, and drops the sum
  let sum := credited amount  -- never runs, with a warning
```

### Types of your own

Two numbers that must not be mixed up, shares and assets or two currencies, get
a `structure` each. It is there for Lean alone: the bytecode is that of the
number inside.

```lean
structure Assets where
  raw : U256
structure Shares where
  raw : U256

def toShares (a : Assets) (rate : U256) : Tx Shares := do
  return ⟨← a.raw * rate⟩

@[external "deposit(uint256)()"]
def deposit (amount : U256) : Tx (List Nat) := do
  let assets : Assets := ⟨amount⟩
  let shares ← toShares assets 3
  Bank.total.field.add shares.raw
  return []
```

Wrap with `⟨x⟩` where a number comes in, from an argument, a field of storage or
an answer, and unwrap with `.raw` where one goes out. An `Assets` where a
`Shares` is expected does not typecheck, and neither has a `+` until you say
what it means. You can give your own type an instance. An instance over the
library's types alone, such as another `HAdd U256 U256`, is refused by
`tarn audit`, and in a stateful project by `tarn build` too: it would change
what `a + b` means in a source that looks the same. An instance that the library
already has can still be turned on without a new definition, by `open` of a
namespace that has it `scoped` or by `let _ : C := <library instance>`. The check
does not refuse that, so look for both when you review a source.

### Fields and the standard modules

`Vault.fee.get` and `Vault.fee.set` are enough for most code. The field itself is
`Vault.fee.field`, a value of type `Field U256` that a function can take as an
argument:

| Write | For |
| --- | --- |
| `Bank.total.field.add n`, `.sub n` | Read, checked `+` or `-`, write. Past 256 bits or below zero it is `Panic(0x11)`, and past the width of a narrower field a revert with no data |
| `Bank.total.field.update f` | The same with any `f : U256 → Tx U256` |
| `let key ← Bank.credit who.val`, then `(Bank.credit.field key).add n` | A value of a mapping: the hash is taken once |

`import Tarn.Tx.Std` and `open Tarn.Tx.Std` give three modules made that way.
They are plain functions. You declare the field, call the function in the method
that needs it and list your methods in `tx_dispatch` as always:

```lean
storage! Locker { owner : Address, paused : Bool, token : Address }

abbrev lock : Nat := 0

@[external "setPaused(bool)()"]
def setPaused (on : Bool) : Tx (List Nat) := do
  Ownable.only Locker.owner.field
  Locker.paused.set on
  return []

@[external "sweep(address,uint256)()"]
def sweep (to : Address) (amount : U256) : Tx (List Nat) := do
  Ownable.only Locker.owner.field
  ReentrancyGuard.guarded lock do
    SafeERC20.transfer (← Locker.token.get) to amount
  return []
```

| Module | Gives |
| --- | --- |
| `Ownable` | `only`, `transfer`, `renounce`. Your constructor sets the first owner. `transfer` returns the owner before, for your event |
| `ReentrancyGuard` | `guarded lock do ..` around a body, or `enter` and `leave`, and `unlocked` for a method that only reads. `lock` is a transient slot that nothing else may use |
| `SafeERC20` | `transfer`, `transferFrom`, `approve`. An answer of 1 or, from an account with code, no answer passes. Anything else reverts |

The errors are OpenZeppelin's. For an error to be in your ABI, declare it with
`error!` and pass it: `Ownable.only Locker.owner.field OwnableUnauthorizedAccount`.
`import Tarn.Tx.StdProof` in a Spec gives the lemmas about them, such as
`Ownable.refused`, `ReentrancyGuard.wp_guarded` and `SafeERC20.wp_confirmed`.
[tests/std](../tests/std/README.md) is a contract with all three and its proofs.
A lock protects only if every method that writes the same storage takes it, and
no lemma checks that for you.

### Signed words

`I8` to `I256`, in steps of eight bits, are Solidity's `int8` to `int256`. They
are arguments, results, storage fields, keys of a `Mapping` and members of
structs, events and errors:

```lean
struct! TickInfo { liquidityGross : U128, liquidityNet : I128, tickCumulativeOutside : I56 }
storage! Pool { tick : I24, ticks : Mapping I24 TickInfo }

def MIN_TICK : I24 := .ofInt (-887272)

@[external]
def cross (tick : I24) : View I128 := do
  Pool.ticks.liquidityNet.get tick

@[external]
def moved (tick : I24) (delta : I24) : Query I24 := do
  let next ← tick + delta
  Core.req (next ≥ MIN_TICK) []
  return next
```

| Write | Solidity |
| --- | --- |
| `← a + b`, and `-`, `*`, `/`, `%` | The same. A result that does not fit, and so `MIN / -1`, is `Panic(0x11)`, and a zero divisor `Panic(0x12)` |
| `a < b`, `≤`, `>`, `≥`, `=`, `≠` | The same, with the sign |
| `← a.neg` | `-a` |
| `(.ofInt (-60) : I24)` | `int24(-60)` |
| `a.toI256` | `int256(a)`, which always fits |
| `← x.toI24`, `← x.toU160`, `← x.toInt 40` | SafeCast: the same number, or a revert with no data |

Both sides of an operator have one type. An argument that is no number of its
width reverts with no data, as in Solidity. `/` rounds to zero and `%` has the
sign of the dividend, also as there. No theorem of the library says what a
signed operator does as an equation of `Int`: the statement has the words, as
`sdivW` and `sltW`. [tests/signed](../tests/signed/README.md) runs each operator
and cast beside solc's, and [tests/ticks](../tests/ticks/README.md) crosses the
ticks of a pool in a loop.

### Structs and bytes

`abi_struct!` declares a Solidity struct. Its members are `Address`, `Bool`,
`Bytes32`, `U8` to `U256` and `I8` to `I256`. For lists, `bytes` and structs in a
struct see [below](#structs-with-lists-and-lists-of-structs).

```lean
abi_struct! MarketParams {
  loanToken : Address,
  collateralToken : Address,
  oracle : Address,
  irm : Address,
  lltv : U256
}

event! CreateMarket (indexed id : Bytes32) (marketParams : MarketParams)

/-- `keccak256(abi.encode(marketParams))`. -/
def MarketParams.id (p : MarketParams) : Tx Bytes32 := do
  let digest ← Core.hashPacked [(p.loanToken.val,0,32), (p.collateralToken.val,0,32),
    (p.oracle.val,0,32), (p.irm.val,0,32), (p.lltv.val,0,32)]
  return Word256.ofNat digest
```

A method takes it as an argument, and `event!` and `error!` as a parameter that
is not indexed. A signature that you write has the tuple of its members. The
exported interface has the struct with your names. `Bytes32` is also a storage
field and a mapping key.

A member of type `U8` to `U248` is a `U256` in Lean and a `uint8` to `uint248`
in the signature, which you then have to write. An argument whose word is too
large reverts with no data, and so does a call that would send one. An `event!`
takes these types too, also as parameters of its own. Its `emit` tests that
each fits first, so it can revert where an `emit` of Solidity cannot. An
`error!` cannot test its parameters, so it takes none of them.

A single `U256` is returned as `uint256`, or as the narrower type that the
signature gives, as in
`@[external "decimals()(uint8)"] def decimals : View U256 := return 18`. The
entry tests that the word fits, as an `emit` does. Of the words of a `List Nat`
nothing is tested. This is not what a cast does in Solidity:

- `uint128(x)` cuts the high bits off. Here a word that is too large reverts,
  with no data. To cut it, take the remainder by 2^128 before the return:
  `let low ← x % (0x100000000000000000000000000000000 : U256)`.
- The test comes after the whole body. The method has made its calls and its
  writes by then, and the revert undoes them.
- The test is in the table of `tx_dispatch` and not in the function. A claim of a
  Spec about the function says nothing of it, since that returns the wide word.
  One about the entry includes it, and so does the theorem about the bytecode.

Where a Forge test fails on it, `tarn test` says so: `the answer of low does not
fit uint128 (signature at formal/Main.lean:9:11)`.

A `bytes` argument is a `CallBytes`, and needs a signature. A method can test
its length and send it on as the last argument of a call:

```lean
interface! IMorphoSupplyCallback {
  "onMorphoSupply(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
}

@[external "supply((address,address,address,address,uint256),uint256,address,bytes)(uint256)"]
def supply (marketParams : MarketParams) (assets : U256) (onBehalf : Address) (data : CallBytes) : Tx U256 := do
  ..
  if data.len ≠ 0 then IMorphoSupplyCallback.onMorphoSupply sender assets data
  return shares
```

[`interface!`](#calls-of-other-contracts) writes the offset and the length of
the bytes itself. Calldata that abi.encode did not
write may revert here and not in Solidity: an offset has to be a multiple of 32,
and the padding after the last byte has to be there.
[tests/market](../tests/market/README.md) is the whole contract.

#### Structs with lists and lists of structs

A member of `abi_struct!` may also be a `CallBytes`, another `abi_struct!`, or a
`CallArray` of `Address`, `U256`, `Bytes32` or of an `abi_struct!`. A method does
not get such a struct as a value but as a `Place`, where it lies in the calldata,
and reads the members that it needs:

```lean
abi_struct! Item { token : Address, amount : U256 }
abi_struct! Order { maker : Address, items : CallArray Item, signature : CallBytes }

@[external "total((address,(address,uint256)[],bytes)[])(uint256)"]
def total (orders : Places Order.abi) : Tx U256 := tarn_do
  let mut sum : U256 := 0
  for i in [0:orders.count] do
    let order : Order ← orders.item i
    let items ← order.items
    for j in [0:items.count] do
      let amount ← Item.amount.getAt (← items.item j)
      sum ← sum + amount
  return sum
```

| Write | For |
| --- | --- |
| `(order : Order)` | A struct with such a member, as an argument |
| `(orders : Places Order.abi)` | An array of structs, `Order[]` |
| `let maker ← order.maker` | A member. Each read tests the word that it reads |
| `let order : Order ← orders.item i` | An element. Write the type, or `order.maker` finds no member |
| `Item.amount.getAt item` | A member of a struct of words that lies in another type |
| `orders.count` | The length of an array |

The signature has to be written. The exported interface has your names for the
structs and their members.

A part is tested when it is read. That the whole head of a struct and the heads
of all elements of an array are there is tested first, and what the method never
reads may be anything. As for every argument an offset has to be a multiple of
32. An index past the end reverts with no data. `string`, arrays of fixed length
and arrays of arrays have no type here, and `error!` takes no struct with such a
member. [`event!` and `interface!`](#bytes-and-arrays-of-an-event-or-a-call) do.
[tests/places](../tests/places/README.md) is a whole contract.

#### A method that reads its calldata itself

`raw` in the list of `tx_dispatch` is for a method that reads its arguments from
the calldata, as some Solidity contracts do past the decoder: to refuse an
encoding with an error of its own, or for a type that there is none for. The
signature gives the selector and the ABI, and the method takes no argument:

```lean
@[external "fill((address,uint256,(uint256,address)[],bytes) order)(bool)", payable]
def fill : Tx (List Nat) := do
  let offset ← argument 0x04
  Core.req (decide (offset.val = 0x20)) BadOffset
  ..

tx_dispatch dispatch [raw fill, paid]
```

Nothing of the arguments is tested for you: not that they are there, not an
offset or a length, not the high bits of an address. A word past the end of the
calldata reads as zero. `Verified.bytecode` holds for every calldata, and
`Verified.encodedCall` says nothing of the arguments of `fill`.
[tests/raw](../tests/raw/README.md) is the whole contract.

#### Bytes and arrays that a method writes

`encoded` lays out arguments as `abi.encode` does, any number of them `bytes`.
Its result can be returned, logged, hashed or sent:

```lean
@[external "note(bytes data)()"]
def note (data : CallBytes) : Tx (List Nat) := tarn_do
  logBytes [NOTE] (encoded [.ofBytes (← data.bytes)])
  return []

@[external "extSloads(bytes32[] slots)(bytes32[])"]
def extSloads (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let slot ← slots.item i
    let x ← readSlot slot.val
    out := out ++ [x.val]
  returnBytes (encoded [.ofWords out])
```

- A struct with a tail is `.ofStruct [.word a, .ofBytes bs]`, and an array of two
  such structs `.ofArray 2 [.ofStruct [..], .ofStruct [..]]`. They nest as the
  types do. A struct of words is no tail: write its members as `.word`s. An array
  of elements without tails that the calldata has is `.ofItems n bs`, with the
  bytes of all `n` elements.
- `data.bytes` reverts for a length of 2^64 or more (computed lengths, such as
  masked values, are also supported while another buffer or list is open).
  `data.slice i n` reads a slice, and `data.wordAt i` reads one word; both
  revert if they reach past the end.
- `hashBytes bs` is the hash of just these bytes, `logBytes topics bs` a log and
  `returnBytes bs` the answer. The first topic is the hash of the event's
  signature. [`event!`](#bytes-and-arrays-of-an-event-or-a-call) writes a log
  of arguments for you. `Core.hashPacked` takes seven parts at most, and
  `hashBytes (wordsBytes [a, b])` any number of words.
- `throw bs` reverts with such bytes. It takes what `returnBytes` does.
- A list grows at its end, by any number of words that the source writes out:
  `out := out ++ [a, b]`. A turn may add none, start anew with `out := []` or
  `break` after it added some. Only words come before the list, and words or
  bytes may follow it.
- As many turns as an argument has elements are fine: an array or `bytes` of
  2^64 elements or more reverts before the method runs. So is a count made from
  such a length, as `wdiv (wadd xs.len 2) 3` or `wshl (wsub 256 (wclz (wmul 2 xs.len))) 1`,
  and one that is small whatever its words are, as `wand n 63`. Sums, products,
  differences, quotients, remainders, `wand`, shifts and `wclz` count, where
  nothing can wrap. Bound any other count before the loop, as in
  `Core.req (decide (n < 2^64)) []`.
- While the list grows a turn may hash, log, call and loop, and a list can go to
  several logs and calls. Nothing is stored until it is handed over for the last
  time.
- An inner loop may append to the outer list, leave it unchanged, or build a
  temporary list that the turn then hashes, logs, or sends. A subsequent loop
  may also continue appending to the list:

  ```lean
  for i in [0:orders.len] do
    let order ← orders.item i
    let mut items : List Nat := []
    for j in [0:offer.len] do
      items := items ++ [(← offer.item j).val]
    all := all ++ [order.val, ← hashBytes (wordsBytes items)]
    for j in [0:offer.len] do
      all := all ++ [(← offer.item j).val, i]
  ```

  Bound the count of such a loop as well, where it is no length of an argument.
  Of two lists that a loop writes, the loop in its turn adds to the one that is
  handed over first. In a turn that has a list of its own, a third one is refused.
- Two arrays in one answer are one list: a loop for the first, the length of the
  second and a loop for that, as `both` in
  [tests/lists](../tests/lists/README.md).
- `.ofBytes (wordsBytes out)` returns the list as `bytes` where `.ofWords out`
  returns it as an array. In `encoded` words come before the list, other tails
  can follow it, and each turn has to add one word. Count the words in a variable
  where that does not hold, and return
  `wordsBytes [32, count.val] ++ wordsBytes out`.
- An array whose length is not known and whose elements have tails is a list of
  words too: a loop for the place of each element, and a second one that goes on
  with the elements, as `batch` in [tests/zones](../tests/zones/README.md).

Bytes are joined with `++`, and a piece can be shorter than a word. `bytesOf n x`
is the last `n` bytes of a word, here the two that EIP-712 puts first:

```lean
@[external "transactionHash(bytes32,bytes32)(bytes32)"]
def digest (domain hash : Bytes32) : Tx (List Nat) := do
  return [← hashBytes (bytesOf 2 0x1901 ++ bytesOf 32 domain.val ++ bytesOf 32 hash.val)]
```

What a call returned is `replyBytes r.2`. Read its length and bound it first.
In `encoded` it comes last:

```lean
@[external "execute(address,bytes)(bool,bytes)"]
def execute (to : Address) (data : CallBytes) : Tx (List Nat) := do
  let r ← Tx.call to.val 0 (← gas) (← data.bytes)
  let n ← replySize r.2
  Core.req (decide (n < 2^64)) []
  returnBytes (encoded [.word (boolWord r.1), .ofBytes (replyBytes r.2)])
```

#### An array in memory

A loop can make an array that later loops read and write by an index, as a sort
or a sum for each account needs. Open `Tarn.Surface` for `Checked`:

```lean
@[external "sort(uint256[])(uint256[])"]
def sort (xs : CallArray U256) : Tx (List Nat) := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  for i in [0:xs.len] do
    let x ← Checked.get t i
    let mut hole : U256 := Word256.ofNat i
    for _ in [0:i] do
      let y ← Checked.get t (wsub hole.val 1)
      if y.val ≤ x.val then break
      t ← Checked.set t hole.val y
      hole := Word256.ofNat (wsub hole.val 1)
    t ← Checked.set t hole.val x
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])
```

- Initialize an array either from `#[]` with one loop whose iterations end in
  `t := t.push x`, or directly with `Array.replicate n 0` for `n` zero words
  (with `n` bounded as for a list). A building loop iteration may exit early
  with `break`, in which case it does not push an element.
- `Checked.get t i` and `Checked.set t i x` revert with `Panic(0x32)` when `i`
  is not below `t.size`. Always continue with the updated array returned by
  `set` (`t ← Checked.set t i x`); reading or writing an older array binding
  from before a write is rejected. Compute indices with `wadd`, `wsub`, `wmul`,
  and `wshr`.
- During the building loop, an iteration can read elements already pushed before
  its `push`.
- `t.toList.map (·.val)` converts the array to a list of words that can be
  hashed, logged, sent, or returned.
- Multiple live arrays and `List Nat` regions can coexist in memory (for
  example, a zero-filled `Array.replicate n 0` array alongside another table and
  live lists above both). Contiguous slices across open regions can be hashed or
  returned together (`wordsBytes (t.toList.map (·.val)) ++ wordsBytes a`), and
  temporary suffixes appended to a lower table while child regions are live are
  restored on handoff. Between array operations, code may read or write storage,
  read calldata and call replies, hash, log, and make external calls; nested
  tables close automatically once no longer referenced.
- Control-flow joins (`if` branches that merge) must happen after an open array
  is no longer needed; if only one branch uses the array, the other branch may
  read it and exit via `returnBytes` (otherwise read before the `if`).
- Literal arrays such as `#[1, 2]`, arrays with element types other than `U256`,
  and appending (`push`) outside the building loop are rejected.

[tests/memtable](../tests/memtable/README.md) demonstrates two in-place sorts,
indexed sums, per-account payouts, multiple live snapshots, and overlapping
regions with `Array.replicate`.

#### Bytes and arrays of an event or a call

`event!` and `interface!` take a `CallBytes`, a `CallArray` of `Address`, `U256`,
`Bytes32` or of an `abi_struct!` of words, and an `abi_struct!` that has one of
these or such a struct as a member. There can be any number of them, anywhere
among the words:

```lean
event! SafeSetup (indexed initiator : Address) (owners : CallArray Address) (threshold : U256)
  (initializer : Address) (fallbackHandler : Address)

interface! ISignatureValidator {
  "isValidSignature(bytes,bytes)(bytes4)" view (data : CallBytes) (signature : CallBytes) : Bytes4
}
```

- They are arguments of the method that logs or calls, and are copied from the
  calldata. A list that a loop wrote goes through `logBytes` or `call`.
- A `CallArray Item` is a `Places Item.abi` in Lean, as the method that sends it has
  it, and a struct with a tail is an `Order`:

  ```lean
  interface! IZone {
    "authorizeOrder((address,(address,uint256)[],bytes))(bytes4)" (order : Order) : Bytes4
  }

  let answer ← IZone.authorizeOrder zone order
  ```

- An address or a narrow number that is none reverts with no data, as in
  Solidity. Those of an array are read before the copy, in a loop. A `Query` has no
  loops, so a `view` method takes no array with one.
- An array of elements with tails, as `Order[]`, has no form. Write it as said
  [above](#bytes-and-arrays-that-a-method-writes).
- `Bytes4` is a `Bytes32` in Lean, with zeros behind the first four bytes. A
  value or an answer with anything else there reverts with no data. It is a name
  of these declarations alone: elsewhere `Bytes4` is `Tarn.Surface.Bytes4`, another
  type, where that namespace is open.
- None of them can be `indexed`, and an `error!` takes none.
- An answer may be one of these too, see
  [Answers with structs and lists](#answers-with-structs-and-lists).

[tests/encode](../tests/encode/README.md) has the events and calls of a Safe, and
[tests/zones](../tests/zones/README.md) those with structs and lists in each other.

[tests/dynamic](../tests/dynamic/README.md) has more of these, `getOwners` of a
Safe among them, and what they cost beside Solidity.
[tests/pieces](../tests/pieces/README.md) has the pieces, the replies and a page
of a linked list, [tests/stacked](../tests/stacked/README.md) the lists that
are open while a turn does other things,
[tests/pair](../tests/pair/README.md) the loops whose turns write two lists and
[tests/lists](../tests/lists/README.md) those with other loops in their turns.

### Tables of constants in a stateful contract

A contract with `Tx` reads a `table!` with `Core.tableGet`. Import
`Tarn.Surface.Table`:

```lean
import Tarn.Surface.Table

table! alphabet : Array Nat :=
  ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.map Char.toNat).toArray

@[external "letter(uint256)(uint256)"]
def letter (x : U256) : Tx U256 := do
  return .ofNat (← Core.tableGet alphabet (x &&& 63).val)
```

The build puts the table behind the code, each entry as wide as the largest one
needs, and a read is one CODECOPY. An index past the end reverts with
Panic(0x32). A mask by less than the length, as here, needs no test. A comment
before `table!` starts with `--`, since the command takes no doc comment.

The table is part of the code that the theorem is about. Tarn puts it into no other
account, so `external_rom` is for stateless projects. In a contract over the limit
of bytes, a method that reads a table stays in the router, and so does the table.

[tests/tables](../tests/tables/README.md) has tables of three widths, read in a
loop, before a hash, while a list is written and in a constructor.

### Structs in storage

`struct!` declares a struct that lies in storage, as the value of a mapping or
the element of [an array](#arrays-of-fixed-length-in-storage).
Its fields are `Bool`, `Address`, `Bytes32`, `U8` to `U256` and `I8` to `I256`,
packed as Solidity packs them:

```lean
struct! Market {
  totalSupplyAssets : U128,
  totalSupplyShares : U128,
  lastUpdate : U128,
  fee : U128
}

struct! Position { supplyShares : U256, borrowShares : U128, collateral : U128 }

storage! Morpho {
  owner : Address,
  position : Mapping Bytes32 (Mapping Address Position),
  market : Mapping Bytes32 Market
}
```

Each field has its own getter and setter, and there is none for the struct as a
whole:

| Write | For |
| --- | --- |
| `Morpho.market.fee.get id`, `Morpho.market.fee.set id x` | One field |
| `Morpho.position.collateral.get id user` | One field, two keys |
| `let m ← Morpho.market.at id`, then `Market.fee.getAt m` and `Market.fee.setAt m x` | Several fields of one struct: the hash is taken once |

`m` has the type `At Market`. The slot as a number, or the handle of another
struct, does not take its place. For a Spec, `Market.fee base` is the slot of the
field in a struct that starts at slot `base`, and `tx_storage` in a `simp` list
opens all these names, so that none of them has to be listed:
`simp only [supply, tx_storage, tx_wp, tx_frame]`.

Two fields in one slot, read or written one after the other, take one SLOAD and
one SSTORE. A write stays where the frame may still revert before the next
one, so compute the new values first and set the fields after that. Setting a
field narrower than 256 bits reverts with no data if the value is too large.

`Morpho.layout` is the text of `storage.lock.json`. Commit that file, and state
`theorem layoutLocked : Morpho.layout = include_str "../storage.lock.json" := rfl`
in `Statements.lean`: a declaration that moves a field then fails to build. Keep
to `rfl` there. `decide +kernel` compares the text byte by byte, and its memory
grows faster than the text: 0.7 GB more for 405 bytes and 2.6 GB more for 810.
With a struct the file has version 2 and lists for each field its slot in the
struct, its first bit and its width. With an array it has version 3
and for each its `length` and its `stride`, the slots from one element to the
next. Without either it is version 1, as before.
`tarn audit` compares the file with the layout of the source and prints its hash.
It takes that line as it is above, and no other `include_str` in `Statements.lean`
or a generated module. A `storage.lock.json` needs the theorem, and Main and what
it imports then have one `storage!`.
[tests/market](../tests/market/README.md) has the structs of Morpho Blue and a test
that solc puts each field in the same place.

### Arrays of fixed length in storage

`Vector T n` in `storage!` is Solidity's `T[n]`: `n` elements one after another,
each a word or a struct of `struct!`. The length is a number:

```lean
struct! Observation {
  blockTimestamp : U32,
  tickCumulative : I56,
  secondsPerLiquidityCumulativeX128 : U160,
  initialized : Bool
}

storage! Pool {
  index : U16,
  observations : Vector Observation 65535,
  weights : Vector U256 8
}
```

| Write | For |
| --- | --- |
| `Pool.weights.get i`, `Pool.weights.set i x` | One element. `i` is a `U256` |
| `Pool.observations.blockTimestamp.get i`, `.set i x` | One field of an element |
| `let o ← Pool.observations.at i`, then `Observation.initialized.getAt o` and `.setAt o x` | Several fields of one element: the index is tested once |
| `Pool.weights.len`, `.base`, `.stride` | The numbers of the declaration |

An index past the end reverts with `Panic(0x32)`, as in Solidity. A getter that
solc makes of a public array reverts with no data there. As in Solidity an array
starts a slot, and so does what follows it.

What these names mean is in [Field.lean](../formal/Tarn/Tx/Field.lean), under
`StorageVector`: element `i` starts at slot `base + i*stride`. For a Spec
`tx_storage` and `tx_wp` lead to that slot and to the two cases of the test, and
`StorageVector.apart` says that two elements share none.

Solidity puts several numbers of 16 bytes or less into one slot of an array.
`Vector` refuses those: a `struct!` with one such field has a slot for each, in
Solidity too. A `Vector` in a mapping, in a struct or in another `Vector` is
refused as well, and so is an array whose length changes.

[tests/vector](../tests/vector/README.md) has the ring of observations of Uniswap
V3 and what each access costs beside Solidity.

### Calls of other contracts

`interface!` declares the methods of a contract that you call. Each has its
signature, its parameters and its answer:

```lean
interface! IERC20 {
  "balanceOf(address)(uint256)" view (who : Address) : U256
  "transfer(address,uint256)(bool)" (to : Address) (amount : U256) : Bool
}

  let held ← IERC20.balanceOf token self
  let sent ← IERC20.transfer token receiver amount
  Core.req sent (Refused token)
```

The first argument is the address that is called. The selector is computed from
the signature, and the signature has to fit the parameters and the answer. The
call sends no value and all the gas, and is checked as Solidity checks it:

- A call that fails reverts with the bytes that came back.
- An answer that is shorter than a word, or no value of its type, reverts
  with no data. So does the call of a token whose `transfer` returns nothing.
- `Unit` stands for no answer, and one that comes is not looked at. The
  account must have code.
- A `view` method is a STATICCALL and works in a `Query` too.

An argument may be a struct of `abi_struct!` whose members are words, and
[bytes or an array](#bytes-and-arrays-of-an-event-or-a-call) of the calldata.
To continue after a failed call, pass success and failure continuations to
`tryCall`:

```lean
  IERC20.transfer.tryCall token receiver amount
    (fun sent => do ..)
    (fun data => do ..)
```

`data` is what the call reverted with. As with `try` in Solidity, an answer that
does not decode reverts and does not reach the second function. For a call with
value or less gas use `call` or `static` with `callData`, and read the answer with
`replyWord`.

#### Answers with structs and lists

An answer may be an `abi_struct!`, `CallBytes`, a `CallArray` or several values. Write
several as `A × B`, and an array in parentheses:

```lean
abi_struct! SpentItem { kind : U8, token : Address, id : U256, amount : U256 }

interface! IOfferer {
  "offered(uint256)((uint8,address,uint256,uint256)[],address)" view (id : U256) : (CallArray SpentItem) × Address
}

  let (items,owner) ← IOfferer.offered offerer id
  let mut total : U256 := 0
  for i in [0:items.count] do
    let item ← items.item i
    total ← total + (← SpentItem.amount.ofReply item)
```

- A word is a value, `owner` here. Any other answer is a place in the reply, and
  nothing is copied. `Item.id.ofReply p` reads a member of a struct, `items.item i` an
  element, `items.count` is the length, and an element that is a word is read with
  `uint256`, `address` or `bytes32`, as in `(← prices.item i).uint256`.
- `wordAt i` of `bytes` is the word at byte `i`. `bytes` of a reply are no argument of
  another call. `replyBytes` with `returnBytes` or `encoded` passes a whole reply on.
- A part is tested when you read it, as with a `calldata` struct in Solidity. An
  offset or a length past the end, or no value of the type, reverts with no data.
- The next call of any contract replaces the reply. Read what you need before it, or
  keep it in a list. In a loop that calls, read the answer in the same turn.
- A `view` method with such an answer is still a STATICCALL, but works in a `Tx` alone.

[tests/replies](../tests/replies/README.md) reads two lists of structs, a struct with a
list and `bytes`, a list of words and several values, beside the same in Solidity.

### Say what a method does

`tarn build` proves that the bytecode does what `Main.lean` says. What you meant
by it goes into `formal/Spec.lean`, as the
[tutorial](#4-prove-something-about-it) does for a counter. A claim has the
answers of other contracts, a condition on the call `cd` and the state `s` before
it, the method, and what holds of the result `out` and the state `t` after it:

```lean
theorem setFee_succeeds (bps : U256) :
    Tx.Succeeds .any (fun cd s => cd.static = false ∧ cd.sender = owner s ∧ bps.val ≤ 1000) (setFee bps)
      fun cd s out t => fee t = bps.val := by
  tx_spec [fee, owner]
```

[Tx/Claims.lean](../formal/Tarn/Tx/Claims.lean) defines five:

| Claim | Each call with the condition |
| --- | --- |
| `Tx.Succeeds allowed P x Q` | Returns, with `Q` |
| `Tx.OnSuccess allowed P x Q` | Has `Q` if it returns. It may revert instead |
| `Tx.Reverts allowed P x` | Reverts, with any bytes |
| `Tx.RevertsWith allowed P x e` | Reverts with exactly the bytes `e cd s` |
| `Tx.Keeps I P x` | Leaves the invariant `I` true, if it was, and if each contract it calls does |

A `View` or a `Query` goes in as `(liftM (feeOn amount bps))`.

A claim can say less than its name does. [Test/Tx/Claims.lean](../formal/Test/Tx/Claims.lean)
has a theorem for each of these:

- **A method that always reverts has every `Tx.OnSuccess` and every `Tx.Keeps`.**
  State a `Tx.Succeeds` beside each, with the conditions under which the call has
  to return.
- **Conditions that no call meets, and answers that no contract gives, prove
  anything.** Keep the condition to what a caller can check.
- **A write in a STATICCALL halts, and does not revert.** `Tx.Reverts` is false of
  it, and `Tx.Succeeds` needs `cd.static = false` for a method that writes.

#### What other contracts may answer

| `allowed` | The claim holds for |
| --- | --- |
| `.any` | Every answer, and any change of your storage meanwhile. Take it wherever the claim is true with it, and always where the method calls nobody |
| `Reentered dispatch` | A contract that changes your storage only by calls of your own methods. `import Tarn.Tx.Reenter` |
| `Locked lock` | A contract that leaves your storage as it is while the transient word `lock` is 1 |
| `Preserves I` | A contract that finds your state with `I` and leaves it so |

Each but the first is an assumption. [examples/vault](../examples/vault/formal/Spec.lean)
claims `deposit` under `Reentered dispatch` and proves in `token_keeps` what its lock
makes of that. [tests/std](../tests/std/formal/Spec.lean) claims `withdraw` under
`Locked lock`.

#### Prove it

`import Tarn.Tx.Spec.Auto` gives the tactics:

| Write | For |
| --- | --- |
| `tx_spec [fee, owner]` | The whole proof. In brackets go the definitions of your Spec and lemmas to rewrite with |
| `tx_spec [-callAsset]` | The same, and `callAsset` stays closed for a lemma of yours about it |
| `tx_spec?` | Also prints the steps, to put in its place |
| `tx_open` and `tx_close` | Its first and its last step by themselves: the method opened, and the goals closed that arithmetic can |

What it cannot close it leaves as a goal, with the conditions as `given_1`,
`given_2` and so on. It refuses a step that would bring `Classical.choice` in.

A loop needs an invariant: `Run.wp_forIn` in [Tx/Inverse](../formal/Tarn/Tx/Inverse.lean).
A call through `SafeERC20` needs `SafeERC20.wp_confirmed` of `Tarn.Tx.StdProof`, as
`withdraw_ends` in [tests/std](../tests/std/formal/Spec.lean) uses it. Two slots of a
mapping differ only if the hash has no collision there. That is a condition
of the claim and never assumed for you: see `Apart` in the vault.

#### Carry it to the bytecode

A claim about `setFee` is a lemma about a Lean function. `.runs` joins it with
`Verified.bytecode`, and the theorem that comes out is about `Verified.code`:

```lean
theorem deployed_setFee (bps : U256) (cd : TxCall) (s : Own) (unpaid : cd.value = 0) (writes : cd.static = false)
    (byOwner : cd.sender = owner s) (small : bps.val ≤ 1000) :
    let input := External.input dispatch.methods[2] [.num bps.val] cd
    ∃ r, Runs input s Verified.code r ∧ r.wp .any fun
      | .returns out t => out = [] ∧ fee t = bps.val
      | _ => False :=
  have ⟨r, ran, ends⟩ := (setFee_succeeds bps).runs (fun _ => []) (Verified.bytecode _ s)
    (External.encoded_hit (m := dispatch.methods[2]) dispatch.distinct (List.getElem_mem _) [.word bps] (.inr unpaid) rfl
      (ABI.Arg.decode [.word bps]) rfl) ⟨writes, byOwner, small⟩
  ⟨r, ran, ends.imp fun
    | .returns .. => fun ⟨_, h⟩ => h
    | .raw .. | .reverts _ | .halts | .destroys .. => False.elim⟩
```

- `External.input m vs cd` is the call `cd` with the selector of `m` and the
  arguments `vs`, encoded as Solidity does it.
- `External.encoded_hit`, in [Tx/Spec/Encoded](../formal/Tarn/Tx/Spec/Encoded.lean),
  says that such a call runs that method. It takes the arguments as `.word x`,
  `.address a` and `.flag b`, so it is for methods without bytes or arrays.
- `dispatch.methods[2]` is the third method in the list of `tx_dispatch`.
- `fun _ => []` says how the result is returned: no word here, and
  `fun x => [x.val]` for a `U256`.

`.runs` is there for `Tx.Succeeds`, `Tx.OnSuccess` and `Tx.RevertsWith`. The
[vault](../examples/vault/formal/Spec.lean) has the same for a contract with
immutables, and for a call of which only the selector and the size are known:
`runtime_deposit`. The [guide on style](idiomatic-tarn.md#a-whole-contract) has the
contract that `setFee` is from, with this whole Spec.

#### Read it as an auditor

```sh
tarn audit --claim Spec.deployed_setFee
```

It prints what the theorem assumes, what its words mean, every definition that it
reaches and the axioms of its proof. The section `definitions` has the text of
each claim of `Tx/Claims`, and of `Runs`, `RunsBundle`, `Run.wp` and the
answers, where the theorem uses them:

```text
definitions (what the words of the claim mean, from files with the pinned hash)
  Tarn.Tx.Tx.Succeeds  Tarn/Tx/Claims.lean:27-29
  | /-- A call with `P` returns, and what it returns and leaves has `Q`. -/
  | def Succeeds (allowed : Allowed) (P : TxCall → Own → Prop) (x : Tx α) (Q : TxCall → Own → α → Own → Prop) : Prop :=
  |   ∀ cd s, P cd s → (x cd s).ends allowed (Q cd s) fun _ => False
```

That is from `Spec.setFee_succeeds`. The text is there only if the file has the
hash that `tarn` holds for it. A definition of an edited file, or one of your own
with the same name, is under `WARNING` with the others that you have to read. The
line `machine` says whether the theorem is about bytecode at all. `--strict-axioms`
also refuses a statement that names something of `Spec/Auto`, such as `Tx.slot`,
since no pin covers it: write the hash there, and prove the two equal beside it by
`rfl`, as `key_slot` does in the vault.

### See what a macro wrote

`tarn audit --expanded` prints each definition of your project that the entry
is made of, after all macros, with every implicit argument (`pp.explicit`), and
then the names of the library it uses. An `opaque` or an `axiom` is there with its
type (a `partial def` is an `opaque`), and a proof with its name. Name a definition
to start from that one:

```sh
tarn audit --expanded Locker.owner.set
```

It is long for a whole contract. Read `Locker.owner.field` there for the slot,
the offset and the size of a field, and a method for the order of its checks.
`tarn build` and `tarn audit` compute the selector of each method, error, event
and `interface!` stub again from its signature, in Rust, and refuse one that
differs.

### Export to Foundry

`tarn build` proves the runtime and the constructor and then writes three files
under `out/`. A project named `erc20` gets these:

| File | Contents |
| --- | --- |
| `Erc20.abi.json` | The standard JSON ABI: methods, constructor, events, errors, `receive` and `fallback` |
| `IErc20.sol` | The Solidity interface |
| `Erc20Deploy.sol` | A library whose `deploy(owner, amount)` creates the contract |

```solidity
import {IErc20, Erc20Deploy} from "./Erc20Deploy.sol";

IErc20 token = Erc20Deploy.deploy(alice, 1000);
vm.expectEmit(address(token));
emit IErc20.Transfer(alice, bob, 400);
```

- A `View` or `Query` method is `view`, a method with `@[payable]` is
  `payable` and any other is `nonpayable`. A payable `View` is `payable`,
  since Solidity sends no value to a view function.
- Events and errors are those that the entry or the constructor can reach.
- A parameter has the name it has in Lean. The interface leaves out the names
  of a method, an event or an error where one of them is a word that Solidity
  keeps, or stands for `_`. The JSON ABI writes `a0`, `a1` for a `_`.
- `deploy` takes the arguments of the function given to `tx_constructor`. A
  constructor written in another way gets `deploy(bytes memory args)`, which
  appends the bytes as they are, and is not in the JSON ABI.
- Each selector and event topic is computed again and has to be one that
  `tarn audit --summary` lists.
- A build removes the three files first, and writes none after a refused proof or
  with `--no-verify`. A project with `raw_entry = true` has no ABI to export.
- `tarn deploy <arguments>` checks the proof again, writes `out/Deploy.s.sol`
  over the library in `Erc20Deploy.sol` and runs it in Forge as a simulation.
  `--rpc-url URL --broadcast` sends it, with the signer among Forge's own
  options after `--`: `tarn deploy 41 --rpc-url "$RPC_URL" --broadcast --
  --account deployer`. To simulate against the state of a chain and send
  nothing, give the URL to Forge: `tarn deploy 41 -- --rpc-url "$RPC_URL"`. It
  uses CREATE and not CREATE2, so the address depends
  on the sender. It refuses if the source changed since the last build.

#### Say that a call succeeds

A theorem such as `transfer .. = .pure out t → ..`, a `Tx.OnSuccess` or a
`Run.wp` whose `.reverts _` arm is `True` says what a call that succeeds has
done. A contract that always reverts satisfies it. `tarn audit`, also with
`--summary`, warns when `formal/Spec.lean` has only such claims. For each
method, add a theorem that a call under stated conditions returns:
`Tx.Succeeds allowed P x Q`, `∃ t, transfer .. = .pure [1] t`, or a `Run.wp` whose
`.reverts` arm says when it may revert. The warning reads the text of that one
file, changes no exit code and does not check that every method has such a theorem.

#### What an export checks

An export is of exactly the bytes whose proof the build has checked. It
does not replay the proofs with `leanchecker --fresh`: run `tarn audit` for that.
`Verified.bytecode` covers the runtime and `Created.bytecode` the constructor.
Without a constructor the library creates the contract with an ordinary ten-byte
wrapper that returns the runtime, and no theorem covers that wrapper. Nor does
one cover the Solidity files. That a method's result has the types its signature
names is the author's claim. [tests/foundry](../tests/foundry/README.md)
uses all of this under `forge test`.

## Move constant tables out of the main runtime

Set `external_rom = true` under `[build]` in `Tarn.toml` to move packed literal
array lookups from inline CODECOPY to EXTCODECOPY. This saves main runtime
space at the cost of a cold account access on the first lookup. It requires
a live lookup and one main runtime without satellites. Use `tarn deploy`
to install the data contract and main runtime together.

The bytecode theorem assumes the exact ROM bytes at the address printed
by `tarn build`. To audit a deployment, fetch both runtimes at the same
block and run `tarn audit deployed.hex deployed.rom.hex`. See the
[ROM example](../examples/rom/src/Main.lean) for a table lookup.

Diagnostic `E018` asks for this setting. The bytes of an inline table can
look like a copy of another account's code, a 0x5b that leads to a 0x3c,
and then `Verified.copies` cannot hold. `tarn build` drops such a layout.

## Build and deploy a bundle

With the default settings, a contract that fits in 24,576 bytes stays in one
piece. If no single layout fits, Tarn looks for functions marked
`@[internal]` that can run in separate contracts. Calls from your client
still use the original Solidity ABI on Main.

These settings are optional. Put them in their own table in `Tarn.toml`
(or `tarn.toml`), after the top-level project settings.

```toml
[build]
split = "auto"
# max_contracts = 5
# max_module_bytes = 10500
# max_proof_weight = 1200
```

Writing `split = "auto"` enables `frames = "auto"` when you omit `frames`.
Projects that omit both settings keep the frames of their source, unless a
proved build finds [cheaper ones](#share-helpers-across-call-sites).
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
fit, so mark cold stages with `@[internal]`. A word helper can hash memory
or use `sha256`, `modexp`, `ecrecover` and `p256Verify`. Propagate failure by reverting, as in
[the precompile example](#call-an-osaka-precompile). A helper that needs
local failure handling must use `Precompiles.tryWord` explicitly.

An array project can also offload a helper that takes one bounded or fixed
`Array Nat` and returns that array with updated elements. Length must stay
the same. Hashes and precompiles can consume calldata slices at literal
offsets after the function ID and argument words. Use a constant length or
a length bounded by a literal mask, such as `calldataSlice cd 68 (x &&& 31)`.
The maximum end offset is 65,504. Keep dynamic offset decoding, validation
and resizing in Main. The planner keeps loop-nested array and slice calls local.

Include representative `[[test]]` cases. Tarn uses their call counts,
then runs the best cuts for each layout in revm. It may duplicate a
small shared leaf to turn external calls into local jumps. Satellites can
call later satellites in the manifest. Deployment starts at the end of
that list and finishes with Main. Tarn ranks passing bundles by CREATE2
deployment gas plus `optimizer_runs` times the weighted mean execution gas.
Without a workload it estimates execution from the call graph.
Run `tarn test --profile` to see module sizes, calls and gas. An **unexecuted cut** warning means the tests missed that call site.
Add a case that reaches it to measure its cost.

`tarn build` writes Main to `.tarn/out/<name>.hex`. A bundle also has
`sat_0.hex` and subsequent satellite files, creation code, `bundle.json`,
`<Name>Codes.sol` and `Deploy.s.sol`. Keep these files together. Run
`tarn audit` as usual. Each satellite gets its own proof. The theorem for
Main assumes the exact satellite bytes at each listed address. An audit
checks the local satellites even when you supply Main's runtime as an
argument. To check a live deployment, also compare `cast code` at every
satellite address in the manifest with its local runtime, or call the
library in `.tarn/out/<Name>Codes.sol` from a contract or a Forge script:

```solidity
TableSumsCodes.verify(main);
```

It compares `EXTCODEHASH` of Main and of each satellite, at the address that
Main calls, with the build, and reverts with `CodeMismatch(name, account,
pinned, expected, actual)` at the first that differs.
`verify(main, satellites)` also refuses a recorded satellite address that
Main does not call. The check speaks of the block it runs in.

`tarn deploy` checks the proof of the last build and simulates deployment in
Forge. A bundle has this script in place of the one Solidity contract. For a real
deployment, configure a Foundry signer such as `ETH_KEYSTORE_ACCOUNT` and
run `tarn deploy --rpc-url "$RPC_URL" --broadcast`. The chain must have
the standard deterministic deployment proxy. The script checks the proxy,
creation bytes and deployed code hashes and reuses matching contracts.

See [Automatic partitioning](design/auto-partitioning.md) for the protocol,
proof assumptions and reproducible benchmarks.

## Include application proofs in the audit

List public Lean theorem names at the top of `Tarn.toml`, before any
tables. The [CLZ example](../examples/clz/Tarn.toml) uses

```toml
theorems = ["scan_correct", "same_length"]
```

`tarn audit` builds the project modules under `src/`,
checks that each listed declaration is a theorem and prints its transitive
`#print axioms` report after kernel replay. Use qualified names for
namespaced declarations. Keep shared definitions in an imported module
when a proof lives in a separate file. The CLI embeds `Main.lean` in its
export. A listed theorem can also live directly in `Main.lean`.

Review each statement and its reported assumptions. Listing a theorem
does not make it a premise of `Verified.bytecode` or extend the compiler's
equivalence claim. The bytecode theorem has its own axiom check.

## Audit a deployment


Start from reviewed sources, pinned dependencies and a clean build directory.
Review the project before running it. Lean elaboration and Lake can execute
project code. The audit trusts your toolchain and the library you select.

```sh
tarn doctor
tarn build
tarn audit
cast code "$ADDRESS" --rpc-url "$RPC_URL" > deployed.hex
tarn audit deployed.hex
tarn audit "$(cat deployed.hex)"
```

Without an argument, Tarn reads `.tarn/out/<name>.hex`. Supply a file of
hex digits with an optional `0x` prefix or pass the `0x` string directly.
Use the runtime at the address of interest. Creation code includes a
constructor, and a proxy's runtime typically differs from its implementation.

A successful audit compares decoded bytes and SHA-256 with the length and
literal in `Verified.code`. It regenerates the proof, checks
`.tarn/Statements.lean` again even on a warm build, and replays the
entry and generated proof modules with Lean's `leanchecker`. The certificate
shows the `Verified.bytecode` statement, the exact axiom list
`[propext, Quot.sound]`, both tamper checks, and SHA-256 for each of
`Lang.lean`, `Plain.lean`, `Tx/Tree.lean`, `Machine.lean`, `Core.lean` and
`Check.lean`. Compare those file hashes against your reviewed checkout. The statement hash
covers the UTF-8 theorem header from `theorem bytecode` up to, excluding, ` := by`.
Record the runtime hash too, since the theorem names the code by reference.

The extra source scan checks Lean files under `src/` and the nine core
files for prohibited tokens such as `sorry`, `axiom`, `#eval` and `term_elab`,
the terms inside `s!"{..}"` and other interpolated strings included. It also
refuses what would change how a source is read, a parser attribute, the option
`doc.verso` or a header with `prelude` for example, and a string whose reading depends on the parser: bind
the term with `let` first. A word right after `#` has to be a command of Lean or
the library, so write `0#(w)` for a width `w`. A command or an attribute that runs
code of the project while Lean compiles or imports it is refused as well:
`simproc`, `register_option` and `@[init]` for example. `init` stays free as a
name.
For a stateful project it checks those under `formal/` and also the library's
`Tx/Actions`, `Tx/External`, `Tx/Calls`, `Tx/Answers`, `Tx/Run`, `Tx/ImageDef`,
`Tx/Recover`, `Tx/Query`, `Tx/Signed`, `Tx/Bundle`, and the two that only a Spec
reads, `Tx/Claims` and `Tx/Ghost`.
`Tx/Immutable` and `Tx/Constructor` define
elaborators and have only their pins. No statement names a definition of theirs.
This lexical check is separate from the transitive axiom check. The audit
queries `#print axioms _root_.Verified.bytecode` in `AuditReplay.lean` and
requires exactly `[propext, Quot.sound]`.

A single differing byte causes a nonzero exit with its zero-based offset,
both byte values and both digests. Check the address, chain, block, build
settings and source revision. If you've intentionally rebuilt the project,
inspect any changed statement and run `tarn build --proof-only` to refresh it before
auditing again. The supplied bytes never replace the local runtime.

### Carry the theorem to Ethereum's EthLib

`Verified.bytecode` speaks of Tarn's model of the EVM. For a stateful project
`tarn audit --ethlib` also states it on frames of
[EthLib](https://github.com/ethereum/EthLib), Ethereum's executable
specification in Lean, at Osaka or at Glamsterdam. Without the flag no command
needs EthLib.

```sh
tarn ethlib fetch        # once for each Tarn checkout, the only step that uses the network
tarn audit --ethlib
tarn audit --ethlib deployed.hex
tarn audit --ethlib --fork glamsterdam deployed.hex
```

After the usual audit it writes a Lake package to `out/ethlib/`, builds it and
replays `EthlibAudit` with `leanchecker --fresh`. The first run also compiles
EthLib. The module has these theorems about your entry:

| Theorem | What it says of a frame of EthLib |
| --- | --- |
| `refines` | With enough gas (`Funded`) it ends as the source does, reverts included |
| `succeeds` | With any gas, if it succeeds it did what the source does |
| `scanned`, `whole` | No run of the code reaches a closed STATICCALL but of ecrecover, which the kernel decides from the bytes. `whole` says it of the account's code, with what stands behind the checked bytes |
| `started` | Both of the first two, for a frame that starts with this code, without the premises `Matches` and `Discipline` |
| `settles` | Only for a code that calls ecrecover: a frame with enough gas for itself ends as the source does, or reverts without data because ecrecover did not run |

A closed STATICCALL has the gas operand 2^256 - 1, as `Tx.recover` and calls
of pinned code have. Of a code with `Tx.recover` the audit shows that it calls
address 1 and reverts without data where the call fails. `started` and
`settles` then have these premises:

- `native`: address 1 has no delegation at the call, and is ecrecover for the
  transaction. A simulation with overrides may do otherwise.
- `signs`: the chain function answers ecrecover as EthLib computes it.
- `Served`, only in the first half of `started`: ecrecover got its 3000 gas, and
  the call was not deeper than 1024.

What any other closed call answers is an assumption about the chain, so the
audit refuses such a code with the place of the call, and one with a gas operand
that is not the same constant on each path. In a call by `Tx.static` or `Query.static`,
pass `W - 2`, which forwards all gas too and makes the answer EthLib's. For the
others `tarn audit --ethlib=assume` writes
`refines` and `succeeds` alone, with the assumption as a premise. A code that
copies the code of accounts passes with the premise `blank`: the model's chain
function has none, so that EthLib answers each copy. Together with immutable
words that premise would contradict the theorem's own, and needs `=assume` too.
Code with shared blocks (from `opt = "size"`, `max_regress`, or EIP-170
code sharing) returns via dynamic jumps from the stack. That does not affect
analysis when nothing trails the runtime bytecode. With immutable words or an
embedded child contract after the runtime, the audit tracks those return
addresses just as it does for `Tx.recover`. The
premises above are only for a code that calls ecrecover. Where the audit cannot
follow an address it says so before any proof.

`--fork` takes `osaka`, which is the default and also goes by EthLib's name
`fusaka`, or `glamsterdam`. It has nothing to do with `fork` in `Tarn.toml`,
which only says what a deployed byte costs. Where the two differ, the audit
says so in one line. For Glamsterdam the package is `out/ethlib-glamsterdam/`
and the gas is EthLib's `StateGasMeter`: the state gas of EIP-8037 is paid from
the reservoir first, and from execution gas once that is empty. The theorems
have up to two more premises:

- `apart`: `msg.currentTarget ≠ SYSTEM_ADDRESS`, which is
  `0xfffffffffffffffffffffffffffffffffffffffe`. EIP-7708 logs transfers in the
  name of that address. The premise is true of every ordinary deployment.
- `small`: `init.len ≤ 49152` at each CREATE and CREATE2 of the frame. This is
  the model's `initLimit` at both forks. Glamsterdam itself halts only above
  131072 bytes. Where no run reaches either opcode the scan proves `small`, and
  the theorems do not ask for it. A factory keeps it as a premise, and so does
  `--ethlib=assume`.

A Spec that bounds gas with `Agree.wp_falls` or `Agree.wp_bound` also needs
`unspilt` there. It fails where an ordinary transaction, whose reservoir is 0,
fills a new storage slot, since that SSTORE spills into execution gas.
[These types](../bridges/ethlib/audit/glamsterdam/Erc20.lean) are what the
audit proves of an ERC-20.

There the scan also refuses a code that can reach DUPN, SWAPN or EXCHANGE
(0xe6 to 0xe8, EIP-8024). The model has no rule for them and Tarn emits none.

The audit writes the names of the entry and of the initcode that it embeds into
these theorems, so each part of them has to be ASCII letters, digits and `_`.

The summary lists what is assumed and what is not covered: the transaction
around the frame, how much gas is enough, ether sent by others, the
constructor, the code of created children and the other fork. The theorems depend on
`Classical.choice`, which comes with EthLib. `Verified.bytecode` does not.
[The bridge](../bridges/ethlib/README.md#what-the-premises-mean) defines each
premise.

#### Carry an invariant

The theorems above are about one frame, and about the answers of other
contracts they say nothing. An invariant of the storage needs more: whoever is
called may call back in. With `--invariant` the audit also proves that an
invariant of your Spec lasts through that in EthLib, as long as each call that
comes back in is one that the Spec covers:

```sh
tarn audit --ethlib --invariant SafeSpec.Safe.open_upheld
```

The name is that of a theorem as `--claim` takes it, which ends in
`Upholds ok I <entry>` ([Upholds](../formal/Tarn/Tx/Spec/Upholds.lean)):

- `I` is the invariant, a claim about storage and transient storage.
- `ok` picks the calls that keep it. `fun _ => True` is all of them. A contract
  with mappings often needs that the slots named by the calldata differ.
- `same`: `I` reads no more than the words of the storage.
- `plain`: no picked call makes a DELEGATECALL or a CALLCODE. `tx_plain` proves
  it of a method.
- `ends`: a picked call that starts with `I` ends with it, if each call that it
  makes with `I` comes back with it (`Preserves I`). `tx_vc` proves it method
  by method.

`open_upheld` in [SafeSpec](../tests/router/vault/formal/SafeSpec.lean) is a
short one. The theorem may have parameters, which stay in front. The audit
writes `EthlibInvariant.lean` beside `EthlibAudit.lean`, with two theorems:

| Theorem | What it says |
| --- | --- |
| `invariant_message` | A message of EthLib, whoever sends it, leaves `I` true of the contract's storage if it finds it so and each message to the contract inside of it, at any depth, is `Picked`. One that fails does too |
| `invariant_frame` | So does a frame of the contract that succeeds |

Nothing is assumed of the other contracts. The premises are about the messages
that reach yours, at any depth (`Picked`): each runs the audited code, `ok`
holds of the call that it is, and for a code with `Tx.recover` ecrecover is at
address 1. In that call the hash is EthLib's Keccak-256, so where `ok` asks that
slots differ, it asks it of real hashes. `Spares` says that the contract is
there and that the message creates none at its address. `--ethlib=assume` has no
such theorems, since its premises would be asked of every frame inside.

The audit prints the invariant's theorem and the one about messages. Read what
`ok` says there: one that holds of no call makes both empty. A Spec can show that
its predicate can be met. For Morpho Blue `sites_hold` shows it for one concrete
hash function, a toy (`parity`). That real calls meet it under EthLib's
Keccak-256 has not been evaluated, so that is for you to check of the slots of
your market and accounts.

The audit refuses a Spec that reaches a module of any package but yours, Tarn,
the bridge with its EthLib and the Lean toolchain, directly or through another
file. A macro of such a package could change what the theorem seems to say.

An audit takes one invariant. Several of one contract are best stated as one
structure, as `Solid` of [Morpho Blue](../benchmarks/morpho-blue/README.md) is.
Its module is replayed with `--fresh` on its own, beside the usual replay, and
then the two last modules over both.

### How the replay works

For a stateful project, `tarn audit` normally replays `Main` and its imports
first. It then checks the remaining modules in separate processes and reports
the first failure in import order. Set `TARN_JOBS=1` for serial replay. Tarn
uses the first positive value of `TARN_JOBS` and `CHECK_JOBS`, up to the
[automatic job limit](#large-contracts-and-memory). With neither set, it
uses that limit. When the checks require a single replay, the audit prints
why and runs `leanchecker --fresh Statements`.

For a stateless project, a normal audit checks the compiled theorem type and uses
`leanchecker --fresh AuditReplay` for the import closure. Run
`make check-smoke` for the parallel project suite and `make check` for
the examples. Smoke audits reuse the prebuilt library.

## Starting an example

Start with `tarn init` and change one handler and its `fn` tests together.
For a fold over a dynamic input, see [sum](../examples/highlevel/src/Main.lean).
For several methods sharing one runtime, see [StableSwap](../benchmarks/curve-stableswap/).
For paired scalar and packed implementations, see [SWAR](../examples/swar/).
Run `tarn build` and compare `tarn test --profile` on the same calls before
and after an optimization. Keep a separate implementation or known answers
to test the algorithm itself.

## Low-level Prelude

Existing kernels may import `Tarn.Prelude` and open `Tarn.Prelude`.
They use `Word` for a 256-bit lane and often take a `Call` explicitly.
`dispatch!` routes manually specified signatures to pure handlers and
`dispatchMay!` supports handlers that can revert. Use `@[external]` for typed ABI methods.

A raw entry can declare `signatures = ["add(uint256,uint256)(uint256)"]`
at the top of the manifest for client metadata and `fn` routing. Check
the actual decoder separately. Metadata alone does not enforce dispatch.
This distinction matters for [CLZ](../examples/clz/src/Main.lean) and
[ROM](../examples/rom/src/Main.lean), whose comparison harnesses supply
arbitrary four-byte prefixes.

The CLI normally generates `plain_kernel`. When maintaining a manual
declaration, `set_option tarn.deferKernel true in` before `plain_kernel f`
skips generation in the editor. Turn it off to reference `f.kernel` there.
Command-line builds still check the equation.

## License

Choose either the [MIT license](../LICENSE-MIT) or the
[Apache License, Version 2.0](../LICENSE-APACHE) for Tarn.
