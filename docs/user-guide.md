# From a Lean contract to audited EVM bytecode

Adder is a language for verified stateless components. Use it to write a
verifier or math kernel and prove that its EVM runtime implements the Lean
function. The calling application manages persistent state.

## Five-minute quickstart

Write each Solidity method as a Lean function in `Adder.Surface`. Mark it
`@[external]` and return a `View`. Here is the entire `src/Main.lean` that
`adder init sum` creates.

```lean
import Adder.Surface.SurfaceAbi
open Adder.Surface

@[external]
def add (a b : U256) : View U256 := do
  return a + b
```

With Rust, Cargo and [elan](https://github.com/leanprover/elan) installed,
run the following from the Adder checkout.

```sh
cargo build --release -p adder
export PATH="$PWD/target/release:$PATH"
adder doctor
adder init sum
cd sum
adder ship
adder profile
```

Adder builds the required Lean libraries in `formal/` automatically through
Lake. The first toolchain download and build can take a few minutes.
`adder ship` runs `check`, `test`, `build`, `inspect`, `verify` and `audit`
in order. It stops on failure and leaves the artifacts locally. Deployment
is a separate step. Use `adder ship --fast` for a smaller layout search.

Check that both tests pass, the audit matches the runtime to `Verified.code`
and kernel replay succeeds. Use `.adder/out/sum.creation.hex` to deploy and
`.adder/out/sum.hex` to [check the installed code](#audit-a-deployment).
Run `adder export --sol` to produce `.adder/out/sum.sol` for Foundry.

## Check your tools

Run `adder doctor` from the checkout or a project directory. It reports
elan, Lean, Lake, Cargo, optional Forge and the resolved Adder library.
A missing required tool, mismatched Lean version or unresolved library
causes a nonzero exit. If Lean differs from the project's pin, run
`elan toolchain install leanprover/lean4:v4.36.0` for this release, put
`~/.elan/bin` first on PATH and check for an `ELAN_TOOLCHAIN` override.
Forge is only needed to run Foundry tests.

## Edit two files

Edit `src/Main.lean` and `Adder.toml`. The starter's `add` function takes
two unsigned 256-bit words. `View U256` means it can read the current call,
return one unsigned word or revert. All helpers in a `View` computation see
the same call. Bind a computation with `←` and a pure value with `:=`.

Adder derives `add(uint256,uint256)` from the Lean declaration. The wrapper
checks the selector, zero call value and a complete two-word head. Short
calls, unknown selectors and value transfers revert with empty data.
Trailing bytes are allowed. The same signature supplies the JSON ABI,
test routing, fuzz inputs and Solidity interface.

The starter manifest below uses a relative `adder_path` for a project
immediately inside the checkout. `adder init` writes the checkout path for you.

```toml
name = "sum"
entry = "add"
optimizer_runs = 200
adder_path = ".."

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

Run the CLI beside the manifest. Adder generates a Lake package, compiler
graph, proof inputs and statements under `.adder/`. The default limits are
64,000,000 heartbeats, a recursion depth of 65,536 and 30 seconds per kernel
equation. Override `max_heartbeats` or `kernel_seconds` above the first table
only when needed. Omitting `entry` lets the CLI name the generated dispatcher
`contract.entry`.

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

## Test a boundary

Append this case to `Adder.toml` and run `adder test` again.

```toml
[[test]]
name = "wraps at 256 bits"
fn = "add"
args = ["0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", 1]
returns = [0]
```

The `fn` field selects a method by name. Adder prefixes its selector to
the arguments, encoded as 32-byte big-endian words. Use quoted decimal
or `0x` strings for large values. Set `value = 1` to send one wei. Give exactly one expected result,
either `returns` as a list of words or `revert` as hex bytes. An unexpected
status or payload fails the command.

`adder test` builds fast code under `.adder/test/` and runs it in revm
under Osaka rules. Each gas figure excludes intrinsic transaction gas.
Your selected build in `.adder/out/` stays intact.

### Load complete calldata

Save the complete input, including any selector, in a project-relative
file. For example, run `cast calldata "add(uint256,uint256)" 2 3 > add.hex`
from the project directory. Use it in either kind of case.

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
in `.adder/out/` when available. Keep explicit known-answer tests for these calls.
Bound user-controlled loops and allocations before executing them. A revm
halt fails the run.

## Infer a Solidity interface

Omit `entry` in `Adder.toml` and keep one `@[external]` declaration for
each method. Replace the starter source with the following.

```lean
import Adder.Surface.SurfaceAbi
import Adder.Surface.Checked
open Adder.Surface

@[external]
def add (a b : U256) : View U256 := do
  return a + b

@[external]
def less (a b : I128) : View Bool := do
  return decide (a < b)
```

The unqualified Lean names give the Solidity names. Adder dispatches both
selectors in one runtime. An optional leading `[CallCtx]` supplies context
to pure calldata helpers and adds no ABI argument. Keep the two `add` tests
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
on signed values. Arithmetic wraps to the lane width and sign-extends the
result. The `.val` projection exposes the underlying unsigned word.

For example, `127 + 1` gives `-128` on `IntN 8` and `128` on `I128`.
On `I128`, adding one to 2¹²⁷ − 1 gives −2¹²⁷. Checked signed addition
in Solidity and Vyper reverts on overflow. If your protocol requires a
revert, check the bounds explicitly before adding. Use `evmPanic! 0x11`
for Solidity-compatible arithmetic panic data.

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

### Mix static and dynamic results

Methods returning fixed words can share a runtime with methods returning
calldata slices. A single `BytesSlice` or `CallArray U256` result can refer to the original
calldata. The encoder supplies the ABI offset, length and padding. For a
five-byte `bytes` result, the three words contain 32, 5 and the five
left-aligned bytes followed by 27 zero bytes. Keep
subranges inside the decoded input. See the [mixed results](../tests/fixtures/mixed-returns/src/Main.lean)
and [round-trip tests](../tools/bench/src/fixtures.rs) for supported shapes.

## Write typed contracts

### Sum a bounded array

```lean
import Adder.Surface.SurfaceAbi
import Adder.Surface.Checked
open Adder.Surface

@[external]
def total [CallCtx] (xs : CallArray U256) : View U256 := do
  require! xs.len <= 64
  let mut acc : Nat := 0
  for i in [0:xs.len] do
    acc := Adder.wadd acc (xs.get i).val
  return Checked.Operand.pack acc
```

`[0:xs.len]` excludes its upper bound. Keep the loop state in a `Nat` lane.
`Adder.wadd` wraps at 256 bits and `Checked.Operand.pack` converts the
result to `U256` without an overflow check. The ABI head for `total([2,3,5])`
contains an offset of 32. The tail contains the length and three values.
Test with `fn = "total"`, `args = [32, 3, 2, 3, 5]` and `returns = [10]`.
The [sum example](../examples/highlevel/src/Main.lean) uses `xs.foldl` for
the same reduction without a length cap.

Use `View.foldRange lo hi init step` to pass the index and accumulator to
a helper that can read calldata or revert. `View.mapRange n f` collects
the results for indices zero through `n - 1`. For scratch memory use
`let mut a := Array.replicate n 0` followed by `a := a.set! i x`.
Keep the updated array and bound the allocation before the loop.

### Checked arithmetic and failures

```lean
import Adder.Surface.SurfaceAbi
import Adder.Surface.Checked
open Adder.Surface

@[external]
def splitAmount (amount count : U256) : View U256 := fun _ => do
  if count == 0 then revertString! "empty group"
  Checked.div amount count
```

The `fun _ => do` form runs the checked operations with the call already
supplied. Here the function ignores that call and uses only its arguments.
`require! condition` reverts with empty data when the condition is false. `revertString!` encodes a
literal as Solidity `Error(string)` with the UTF-8 byte length and ABI
padding. For a helper taking explicit failure bytes, use `stringPayload "empty group"`.
`evmPanic! 0x11` emits `Panic(uint256)` with the given code.

Inside that block, use `← Checked.add a b`, `Checked.sub` or `Checked.mul` for unsigned overflow
and underflow checks (panic `0x11`). `Checked.div` and `Checked.mod` reject
a zero divisor (panic `0x12`). These operations accept `U256` or word-valued
`Nat` operands. A failed bind stops the computation with its revert bytes.
Ordinary `U256` addition, subtraction and multiplication wrap modulo 2²⁵⁶.
Ordinary division and remainder by zero give zero, even though Solidity
reverts on those operations inside an `unchecked` block.

### Hash calldata

```lean
import Adder.Surface.SurfaceAbi
open Adder.Surface

@[external]
def commitment (owner : Address) (data : BytesSlice) : View Bytes32 := do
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

Use `@[external]` for standard ABI calls. A protocol that defines its own
wire format can use a named `View` entry in `Adder.toml`. Set `entry` to the
function name and test complete packets with `calldata_file`. A raw entry
must enforce its own value, selector and size rules.

### Walk a packet with Cursor

```lean
import Adder.Surface.Cursor
open Adder.Surface Adder.Surface.View

def packet : View (List Nat) := do
  let (count, pos) ← Cursor.u16 0
  let ((off, len), pos) ← Cursor.takeBytes pos count 1024
  Cursor.requireEnd pos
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
import Adder.Surface.Packed
import Adder.Surface.ByteSwap
open Adder.Surface Adder.Surface.View

packedLayout! Header [n : u8, group keys : 2 * 4, group rows : n max 3 * 16,
  tag : le32, tail : be32] exact

def firstRow : View (List Nat) := Header.parse fun h => do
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
import Adder.Surface.Buffer
import Adder.Surface.Table
open Adder.Surface

buffer! State [valid : 1, point : 4, cache : 128]

def mark : Array Nat := State.set State.zeros State.valid 1

table! twiddles : Array Nat :=
  (Array.range 256).map fun i => (11^24 % 12289)^i % 12289
```

`buffer!` assigns word offsets in one flat array. `State.size` is 133 and
`State.point 3` is slot 4. `State.get mark State.valid` returns 1. Pin a field
with `cache : 128 @ 8` when a protocol requires an offset. Adder rejects
overlaps and zero widths. The caller must still keep indices within each
field, even when a larger index fits the whole array.

`table!` evaluates a closed array expression at elaboration time. Entries
must fit in 256 bits and the array must have fewer than 2³² entries.
For a table named `twiddles`, Lean’s kernel checks the generated theorem
`twiddles_eq` equating the literal array to the original expression.
The [ROM example](../examples/rom/src/Main.lean) uses these powers of
11²⁴ modulo 12289 and checks each index before lookup. The exponentiations
do not run on chain.

## Call an Osaka precompile

```lean
import Adder.Precompiles
open Adder.Surface

@[external]
def power [CallCtx] (a b m : U256) : View U256 :=
  fun _ => modexp a b m
```

The context supplies the chain oracle. An explicit `fun _ =>` lifts the
result of a context-dependent helper into the surrounding view. Use known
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

## Profile gas and code size

Run `adder build` followed by `adder profile`. The profiler executes
`.adder/out/<name>.hex` against the selected workload in revm and checks each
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

## Review what the compiler sees

Run `adder inspect` after changing a handler, an imported helper or a
macro. Compare the printed ABI with the interface your callers use.
Read the expanded entry and its dependencies, including generated guards
and return encoders. Check the reported axioms.

The **Safety notes (unchecked & wrapping)** section points to source
locations for operations such as unchecked reads and wrapping arithmetic.
For each read, find the guard that covers its whole span. For each wrapping
operation, establish a bound or confirm the protocol requires modular
arithmetic. Test the boundary on both sides. The list helps direct review.
An empty list does not establish safety, and a successful proof preserves
the behavior of the expanded program, including mistakes in that program.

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

The trial summary counts attempted and accepted optimization stages,
expected skips and internal compiler errors. An accepted trial can still
lose on price. Time limits and layout budgets can cause expected skips.
Use `adder build --strict-trials` or set `ADDER_STRICT_TRIALS=1` to fail
on internal errors such as a rejected proof, even if another plan works.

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
every case expects a revert. `adder profile` reports the measured workload. Fast builds skip this competition.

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

For `@[external]`, inspect the generated entry and the handlers
it calls. Compare selectors, decoding checks and return encoding with the
intended ABI. The [two layers of the specification](../README.md#how-it-is-trusted)
include the core semantics and the surface definitions used by the entry.
The surface macros and elaborators sit outside the specification
TCB. Review the terms they generate. The audit pins the three core files
and `Check.lean`. Review the surface library revision separately.

## Deploy from Foundry

`adder build` writes the runtime, creation code and standard JSON ABI under
`.adder/out/`. `@[external]` supplies the method signatures and return types.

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
`Array Nat` and returns that array with updated elements. Length must stay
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

Start with `adder init` and change one handler and its `fn` tests together.
For a fold over a dynamic input, see [sum](../examples/highlevel/src/Main.lean).
For several methods sharing one runtime, see [StableSwap](../benchmarks/curve-stableswap/).
For paired scalar and packed implementations, see [SWAR](../examples/swar/).
Run `adder ship` and compare `adder profile` on the same calls before
and after an optimization. Keep a separate implementation or known answers
to test the algorithm itself.

## Low-level Prelude

Existing kernels may import `Adder.Prelude` and open `Adder.Prelude`.
They use `Word` for a 256-bit lane and often take a `Call` explicitly.
`dispatch!` routes manually specified signatures to pure handlers and
`dispatchMay!` supports handlers that can revert. Older typed wrappers
use `@[abi]`. Prefer `@[external]` for new ABI methods.

A raw entry can declare `signatures = ["add(uint256,uint256)(uint256)"]`
at the top of the manifest for client metadata and `fn` routing. Check
the actual decoder separately. Metadata alone does not enforce dispatch.
This distinction matters for [CLZ](../examples/clz/src/Main.lean) and
[ROM](../examples/rom/src/Main.lean), whose comparison harnesses supply
arbitrary four-byte prefixes.

The CLI normally generates `plain_kernel`. When maintaining a manual
declaration, `set_option adder.deferKernel true in` before `plain_kernel f`
skips generation in the editor. Turn it off to reference `f.kernel` there.
Command-line builds still check the equation.

## License

Choose either the [MIT license](../LICENSE-MIT) or the
[Apache License, Version 2.0](../LICENSE-APACHE) for Adder.
