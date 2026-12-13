# Your first Adder contract

With Rust, Cargo and [elan](https://github.com/leanprover/elan) installed,
run these commands from the Adder checkout. Lake uses the Lean version pinned
in `formal/lean-toolchain`. The initial toolchain download and library build
can take a few minutes.

```sh
cargo build --release -p adder
export PATH="$PWD/target/release:$PATH"
make lean
adder init sum
cd sum
adder test
adder build
adder profile
adder verify
```

Look for two passing calls with execution gas, a runtime at
`.adder/out/sum.hex`, and a certificate with the runtime's SHA-256.
The hex file contains the **runtime**. A deployment transaction also needs
creation code.

## Edit two files

`src/Main.lean` defines the entry point for Solidity's
`add(uint256,uint256)`.

```lean
import Adder.Prelude

open Adder.Prelude

def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  return [arg0 cd + arg1 cd]
```

`matchSelector cd sig n` checks the four-byte selector, zero call value and
at least `4 + 32 * n` calldata bytes. Extra bytes are allowed. A zero flag
makes `require!` revert with empty data. For a pure `Outcome`, use
`ensure flag (.returns [result])`.

`Adder.toml` names the output and the Lean declaration. The generated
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
`.adder/`. Keep your edits in the two source files.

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

## Expose two Solidity functions

Keep `entry = "add"` and replace the starter definition with this one.
The two routes implement `add(uint256,uint256)` and `mul(uint256,uint256)`.

```lean
def add (cd : Call) : Outcome :=
  dispatch! cd [
    (0x771602f7, 2, [arg0 cd + arg1 cd]),
    (0xc8a4ac9c, 2, [arg0 cd * arg1 cd])]
```

Each tuple gives a selector, minimum number of argument words and result
list. Use distinct selectors and the same result length on each route.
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

## Write a branch or a loop

Opening `Adder.Prelude` scopes the word operators to your code. `Word` and
`U256` spell Lean's `Nat`. The operators `+`, `-`, `*` wrap at 256 bits.
Use `&&&`, `|||`, `^^^`, `<<<` and `>>>` for bit operations. Comparisons
`<` and `==` work in guards and produce 0 or 1 in word contexts.
`argWord cd i` reads argument `i` starting at zero. `selector cd` reads
the selector alone. `calldataSlice cd offset length` uses byte offsets.

Start with the original two test cases for the following examples.
For a pure branch, replace the definition of `add` with this one.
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

## Find expensive array accesses

Run `adder build` followed by `adder profile`. The profiler executes
`.adder/out/<name>.hex` against every `[[test]]` in revm and checks each
expected return or revert. A missing runtime triggers a build. After
editing the source, rebuild so the `.spans` file matches your code.

The total includes execution gas for expected reverts. **Copies** counts
stack moves, pushes, pops and copy instructions. **Control** counts jumps,
destinations and exits. **Memory**, **Calls** and **Hash** track memory
operations, EVM calls and Keccak. **Compute** covers the remaining opcodes.
The five most expensive opcodes are ranked by total gas. For a single
identifiable loop, the profile also measures completed iterations.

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
For eligible calls it plans which functions to inline, re-exports the graph
and compares the two forms automatically.

Adder discards empty runtimes and anything over the EIP-170 limit of 24,576
bytes. Among successful candidates it minimizes
`200 × runtime bytes + optimizer_runs × estimated execution gas`, breaking
ties by size. The cascade pass can share hash prefixes and switch tails.
It replaces an existing winner only for a strictly lower cost.
The estimate prices structured loops at eight trips each.
The summary shows the model for one turn per loop. Actual gas varies by
input. The default is 200 calls. Use `adder build --runs 1000` for a one-off
override or `--runs 0` to favor size alone.

After changing the source, run `adder test`, `adder build`, then
`adder verify`. Verification checks the **existing** output against the
current source and builds if the hex file is missing. Adder selects the
straight-line witness, structured plan or array lowering proof and runs
Lake on `.adder/Statements.lean`. The theorem `Verified.bytecode` states
`Runs` or `Returns` for every call. Lean checks the exact axiom list
`[propext, Quot.sound]` and rejects two altered runtimes against the
instruction table. The printed SHA-256 hashes the decoded runtime bytes.

For array proofs, Adder switches to multiple Lake modules at 24 plan
segments or 4,096 runtime bytes. To split sooner, set
`proof_split_segments = 8` above the first `[[test]]` in `Adder.toml`.
The generator splits at declaration boundaries. The final theorem, axiom
check and tamper checks stay the same.

The theorem relates the code to your Lean function under Adder's EVM model.
It does not prove the intended business rules, gas sufficiency or physical
memory bounds. The model takes hashes and precompiles from the chain.

To exercise the complete project workflow from the Adder checkout, run
`cargo test --release --test project -- --ignored --nocapture`.
