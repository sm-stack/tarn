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

## Write a branch or a loop

Opening `Adder.Prelude` scopes the word operators to your code. `Word` and
`U256` spell Lean's `Nat`. The operators `+`, `-`, `*` wrap at 256 bits.
Use `&&&`, `|||`, `^^^`, `<<<` and `>>>` for bit operations. Comparisons
`<` and `==` work in guards and produce 0 or 1 in word contexts.
`argWord cd i` reads argument `i` starting at zero. `selector cd` reads
the selector alone. `calldataSlice cd offset length` uses byte offsets.

Remove the wraparound case before experimenting with these different
functions. For a pure branch, replace the definition of `add` with this one.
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

## Choose and verify a runtime

During development, `adder build --fast` uses a small search and retries
with more stack moves if needed. Run `adder build` again before release.
It compares the fast and baseline layouts with several optimization passes.
For eligible calls it plans which functions to inline, re-exports the graph
and compares the two forms automatically.

Adder discards empty runtimes and anything over the EIP-170 limit of 24,576
bytes. Among successful candidates it minimizes
`200 × runtime bytes + optimizer_runs × estimated execution gas`, breaking
ties by size. The estimate prices structured loops at eight trips each.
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

The theorem relates the code to your Lean function under Adder's EVM model.
It does not prove the intended business rules, gas sufficiency or physical
memory bounds. The model takes hashes and precompiles from the chain.

To exercise the complete project workflow from the Adder checkout, run
`cargo test --release --test project -- --ignored --nocapture`.
