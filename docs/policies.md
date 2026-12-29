# What Tarn promises, and where it stops

Three policies for users of Tarn and for auditors of its output. Each says what
is proved, what is only a rule of the generated code, and what stays with you.
The same text for contract authors is on the
[documentation site](https://sm-stack.github.io/tarn/reference/policies).

| Policy | In one line |
| --- | --- |
| [ABI input](#abi-input-canonical-calls) | `Verified.encodedCall` is about canonical calldata. `Verified.bytecode` is about all calldata. |
| [Gas and call depth](#gas-and-call-depth) | The model has neither. An open call may fail in the theorem, a closed one may not run out. |
| [Versions](#lean-tarn-and-the-pins) | One `tarn` goes with one library and one Lean. Another version may give other bytes. |

## ABI input: canonical calls

Every standard `@[external]` table has two theorems, and they answer different
questions.

| Theorem | Calldata | What it says |
| --- | --- | --- |
| `Verified.bytecode` | Any | The runtime does what the Lean entry does, decoder and reverts included |
| `Verified.encodedCall` | Canonical | The runtime gives your handler the arguments that were encoded |

Calldata is canonical if it is byte for byte what
[`SolidityABI.encodeCall`](../formal/Tarn/SolidityABI.lean) gives for the
arguments. The theorem takes this as `Canonical m vs`: the arguments fit their
types, they encode, and the call is shorter than 2^256 bytes. In a stateless
project the call carries no value. In a stateful one it keeps the value it has,
and the method has to accept it.

`Verified.encodedCall` says nothing of other calldata, nor of the arguments of a
method that a stateful table has as `raw`. The decoder has a defined answer for
other calldata too, and `Verified.bytecode` proves that the runtime gives it:

| Calldata | The runtime | Canonical |
| --- | --- | --- |
| The exact encoding | Runs the handler | Yes |
| Extra bytes after the encoding | Ignores them, unless your source reads the size or those bytes | No |
| A dynamic offset to another place past the head: a gap, another order, a shared tail | Reads the argument there | No |
| `bytes` with nonzero padding | Ignores the padding | No |
| A dynamic offset that is no multiple of 32 or points into the head | Reverts with no data | No |
| `bytes` whose last word is cut short | Reverts with no data | No |
| A word outside its type, such as an `address` of more than 160 bits | Reverts with no data | No |

An offset is counted from the start of its enclosing tuple, after the selector.
Solidity's decoder accepts an unaligned offset and `bytes` without padding.
Tarn's does not, so a caller that packs calldata by hand can meet a revert here.

What follows from this:

- **Different calldata can mean one call.** Do not use a hash of the raw
  calldata as an identifier or against replay. Hash the decoded arguments.
- **To accept canonical calldata alone, check it.** Nothing in the generated
  dispatcher does so. `SolidityABI.decodeCall` is the strict decoder for a
  Spec: it refuses what does not encode back to the same bytes.
- **For arbitrary successful calls** a stateless project has
  `Tarn.ABI.dispatch_sound`. It gives the method, its selector, zero call value,
  a complete head and the values that the decoder read. It does not say that the
  calldata was canonical.
- **A parser of your own has a wire format of its own.** An entry that does not
  use the ABI table gets no `encodedCall`.

Neither theorem compares Tarn's decoder with that of `solc`. The codec is tested
against Foundry's `cast abi-encode` by `make check-abi`.

## Gas and call depth

[Machine](../formal/Tarn/Machine.lean) says what the code does when it has the
means to finish. Gas, the limit of 1,024 nested calls, the limit of 1,024 stack
items and the cost of memory are not in it. No theorem of Tarn bounds the gas of
a call or says that some amount is enough.

If the frame of your contract itself runs out, the EVM discards what it did. The
theorem does not describe that run. What needs care is a callee that runs out
while your contract goes on. There the two kinds of call differ:

| | Closed call | Open call |
| --- | --- | --- |
| What it is | STATICCALL with 2^256 - 1 as its gas operand | CALL, CALLCODE, DELEGATECALL, and STATICCALL with any other gas operand |
| Written as | A precompile helper, a pinned satellite, `Tx.recover` | `call`, `static`, `interface!` and the like in a stateful project |
| The answer in the theorem | Computed by the model: the chain's precompile function, or the pinned code | Anything: any status, any bytes and, but for STATICCALL, any new state of this account |
| Callee out of gas | **Outside the model** | Covered, as a failed call |
| Depth limit reached | **Outside the model** | Covered, as a failed call with no data |

A theorem about an open call holds for every answer, so a failure for want of
gas or depth is one of its cases. In return it says nothing of what the callee
does. `W - 2` as the gas of `Tx.static` forwards all gas and keeps the call open.

A closed call is answered as if its callee had enough gas. On a chain the callee
gets at most 63/64 of what is left (EIP-150), so whoever sends the transaction
can make it fail on input for which the model has it succeed. Two rules keep
that from turning into a wrong result:

1. **A failed closed call reverts.** The source has to say so: Tarn refuses a
   precompile helper whose failure arm does anything else. Starving such a call
   gives a revert and no other answer.
2. **`Precompiles.tryWord` is the exception.** It lets a stateless source go on
   after a failed precompile. A caller can then force the fallback on valid
   input, and `Verified.bytecode` does not cover that run. Use it only where the
   fallback is right for valid input too.

The depth limit is hard to reach since EIP-150. After 1,024 calls that each pass
on 63/64, about one part in ten million of the gas is left, which is less than 2
gas of a transaction at the cap of 2^24 (EIP-7825). This is arithmetic and not a
theorem, and a chain with other limits needs its own.

The [EthLib bridge](../bridges/ethlib/README.md#what-the-premises-mean) puts gas
and depth back. For a stateful project `tarn audit --ethlib` proves `succeeds`:
whatever the gas, a frame that succeeds did what the source does. For ecrecover
it checks that a failed call ends in a revert, and `settles` names that end. It
refuses a code that can reach another closed call unless you accept the
assumption about its answer with `--ethlib=assume`. How much gas is enough is
not proved there either.

Test the gas you forward, as with any contract.

## Lean, Tarn and the pins

### What goes together

- **Lean is v4.36.0**, by [lean-toolchain](../formal/lean-toolchain). Tarn reads
  Lean's own terms and options, so no other version is supported, newer ones
  included. `tarn doctor` fails on another. `ELAN_TOOLCHAIN` overrides the file:
  leave it unset.
- **The `tarn` program and the Lean library are of one revision.** The program
  holds the SHA-256 of 29 library files, and of 59 more for a stateful project.
  `tarn audit` refuses a library that differs in one byte of them, a comment
  included.
- **Before 1.0 no version promises to keep another's output.** A release may
  change the source language, the statements, the pins and the bytecode. Its
  notes say what an author has to do.

Name the library by its full commit, `tarn_rev` in `Tarn.toml` or `rev` in a
stateful project's `formal/lakefile.toml`, and use the `tarn` of that commit.
`tarn init` of a release binary writes the commit that the binary was built from.
A `tarn` built from source writes the tag of its version, and a tag can be moved.
There, or where you wrote a tag yourself, put the commit it stands for in its
place before you deploy, or start with `tarn init <dir> --rev <commit>`.
The commit has to be in the history of `main` or of a release. `tarn` asks the
repository so once for each commit and keeps the answer in the library store.

### What can change the bytes

| Input | Can change the runtime |
| --- | --- |
| The Lean source | Yes. A comment or a lemma does not change the graph that is compiled. |
| The revision of Tarn | Yes, also where no pin changes: the optimizer has none |
| `optimizer_runs`, `[build]`, `[[test]]` and `[[profile]]` | Yes, in a stateless project |
| `optimizer_runs`, `fork`, `opt` and `join_after` | Yes, in a stateful project |
| `--runs`, `--opt` and `--fast` | Yes, for that build. Write lasting settings into `Tarn.toml`. |
| `-j` and `--opt-jobs` | Not meant to: ties are broken in a fixed order |
| `--trial-memory` and `TARN_TRIAL_MEMORY_MB` | Yes, where a trial needs more memory than that. The build then says `Search not complete`. |

No key sets how long Lean may take. A stateless build drops a layout when an
equation passes the kernel's limit. The limit counts work, not time, so a slow
or crowded machine keeps the same layouts. Only the source can change it, with
`set_option tarn.kernelHeartbeats`, stateless or stateful. Tarn does not promise the same bytes across
platforms.

A pin that changed does not mean that the bytes did, and equal pins do not mean
equal bytes. Pins say which definitions the theorem was read with.

### Reproduce a deployment

Keep these with each release of a contract: the source, `Tarn.toml`, the full
Tarn commit, the flags of the build if there were any, and the SHA-256 of the
runtime.

Keep the generated files too, and nobody has to repeat the search. In a stateful
project these are `out/`, `formal/Witness.lean`, `formal/Witness/` where there is
one, `formal/Witness.hex` and `formal/Creation.lean`: take the last lines out of
the `.gitignore` that `tarn init --tx` wrote and commit them. In a stateless
project archive `.tarn/out`.

With the `tarn` of that commit, in a clean checkout:

```sh
tarn doctor
tarn build               # with the generated files in place: tarn build --proof-only
cast code "$ADDRESS" --rpc-url "$RPC_URL" > deployed.hex
tarn audit deployed.hex
```

The audit compares every byte with the code in the theorem and replays the proof
in a fresh kernel. A pass does not rest on how the bytes were found. If only the
bytes differ, compare the inputs of the table above first. A difference says
that this build is not the deployed one. It does not say that the deployed code
is wrong, and nothing is proved of that code until an audit passes.

### Move to another version

A deployed contract needs no upgrade. Its theorem stays checkable with the
commit it was built with. To build the next release with a newer Tarn:

1. Change the program and the commit of the library together.
2. Run `tarn doctor`, `tarn build` and your tests.
3. Compare the size, the SHA-256 and the gas with the last release.
4. Read `tarn audit --summary` again, and what changed in the pinned files
   between the two commits. New pins mean that the trusted text has changed.
5. Run `tarn audit`. Treat other bytes as a new contract, with a new address.
