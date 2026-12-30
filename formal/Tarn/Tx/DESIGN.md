# Experimental stateful Tarn v2 · schema review

`Tarn.Tx` is an opt-in experiment. The proofs target the **gasless
Tx model**. The [EthLib bridge](../../../bridges/ethlib/README.md#phase-c-stateful-frames)
relates closed runs to Osaka execution after message setup, and a creation
message to the code and storage it leaves. The original
fixtures check hand-assembled runtimes against independent Lean programs. The
[transfer regression](../../../tests/tx/formal/Main.lean) and the
[ten-entry ERC-20](../../../tests/erc20/README.md) run the source
reader, Rust stack optimizer, certificate checker and manifest-based
`tarn audit` path together.

## Project interface

A [manifest](../../../tests/erc20/Tarn.toml) selects `kind = "tx"`, the project
name, the Lean entry and optionally optimizer runs (default 200) and `fork`
([what a byte costs](#a-schedule-for-each-method)). Put the
Lake package in `formal/`. Define the entry in Main and supply the composition
of the kernel checks in Statements. Run `tarn build [--runs N]` to generate
`out/Witness.hex` and the Lake inputs `formal/Witness.{lean,hex}`.
With `constructor = "create"` in the manifest it also writes
`formal/Creation.lean` and `out/Creation.hex`, see [Constructors](#constructors).
`immutables = n` says that `n` words follow the deployed runtime, see
[Immutable words](#immutable-words).
With `namespace = "Safe"` the two modules are `formal/Safe/Witness.lean` and
`formal/Safe/Creation.lean`, and so are their namespaces. One module can then
import the witnesses of several projects, as the bridge does. `Statements`
still has to define `Verified.code` and prove `Verified.bytecode`.
`tarn build --proof-only` checks the claim and `tarn audit --summary [module]` prints
selectors and event topics. `tarn audit [file|0xHEX]` additionally runs
[fresh replay](#replay-in-an-audit). The standalone `--tx` audit and inspection forms still work
inside the Lake package.

By default the manifest entry must be registered by `tx_dispatch`.
For a raw entry such as [accumulate](../../../tests/phaseb/formal/Main.lean),
set `raw_entry = true` in the manifest or append `--raw-entry` to the
standalone audit command. Audit reports `selectors not checked (raw_entry)`
for an unregistered raw entry. The opt-in cannot exempt a definition that
uses `Tarn.Tx.External.dispatch` or `Tarn.ABI.dispatch`, even through aliases.
Registered selectors and event topics are always checked.

Audit reads Main's transitive module list and checks resolved object paths
using Lake's standard `.lake/build/lib/lean` layout. Only scanned project
modules, toolchain modules under Init, Std and Lean, and modules from the
audited Tarn checkout are allowed. Each unpinned Tarn import must pass
the same frontend token scan as the dispatch closure test. Keep timers and
test builders in separate modules outside Main's imports.

An object path does not say which source Lake compiled, or with which
options. So the project's `lakefile.toml` may set only the keys listed in
`src/project/lakefile.rs`, with each `srcDir` inside `formal/`, and there may be
no `lakefile.lean`. Every package in a `[[require]]` or in `lake-manifest.json`
is held to the same keys, and the library to its own lakefile. The library
alone may come from git, and from its own repository. Audit also asks
Lake for the source of each module it reaches, which has to be the scanned
file and the only one of that name on Lake's source path. A package that needs
more, such as one over Mathlib, belongs outside `formal/`, as the bridges are.

`lean-toolchain` has to name the toolchain that the library pins, and is
compared before the first call of Lake or Lean: elan would fetch and run any
other. The check still assumes that the pinned toolchain as installed, the
variables of elan and the build environment are sound. Lake loads the library
at the `rev` that a project names as soon as it has fetched it, and GitHub also
serves commits of forks there, so read that `rev`. Lake takes objects under
`.lake` that match their traces without compiling them again. Remove `.lake`
from a tree that others built, and run untrusted projects in isolation.

The gasless proof starts after message setup. In the EthLib refinement of the
token, Matching, Separation and Enabled remain hypotheses. Exact agreement
also requires funding. Empty calldata with value reverts unless the entry names `receive`.

## Source tiers

| Source type | Permitted observations and effects |
| --- | --- |
| `Pure α` | Stateless computation in the existing `Call → May α` environment, with checked arithmetic and explicit failures |
| `View α` | Also read the frame, including block context, balance and storage |
| `Tx α` | Also write storage, append logs and perform open calls |

[Actions](Actions.lean) provides one-way lifts from `Tarn.Surface.Pure` to
`View` and from `View` to `Tx`. A view returns only `May α`. It has no
output frame, log channel or question. [View.preserves](Link.lean)
proves that lifting any view either returns the exact input frame or
reverts, for either value of `cd.static`. A lifted read sees all preceding
writes in the current frame. `View.caller` reads the immediate sender,
while `View.origin` reads the transaction origin. `View.blockhash` uses the
frame's ancestor lookup and `View.selfbalance` includes incoming value.

## Stateless and stateful side by side

| | Stateless | Stateful |
| --- | --- | --- |
| Source | `Pure α`: a `Call` to a value or a revert | `View α` and `Tx α`: a `TxCall` and an `Own` to a `Run` |
| Semantics | [Machine](../Machine.lean): `Runs cd own code (ended own out)`, where `out : Outcome` | The same `Runs cd pre code run`, where `run` is a tree that goes on at each `ask` for every answer |
| Compiler theorem | `Verified.bytecode`, for every `cd` and `own`, and `Verified.encodedCall` | `Verified.bytecode`, for every `cd` and `pre`, `Created.bytecode` for a constructor, and `tx_encoded_call` |
| Claim of a user | `OnSuccess`, `Succeeds`, `Refines`, `RefinesTotal` of [Spec](../Spec.lean) | `Tx.OnSuccess`, `Tx.Succeeds`, `Tx.Reverts`, `Tx.RevertsWith`, `Tx.Keeps` of [Claims](Claims.lean), or `Run.wp allowed run post` of [Answers](Answers.lean) |
| Its proof | `vcgen` with the `@[spec]` rules of [CoreSpec](../CoreSpec.lean) | `tx_spec`, or `simp only [f, tx_wp, tx_frame]`, see [Claims about a source](#claims-about-a-source) |
| From source to code | `Succeeds.runs`, `OnSuccess.returns` | `Tx.Succeeds.runs`, `Tx.OnSuccess.runs`, `External.encodedCall_wp` |
| Loops | `vcgen invariants` with a predicate of index, state and call, `forLoop_spec` | `Run.wp_forIn` with an invariant `I` and an exit predicate `Q`, where `I` has to survive answers |
| Errors | `error!` with `throw` or `require!`, claimed by `RevertsWhen` and its payload | `error!` with `throw` or `Core.req`, claimed in `post`, which ranges over `Resolved`: `reverts`, `halts`, `raw` and `destroys` |
| Assumed of the world | Hash, precompiles and `codeAt` in `cd.chain` | The same, the `allowed` answers and any `Pairwise` slots in the statement |
| Axioms of a user's claim | `Classical.choice` comes in with `Std.WP` | None beyond `[propext, Quot.sound]` without `Triples` |
| Audit | `tarn audit`, 29 pins | `tarn audit`, 97 pins, and the import closure of Main |
| Reading list | `tarn audit --claim Main.f`, `Spec.f` or `Statements.Verified.bytecode` | `tarn audit --claim Spec.f`, `Statements.Verified.bytecode` or `Statements.Created.bytecode` |

### What a claim says and rests on

`tarn audit --claim <Module.theorem>` is one command for both. The name is
the module and then the theorem, private or not, with its namespace. The
module's name need not be repeated if the namespace begins with it.

`closure` answers what an auditor has to read. It starts from the type of the
theorem and enters definitions, instances, inductive types with their
constructors and recursors, and the bodies of opaque constants. A theorem met
there gives its type and not its proof, which cannot change what is said. Each
module comes with its lines and with those that the constants stand on. A
module counts as pinned only if the hash of its file is the pin, so an edited
one is named as such. Every constant that is neither pinned nor Lean's is
listed under WARNING with its place and the constant that led to it. That
includes this library's own unpinned modules, such as Frame. An axiom or
opaque constant in the statement is named wherever it comes from.

`definitions` stands before `closure`, with the text of the few definitions that carry
the meaning of a claim: those of `Claims` and, by name, `Runs`, `Run.wp`,
`Resolved`, `Preserves`, `Leaves`, `Locked` and `Reentered`. It has only those that
the closure reaches in a file with the pinned hash, so a definition of the same
name in a project or an edited file is never shown as the library's.

`axioms` enters every proof under the theorem and does not take the list that
an object file carries for `#print axioms`. What is not allowed is an error
and not a warning. The allowed set decides, since Lean 4.36 mints an axiom of
its own for each `native_decide`. `Classical.choice` is reported either way,
allowed for a user's claim and refused for one in `Verified` or `Created` or
under `--strict-axioms`.

Those claims are refused for three more reasons, which the report of a user's
claim only names. One is a pinned module whose file is not the pinned one,
anywhere among the imports: an edited macro or elaborator changes what a
statement says and leaves no constant in it. The second is a constant of the
statement in a module of the library that has no pin. A proof may use such
modules. The third is a toolchain that is not the library's: the version that
`lean` prints and the package's `lean-toolchain` both have to match.

A package with a module `Lean`, `Init` or `Std` of its own, as source or as an
object file, is refused before anything of it is loaded: the report is made by
Lean code that imports the toolchain's. A file that begins with `module` keeps
the bodies of its definitions and its private lemmas from those who import it.
The report reads the private part of its object file and enters both.

The command loads modules as data and replays no proof. It cannot tell whether
an environment was filled past the kernel, which `leanchecker --fresh` does.
It lists what is to be read and does not judge whether it says what was meant.

## External methods and typed actions

Import `Tarn.Tx.Dispatch`. See the [explicit](../../../tests/tx/formal/Api.lean)
and [inferred](../../../tests/phaseb/formal/Api.lean) signatures. Use
`@[external, payable]` to accept value. By default a selected method
rejects nonzero value. Unknown selectors and short calldata revert.
`tx_dispatch dispatch [update, query]` builds a table for the shared
`ABI.dispatch` interpreter and specializes it to ordered binds. The
kernel checks the specialization and `dispatch.run_eq`. The final
[proof](../../../tests/ApiProof.lean) uses `tx_segments` and
`tx_encoded_call` to relate the same runtime to the source table and
canonical Solidity calls, with arbitrary initial ownership and static flag.

`storage!` supplies `.get` in View and `.set` in Tx for whole-slot
`U256`, `Address` and `Bool` values. Nested `Mapping Address` and
`Mapping U256` keys are applied from the outside in. Addresses read the low 160 bits.
A Boolean reads true for the word 1 and writes 0 or 1. Raw base slots
and paths remain available to specifications. `event!` supplies
`.emit` with typed fields in declaration order. The signature includes
all fields, and the export has the names of the parameters. Up to three indexed words follow topic0, and the remaining
zero to seven words occupy consecutive 32-byte memory slots. From a
fixture's `formal/` directory, `tarn audit --summary --tx Api` compares each
elaborated topic with Rust Keccak of its signature. Omit `Api` for `Main`.

`Core.req` and `if` take comparisons with `<`, `≤`, `>`, `≥`, `=`
and `≠` of two `U256`, two `Address` or two words, joined by `¬`, `∨` and `∧`, or by `!`, `||` and `&&` as flags. The
graph tests one word for the whole condition, so both sides of an `∨` are
evaluated. [Link](Link.lean) has one rule for all of them, `Test.words`.
A condition also takes:

- two flags that are compared with `==`, `!=`, `=` or `≠`, as EQ of two words
  of 0 or 1 (`flag_same` in [SignedLink](SignedLink.lean)). A comparison with
  `true` or `false` is the other flag or its negation, with no EQ;
- one of two flags or of two tests that an `if` picks, also below `!`, `||` and
  `&&` (`flag_pick`, `test_pick`). It is the choice of
  [below](#values-chosen-by-an-if), so both sides are computed;
- what is decided before the call, as `true` in a helper that one caller gives a
  constant. It leaves no node: `Core.req true` is nothing, and `Core.req false`
  is the revert (`req_on`, `req_off`).

Any other condition, such as a `match` on a flag, is refused by name.
[tests/flags](../../../tests/flags/README.md) runs each of these, also in one
turn of a loop.

`old < limit` on two `U256` is `old.val < limit.val` by definition, and
`old = limit` by `Word256.eqVal`: equations in `Link` that the normalization
uses, so a source written with `.val` reads as before. An `Address` compares in
the same way. Its `DecidableEq` is in [Schema](Schema.lean), beside `storage!`.

### Checked arithmetic

The operators on `U256` have no instance for `Tx`. They elaborate to the `May`
of ordinary functions and are lifted from there, into a `View`, a `Query` or a
`Tx`. `add_checked` to `mod_checked` in `Link` say that this is
`Surface.Checked`. `+` and `-` are read as a guard `Flow.require` with
`Panic(0x11)`, and `mul`, `div` and `mod` give what is read of the others:
the wrapping word, bound once by `Link.named`, and a test whose other side is
`Link.abort` with `Panic(0x11)` or `Panic(0x12)`. That is what an `error!` of
one word is, so no effect, no rule of the checker and no part of `Flow` was
added for them. A literal operand other than zero leaves out the test for
zero, and an operation on two literals is its result.

### Signed words

`I8` to `I256` are `IntN` of `Surface/Types`: a word that holds the number in
two's complement, extended to 256 bits. Its operators and comparisons are those
of ordinary functions, `signedAdd` to `signedMod` in `Surface/Checked`.
[Signed](Signed.lean) adds to what a statement reads the names of the types,
`ofInt` for a constant, `neg`, the casts, which revert with no data where the
number does not fit, and `IntN.field`, a field of a storage word. That field is
SHL and then SAR, and `signExtend` is too: SIGNEXTEND has no rule and needs none.

[SignedLink](SignedLink.lean) says what is read of each operator. The result
is a word bound by `Link.named`, extended from the width of the type, then a
test, and `Link.abort` with the panic on its other side. A constant leaves out
what it answers: `x / -60` has no test at all, and `x * -3` none for the least
number times -1. For `I256` the extension is the word itself. These theorems
and the bounds beside them are about words. None says what the word is as an
integer, and that the definitions are Solidity's is compared with solc by
[tests/foundry](../../../tests/foundry/README.md), not proved.

`Scalar.int` in [External](External.lean) is an argument with a sign. The code
tests it with one comparison, `x + 2^(bits-1) < 2^bits` modulo 2^256.
`Scalar.uint` is a `uint16` to `uint248`, by the field decoder that `uint8`
has: a word of 2^bits or more reverts with no data.

A method that returns one `U256` can say `(uint8)` to `(uint248)` in its
signature. `tx_dispatch` then puts `Core.req (x ≤ 2^bits-1) []` between the
method and its word, which is the test that `event!` has. It is in the table,
so in the statement, and `narrows_methods` in
[Signed](../../Test/Tx/Signed.lean) says what it means without the macro.

### Values chosen by an `if`

`let x := if p then a else b` between two words, addresses or flags is no fork:
the graph of a method forks into arms that each end on their own. `Link.mixed`
writes it as `b ^ c * (a ^ b)`, where `c` is the test as a word of 0 or 1.
Both sides are computed, and neither can revert, since they are values. The
reader writes `a ^ b` one way round, so `if p then b else a` takes the same
word. A comparison that is returned or stored goes the same way, as SLT, LT,
EQ and ISZERO without a jump.

Two numbers go that way where each is below 2^256: the `val` of a word, a
constant or what `Word256.ofNat` cut. So a gas limit can be
`if payment = 0 then 2300 else 0`. `chosen` in [Reader](Reader.lean) has the two
bounds from the terms alone, so an `if` between a sum of numbers and another one
is refused.

### What reading a method took

`set_option trace.Tarn.reader true in` before `tx_dispatch` prints a line for each
method: the steps of simp, the nodes of the term that is left, whether it
was read again without joins, and each `let` of a word that was written out at
its uses because what follows has no type with a name in its place. Such a
`let` makes the term longer, and the time to read it. The count of nodes is of the
Lean term with equal parts taken once, and not of the graph.

### Words that a `let` names

In an action, `let x := v` of a `U256`, a word below another bound or an `IntN`
is read as `Link.named v` where `x` is used twice or more, counted after `v` and
what follows are simplified. A `v` that is a constant, a variable or already named
is written in its place. A row of lets that each use the one before twice so
grows with its length, where it doubled with each. A word that a helper returns
with `pure` is named by the same rule.

`Link.named` is an alias in the graph and costs no gas itself. It does put `v`
before what follows, where its writing out has it at each use. The optimizer
undoes that: it also lays out the graph with each word where it is first needed
([by first use](../../../docs/design/layout.md#a-name-is-no-place)). The search
that makes the lemmas of joins visits such a word before the fork it stands
over (`before` in [Tidying](Tidying.lean)).

An `Address` or a `Bool` is not named, since the name would cost its mask or its
test again. If a name does not type, the value is written out instead: that is
the reading without names, and the kernel checks whichever was taken.
`specializeTx` proves each step with a lemma beside it, the `kept_` ones in
[Reader](Reader.lean), so that the kernel need not unfold what follows.
[tests/names](../../../tests/names/README.md) has one in each place.

**Not named: a `let` in a plain function to a word.** A helper `U256 → U256` is
no action, and there is no step of `specializeTx` in it to hang a name on. Its
lets are written out when it is opened, so a long row there still doubles, until
Lean stops at its recursion limit. A helper that returns its word in `Tx`,
`View` or `May` is not affected.

### What a source leaves out

- **Helpers.** `tx_dispatch` and `tx_constructor` open the definitions of the
  same file that their methods use, directly or not. `helpers` in
  [Reader](Reader.lean) collects them: no theorem, type, instance or
  projection, no other method of the table, and no initcode given to `embed`,
  which the exporter finds by its name. A helper that calls itself and is an
  action is refused at the method that uses it. One of another module
  takes `tx_inline`, which is also how a library offers its own.
- **Limits.** `tx_dispatch`, `tx_constructor`, `tx_segments`, `tx_encoded_call`
  and `tx_deploys` run in `Read.withRoom`: `maxRecDepth` 16,000 and
  `maxHeartbeats` 4,000,000 or what the file has, if that is more. The last
  three also turn `Elab.async` off. The options of the file are as before when
  the command ends, so a theorem of its own that needs room sets its own.
- **Nodes.** The nodes of an entry with more than 1,024 are definitions of their
  own, `read.nodes0` and on, each with the next at its end. Lean's compiler goes about
  six calls deeper for every element of a list that is written out, so a list in
  one definition would reach the 16,000 at about 2,600 nodes. The body stays one term.
  `addRead` gives the compiler as many calls as the term has parts. The largest
  here, that of Morpho Blue, has 17,025 and needs 10,880.
- **Steps.** One run of simp has 1,000,000 (`maxSteps`), and no option of a file
  changes that. Each method has a run of its own, and the table one in which a
  method that was opened is an opaque `?arm xs`: its rules take one argument
  after another, and with the bodies in place each went through all of them.
  A last run for each method then puts the arguments in. So the limit is one
  on a method and not on the table ([Arms](../../Test/Tx/Arms.lean)).
- **Places.** `tx_dispatch` puts an error in a method at its name in the list.
  An error at column 0 of the command is one of the whole table.

The Tx adapter accepts static scalar arguments, `Bytes32` and a `uint8`
among them, and [arrays](#array-arguments) of `U256` or `Address`. It returns
either a `U256` or explicit ABI words. `abiString! "Tarn"` generates a literal
offset, UTF-8 byte count and right-padded words. The fixtures check those
bytes against `SolidityABI.encodeTuple` and Osaka. The reader keeps a selector tree with
one Ap per method and lowers all arms into the same graph. Each terminal
effect carries its own list of return words. Only intra-method joins
need to agree on live values. The encoded-call theorem relates the EVM to
the handler's word list.

`tx_dispatch entry [f, g] receive r fallback h` names what runs where no
method does. Either part can be left out, and the table can be empty where
one is there. [`route`](External.lean) is the statement: `receive` for empty
calldata, then the method the selector names, then `fallback`, which also
gets calldata shorter than a selector. `receive` takes any value, `fallback`
only with `@[payable]`. Both are `Tx Unit` or `Tx (List Nat)` without
arguments. Without them the rest reverts, empty calldata with value too.
The reader tests one key for each method, the selector with bit 32 set for
short calldata. `encodedCall` holds
with either part, `route_empty` and `route_miss` say when they run.

`raw f` in the list is a method that reads its calldata itself. The signature
gives the selector, with any types that Solidity has, and the table has
`method selector payable [] f`: it decodes no argument, so `f` takes none and
its own tests decide what is refused and with which bytes. The four bytes of the
selector and the value of a method without `@[payable]` are still the table's to
test. It is for a method that Solidity writes past its decoder too. The handler
of another method takes what the signature has, and a method without arguments
has no use for the word: both are errors. `Verified.bytecode` holds for every
calldata as for any method. `encodedCall` has no argument to speak of there: its
call is the selector alone. `tarn audit --summary` marks each raw method, and
`--claim` lists for `encodedCall` the selectors that decode nothing.
[tests/raw](../../../tests/raw/README.md) has two of them.

The reader takes the table as it is written, and the build may put it in another
order:
[`ask.rs`](../../../src/project/ask.rs) proposes one from the selectors and the
weights, `arrange` in [Asking](Asking.lean) puts the entry and its graph in it,
and the witness keeps it as `asks`. The rule has no key in `Tarn.toml`:

| Methods | Order |
| --- | --- |
| up to 5, of equal weight | that of the source |
| up to 5 with `[weights]`, and 6 to 13 | the cheapest by `byte_gas * bytes + runs * gas` of the source's, that by weight and halves, by a model of 22 gas for a test and 9.5 bytes for a fork. With `opt = "size"` no fork is worth its bytes, and only the weights move a method |
| from 14 | halves of the selectors down to leaves of three |

With `[weights]` the heaviest methods come first, as many as the model gains by,
and the others follow by halves. Moving a test costs no byte, so weights count
for any number of methods. So the order of the list still says what a call pays
in three places: a table that keeps it, where each method pays 22 gas for each
one before it, methods of equal weight that are asked for one after another, and
the up to three methods of a leaf. No build of the source's order is laid out
beside the new one, so `max_regress` does not bound what a method may cost
more than there. Of the calls in [the gas page](../../../docs/design/tx-gas.md#what-the-order-of-the-table-costs)
the first few of a list cost up to 68 gas more.

`Entry.Same` ties the entry in the new order, `asked`, to `read`, and everything
after it (`fused`, `tidied`, regions, blocks) starts from `asked`. The proof is
`asked_same`. `Tables.pairs` follows both tables, keeps what the comparisons
before a place say of the selector and refuses a place without a method unless
they rule out each method of the source. A comparison with any number is sound,
so nothing rests on the order of the selectors. That with 0 is an `iszero` of the
selector, in both tables ([tests/hybrid/zero](../../../tests/hybrid/zero/formal/Main.lean)). It gives the pairs of arms that
must be alike, and `same` checks one pair: the arm of `asked` is that of
`read` with its nodes moved, each node the same over the nodes moved. Large
arms have a declaration each.

The last method of a table without a fallback has no `method` mark in `read`
where it goes two ways, by an `if` or in a loop with a `break`: its ways have the
marks. In `asked` it has one, as every other arm, and so its block is one more to
name in a list after `states`. [Order](../../Test/Tx/Order.lean) puts such tables
in other orders, and [tests/hybrid/last](../../../tests/hybrid/last/formal/Main.lean)
is one that is proved and run.

A `fallback` stands once. The table is a `branch` whose ways without a method
are a `pass`, with the fallback after it. For the blocks `Entry.opened` gives
each such way the fallback, over the same nodes, and the ways lead to one block
by `goto`. A method that returns bytes or reverts with them has a `pass` after
them too. That one never runs, and `Flow.splice` puts nothing in its place. Where
the checker does not follow a new order the build says so in a line `[dispatch]`
and takes that of the source.

`External.encodedCall_wp` and `encodedRoute_wp` in [Cases](Cases.lean) join
`encodedCall` with a claim about the method: the runtime, called with the
encoding of the arguments, runs a tree whose every allowed path ends in the
postcondition. That the arguments encode (`Canonical`), that the selectors
differ (`Distinct`) and that the method takes the value stay hypotheses.

## Frozen v2 frame interface

| Type | Fields and meaning |
| --- | --- |
| `TxCall extends Call` | Inherit `data`, `size`, `value`, `chain`. Require `caller`, `static`, `self` and `blockCtx` explicitly. |
| `BlockCtx` | `timestamp`, `number`, `chainid`, `coinbase`, `basefee`, `prevrandao`, `gasprice`, `origin`, `gaslimit`, `blobbasefee` as `Nat`, plus `blockhash` and `blobhash`, both `Nat → Nat`, and `slotnum : Nat := 0` for SLOTNUM of EIP-7843 (Glamsterdam). No rule reads `slotnum` yet. |
| `Store` | Current address's `slot` and `temp` maps and `balance : Nat`. SELFBALANCE reads the current `balance % W`. |
| `Own` | Mutable `store` and append-only `logs : List Log`. `Log` carries topics and bytes, and no address: every log here was emitted by the current account. |
| `Question` | What a frame can ask: `call`, `callcode`, `delegate`, `static`, `create`, `gas`, `balance`, `codeSize`, `codeHash` or `code`. A call carries its gas operand, recorded and not interpreted, and the exact input bytes. |
| `Question.Answer` | `Reply` for the calls that can change the account, `Bool × List Nat` for `static`, `Created` for `create`, bytes for `code` and a `Nat` for the rest. |
| `Reply` | `failed data` resumes with the saved frame. `ok data store addedLogs` replaces account state after reentrancy and appends the child logs to the saved prefix. |
| `Created` | `failed data`, or `ok addr store addedLogs`. |
| `RunWith α` | `pure a own`, terminal `raw data own`, `reverts data`, `halts`, `destroys to own` or `ask q own k` with `k : q.Answer → RunWith α`. The `own` of `destroys` is the state before the transfer to `to`. |
| `EVM.State` | PC, stack, memory, `own` and the complete latest return buffer `ret`, initially empty. |

`Tx α = TxCall → Own → RunWith α`. Bind threads ownership through `pure`
and beneath a question's continuation. Revert and exceptional halt
discard frame effects. A failed child still supplies returndata. `From`
requires finite execution to the next node for **each** answer separately.
An unmodelled instruction or exhausted reflection budget supplies no proof.

[Machine](../Machine.lean) is one machine with every rule: `execute` runs one
instruction, `step` fetches it, and `segment` goes on to the frame's end or its
next question. Stateless theorems are stated with it too. It uses nothing of
[Evm](../Evm.lean), the stock machine that the checker is proved against.
[Proof/Machine](../Proof/Machine.lean) proves that the two agree on what both
have (`base_step`), and through it the stock lower checker serves here too.
The proof that it equals the Tx machine it replaced went with that file: see
`formal/Test/MachineProbe.lean` at `df16fad6`.

Storage reads are masked to 256 bits and address reads to 160 bits. Static
writes, logs and nonzero value calls halt for supported operands. An address of 2^160 or more is
stuck, so dynamic targets must be narrowed in the code itself. Resuming
copies only the returned prefix that fits in the output window, retaining
the full buffer even on failure. Out-of-bounds RETURNDATACOPY halts.

Every supported non-halting CALL is a question, whatever its gas operand.
STATICCALL is cut on that operand. With `gas = W - 1` the call is closed and
runs the precompile or the satellite. An unknown target is then stuck. With any other
gas it is always a question, even at a precompile or a satellite, because
the callee may run out. The source forwards everything with `W - 2`.
The closed path stays because `Surface.Pure` lifts into Tx: it computes a
precompile from `cd.chain.precompile` and a satellite from `codeAt`, and `Pure`
has no way to ask.

EXTCODECOPY reads `codeAt`, the code as of the frame's start. Code that is
there stays for the transaction, but an account without code can get some
during an open call. The rule therefore copies where `codeAt` has code and
asks `code addr` where it is empty. The answer is all of the code, and the
instruction copies its window of it, padded with zeros. One execution of the
opcode is one question, so two copies of one account are two answers that
nothing ties together. [Piece](Piece.lean) refuses the instruction in a span,
since the stock lower checker would follow the uncut rule.

A closed satellite takes the same `step` as its caller, so it may use what the
stock machine has no rule for, like CALLER or TIMESTAMP. What it computes has to
follow from the call and the chain alone. So it gives no answer at a question,
at a read of its own account or at a halt, and its frame is static.

BALANCE (0x31) and EXTCODEHASH (0x3f) always ask, for the own address too.
The answers are taken modulo `W`. That BALANCE of the own address equals
SELFBALANCE, and that a hash is the one of the code, are theorems of the
bridge and not rules here. Under EIP-7702 the size, the hash and the bytes of
an account's code can be a designator, and a CALL then runs the code of
another account. So none of the three says what a call will run.

SELFDESTRUCT (0xff) halts in a static frame. Otherwise it ends the run with
`destroys to own`, where `own` is the state before the transfer: writes and
logs of the frame stay, and so do code and storage until the transaction ends
(EIP-6780). What is left of the balance depends on whether the transaction
created the account, which `Store` does not say. The bridge does.

GAS (0x5a) asks `gas` and pushes the answer modulo `W`. The model puts no
bound on it and does not relate two answers.

The types in [Tree](Tree.lean) are frozen. `Boundary` in [Machine](../Machine.lean)
has two forms, `done` and `ask`. An opcode gets a rule there together with its
step in the EthLib bridge.
At frame entry, `pre.store.balance` is the post-transfer balance, already
including incoming `cd.value`. SELFBALANCE (0x47) reads the current store
even after a successful child replaces it. It never adds the call value.

ORIGIN (0x32), GASPRICE (0x3a), COINBASE (0x41), TIMESTAMP (0x42),
NUMBER (0x43), PREVRANDAO (0x44), GASLIMIT (0x45), CHAINID (0x46),
BASEFEE (0x48) and BLOBBASEFEE (0x4a) push the corresponding context
field modulo `W`. BLOBHASH (0x49) replaces the top word `i` with
`blockCtx.blobhash i % W`, which the bridge fixes as 0 past the last blob. BLOCKHASH (0x40) replaces the top word `n` with
`blockCtx.blockhash n % W`. The supplied function implements Osaka's
window. EthLib reads the big-endian hash at index `number - n - 1` in
the reversed list when `n < number ≤ n + 256`, returning zero outside
that window or for a missing list entry. An empty stack is stuck.

CALLCODE (0xf2) and DELEGATECALL (0xf4) are questions like CALL. Their answer
can change the account's storage, and nothing in the question limits how:
the code of the target runs as this account. CALLCODE sends its value to the
account itself, so a static frame allows it. EXTCODESIZE (0x3b) asks for a
number, taken modulo `W`. The bridge ties each answer to the callee's own run.

[Bundle](Bundle.lean) reads one DELEGATECALL as closed, for a contract whose code
lies at a router and its facets. The gas operand is `W - 1`, `codeAt` has code
there and the address is no precompile. `RunsBundle` is `Runs` with this reading
beside the open one: the tree is then the callee's, with the caller's
continuation at its ends (`Run.Graft`). The callee has the account, the caller,
the value and the static flag of its caller, so what it asks is what the frame
asks. `Machine.lean`, `Runs` and their proofs are as they were, since a rule in
`execute` would take the question away from every theorem that has one, for a gas
operand that a GAS or the source computes: [Open](Open.lean) proves it for all.
A callee that halts answers no data, as one that reverts with none, and only a
static frame lets a source tell where a halt comes from. So a facet that reverts
with no data has to say so, and the router reads it. [Facet](Facet.lean) proves
that for a byte before the data of each revert (`facet_runs`), and
[Marking](Marking.lean) for the form that a [build](#a-router-and-its-facets)
uses (`facet_told`). The theorem needs `TxCall.Padded`: calldata of bytes, zero
past its end, since the router's copy has no other. SELFDESTRUCT in a facet has
no closed reading, and neither has a router that goes on after any failed reply.
A facet that runs out of gas or past the depth gives one too, which its tree
does not show, so the frame then fails and never ends in another way.
[Test/Tx/Bundle](../../Test/Tx/Bundle.lean) has both sides, and revm runs its lines.
The bridge to EthLib does not read `RunsBundle`.

CREATE (0xf0) and CREATE2 (0xf5) halt in a static frame, and with more than
49,152 bytes of initcode (EIP-3860). Otherwise they ask `create value salt
init`, where CREATE has no salt. `ok addr` pushes the address and empties the
return buffer. `failed data` pushes 0 and keeps the data. A creation that
starts no initcode (balance, nonce, depth, an address in use) and one whose
code is not deposited both fail with no data. The nonce of the account rises
in some of these cases, which `Store` does not show.

STOP (0x00) ends the frame with no output and keeps the account's state:
`.pure []`. It is the byte 0x00 in the code. A run that goes past the last
byte stops on a real chain too, but here it is stuck, so no theorem rests on
what is not in the code. `DAG.finish` takes a STOP where a method returns no
words, and the layout writes one there instead of PUSH0 PUSH0 RETURN: 1 byte
instead of 3 and 4 gas less.

SIGNEXTEND (0x0b) has a rule, and the generator does not emit it: a source
writes a sign extension as arithmetic.

Five opcodes have no rule, so a run that reaches one proves nothing, and the
generator emits none of them. CODESIZE
(0x38), PC (0x58) and MSIZE (0x59) tell of the code's own layout or of memory,
for which a source has no name. INVALID (0xfe) takes all the gas, and no
source asks for that: a check reverts. SLOTNUM (0x4b, EIP-7843) is not in
Osaka, which the bridge is about.

RETURNDATASIZE pushes the length of the buffer modulo `W`, as EthLib does.
`Reply` puts no bound on the length, and `DAG.check_ok` needs none. A source
that tests a reply's length must therefore write `data.length % W`. A buffer
of `W + 32` bytes, which no chain can produce, reads as 32. The copy that
follows stays in bounds, because `length % W ≤ length`.

A CREATE address depends on the creator's nonce. `Store` has no nonce, so
the model cannot state that formula, and `Created.ok addr` allows any
address. The formula belongs to the bridge.

The generated-code checker has a rule for each question, see
[Calls of unknown code](#calls-of-unknown-code) and the sections after it.
[AskSlice](../../Test/Tx/AskSlice.lean) is an older test of the interface. It
adds rules at `DAG.Resume` for GAS, for CALL with an empty return window and for a
one-word RETURNDATACOPY, and joins them with the production Flow checker.
Its largest program calls, checks RETURNDATASIZE in a Flow piece, copies the
reply and then logs, writes and returns in another, for every reply.

[Lift](Lift.lean) proves `lift_runs` for every extension of a stock run's
call and every initial `Own`, given `Served`: the run, with what it calls,
copies code only from accounts that have some. [Logs](Logs.lean) proves preservation
along instruction sequences. [Spec](Spec.lean) derives `call_final_logs`
for every reply and every successful leaf, including raw returns, with
no restrictions on the store or log suffix supplied by the callee.

`Run.wp allowed r post` states that every path of `r` along allowed answers
ends in `post`. `Allowed` is a relation between a question, the state it was
asked in and an answer. It is not a function: GAS asked twice in one state may
get two answers, and `gas_answers_differ` in [TxTest](../../Test/TxTest.lean)
refutes a specification that makes them equal. `Allowed` sees no history, so a
tie between two answers belongs in the theorem that uses them, or in a
tracker (below). A question
without an allowed answer makes the statement vacuous. `Open allowed` carries
the same predicate into `Std.WP` triples.

[Answers](Answers.lean) holds these definitions and two assumptions about the
callee. `Locked lock` says that while the transient word `lock` is 1 a call
leaves storage and own logs alone. `Preserves I` says that a call made in a
state with `I` comes back to one. In Tx both are assumptions. The bridge proves
them for EthLib runs from what the contract's own entries keep
(`locked_sound`, `invariant_sound`). [Cases](Cases.lean) helps with the
latter: `route_all` splits a claim about every call of a contract into one for
each handler, and `Tx.Asks` says which questions a source asks. Neither holds
across DELEGATECALL or CALLCODE, which `Question.sharesStorage` marks.

`Run.wpAlong T g r post` of [Ghost](Ghost.lean) is `Run.wp` with a ghost state
`g` that each answer moves, so a `Tracked` assumption can compare an answer
with earlier ones. `Run.wp_iff_wpAlong` says that `Run.wp` is the case without
one, and `Tracked.both` joins two assumptions. Two trackers speak of GAS. Both
say that a reading is a word, without which nothing follows for the word that
the source sees. `GasBound` says that no reading is above the first one.
`GasFalls` says that none is above the one before it. The bridge proves both
for a frame of Osaka that starts with less than 2^256 gas (`Agree.wp_bound`,
`Agree.wp_falls`). On Glamsterdam state gas that spilled into `gasLeft` can
come back to it, so `GasFalls` is false there, and `GasBound` needs that
nothing had spilled at the first reading. Prefer `GasBound`: what it gives,
`GasFalls` gives too (`Run.wpAlong_falls`). The rules of `tx_wp` are for
`Run.wp` alone.

A claim under `Preserves I` can also be closed in Tx, against the contract
itself. `Reentered entry` of [Reenter](Reenter.lean) allows a callee any number
of calls of the contract, which may call out again, and no other write of its
storage. If each call of the entry leaves `I` when its own callees preserve it,
`Run.wp_reentered` turns `Preserves I` into `Reentered entry`. `books_reentered`
of the [payouts](../../../tests/payouts/formal/Spec.lean) is `books_last` closed
that way. That nobody else writes the storage is still assumed there, and the
bridge proves it.

A claim about calldata of which only the selector, the value and the length are
known starts with `dispatch_hit` or `route_hit` of `Cases`: the entry is then
the method, with the arguments that the decoder reads. `withdraw_dispatched` of
the [vault](../../../tests/router/vault/formal/SafeSpec.lean) is one line.

## Hand-assembled model tests

The [open-call fixtures](../../Test/Tx/Statements.lean) cover
CALL, STATICCALL, reply histories and an inductive notification loop.
Their symbolic walker lives exclusively under `Test.Tx`. Neither
the compiler nor the ERC-20 proofs import it. The generated-code path
uses [Flow](Flow.lean) for both the reader and synthetic fixtures.

## Checked entries and the shared compiler

The executable regression in [Main](../../../tests/tx/formal/Main.lean)
has one nonpayable ABI dispatcher. It tests the selector in the high four
bytes of the first calldata word. The two arms check minimum argument
lengths and reject noncanonical addresses. Unknown selectors revert.
`transfer` loads the recipient **after** debiting the sender, so a
self-transfer restores the same slot. The add and subtract in source
are checked U256 actions. Both arithmetic failures revert with the full
36-byte `Panic(0x11)` payload, including a failure after the debit.

1. [Forward](../Surface/Forward.lean) selects `std_tx%` for a Tx result.
   It runs the checked StdDo lints, access rewriting, action checks and the
   same memoized scalar helper checks as `Pure`. The U256 instances in [Actions](Actions.lean) use
   `Surface.Checked.add` and `sub`. The old `tx_normalize` tactic is
   confined to the original hand-built tree experiments.
2. Import [Reader](Reader.lean) to enable Tx for `plain_kernel`.
   The ordinary reader has an optional action recognizer. Transform
   expands saturated Tx definitions such as `moveTokens` in both allowance
   arms after `checkControl` visits their dependencies. Reify handles binds, operands, guards and
   `mayIf`, and Program assembles the same `Ap` with `WOp.effect` bindings.
   The stateless interpreter refuses to compile those operations.
   The stateless driver imports no Tx modules. The import check in
   [ReadTest](../../Test/ReadTest.lean) guards this boundary.
3. [Export](Export.lean) lowers the ordered `Ap` to a `DAG.Entry` and
   the optimizer input together. The reader publishes `f.read`, the
   equation `f.stdCore : f = f.read.run` and its pointwise converse
   `f.run_eq`. Each read binds a graph word variable. Writes and logs
   update the current frame before the next read. To avoid evaluating
   unrelated nodes while linking, [Link](Link.lean) proves that
   demand-driven lookup agrees with the stock graph denotation. It looks
   in a trie, `f.read.graph`, that `f.read.valid` checks against the nodes.
   The kernel checks the equation independently of serialization.
   Each method, and what is left of one after a write, a log and every 16
   tests and calls, is linked by a theorem of its own, stated with its part
   of `f.read` ([below](#the-size-of-a-table)). After a write or a log it is
   stated for any frame, and what the graph reads before a test is stepped
   by a lemma. Else the kernel would look for the frame or for a word at the
   end of each path, which doubles with each `if`
   ([a test](../../Test/Tx/Chain.lean)).
4. Scalar operands use `ecomp` and `exportKernelNode`. In the Rust
   [graph](../../../src/graph.rs), each ordered node carries a predecessor.
   The two sides of a branch inherit the same predecessor. Terminal return edges
   retain the last effect even for a constant result. Pure rewrites stay
   enabled. Guard motion stops at effects. The optimizer neither forwards a
   load nor drops a store: `fuse` does, in the graph it is given
   ([below](#storage-that-is-read-or-written-twice)).
5. [Segments](Segments.lean) generates a separate `decide +kernel` for
   the upper certificate and for each block of the witness, or for several
   small ones ([below](#programs-of-blocks)). `follows` decides that the blocks
   together are the entry. A `method` marker has no runtime effect. The exit
   of a block must match the PC and the stack that is proposed for the block
   it leads to, and each proof quantifies over every admissible environment
   and current frame. An exit names only later blocks, which
   prevents circular proofs. Labels identify the decisions and
   carry no semantic authority. The lower check consumes original bytes
   throughout, including any jump to a shared return. A failed guard
   uses stock `crevert` to check the actual memory slice byte for byte.
   [Statements](../../../tests/tx/formal/Statements.lean) composes the
   checks with the source equation for all calls and initial states.
6. From the fixture's Lake package, `tarn audit --tx dispatch Witness.hex --raw-entry`
   checks the literal and compiled runtime, kernel type, transitive proof
   dependencies and fresh replay. It reports the 29 stateless pins and
   68 additional SHA-256 pins for the kernel language, checked
   surface, stateful semantics and simulation proofs. The reviewed
   [pins](../../../src/project/pins.rs) are independent of the project
   being audited. The files that a statement reads, `Tx/Actions`,
   `Tx/External`, `Tx/Calls`, `Tx/Answers`, `Tx/Run`, `Tx/ImageDef`,
   `Tx/Recover`, `Tx/Query`, `Tx/Signed`, `Tx/Bundle`, and the two that only a Spec reads,
   `Tx/Claims` and `Tx/Ghost`, are scanned for prohibited tokens too, and `Tx/Field`, `Tx/Place` and
   `Tx/Std` for syntax, instances and attributes besides.
   `Tx/Immutable` and `Tx/Constructor` contain `elab` and are pinned only, as are
   the lemmas in `Tx/RunProof`, `Tx/AnswersProof`, `Tx/GhostProof` and
   `Tx/RecoverProof` and the registration in `Tx/ActionTypes`. The dispatch closure requires pins even for proof
   modules defining instances or local macros. Audit scans every project
   Lean module outside .lake, rejects reserved roots and checks selectors,
   those of `interface!` stubs among them, and event topic0 independently with
   Rust Keccak. It refuses an instance over types of the library, which could
   change what `a + b` means.

Reproduce with the thread limits in the contributor guide.

```sh
make build lean
make -C tests/tx check audit
cd tests/tx/formal
lake env lean Main.lean
lake env lean Statements.lean
```

These commands replay the reader and kernel decisions. The reader
timers exclude imports. Lean reports one budget
unit per 1,000 raw heartbeats. The source fixture limits each command to
99,000 units. The extra `effects` fixture covers CALLER, ADDRESS, storage,
transient storage, repeated reads and stores, and LOG0 through LOG4.
The Rust trace test checks the exact order of the opcodes that `fuse`
leaves and the four returned words, including a projected U256 and a
transient word read back.
The [offline Osaka tests](../../../evmrun/tests/tx.rs) run with
`make -C tests/tx check` or the standalone `osaka` target. They commit
transactions in revm and compare return data, storage, logs, reverts,
gas and refunds without a node or RPC.
[Dependencies](../../../tests/tx/Dependencies.lean) walks the dependencies
of the compiled proof to guard use of the reader equation, actual block
certificates, upper refinement, stock lower steps and revert rule.

### Constructors

[Constructor](Constructor.lean) expands `tx_constructor create := construct`
into `create image args`. It refuses value, decodes `U256`, `Address` and
`Bool` arguments from the bytes after the image, runs the body and returns
the image. `tx_deploys` states for one runtime and **every** `args`

```
Runs cd pre (code ++ (runtime ++ args)) (create runtime args cd pre)
```

where `code` is the prologue alone. The checker computes on the prologue.
[Image](Image.lean) carries what follows it as two symbolic lists, so a
proof costs the same for any runtime size. [Copy](Copy.lean) has two rules.
`arg` accepts exactly PUSH1 32, PUSH2 offset, PUSH0, CODECOPY, PUSH0, MLOAD
at the offset of argument `i` past the image. `installs` accepts the copy of
the whole image to memory 0 and the RETURN of it with the words stored after
it. The one other CODECOPY of a constructor is that of
[a table](#tables-of-constants).

The model returns `pure` words for a multiple of 32 bytes and `raw` bytes
otherwise. `returnedBytes` in [ImageDef](ImageDef.lean) reads both, and `returned_deploy`
gives the bytes of a `deploy` whatever their number. `ImageDef` imports
[WordBounds](../Proof/WordBounds.lean), 64 lines over `Lang` alone, for the bound of
a word that it reads. That file defines nothing, so it adds nothing to read. Arguments past the end
of the code read as zeros, where solc reverts.

`tarn build` lays out the prologue for size after the runtime.
`out/Creation.hex` is the prologue and the runtime. Append the ABI words of
the arguments to it. `tarn audit` compares both parts with the Lean literals
and checks the kernel type and axioms of `Created.bytecode`.
[Osaka.Tx.creation_installs](../../../bridges/ethlib/Bridge/Create.lean)
continues from the returned bytes to the installed code.

### Immutable words

[Immutable](Immutable.lean) expands `immutables! Config { admin : Address }`
into a getter for each word, over `View.immutable` in [ImageDef](ImageDef.lean), and
`Config.words`, the list a constructor body returns. The creation frame then returns `runtime ++ wordsBytes words`, by the
`installs` rule. No byte of the runtime depends on the words, so one proof of
the runtime serves every deployment.

A getter reads the last `32*n` bytes of `cd.chain.codeAt cd.self`. In the
runtime it is the `arg` rule of a constructor with an empty image, a CODECOPY
at an offset past the checked code. `tx_segments` states for such an entry

```
data.length = 32*n → codeAt self = code ++ data →
  Runs cd pre (code ++ data) (dispatch cd pre)
```

Where the entry embeds initcode, `code` there is the checked code and the
initcode after it.

The second hypothesis is about the chain, like those of satellites, and must
hold at each call. Under DELEGATECALL the running code is not the code of
`self`, and the theorem says nothing. So a proxy that delegates to a contract
with immutables is not covered: the runtime reads its words from its own
code, but `codeAt self` is the code of the proxy. `immutable_word` turns the hypothesis
into the word the constructor returned.

`tarn build` requires this form exactly when the manifest has `immutables`.
`tarn audit` takes the runtime alone, or a deployed code whose last `32*n`
bytes it prints as words. It cannot tell whether they are the intended ones.

### Tables of constants

`table!` of [Surface/Table](../Surface/Table.lean) and `Core.tableGet` are those of a
stateless contract. The contract imports `Tarn.Surface.Table`:

```lean
table! alphabet : Array Nat :=
  ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.map Char.toNat).toArray

@[external "letter(uint256)(uint256)"]
def letter (x : U256) : Tx U256 := do
  return .ofNat (← Core.tableGet alphabet (x &&& 63).val)
```

An index past the end is a Panic(0x32), as in the source. The reader proves the
test away where the index is masked by less than the length (`mask_lt`), and one
that is known is no read. The theorem names the table of the source, and nothing
is assumed of an account: the entries are bytes of the code that it is about.

A table lies once behind the code, before the image and the words of
`immutables!`, however many methods read it. All entries have one width, the
fewest bytes that hold the largest, rounded up to 1, 2, 4, 8, 16 or 32. Zeros at
the end of it stay. A read costs 28 gas where an entry is a byte or a word
and 34 for the widths between. What moves the index on the stack, the test of it
and the first use of the memory come on top. A read writes to the first word of
memory, below a buffer that is open.

In the graph a read is `Data(65,66,..)` with every entry, and in the lowered copy
`Read.data`. [Data](Data.lean) has the rule. `dataAt` fixes the instructions, a
CODECOPY of 32 bytes to 0 at the index times the width, and asks for these:

- The code has the bytes of every entry from there on (`lies`). The checker reads
  the whole table for each place of the code that reads it.
- The index is below the length: it is a number, an AND with one, or a test on
  the way here says so (`indexed`, with the facts of
  [Narrow](#what-is-known-on-the-way)).
- The table ends inside the checked code, so that nothing which follows the
  runtime can be read as an entry.

This is what it does not do:

- An index that is small for another reason, `x >>> 250` say, keeps its test.
- A table in a facet. [A method that reads one stays in the
  router](#a-router-and-its-facets).
- An array that is not known when the contract is compiled, or one with no
  entries. The reader says so.
- `[build] external_rom` of a stateless project, which puts tables into an account
  of their own.
- A region of a build for size whose steps read a table. The build goes on without
  that region.

[tests/tables](../../../tests/tables/README.md) has tables of one, two and 32
bytes, read alone, in a loop, before a hash and while a list is written, and in a
constructor. Its Negative file changes an entry, the place, the width and the test.

### Packed storage

[Schema](Schema.lean) places fields from the low end of a word as Solidity
does. A field alone in its slot is read and written as a word. Fields that
share one are read as `fieldOf shift mask w` and written as
`withField shift keep w v`, both in [Actions](Actions.lean). A setter is a
fresh read, a mask and a write, and the ordered graph keeps each of them, so
two setters of one slot store twice. A U8 through U248 field is a `U256` in
the source. Its setter reverts with empty data when the value does not fit. An
I8 through I248 field has a type of its width, so its setter tests nothing and
cuts the copies of the sign off, and its getter puts them back. A Bool is true for the field value 1 only, where solc takes any nonzero byte.

The masks and shifts are graph constants that the reader takes from the
source term, and the certificate ties each instruction to them. What they
mean is proved apart from any artifact. [PackedProof](PackedProof.lean) has
`field_same`, the written field reads the value, and `field_other`, a field
sharing no bit with it reads what it did. Their layout hypotheses are closed
and decided for each pair of fields.

#### Fields as data

What an access does is in no macro. `storage!` and `struct!` define for each
field a `Field` of [Field](Field.lean), under the name `Vault.fee.field`: a
`Cell`, which has the slot, the byte offset and the size, and a `Codec`, which
says how the type is kept there. `Vault.fee.get` and `set` are `Field.get` and
`Field.set` of it, and `update`, `add` and `sub` are made of those two. For a field
of a mapping's value `field` takes the hashed slot. The macros still choose
the slots.

The shift and the two masks of a cell stand in it as numbers, since the graph
has them as constants, and the proof `numbers` ties them to the offset and the
size. So a `Cell` with a wrong mask does not build, whoever writes it.
[FieldProof](FieldProof.lean) has what a write leaves, for any cell: the
field reads the value (`value_address`, `Cell.written_bits`), and every other
slot, the transient words and the logs stay.

The reader and `simp` see through all this. The names in `fieldNames` are registered as
the accessors are, so the graph of a source is the one it had when each
macro wrote its own masks. `tx_wp` opens an access to a declared field by the
`tx_field` step. A proof that goes through a setter by hand, without `tx_wp`,
names `tx_field` in its `simp` list to get to the `readSlot` and the `sstore`.

#### Standard modules

[Std](Std.lean) has `Ownable`, `ReentrancyGuard` and `SafeERC20`. A module is a
file of ordinary definitions over what the contract hands it, a
`Field Address`, the number of a transient word or the address of a token. It
declares no storage, no method, no event and no error in the contract's ABI,
and there is nothing to inherit: `Ownable.only Vault.owner.field` is a step of the
method that needs it. Its only commands besides definitions are
`tx_inline` lines, which let the reader open them. A module is pinned, and its
lemmas are beside it in a `*Proof` file that is not. A Spec imports all of them with
[StdProof](StdProof.lean).

| Module | Its lemmas say |
| --- | --- |
| `Ownable` | `refused`: a method that starts with `only` commits nothing and asks nothing for anyone else. `transferred`: after a transfer that returned, the caller was the owner and `next` is |
| `ReentrancyGuard` | `refused`: a method under the lock does the same while it is taken. `kept`: an answer that `Locked` allows leaves the storage. `released`: the lock is free afterwards |
| `SafeERC20` | `wp_confirmed`: what follows a call runs only if the call did not fail and its answer `Counts`. `transfer_input` and its like: the calldata is the ABI encoding of the arguments |

None of them says that the token moved anything, that nobody else writes the
owner's slot, or that every method of a contract takes the lock. The last is
what `Locked` assumes. [tests/std](../../../tests/std/formal/Spec.lean) puts the
three together.

#### Structs in a mapping

`struct! Market { .. }` declares the value of a mapping, and
`market : Mapping Bytes32 Market` in `storage!` uses it. Its fields are packed by
the function that packs those of `storage!`, from a slot of their own on. For a
field `fee` in slot `i` of the struct, `Market.fee base` is `wadd base i`, and
`Market.fee.getAt m` and `setAt m x` are the read and the write above at that
slot from `m.base` on. `m : At Market` holds the `mappingSlot` where the struct
starts, and `Morpho.market.at id` gives it. The parameter of `At` names the
struct and stands for no value: it keeps a number, and the handle of another
struct, from taking its place. `Morpho.market.fee.get id` is `at id` and then
`getAt`. No definition of the
machine or of the actions is new, and no value of a whole struct exists: its
name is a type without members. A mapping, an array or a struct as a field, and
a struct outside of a mapping or a vector, are refused by the macro.

Solidity adds the slot to the hash modulo 2^256, and `wadd` does. Two slots
of one struct differ without a hypothesis: `offset_same`, `offset_first` and
`first_offset` in [Frame](Frame.lean). Slots of two structs, or of a struct
and a field, are images of the hash with a constant added, and a claim that needs
them apart has that as a hypothesis.
[tests/market](../../../tests/market/formal/Spec.lean) has such a claim.

`storage!` writes version 2 of the lock where it uses a struct. It adds
`structs`, with the number of slots of each and for each field its type, its
slot in the struct, its first bit and its width in bits. A storage without
structs has the text of version 1, byte for byte. The lock of a mapping
to a struct would not change in version 1 when a field moves
([Negative](../../../tests/market/formal/Negative.lean)).

#### Vectors of fixed length

`weights : Vector U256 8` defines `Vault.weights`, a `StorageVector` of
[Field](Field.lean): the first slot, the length and the slots of an element, with
a proof that the last element ends before slot 2^256. All else is in three
ordinary definitions there. `slot v i` is `base + i*stride`, or Panic(0x32) if `i`
is not below the length, and `get` and `set` read and write a `Field` at
that slot. The macro gives them the field: that of the element, or for a
struct the one that `struct!` made of each member. So a member has the shift and
the masks that it has in a mapping, and no rule of the machine, the reader or the
checker is new. The [tests](../../Test/Tx/Vector.lean) state by `rfl` what each
name is without the macro and without `Field`.

The revert is written as `callData 0x4e487b71 [0x32]`, which the reader takes in a
View as it takes an error of `error!`. `StorageVector.outside_eq` says that these
are the bytes of `panicPayload 0x32`.

Slots of a vector are numbers and no hashes, so claims about them need no
hypothesis. [FieldProof](FieldProof.lean) has `start_eq` and `member_eq`, the words
do not wrap, and `apart`, two elements share no slot.
[Rules](Rules.lean) has `wp_vectorSlot`, with which `tx_wp` splits an access
into its two cases. [tests/vector](../../../tests/vector/formal/Spec.lean) proves
with them that a write leaves every slot of the account but those of its element.

An element is a word of more than 16 bytes or a struct, so that it starts a slot in
Solidity as well. Narrower ones share slots there, and their offset would depend on
the index, which a `Cell` does not have. The lock is version 3 where there is a
vector, with `length` and `stride` in its entry. Without them a longer vector
at the end would leave the lock as it was
([Negative](../../../tests/vector/formal/Negative.lean)). The text of any other
storage is what it was.

An index that is the counter of a loop and nothing else keeps a multiplication by
1 in the code where the stride is 1: the optimizer drops it only for a word that
it sees is one.

The [vault fixture](../../../tests/vault/README.md) uses both features.
[Spec](../../../tests/vault/formal/Spec.lean) proves for each setter that the
neighbours and all other slots stay, and for the constructor and one admin
method that the words returned are those read.
[Negative](../../../tests/vault/formal/Negative.lean) replaces a shift, a mask,
a preserved neighbour, an offset or CODECOPY itself and the checker refuses.
The [Osaka runner](../../../evmrun/examples/vault.rs) finds a difference from
its model for these changes too, so none of them is an equivalent program.

### ecrecover

`Tx.recover h v r s` in [Recover](Recover.lean) is precompile 1 under all the
gas there is. It returns the answered word, zero for an invalid signature,
and reverts with empty data when the call fails. The rule in
[RecoverProof](RecoverProof.lean) accepts one
sequence of 27 bytes: the output word at 128 is cleared, STATICCALL runs with
gas `W - 1` on the 128 bytes at 0, a zero status falls into PUSH0, PUSH0,
REVERT, and the word is loaded. In a [facet](#a-router-and-its-facets) three
zeros follow the REVERT, as they do every other, and the branch jumps over them:
the rule takes those 30 bytes too. Neither the reader nor the optimizer can
leave out the clearing or the branch. The digest goes through the ordinary
hash rule before it.

The answer is `cd.chain.precompile`, a parameter. No theorem says that it is
the address whose key signed. The new return buffer is bound for the rest of
the arm, so the rule is refused under an `if` whose sides join again and
inside a turn of a loop.

The [permit fixture](../../../tests/permit/README.md) proves an EIP-2612
permit. Its [Negative](../../../tests/permit/formal/Negative.lean) drops the
branch, lets both of its sides go on, and returns or stops on status zero.
On Osaka the runner repeats one permit at rising gas limits and finds
those at which ecrecover fails and this REVERT is the last instruction.

### Loops that carry words

A `for i in [0:n]` over `Tx` with `U256` variables becomes `Flow.loop`.
[Turns](Turns.lean) links the source to a loop in continuation form, where a
turn ends in `next` with the words for the turn after it, and
[Loop](Loop.lean) has the rule. The head of the loop is a cut with one state,
and `headOk` asks that

- the index and the carried words are distinct word variables, which
  no node before the count reads,
- the state before the loop matches the head with zero and the first words in
  their places, and the head with the index raised matches the head again,
- the test is `i < n` and the next index `i + 1`.

The check runs once through a turn and once through the rest, for any words
at the head. Each end of a turn has to reach the head's state with the index
raised and the named words in place. `loop_ok` inducts on the turns left, so
nothing bounds `n`, and `Own` is whatever the last turn left. A REVERT in a
turn ends the frame and has no state. A `break` continues with a copy of what
follows the loop.

Every other word on the stack at the head is the same in every turn, and so
is what the head says of [memory](#memory-from-one-path-to-the-next). The
reader takes a step of one.

**A loop in a turn.** A loop may stand in the turn of another, at any depth, and
takes the same rule there: the words of the loop around it are words that no
turn of it binds. With a `break` it cannot be read as above, where each way out
has a copy of what follows: that is the rest of the turn around it, whose end is
not at hand. So its turns say whether they leave. The first word that such a
loop carries is a flag, `Head.quits` says that there is one, and `Flow.next` with
it at zero is the way back to the head. With another value `checkIn` asks for the
state where the test of the loop leads after the last turn, and what follows
stands there once. `unbound` asks that this state names no word that a turn
binds but those the loop carries: after a `break` such a word is of the turn that
left, and after the last turn of none. `Link.quitted` in [Turns](Turns.lean) is the
loop in that form. No instruction is made for the flag: `turns::unread` drops
its nodes, and the code jumps.

[tests/nested](../../../tests/nested/README.md) has two and three loops in one
another, a binary search in a turn among them. Where the loop around writes a list
the inner one is a step of the [open buffer](#bytes-of-any-length). A `return` from
a loop is refused where it is read ([Nested](../../Test/Tx/Nested.lean)).

A loop carries words. For an `Address`, `Bool`, `Bytes32` or signed variable the
reader changes the loop first: a `Lane` in [Turns](Turns.lean) has a word for
each value and the value back from it, and `recoded` says that the loop which
passes the words on is the loop as written. No rule of the checker knows of
it. An address that comes back from its word is cut to 160 bits again, which
costs an AND where a turn uses it.

What a loop needs at once is on the stack, the words after it included. The
optimizer has no other place for them here. A dozen or more leave no
arrangement, or a search of minutes.

**Who follows a turn.** The equation between a loop of the source and that of the
graph ends with `past_loop` in [Reader](Reader.lean), and that of an `if` in a
turn with `past_choose`, `past_fork` or their like. By `rfl` alone the kernel
would unfold the turn on both sides and follow both ways of each `if` to its end:
twenty `if`s one after the other are 2^20 ways
([a test](../../Test/Tx/Turns.lean)).

**What the slots of the head hold.** The checker takes a state for the head, and
[Generate](Generate.lean) has to find it. A slot can hold each word of the loop
that starts as what it holds, so ten words that start as zero have 3,628,800
orders. `headed` does not list them. A slot with more than one choice stays open
and has a tag that no rule can compute from. Where the turn does not lead on, the
error says which open slots the instruction, the join or the word of a return
there would take, and only those get a name. With none among them the names
before were wrong, whatever the open ones are. The end of a turn says what each
word comes round as and leaves the choices that fit. Only what gives no such
reason is tried in turn, up to `Heads.limit` states. The checker sees the state
alone and not how it was found
([zeros](../../../tests/ticks/zeros/README.md)).

A turn may call, create or use ecrecover, see
[the return buffer](#the-return-buffer-where-paths-meet).

[Inverse](Inverse.lean) is for functional claims. `looped` turns an invariant
of the source's turns into a fact about what a returned loop carried.
`Run.wp_forIn` is for loops that ask: an invariant of the turn, the carried
words and `Own` that holds after every allowed answer gives a postcondition
of the loop and what follows it. [Loops](../../Test/Tx/Loops.lean) uses it on
a loop of calls made under a lock.
The [batch fixture](../../../tests/batch/README.md) uses it for the sum of
the amounts. Its [Negative](../../../tests/batch/formal/Negative.lean) sends
the back edge to four other places, leaves a word of the last turn in place
and gives the checker five wrong states at the head.
The older countdown loop of the generated fixtures is in
[Countdown](Countdown.lean).

### Paths that meet

`do` names what follows an `if`, and the reader opens that name in both sides.
So each `if` that is not the last step of a method doubles what follows it,
and a method with many of them grows by their product.
[Joining](Joining.lean) finds the places where two sides go on and rewrites
the source to `Link.joined k arms`, which is `arms k` by definition: the sides
hand the words that differ to one `k`. Each step has a proof, and the kernel
checks the whole. The reader makes one `Flow.branch` of it. A side ends by
naming its words after those of the join (`alias`), then `pass`.
`branched` in [Join](Join.lean) links the source to that flow, so nothing in
the checker, in the machine or in a statement is new.

- **When.** A join costs a JUMP, a JUMPDEST and the moves that bring both
  sides to one stack, and what only one side knew of storage is read again.
  It is kept where a method would otherwise repeat more
  than `join_after` steps, 256 unless [Tarn.toml](../../../docs/user-guide.md)
  has the key. `Joining.copied` counts them: the size of the source with its
  joins written out, less its own. The largest of the older projects repeats
  176. Below the limit the method is read as before, to the same terms.
  `set_option tarn.joins n in` before `tx_dispatch` goes before the key. Lean
  does not read the manifest: `tarn` leaves the number that it read in
  `formal/.lake/join_after` before it starts Lake.
- **What meets.** The words that a loop can carry too, by the same `Lane`: a
  `U256`, `Address`, `Bool`, `Bytes32`, signed word or tuple of them. A `Nat` has
  no bound of its own, so each side of it is looked at: one that ends in a
  literal or in the value of a word leads to the join as a `U256`, and what
  follows is repeated for any other, such as the result of `hashBytes` or `gas`.
  Where the sides leave anything else, a tuple with a `Nat` too, what follows is
  repeated.
- **Which sides.** Both have to go on. A side whose every way reverts or
  returns is an arm with a way out, and the other is no join.
- **Replies.** After a side with a call no earlier reply is there. If what
  follows reads one it is repeated for each side, whatever `join_after` is.
  A path that calls and then reads the older reply is refused, with a join and
  without: read the word before the `if`.
- **Memory.** [Nothing](#memory-from-one-path-to-the-next) is known of it at
  the join. A side may hash, send or log bytes of any length, if it closes the
  buffer before the sides meet ([tests/sides](../../../tests/sides/README.md)).
  Where a loop writes a list of the side the reader follows the graph past the
  loop, through the reads and guards before the list is handed over
  ([tests/refund](../../../tests/refund/README.md)). In a method without a join
  it does not, and links the rest by its terms alone.

In the graph the sides come first, each with `Pass` at its ends, then `Join`
and a `Joined` for each word.
[meets.rs](../../../src/codegen/structured/meets.rs) lays the first side out,
takes the stack that it leaves for the join's, and brings the other side to
it. [tests/join](../../../tests/join/README.md) has the forms.

### Custom errors

`error! Short (held : U256) (asked : U256)` defines `Short a b`, the bytes
that Solidity reverts with: `callData` of the selector and one word for each
argument. An argument is an `Address`, a `Bool` or a `U256`. `Error` and
`Panic` are names Solidity keeps. The bytes go to `throw` or to `Core.req`:

```lean
Core.req (decide (amount.val ≤ old.val)) (Short old amount)
```

The theorem names the bytes through `callData` in `Calls` and the literal
`Short.selector`. Lean computes the selector while it elaborates, and
`tarn audit` and its `--summary` compute it again in Rust from the signature.
Other data than an `error!` or none is refused by the reader.

The reader turns both into an `if` whose other side is `Link.abort`, and the
graph has no node of its own for them: `Flow.revert` takes an `Input`, the
type of what a call sends. `raises` checks the REVERT with the same
`Input.lies` that a call uses. So the arguments are computed only on the side
that fails. A guard with no data stays `Flow.require`, and `coalesce` joins
only guards with equal data. It never crosses an error, which is a branch.

`throw []` on the other side of an `if` is read as that guard too, by `turned`
and `refused` in [Reader](Reader.lean), with the test the other way round.

[tests/errors](../../../tests/errors/README.md) has an error in each place a
revert can stand, and what an error costs.

### Array arguments

`uint256[]`, `bytes32[]` and `address[]` decode to a `CallArray` of offset and
length. The first two are one `Scalar`, so `encodedCall` does not tell them
apart, and the exported ABI has the type of the signature. The
decoder asks for an offset at a multiple of 32 past the head and a body wholly
inside the calldata, with one combined test per array. solc also takes
unaligned offsets and offsets into the head. `xs.item i` in
[Actions](Actions.lean) reads one element. An `Address` element with high
bits reverts when it is read, as in solc. An index past the end reverts with
empty data where Solidity gives `Panic(0x32)`.
[ExternalProof](ExternalProof.lean) proves the combined test equal to the
decoder of `External`. Writing or returning arrays is not supported.

### Structs

`abi_struct! MarketParams { loanToken : Address, lltv : U256 }` declares a
structure whose members are `Address`, `Bool`, `Bytes32`, `U8` to `U256` or `I8`
to `I256`, and a signature has the tuple `(address,uint256)` for it. The table of
`tx_dispatch` has no tuple. It has a scalar for each member, in order, and the
handler gets the structure made of them, so each member is checked as an
argument of its type is and the statement definitions know nothing of structs.
`encodeCall_flat` in [AbiTuple](../Proof/AbiTuple.lean) proves that Solidity's
encoding of a call with a static tuple is that of the call with its members,
which puts a caller's struct under `Verified.encodedCall`. `tx_encoded_call`
states it as `encodeCall_f` for each method `f` that takes a struct, with every
struct among its arguments taken apart.

`event!` and `error!` take a struct where a word is not indexed, and write its
members. A `U8` to `U248` member is a `U256`, so a value that the source made is
tested where an event or a call of `interface!` writes it. An `error!` is a list
of words and has no place for a test: it takes no such member. A signature whose
tuple has other members than the struct is refused.

### Structs with lists and lists of structs

A struct with another member, `bytes`, a list or a struct, is a `Place`:
`abi_struct! Order { maker : Address, items : CallArray Item, note : CallBytes }`
defines `Order.abi`, the list of the types of its members, `Order` as
`Place (.tuple Order.abi)`, and for each member a function that reads it:

    def Order.items (p : Order) : View (Places Item.abi) := Place.member p 1

[Place](Place.lean) is what these mean, in ordinary definitions with no syntax.
A place is a byte of the calldata and, for a list and for bytes, a length.
`member k` and `item i` go to a part, through the decoder of `External` where the
head has an offset. A struct of words has `Item.id.getAt` as well, for a place
of one inside another type. A parameter of the table is `Scalar.tuple Order.abi`
or `Scalar.array (.tuple Order.abi)`. In the answer of a call the same type is a
[`ReplyPlace`](#stubs-of-other-contracts).

- Decoding is lazy. `tx_dispatch` tests the offset of the argument and that the
  head of its struct, or the heads of all elements, lie in the calldata. A part
  is tested when the method reads it, and what no method reads is not looked
  at. solc tests the same when a `calldata` struct is used, and the whole value
  when it is copied to memory.
- A list or `bytes` of 2^64 elements or more reverts where it is found, as an
  argument does.
- An offset is a multiple of 32 past the head that it stands in. solc takes
  others. An index past the end reverts with no data, where Solidity has
  `Panic(0x32)`.
- `string`, an array of fixed length and an array of arrays are no members, and
  an error takes no place.
- A struct of words alone that has another such struct in it is no argument of
  its own yet: `tx_dispatch` refuses it. In a list or a struct with a list it is.

`Core.callWord` reads a place with a base that the source computed, so the
reader has no rule for places. [PlaceProof](PlaceProof.lean) gives it the
decoder as equations, one combined test for each offset.

`Verified.encodedCall` has the place of an argument in the call that Solidity
encodes. What lies there is in [AbiPlace](../Proof/AbiPlace.lean), for a Spec:
`Place.given` says that each such argument is the place of the value that was
encoded, `member_ok` and `item_ok` go from a value to its parts, and
`address_ok`, `uint_ok` and the others to the word that was encoded. `member_ok`,
`item_ok` and `array_ok` ask for calldata below 2^64 bytes, which bounds every
length in it. Nothing is said there of other calldata, in which parts may
overlap.
[tests/places](../../../tests/places/README.md) has each kind of member.

### Bytes in a callback

An argument `bytes` is a `CallBytes`, an offset and a length as for an array.
Its type is written in the signature, since inference does not know it.
`CallArray.item` has no instance for its bytes, so what a source does with it is
`data.len` and `Tx.forward sel args data`, the input of a call whose last
argument it is.

The decoder is that of the stateless side and stricter than solc's: the offset
is a multiple of 32 past the head, and the calldata has the padding up to whole
words. solc takes other offsets, and calldata that ends with the last byte.

A length of 2^64 or more reverts before the method runs, for `bytes` and for
arrays, as in solc's decoder. `External.sized` says so in the handler, where the
argument becomes a view, so `Verified.encodedCall` shows it as well. A Spec about
the table takes it off with `Run.wp_of_list`. Without that bound the sums of the
length would have to be taken modulo 2^256. No call on a chain is that long: the
test of the room already refuses such a length there. But the theorem speaks of
every `cd`.

The bound is a test on the way to the method, so the checker knows the length as
[Narrow](Narrow.lean) knows an address. `forward`, `CallArray.bytes` and `slice`
have the test too, for a view that comes from elsewhere, and Tidy leaves out one
that is known to hold. The checker forgets it at a mark, as after a call that
succeeded. A length that is used behind one keeps both parts in one block, which
has no marks (`carve` in [Generate](Generate.lean)), and no second test in the
code. Behind a region the next block says in `Info.low` that it needs it.

`feed` in [Open](Open.lean) fixes two instructions before the call: MSTORE of a
zero where the bytes will end, then CALLDATACOPY of them to right after the
words. So the padding is zero whatever memory held there, and the caller's own
is never copied. The two writes do not overlap, and one order is enough for the
rule. The code computes the end and the size, and `tailEnds` compares both
sums in the source's graph. After the call nothing is known of memory.

That the result is Solidity's encoding is proved of `encoded`, see
[Bytes of any length](#bytes-of-any-length), and tested of `forward`:
[tests/flash](../../../tests/flash/README.md) and tests/market compare the
callback's calldata byte for byte, in revm and with a receiver in Solidity.

### Bytes of any length

`Calls` has the rest of it as definitions: `CallArray.bytes`, `slice` and
`wordAt` read bytes, `encoded` lays out arguments with any number of tails, and
`hashBytes`, `logBytes` and `returnBytes` take what it gives. `Tx.forward`,
`relay` and `logWords` came before and are special cases, as `forward_eq`,
`relay_eq` and `logWords_eq` in [DynamicProof](DynamicProof.lean) say. They stay,
since the rules of `feed` and of the relay have code that depends on them.

**A tail in a tail.** An `Arg` is a word or a tail, and a tail is any bytes. So a
struct with a tail is `.tail (encoded members)` and an array of such elements
`.tail (wordsBytes [n] ++ encoded items)`: `Arg.ofStruct` and `Arg.ofArray` are
these terms, and `Arg.ofItems` an array whose elements are bytes already. Each
`encoded` counts its places from its own start, as Solidity does.
Nothing in [Calls](Calls.lean) holds `n` to the number of elements: the source gives it.
`encoded_eq` in [AbiArgs](../Proof/AbiArgs.lean) proves it for values of every type
of the ABI: where `SolidityABI.encode?` gives bytes, `encoded` of `Arg.ofAll` gives
the same. `encode?` is the codec that `encodedCall` is stated with, and has not been
proved equal to that of solc: [tests/zones](../../../tests/zones/README.md) compares
the two.

The reader lays the parts of all levels in one buffer, one after another, and a
place is the sum of the sizes since the start of its `encoded`. `Link.placed` in
[Written](Written.lean) has the source's sum and the graph's equal modulo 2^256,
which is all that a word of 32 bytes tells of them. The size of a list is 32 times
the turns of its loop, also modulo 2^256.

[Buffer](Buffer.lean) has the checker's rules. Memory from `base` on holds the
bytes, and the graph has a node for their end. Each step adds to the end: a word,
the last bytes of a word, bytes of the calldata or of a reply with zeros after
them, the bytes alone, or a loop whose turns add some. No other write reaches
`base` until RETURN, REVERT, LOG, KECCAK256 or a call takes the bytes, with the
words of `Lead` before them. The end is below 2^241 before each step, which a
guard on each length gives.
`Flow.built` is all of this as one step of a flow. Ways that meet while the buffer
is open have no rule.

**Where a loop ends the list.** `Pace` is how the checker knows. With `words`
each turn adds one word, and the end is `32 * i` past the start: a node of the
index. With `bytes n` the loop carries the end, a turn adds at most `n` bytes, and
each way through a turn has to leave the end that it made. A turn may start the
list anew: `Grow.clear` empties the region, and its end is then the start.

**A list of zero words.** With `zero_fill = true` in a Tx project, the first
buffer after the argument checks of a method can use one CODECOPY for a
loop that only pushes zero. The count must have a bound in the facts of
the method. The destination is the current end, the length is exactly
`32 * count`, and the count stays on the stack as the final index.
The copy writes nothing when the count is zero.

[Runtime](Runtime.lean) proves the methods with a fixed number of bytes
after the instructions. The checker compares the literal with the length
of the instructions, the embedded image and all immutable words together.
The literal is `0xffff`, or `0xffffff` when two bytes are too few.
The ordinary proof with `tx_segments` allows any arguments after the image,
so it cannot use this bound. For a plain runtime use
`DAG.Runtime.verified dispatch.stdCore runtimeChecked (by decide +kernel) cd pre`
as in [zero-fill](../../../tests/zero-fill/formal/Statements.lean).
The fixed-length proof does not use shared regions.

**Two lists that grow in one turn.** The one that is handed over last lies below,
at the base, and the other above it. A turn adds at most a fixed number of bytes to
the lower list, and the number of turns is known before the loop. So the upper list
starts that many bytes for each turn after the lower one
(`Wide` and `reserved`). `Room.split` is the reason that they never meet: after
`i` turns the lower list has at most `i` times those bytes. The loop carries both
ends. While the upper region is open a turn may only add to the lower one. It is
neither emptied nor taken before the upper one has gone for the last time
(`Stop`). A turn may empty the upper one and hand it over. Room that the lower
list does not fill stays as it was, and it is paid for as memory. Three lists have
no rule.

**A list as a table.** An `Array U256` that one loop makes, with a `push` at the
end of each turn, is a list of `Pace.words`, and its size is the count of that
loop. Later turns read and write its words by an index: `Grow.peek` is an MLOAD
and `Grow.poke` an MSTORE at 32 times the index past the start. Both stay inside
of the region, so what is known of memory below it stays, and the region has the
same length after them (`cellOf`, `splice`). `inTable` asks for three things:
the place is that of the index, the end is that of the size, and a test on the
way says that the index is below the size. The test is a step of the source,
`Panic(0x32)` where it fails, and `learnt` keeps it as a fact. A loop that only
changes the table is a loop beside the list, as below: its end is one node all
along. In the turn that adds to the table the size is the index of the loop.
`tallied` knows that this is small where the count is.

A table is not always handed over. Where nothing on the way needs it any more it
is closed, `Out.close`: no instruction stands for that and nothing is known of
its bytes from there on. What follows may write storage and meet, as if there had
been no region. `Link.tabled` in [Written](Written.lean) and what follows it are the
side of the source, and [tests/memtable](../../../tests/memtable/README.md) has
such methods. A turn may read a word of a reply while a table is there, as
beside a list. These have no rule: a second table or a list while one is there,
and a turn that adds to it anywhere but at its end.

**A loop while a list lies open.** It stands in a turn of the loop that writes the
list, or after that loop, and is `Grow.loop` again. If it adds to the list it
carries the end, as the loop around it does. If it leaves the list alone the end
is one node all along, which no word of the loop may change (`Head.heeds`), and
there its count can be any word. It may also have a list of its own: that is a
region on the open one, which starts where that ends and is closed before the
turn is over.

What a turn can add is bounded before the turn runs, so the bound of the outer
loop has to cover all that the inner one adds: its count times the bytes of one
of its turns (`far` in `Grow.check`). A count below 2^160 is not enough for that,
since two such counts multiply to more than memory has. `atMost` takes the least
number that a test on the way compares the count with, and [Narrow](Narrow.lean)
keeps such a test as a fact until the word is bound again. For an array the test is
that of the decoder, a length below 2^64. The exporter gives an inner loop room for
that many turns, and `uncounted` in [Generate](Generate.lean) says so where the
source has no such test. A turn starts with what was known before its loop.

Where a test leaves more than 2^64, `atMost` also asks [Bounds](Bounds.lean) what
follows from how the count is made. `bounds` gives the least and the most of a
word from those of its operands, eight operations deep. It knows `add`, `mul`,
`sub`, `div`, `mod`, `and`, `shl`, `shr`, `clz` and the comparisons, and of any
other operation nothing. What may wrap or go below zero can be any word. `clz`
turns the two around, so `2^(256 - clz (2*n))` with `n` below 2^64 is at most
2^65, by the rules of `shl`, `sub` and `clz` alone.

A test of one word against another ties the two, before the list is open as in a
turn. `reach` follows these ties from a word, up for the most and down for the
least, and adds one for each `<`. So `n ≤ m` and `m < x & 0xffffffff` leave `n`
below 2^32 - 1. It goes over all ties at most as often as there are ties, which
is enough for a chain that takes none twice, and stops before that where a round
finds nothing. Tests that go around in a circle end there too.

A test can also compare a word with one that is made from it, as `x ≤ x + y`
does, and then there are ways back to the word at each depth. `Bounds.table`
works out all words of a depth together and has each once, so the cost grows with
the words and the tests and not with the ways between them.
[tests/counts](../../../tests/counts/README.md) has a loop for each. It does not
know these:

- How two words are tied to each other by how they are made: `n - n / 4` is any word.
- A test that came out false on a plain `<`. After `if a < b then return ..` the
  path goes on without `b ≤ a`. `Core.req (decide (b ≤ a))` and `if b ≤ a then ..`
  give it, since a test is a fact only where it came out true.
- The length of bytes that are copied, which still needs a test of its own.

`Link.continued`, `Link.beside` and `Link.heaped` in [Written](Written.lean) are the
three forms on the side of the source.
[tests/lists](../../../tests/lists/README.md) has them, with up to three loops in one
another. These have no rule:

- a loop that adds to the lower of two lists while the upper one is open;
- a loop that writes two lists while another list is open, and a list of its own
  while two are;
- a second loop between one that writes a list and a place where paths meet.

**A region on another.** What a turn hashes, sends, logs or ends with is put
together in a region of its own, `Grow.built`, that starts where the open one
ends, with room before it for the words of its `Front`. While it is open nothing
under it is written, and `Ground` says so: from `lit` to `keep` memory is as it
was. When it is taken the one below is on top again. `Grow.take` hands over all
of a region and leaves it open for more. `Grow.relay` ends the frame with the
last reply, which needs nothing of a region.
A call in a turn changes what RETURNDATASIZE says in the next one. So a loop
with one is refused unless nothing in it, and nothing after it, reads the reply
of a call before its own (`Grow.still`, `Grow.deaf`).

**Pieces.** `bytesOf n x` for `n` below 32 is an MSTORE of the word shifted up,
and the end moves by `n`. What the MSTORE writes behind the piece is overwritten
or not taken. The bytes of a reply are a RETURNDATACOPY of all of it. The reply
is that of the last call, and `replySize` has to be read and bounded first.

**A loop that stops early.** A turn may `break` before it adds its word. It goes
to a JUMPDEST at the start of what follows the loop, with the stack that the
last turn leaves there. The graph has `Quit` for it, with a value for each
carried word, and `Grow.leave` is the step that the checker takes. A word made
between the head and that test from what the loop carries belongs to one of the
two ways, so each side makes its own.

**From the source.** [Reader](Reader.lean) splits what is hashed, logged, sent,
returned or reverted with into words, pieces of them, bytes of the calldata or
of a reply and at most one list that loops wrote, and proves with
[Written](Written.lean) that the steps write the same bytes. Of two lists that
one loop wrote it hands over one after the other. Which one lies below follows
from the order in which the source does that. A hash of words and
pieces alone, as an EIP-712 struct hash or its digest, opens no buffer: it is a
`hash` node with a part for each, whatever their number, and `hashes_fixed` says
that it hashes the same bytes. So a list can grow around it and words may stay in
memory across it. A piece has at most 32 bytes, and more are refused where the
bytes are read. `Core.hashPacked` with over seven parts is refused with `E019`:
`hashBytes` takes any number.
[Export](Export.lean) gives each step a line, `Open`, `Put`, `Peek`, `PutBytes`,
`PutRaw`, `PutReply`, `PutReplyRaw` and one such as `ReturnBytes(64,2,0)` for
what takes them, with the base, how many words lie below it and whether a
selector goes first. That line stands again for each time a list is handed over.
What takes a region on another is one such as `HashOver`: its operands say where
the bytes start and how many they are, and its words are `Put` like the rest. A
method can say all of
[tests/dynamic](../../../tests/dynamic/README.md),
[tests/pieces](../../../tests/pieces/README.md),
[tests/stacked](../../../tests/stacked/README.md),
[tests/pair](../../../tests/pair/README.md),
[tests/lists](../../../tests/lists/README.md),
[tests/counts](../../../tests/counts/README.md) and
[tests/memtable](../../../tests/memtable/README.md). It cannot do this, and
[Test/Tx/Written](../../Test/Tx/Written.lean) has the message of each:

- Write a number that is no byte, or a list of a reply that `replyBytes` does
  not cut to its length. `Tx.relay` returns a whole reply.
- Put another tail of `encoded` behind the bytes of a reply.
- Put anything but words before a list that a loop wrote.
- Give `encoded` a number of tails that the source does not fix. The places are then
  words that a loop writes, and the elements those of the next one.
- Ask for the length of a list where turns add different numbers of words, as
  `encoded [.ofWords out]` does. The loop counts them in a variable.
- Store before the list is handed over for the last time.
- Read a reply in a turn after a later call: that call has replaced it. A turn
  that calls reads the answer before the next one does.
- Grow three lists in one turn, or put two that did into the same bytes. Of two,
  hand over or start anew the one that lies below while the other is open.
- Hand a list over with other bytes behind it and then with fewer. Those bytes
  lie there, and no step takes the end back.
- Return words on a side way while the list is open. `returnBytes` does it.
- Write a list in a side of an `if` that is no join, where both sides return.
  They are checked as two methods, and what was tested before the `if` is not
  known in them. `join_after = 0` makes a join of it.
- Read or write a table that no loop made, one from before a write, or two at a
  time, and write a list while a table is needed.
- Write a list whose length nothing bounds. For an array of the call the decoder
  does. For a count from storage or a reply the source says
  `Core.req (decide (n < 2^64)) []` before the loop. The search asks for it,
  since only it knows the path.

**A word of a reply.** `Grow.said` in [Buffer](Buffer.lean) reads one while a
list is open. RETURNDATACOPY needs memory, and the code has the word at zero for
it, so the search starts the buffer of a method that reads one at 32 or later
(`scratch` in [Export](Export.lean)). The rule asks that the word ends below the
buffer. A place in the reply that is a constant sum of the turn, as `32 + 32 * i`
for a buffer at 32, can be taken for a place in the buffer: the search then finds no
witness and the build fails. Places that `ReplyPlace` computes start at a word of the
reply and do not meet this.

**Beside the rest of the contract.** Tidy copies the steps of a buffer as they
are and what comes before and after them as always, so an index that a turn tests
twice stays tested twice. A region has no such step in it. The methods that
share one keep it, whatever other methods write: [tests/region/bytes](../../../tests/region/README.md).
An arm with a buffer moves with the table when the build orders it: `Asking.same`
compares the steps over the moved nodes, and
[Mutants](../../../tests/region/bytes/Mutants.lean) changes them.
In the optimizer a word that is kept in memory between `Open` and what takes the
bytes lies below `base`. Where the source leaves too little room the witness has a
higher one (`under`): a flow means the same for every `base`, and Tidy compares the
two. The words that say where the bytes end differ then, also the one that a loop
carries for it (`Pairing.turns`), and nothing else may read those. See
[the layout](../../../docs/design/layout.md#words-kept-across-a-buffer).

[Test/Tx/Buffer](../../Test/Tx/Buffer.lean) has the rules on codes written by
hand, with a mutant for each check.

### Osaka costs

The 232-byte dispatcher consumes 12,095 execution gas on a transfer
between two nonzero balances that remain nonzero. Of this, 4,200 goes
to the cold reads, 5,800 to warm writes, 84 to the hashes and 1,756 to
LOG3. An empty recipient slot costs another 17,100. The calldata for
`transfer(0x1111111111111111111111111111111111111111, 10^18)` costs
21,632 including transaction base gas. Receipts use 33,727 and 50,827
respectively. A self-transfer executes in 7,295 gas before the 2,800
refund for restoring a slot. Receipt totals also depend on calldata
and the transaction gas floor. The optimizer's model omits dynamic
storage charges. These are execution measurements on seeded balances.

For scale, an OpenZeppelin
[ERC20 v5.4.0](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v5.4.0/contracts/token/ERC20/ERC20.sol)
subclass with only a constructor calling `ERC20("Token", "TKN")`, built
with solc 0.8.34 `--via-ir --optimize --optimize-runs 500 --evm-version osaka`,
used 34,140 and 51,240 receipt gas in the same two cases. Seed balances
at slot 0 and total supply at slot 2. The 413 gas difference includes
other selectors and token policy. It does not establish a general
compiler saving.

### Calls of unknown code

[Run](Run.lean) has `call` and `static`, and [Calls](Calls.lean) `delegate`,
`callcode` and what is read of a reply. Each call
gives the status and the bytes of the reply. The reader takes `wordsBytes`
of words, `callData` of a selector and words, or `calldata`, all of the
frame's own, or what [`Tx.forward`](#bytes-in-a-callback) gives. Of a reply it takes `replySize`, `replyWord` at any offset,
`relay` and `bubble`, which return or revert with all of its bytes, and
`succeed`, which reverts with them where the call failed. `codeSize` is
EXTCODESIZE. The address is cut to 160 bits in the source as on the machine.

[Open](Open.lean) has a rule for each and [Flow](Flow.lean) a node. What
follows a call is checked once, for **every** answer: any status, any bytes,
and for CALL, CALLCODE and DELEGATECALL any new storage, transient storage,
balance and logs of this account. The rules fix these points:

- The gas of an open STATICCALL is a constant other than `W - 1`, which is
  the closed call's. `W - 2` forwards everything. The other calls take any
  word as gas.
- No call has an output window. RETURNDATACOPY reads the reply, one word to
  the place it is loaded from at once, or all of it before RETURN or REVERT.
  Past the end of the reply it halts, in the source too, so the source
  checks `replySize` first where it wants a revert.
- The reply belongs to the last call. The reader refuses one that is read
  after another call or an ecrecover, or where a loop that calls has run or
  may have run.
- Each call ends a segment. The optimizer works on what lies between two of
  them, and the checker has the source's effects and reads in their order,
  so an SLOAD does not cross a call in either direction. Only `fuse` drops
  one, where the word is known from before a STATICCALL.
- A call may stand in a loop, on one side of an `if` and before a join.
  [tests/payouts](../../../tests/payouts/README.md) has one of each.

`tryCall x ok fail` goes on with the reply on either side, and
`tryCreate x ok fail` with the address or the data of the revert. Both are an
`if` on the answer. They are close to Solidity's `try`, and differ from it:

- Solidity may first check that the account has code and reverts if not.
  `tryCall` runs `ok` with an empty reply, as the EVM does. Ask `codeSize`
  first where that matters.
- Solidity decodes the reply before the success block, and a reply that does
  not decode reverts the caller without entering `catch`. Nothing is decoded
  here. `ok` reads with `replySize` and `replyWord`, and a word past the end
  halts, so check the size.
- `fail` gets the bytes. There is no `catch Error(string)` or `Panic`.

What `ok` or `fail` reverts with ends the frame, as in Solidity. There is no
`try` of the frame's own code: `tryCatch` in `Tx` restores the state, which a
single EVM frame cannot do, so the reader refuses it.

`received` is the value sent with the call as a `U256`, for a payable method
that counts with it. [Query](Query.lean) is `View` with `static` and the reads of the
section below. `Query.preserves` says that
it asks nothing else and ends with the account it began with. A handler in a
`Query` runs where its body reverts, as in Lean. The reader has no rule for
one and says so. What another
account answers is as open as for any call. `replyBytes` cuts a reply to
what RETURNDATASIZE counts, and `replyBytes_eq` in [Open](Open.lean) says that this is all of a
reply that a chain can give.

The fixture with one method for each of these rules is
[tests/calls](../../../tests/calls/README.md), and its Negative file has the
codes that the rules refuse. [tests/router](../../../tests/router/README.md) has a
vault that pays under a transient lock and a router that calls it, a proxy for
the rest. Its Spec proves the source's side of the lock and the bridge that no
callee gets around it.

### Gas, accounts and the end of an account

`gas`, `balance` (BALANCE), `codeSize` and `codeHash` give a word,
`blobhash i` reads the context and `codeWords addr off n` gives `n` words
of an account's code, one to seven, from the byte `off` on. `destroy to`
ends the run. [Open](Open.lean) checks the first four and the end,
[Code](Code.lean) the copy and [Boundary](Boundary.lean) BLOBHASH, which is a
read like TIMESTAMP and asks nothing.

- What follows a question is checked for every word it can answer, or every
  list of bytes. GAS cannot enter a pure span, so no rewrite moves or merges it.
- The copy goes to memory from 0. The rule forgets every word the checker knew
  of memory in the range, and each word is loaded back right after.
- SELFDESTRUCT stands at the end of an arm, with any stack and memory left.

Each keeps the order of effects as a call does. [tests/evm](../../../tests/evm/README.md) has a
method for each, and its Negative file the codes that the rules refuse.

### Creations

`create value salt init` in [Calls](Calls.lean) gives the address and the
bytes of the reply, `installed` the address alone, reverting with those bytes
when it is zero. The initcode is one of the inputs of a call, or
`embed child words` in [ImageDef](ImageDef.lean): a list of bytes with a name of its
own, and then words. The build appends those bytes to the runtime, and the
theorem is about both:

```
Runs cd pre (code ++ child) (dispatch cd pre)
```

[Create](Create.lean) has the rule and [Flow](Flow.lean) the node.

- The initcode is written right before the instruction, from memory 0 on. For
  `embed` the words are stored where the child ends, and one CODECOPY brings
  the child. The rule fixes its three operands: the size of the child, the end
  of the checked code and 0.
- What follows is checked for every answer. Memory is known after it as after
  [a call](#memory-from-one-path-to-the-next): an initcode of words stays, and
  after an `embed` nothing does. No effect or read crosses it.
- The return buffer after it is the creation's. After a success it is empty.
- A creation may stand in a loop or before a join, as a call may.
- An entry embeds one child. A constructor embeds none, since the bytes after
  its code have another meaning. With `immutables` the words follow the child:
  the account has `code ++ image ++ data`, see
  [tests/deployer](../../../tests/deployer/README.md).

`tarn build` writes `out/Witness.hex` with the child in it. `tarn audit`
compares both parts with the Lean literals. The theorem does not say which
address an answer has or that its code is what the initcode returned. The
[bridge](../../../bridges/ethlib/README.md#creations-by-a-contract) says both.
[tests/create](../../../tests/create/README.md) has a method for each form,
and its Negative file the codes that the rule refuses.
[tests/factory](../../../tests/factory/README.md) is a factory whose child is
a Tx project with a proved constructor. Its bridge theorem gives the address
and the code there.

### Discipline for external calls

The closed STATICCALL rule for a satellite or default precompile must
check that **status zero leads to REVERT** before the frame can return
successfully. Enforce this in the checker even if an untrusted reader
or optimizer drops the guard. EIP-150 permits an adversarial gas limit
to cause subcall failure. A closed specification cannot justify keeping
writes or logs on that path.

Fallible operations such as `tryWord` must lower to an open `static` question
with both continuations visible, including failure with empty bytes.
A stateful entry that requires failure atomicity must prove that every
such failure continuation reverts or halts. An open tree alone permits
a program to handle failure and commit. The discipline rules out that
success leaf wherever a gas-induced failure must roll back. This
distinction also requires explicit open-call classification for fallible
queries to known addresses. [RecoverProof](RecoverProof.lean) applies this gate to
precompile 1. Every other call in generated code is an open one, whose
failure the source decides about. A source that goes on after status zero is
still proved, for every answer.

### Claims about a source

A proof about a method unfolds the method and its accessors and hands the
rest to two simp sets. No internal definition of the frame or of the checked
arithmetic has to be named.

| Module | What it gives |
| --- | --- |
| [Claims](Claims.lean) | `Tx.Succeeds`, `Tx.OnSuccess`, `Tx.Reverts`, `Tx.RevertsWith` and `Tx.Keeps`, what a Spec says of a method |
| [Spec/Auto](Spec/Auto.lean), `tx_spec` | Proves such a claim, and `.runs` turns it into one of the bytecode |
| [Spec/Encoded](Spec/Encoded.lean) | The method that a call runs whose data is Solidity's encoding of words, addresses and flags |
| [Rules](Rules.lean), `tx_wp` | `Run.wp` of each action followed by any continuation, for every `allowed` and every postcondition over `Resolved` |
| [Frame](Frame.lean), `tx_frame` | What a slot, a transient word, the logs or a packed field reads after writes and answers |
| [Frame](Frame.lean), `tx_apart` | Inequalities out of `[k₁, k₂, …].Pairwise (· ≠ ·)` |
| [FieldProof](FieldProof.lean) | What a write to any `Field` leaves, with no simp set |
| [Frame](Frame.lean), `tx_storage` | Opens the getters, setters, handles and slots that `storage!` and `struct!` define |
| [Inverse](Inverse.lean), `Run.wp_forIn` | A loop by an invariant `I` and an exit predicate `Q` |
| [Spec/Invariant](Spec/Invariant.lean), `tx_vc` | An invariant that each call of another contract finds and leaves, by parts of a method |
| [Spec/Upholds](Spec/Upholds.lean), `tx_plain` | An invariant of the calls that a predicate picks, as `tarn audit --ethlib --invariant` takes it |
| [Spec/May](Spec/May.lean) | `Yields`, what checked arithmetic answers if it does, `Ran`, the same where it does, and `OnlyReads`, found by instance, loops included |
| [Spec/Methods](Spec/Methods.lean) | From a claim about each method to one about every call, and what a call with a given selector runs |
| [Spec/Apart](Spec/Apart.lean), [Spec/Backed](Spec/Backed.lean) | Slots of a finite list of accounts, and a total that is the sum of what they hold |
| [Triples](Triples.lean), `@[spec]` | The rules of `Rules` as `Std.WP` triples for `vcgen`, an experiment |

A claim of `Claims` takes what other contracts may answer, a condition on the
call and the state before it, the method, and what holds of its result and the
state after it:

```lean
theorem transfer_succeeds (dst : Address) (amount : U256) :
    Tx.Succeeds .any (fun cd s => cd.static = false ∧ amount.val ≤ held cd s cd.sender ∧ ..) (transfer dst amount)
      fun cd s out t => .. := by
  tx_spec [held]
```

Each unfolds to `ends`, which follows the tree of the run. They say less than
their names may suggest in three places, and [Test/Tx/Claims](../../Test/Tx/Claims.lean)
has a theorem of each:

- A method that always reverts has every `Tx.OnSuccess` and `Tx.Keeps`. State
  `Tx.Succeeds` beside them.
- `allowed` and the condition are hypotheses. Where no answer or no call meets
  them, every claim holds.
- A write in a static frame halts, which is no revert: `Tx.Reverts` is false of
  it. That the frame is not static, that no ether is sent and that slots are
  apart is never assumed silently.

`tx_spec [names]` takes the conditions apart into `given_1`, `given_2` and so
on, opens the method and what it calls in the source, and rewrites with the sets
below. The names are definitions of the Spec and rules of its own. `-g` keeps a
part of the method closed, for a rule about it, and the goal that is left goes on
from there, as `callAsset` does in the
[vault](../../../examples/vault/formal/Spec.lean). At its end it refuses an `omega`
or `simp` whose proof takes `Classical.choice`. `Tx.slot (Vault.shares who) cd` names the slot of a mapping,
and `(Vault.shares.field slot).value s` the word in it. No pin covers `Auto`, so
`tarn audit --claim --strict-axioms` refuses a statement that reads it. Such a
statement names the hash, with an equation by `rfl` beside it: `key_slot` in the
vault.

**State a claim of another shape as `Run.wp allowed ..` and never as a
`Triple`.** The
allowed answers of a `Triple` come from an instance that its statement does
not show. Use one inside a proof and leave it by `runTriple`. No Spec of a
project uses `Triples` yet, and questions and loops have no triple.

The rules of `tx_wp` and `tx_frame` rewrite the Specs of all projects. After
an edit to one of them run `make check-tx`: `lake build Tarn Test` alone does
not build a Spec.

A claim starts in one of three ways. `returnedWord` and `returnedWords` take
`f cd s = .pure a t` and leave a goal in `Run.wp`. `returns_iff` turns the
same equation into its exact condition, for an action that asks nothing,
which `tx_silent` shows. A goal in `Run.wp` itself needs neither, and its
postcondition can speak of a revert's bytes, of `halts` and of `destroys`.
[Test/Tx/Rules](../../Test/Tx/Rules.lean) has one of each.

Checked `+`, `-`, `*`, `/` and `%` go on with a word whose value is the exact
result on `Nat`, under the bound that makes it one, or revert with the panic.
[CheckedNat](../Proof/CheckedNat.lean) proves this once for every monad that
can revert, and `Tarn.Spec` uses the same equations.

After `call`, `static` or `create` a proof goes on once for a failure and once
for a success, each under what `allowed` says of that answer. `tx_wp` unfolds
`Locked` and `Preserves` there, and `Own.same_iff` turns "the storage is the
same" into equations to rewrite with. The answer of `recover` is the chain's
and not `allowed`'s. An immutable word is rewritten by `Run.wp_immutable own`,
where `own` says that the account's code is the runtime and then the words.

In a loop, `I i a s` holds before turn `i`. Since a turn may ask, `I` has to
survive `Own.after`: put into it only what `allowed` keeps or what the turn
writes again after the answer. `Q` holds where the loop is left. A break owes
`Q` at once, and the last turn owes it by `finish : I n a s → Q a s`, as in
`forLoop_spec` of `CoreSpec`.
[The payouts Spec](../../../tests/payouts/formal/Spec.lean) has both kinds:
`payAll` keeps "at least `n` is booked", which `Preserves` grants, and
`makeAll` keeps a list of the addresses made, which no callee can change.

Slots of mappings are values of the hash, which is a parameter. A claim that
two of them do not meet has the `Pairwise` hypothesis in its statement, over
the slots that the call touches. `move_apart` of the
[ERC-20](../../../tests/erc20/formal/Spec.lean) is an example. Two keys may
also be equal, as in a transfer to oneself. `Pairwise` would rule that out, so
state instead that equal slots mean equal keys, `key a = key b → a = b`, and
split on `a = b`: `Separation.pair` there. A claim that holds either way
splits on the slots and needs no hypothesis (`move_conservation`). Packed
fields need none: their layout is literal and `simp` computes it.

An invariant of a contract that calls others in the middle of a method is an
`I` with `Does I cd P x Q` for each part of a method: from `P` the part ends
with `Q`, and `I` holds wherever another contract runs. `tx_vc` goes
through a part by its first step. A Spec marks what is true of the contract's
own getters, setters and arithmetic with `@[tx_vc_rule]`, and gives what one
method alone needs in brackets. A Spec cannot have a macro of its own: the
scan of a project's sources refuses it. What is left are claims about words.
`dispatch_all` then makes one claim of those about the methods, and
`Run.wp_reentered` drops `I` from what is assumed of the callees.
[Test/Tx/Spec](../../Test/Tx/Spec.lean) does this for two methods and
[Morpho Blue](../../../benchmarks/morpho-blue/formal/Spec.lean) for the seventeen
that are not views.

A sum over accounts is over a list, `BackedOn`, whose premise `ApartOn` is about
the slots of those accounts. Over all 2^160 addresses that premise would ask
for a hash without any collision among them, which nobody claims of one. The list
has to hold everyone that the calls at hand name.

`Rules`, `Frame`, `Inverse` and the modules under `Spec` stay within
`[propext, Quot.sound]`. `Triples` depends on `Classical.choice` through
`Std.WP`. There is no rule for
`delegate`, `callcode`, `gas`, `balance`, `codeSize`, `codeHash`, `codeWords`,
`replyWord` or `relay`: unfold those, and `Run.wp` ranges over the answers.
All of these are claims in the gasless model.

### Remaining integration work

The reader handles mixed-width returns, intra-method joins, counted loops,
nested mappings, up to seven data words per event, and a limited set of
source primitives. The public dispatcher checks payability. Its standalone
transfer helper assumes its caller already dispatched. Neither imposes
a zero-address policy. Execution equivalence needs no hash injectivity.

For general continuations extend the existing reader's tuple packing,
helper discovery and loop rules with explicit status, return buffer and
frame arguments. Keep `refine_outcome` for stateless regions. For
interaction nodes match questions and visible frames, then prove each
continuation for **every** answer. Use the frame relation at joins and
an invariant with a decreasing bound at loop back edges. A restriction on
answers belongs in a specification proof only.

[Safe](../../../benchmarks/safe/README.md) has these places where its source says
more than the original, or says it in another way, for want of a form:

- **`&&` and `||` whose second side acts.** Lean runs `(← read)` of the second side
  first. `andThen` and `orElse` are written out in its Main.lean.
- **Bytes in memory as an argument of a stub.** `interface!` takes `bytes` of the
  calldata alone, so `isValidSignature` is a `Tx.static` over `encoded` by hand.
- **A `View` with a loop or an answer of any length.** `getOwners` and five more are
  `Tx`, and so `nonpayable` in the ABI, although they write nothing.
- **`return decide p` in a `View`** where `p` compares an address that was read. The
  reader stops at the `Bool.rec` that is left of it, and reads
  `if p then return true else return false`.
- **A read that repeats over a buffer.** [Fuse](Fuse.lean) forgets all storage at
  `.built`. Where the bytes go to a hash or a log nothing is written, and the
  second read of `nonce` could go, for 100 gas in each `execTransaction`.

### Stubs of other contracts

`interface!` in [Interface](Interface.lean) makes a definition for each method, and
each is made of the actions of [Calls](Calls.lean) and [Query](Query.lean): the
gas, `callData` or `Tx.forward`, `call` or `static`, `succeed`, `replySize`,
`replyWord` and `Core.req`. A theorem about a method that uses one reads as if
the source had them written out, and an example in
[the tests](../../Test/Tx/Frontend.lean) states one of these equations by `rfl`.
The selector is a literal that `ABI.keccak256` gives while the macro runs. The
signature is written out, and the macro refuses one that has other types than
the parameters and the answer.

A stub does what solc does around a call: it sends all the gas (`W - 2` for a
STATICCALL, whose rule takes a constant) and no value,
asks EXTCODESIZE first where there is no answer to decode, reverts with the
bytes of a call that failed, and reverts without data where the reply is
shorter than a word or its word is no value of the type. An argument narrower
than 256 bits is a `U256` in the source and is checked before the call. In
`f.tryCall` the function for failure gets the bytes of a call that failed and
nothing else.

**Answers that are no word.** `(CallArray Item) × U256`, a struct of
`abi_struct!`, `CallBytes` or a list is an ABI tuple in the reply. A word of it is
decoded at once. Any other value is a `ReplyPlace` of its type, the byte of the
reply where it starts and a length, as a [`Place`](#structs-with-lists-and-lists-of-structs)
is one of the calldata, and `Item.id.ofReply p` reads a member. [Place](Place.lean) has
the definitions: `answer`, `member` and `item` are made of `replySize`, `replyWord`
and `Core.req`, and [the tests](../../Test/Tx/Interface.lean) state by `rfl` what a
stub is made of.

- An offset and a length lead to no byte past the end of the reply. An offset need
  not be a multiple of 32, as in solc.
- Decoding is lazy. solc copies the answer to memory and tests all of it, and here a
  member that nothing reads is not tested. A method that reads all of an answer
  reverts for the same replies: [tests/replies](../../../tests/replies/README.md)
  compares the two for words that are changed one at a time.
- What does not decode reverts with no data. solc has `Panic(0x41)` for a length of
  2^64 or more.
- The next call replaces the reply, and `replyWord` of the one before has no rule then.
  Read what you need first. A list that a loop wrote can keep it.
- Such an answer of a `view` method is a STATICCALL in `Tx`: a `Query` has no loop.
- `bytes` are read a word at a time, with `wordAt`. A part of a reply is not copied,
  so they are no argument of a call or an event. An array of arrays has no form, and
  neither has a `Bytes4` among several values.
- No theorem says that these parts are the values that Solidity encoded, as
  [AbiPlace](../Proof/AbiPlace.lean) does for the calldata. The tests do.

**Bytes and arrays.** An argument of any length is one of the calldata. `event!`
then gives `logBytes` of `encoded`, and a stub the selector and `encoded`. One
`bytes` that comes last in a call stays `Tx.forward`. A stub of a view never
has that form. An array is copied as it lies in the calldata:

```lean
Core.req (decide (xs.len < 2^59)) []
for i in [0:xs.len] do          -- for addresses alone
  let _ ← xs.item i
let words ← CallArray.bytes ⟨xs.off, wmul 32 xs.len⟩
.. encoded [.., .ofItems xs.len words, ..]
```

`item` reverts for a word that is no address, so what is copied is what
`abi.encode` gives, and [the tests](../../Test/Tx/Interface.lean) prove it of
the words of an array. No buffer is open in the loop, so its turns are
simplified, and any number of arrays may follow each other. The bound keeps
`wmul` from wrapping around, whatever the size of an element.

**Structs with tails.** `lying` in [Interface](Interface.lean) goes through the type
of such a struct as the source declared it. It reads each member with the function of
[Place](Place.lean) that the method itself would use, so what is no value of its type
reverts, and makes an `Arg` of it. Members that are words are read again and not
copied. An array of structs of words is copied like one of words, after a loop that
reads the members of each element where one of them is narrower than a word. What is
sent is new throughout: the offsets of the calldata are followed and never copied.
An array whose elements have tails has no fixed number of `Arg`s, and the macro
refuses it.

## ERC-20 runtime milestone

[Main](../../../tests/erc20/formal/Main.lean) implements a ten-selector
nonpayable entry with minimum argument lengths. [Schema](Schema.lean)
turns `storage!` into literal base slots and nested key lookups. The
reader folds each address into the previous slot using `E.hash2`.
`event!` computes the signature topic during elaboration and emits a
word with up to three indexed addresses. [The lock](../../../tests/erc20/storage.lock.json)
records Solidity types, names, slots, offsets, widths and mapping bases.
An independent solc probe checks the accepted layout. No two fields here
share a word, see [Packed storage](#packed-storage).

The finite and infinite allowance branches both end in `moveTokens`.
Only the finite branch debits allowance. Each later load reads the
updated frame, including when keys alias.
[Statements](../../../tests/erc20/formal/Statements.lean) checks ten
methods, the two ways of the allowance test, routing and upper refinement.
The block of transferFrom checks its own prefix through the allowance test.

[Spec](../../../tests/erc20/formal/Spec.lean) characterizes transfer
success and the exact returned state and event. It derives local balance
conservation for different addresses assuming that their two storage
locations and the total supply cell are distinct. Self-transfer balance
restoration needs no separation. The same movement lemma applies to
both transferFrom branches, with local separation of allowance, balances
and supply. The proofs cover the Approval event and allowance update,
finite spending, preservation of unlimited approval, minting and a
second initialization that reverts with the first frame intact.
`runtime_create` states what the creation frame returns and writes for any
owner and amount, and `runtime_created_once` that `initialize` can only
revert afterwards. The [Osaka fixture](../../../tests/erc20/README.md)
explains the independent Solady comparison and the deployment conditions.

The gasless model abstracts hashes, precompiles and external replies.
The EthLib bridge assumes matching inputs and world state. Exact agreement
requires funding and call depth conditions. Agreement on successful runs
under arbitrary gas requires failure propagation. The proof covers closed
STATICCALLs to stateless satellites and precompiles. An open call is bound to
the EthLib run that answered it, reentrancy and rollback included. The bridge
compares only logs emitted by the current account, so logs
of a callee at another address do not disturb the relation.

## Stock DAG entries

[Reader](Reader.lean) and [Export](Export.lean) supply the production
entry. [Build](Build.lean) is an internal fixture builder for generated
sharing depths, diamonds, runtime loops and buffer exits. It uses the same
graph IDs and proof rules. Neither the reader nor the certificate generator
imports it. The simplification regression uses `tarn_do` directly.

### Checking an entry

1. The export carries predecessor edges including distinct reads,
   writes and logs. The optimizer can share, fold, simplify, keep hot
   words and reduce pure expressions. It cannot merge reads or remove
   unused stores: [`fuse`](#storage-that-is-read-or-written-twice) does that
   before the export, with a proof. Ordered guards must stay on the chain. Moving a guard
   before a static write could turn an exceptional halt into a revert.
2. [Generate](Generate.lean) proposes a witness from the actual IR,
   rewrite map and lowering facts. It replaces each effect row with
   a word variable and leaves its opcode, arguments and order to
   [Flow](Flow.lean). Removed constants can be appended as dead literal
   nodes with checked facts. No generator result is trusted.
3. [Graph](Graph.lean) checks the upper certificate once per entry.
   `Simplify.checks` connects the source to the rewritten graph.
   `factsOk` and `outsOk` connect rewritten IDs to the lowered nodes.
   `upper_ok` uses `refine_outs` to supply equality at any boundary
   under any bounded word environment. Every span uses this same graph.
   A graph of more than 512 nodes or facts is checked 512 at a time
   (`Stretch`), each stretch a theorem of its own, and `upper_of` joins them.
4. [Piece](Piece.lean) builds a local `Ctx` over a suffix of the original
   bytes. `pieceOk` checks instruction boundaries. The stock lower
   checker `crun` checks a whole span and returns stack and memory tags.
   `lift_segment` is the intermediate-state counterpart of `lift_runs`.
   It relocates the checked steps to the original PC via `cstep_next`.
   The span excludes control transfers, code copies, calls and exits.
5. [Boundary](Boundary.lean) checks the next instruction and its operands
   against the source IDs. Reads bind a fresh `wvar` after checking
   independence of retained tags. What memory holds stays known
   where it does not name that word. Reads include persistent and transient storage, caller, address, block
   context, self balance and return data size. Writes and word logs
   (LOG0 through LOG4) thread the current `Own` into the continuation.
   In static frames both halt. The symbolic state is the continuation's
   variable `own` plus ordered updates on graph IDs. Each load executes
   on that current state, including when two keys alias.

### The size of a table

The kernel keeps what it computes until a declaration ends, and computes it
again for the next one. One theorem for a table of `n` methods holds all of
them at once, and a theorem per method that rebuilds an index of the whole
entry takes time in `n` squared. So a check is cut where methods meet, and
what it needs of the whole entry is a literal, checked once.

- **The source.** `tx_dispatch` normalizes the table with its handlers closed.
  Where the table runs a handler, that call is normalized on its own:
  `dispatch.<method>.same`. The value is what one pass over everything gives,
  since the handler is taken before its arguments are rewritten.
- **The link.** `dispatch.link.<method>` says that the source of a method runs
  as its part of `dispatch.read`. `dispatch.link.<method>.part_i` are the rests
  after 16 tests and calls, and `dispatch.link.part_i` what is outside every
  method. `dispatch.stdCore` puts them together. Every theorem goes through
  `addWithin`, so `tarn.kernelHeartbeats` bounds each and not their sum: with
  `Elab.async` the sum was waited for by the last one.
- **The upper certificate.** Past 512 nodes or facts it is checked in stretches
  against `tries`, the indexes of the witness written out. Three theorems check
  the graphs in it, `idsIndex` the names of the nodes. The rest are proposals,
  as the lists of the witness are. `upperCheck` is `Valid`, what `upper` proves.
- **`tidied`.** `alongside` lists what `follow` finds of each arm, and
  `alongside_all` proves that all of them together are what it finds. Past 80
  steps the arms go to several theorems, which share `tidyMatch`.
- **The blocks.** Blocks of 80 steps together are one theorem,
  `blocksCheck<k>`, and each `<block>Check` is its part of it. The code up to a
  block and the tries of the witness are built once for each declaration, which
  for a view is most of what its check costs.

### A large entry

A table of small blocks can be cut between them. One method of a large entry can
be too much for a declaration by itself, and what a check reads of the whole
entry grows with it. So an entry of more than 512 nodes is checked in parts
that [Parts](Parts.lean) puts together. No rule is added, `checkFrom`,
`follow` and `Graph.Valid` are what is proved, and a smaller entry has the
theorems it had.

- **A block.** A part runs about 90 instructions (`most`). `walked` goes along
  the flow to a place, a state with the nodes known to be narrow, and
  `walked_ok` says that the check may go on from there in another theorem.
  `forked` and `meets` give the two ways of a `choose`, and the arms and the
  join of a `branch`, a theorem each. `Found.of` looks for the places. Nothing
  trusts them: the kernel compares each with where the steps lead. Where it
  finds none, the block is checked whole and fails there. A single step is one
  part however long it is.
- **A loop.** `turns` gives the start of a turn, what follows the loop and the
  state at the head with the next index, and `turns_ok` takes the two checks from
  there. In a turn each part has what `checkIn` has as `past`, the word that says
  that a turn leaves and the state after the loop. In `swap` of Uniswap V3 one turn
  took more than 4 GB before.
- **A list.** The steps that fill an open region go in parts by themselves.
  `opens` says where they start. What `Grow.check` knows at a step is a `Stage`,
  and `Grow.walks_ok`, `Grow.ways_ok` and `Grow.round_ok` go on from one: along
  the steps, both ways of a `fork`, and a turn with what follows the loop. The
  last part has the instruction that takes the bytes (`Flow.closing`), and the
  flow goes on from there (`opens_ok`) or has its end (`opens_last`). A list on
  top of another, and what is taken of an open one, are in one part with all
  steps after them. In `observe` of Uniswap V3 one list took more than 4 GB before.
- **The graph.** The reader has checked the trie of `dispatch.read` as
  `read.valid`. `fuses` and `tidyFits` use that theorem, and `tidiedValid` for
  the nodes of `tidied`. Past 1,024 nodes such a theorem is put together from
  several (`Read.addValid`, `lists_next`). Each has the list from where the one
  before it stopped as a definition, `valid0.rest` and so on, and none goes
  through the nodes before.
- **`tidied`.** `follow` goes in parts of about 80 steps (`Match.split`), each a
  theorem `tidyCheck<i>`. What fills a buffer is one step, however many nodes its
  turns have, so a part has fewer steps where there are more than about 13 nodes
  to a step (`stepsWithin`). In Base64 of Solady 25 steps have 2,377 nodes: one
  check of them all took 3.4 GB. A part up to a cut is the check of those steps with
  `pass` after them, whose goal is what is known there (`Goal.join`,
  `tidyAt<i>`), and the next one starts from that. `Match.Follows` is what a part
  shows, and `follows_cut`, `follows_fork`, `follows_meet` and `follows_turns` put
  them together: a cut, a `choose`, a `branch` with what follows it, and a loop.
  They rest on the lemmas that `follow_ok` rests on, and `follow` is as it was.
  The last reply is no part of what is known, so no cut stands between a call and
  what reads its reply.
- **An entry with a region.** `mirror` goes in the same parts, by `mirror_past`,
  `mirror_fork`, `mirror_open`, `mirror_meet` and `mirror_turns`. There the state
  after a part is computed and compared. A buffer of bytes and what follows it on
  the way are one part.
- **The facts** go 24 at a time: each is checked in a frame of all words. In a pool
  of 10,532 nodes one group of 96 took 2.6 GB beside what Lean maps, and four of 24
  took 0.9 GB in 9 s.
- **The bytes.** The code is a number, and cutting byte `n` out of it costs with
  the length of both. `codeList` has the bytes written out and `codeListed`
  says that they are the code's. `bytecode` still names the code.

`fused`, `tidied` and `tidy` are compiled for the files that evaluate them, and
no proof needs that. One too deep for the compiler stays without code, and
`trace.Tarn.segments` says why.

`set_option tarn.parts n` checks an entry of any size this way, in parts of `n`
instructions and without code. [tests/join](../../../tests/join/Parts.lean)
uses it for every kind of part but those of a loop and a list, which
[tests/lists](../../../tests/lists/Parts.lean) has, those of a region, which
[tests/region/loop](../../../tests/region/loop/Parts.lean) has, and the steps that
read and write an array, which [tests/memtable](../../../tests/memtable/Parts.lean) has.

**Over several modules.** Lean keeps what each declaration of a module leaves, so
a very large entry passes any limit in one module even where no check does.
`set_option tarn.checks n in tx_segments ..` ends after `n` theorems and states no
claim. A module that imports that one runs the same line and goes on, since
`tx_segments` makes no declaration that is there already (`Resume`). `Statements`
is the last, has the line without the option and states the claim.

An author of a contract writes no such module and no `tarn.checks`: how a proof is
divided is no part of a source. `tarn build` writes the modules
([parts.rs](../../../src/project/parts.rs)) for a code of 8 KB or more:

- `Witness/Code.lean` has what is in `Witness.lean` otherwise.
- `Witness/Part1.lean` and on have the line `tx_segments` of Statements under
  `tarn.checks 300`, each over the one before it. Each is written and compiled in
  turn. `Resume` says at the end of a module whether more than the claim is left,
  and the first with no more is the last.
- `Witness.lean` imports the last one and has nothing else. So `Statements`, a Spec
  and every other module import `Witness` as ever.

Where Statements has that line in another namespace or under an option, the build
says so and the proof stays in one module. A contract that is a router and facets
is divided by those already: it has `Bundled/` and no `Witness/Part1.lean`.

This bounds what a Lean process keeps from one check to the next, and no single
check. In the proof of [benchmarks/safe](../../../benchmarks/safe/README.md) a process
has 1.5 GB when it starts, 2.6 GB after the first 15 checks and 3.1 GB at the end of
one module. The largest check of all takes 1.8 GB by itself, so there the peak is
that check's, 3.4 GB in one module and in three. It is a loop with its whole body: a
loop is one step of a block, which no part divides yet.

A declaration of an earlier module is not trusted for its name. Each use states
what it needs, so one of another type or value is refused
([tests/join](../../../tests/join/Resumed.lean)). Each module finds the
entry and its parts again, a fixed cost, but not those of a block that is there.
An audit takes a part only with the very text that a build writes for the line of
Statements: one with an axiom, another theorem, other code or another import is
refused before Lean reads it, and so is a part that is missing. It
keeps their objects as it does that of `Statements` and [replays
each](#replay-in-an-audit) by itself. One list (`written` in
[tx.rs](../../../src/project/tx.rs)) says which modules the last build wrote. The
audit keeps the objects of these and Statements alone, and refuses any other source
in `Witness/` or `Bundled/`, however deep.

#### Replay in an audit

`leanchecker --fresh Statements` holds every constant twice, as it was loaded
and as the kernel makes it, and what the kernel keeps of the largest proofs on
top. [replay.rs](../../../src/project/replay.rs) runs `--fresh Main`, which goes
over the library and the source, and then `leanchecker` for each module that
Statements reaches and Main does not, one process each, in the order of their
imports. Such a process takes its imports as the objects have them. Five things
make that say what one replay of all would:

- **Nothing is left out.** The list is the closure of Statements less that of
  Main, from the environment that the probe loaded. It ends in Statements.
- **What is not compared.** A replay makes an inductive type from its
  constructors and compares those and the recursors, but not flags such as
  `isRec`, which decide whether the kernel takes a type for a structure. It never
  compares a constant of `Quot`. [Apart.lean](../../../src/project/Apart.lean)
  has the kernel make each type once more and compares all of it, and finds
  such a constant outside of the toolchain. A replay skips what says that it is
  unsafe, so a safe type may have no such constructor or recursor.
- **What is proved twice.** Lean lets two modules prove one theorem, as they do
  for equations that it makes on demand, and an import of both has the proof
  that it loads last. A replay skips a theorem that an import has. So no module
  after Main may have a name again. Below Main the library has 40 such names,
  three of them with different proofs. `--fresh Main` looks at the last one, and
  a module after it may load another. The modules with the others, `ArrPlain` and
  `AbiDispatch`, are therefore replayed by themselves too. None of these proofs
  may rest on more than `propext` and `Quot.sound`, since the axioms of the claim
  are read from one of them.
- **What is read instead.** `leanchecker X` takes `X.olean.private` whenever the
  file exists, and an import only if `X.olean` says so. It also takes every module
  below `X`. A module with either is not replayed by itself.
- **The same files.** The objects of the project and the library are hashed after
  Lake built them and before the probe reads them. After the last process there
  have to be the same files with the same SHA-256, or the audit fails.

If one of the second to the fourth does not hold there is one `leanchecker
--fresh Statements`, and the audit says why. The toolchain is taken as it is,
since `leanchecker` and the kernel come from it.

An object also lists the names of its constants, and Lean finds a constant by
that list. If the two differ, the audit ends before any replay: no compiler
writes such a file, and a replay goes by the same list.

| At most, in one process | `--fresh Statements` | By modules |
| --- | ---: | ---: |
| [tests/dynamic](../../../tests/dynamic) | 2,260 MB, 197 s | 1,928 MB, 212 s with the rest of the audit |
| Morpho Blue at 11,759 bytes | 3,387 MB, 872 s | 3,053 MB, 1,015 s with the rest of the audit |

The whole audit by modules takes slightly longer than `--fresh Statements`
alone. In the first row the replays by themselves took 173 s, on a busy machine.
The second row is from before `ArrPlain` and
`AbiDispatch` were replayed too, which takes 5 s and at most 1,108 MB.

What is left is the replay of the module with the largest proofs. A contract whose
single proofs are too large gains nothing here, and one with too many gains only
where they are in several modules.

Morpho Blue at 15,889 bytes takes 2.5 GB in `leanchecker --fresh`, and its
largest declaration 0.9 GB. Before, single arms took 3.2 GB.

`tx_segments` without a list of names takes the methods' own, with `receive`
and `fallback`, and `<method>1`, `<method>2` for the blocks after calls.
`blockNames` in [Segments](Segments.lean) is the one place that says so. A list
of names is in the order of the table in the source, whatever order the code
asks in. A block of the table has no such name and goes by its place, as
`program.at<k>`, and so do those that a method is cut into at its checks. A name
after a call whose code lies in another block, since it reads the reply or what
memory had, is a second name of that block. `tx_segments` asks for a list where
two names would be the same or the entry has no table. A list with another
number of names than there are blocks to name is refused before anything is
proved.

The numbers follow the order of the code. A `Negative` or a Spec that names a
block after a call, as in `withdrawDoneBlock`, should give the list,
`states [..]`, so that a call added above does not move the name to another
block. A Negative tests a block with `blockHolds`, `stands` and `refuses` of
[Patch](Patch.lean), which take its `Block` and its `Info`.

What the commands define beside the theorems, in the namespace they stand in:

| Command | Names |
| --- | --- |
| `tx_segments` | `fused`, `fuses`, `tidied`, `tidies`, `tidy`, `tidyMatch`, `tidyFits`, `tidyCheck<i>`, `upperCheck`, `tries`, `rewriteCheck<i>`, `factsCheck<i>`, `pairsCheck<i>`, `srcGraph`, `midGraph`, `lowGraph`, `idsIndex`, `<block>Block`, `<block>Info`, `<block>Check`, `program`, `program.at<k>Block` and so on, `infos`, `blocksFollow`, `blocksCheck<k>`, `blocksStart`, `checked`, `imageSize`, `bytecode`, and for a [large entry](#a-large-entry) `fusedNamed`, `tidyAt<i>`, `tidiedGraph`, `tidiedValid`, `codeList`, `codeListed`, `<block>At`, `<block>Part<i>` and `<block>At<i>`. In another order than that of the source also `asked`, `askedMatch`, `askedTables`, `askedArms`, `askedOpens`, `askedTable`, `askedMoves<i>`, `askedCheck<i>`, `askedSame`, `sourceSame`, and with a `fallback` `opened` and `openedSame` |
| `tx_encoded_call` | `layoutsOK`, `encodedCall` |
| `tx_dispatch d` | `d`, and below it `methods`, `distinct`, `<method>.same`, `link.<method>`, `specialized`, `ap`, `read`, `stdCore`, `run_eq` |

They are in `Verified` or in the project's namespace, which no other file
should add to. Only `bytecode` and `encodedCall` are claims to cite.
[tests/wide](../../../tests/wide/README.md) has a table of 32 methods and
what each stage takes at 8, 16 and 32.

### Storage that is read or written twice

A field of a packed slot is read with its slot and written back with it, so
two fields in a row read one slot twice and write it twice. [Fuse](Fuse.lean)
takes that out of the entry: `Entry.fuse` goes from `Flow` to `Flow` over the
same nodes, and `fuse_eval` proves that the entry it leaves runs as the one
that was read, for every image, argument, call and state. What
[is known on the way](#what-is-known-on-the-way) then makes it simpler still.
`tx_segments` and `tx_deploys` write out what is left as `tidied` and check
the code against it. The theorem still names the source. The spec layer and
the bridge see nothing of it.

- **A read that repeats.** What was last read or written at a key is known, a
  read of that key becomes `.alias`, and the word it had is used again. A
  write forgets the other keys of its store, unless the two are known to
  differ. Reads of anything else, logs, guards and arguments change no
  storage and forget nothing. Neither do a STATICCALL, a precompile, a
  question about an account, and copies of code and of replies: whoever
  answers cannot write (`ask_same`). A CALL, CALLCODE or DELEGATECALL may come
  back and write, and forgets everything, as a creation does. Both arms of
  a fork know what was known before it. Where they meet, a key is known if
  both arms leave the same word there. An arm that ends has no say.
- **A loop.** What was known before it is known in every turn and after the
  last, if no turn calls, creates, or asks, statically or not, and every
  write of the body goes to the other store or to a key known to differ.
  What the turn itself reads is known until its end only.
- **A write that the next one covers.** It goes if the next write of the same
  key follows with nothing between but aliases, arguments, other writes, and
  reads of the environment, of the other store or of a key that differs. A
  guard or a log may stand
  between too, if a write or a log that stays was before: the frame is not
  static then. Without one the first write is what makes a static frame halt,
  and a guard that fails after it would make a revert of it (`static_sees` in
  [the tests](../../Test/Tx/Fuse.lean)). A read that may be of the same key, a
  question, a call, an exit, a join or a loop keeps the write. So does a
  STATICCALL: its callee can call back and read what is there. The first pass
  makes aliases of the reads that would keep it. A setter of a field narrower
  than 256 bits has such a guard, so the first write of a method often stays
  where the source sets two of them in a row before anything else.

Two keys are the same where `twin` finds nodes of one form, so a mapping's key
that is hashed twice is one key. Two keys differ where both are constants, or
one word with two constants added that differ modulo 2^256 (`apart`), as the
slots of one struct are. Any other two may be equal at run time. A
node must not depend on a word that is bound in between: words have the
numbers of their nodes (`named`), so it is enough that the node comes first
(`avoids`, `steady`). An entry whose words have other numbers is left as it
is.

`.alias y j` binds word `j` to the value of node `y` and has no instruction.
In the check (`rename`), one slot of the stack that holds `y` holds `j` from
there on. `Flow.eval` binds the value modulo `W`, as a read does. The checker
needs no such step in the code: `exactIs` says that what lies in the slot is
below `W`. In the text of the graph an alias is a `Carry`, and a write that is
gone leaves the number 0 in its place, off the chain.

The warm read that goes costs 100 gas and an alias at most a DUP. A path that
reverts between the two reads can cost those 3 gas more, since the word has
been kept for nothing. The table of both forks is in
[Gas of the Tx projects](../../../docs/design/tx-gas.md).

### What is known on the way

A source checks what it does not know to hold: that a counter of 64 bits does
not wrap at 2^256, that an index is below each of two lengths that are equal,
that a word it compared with `2^160 - 1` has no higher bits. [Tidy](Tidy.lean)
leaves these out. [Tidying](Tidying.lean) proposes a second entry with nodes
of its own, and says for each step of the first whether the second has it.
`tidyOk` walks both side by side, and `tidy_eval` in
[TidyProof](TidyProof.lean) proves that the second runs as the first. The
proposal is trusted for nothing: `tidies` is one `decide +kernel`. If the
search finds nothing that passes, the entry that `fuse` leaves is used.

What the walk knows at a point:

- **Bits.** The bits each node can have, from constants, AND, OR, shifts, sums
  and products that stay below 2^256, comparisons, CALLER, ADDRESS, the
  address of a creation and the flag of a call. A field of a packed slot is a
  shift and a mask, so its width comes from there.
- **Tests.** Which tests came out how: both sides of an AND that held, what an
  ISZERO says of its operand, an upper bound from LT, and equal words from EQ.
  A fact ends with its arm. Every turn of a loop knows the head's test, and
  what follows the loop knows that the index is the count.
- **Equal words.** Those of an EQ that held, and an alias with its source.

What goes because of it: a `require` that holds, a comparison with one value,
a mask that covers all the bits there are, a shift by zero, and OR, XOR or ADD
with zero. For a slot that is put together from fields, `cut` follows a mask
down to the parts that it keeps. A part that no later field keeps is not
computed, and a slot that is written over whole is not read. A `require` that
goes was never going to fail, so no revert changes.

Where [arms meet](#paths-that-meet) what was known before the test is known
again, and each word that the arms name is a whole word. What an arm found out
ends there. At its `pass` the walk checks that it knows no less than what the
rest starts from (`Seen.under`), so the rest is walked once.
A word of the join that nothing reads goes: the second entry has no node for it,
and its arms do not name it. The optimizer keeps such a word on no stack, so the
check of the code could not find it there ([tests/unread](../../../tests/unread/README.md)).

A `branch` written with [Build](Build.lean) has no line for the join in its
graph, and such an entry is left as `fuse` leaves it. The trace of the build
then has `tidy skipped: a join has no line`, and any other reason why the
search gave up is named the same way.
Facts are about words and never about storage, and a bound of one word by
another that is no constant is used only for its bits.

The check of the code has one rule of its own for this. The machine is stuck
at a CALL of an address above 2^160, so the code had to mask it in sight of
the call. [Narrow](Narrow.lean) carries the nodes that are known to be below:
by a test against a constant, by CALLER or ADDRESS, or as the address of a
creation. `checkFrom` in [Flow](Flow.lean) passes them on, and `ask` takes the
address of a node on the list as it is, and the length of
[bytes](#bytes-in-a-callback) only of one. The list is empty where a method
begins, and a node leaves it when a word is bound that it may read. A turn of
a loop starts with what was known before the loop, less the nodes that may
read the index or a carried word: `loop_ok` gives a turn an environment that
differs from the one before the loop in those words alone. The same holds in a
loop that writes a list. A test that came out true and compares a word with a
number up to 2^128, or with another word, is a fact as well (`isTest`, `caps`,
`learn`).

Of the length of bytes the checker takes what a test said and not what a mask
says. `x & 0xffffffff < 2^64` always holds, so nothing but the checker needs that
test. `lengths` in Tidying says of each length whether the checker has seen a test of it, in the entry as it was
and in the simpler one. Where only the first has it, `find` runs again and keeps
the first test on the way ([tests/witness](../../../tests/witness/README.md)). It also
makes one node of that length and of the one in its test, while a buffer is open
too ([tests/pieces/lengths](../../../tests/pieces/README.md)). All else that is
computed there stays as it is.

### Each rule, its mutant and its users

This table is of Phase 11d and stays as it was then. *Refused* is what the
check turns down where the rule would be unsound: a source that differs in the
one fact under the same proposal, or a proposal that claims too much. Names
without a file are of [Test/Tx/Tidy](../../Test/Tx/Tidy.lean) for Tidy and
Narrow and of [Test/Tx/Fuse](../../Test/Tx/Fuse.lean) for Fuse. *Needed by*
was measured with the rule taken out of a copy of the checker: those projects'
certificates then fail, or `fuse` leaves another entry. 18 runtimes and their
constructors were tried. A rule with no user there is held by its tests alone.

| Rule | Refused | Needed by |
| --- | --- | --- |
| **Tidy: bits** | | |
| AND | `count (2^64)`, `again (2^64)` | deployer, pool, vault |
| OR, XOR | `joined` of 256, and with ADD | batch, errors, payouts, pool |
| LT, EQ, ISZERO are 0 or 1 | `sign` with SUB, XOR, OR | 15 projects, all but create, phaseb and tx |
| ADD below 2^256 | `count (2^256-1)` | vault |
| MUL below 2^256 | `product` with a factor of 65 or 256 bits | pool |
| DIV by its dividend | `part .div` of 65 bits, and with its operands exchanged | none |
| MOD by its first operand | `part .mod` of 65 bits | none |
| SHL by a constant | `halves` by 127 | pool, vault |
| SHR by a constant | `shifted` by 95 and by a word | pool, vault |
| CALLER, ADDRESS | `who` with ORIGIN; `rejectWideOwner` in vault | 13 projects |
| CREATE, CREATE2 | `child` with GAS, a reply, an argument or EXTCODEHASH, and as 159 bits | create, deployer, factory, payouts |
| The flag of a call | `sent` with GAS, a reply or an argument | calls, errors, factory and its wallet, payouts, pool, router and its vault |
| An index has the bits of its count | `bounded (2^65-1)` | none |
| **Tidy: operations with one value** | | |
| LT that the bits make true | `below m64 m64`, `below (2^65-1)` | none |
| LT that the bits make false | `above m64 (m64-1)`, `above (2^65-1)` | pool |
| A sum is not below its operand | `needed (count (2^256-1))`; `rejectWideNonce` in vault | vault |
| The operand by another name | `again (2^64)`; `rejectMisnamed` in vault | vault |
| **Tidy: operations that leave a word** | | |
| AND with a mask that covers it, or a part of a packed slot (`cut`) | `bareWord`, `halves (low-1)`, `halves (low+2^128)` | 15 projects need one of the two, pool and vault `cut` |
| OR, XOR, ADD with zero | the same with 1 | pool |
| SHL, SHR by zero | the same with 1 | deployer, errors, pool, vault |
| EQ of a flag with 1 | `flag 3 1`, `flag 1 0`, `flag 3 2` | 10 projects |
| A read whose word is written over | `halves (low+2^128)` | vault |
| A word of a join that nothing reads | `unread` and `pair` with the word read, and left out of one arm | unread |
| **Tidy: tests on the way** | | |
| A test that held holds | `arms 2 3`, `lengths` without its first test | batch, errors, payouts |
| A test that failed fails | `arms 3 2`, `needed ways` | errors |
| Both sides of an AND that held | `sided` with OR, XOR, ADD, and of one that failed | none |
| Both sides of an OR that failed | `sided` with AND, XOR, ADD, and of one that held | 15 projects |
| `x < c` held bounds `x` | `under (2^160+1)` | none |
| `c < x` failed bounds `x` | `ranged (addr+1)`, `fork`; `rejectHighBound` in payouts | 15 projects |
| EQ held: one word for the other | `lengths` with LT, `lengths` without its first test | batch, payouts |
| EQ held: the bits of the other | `equals` with XOR, with other words and without its test; `either` | none |
| A turn knows its test | `walk 8` | batch, errors, payouts |
| After the last turn the test failed | `needed` in a turn of the same test | none |
| After the last turn the index is the count | `asCount true` | none |
| **Narrow: an address without a mask** | | |
| `c < x` failed | `facts (ranged (addr+1))`; `rejectUnboundedAddress` in payouts | calls, payouts, factory/wallet, router/vault |
| `x < c` held | `facts` under `2^160+1` | none |
| Through ISZERO and an OR that failed | `facts` with the test the other way, `oneOf` that held | calls, payouts, factory/wallet, router/vault |
| Through an AND that held | `two` that failed | none |
| CALLER, ADDRESS | `rejectOrigin` in calls | errors, router/vault |
| CREATE, CREATE2 | `rejectGasAsChild`, `rejectAfterChild` in calls | factory |
| **Fuse** | | |
| A key that is read or written again | a write, a call or a creation between | errors, pool, vault |
| Constant keys that differ | a key from the calldata | pool |
| Known where arms meet, if both leave it | arms that write different words, or one that writes | none |
| Known through a loop without calls | a turn that writes the key, may write it, or calls | none |
| A write that the next one covers | a read of the store, a call or a way out between | pool, vault |
| The same past a `require` | `static_sees`; `keepsFirstWrite` in vault | pool, vault |
| The same past a log | as past a `require` | none |

### A schedule for each method

The optimizer builds the whole contract with several schedules and keeps one.
With effects in order one method can gain from what costs another, so it then
builds each arm of the dispatch by its own: as the dispatch is, with or without
rearrangement, with exact order, with wide swaps, and with values computed
again under pressure. The last method has no branch of its own, so its arm is
what follows the last branch. In a contract with a loop there are two more
schedules, one with few moves before an operation and one with a wider search,
and each is tried also with the words popped that the arm does not use. The
cheapest for each arm are put together twice, by gas and bytes and then by gas
alone, since a revert that two arms share is counted in the bytes of one. Where the contract has a
`receive`, the arms are those behind the test for calldata. Before a `fallback`
the ways that no method takes meet behind the table: a method has the ways that
do not come there, and a leaf that only goes there is no arm. Where a table is
split by a comparison the dispatch goes on on both sides, and the arms are
numbered as they are laid out. The first 128 arms can have a schedule of their
own (`ARMS`), and a build of more says so.

The two wider schedules take most of the time of a build, and arms without a
loop keep them too, so neither the kind of an arm nor a limit on the work can
leave them out without changing the code. What they ask is mostly the same
each time: [repeats.rs](../../../src/codegen/repeats.rs) keeps what a search
found, under names for the values that do not depend on the arm, and counts
the work again as if it were done. So every limit is met where it was, and the
code is the same byte for byte.

`improves_ways` compares the new layout with the one it would replace way by
way. No way that returns may cost more, and neither may a turn of a loop from
its own head: what is saved before a loop is saved once. A way that reverts may
cost up to 16 gas more, as in every other layout, and that is counted from the
layout these steps begin with too, so that a second step does not add another
16. The whole has to be cheaper over `--runs` calls of each way, by its gas or
by its bytes alone. A contract that `txgas --against` does not cover is held to
this by the model alone. This is in [main.rs](../../../src/main.rs) and
`Options.arm_forms`. The checker sees one code and knows nothing of it, and a
stateless contract does not take this path.

This runs up to three times, each time from the layout kept before:

1. A byte costs 200 gas, as under Osaka, and the operands of an EQ or ADD
   come as the source has them.
2. They may come in either order, which leaves out a SWAP1. The checker reads
   both (`Op.comm` in Check.lean). An arm may also take the schedule it had
   and only drop the SWAP1.
3. A byte costs what it does on the fork of the project: `fork =
   "glamsterdam"` in Tarn.toml, the default, stands for 1,530 gas and
   `fork = "osaka"` for 200, which leaves this step out.

The price of a byte comes last because it buys no gas. At 1,530 gas and 2,000
runs a byte is worth 0.77 gas of every call. Used from the start, that price
made payouts 74 bytes smaller and each of its methods 4 to 11 gas dearer. After
the first two steps it can only choose among layouts no dearer on any way that
returns, and there 200 gas already prefers fewer bytes at the same gas. So far
it changes nothing: each project under tests/ has the same code by either
fork. That is a result of this search and no upper bound: step 3 takes its
candidates from the layouts that step 2 made at 200 gas a byte (`Laid`), and
only the mix of them (`lay(mixed)`) is laid out at 1,530. `push_const` keeps
the price of Osaka for the same reason: a shorter constant costs an instruction
more.

Steps 2 and 3 and the shorter labels below cost build time. With one warm Lean
cache tests/pool builds in 57 s, and took 42 s before them. Step 3 is about 1 s
of that.

### Blocks and labels

No code falls into a block after a RETURN, REVERT, STOP or JUMP, so the order
of such blocks is free, and a jump to a place below 256 needs PUSH1 and not
PUSH2. Both cost 3 gas. [narrow.rs](../../../src/codegen/structured/narrow.rs)
moves the blocks that most jumps lead to, the shared reverts first of all,
next to the dispatcher and shortens the labels. It is the last step of a
layout, so sizes are compared after it. It gains nothing where the dispatcher
and the last method pass 256 bytes by themselves, as in permit, pool and
vault. The checker follows the code from the jumps and needs no change.

### Code that is shared

With `opt = "size"` in Tarn.toml fewer bytes come before less gas. Four things
change in the optimizer, and none by default:

- Of the layouts that were tried, the one that is smallest in the end is kept.
  Before anything is shared, no way that returns and no turn of a loop costs
  over 35 gas more than in the layout that gas alone would have
  (`Structured::improves_ways`). A way that reverts has no such limit. Between
  the graph's order and that by first use the smaller one may also win where all
  ways and turns together cost no more (`Structured::stays`).
- An exit leaves dead words on the stack.
- A mask of more than 40 bits, 2^n - 1, is computed in 6 bytes and 14 gas:
  PUSH0, NOT, PUSH1 n, SHL, NOT. A PUSH takes 21 bytes for the mask of an
  address. Each use costs 11 gas more, in a turn of a loop too, and nothing
  limits how many a way has. SHR would save a NOT, but the checker has no rule
  for SHR of a literal.
- [outline.rs](../../../src/codegen/structured/outline.rs) goes over the
  finished code. Stretches of the same instructions, with the arms that they
  jump to, become one body. Each place where one stood pushes the address
  behind it and jumps there. The body carries that address below the words that
  it takes, and its last JUMP goes back. No body calls another and none has a
  loop.

A call costs 24 gas, and 3 for each SWAP that moves the address, 33 at most. A
stretch that ends the call has no way back and costs 12 or 15. How many calls a
method makes has no limit, and a turn of a loop or a way that reverts can make
them too.

The limit of a deployed code holds for both goals. `deposit` in
[tx.rs](../../../src/project/tx.rs) counts what the account holds: the runtime
with the initcode that it embeds, and the immutable words. A build for size
over the limit, or with no layout, is made again for gas, which shares code
until it fits (`within`). A layout that is too long for the offsets of its data
counts as none, in either build.

The stack is measured again in the finished code, along each use of a body
(`depth::shared`). If that or the search for the witness fails, the build says
so and gives the one for gas.

The checker follows the literal address through the body as any other word of
the stack. So nothing joins two uses of a body: each runs through it by itself,
with its own words. Three definitions in [Flow](Flow.lean) allow this:

- `Layout.sites` says for each place in a body how many words lie above the
  return address there. A JUMP out of a body has 0, since the address is on
  top, and so has a JUMP into one. A JUMP between two places of a body has at
  least 1, for the label that it takes.
- `Layout.key` is what spans and joins go by. It is the PC, and in a body
  `r * 65536 + pc` with the return address `r`, which it reads from the state.
  A body that ends the call gets a small number from its caller in place of
  `r`, unless nothing in it needs a name.
- `Layout.next` runs the span of a state, and at a JUMP with 0 goes on at the
  literal on top (`hop`, `hop_ok`). It keeps what is known of memory. At any
  other JUMP it stops: where two ways of a body meet, that is the end of an arm
  ([tests/outline/meet](../../../tests/outline/meet/README.md)).

No loop goes into a body, but the head of one can stand right before a JUMP
into it ([tests/outline/turns](../../../tests/outline/turns/README.md)). The
turn ends at that head, so the search takes it before it follows the JUMP.

`next_ok` holds for any `sites` and any key: a wrong one finds no span, or one
that `advance` refuses. Without `sites` the layout, its keys and the text of a
witness are what they were. The proof is as long as without sharing, since
every use is checked.

The search looks at instructions and not at helpers, so it also finds what no
helper names, such as a common end. It misses a helper whose copies were laid
out in different ways. For a contract over the limit of a deployed code
[unify.rs](../../../src/codegen/structured/unify.rs) goes first and lays out one
body for such copies, where the helper is arithmetic on at most five words
([tests/outline/depths](../../../tests/outline/depths/README.md)). The checker
follows it as it does any other, and a call costs 60 gas at most. For Morpho Blue the runtime goes from 15,889 to
10,473 B, and its dearest method pays 454 gas more. Its `accrueInterest`,
inlined four times, still takes 2,432 B there, where one copy is about 1,116 B.
[A region](#regions-in-a-project) is found in the source and takes such a
helper. The figures here are of builds without one.

Both builds of two projects on the same calls, in revm under Osaka: execution
gas, and how often the run enters shared code. The methods of Morpho Blue are
those ported so far, and [tests/pool](../../../tests/pool) goes from 3,211 to
2,791 B. Of the ways measured in a method, the one that gains the least or
loses the most is shown. A method that shares nothing gains from its exits.
The rows of Morpho Blue are of a build that pushed its masks, and
[its README](../../../benchmarks/morpho-blue/README.md) has the whole port. In
tests/pool each call computes three masks, 33 gas of what it pays more.

| Project | Method | `"gas"` | `"size"` | More | Entries |
| --- | --- | --- | --- | --- | --- |
| Morpho Blue | `supply`, with a fee | 42,030 | 42,484 | 454 | 15 |
| Morpho Blue | `withdraw`, with a fee | 42,087 | 42,538 | 451 | 15 |
| Morpho Blue | `setFee`, with a fee | 32,869 | 33,158 | 289 | 9 |
| Morpho Blue | `supplyCollateral`, with a callback | 17,401 | 17,644 | 243 | 8 |
| Morpho Blue | `accrueInterest`, with a fee | 29,333 | 29,480 | 147 | 6 |
| Morpho Blue | `createMarket`, without a rate model | 120,373 | 120,511 | 138 | 4 |
| Morpho Blue | `flashLoan` | 10,727 | 10,808 | 81 | 3 |
| Morpho Blue | `isAuthorized` | 2,639 | 2,678 | 39 | 3 |
| Morpho Blue | `isIrmEnabled` | 2,590 | 2,589 | -1 | 2 |
| Morpho Blue | `position` | 4,762 | 4,756 | -6 | 1 |
| Morpho Blue | `setAuthorization` | 24,810 | 24,792 | -18 | 1 |
| Morpho Blue | `nonce` | 2,567 | 2,549 | -18 | 1 |
| Morpho Blue | `isLltvEnabled` | 2,554 | 2,524 | -30 | 1 |
| Morpho Blue | `owner` | 2,486 | 2,455 | -31 | 1 |
| Morpho Blue | `feeRecipient` | 2,472 | 2,440 | -32 | 1 |
| Morpho Blue | `market` | 6,901 | 6,866 | -35 | 0 |
| Morpho Blue | `idToMarketParams` | 11,066 | 11,030 | -36 | 0 |
| Morpho Blue | `setOwner` | 6,584 | 6,543 | -41 | 0 |
| Morpho Blue | `enableIrm` | 25,834 | 25,788 | -46 | 0 |
| Morpho Blue | `enableLltv` | 25,742 | 25,694 | -48 | 0 |
| Morpho Blue | `DOMAIN_SEPARATOR` | 398 | 350 | -48 | 0 |
| Morpho Blue | `setFeeRecipient` | 8,688 | 8,635 | -53 | 0 |
| tests/pool | `swap` | 31,685 | 31,933 | 248 | 7 |
| tests/pool | `mint` | 36,672 | 36,898 | 226 | 6 |
| tests/pool | `burn` | 36,156 | 36,360 | 204 | 5 |
| tests/pool | `seed` | 60,385 | 60,532 | 147 | 4 |
| tests/pool | `collect` | 13,097 | 13,220 | 123 | 3 |
| tests/pool | `setFee` | 6,248 | 6,311 | 63 | 1 |

`tightCode` of the [EthLib bridge](../../../bridges/ethlib/README.md) takes no
JUMP to an address from the stack. Code that nothing follows passes by
`plainCode` all the same. Before immutable words or an embedded contract
`tarn audit --ethlib` checks shared code by `flowCode`, which follows each
return address to the JUMP that takes it. It adds no premise for that. A jump
whose address it cannot follow is refused before any proof.

[tests/outline](../../../tests/outline/README.md) has the gas of both builds, and
its Negative file changes the return address, a JUMPDEST, `sites` and the words
that a body leaves.

### The dispatcher stays in source order

A test that does not match costs 22 gas (PUSH4, DUP, EQ, PUSH, JUMPI). The
first method pays one test, the second two. No other order or shape keeps
every method at what it pays now:

- Any other order moves some method behind one more test, 22 gas.
- A binary search tests a range before a selector. The first method would pay
  for it on top of its own test. After the first test the second method would,
  and so on down the list.
- A jump by a table costs the first method more than its one test, and the
  checker takes literal jump targets alone.

A tail shared by two ways that return costs one of them a PUSH, a JUMP and a
JUMPDEST, 12 gas, or 1 gas where the other falls into it. The rule of no
dearer way rules both out, so the bytes of such tails stay: the two ways of
`transferFrom` in erc20 and the ends of `payOne` in payouts.

### Tests that jump where they fail

A source test is `ISZERO(x)` more often than not: no carry, enough calldata,
no lock. [polarity.rs](../../../src/codegen/structured/polarity.rs) has the
code test `x`, unless something else reads the ISZERO, and jump where the
source test fails. The way on pays no ISZERO and no JUMPDEST, 4 gas less for
each test.
A call that fails there costs 2 gas less. A `require` of two equal words has
no ISZERO to leave out: `lower.rs` puts an XOR beside its EQ, and the code
tests that one unless something else reads the EQ.

Checks with the same revert data jump to one stub.
Arms that end in the same bytes of PUSH, DUP, SWAP, POP, MSTORE and REVERT
are one as well, such as those of a custom error with its words at the same
depth. A step that computes keeps an arm apart, since its witness names nodes.
A test that holds where its word is not zero, such as `caller = owner`, has
its REVERT inline.

`fork` in [Control](Control.lean) returns the two ways of a JUMPI, first where
the source word is not zero. It reads the polarity from the tag on the stack:
the word itself, or what the graph says it is the ISZERO of. For an EQ it can
be the XOR of the same two words (`zeroOf`), whose node the tag right under
the jump target names. In both cases the ways change places. Nothing in the witness says which, and nothing says that a
revert is shared: every test checks the bytes where it leads.

### Memory from one path to the next

A mapping's key is hashed from two words of memory. The second access of the
same mapping needs the base slot there again, and storing it costs 9 gas or
less. The checker follows what memory holds as a list of tagged writes, and
keeps that list where nothing is written:

- **A fork.** A JUMPI writes no memory, so both ways know what was known
  before it (`jumps`). An arm that writes is on its own from there.
- **A word that is bound**, by a read of the state or an alias. `remember`
  keeps the writes that do not name the word. A write that does name it stays
  in its place as one of unknown content: were it left out, an older write to
  that place would be found.
- **The head of a loop.** The state there may say what memory holds. `keeps`
  asks for it of the way in and of the end of every turn, and only of words
  that no turn binds. A word that is stored before the loop is then not stored
  in a turn, and a call without a turn has it after the loop as well.
- **A call or a creation whose input is words.** The code stores them where
  the checker sees it, and the output window is empty (`writeReply` of no
  bytes), so all of memory is known after it as before.
- **A word that a rule copies.** A word of a reply or after the code is known
  where it was copied to, and the answer of ecrecover at 128. What lies beside
  it stays.

Where the arms of a `branch` meet, nothing is known of memory. Nor is it after
an input of as many bytes as the caller says (`whole` and `tail`), an image
that is copied for a creation, or a copy of the code of an account. A
write over a known word ends what was known of that word, one byte as well.

The optimizer holds the same facts in `Builder::held` and leaves out a store
of what is there. It spills no word that is read after an effect that leaves
nothing (`Effect::forgets`), and none into the words that an effect stores
([layout](../../../docs/design/layout.md#spills-and-scratch)).
`Builder::enter_turns` stores a word before the head where the turns
and the code after the last turn both store it at one place. A word that only
the turns store is left in them, since a call without a turn would pay for it.

### What no turn changes

A node has no effect and cannot fail, so the code may compute it anywhere its
operands are known. The checker needs no rule for a computation that is done
before a loop: `headOk` takes any node on the stack that comes before the
first word a turn binds. That leaves out whatever a turn binds or computes
from it. A test that reverts is no node. It stands in the entry where the
source has it, so before the loop it would run for a call without a turn, and
the check refuses that code.

The optimizer keeps such words on the stack from turn to turn
(`turns::plan`), wide constants and words of the calldata among them. A call
may take any number of turns, so of two copies of a source the one with a
dearer turn is not taken for a cheaper way to the loop. One with a cheaper
turn is taken for that alone if no way that returns gets dearer. The rule for
a new layout of one copy is the one [above](#a-schedule-for-each-method): no
way that returns may cost more, and a call without a turn is one of them. Some
of the schedules are tried for the sake of that call: those that pin no wide
constant for the whole contract (`bare`), and those for contracts with a loop
alone. `Method::typical` weighs four turns beside one way through, where no
turn is dearer.

What is refused, in [Test/Tx/Memory](../../Test/Tx/Memory.lean) unless named:

| Claim | Refused |
| --- | --- |
| Memory after a fork | an arm that writes one byte or word over it |
| Memory after a word is bound | the write that names it, and an older one below it |
| Memory at the head | not stored on the way in, written over in a turn, a word that a turn binds; `rejectMemory`, `rejectStaleMemory`, `rejectBaseSlot` in batch |
| A word on the stack at the head | the index as one that stays; `rejectHoistedAddress` in batch |
| A test before the loop | `aheadOk each`: it reverts a call without a turn |
| Memory after a call | a word that the input went over, whole or by one byte, `called`; any word after a `whole`, a `tail` or an image, `left` |
| The XOR for an EQ | the XOR of other words or of the same two in the other order, SUB, an EQ for the XOR, in [Test/Tx/Fork](../../Test/Tx/Fork.lean) |

What is refused of a loop in a loop is in the Negative file of
[tests/nested](../../../tests/nested/formal/Negative.lean). Words that go from one arm
to the other are not covered.

### Joins, loops and results

[Control](Control.lean) checks JUMPI, jump destinations, and either a
JUMP or fallthrough into the same cut. Both arms must establish the
same live stack tags. Facts about memory are forgotten there. `Flow.branch`
contains the continuation once. The proof checks it once for every
admissible environment and store, then applies it to each incoming
edge. Arms can leave different stores and logs. The builder takes
`Build Unit` arms and uses a zero control token, so distinct branch-local
values cannot be merged into a new user register at the cut.

#### The return buffer where paths meet

A call, a creation and ecrecover leave a reply, and `Flow.eval` hands it to
what follows in the same path. The paths to a join, or the turns before the
head of a loop, may leave different ones. `Flow.eval` does not carry the
buffer across such a cut: what follows sees the one from before the branch or
the loop. So the checker asks for one of two things there.

- The paths to the cut leave the buffer alone (`Flow.still`).
- Nothing after the cut reads it before the next call (`Flow.deaf`): no
  `replySize`, `replyWord`, `relay` or `bubble`. For a loop this holds of the
  turn and of the rest.

`deaf_eval` says that a deaf flow gives the same run for every buffer, and the
proof of the cut is for any buffer that the paths can leave. The model of the
machine keeps the real buffer all along, so nothing about it is trusted.
Loops of a source have such a cut, and [joins](#paths-that-meet) where a method
is large enough. The kernels of [Build](Build.lean) have joins too, and
`Notify` in [tests/phaseb](../../../tests/phaseb/formal/Fixtures.lean) calls
before one.

#### Programs of blocks

[Cfg](Cfg.lean) states a program as a flat list of blocks. The body of a block
is a `Flow`, and its exit stops, goes to a block or to one of two, calls a
region or goes back from one. A label is the number of blocks after it and an
exit names only later blocks, so the meaning is a recursion on the list.
`Program.accepts` checks each block by itself with `checkFrom` and an `Info`
that is proposed for its label, and `Program.verified` gives `Runs`. A stretch
of blocks is one `decide +kernel`, and `stretch_join` joins two. What a block
knows to be below 2^160 at its start is `Info.low`. An exit has to show it: from
the test of a branch, from what the block knew itself, or from the tests that its
body starts with (`Flow.learnt`), as those of the arguments of a method.
`Program.verifiedWith` is for a code with an image or immutable words after it.

[Follows](Follows.lean) ties a program to the entry of a source. `follows` puts
the bodies together again, each exit in the place of the `pass` it stands for,
and decides that this is the entry without its `method` marks. After a call
what a body goes on to has to be deaf. `Program.same_entry` then says that both
run the same, for every image and argument. A `call` is refused.
`Program.does_of` takes any other proof that a program runs as the entry.

A region is checked once for all its calls at one depth of the stack, as
[Proof/Call](../Proof/Call.lean) does it for a function of words. Its first
label has `Info.params`: the arguments, the return address and the words that
the caller keeps below them, each a `.wvar` and each in a slot.

| `Proof/Call` | [Cfg](Cfg.lean) |
| --- | --- |
| `callOk`, `call_to` | `enters` and `returns`, `enters_ok` |
| `retOk` | `backs`, `backs_ok` |
| `FnCode` | `Follows` of the first label, for every return address |
| `Through.under`, the frame of the stack | None yet, left for phase U7 |
| `gone` and `memOk_land`, the frame of memory | None yet, left for phase U7 |

Without the first, what a caller keeps on the stack has to be among the
parameters, and a region is checked again for each depth. Without the second, a
region is entered with nothing known of memory, and after a call the caller
knows of memory what the region says and nothing of its own earlier writes.

- `Exit.call f r params args` binds all of `params` at once to what the nodes
  `args` were before, so an argument can be made of a word that the same call
  binds again. The parameters are different words and not among `Info.binds`,
  the words that the region binds.
- The return address is the parameter `Info.link`. `backs` needs that word on
  top of the stack at the JUMP out. `returns` needs that its argument is the
  number where the entry state of the next label is, and a JUMPDEST there.
- `unseats` says what the caller has on the stack afterwards: what the region
  says of a slot in `Info.goal`, or the caller's own node where a parameter is
  still in its slot and no node up to that one reads a word that the call bound.
  Such a node has to stand in the graph before the words of the region. Else the
  slot keeps the name of the parameter.
- `Info.still` says that a region leaves the return buffer alone. What follows
  has to be deaf only where it does not.
- A parameter need not be a `.wvar` in the source's graph `g`: `enters` asks it
  of the witness, where a slot or `Info.low` names one, and `enters_ok` is proved
  from that.
- `Info.low` of a region is of its parameters, and each call shows it of its
  arguments. After the call a node is still known to be below 2^160 where none
  of the words that it reads was bound.
- A region has a label for each depth, over the same bytes. Two depths have
  different stacks where the ways of a body meet, and a `Layout` has one state
  for a PC. `Info.joins` are the joins of one label in place of those.

`Exit.call` binds what its arguments are worth, so each node of such a program
has to be a word whatever words it reads. `wordy` of [Loop](Loop.lean) says so of
every node but a sum or a product that is not taken modulo 2^256, and `sound`
asks it once of the program. The head of a loop asks it too. A hash of parts is
a word, so a method may have one beside a loop
([a test](../../../tests/ticks/carried/README.md)).

A boundary is at one of the two ways of a JUMPI, at the JUMPDEST of a literal
JUMP, or at the end of a span where memory is empty.

The witness of an entry with methods has `blocks`, the exit and the `Info` of
each block. A block ends at a `choose` between methods. Where its ways need what
memory had before, the block goes on to the end. The generator runs `follows` on
what it proposes, and makes the entry one block where that fails, so the kernel
does not find it later. `tx_segments` takes the bodies from the entry and
checks `follows` and each block, a large body in [parts](#a-large-entry). An
entry with no methods, or a witness without `blocks`, is one block
(`Entry.program`). `follows` refuses a `call`, and
[an entry with a region](#regions-in-a-project) goes another way. These limits
hold:

- A region is entered at a JUMP with the literal of its address on top, and not
  by falling into it. It knows nothing of memory when it is entered.
- A body binds a word only above the nodes on its stack. So the parameters of
  a region stand in the graph before the words that it binds.
- The spans of a body go by PC, and the labels over the same bytes share them.
- An address that a body reads or tests is known in that body alone.
  `checkFrom_ok` hands on which words were bound and not what was learned, so
  only the test of a `branch` tells later blocks of one.

[Test/Tx/Cfg](../../Test/Tx/Cfg.lean) has a code for each exit, and refuses each
with a byte of the code or a proposed state changed. One code calls a region
three times on one path and at two depths, and `putDoes` says that it does what
an entry without regions says. In another a region calls a region. The tests
have the programs that `follows` takes and refuses as well.
`make -C tests/erc20 blocks` has a branch and a state of a project's witness
changed, and `tarn build --proof-only` refuses both.

#### Regions in a project

A build for size, or one for gas that is over the limit of a deployed code,
looks for steps of the source that several methods share, such as a helper that
reads, branches and writes. It takes them out as a region, which has one stretch
of code and is entered from each of its places. Unlike a body of `outline.rs` it
is found before there is code, so it does not matter how its copies would have
been laid out. The other way to share code still goes over the result.

It is one candidate beside the build without a region, and the same
[objective](../../../docs/design/layout.md#one-objective-for-gas-and-bytes)
chooses. The files of the build without are kept if the region loses, or if the
checker does not follow it. A build prints which it was: `[region] kept`,
`not kept`, `none` with the reason, or `not used` where the optimizer has no
layout or the checker does not follow it.
[Any other failure](../../../docs/design/layout.md#a-code-in-place-of-another)
ends the build.

The program that the code is checked against has other nodes than `read`, since
the places of a region share theirs. Four entries stand between them, and each
is proved to do what the one before does:

| Entry | What changes | Proof |
| --- | --- | --- |
| `read` | | the reader's |
| `joined` | A `choose` whose arms both go on with a copy of the rest is a `branch`, with the rest once. Only those in the region are taken | `mirror_same` |
| `tidied` | Simplified as [without a region](#what-is-known-on-the-way) | `tidy_same` |
| `shared` | The nodes of the region stand once, after an `alias` for each of its parameters | `mirror_same` |
| the program | The region is a block, and its places are calls | `Program.does_calls` |

- [Mirror](Mirror.lean) goes along two flows whose steps are the same over
  other nodes. A `Track` says which node of the second is worth which of the
  first, and `mirror` checks each pair by what the two read. What is known when
  a region starts is known again after it (`hold` and `drop`), and what was
  learned inside is not, so nothing after the region can read a word of it.
- [Regions](Regions.lean) puts the calls of a program back in a flow:
  `recalls` decides that this is `shared`, with an `alias` for each parameter in
  the order of the call. No argument may read a word that the same call binds
  before it, and each way has at most one call. The return address and what the
  caller keeps on the stack are parameters that no node reads, and have no
  `alias`.
- [Sharing](Sharing.lean) proposes all of it and proves nothing. The witness
  has its choices as `regions`: the places, how many steps, which `choose`s are
  joined, the return addresses. `tx_segments` makes the entries again from
  those, and [Regional](Regional.lean) declares them with their checks.

The region is of the steps around a `branch` that at least three places share,
with all steps on both sides that are the same there, and of several the one
that takes the most steps out. Its parameters are the words and the hashes from
before it. What else it reads it computes again.

What it takes:

- One region in an entry, around a `branch`, that at least three places share.
- No loop in the region and no call of it in a loop. `mirror` follows a loop
  beside the same loop: the words before it and at the end of a turn, one turn,
  and what comes after. An entry with a loop has this candidate only over the
  limit. Otherwise the build names the methods with one and stays as it was.
- No embedded contract after the code of the entry.
- At most one call of it on each way.
- At most 16 arguments, the words that it is given.

What is left for phase U4c, and what its absence costs:

- Several regions, a loop in one, and a call of one in a loop.
- The mask of an address across a call. `Info.low` can say after the call what
  a test before it showed, as it does of the length of `bytes`, but `Sharing`
  does not go by it yet: an address is masked again where a later call needs it.
  `Regions.forms` has those.
- A word that a side of the `branch` read from storage, handed to what follows
  where the sides meet. In the source each side has a copy of the rest, which
  uses the word. The one copy in the region reads the slot again.
- One check for all depths of the stack. The region is checked for each, and
  `mirror` goes along its steps at each place.
- A choice for each place. A region is taken by all its places or by none, so
  the weight of a method does not keep a copy in place for it.
- A region for `max_regress` within the limit of bytes. The ways of the two
  builds cannot be paired, so nothing could hold each to that number.

[tests/region](../../../tests/region/README.md) has four methods that enter a
region at three depths. Its Negative file changes the code, the calls, the
entry and what the witness says of the region. In
[loop](../../../tests/region/README.md) a method enters it after a loop.

#### A router and its facets

A build for gas that is over the limit of bytes however much it shares becomes
several codes. The router keeps the table and the methods that are called most.
For a method that left, it copies the calldata into the memory, makes a
DELEGATECALL of a facet and ends as that call did. Nothing asks for a split and
nothing else about a build makes one. [facets.rs](../../../src/project/facets.rs)
picks the methods, lowest weight first and the longest of one weight first, and
[TxSplit.lean](../../../src/project/TxSplit.lean) lays the codes out and writes
the modules that prove them. Both are untrusted.

The first layout of the full search says of most contracts that they are not far
over the limit: within 1.25 times what the immutable words and the embedded code
leave, with nothing shared. The search then goes on. After one that is over,
[scout.rs](../../../src/scout.rs) makes a few layouts for size, one after another,
and stops at the first that is within that with everything shared. It runs on a
thread of its own, so the search that goes on makes the code that it makes
without it. Where every layout is over, and so is every one with
[a region](#regions-in-a-project) if the entry has one, the search ends there, the
build splits and its trace says `[split] scout N B over M B`. If the search for a
region ends with an error, the full search decides.
A router that is as far over loses more methods in the same way, and one that is
not gets the full search. The margin is wide since a split is not free: it adds a
DELEGATECALL and the premises below. `make check-scout` fails if the full search
finds a code smaller than the scout's by more than 1.18 times.

`Bundled.bytecode` says what all of it does: `RunsBundle` of the router's code
and the source as it was written. It is put together from these parts:

- [Splitting](Splitting.lean) writes the tables of the router and the facets
  out of the lowered entry. `lake` then checks each as it checks any entry,
  with segments of its own. It also writes each table as the trie `graph` with
  `valid`, as the reader does for a source: without the two `tx_segments` checks
  an entry of any size in one piece.
- Each large proof has a module of its own, since Lean keeps what a module
  declares until its end. `Facet<i>Code` has what the facet does and its code,
  `Facet<i>Runs` that the code does so and `Facet<i>` that it takes its methods.
  `Router`, `RouterRuns` and `Theorem` are the same three for the router, whose
  code is in `Witness`. They are compiled one after another.
- `takes_ok` in [Split](Split.lean) says of a facet that it does, for each of its
  selectors, what the source does. `split_ok` joins the router to its facets with
  `facet_told`.
- A facet that would revert with no data returns one byte instead, and the router
  then reverts with no data, which undoes all that the facet did. Any other
  revert goes through the router as it is, also one with all that a call
  answered. A byte added to the data would have no room there: nothing in the
  statement bounds what a foreign call answers.
- [Marking](Marking.lean) puts that into the code. A facet is proved with three
  zeros after each REVERT. `Runs.mark` turns the four bytes into a jump to a stub
  of 12 bytes after the code, which reverts, or returns the byte where there is
  no data. No other instruction moves, so nothing is checked twice. A facet has
  at most 65,525 bytes before the stub and no CODECOPY.
  A bounded loop that only appends zero words can cost more in a facet.
  The router can zero all of them with one CODECOPY from a literal past
  the end of its code, including the image and immutable words. A marked
  facet keeps the MSTORE loop. Creation code keeps it too, since arbitrary
  constructor arguments can follow the image.
- [Moved](Moved.lean) lets a method read the immutable words in a facet. They
  are after the code of the router, and in the source `ownData` reads them of
  the account. A facet runs as that account, so it reads them with EXTCODECOPY
  of ADDRESS. Words of its own would change with the constructor's arguments,
  and with them the address that CREATE2 gives the facet.

A method stays in the router if it may end in SELFDESTRUCT, if it returns all of a
reply, which can be one byte, if it reads the image of a child after the code or
[a table](#tables-of-constants), or if the reader has steps after its end.
`Flow.tame`, `Flow.free` and `Flow.tables` are the tests. `split_ok` needs the first of them for each method that leaves, so no
choice of `facets.rs` can put a SELFDESTRUCT into a facet.

All methods in one facet have one arm of the router, behind the `or` of their
selector tests (`shares_eval`). Two methods with the same steps have one arm in
their facet or in the router in the same way. This is done in a build that is
split and in no other.

Both tables can fork at a pivot. `shares` takes a fork whose sides hold only
selectors below the pivot and only others, and where each side reverts with no
data for a selector that it lacks. So a router with a fallback has no fork.
`route` in [ask.rs](../../../src/project/ask.rs) proposes the order: the cheapest
by `byte_gas * bytes + runs * gas` of all trees of forks over the sorted selectors,
after any number of the heaviest methods. An arm on both sides of a fork is there
twice, which that price counts. From 14 methods on the forks themselves count no
bytes, as in a table that is not split. The methods that leave go to the facets in
the order of their selectors, so that a fork can tell two facets apart with one
arm for each.

The theorem has these premises, and says nothing of a call without them:

- `cd.Padded`, as [above](#frozen-v2-frame-interface) for `RunsBundle`.
- `codeAt` has the code of each facet at its address. With a facet that is not
  there, the router's DELEGATECALL would succeed and do nothing. The constructor
  below refuses to make such a router.
- `codeAt` of the account that runs is the router's code with its words, where
  the contract has immutable words. Without them the router may run behind a
  proxy.

A facet lies at the address that CREATE2 gives its code from the usual deployer
with the salt 0. That code has the length of the router in it, and the router the
addresses of its facets. The build lays the router out with stand-ins first, and
again until its length stays the same.

The constructor is `Bundled.create` in the generated `Bundled/Constructor.lean`,
which `tx_constructor` makes of the body that Main has with a test before it for
each facet: `codeHash` of its address is the hash of its code, or it reverts.
`Created.bytecode` is about that constructor. A code that is there stays: since
EIP-6780 an account loses its code only in the transaction that made it. In that one
transaction a facet can: if a method in it has an open DELEGATECALL or CALLCODE,
a direct call of the facet can run a SELFDESTRUCT there. The hash is a
number in the theorem, since Keccak-256 is a parameter of the model. That it is
the hash of the facet's code is for `tarn audit` to compute. A project without a
constructor has creation code with the same tests, which no theorem speaks of, as
the creation code of a single code without a constructor.

`tarn audit` and every export take a router with these checks, beside those of a
single code:

- The type of `Bundled.bytecode` is the one above, with the bytes in
  `out/Witness.hex` and `out/Facet*.hex` in place of the names. A premise more is
  another type. `Statements.lean` need not say the theorem again.
- The address of each facet is what CREATE2 gives those bytes, and no two are
  the same. Two codes at one address would be a premise that nothing meets.
- `Bundled.create` is the constructor of Main with those tests and no other
  change. The probe builds that term from the one of Main and the kernel compares
  the two.
- Every module below Statements is replayed, each in a process of its own. For
  that `Bundled.lean` has imports and nothing else: a replay of a module takes all
  whose names begin with its name along. A module that makes an equation that
  another has already would put all of them into one process, which the test of
  tests/facets looks for.

`tarn audit --ethlib` refuses a router, since the bridge has no rule for its
DELEGATECALL. [tests/facets](../../../tests/facets/README.md) is such a contract
under a limit made up for it, and [tests/desk](../../../tests/desk/README.md) one
that is over the real limit.

See [above](#loops-that-carry-words) for the loops of the reader.
[Countdown](Countdown.lean) supports one top-level countdown loop of
[Build](Build.lean). The count is
the first calldata word. Zero skips the body. Each nonzero iteration
runs the same stack-balanced prefix, decrements by one and jumps back.
The generator requires a straight body ending at an effect boundary,
with only the counter live on the back edge. There are no user registers
carried across turns. The generator inserts the header and back edge
around the lowered prefix. Use `out/<name>.runtime.hex` for this final
runtime. `out/<name>.hex` is the intermediate straight-line output.
The checker validates both edges and the exact code at the final PCs.
`Loop.verified` inducts on the count, generalizing memory and `Own`.
`rebase` resets word bindings at each header and records the counter as
`.kept 0`. The new store base is the whole frame left by the last turn.
This supports persistent and transient updates without unrolling.
A turn that calls, nested loops and gas sufficiency are outside the rule.

Fixed returns check every memory word, byte length and RETURN.
[Counted](Counted.lean) uses the stock counted setup and, for dynamic
bytes, the calldata copy and padding suffix. `block_back`
transports the exit proof to an arbitrary PC and preserves frame effects.
With `some false`, the first word counts the following output slots.
A count beyond capacity selects zero words. With `some true`, supply
the count, calldata offset, byte length and head words for
`DynamicReturn.encode`. These are closed word buffers and calldata
slices. They do not implement arbitrary allocation or open calls.

### Reproduction

Run `make -C tests/phaseb check audit` and `make -C tests/tx check audit`.
[Statements](../../../tests/phaseb/formal/Statements.lean) and
[ExtraProofs](../../../tests/phaseb/formal/ExtraProofs.lean) include
Tx equations for accumulation and runtime iteration.
[Negative](../../../tests/phaseb/formal/Negative.lean) changes bytes,
operand IDs, rewrite and fact evidence. The [Osaka harness](../../../evmrun/tests/phaseb.rs)
compares storage, event contents and return bytes at both sites,
including all 340 paths in the four diamond fixtures.

[Measure](../../../tests/phaseb/Measure.lean) times the kernel
comparison of each closed checker result with true. The test bounds
raw heartbeats per unit to 125% of the smallest instance in each
series. Times depend on host load. The finite series detects repeated
path or expression expansion and gives no asymptotic guarantee.

On Lean 4.36.0, arm64 with two Lean threads, one run of
`cd tests/phaseb/formal && lake env lean ../Measure.lean`. Sharing squares
the previous loaded value at each level. Each diamond writes on both
paths, then the common tail loads the last slot, stores it and emits LOG1.

| Case | Raw heartbeats | Kernel ms |
| --- | ---: | ---: |
| XOR with zero removed | 747,232 | 56.405 |
| Share 4 | 907,879 | 65.622 |
| Share 8 | 1,414,597 | 105.772 |
| Share 12 | 1,955,902 | 154.394 |
| Share 16 | 2,531,988 | 211.401 |
| Diamond 2 | 2,984,129 | 266.701 |
| Diamond 4 | 5,673,901 | 509.363 |
| Diamond 6 | 8,702,908 | 846.760 |
| Diamond 8 | 12,071,719 | 1,170.977 |

The held-out accumulation kernel stores and returns
`(sload(7) + calldata[0]) XOR 0`. The build keeps 16 bytes
and 230 modelled gas, down from 19 bytes and 238. The output IR has
one addition and no XOR. The numbers are optimizer estimates for this
layout. The Osaka tests independently check the output and storage.
