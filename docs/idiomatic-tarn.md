# Idiomatic Tarn

How to write a contract that is easy to read, to prove and to audit. The
[user guide](user-guide.md) is the reference for each feature. This page says
which one to reach for, and what to leave to the compiler.

A test builds and proves [the contract](#a-whole-contract) at the end of this
page, and holds [the table of refused Lean](#lean-that-tarn-refuses) to what
`tarn check` prints.

| | Stateless | Stateful |
| --- | --- | --- |
| Create it with | `tarn init` | `tarn init --tx` |
| A method is | `Pure α` | `View α`, `Query α` or `Tx α` |
| It has | Calldata, hashes, precompiles | Also storage, events, the caller and calls |
| Its source | `src/Main.lean` | `formal/Main.lean` |
| Its claims | [`Tarn.Spec`](user-guide.md#prove-a-property-of-a-contract) | [`Tarn.Tx.Claims`](user-guide.md#say-what-a-method-does) |

Stateful projects came after `v0.1.0-beta.1` and need a `tarn` built from source.

## Do and don't

| Do | Don't |
| --- | --- |
| Put math and validation in small helpers that touch no storage | Compute in the middle of reads, writes and calls |
| Give each helper the least type: a plain function, `View`, `Query`, then `Tx` | Make every helper a `Tx` |
| Use `Ownable`, `ReentrancyGuard` and `SafeERC20` of `Tarn.Tx.Std` | Write owner checks, locks and token calls by hand |
| Check, write, then call | Call first and write afterwards |
| Declare calls with `interface!` and errors with `error!` | Write selectors as numbers and revert with no data |
| Declare storage with `storage!` and `struct!` | Pack and mask words yourself |
| Bind every step with `←`, and drop a result only with `let _ ←` | Name an action with `:=` and expect it to run |
| Use `+`, `-`, `*`, `/` and `%` on `U256` | Wrap with `wadd` or `unchecked do` where no bound is proved |
| Write `for i in [0:n]` and leave it with `break` | Recurse, or use `while` |
| Write the plain source and measure it | Order or repeat statements for gas |
| State `Tx.Succeeds` beside each `Tx.OnSuccess` | Prove only what a call that returns has done |
| Prove one claim about `Verified.code` for each method that matters | Stop at lemmas about the source |

## Pure core, stateful shell

Keep what a contract computes apart from what it touches. A helper that only
computes has a claim of one line, and the method around it reads as a list of
effects.

What such a helper is depends on the project:

- In a stateless one it is another `Pure` function in `tarn_do`, or a plain
  function where nothing can revert.
- In a stateful one it is a `View` that reads no storage, or a plain function
  over words such as `U256 → U256`. A `Pure` function of a stateless project is
  about calldata alone and does not typecheck in a `Tx`.

**Before.** This compiles, and says little of what it means:

```lean
@[external "withdraw(uint256)"]
def withdraw (amount : U256) : Tx Unit := tarn_do
  let taken ← tload 0
  Core.req (taken = 0) []
  tstore 0 1
  let sender ← caller
  let credit ← Till.accounts.credit.get (Address.ofWord sender)
  Core.req (amount ≤ credit) []
  let bps ← Till.feeBps.get
  let fee ← (← amount * bps) / (10000 : U256)
  let sent ← amount - fee
  let token ← Till.token.get
  let _ ← Tx.call token.val 0 (W - 1) (callData 0xa9059cbb [sender, sent.val])
  let left ← credit - amount
  Till.accounts.credit.set (Address.ofWord sender) left
  tstore 0 0
```

The rounding of the fee is hidden in the method. The books change after the
call. The answer of the token is dropped, so a transfer that failed looks like
one that worked. No revert says why.

**After.** The fee is a helper with a name, the books change before the call,
and the lock and the transfer are the ones of the library:

```lean
/-- The fee on `amount`, rounded down. -/
def feeOn (amount feeBps : U256) : View U256 := tarn_do
  let scaled ← amount * feeBps
  let fee ← scaled / (10000 : U256)
  return fee

@[external "withdraw(uint256)"]
def withdraw (amount : U256) : Tx Unit := tarn_do
  ReentrancyGuard.guarded lock do
    -- Checks
    let who := Address.ofWord (← caller)
    let account ← Till.accounts.at who
    let credit ← Account.credit.getAt account
    Core.req (amount ≤ credit) (NotEnough credit amount)
    let fee ← feeOn amount (← Till.feeBps.get)
    -- Effects
    let sent ← amount - fee
    let left ← credit - amount
    let paid ← (← Account.paid.getAt account) + fee
    Account.credit.setAt account left
    Account.paid.setAt account paid
    Withdrawn.emit who amount fee
    -- Interactions
    SafeERC20.transfer (← Till.token.get) who sent
```

A stateless contract has no shell but its reverts. The same split is a method
that validates and a helper that computes:

```lean
import Tarn.Prelude
open Tarn.Surface

/-- What `amount` is worth in shares, rounded down. -/
def sharesFor (amount supply assets : U256) : Pure U256 := tarn_do
  let scaled ← amount * supply
  let shares ← scaled / assets
  return shares

@[external]
def quote (amount fee supply assets : U256) : Pure U256 := tarn_do
  require! assets != 0, stringPayload "no assets"
  let net ← amount - fee
  let shares ← sharesFor net supply assets
  return shares
```

Say in the comment which way a division rounds, and prove it. A helper needs no
mark: Tarn reads the definitions of the same file through. In a stateful
project a helper of another module needs `tx_inline <helper>` before
`tx_dispatch`.

## Take the standard modules

`import Tarn.Tx.Std` and `open Tarn.Tx.Std` give
[three modules](user-guide.md#fields-and-the-standard-modules) of plain functions.
You pass them your own field, slot or address, and each method shows what it
takes:

| Write | Instead of |
| --- | --- |
| `Ownable.only Till.owner.field` | A read of the owner, a comparison and an error |
| `ReentrancyGuard.guarded lock do ..` | `tload`, `tstore` and a test at both ends |
| `SafeERC20.transfer token to amount` | `Tx.call`, a selector and the cases of the answer |

They bring their lemmas for a Spec (`import Tarn.Tx.StdProof`), so what you save
in the source you save in the proof again. Three things stay yours:

- The constructor sets the first owner.
- Every method that writes what the lock protects has to take it, and
  `ReentrancyGuard.unlocked` belongs in a method that reads it for others. No
  lemma checks that you did.
- A token that takes a fee on transfers, or changes balances by itself, sends
  less than the amount. `SafeERC20` does not see that.

## Checks, effects, interactions

Write a method in this order: read and test, write and log, then call. Between
the writes and the end of the call your storage is what the other contract
sees if it calls back.

A lock does not replace the order. It stops the methods that take it. A getter
without `unlocked` still answers in the middle.

Nor does the proof of the bytecode know what the other contract does. A claim
names what it assumes of the answers in its first argument:

| Answers | Assumes |
| --- | --- |
| `.any` | Nothing. The other contract may call back and change your storage |
| `Reentered dispatch` | Your storage changes only by calls of your own methods. So it is for a call from an account with this code, and not for a DELEGATECALL to code of others |
| `Locked lock` | While the lock is taken, your storage comes back as it was and nothing is logged in your name. Your methods have to earn that |
| `Preserves I` | A state with `I` comes back with `I` |

Start from `.any`, and go down the table only where the proof needs it.
[examples/vault](../examples/vault/README.md) proves its methods under
`Reentered dispatch`, and that its lock earns it.

## Storage has a layout, and `struct!` writes it

Declare fields in the order in which you want them packed. Slots, offsets and
widths are Solidity's:

```lean
struct! Account { credit : U128, paid : U128 }

storage! Till { owner : Address, feeBps : U16, token : Address, accounts : Mapping Address Account }
```

- Put fields that a method uses together into one slot. `owner` and `feeBps`
  share slot 0 here, and an `Account` is one slot.
- Take the handle of a struct once, `let account ← Till.accounts.at who`, and use
  `Account.credit.getAt account`. `Till.accounts.credit.get who` hashes the key
  each time that it is written.
- Compute the new values first and set the fields of one slot one after the
  other. They then take one SSTORE.
- A field that is too narrow for its value reverts with no data. Test the
  bound yourself where a caller should learn why.
- Commit `storage.lock.json` with the theorem
  [`layoutLocked`](user-guide.md#structs-in-storage) before you deploy, if a
  later version has to read the same storage. A field that moves then fails the
  build.
- Take `Vector T n` for an array of fixed length. It tests the index.

## The Lean that Tarn compiles

Lean elaborates all of Lean. Tarn compiles the part of it that has a meaning in
the EVM, and refuses the rest. These are the parts to write contracts in:

| Use | For |
| --- | --- |
| `U256`, `U8` to `U256`, `I8` to `I256`, `Address`, `Bool`, `Bytes32` | Arguments, results and fields. A narrow unsigned type is the type of a field: in the method it is a `U256` |
| `CallBytes`, `CallArray` | Bytes and arrays of the calldata, of any length |
| `storage!`, `struct!`, `Mapping K V`, `Vector T n` | Storage |
| `View` | Reads of storage, and arithmetic |
| `Query` | The same with `Core.req`, `if` and static calls. It has no loops |
| `Tx` | Writes, events, calls and loops |
| `for i in [0:n]` with `break` | Loops. `n` may be a word of the calldata or of storage |
| `if`, `Core.req`, `require!`, `throw` | Branches and reverts |
| A `structure` around a word | Two amounts that must not be mixed up |
| `Nat` | Loop indices, constants, and everything in a Spec |

A `for` up to a word that a caller or a list decides can cost more gas than a
block has. The theorem says nothing of gas, so bound `n` yourself.

A helper that is polymorphic in its monad works in a `Tx` and not in a
`Pure`, and one that takes a class of yours works in a `Pure` and not in a
`Tx`. Write the type out and the question does not come up.

### Lean that Tarn refuses

| Not in a method | `tarn check` says | Write |
| --- | --- | --- |
| `+` on `.val`, the `Nat` in a `U256` | `unsupported ordered Ap operation` | `let new ← old + (1 : U256)` |
| `Int` | `unsupported pure helper 'Int.toNat'` | `I8` to `I256` |
| A helper that calls itself | `uses unsupported pure helper 'List.brecOn'` | A `for` |
| `while` | `unbounded loops are unsupported, use a bounded for loop` | A `for` with the most turns it takes, and `break` |
| `return` inside a loop | `return inside a loop is unsupported, use break` | A `let mut` and `break` |
| `try` | `try is unsupported, reverts must propagate` | `tryCall` of an `interface!` method |
| `match` on an `Option` that a test chose | `unsupported Tx primitive` | `if` on words |
| `IO` or `StateM` | `Type mismatch` | `Tx` and storage |
| A helper over a type class of yours | `the reader cannot read` | A function for each type |

These are the messages of a stateful project. A stateless one refuses the same,
in other words for some, except for the last row.

`sorry`, `native_decide` and `axiom` have no place in a contract or a Spec.
`tarn audit` refuses a project that has one of them. An instance over the
library's types alone, such as another `+` of `U256`, is refused too: it would
change what the source says without a trace in it.

## Write no knobs

Write the plain source. Tarn chooses the layout, proves the one it chose, and
the theorem is the same for each. So none of these has a place in a source:

- a helper split or repeated to change where its code lies,
- methods ordered in `tx_dispatch` by how often they are called,
- a condition turned around to save a jump,
- a contract cut in two by hand because it is too large.

If the order of two statements that mean the same changes the gas, that is a
defect of the compiler. Report it rather than write around it.

What a stateful build does with no key in `Tarn.toml`:

- It inlines helpers, and shares repeated code
  [where the contract would not fit](user-guide.md#a-contract-over-the-limit).
- It finds a method by halves of the selector where there are enough of them.
- It moves methods into facets behind a router if the code is still over 24,576
  bytes. Such a contract also imports `Bundled` in `Statements.lean`, and
  a call of a method that moved costs about 2,900 gas more.
  Small methods come back into the bytes that the router has left.
- It decides how to cut its own proof. Import `Witness` and state
  `Verified.bytecode`. Name no generated part.

A stateless project asks for the split with `split = "auto"` under `[build]`.

What is yours to say is what the compiler cannot know: how often a method is
called (`[weights]`, `[[profile]]`), how many calls one deployment serves
(`optimizer_runs`), whether it is to be small (`opt = "size"`) and what a call may
pay for that (`max_regress`). Set one when you have measured, not before.

## Say what you mean, and prove it

`tarn build` proves that the bytecode does what `Main.lean` says. A Spec proves
that `Main.lean` says what you meant.
[Say what a method does](user-guide.md#say-what-a-method-does) has the claims
and the tactic. As habits:

1. **Pair the claims.** `Tx.OnSuccess` holds of a method that always reverts.
   Beside each one state a `Tx.Succeeds` with the conditions under which the
   call has to return, and a `Tx.RevertsWith` for each refusal that matters.
2. **Show every assumption.** That the frame is not static, who the caller is
   and which slots are apart belongs in the condition of the claim. Never add
   one only to close a goal: ask first whether the claim is true without it.
3. **End at the bytecode.** A claim about `withdraw` is a lemma about a Lean
   function. `.runs` makes it one about `Verified.code`, which is what you deploy.
4. **Read it as an auditor does.** `tarn audit --claim Spec.deployed_setFee`
   prints what the theorem assumes, what each word of it means and the axioms.
5. **Pin the axioms** of each final theorem with `#guard_msgs in #print axioms`.

## A whole contract

A till that holds a token for many accounts and keeps a fee. This is
`formal/Main.lean`:

```lean
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor
import Tarn.Tx.Std

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Std

/-! ### Storage, events and errors -/

struct! Account { credit : U128, paid : U128 }

storage! Till { owner : Address, feeBps : U16, token : Address, accounts : Mapping Address Account }

event! FeeSet (feeBps : U256)
event! Withdrawn (indexed who : Address) (amount : U256) (fee : U256)

error! FeeTooHigh (feeBps : U256)
error! NotEnough (credit : U256) (asked : U256)

/-! ### The core -/

/-- The fee on `amount`, rounded down. -/
def feeOn (amount feeBps : U256) : View U256 := tarn_do
  let scaled ← amount * feeBps
  let fee ← scaled / (10000 : U256)
  return fee

/-! ### The shell -/

/-- The transient slot of the lock. -/
abbrev lock : Nat := 0

@[external "feeBps()(uint16)"]
def feeBps : View U256 := Till.feeBps.get

@[external "creditOf(address)(uint256)"]
def creditOf (who : Address) : View U256 := Till.accounts.credit.get who

@[external "setFee(uint256)"]
def setFee (bps : U256) : Tx Unit := tarn_do
  Ownable.only Till.owner.field
  Core.req (bps ≤ 1000) (FeeTooHigh bps)
  Till.feeBps.set bps
  FeeSet.emit bps

@[external "deposit(uint256)"]
def deposit (amount : U256) : Tx Unit := tarn_do
  ReentrancyGuard.guarded lock do
    let who := Address.ofWord (← caller)
    let account ← Till.accounts.at who
    let credit ← (← Account.credit.getAt account) + amount
    Account.credit.setAt account credit
    SafeERC20.transferFrom (← Till.token.get) who (Address.ofWord (← address)) amount

@[external "withdraw(uint256)"]
def withdraw (amount : U256) : Tx Unit := tarn_do
  ReentrancyGuard.guarded lock do
    -- Checks
    let who := Address.ofWord (← caller)
    let account ← Till.accounts.at who
    let credit ← Account.credit.getAt account
    Core.req (amount ≤ credit) (NotEnough credit amount)
    let fee ← feeOn amount (← Till.feeBps.get)
    -- Effects
    let sent ← amount - fee
    let left ← credit - amount
    let paid ← (← Account.paid.getAt account) + fee
    Account.credit.setAt account left
    Account.paid.setAt account paid
    Withdrawn.emit who amount fee
    -- Interactions
    SafeERC20.transfer (← Till.token.get) who sent

tx_dispatch dispatch [feeBps, creditOf, setFee, deposit, withdraw]

def construct (owner token : Address) : Tx Unit := tarn_do
  Till.owner.set owner
  Till.token.set token

tx_constructor create := construct
```

And this is `formal/Spec.lean`, with `"Spec"` added to `roots` in
`formal/lakefile.toml`:

```lean
import Statements
import Tarn.Tx.Spec.Auto
import Tarn.Tx.StdProof

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Std

def fee (s : Own) : Nat := (Till.feeBps.field.value s).val
def owner (s : Own) : Nat := (Till.owner.field.value s).val

/-- The fee is `bps` hundredths of a percent of the amount, rounded down. -/
theorem feeOn_value (amount bps : U256) :
    Tx.OnSuccess .any (fun _ _ => True) (liftM (feeOn amount bps)) fun _ s out t =>
      out.val = amount.val * bps.val / 10000 ∧ t = s := by
  tx_spec

/-- It returns for every amount whose product fits. -/
theorem feeOn_returns (amount bps : U256) :
    Tx.Succeeds .any (fun _ _ => amount.val * bps.val < W) (liftM (feeOn amount bps)) fun _ _ _ _ => True := by
  tx_spec

/-- A call of `setFee` that returned was the owner's, and set the fee alone. -/
theorem setFee_result (bps : U256) :
    Tx.OnSuccess .any (fun _ _ => True) (setFee bps) fun cd s _ t =>
      cd.sender = owner s ∧ bps.val ≤ 1000 ∧ fee t = bps.val ∧ owner t = owner s := by
  tx_spec [fee, owner]

/-- The owner can set any fee of up to a tenth. -/
theorem setFee_succeeds (bps : U256) :
    Tx.Succeeds .any (fun cd s => cd.static = false ∧ cd.sender = owner s ∧ bps.val ≤ 1000) (setFee bps)
      fun _ _ _ t => fee t = bps.val := by
  tx_spec [fee, owner]

/-- Anyone else is refused, with their address in the error. -/
theorem setFee_refused (bps : U256) :
    Tx.RevertsWith .any (fun cd s => cd.sender ≠ owner s) (setFee bps)
      fun cd _ => Ownable.unauthorized (Address.ofWord cd.sender) := by
  tx_spec [owner]

/-- The deployed code, called with `setFee(uint256)` as Solidity encodes it. -/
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

/-- info: 'deployed_setFee' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deployed_setFee
```

The contract has no method to pay the fees out, to stay short. What the Spec
leaves out is `deposit` and `withdraw`, whose claims name the answers of the
token. [tests/std](../tests/std/formal/Spec.lean) proves two such
methods under `Locked lock`, and [examples/vault](../examples/vault/formal/Spec.lean)
under `Reentered dispatch`.
