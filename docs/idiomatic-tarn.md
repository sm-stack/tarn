# Idiomatic Tarn

How to write Tarn contracts that are easy to read, prove, and audit. The
[user guide](user-guide.md) documents every feature; this guide explains which
constructs to reach for and what to leave to the compiler.

An automated test builds and proves [the contract](#a-whole-contract) at the end
of this page, and verifies [the table of refused Lean](#lean-that-tarn-refuses)
against actual `tarn check` output.

| | Stateless | Stateful |
| --- | --- | --- |
| Create | `tarn init` | `tarn init --tx` |
| Method type | `Pure α` | `View α`, `Query α`, or `Tx α` |
| Capabilities | Calldata, hashes, precompiles | Also storage, events, `msg.sender`, and external calls |
| Source file | `src/Main.lean` | `formal/Main.lean` |
| Specifications | [`Tarn.Spec`](user-guide.md#prove-a-property-of-a-contract) | [`Tarn.Tx.Claims`](user-guide.md#say-what-a-method-does) |

Stateful projects were added after `v0.1.0-beta.1` and require a `tarn` binary
built from source.

## Do and don't

| Do | Don't |
| --- | --- |
| Put math and validation in small helpers that do not touch storage | Interleave complex arithmetic with storage reads, writes, and calls |
| Give each helper the narrowest type: plain function, `View`, `Query`, then `Tx` | Make every helper a `Tx` |
| Use `Ownable`, `ReentrancyGuard`, and `SafeERC20` from `Tarn.Tx.Std` | Hand-write owner checks, locks, and token calls |
| Follow checks-effects-interactions | Make external calls before updating storage |
| Declare external calls with `interface!` and errors with `error!` | Hardcode raw selectors and revert with empty data |
| Declare storage with `storage!` and `struct!` | Pack and mask storage words manually |
| Bind every monadic step with `←` (drop unused results with `let _ ←`) | Bind an action with `:=` and expect it to execute |
| Use checked `+`, `-`, `*`, `/`, and `%` on `U256` | Use wrapping `wadd` or `unchecked do` without proving bounds |
| Write bounded `for i in [0:n]` loops with `break` | Use recursion or `while` |
| Write clean source and measure gas first | Reorder or duplicate statements by hand for gas |
| Pair `Tx.Succeeds` with every `Tx.OnSuccess` | Prove only partial correctness that holds for reverting functions |
| Lift specs to `Verified.code` for every critical method | Stop at source-level lemmas |

## Pure core, stateful shell

Separate computation from state effects. Pure helpers have concise one-line
specifications, leaving each external method to read cleanly as a sequence of
checks, storage updates, events, and calls.

Choose the pure helper type for your project kind:

- In a stateless project, use a `Pure` helper in `tarn_do`, or a plain function
  when nothing can revert.
- In a stateful project, use a `View` helper that reads no storage, or a plain
  function over words such as `U256 → U256`. A stateless `Pure` function reads
  calldata only and does not typecheck inside `Tx`.

**Before.** This compiles, but obscures intent:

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

The fee rounding is hidden inside the method, storage is updated after the
external call, the token return value is ignored (silently swallowing a failed
transfer), and reverts carry no error data.

**After.** The fee calculation is a named helper, storage is updated before the
external call, and the reentrancy lock and token transfer use `Tarn.Tx.Std`:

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

A stateless contract has no state effects beyond reverts. Apply the same split
between a validating entry method and a focused computation helper:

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

Document rounding direction in a doc comment and prove it in your spec. Helpers
in the same file need no annotation: Tarn automatically inlines helper
definitions in the same file. In a stateful project, a helper imported from
another module needs `tx_inline <helper>` before `tx_dispatch`.

## Use the standard modules

`import Tarn.Tx.Std` and `open Tarn.Tx.Std` provide
[three standard modules](user-guide.md#fields-and-the-standard-modules) of plain
functions. Pass your own storage field, transient lock slot, or token address so
every method explicitly shows what it touches:

| Write | Instead of |
| --- | --- |
| `Ownable.only Till.owner.field` | Manual owner read, comparison, and custom error revert |
| `ReentrancyGuard.guarded lock do ..` | Manual `tload`, `tstore`, and guard checks at entry and exit |
| `SafeERC20.transfer token to amount` | Raw `Tx.call`, hardcoded selector, and manual return decoding |

`import Tarn.Tx.StdProof` supplies matching specification lemmas, keeping both
contract code and proofs concise. Three responsibilities remain yours:

- Initialize the owner in the constructor.
- Guard every state-changing method that shares protected state, and use
  `ReentrancyGuard.unlocked` in read methods that must reject reentrant reads.
  No lemma checks whether you forgot a guard on another method.
- `SafeERC20` does not account for fee-on-transfer or rebasing tokens whose
  balance delta differs from the transferred amount.

## Checks, effects, interactions

Structure every stateful method in order: read and validate inputs, update
storage and emit events, then make external calls. Any contract you call sees
your committed storage if it calls back in.

A reentrancy lock complements this order rather than replacing it: it blocks
other guarded methods, while an unguarded view getter without `unlocked` can
still observe intermediate state.

Because the bytecode theorem makes no assumptions about external contracts,
specifications state their callee assumptions explicitly in the `allowed`
argument:

| `allowed` | Assumption |
| --- | --- |
| `.any` | None. External callees may reenter and modify storage arbitrarily |
| `Reentered dispatch` | Storage changes only through calls to your contract's own methods (appropriate for normal calls, not `DELEGATECALL` to external code) |
| `Locked lock` | While transient slot `lock` equals `1`, callees leave storage and logs untouched (your methods must enforce this invariant) |
| `Preserves I` | Any callee invoked when invariant `I` holds returns with `I` still holding |

Start with `.any`, and strengthen the assumption only where a proof requires it.
[examples/vault](../examples/vault/README.md) assumes `Reentered dispatch` (that
external callees can modify storage only through the vault's own methods) and
proves in `token_keeps` that its reentrancy lock preserves storage while held.

## Storage layout and `struct!`

Declare storage fields in the order you want them packed. Slot numbering, bit
offsets, and widths match Solidity:

```lean
struct! Account { credit : U128, paid : U128 }

storage! Till { owner : Address, feeBps : U16, token : Address, accounts : Mapping Address Account }
```

- Group fields used together into the same slot. Here `owner` and `feeBps` share
  slot 0, and `Account` packs into a single slot.
- Compute a struct handle once (`let account ← Till.accounts.at who`) and use
  `Account.credit.getAt account`; repeated `Till.accounts.credit.get who` calls
  re-hash the mapping key each time.
- Compute new values before writing adjacent fields in the same slot so the
  compiler can coalesce them into one `SSTORE`.
- Writing an out-of-range value to a narrow field reverts with empty data. Check
  the bound explicitly if callers need a descriptive custom error.
- Commit `storage.lock.json` alongside the
  [`layoutLocked`](user-guide.md#structs-in-storage) theorem before deployment
  if future versions must preserve storage compatibility; moving a field will
  then fail the build.
- Use `Vector T n` for fixed-length storage arrays; it bounds-checks every index.

## The Lean subset Tarn compiles

Lean elaborates full Lean 4, while Tarn compiles the subset with EVM semantics
and rejects the rest. Use these constructs in contract methods:

| Use | For |
| --- | --- |
| `U256`, `U8` to `U256`, `I8` to `I256`, `Address`, `Bool`, `Bytes32` | Arguments, return values, and storage fields (narrow unsigned field types become `U256` inside methods) |
| `CallBytes`, `CallArray` | Dynamic calldata `bytes` and arrays of any length |
| `storage!`, `struct!`, `Mapping K V`, `Vector T n` | Contract storage |
| `View` | Storage reads and arithmetic |
| `Query` | Storage reads, guards, branches, and static calls (no loops) |
| `Tx` | Storage writes, events, external calls, and loops |
| `for i in [0:n]` with `break` | Bounded loops (`n` may come from calldata or storage) |
| `if`, `Core.req`, `require!`, `throw` | Branches and reverts |
| Wrapper `structure` around a word | Preventing accidental mix-ups between distinct unit types |
| `Nat` | Loop indices, compile-time constants, and specifications |

A `for` loop bounded by a caller-supplied or storage value can exceed the block
gas limit. Because the EVM model is gasless, always bound `n` explicitly.

A monad-polymorphic helper works in `Tx` but not `Pure`, whereas a helper over a
custom type class works in `Pure` but not `Tx`. Writing concrete types avoids
both issues.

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

These diagnostics are from a stateful project; stateless projects reject the
same constructs (with slightly different wording for some), except for the final
row.

`sorry`, `native_decide`, and `axiom` are forbidden in contracts and specs, and
`tarn audit` rejects any project containing them. Local typeclass instances over
Tarn library types alone (such as redefining `+` on `U256`) are also rejected
because they could silently alter source semantics.

## Leave optimization to the compiler

Write straightforward source code. Tarn selects the layout, proves the layout it
chose, and emits the same theorem regardless of optimization choices. Avoid
manual micro-optimizations in source:

- splitting or duplicating helpers to influence code placement,
- reordering methods in `tx_dispatch` by call frequency,
- inverting conditions to save a jump,
- manually splitting a contract because it exceeds the size cap.

If two semantically equivalent statement orderings produce materially different
gas, report it as a compiler bug rather than working around it in source.

Without any tuning keys in `Tarn.toml`, a stateful build automatically:

- inlines helpers and shares duplicated code
  [when the contract exceeds the EIP-170 limit](user-guide.md#a-contract-over-the-limit),
- uses binary search on selectors once a contract has enough methods,
- moves methods into facets behind a `DELEGATECALL` router if code still exceeds
  24,576 bytes (`Statements.lean` then imports `Bundled`, adding about 2,900 gas
  per moved method call; small methods that still fit stay in the router),
- chooses how to partition its own proof (import `Witness` and state
  `Verified.bytecode` without naming internal generated parts).

In a stateless project, enable automatic satellite splitting with
`split = "auto"` under `[build]`.

Only supply workload information the compiler cannot infer: relative method call
frequencies (`[weights]`, `[[profile]]`), expected calls per deployment
(`optimizer_runs`), size preference (`opt = "size"`), and allowed gas regression
for size savings (`max_regress`). Tune these only after measuring.

## Specify and prove what you mean

`tarn build` proves that the bytecode matches `Main.lean`. A `Spec.lean` proves
that `Main.lean` matches your intended protocol properties. See
[Say what a method does](user-guide.md#say-what-a-method-does) for the claim
predicates and `tx_spec` tactic. Follow five habits:

1. **Pair partial and total claims.** `Tx.OnSuccess` holds vacuously for a
   method that always reverts. Pair it with `Tx.Succeeds` (stating when calls
   must return) and `Tx.RevertsWith` for important failure cases.
2. **Make every assumption explicit.** Non-static execution (`cd.static = false`),
   caller identity, and distinct storage slots belong in the claim's
   precondition. Never add a hypothesis just to close a proof without checking
   whether the property holds without it.
3. **Lift claims to bytecode.** A claim about `withdraw` is only a source-level
   lemma. Apply `.runs` to lift it to `Verified.code`, the actual deployed bytes.
4. **Inspect claims as an auditor.** Run `tarn audit --claim Spec.deployed_setFee`
   to verify premises, pinned definitions, statement closure, and axioms.
5. **Pin axioms explicitly** on every final theorem with
   `#guard_msgs in #print axioms`.

## A whole contract

A till contract holding an ERC-20 token for multiple accounts and charging a
withdrawal fee. Here is `formal/Main.lean`:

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

To keep the example concise, fee withdrawal is omitted, and `Spec.lean` omits
`deposit` and `withdraw` (whose specs state assumptions on external token
responses). See [tests/std](../tests/std/formal/Spec.lean) for proofs under
`Locked lock` and [examples/vault](../examples/vault/formal/Spec.lean) for
proofs under `Reentered dispatch`.
