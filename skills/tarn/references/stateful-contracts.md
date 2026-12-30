# Stateful Contracts: `Tx`, Storage, Calls and Specs

For projects with `kind = "tx"` (`tarn init --tx <dir> --local`, with a `tarn` built from source).

## 1. Files

| File | Contents |
|---|---|
| `Tarn.toml` | `kind = "tx"`, `name`, `entry = "dispatch"`, `constructor = "create"`. Optional: `optimizer_runs`, `fork`, `opt`, `max_regress`, `join_after`, `immutables`, `[weights]` |
| `formal/Main.lean` | The contract |
| `formal/Statements.lean` | The theorems about the generated code. Stays as `init` wrote it, unless the contract is split |
| `formal/Spec.lean` | Your claims. Add `"Spec"` to `roots` in `formal/lakefile.toml`. `tarn build` does not build it |
| `formal/lakefile.toml` | Names the library. `tarn` accepts no compiler options and no other dependency |
| `test/*.t.sol` | Foundry tests over the export in `out/` |

## 2. A Contract

```lean
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor
import Tarn.Tx.Std

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Std

struct! Account { credit : U128, paid : U128 }

storage! Till { owner : Address, feeBps : U16, token : Address, accounts : Mapping Address Account }

event! FeeSet (feeBps : U256)
event! Withdrawn (indexed who : Address) (amount : U256) (fee : U256)

error! FeeTooHigh (feeBps : U256)
error! NotEnough (credit : U256) (asked : U256)

/-- The fee on `amount`, rounded down. -/
def feeOn (amount feeBps : U256) : View U256 := tarn_do
  let scaled ← amount * feeBps
  let fee ← scaled / (10000 : U256)
  return fee

/-- The transient slot of the lock. -/
abbrev lock : Nat := 0

@[external "setFee(uint256)"]
def setFee (bps : U256) : Tx Unit := tarn_do
  Ownable.only Till.owner.field
  Core.req (bps ≤ 1000) (FeeTooHigh bps)
  Till.feeBps.set bps
  FeeSet.emit bps

@[external "withdraw(uint256)"]
def withdraw (amount : U256) : Tx Unit := tarn_do
  ReentrancyGuard.guarded lock do
    let who := Address.ofWord (← caller)
    let account ← Till.accounts.at who
    let credit ← Account.credit.getAt account
    Core.req (amount ≤ credit) (NotEnough credit amount)
    let fee ← feeOn amount (← Till.feeBps.get)
    let sent ← amount - fee
    let left ← credit - amount
    let paid ← (← Account.paid.getAt account) + fee
    Account.credit.setAt account left
    Account.paid.setAt account paid
    Withdrawn.emit who amount fee
    SafeERC20.transfer (← Till.token.get) who sent

tx_dispatch dispatch [setFee, withdraw]

def construct (owner token : Address) : Tx Unit := tarn_do
  Till.owner.set owner
  Till.token.set token

tx_constructor create := construct
```

### Rules
- **Types**: `View` reads storage and computes. `Query` also tests and makes static calls, and has no loops. `Tx` does anything. Name every method in `tx_dispatch`.
- **Arithmetic** on `U256` is checked. Bind each step with `←`, nest it as `(← a * b) + c`, and give a literal its type: `(1 : U256)`.
- **Errors**: `Core.req cond (MyError x)`, `throw (MyError x)`, `[]` for no data, `stringPayload "text"` for `Error(string)`.
- **Storage**: `Bank.total.get`, `.set x`, `Bank.credit.get who`, `Bank.credit.set who x`. `Bank.total.field` is a `Field` to pass to a function, with `.add n`, `.sub n`, `.update f`.
- **Structs**: `Till.accounts.credit.get who` for one field, `let a ← Till.accounts.at who` with `Account.credit.getAt a` and `.setAt a x` for several.
- **Fixed arrays**: `Vector T n` in `storage!`, with `.get i` and `.set i x`, `Panic(0x32)` past the end. Elements of 16 bytes or less, nested arrays and arrays whose length changes are refused.
- **Arrays in memory**: `let mut t : Array U256 := #[]`, one loop whose turns end with `t := t.push x`, then `Checked.get t i` and `t ← Checked.set t i x` (`Panic(0x32)` past the end). Hash, log, send or return it as `t.toList.map (·.val)`. One at a time. Before its last use a turn may read storage, calldata and a word of a reply, hash, log and call, but not write storage, let paths meet or write a list of words.
- **Calls**: declare them, then bind the answer. A call that fails reverts with the bytes that came back:

  ```lean
  interface! IERC20 {
    "balanceOf(address)(uint256)" view (who : Address) : U256
    "transfer(address,uint256)(bool)" (to : Address) (amount : U256) : Bool
  }
  ```

  `let held ← IERC20.balanceOf token self`. To go on after a failure use `IERC20.transfer.tryCall token to amount (fun ok => ..) (fun data => ..)`. For tokens prefer `SafeERC20`: it also takes one that returns nothing. A parameter may also be a `CallBytes`, a `CallArray` of words or of an `abi_struct!`, or an `abi_struct!` with one of these as a member: pass on the argument that the method got. An answer may be one of these or several values, `: (CallArray Item) × Address`: read it before the next call, with `xs.item i`, `xs.count` and `Item.id.ofReply p`.
- **Layout lock**: commit `storage.lock.json` and state `theorem layoutLocked : Till.layout = include_str "../storage.lock.json" := rfl` in `Statements.lean` before you deploy, if a later version has to read the same storage.
- **Helpers of another module** need `tx_inline <helper>` before `tx_dispatch`.
- `tarn audit --expanded [name]` prints what the macros defined. `E019` marks source that the reader does not take and says what to write.

### Over 24,576 bytes
The build shares repeated code until it fits, code of methods with low `[weights]` first. If that is not enough it moves methods into facets behind a router that calls them with DELEGATECALL, about 2,900 gas more for each such call. The build prints `[facets]`. Then `Statements.lean` imports `Bundled` and states `tx_deploys Bundled.create ..`, and `roots` has `"Bundled"`: see [A contract over the limit](https://github.com/sm-stack/tarn/blob/main/docs/user-guide.md#a-contract-over-the-limit). Never cut a contract in two by hand for this.

### Larger examples
In [benchmarks](https://github.com/sm-stack/tarn/tree/main/benchmarks): `seaport` for `raw` methods that read their calldata themselves, conduits and a transient guard, `uniswap-v3` for signed and 512-bit math, and `solady/STATEFUL.md` for roles, EIP-2612, WETH, ERC-721 and an ERC-4626 vault with rounding proofs.

## 3. Claims

```lean
import Statements
import Tarn.Tx.Spec.Auto
import Tarn.Tx.StdProof   -- only for lemmas about Tarn.Tx.Std

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Std

def fee (s : Own) : Nat := (Till.feeBps.field.value s).val
def owner (s : Own) : Nat := (Till.owner.field.value s).val

theorem setFee_succeeds (bps : U256) :
    Tx.Succeeds .any (fun cd s => cd.static = false ∧ cd.sender = owner s ∧ bps.val ≤ 1000) (setFee bps)
      fun _ _ _ t => fee t = bps.val := by
  tx_spec [fee, owner]

theorem setFee_result (bps : U256) :
    Tx.OnSuccess .any (fun _ _ => True) (setFee bps) fun cd s _ t =>
      cd.sender = owner s ∧ bps.val ≤ 1000 ∧ fee t = bps.val ∧ owner t = owner s := by
  tx_spec [fee, owner]

theorem setFee_refused (bps : U256) :
    Tx.RevertsWith .any (fun cd s => cd.sender ≠ owner s) (setFee bps)
      fun cd _ => Ownable.unauthorized (Address.ofWord cd.sender) := by
  tx_spec [owner]
```

| Claim | Each call with `P cd s` |
|---|---|
| `Tx.Succeeds allowed P x Q` | Returns, with `Q cd s out t` |
| `Tx.OnSuccess allowed P x Q` | Has `Q` if it returns. True of a method that always reverts |
| `Tx.Reverts allowed P x` | Reverts. A write in a STATICCALL halts and is no revert |
| `Tx.RevertsWith allowed P x e` | Reverts with exactly `e cd s` |
| `Tx.Keeps I P x` | Leaves the invariant `I` true, if each contract it calls does |

`allowed` is what other contracts may answer: `.any` (no assumption), `Reentered dispatch` (they change your storage only by calling your methods), `Locked lock` (they change nothing while the lock is taken), `Preserves I`. All but `.any` are assumptions. Use the weakest that is true, and say so when you report the result.

### Tactics of `Tarn.Tx.Spec.Auto`
- `tx_spec [defs, lemmas]` proves a claim. `-name` keeps a part of the method closed. `tx_spec?` prints the steps. `tx_open` and `tx_close` are its first and last step.
- There are no others for a claim: do not invent names. What `tx_spec` leaves is a goal about numbers, with the conditions as `given_1`, `given_2`.
- A loop needs `Run.wp_forIn` (`Tarn.Tx.Inverse`) with an invariant. A call through `SafeERC20` needs `SafeERC20.wp_confirmed`: copy the shape of `withdraw_ends` in `tests/std/formal/Spec.lean`.
- Two slots of a mapping are apart only by a condition of the claim.

### End at the bytecode

```lean
theorem deployed_setFee (bps : U256) (cd : TxCall) (s : Own) (unpaid : cd.value = 0) (writes : cd.static = false)
    (byOwner : cd.sender = owner s) (small : bps.val ≤ 1000) :
    let input := External.input dispatch.methods[0] [.num bps.val] cd
    ∃ r, Runs input s Verified.code r ∧ r.wp .any fun
      | .returns out t => out = [] ∧ fee t = bps.val
      | _ => False :=
  have ⟨r, ran, ends⟩ := (setFee_succeeds bps).runs (fun _ => []) (Verified.bytecode _ s)
    (External.encoded_hit (m := dispatch.methods[0]) dispatch.distinct (List.getElem_mem _) [.word bps] (.inr unpaid) rfl
      (ABI.Arg.decode [.word bps]) rfl) ⟨writes, byOwner, small⟩
  ⟨r, ran, ends.imp fun
    | .returns .. => fun ⟨_, h⟩ => h
    | .raw .. | .reverts _ | .halts | .destroys .. => False.elim⟩
```

- `dispatch.methods[i]` counts from 0 in the list of `tx_dispatch`. Give `(m := ..)`: it is not inferred.
- `External.encoded_hit` takes `.word x`, `.address a` and `.flag b`, so methods without bytes or arrays. The first argument of `.runs` says how the result is returned: `fun x => [x.val]` for a `U256`.
- List every other end of the `match` as above: a bare `| _` there does not typecheck.

Then:

```sh
tarn build
tarn audit --claim Spec.deployed_setFee   # builds Spec.lean, prints assumptions, definitions, closure and axioms
```

`machine` has to say that the theorem reaches `Tarn.EVM.Runs`, or `Tarn.EVM.RunsBundle` for a contract split into facets, and `axioms` has to be `[propext, Quot.sound]`. Pin that with `#guard_msgs in #print axioms`.

## 4. What the Theorems Leave Out

Gas, the call depth, the transaction around the frame, and what other contracts do beyond the `allowed` of the claim. Hashes are a parameter of the model: that two mapping slots differ is an assumption about Keccak.
