/- An owner that a contract keeps in a field of its own. The contract declares
   the field, writes the first owner in its constructor and lists the methods
   it wants in its `tx_dispatch`: nothing is exposed or stored from here. The
   errors are OpenZeppelin's. To have them in its ABI a contract declares its
   own with `error!` and passes them. -/
import Tarn.Tx.Schema

namespace Tarn.Tx.Std.Ownable
open Surface

abbrev unauthorized.signature : String := "OwnableUnauthorizedAccount(address)"
abbrev unauthorized.selector : Nat := 0x118cdaa7
def unauthorized (account : Address) : List Nat := callData unauthorized.selector [account.val]

abbrev invalid.signature : String := "OwnableInvalidOwner(address)"
abbrev invalid.selector : Nat := 0x1e4fbdf7
def invalid (owner : Address) : List Nat := callData invalid.selector [owner.val]

/-- Goes on for the owner alone. For any other caller it reverts with
    `denied` of that caller. -/
def only (owner : Field Address) (denied : Address → List Nat := unauthorized) : Tx Unit := do
  let sender ← caller
  let current ← owner.get
  Core.req (sender = current.val) (denied (Address.ofWord sender))

/-- Lets the owner name the next one, which cannot be zero. The answer is
    the owner until now, for the event. -/
def transfer (owner : Field Address) (next : Address) (denied : Address → List Nat := unauthorized)
    (zero : Address → List Nat := invalid) : Tx Address := do
  only owner denied
  Core.req (next.val ≠ 0) (zero next)
  let old ← owner.get
  owner.set next
  pure old

/-- Leaves the contract without an owner, for good: `only` never passes
    again, since no caller is the zero address. -/
def renounce (owner : Field Address) (denied : Address → List Nat := unauthorized) : Tx Address := do
  only owner denied
  let old ← owner.get
  owner.set (Address.ofWord 0)
  pure old

end Tarn.Tx.Std.Ownable

tx_inline Tarn.Tx.Std.Ownable.unauthorized
tx_inline Tarn.Tx.Std.Ownable.invalid
tx_inline Tarn.Tx.Std.Ownable.only
tx_inline Tarn.Tx.Std.Ownable.transfer
tx_inline Tarn.Tx.Std.Ownable.renounce
