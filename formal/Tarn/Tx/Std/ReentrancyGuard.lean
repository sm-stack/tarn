/- A lock in a transient word that the contract names. A method that enters
   it cannot be entered again, by itself or by another method with the same
   lock, until it leaves. The word is zero again when the transaction ends,
   and `leave` clears it for the next call of the same transaction.

   What the lock is for is `Locked` in `Answers`: an environment whose calls
   cannot change the storage of a contract that holds the lock. That holds
   only where every method that writes takes the same lock. `Locked` is an
   assumption of a claim that uses it and not a result of this file. -/
import Tarn.Tx.Schema

namespace Tarn.Tx.Std.ReentrancyGuard
open Surface

abbrev reentered.signature : String := "ReentrancyGuardReentrantCall()"
abbrev reentered.selector : Nat := 0x3ee5aeb5
def reentered : List Nat := callData reentered.selector []

/-- Takes the lock, or reverts with `held` where it is taken. -/
def enter (lock : Nat) (held : List Nat := reentered) : Tx Unit := do
  let taken ← tload lock
  Core.req (taken = 0) held
  tstore lock 1

def leave (lock : Nat) : Tx Unit := tstore lock 0

/-- Runs `body` with the lock taken. A body that ends the call itself, with
    `relay` or `destroy`, never gets to `leave`. The reader takes a body that
    calls another contract if it gives a word or nothing, and not a list of
    words: `return []` goes after `guarded`. -/
def guarded {α : Type} (lock : Nat) (body : Tx α) (held : List Nat := reentered) : Tx α := do
  enter lock held
  let out ← body
  leave lock
  pure out

/-- For a method that only reads: reverts while the lock is taken, when the
    storage may be halfway through a change. -/
def unlocked (lock : Nat) (held : List Nat := reentered) : Tx Unit := do
  let taken ← tload lock
  Core.req (taken = 0) held

end Tarn.Tx.Std.ReentrancyGuard

tx_inline Tarn.Tx.Std.ReentrancyGuard.reentered
tx_inline Tarn.Tx.Std.ReentrancyGuard.enter
tx_inline Tarn.Tx.Std.ReentrancyGuard.leave
tx_inline Tarn.Tx.Std.ReentrancyGuard.guarded
tx_inline Tarn.Tx.Std.ReentrancyGuard.unlocked
