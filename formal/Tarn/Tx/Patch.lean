/- Changed codes for the negative tests of a project. A change names the
   bytes it expects, so a test cannot pass because nothing was changed. -/
import Tarn.Tx.Flow

namespace Tarn.Tx.DAG

/-- Where `old` first stands at or after byte `n`. -/
def find (old : List Nat) : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | b :: bs, at_, n =>
    match Nat.ble n at_ && (b :: bs).take old.length == old with
    | true => some at_
    | false => find old bs (at_+1) n

/-- The code with the first `old` from `n` on replaced, if there is one. -/
def patch (code : List Nat) (n : Nat) (old new : List Nat) : Option (List Nat) :=
  match find old code 0 n, old.length == new.length with
  | some i, true => some (code.take i ++ new ++ code.drop (i+old.length))
  | _, _ => none

/-- The patch applies to the arm, and the check of the arm refuses it. -/
def refuses (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (a : Arm)
    (old new : List Nat) : Bool :=
  match patch code a.2.pc old new with
  | some bs => !check g w l bs a.1 a.2 none
  | none => false

/-- The same patch point with nothing changed is accepted. -/
def stands (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (a : Arm)
    (old : List Nat) : Bool :=
  (find old code 0 a.2.pc).isSome && check g w l code a.1 a.2 none

end Tarn.Tx.DAG
