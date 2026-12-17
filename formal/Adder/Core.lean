import Adder.Surface.Checked
import Adder.Surface.Do
import Adder.Kernel

namespace Adder
open Surface

/-- The fixed operations need only a read-only call, failure and counted
    iteration. A transaction can thread additional effects through its bind. -/
class MonadAdder (m : Type → Type) extends Monad m, MonadExceptOf (List Nat) m where
  turns : {σ : Type} → (Nat → σ → m (ForInStep σ)) → Nat → σ → m σ
  readCall : {α : Type} → (Call → α) → m α

instance : MonadAdder View where
  turns f n init cd := loopExc (fun r s => f r s cd) n init
  readCall f := fun cd => .ok (f cd)

namespace Core

inductive LoopStep (σ : Type) where
  | cont (s : σ)
  | brk (s : σ)

variable {m : Type → Type} [MonadAdder m] {α β σ : Type}

@[irreducible] def ret (a : α) : m α := pure a

@[irreducible] def seq (x : m α) (k : α → m β) : m β := x >>= k

@[irreducible] def fail (data : List Nat) : m α := throw data

@[irreducible] def req (ok : Bool) (data : List Nat) : m Unit :=
  if !ok then throw data else pure ()

@[irreducible] def branch (p : Prop) [Decidable p] (yes no : m α) : m α :=
  if p then yes else no

/-- A break bypasses the rest of the turn, including any later failures. -/
@[irreducible] def seqStep (x : m (LoopStep σ)) (k : σ → m (LoopStep σ)) :
    m (LoopStep σ) :=
  x >>= fun
    | .cont s => k s
    | .brk s => pure (.brk s)

@[irreducible] def forLoop (n : Nat) (init : σ) (step : Nat → σ → m (LoopStep σ)) : m σ :=
  MonadAdder.turns (fun r s =>
    step (n - min r n) s >>= fun
      | .cont t => pure (.yield t)
      | .brk t => pure (.done t)) n init

@[irreducible] def call (x : May α) : m α :=
  match x with
  | .ok a => pure a
  | .error e => throw e

@[irreducible] def arrNew (n : Nat) (v : α) : m (Array α) :=
  pure (Array.replicate n v)

@[irreducible] def arrGet [Inhabited α] (a : Array α) (i : Nat) : m α :=
  Checked.get a i

@[irreducible] def arrSet (a : Array α) (i : Nat) (v : α) : m (Array α) :=
  Checked.set a i v

@[irreducible] def tableGet (a : Array Nat) (i : Nat) : m Nat :=
  Checked.get a i

@[irreducible] def callWord (off : Nat) : m Nat :=
  MonadAdder.readCall (fun cd => cd.word off)

@[irreducible] def callSize : m Nat := MonadAdder.readCall dataSize

@[irreducible] def callValue : m Nat := MonadAdder.readCall Adder.callValue

@[irreducible] def hash (words : List Nat) : m Nat :=
  MonadAdder.readCall (fun cd => keccak cd words)

@[irreducible] def precompile (p : Precompile) (words : List Nat) : m (Option Nat) :=
  MonadAdder.readCall (fun cd => precompileWord cd p words)

@[irreducible] def hashData (off len : Nat) : m Nat :=
  MonadAdder.readCall (fun cd => keccakBytes cd (dataBytes cd off len))

@[irreducible] def hashArray (a : Array Nat) (start count width : Nat) : m Nat :=
  MonadAdder.readCall (fun cd => keccakBytes cd (arrBytes a start count width))

@[irreducible] def hashPacked (parts : List (Nat × Nat × Nat)) : m Nat :=
  MonadAdder.readCall (fun cd => keccakOf cd parts)

@[irreducible] def preData (p : Precompile) (off len lane : Nat) : m (Option Nat) :=
  MonadAdder.readCall (fun cd => Kernel.preAt cd p (dataBytes cd off len) lane)

@[irreducible] def preArray (p : Precompile) (a : Array Nat) (start count lane : Nat) : m (Option Nat) :=
  MonadAdder.readCall (fun cd => Kernel.preAt cd p (arrBytes a start count 32) lane)

@[irreducible] def expect (x : Option α) (err : List Nat) : m α :=
  match x with
  | some a => pure a
  | none => throw err

@[irreducible] def caseOption (x : Option α) (no : m β) (yes : α → m β) : m β :=
  match x with
  | some a => yes a
  | none => no

@[irreducible] def hashPrefix (x off len : Nat) : m Nat :=
  MonadAdder.readCall (fun cd => keccakBytes cd (wordBytes x ++ dataBytes cd off len))

@[irreducible] def prePrefix (p : Precompile) (a : Array Nat) (len lane : Nat) : m (Option Nat) :=
  MonadAdder.readCall (fun cd => Kernel.preAt cd p (prefixBytes a len) lane)

end Core
end Adder
