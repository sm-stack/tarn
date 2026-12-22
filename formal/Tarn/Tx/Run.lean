/- The Tx interpretation of Core: the monad over the execution trees of
   Tree, and its actions. Reverts discard the entire frame. -/
import Tarn.Core
import Tarn.Tx.Tree

namespace Tarn.Tx

variable {α β γ : Type}

def Run.bind (r : RunWith α) (k : α → Own → RunWith β) : RunWith β :=
  match r with
  | .pure a s => k a s
  | .raw b s => .raw b s
  | .reverts b => .reverts b
  | .halts => .halts
  | .destroys to s => .destroys to s
  | .ask q s f => .ask q s fun a => bind (f a) k

theorem Run.bind_pure (r : RunWith α) : bind r .pure = r := by
  induction r <;> simp only [bind, *]

theorem Run.bind_assoc (r : RunWith α) (k : α → Own → RunWith β)
    (g : β → Own → RunWith γ) :
    bind (bind r k) g = bind r (fun x s => bind (k x s) g) := by
  induction r <;> simp only [bind, *]

def Tx (α : Type) := TxCall → Own → RunWith α

instance : Monad Tx where
  pure a := fun _ s => .pure a s
  bind x k := fun cd s => Run.bind (x cd s) (fun a => k a cd)

theorem Tx.pure_bind (a : α) (k : α → Tx β) :
    (pure a >>= k) = k a := by rfl

theorem Tx.bind_pure (x : Tx α) : (x >>= pure) = x := by
  funext cd s
  exact Run.bind_pure (x cd s)

theorem Tx.bind_assoc (x : Tx α) (k : α → Tx β) (g : β → Tx γ) :
    ((x >>= k) >>= g) = (x >>= fun a => k a >>= g) := by
  funext cd s
  exact Run.bind_assoc (x cd s) (fun a => k a cd) (fun b => g b cd)

instance lawfulTx : LawfulMonad Tx := LawfulMonad.mk' Tx
  (fun x => Tx.bind_pure x) Tx.pure_bind Tx.bind_assoc

-- A handler restarts from the saved state. An exceptional halt is uncatchable.
def Run.recover (r : RunWith α) (k : List Nat → RunWith α) : RunWith α :=
  match r with
  | .reverts b => k b
  | .ask q s f => .ask q s fun a => recover (f a) k
  | other => other

instance : MonadExceptOf (List Nat) Tx where
  throw e := fun _ _ => .reverts e
  tryCatch x k := fun cd s => Run.recover (x cd s) (fun e => k e cd s)

def turns (f : Nat → α → Tx (ForInStep α)) : Nat → α → Tx α
  | 0, a => pure a
  | n+1, a => f (n+1) a >>= fun
    | .done b => pure b
    | .yield b => turns f n b

instance : MonadTarn Tx where
  turns := turns
  readCall f := fun cd s => .pure (f cd.toCall) s

instance (priority := high) : ForIn Tx Std.Legacy.Range Nat where
  forIn r init f := Core.forLoop r.size init fun i a =>
    f (r.start + i * r.step) a >>= fun
      | .done b => pure (.brk b)
      | .yield b => pure (.cont b)

def hashPair (cd : TxCall) (key base : Nat) : Nat :=
  cd.chain.hash (bytesOf 32 (key % W) ++ bytesOf 32 (base % W)) % W

def mappingKey (k : Nat) : Tx Nat := fun cd pre => .pure (hashPair cd k 0) pre

def caller : Tx Nat := fun cd s => .pure cd.sender s
def address : Tx Nat := fun cd s => .pure (cd.self % 2^160) s
def sload (k : Nat) : Tx Nat := fun _ s => .pure (s.slot k % W) s
def tload (k : Nat) : Tx Nat := fun _ s => .pure (s.temp k % W) s

def write (f : Own → Own) : Tx Unit := fun cd s =>
  if cd.static then .halts else .pure () (f s)

def sstore (k v : Nat) : Tx Unit := write (·.sstore k v)
def tstore (k v : Nat) : Tx Unit := write (·.tstore k v)
def emit (l : Log) : Tx Unit := write (·.emit l)

/-- The gas left, as the environment says. No theorem can bound it. -/
def gas : Tx Nat := fun _ s => .ask .gas s fun g => .pure (g % W) s

def call (addr value gas : Nat) (input : List Nat) : Tx (Bool × List Nat) := fun cd s =>
  if cd.static && value > 0 then .halts else
  .ask (.call (addr % 2^160) value gas input) s fun
    | .failed d => .pure (false, d) s
    | .ok d st added => .pure (true, d) (s.afterCall st added)

/-- An open STATICCALL. The machine keeps `gas = W - 1` for closed calls,
    so pass `W - 2` to forward everything. -/
def static (addr gas : Nat) (input : List Nat) : Tx (Bool × List Nat) := fun _ s =>
  .ask (.static (addr % 2^160) gas input) s fun a => .pure a s

end Tarn.Tx
