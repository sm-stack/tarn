/- The source form of a counted loop and its link to `Flow.loop`. A `for`
   over `[0:n]` in `Tx` becomes a loop in continuation form, where a break
   goes to what follows the loop. The words a loop carries are U256. -/
import Tarn.Tx.Link

namespace Tarn.Tx
open Surface

/-- A loop state as the words the machine keeps of it. -/
class Carried (σ : Type) where
  words : σ → List Nat
  make : List Nat → σ
  law : ∀ a, make (words a) = a

instance : Carried PUnit := ⟨fun _ => [],fun _ => ⟨⟩,fun _ => rfl⟩

def wordOf (x : Nat) : U256 := ⟨x % W,Nat.mod_lt _ (by decide)⟩

private theorem word_of (a : U256) : wordOf a.val = a := by
  cases a with
  | mk v h =>
    unfold wordOf
    congr
    exact Nat.mod_eq_of_lt h

instance : Carried U256 := ⟨fun a => [a.val],fun xs => wordOf (xs.headD 0),word_of⟩

instance {τ : Type} [Carried τ] : Carried (Prod U256 τ) :=
  ⟨fun a => a.1.val :: Carried.words a.2,fun xs => ⟨wordOf (xs.headD 0),Carried.make xs.tail⟩,fun a => by
    simp only [List.headD_cons,List.tail_cons,word_of,Carried.law]⟩

namespace Link

variable {σ : Type}

/-- Go on with a turn's result. -/
def leave (k : σ → Own → Run) (a : σ) : Entry := fun _ s => k a s

def settle (next : σ → Own → Run) (rest : σ → Entry) : ForInStep σ → Entry
  | .yield a => leave next a
  | .done a => rest a

def loopFrom (n : Nat) (turn : Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry) (cd : TxCall) :
    Nat → σ → Own → Run
  | 0, a => rest a cd
  | r+1, a => turn (n - min (r+1) n) a (loopFrom n turn rest cd r) cd

def loop (n : Nat) (init : σ) (turn : Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry) : Entry :=
  fun cd => loopFrom n turn rest cd n init

theorem range (n : Nat) (pos : 0 < 1) (init : σ) (f : Nat → σ → Tx (ForInStep σ)) (k : σ → Entry) :
    (forIn (m := Tx) (Std.Legacy.Range.mk 0 n 1 pos) init f >>= k) =
      loop n init (fun i a next => f i a >>= settle next k) k := by
  have size : Std.Legacy.Range.size ⟨0,n,1,pos⟩ = n := by
    simp [Std.Legacy.Range.size]
  funext cd s
  show ((Core.forLoop (Std.Legacy.Range.size ⟨0,n,1,pos⟩) init fun i a =>
    f (0 + i * 1) a >>= fun
      | .done b => pure (.brk b)
      | .yield b => pure (.cont b)) >>= k) cd s = _
  rw [size]
  unfold Core.forLoop loop
  show ((turns _ n init) >>= k) cd s = _
  suffices ∀ r a s, (turns _ r a >>= k) cd s = loopFrom n (fun i a next => f i a >>= settle next k) k cd r a s from
    this n init s
  intro r
  induction r with
  | zero => intro a s; rfl
  | succ r ih =>
    intro a s
    rw [turns,loopFrom,Tx.bind_assoc,Tx.bind_assoc,Tx.bind_assoc,Nat.zero_add,Nat.mul_one]
    change Run.bind (f _ a cd s) _ = Run.bind (f _ a cd s) _
    congr 1
    funext x s'
    cases x with
    | done b => rfl
    | yield b => exact ih b s'

theorem settled (next : σ → Own → Run) (rest : σ → Entry) (a : σ) :
    settle next rest (.yield a) = leave next a := rfl

theorem stopped (next : σ → Own → Run) (rest : σ → Entry) (a : σ) :
    settle next rest (.done a) = rest a := rfl

theorem split {α β : Type} (p : Prop) [Decidable p] (a b : Tx α) (k : α → Tx β) :
    ((if p then a else b) >>= k) = if p then a >>= k else b >>= k := by
  split <;> rfl

theorem turned [Carried σ] (cd : TxCall) (s : Own) (n : Nat) (init : σ)
    (turn : Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry)
    {B : Nat → List Nat → (List Nat → Own → Run) → Own → Run} {R : List Nat → Own → Run}
    (hb : ∀ i ys k s, turn i (Carried.make ys) (fun b => k (Carried.words b)) cd s = B i ys k s)
    (hr : ∀ ys s, rest (Carried.make ys) cd s = R ys s) :
    loop n init turn rest cd s = DAG.iterate B R n n (Carried.words init) s := by
  unfold loop
  suffices ∀ r a s, loopFrom n turn rest cd r a s = DAG.iterate B R n r (Carried.words a) s from this n init s
  intro r
  induction r with
  | zero => intro a s; rw [loopFrom,DAG.iterate,← hr,Carried.law]
  | succ r ih =>
    intro a s
    rw [loopFrom,DAG.iterate,← hb,Carried.law]
    exact congrArg (fun k => turn _ a k cd s) (funext fun b => funext (ih b))

theorem recovered (cd : TxCall) (s : Own) (h v r t : Nat) (k : Nat → Entry) {R : List Nat → Nat → Run}
    (hk : ∀ d a, k a cd s = R d a) :
    (Tx.recover h v r t >>= k) cd s = DAG.recovered cd [h,v,r,t] R := by
  have same : [h,v,r,t].flatMap wordBytes = wordsBytes [h,v,r,t] := by
    simp [wordsBytes,Kernel.wordBytes_eq]
  change Run.bind (Tx.recover h v r t cd s) (fun a => k a cd) = _
  unfold Tx.recover DAG.recovered precompileWord
  rw [same]
  cases precompileBytes cd.toCall .ecRecover (wordsBytes [h,v,r,t]) with
  | none => rfl
  | some bs => exact hk bs _

end Link
end Tarn.Tx
