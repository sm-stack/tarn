/- The source form of a counted loop and its link to `Flow.loop`. A `for`
   over `[0:n]` in `Tx` becomes a loop in continuation form, where a break
   goes to what follows the loop. The words a loop carries are U256, and a
   state of other types is first written as one of those. -/
import Tarn.Tx.Link

namespace Tarn.Tx
open Surface

/-- A loop state as the words the machine keeps of it. -/
class Carried (σ : Type) where
  words : σ → List Nat
  make : List Nat → σ
  law : ∀ a, make (words a) = a
  small : ∀ a, (words a).map (· % W) = words a

instance : Carried PUnit := ⟨fun _ => [],fun _ => ⟨⟩,fun _ => rfl,fun _ => rfl⟩

def wordOf (x : Nat) : U256 := ⟨x % W,Nat.mod_lt _ (by decide)⟩

private theorem word_of (a : U256) : wordOf a.val = a := by
  cases a with
  | mk v h =>
    unfold wordOf
    congr
    exact Nat.mod_eq_of_lt h

private theorem word_small (a : U256) : a.val % W = a.val := Nat.mod_eq_of_lt a.bound

instance : Carried U256 := ⟨fun a => [a.val],fun xs => wordOf (xs.headD 0),word_of,fun a => by
  simp only [List.map_cons,List.map_nil,word_small]⟩

instance {τ : Type} [Carried τ] : Carried (Prod U256 τ) :=
  ⟨fun a => a.1.val :: Carried.words a.2,fun xs => ⟨wordOf (xs.headD 0),Carried.make xs.tail⟩,fun a => by
    simp only [List.headD_cons,List.tail_cons,word_of,Carried.law],fun a => by
    simp only [List.map_cons,word_small,Carried.small]⟩

/-- Flatten nested products in the same left-to-right order as the reader. -/
instance {α β γ : Type} [Carried (α × β × γ)] : Carried ((α × β) × γ) where
  words x := Carried.words (x.1.1,x.1.2,x.2)
  make xs := let x : α × β × γ := Carried.make xs; ((x.1,x.2.1),x.2.2)
  law x := by simp only [Carried.law]
  small x := Carried.small (x.1.1,x.1.2,x.2)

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

/-- The same where a turn goes on by `out` once it leaves, as `Link.filled` has
    it. The graph's loop carries a word before the others that says so, zero
    or one, which the source knows nothing of. What follows the loop is there
    once, however many turns leave and whatever loop this one is in. -/
theorem quitted [Carried σ] (cd : TxCall) (s : Own) (n : Nat) (init : σ)
    (turn : Nat → σ → (σ → Own → Run) → (σ → Own → Run) → Entry) (rest : σ → Entry)
    {B : Nat → List Nat → (List Nat → Own → Run) → Own → Run} {R : Nat → List Nat → Own → Run}
    (hb : ∀ i ys k s, turn i (Carried.make ys.tail) (fun b => k (0::Carried.words b)) (fun b => k (1::Carried.words b)) cd s = B i ys k s)
    (hr : ∀ i ys s, rest (Carried.make ys.tail) cd s = R i ys s) :
    loop n init (fun i a next => turn i a next fun b => rest b cd) rest cd s =
      DAG.iterate (fun i ys k => B i ys fun zs => cond (!Nat.beq (zs.headD 0) 0) (R i zs) (k zs)) (R n) n n
        (0::Carried.words init) s := by
  unfold loop
  suffices ∀ r a z s, loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r a s =
      DAG.iterate (fun i ys k => B i ys fun zs => cond (!Nat.beq (zs.headD 0) 0) (R i zs) (k zs)) (R n) n r
        (z::Carried.words a) s from this n init 0 s
  intro r
  induction r with
  | zero => intro a z s; rw [loopFrom,DAG.iterate,← hr,List.tail_cons,Carried.law]
  | succ r ih =>
    intro a z s
    have on : loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r = _ := funext fun b => funext (ih b 0)
    have out : (fun b => rest b cd) = fun b => R (n - min (r+1) n) (1::Carried.words b) := funext fun b => funext fun s =>
      (congrArg (fun x => rest x cd s) (Carried.law b).symm).trans (hr _ (1::Carried.words b) s)
    rw [loopFrom,DAG.iterate,← hb,List.tail_cons,Carried.law,on,out]
    rfl

/-! ### Other types than U256

A loop that carries an address, a flag, a digest or a signed word is one that
carries the word of each. -/

/-- A value as another that says the same. -/
structure Lane (σ τ : Type) where
  put : σ → τ
  get : τ → σ
  law : ∀ a, get (put a) = a

def Lane.same (σ : Type) : Lane σ σ := ⟨id,id,fun _ => rfl⟩
def Lane.word (d : Domain) : Lane (Word256 d) U256 := ⟨fun a => ⟨a.val,a.bound⟩,fun w => ⟨w.val,w.bound⟩,fun _ => rfl⟩
def Lane.int (n : Nat) : Lane (IntN n) U256 := ⟨fun a => ⟨a.val,a.bound⟩,fun w => ⟨w.val,w.bound⟩,fun _ => rfl⟩

def Lane.addr : Lane Address U256 :=
  ⟨fun a => ⟨a.val,Nat.lt_trans a.bound (by decide)⟩,fun w => Address.ofWord w.val,fun a => by
    cases a with
    | mk v h =>
      have same : wand v (2^160-1) = v := (and_low 160 v).trans (Nat.mod_eq_of_lt h)
      unfold Address.ofWord
      congr⟩

def Lane.flag : Lane Bool U256 :=
  ⟨fun b => ⟨boolWord b,by cases b <;> decide⟩,fun w => decide (w.val ≠ 0),fun b => by cases b <;> rfl⟩

def Lane.pair {σ τ α β : Type} (a : Lane σ τ) (b : Lane α β) : Lane (σ × α) (τ × β) :=
  ⟨fun x => (a.put x.1,b.put x.2),fun x => (a.get x.1,b.get x.2),fun x => by rw [a.law,b.law]⟩

section
variable {τ : Type}
theorem same_put (a : σ) : (Lane.same σ).put a = a := rfl
theorem same_get (a : σ) : (Lane.same σ).get a = a := rfl
theorem word_put (a : Word256 d) : (Lane.word d).put a = ⟨a.val,a.bound⟩ := rfl
theorem word_get (w : U256) : (Lane.word d).get w = ⟨w.val,w.bound⟩ := rfl
theorem int_put (a : IntN n) : (Lane.int n).put a = ⟨a.val,a.bound⟩ := rfl
theorem int_get (w : U256) : (Lane.int n).get w = ⟨w.val,w.bound⟩ := rfl
theorem addr_put (a : Address) : Lane.addr.put a = ⟨a.val,Nat.lt_trans a.bound (by decide)⟩ := rfl
theorem addr_get (w : U256) : Lane.addr.get w = Address.ofWord w.val := rfl
theorem flag_put (b : Bool) : Lane.flag.put b = ⟨boolWord b,by cases b <;> decide⟩ := rfl
theorem flag_get (w : U256) : Lane.flag.get w = decide (w.val ≠ 0) := rfl
theorem pair_put {α β : Type} (a : Lane σ τ) (b : Lane α β) (x : σ × α) : (a.pair b).put x = (a.put x.1,b.put x.2) := rfl
theorem pair_get {α β : Type} (a : Lane σ τ) (b : Lane α β) (x : τ × β) : (a.pair b).get x = (a.get x.1,b.get x.2) := rfl

/-- What follows a turn, for a state that is passed on as another. -/
def via (put : σ → τ) (next : τ → Own → Run) (a : σ) : Own → Run := next (put a)

theorem leave_via (put : σ → τ) (next : τ → Own → Run) (a : σ) : leave (via put next) a = leave next (put a) := rfl

theorem recoded (l : Lane σ τ) (n : Nat) (init : σ) (turn : Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry) :
    loop n init turn rest =
      loop n (l.put init) (fun i a next => turn i (l.get a) (via l.put next)) (fun a => rest (l.get a)) := by
  funext cd
  unfold loop
  suffices ∀ r a, loopFrom n turn rest cd r a =
      loopFrom n (fun i a next => turn i (l.get a) (via l.put next)) (fun a => rest (l.get a)) cd r (l.put a) from this n init
  intro r
  induction r with
  | zero => intro a; rw [loopFrom,loopFrom,l.law]
  | succ r ih =>
    intro a
    rw [loopFrom,loopFrom,l.law]
    exact congrArg (fun k => turn _ a k cd) (funext ih)
end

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
