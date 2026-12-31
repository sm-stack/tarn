/- Proves the claims of `Claims` and carries them to the bytecode.

   `tarn_spec` proves that a method has such a claim. It takes the hypotheses
   apart, opens the names of the source, goes through the method by the rules of
   `Rules` and `Frame` and leaves what it cannot close: arithmetic, or how a
   definition of the Spec reads. `tarn_spec [f, h]` gives it more to rewrite with
   and `tarn_spec?` prints the steps to put in its place.

   `OnSuccess.runs` and the like turn a claim about a method into one about the
   runtime: `Runs .. ∧ Run.wp ..`, in which no name of this file is left.

   No statement of a contract reads this file and compilation does not use it. -/
import Tarn.Tx.Claims
import Tarn.Tx.Spec.Pure
import Tarn.Tx.Spec.Encoded
import Tarn.Tx.Spec.Invariant
import Tarn.Tx.Spec.Methods
import Tarn.Tx.Spec.Upholds

namespace Tarn.Tx
open Surface

theorem Run.wp.imp {allowed : Allowed} {r : Run} {post post' : Resolved → Prop} (h : r.wp allowed post)
    (f : ∀ r, post r → post' r) : r.wp allowed post' := Run.wp_mono (fun _ _ _ h => h) f h

/-! Two more rules for a call and what it answers. -/

@[tx_wp] theorem Run.wp_codeSize {allowed : Allowed} {cd : TxCall} {s : Own} {a : Nat} {k : Nat → Tx (List Nat)}
    {post : Resolved → Prop} : Run.wp allowed ((codeSize a >>= k) cd s) post ↔
      ∀ n : Nat, allowed (.codeSize (a % 2^160)) s n → Run.wp allowed (k (n % W) cd s) post := Iff.rfl
@[tx_wp] theorem Run.wp_replyWord {allowed : Allowed} {cd : TxCall} {s : Own} {d : List Nat} {off : Nat}
    {k : U256 → Tx (List Nat)} {post : Resolved → Prop} :
    Run.wp allowed ((replyWord d off >>= k) cd s) post ↔
      (off + 32 ≤ d.length → Run.wp allowed (k ⟨replyAt d off,replyAt_lt _ _⟩ cd s) post) ∧
      (¬ off + 32 ≤ d.length → post .halts) := by
  rw [Tx.bind_apply]
  unfold replyWord
  split <;> simp only [*, forall_const, false_implies, true_and, and_true, not_true_eq_false, not_false_eq_true] <;> rfl

/-! ### Slots -/

/-- The slot that a path of `storage!` leads to, for a Spec: with
    `Vault.shares : Nat → Tx Nat`, `Tx.slot (Vault.shares who) cd` is that of
    `who`. The value there is `(Vault.shares.field (Tx.slot ..)).value s`.
    No pin covers this file, and `tarn audit --claim --strict-axioms` refuses a
    statement that reads it. Such a one names the hash, and an equation by `rfl`
    says that it is this slot. -/
def Tx.slot (path : Tx Nat) (cd : TxCall) : Nat :=
  match path cd ⟨⟨fun _ => 0,fun _ => 0,0⟩,[]⟩ with
  | .pure q _ => q
  | _ => 0

@[tx_frame] theorem Tx.slot_mapping (keys : List Nat) (base : Nat) (cd : TxCall) :
    Tx.slot (mappingSlot keys base) cd = keys.foldl (fun acc key => hashPair cd key acc) base := rfl

attribute [tx_frame] List.foldl_cons List.foldl_nil

/-! Comparisons of words and addresses, as `omega` reads them. -/

@[tx_frame] theorem word_le_iff {d : Domain} {a b : Word256 d} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
@[tx_frame] theorem word_lt_iff {d : Domain} {a b : Word256 d} : a < b ↔ a.val < b.val := Iff.rfl
-- The same where a word is given by its number.
@[tx_frame] theorem word_is_iff {d : Domain} {n : Nat} {h : n < 2^256} {b : Word256 d} : (⟨n,h⟩ : Word256 d) = b ↔ n = b.val :=
  ⟨fun e => congrArg Word256.val e,fun e => by cases b; cases e; rfl⟩
@[tx_frame] theorem is_word_iff {d : Domain} {n : Nat} {h : n < 2^256} {b : Word256 d} : b = (⟨n,h⟩ : Word256 d) ↔ b.val = n :=
  ⟨fun e => congrArg Word256.val e,fun e => by cases b; cases e; rfl⟩
@[tx_frame] theorem wordW_is_iff {d : Domain} {n : Nat} {h : n < W} {b : Word256 d} : (⟨n,h⟩ : Word256 d) = b ↔ n = b.val := word_is_iff
@[tx_frame] theorem is_wordW_iff {d : Domain} {n : Nat} {h : n < W} {b : Word256 d} : b = (⟨n,h⟩ : Word256 d) ↔ b.val = n := is_word_iff
@[tx_frame] theorem address_le_iff {a b : Address} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
@[tx_frame] theorem address_lt_iff {a b : Address} : a < b ↔ a.val < b.val := Iff.rfl

attribute [tx_frame] Nat.not_le Nat.not_lt

@[tx_frame] theorem hashPair_lt {cd : TxCall} {k b : Nat} : hashPair cd k b < W := Nat.mod_lt _ (by decide)

/-! Whether the sender is an account, as a number and as an address. -/

@[tx_frame] theorem sender_iff {cd : TxCall} {a : Address} : Address.ofWord cd.sender = a ↔ cd.sender = a.val :=
  ⟨fun e => by rw [← e, address_val (sender_lt cd)],fun e => by rw [e]; exact address_same a⟩
@[tx_frame] theorem iff_sender {cd : TxCall} {a : Address} : a = Address.ofWord cd.sender ↔ a.val = cd.sender :=
  ⟨fun e => (sender_iff.mp e.symm).symm,fun e => (sender_iff.mpr e.symm).symm⟩

/-! ### A typed result as words

The rules are about methods that return words, so a claim about another result
is read as one about the words of it. The words are for the proof alone. -/

/-- Results that some words stand for, each for one. -/
class Shown (α : Type) where
  words : α → List Nat
  same : ∀ {a b}, words a = words b → a = b

namespace Shown
instance : Shown (List Nat) := ⟨id,id⟩
instance : Shown Nat := ⟨fun a => [a],fun h => (List.cons.inj h).1⟩
instance : Shown Unit := ⟨fun _ => [],fun _ => rfl⟩
instance {d : Domain} : Shown (Word256 d) := ⟨fun a => [a.val],fun {a b} h => by
  cases a; cases b; cases (List.cons.inj h).1; rfl⟩
instance : Shown Address := ⟨fun a => [a.val],fun {a b} h => by cases a; cases b; cases (List.cons.inj h).1; rfl⟩
instance : Shown Bool := ⟨fun a => [a.toNat],fun {a b} h => by cases a <;> cases b <;> first | rfl | cases h⟩
instance {n : Nat} : Shown (IntN n) := ⟨fun a => [a.val],fun {a b} h => by
  cases a; cases b; cases (List.cons.inj h).1; rfl⟩
instance {α β : Type} [Shown α] [Shown β] : Shown (α × β) :=
  ⟨fun a => (words a.1).length :: (words a.1 ++ words a.2),fun {a b} h => by
    obtain ⟨len,all⟩ := List.cons.inj h
    obtain ⟨l,r⟩ := List.append_inj all len
    exact Prod.ext (same l) (same r)⟩
end Shown

/-- What `ends` says, of the words. -/
def Seen {α : Type} [Shown α] (returned : α → Own → Prop) (other : Resolved → Prop) : Resolved → Prop
  | .returns out t => ∀ a, Shown.words a = out → returned a t
  | r => other r

section
variable {α : Type} [Shown α] {allowed : Allowed} {returned : α → Own → Prop} {other : Resolved → Prop}
  {x : Tx α} {cd : TxCall} {s t : Own}

@[tx_wp] theorem seen_returns {a : α} : Seen returned other (.returns (Shown.words a) t) ↔ returned a t :=
  ⟨fun h => h a rfl,fun h _ e => Shown.same e ▸ h⟩
@[tx_wp] theorem seen_reverts {e : List Nat} : Seen returned other (.reverts e) ↔ other (.reverts e) := Iff.rfl
@[tx_wp] theorem seen_halts : Seen returned other .halts ↔ other .halts := Iff.rfl
@[tx_wp] theorem seen_raw {d : List Nat} : Seen returned other (.raw d t) ↔ other (.raw d t) := Iff.rfl
@[tx_wp] theorem seen_destroys {to : Nat} : Seen returned other (.destroys to t) ↔ other (.destroys to t) := Iff.rfl

theorem RunWith.ends_iff : (x cd s).ends allowed returned other ↔
    Run.wp allowed ((x >>= fun a => (Pure.pure (Shown.words a) : Tx (List Nat))) cd s) (Seen returned other) := by
  rw [Tx.bind_apply]
  generalize x cd s = r
  induction r with
  | ask q s k ih => exact forall_congr' fun a => forall_congr' fun _ => ih a
  | pure a t => exact seen_returns.symm
  | _ => exact Iff.rfl
end

/-! ### From a method to the bytecode -/

section
variable {α : Type} {allowed : Allowed} {P : TxCall → Own → Prop} {Q : TxCall → Own → α → Own → Prop} {x : Tx α}
  {cd : TxCall} {s : Own} {code : List Nat} {entry : External.Entry}

/-- What a claim says of the method as the table runs it, which returns the
    words `f` of its result. -/
theorem RunWith.ends.returns {returned : α → Own → Prop} {other : Resolved → Prop}
    (h : (x cd s).ends allowed returned other) (f : α → List Nat) :
    Run.wp allowed ((x >>= fun a => (Pure.pure (f a) : Tx (List Nat))) cd s) fun
      | .returns out t => ∃ a, out = f a ∧ returned a t
      | r => other r := by
  rw [Tx.bind_apply]
  generalize x cd s = r at h
  induction r with
  | ask q s k ih => exact fun a ok => ih a (h a ok)
  | pure a t => exact ⟨a,rfl,h⟩
  | _ => exact h

/-- The runtime of an entry that runs `x` on this call. `model` is what
    `Verified.bytecode` says, and `External.dispatch_hit`, `dispatch_method` and
    `encoded_hit` say that the entry runs `x`. -/
theorem Tx.OnSuccess.runs (h : Tx.OnSuccess allowed P x Q) (f : α → List Nat) (model : Runs cd s code (entry cd s))
    (hit : entry cd s = (x >>= fun a => (pure (f a) : Tx (List Nat))) cd s) (p : P cd s) :
    ∃ r, Runs cd s code r ∧ r.wp allowed fun
      | .returns out t => ∃ a, out = f a ∧ Q cd s a t
      | .reverts _ | .halts => True
      | .raw .. | .destroys .. => False :=
  ⟨_,model,by rw [hit]; exact ((h cd s p).returns f).imp fun r h => by cases r <;> exact h⟩

theorem Tx.Succeeds.runs (h : Tx.Succeeds allowed P x Q) (f : α → List Nat) (model : Runs cd s code (entry cd s))
    (hit : entry cd s = (x >>= fun a => (pure (f a) : Tx (List Nat))) cd s) (p : P cd s) :
    ∃ r, Runs cd s code r ∧ r.wp allowed fun
      | .returns out t => ∃ a, out = f a ∧ Q cd s a t
      | _ => False :=
  ⟨_,model,by rw [hit]; exact ((h cd s p).returns f).imp fun r h => by cases r <;> exact h⟩

theorem Tx.RevertsWith.runs {e : TxCall → Own → List Nat} (h : Tx.RevertsWith allowed P x e) (f : α → List Nat)
    (model : Runs cd s code (entry cd s)) (hit : entry cd s = (x >>= fun a => (pure (f a) : Tx (List Nat))) cd s) (p : P cd s) :
    ∃ r, Runs cd s code r ∧ r.wp allowed (· = .reverts (e cd s)) := by
  refine ⟨_,model,?_⟩
  rw [hit]
  refine ((h cd s p).returns f).imp fun r h => ?_
  cases r with
  | returns => exact h.elim fun _ h => h.2.elim
  | reverts => exact congrArg _ h
  | _ => exact h.elim
end

/-! The same for a method that returns words as they are. -/

section
variable {allowed : Allowed} {P : TxCall → Own → Prop} {Q : TxCall → Own → List Nat → Own → Prop} {x : Tx (List Nat)}
  {cd : TxCall} {s : Own} {code : List Nat} {entry : External.Entry}

theorem RunWith.ends.wp {returned : List Nat → Own → Prop} {other : Resolved → Prop}
    (h : (x cd s).ends allowed returned other) :
    Run.wp allowed (x cd s) fun
      | .returns out t => returned out t
      | r => other r := by
  generalize x cd s = r at h
  induction r with
  | ask q s k ih => exact fun a ok => ih a (h a ok)
  | _ => exact h

theorem Tx.OnSuccess.runsWords (h : Tx.OnSuccess allowed P x Q) (model : Runs cd s code (entry cd s))
    (hit : entry cd s = x cd s) (p : P cd s) :
    ∃ r, Runs cd s code r ∧ r.wp allowed fun
      | .returns out t => Q cd s out t
      | .reverts _ | .halts => True
      | .raw .. | .destroys .. => False :=
  ⟨_,model,by rw [hit]; exact (h cd s p).wp.imp fun r h => by cases r <;> exact h⟩

theorem Tx.Succeeds.runsWords (h : Tx.Succeeds allowed P x Q) (model : Runs cd s code (entry cd s))
    (hit : entry cd s = x cd s) (p : P cd s) :
    ∃ r, Runs cd s code r ∧ r.wp allowed fun
      | .returns out t => Q cd s out t
      | _ => False :=
  ⟨_,model,by rw [hit]; exact (h cd s p).wp.imp fun r h => by cases r <;> exact h⟩

theorem Tx.RevertsWith.runsWords {e : TxCall → Own → List Nat} (h : Tx.RevertsWith allowed P x e)
    (model : Runs cd s code (entry cd s)) (hit : entry cd s = x cd s) (p : P cd s) :
    ∃ r, Runs cd s code r ∧ r.wp allowed (· = .reverts (e cd s)) := by
  refine ⟨_,model,?_⟩
  rw [hit]
  refine (h cd s p).wp.imp fun r h => ?_
  cases r with
  | reverts => exact congrArg _ h
  | _ => exact h.elim
end

/-! ### Invariants -/

section
variable {α β : Type} {I : Own → Prop} {P : TxCall → Own → Prop} {x : Tx α} {cd : TxCall} {s : Own}

/-- The steps of `tx_vc` prove it. -/
theorem Tx.Keeps.of_does (h : ∀ cd, Does I cd (fun s => P cd s ∧ I s) x fun _ => I) : Tx.Keeps I P x := by
  intro cd s p i
  have w := h cd s ⟨p,i⟩ (fun _ => pure []) fun _ _ i => i
  rw [Tx.bind_apply] at w
  generalize x cd s = r at w
  induction r with
  | ask q s k ih => exact fun a ok => ih a (w a ok)
  | _ => exact w

/-- As `Upholds.ends` asks for it, of a method that returns words of its
    result. -/
theorem Tx.Keeps.returns (h : Tx.Keeps I P x) (f : α → List Nat) (p : P cd s) (i : I s) :
    Run.wp (Preserves I) ((x >>= fun a => (pure (f a) : Tx (List Nat))) cd s) (Leaves I) :=
  ((h cd s p i).returns f).imp fun r h => by
    cases r with
    | returns => exact h.elim fun _ h => h.2
    | _ => exact h

theorem Tx.Keeps.words {x : Tx (List Nat)} (h : Tx.Keeps I P x) (p : P cd s) (i : I s) :
    Run.wp (Preserves I) (x cd s) (Leaves I) :=
  (h cd s p i).wp.imp fun r h => by cases r <;> exact h

namespace Does
variable {P : Own → Prop} {T : β → Own → Prop}

/-! Writes where nothing is said of what holds after them: it is the state
before and the word written. -/

theorem wrote {q v : Nat} {f : Unit → Tx β} (g : Does I cd (fun t => ∃ s, P s ∧ t = s.sstore q v) (f ()) T) :
    Does I cd P (sstore q v >>= f) T := write (fun s p => ⟨s,p,rfl⟩) g
theorem wroteTemp {q v : Nat} {f : Unit → Tx β} (g : Does I cd (fun t => ∃ s, P s ∧ t = s.tstore q v) (f ()) T) :
    Does I cd P (tstore q v >>= f) T := fun s p k goes =>
  Run.wp_bind.mpr (Run.wp_tstore.mpr ⟨fun _ => trivial,fun _ => g _ ⟨s,p,rfl⟩ k goes⟩)
theorem logged {ts ds : List Nat} {f : Unit → Tx β} (g : Does I cd (fun t => ∃ s l, P s ∧ t = s.emit l) (f ()) T) :
    Does I cd P (logWords ts ds >>= f) T := log (fun s l p => ⟨s,l,p,rfl⟩) g
theorem loggedWord {ts : List Nat} {d : U256} {f : Unit → Tx β}
    (g : Does I cd (fun t => ∃ s l, P s ∧ t = s.emit l) (f ()) T) :
    Does I cd P (logWord ts d >>= f) T := fun s p k goes =>
  Run.wp_bind.mpr (Run.wp_emit.mpr ⟨fun _ => trivial,fun _ => g _ ⟨s,_,p,rfl⟩ k goes⟩)
theorem hashed {keys : List Nat} {base : Nat} {f : Nat → Tx β}
    (g : Does I cd P (f (keys.foldl (fun acc key => hashPair cd key acc) base)) T) :
    Does I cd P (mappingSlot keys base >>= f) T := look (fun _ => rfl) g
theorem slot {q : Nat} {f : U256 → Tx β} (g : ∀ x, Does I cd (fun s => P s ∧ s.slot q % W = x.val) (f x) T) :
    Does I cd P (readSlot q >>= f) T := theSlot (fun _ => rfl) g
theorem word {q : Nat} {f : Nat → Tx β} (g : ∀ x, Does I cd (fun s => P s ∧ s.slot q % W = x) (f x) T) :
    Does I cd P (sload q >>= f) T := fun s p k goes => by
  rw [Tx.bind_assoc]; exact g _ s ⟨p,rfl⟩ k goes
theorem temp {q : Nat} {f : Nat → Tx β} (g : ∀ x, Does I cd (fun s => P s ∧ s.temp q % W = x) (f x) T) :
    Does I cd P (tload q >>= f) T := fun s p k goes => by
  rw [Tx.bind_assoc]; exact g _ s ⟨p,rfl⟩ k goes
end Does
end

/-! ### The tactic -/

namespace Spec
open Lean Meta Elab Tactic Parser.Tactic

/-- Whether a name is a source's and not the library's. The standard modules
    count as a source: a contract calls them as it calls its own. -/
private def ofSource (env : Environment) (c : Name) : Bool := match env.getModuleIdxFor? c with
  | none => true
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    (`Tarn.Tx.Std).isPrefixOf m || ![`Tarn,`Init,`Std,`Lean].contains m.getRoot

/-- The actions that a source defines and `e` runs, but for `skip` and what only
    they run. What `tx_storage` opens is not listed. -/
private def parts (e : Expr) (skip : Array Name := #[]) : MetaM (Array Name) := do
  let env ← getEnv
  let acts (type : Expr) : MetaM Bool := forallTelescope type fun _ r =>
    return [``Tx,``View,``Query,``May,``Surface.Pure].any r.getAppFn.isConstOf
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut out := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail
    if seen.contains c || skip.contains c || !ofSource env c || generated env c then continue
    seen := seen.insert c
    let some (.defnInfo info) := env.find? c | continue
    let inner := info.value.getUsedConstants
    if c.isInternal || inner.contains c || inner.any (fun n => n matches .str _ "brecOn") then continue
    unless ← acts info.type do continue
    out := out.push c
    todo := inner.toList ++ todo
  return out

/-- Whether `e` calls a contract that may call back. -/
private def asks (e : Expr) (skip : Array Name) : MetaM Bool := do
  let mut all := e.getUsedConstants
  for c in ← parts e skip do
    if let some v := (← getConstInfo c).value? then all := all ++ v.getUsedConstants
  return [``Tx.call,``Tx.callcode,``Tx.delegate,``Tx.create,``Tx.tryCall,``Tx.tryCreate].any all.contains

/-- Takes `h` apart: each part of an `∧` and what an `∃` names. An equation
    that says what a variable is replaces it. -/
private partial def apart (goal : MVarId) (h : FVarId) (name : Option Name) (n : Nat) : MetaM (MVarId × Nat) :=
  goal.withContext do
    let type := (← instantiateMVars (← h.getType)).headBeta
    if type.isConstOf ``True then return (← goal.clear h,n)
    if type.isAppOfArity ``And 2 || type.isAppOfArity ``Exists 2 then
      let #[g] ← goal.cases h | throwError "cannot take{indentExpr type}\napart"
      let (some l,some r) := (g.fields[0]!.fvarId?,g.fields[1]!.fvarId?) | throwError "cannot take{indentExpr type}\napart"
      if type.isAppOf ``Exists then return ← apart g.mvarId r name n
      let (goal,n) ← apart g.mvarId l name n
      return ← apart goal r name n
    -- Named anew, with its type as it reads after a reduction.
    let named := (name.map (·.appendIndexAfter n)).getD (← h.getUserName)
    let (_,g) ← goal.revert #[h]
    let .forallE _ _ body info ← g.getType | throwError "cannot name{indentExpr type}"
    let (h,goal) ← (← g.change (.forallE named type body info)).intro named
    if name.isSome then return (goal,n+1)
    if type.isAppOfArity ``Eq 3 && (type.getArg! 1).isFVar then
      if let some goal ← observing? (subst goal h) then return (goal,n)
    return (goal,n)

/-- Starts the proof of a claim of `Claims`: the call is `cd`, the state `s`, and
    the conditions of the claim are `given_1`, `given_2` and so on. -/
elab "tx_open" : tactic => do
  let mut goal ← getMainGoal
  let target ← goal.withContext do whnfCore (← instantiateMVars (← goal.getType))
  if [``Tx.Succeeds,``Tx.OnSuccess,``Tx.Reverts,``Tx.RevertsWith,``Tx.Keeps].any target.isAppOf then
    let some opened ← goal.withContext (unfoldDefinition? target) | throwError "cannot open{indentExpr target}"
    let (_,g) ← (← goal.change opened.headBeta).introN 2 [`cd,`s]
    let (hs,g) ← g.introNP (if target.isAppOf ``Tx.Keeps then 2 else 1)
    goal := g
    let mut n := 1
    for h in hs do (goal,n) ← apart goal h `given n
  let type := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  goal ← goal.change type
  if type.isAppOf ``RunWith.ends then
    let result := type.getArg! 0
    if (← goal.withContext do trySynthInstance (← mkAppM ``Shown #[result])) matches .none then
      throwError "give an instance of Tarn.Tx.Shown, which says what words stand for a result of the type{indentExpr result}"
    replaceMainGoal [goal]
    evalTactic (← `(tactic| refine RunWith.ends_iff.mpr ?_))
  else replaceMainGoal [goal]

/-- Names what a goal of `tx_vc` starts from, and takes it apart. -/
elab "tx_known" : tactic => liftMetaTactic1 fun goal => do
  let (hs,g) ← goal.intros
  let mut goal := g
  for h in hs do
    if (← goal.withContext (return (← getLCtx).contains h)) then
      if ← goal.withContext do isProp (← h.getType) then goal := (← apart goal h none 0).1
  return some goal

/-- Runs a tactic that has to close the goal, without `Classical.choice`. -/
elab "tx_closes " t:tacticSeq : tactic => do
  let goal ← getMainGoal
  setGoals [goal]
  evalTactic t
  unless (← getUnsolvedGoals).isEmpty do throwError "the goal is still open"
  if (← instantiateMVars (mkMVar goal)).getUsedConstants.any (`Classical).isPrefixOf then
    throwError "the proof takes Classical.choice"

/-- Closes what is left where that takes no thought, each part of an `∧` by
    itself. -/
macro "tx_close" : tactic => `(tactic| (
  repeat' first
    | with_reducible refine And.intro ?_ ?_
    | with_reducible intro _
  all_goals try first
    | with_reducible assumption
    | with_reducible rfl
    | tx_closes omega
    | tx_closes (unfold W at *; omega)
    | exact Nat.mod_eq_of_lt (by with_reducible assumption)
    | exact ⟨_,rfl⟩
    | tx_closes simp only [*]
    | tx_closes (exfalso; first | omega | simp_all only [reduceCtorEq])))

private abbrev Item := TSyntax [``simpStar,``simpErase,``simpLemma]
private abbrev Items := Array Item

/-- What `tarn_spec` runs, step by step. -/
private def script (extra : Array (TSyntax [``simpErase,``simpLemma])) : TacticM (Array (TSyntax `tactic)) := do
  let mut steps := #[]
  let run (t : TSyntax `tactic) : TacticM (Array (TSyntax `tactic)) := do
    unless (← getUnsolvedGoals).isEmpty do evalTactic t
    return #[t]
  -- The same of a `simp`, and without the step where it changes nothing.
  let tidy (t : TSyntax `tactic) : TacticM (Array (TSyntax `tactic)) := do
    let before ← saveState
    try run t catch e =>
      unless ((← e.toMessageData.toString).splitOn "made no progress").length > 1 do throw e
      before.restore
      return #[]
  let original ← withMainContext do instantiateMVars (← getMainTarget)
  if [``Surface.Refines, ``Surface.RefinesTotal, ``Surface.Succeeds, ``Surface.OnSuccess,
      ``Surface.RevertsWhen, ``Std.WP.Triple].any original.isAppOf then
    if !extra.isEmpty then
      let rules : Items := extra.map fun e => ⟨e.raw⟩
      steps := steps ++ (← tidy (← `(tactic| simp only [$rules,*])))
    return steps ++ (← run (← `(tactic| set_option experimental.vcgen true in vcgen)))
  if original.isAppOf ``Tx.RefinesTotal then steps := steps ++ (← run (← `(tactic| unfold Tx.RefinesTotal)))
  if original.isAppOf ``Tx.Refines then steps := steps ++ (← run (← `(tactic| unfold Tx.Refines)))
  -- A part of the method that the caller has a rule for stays closed.
  let mut skip := #[]
  let mut more : Items := #[]
  for a in extra do
    if a.raw.isOfKind ``simpErase then
      skip := skip.push (← realizeGlobalConstNoOverload a.raw[1])
    else more := more.push ⟨a.raw⟩
  let lemmas (ns : Array Name) : TacticM Items :=
    ns.mapM fun n => return ⟨← `(simpLemma| $(mkIdent (← unresolveNameGlobal n)):ident)⟩
  let star : Items := #[⟨← `(simpStar| *)⟩]
  let target ← withMainContext do whnfCore (← instantiateMVars (← getMainTarget))
  let names ← withMainContext do lemmas (← parts target skip)
  let list (xs : Items) (sets : Array Name) : TacticM Items := return xs ++ (← lemmas sets)
  if [``Tx.Plain,``Tx.Asks].any target.isAppOf then
    steps := steps ++ (← run (← `(tactic| try simp only [$(← list (names ++ more) #[`tx_storage,`tx_field]),*])))
    return steps ++ (← run (← `(tactic| tx_plain [])))
  let keeps := target.isAppOf ``Run.wp && (target.getArg! 0).isAppOf ``Preserves && (target.getArg! 2).isAppOf ``Leaves
  let walks ← withMainContext (asks target skip)
  if target.isAppOf ``Does || walks && (keeps || target.isAppOf ``Tx.Keeps) then
    if target.isAppOf ``Tx.Keeps then steps := steps ++ (← run (← `(tactic| refine Tx.Keeps.of_does fun cd => ?_)))
    if keeps then
      steps := steps ++ (← run (← `(tactic| first | refine Does.quiet ?_ (by assumption) | refine Does.run ?_ (by assumption))))
    steps := steps ++ (← run (← `(tactic| refine Does.last ?_)))
    steps := steps ++ (← run (← `(tactic| simp only [$(← list names
      #[`tx_storage,`tx_field,``View.lift_eq,``View.bind_eq,``View.pure_eq,``View.slot_eq,``View.caller_eq]),*])))
    steps := steps ++ (← run (← `(tactic| tx_vc [Does.sender ?_, Does.hashed ?_, Does.slot fun _ => ?_, Does.word fun _ => ?_,
      Does.temp fun _ => ?_, Does.wrote ?_, Does.wroteTemp ?_, Does.logged ?_, Does.loggedWord ?_])))
    steps := steps ++ (← run (← `(tactic| all_goals tx_known)))
    steps := steps ++ (← run (← `(tactic| all_goals try simp +contextual only [$((← list more #[`tx_storage,`tx_field,`tx_frame]) ++ star),*] at *)))
    return steps ++ (← run (← `(tactic| all_goals tx_close)))
  steps := steps ++ (← run (← `(tactic| tx_open)))
  -- The words after the runtime, and what is known, in the terms that the rules
  -- leave.
  let (words,known) ← withMainContext do
    let mut words : Items := #[]
    let mut known := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.hasMacroScopes || !(← isProp d.type) then continue
      let mut type ← instantiateMVars d.type
      for _ in [0,1] do
        if let some t ← unfoldDefinition? type then type := t.headBeta
      let own := type.isAppOfArity ``Eq 3 && (type.getArg! 1).isAppOf ``Chain.codeAt
      if own then words := words.push (← `(simpLemma| Run.wp_immutable $(mkIdent d.userName)))
      else known := known.push (mkIdent d.userName)
    return (words,known)
  let own := more.map (·.raw.getId) ++ more.map fun m => m.raw[2].getId
  for h in known do
    -- What the caller rewrites with stays as it is.
    if own.contains h.getId then continue
    steps := steps ++ (← tidy (← `(tactic| simp only [$(← list more #[`tx_storage,`tx_field,`tx_frame,`tx_apart]),*] at $h:ident)))
  -- Slots that differ do so both ways round.
  let apart ← withMainContext do
    let mut apart : Items := #[]
    for h in known do
      let some d := (← getLCtx).findFromUserName? h.getId | continue
      if (← instantiateMVars d.type).ne?.isSome || ((← instantiateMVars d.type).not?.bind (·.eq?)).isSome then
        apart := apart.push (← `(simpLemma| Ne.symm $h))
    return apart
  steps := steps ++ (← tidy (← `(tactic| simp +contextual only [$((← list (names ++ words ++ apart ++ more) #[`tx_storage,`tx_wp,`tx_frame]) ++ star),*])))
  return steps ++ (← run (← `(tactic| tx_close)))

/-- Proves a claim of `Claims` about a method of a source, or leaves what it takes
    more to know. `tarn_spec [f, h]` also rewrites with these: definitions of the
    Spec and rules for parts of the method. `-g` keeps the part `g` closed, for a
    rule about it. `tarn_spec?` prints the steps to put in its place.

    It also proves `Run.wp`, `Does` and `Tx.Plain` of a method. An invariant of a
    method that calls others goes by the steps of `tx_vc`. -/
syntax "tarn_spec" (" [" (simpErase <|> simpLemma),* "]")? : tactic
/-- `tarn_spec`, and prints the steps to put in its place. -/
syntax "tarn_spec?" (" [" (simpErase <|> simpLemma),* "]")? : tactic

elab_rules : tactic
  | `(tactic| tarn_spec $[[$args,*]]?) => discard <| script ((args.map (·.getElems)).getD #[])
  | `(tactic| tarn_spec?%$tk $[[$args,*]]?) => do
    let steps ← script ((args.map (·.getElems)).getD #[])
    let text ← steps.mapM fun t => return (← PrettyPrinter.ppTactic t).pretty 100
    TryThis.addSuggestion tk { suggestion := .string (("\n  ".intercalate text.toList).replace "✝" "") }

end Spec
end Tarn.Tx
