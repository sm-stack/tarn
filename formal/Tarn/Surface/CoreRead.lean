import Tarn.Core
import Tarn.Surface.DoArr

/- The proof side of the Core reader. These equations are used only after
   the Ap tree is complete. In particular no equation for a Core head is a
   preprocessing rule in lowerValue. The success continuation in Ap.run
   receives the slots of a return, the next state of a loop or a frame's
   results. Its semantic composition is Except.bind. -/
namespace Tarn
open Surface
namespace Ap

variable {α β γ σ : Type}

theorem coreRet (a : α) (cd : Call) : (Core.ret a : Pure α) cd = .ok a := by
  unfold Core.ret; rfl

theorem coreSeq (x : Pure α) (k : α → Pure β) (cd : Call) :
    Core.seq x k cd = Except.bind (x cd) (fun a => k a cd) := by
  unfold Core.seq; rfl

theorem coreFail (e : List Nat) (cd : Call) : (Core.fail e : Pure α) cd = .error e := by
  unfold Core.fail; rfl

theorem coreReq (b : Bool) (e : List Nat) (cd : Call) :
    (Core.req b e : Pure Unit) cd = if !b then .error e else .ok () := by
  unfold Core.req; split <;> rfl

theorem coreBranch (p : Prop) [Decidable p] (x y : Pure α) (cd : Call) :
    Core.branch p x y cd = if p then x cd else y cd := by unfold Core.branch; split <;> rfl

theorem coreSeqStep (x : Pure (Core.LoopStep σ)) (k : σ → Pure (Core.LoopStep σ)) (cd : Call) :
    Core.seqStep x k cd = Except.bind (x cd) (fun
      | .cont s => k s cd
      | .brk s => .ok (.brk s)) := by
  unfold Core.seqStep
  change Except.bind (x cd) _ = _
  cases x cd with
  | error => rfl
  | ok a => cases a <;> rfl

theorem coreLoop (n : Nat) (init : σ) (step : Nat → σ → Pure (Core.LoopStep σ)) (cd : Call) :
    Core.forLoop n init step cd = loopExc (fun r s =>
      Except.bind (step (n - min r n) s cd) (fun
        | .cont t => .ok (.yield t)
        | .brk t => .ok (.done t))) n init := by
  unfold Core.forLoop
  simp only [MonadTarn.turns]
  congr 1
  funext r s
  change Except.bind (step _ s cd) _ = _
  cases step (n - min r n) s cd with
  | error => rfl
  | ok a => cases a <;> rfl

theorem coreCall (x : May α) (cd : Call) : (Core.call x : Pure α) cd = x := by
  cases x <;> rw [Core.call.eq_def] <;> rfl

theorem coreNew (n : Nat) (v : α) (cd : Call) :
    (Core.arrNew n v : Surface.Pure _) cd = .ok (Array.replicate n v) := by unfold Core.arrNew; rfl

theorem coreGet [Inhabited α] (a : Array α) (i : Nat) (cd : Call) :
    (Core.arrGet a i : Surface.Pure _) cd = if i < a.size then .ok a[i]! else .error (panicPayload 0x32) := by
  unfold Core.arrGet Checked.get; split <;> rfl

theorem coreSet (a : Array α) (i : Nat) (v : α) (cd : Call) :
    (Core.arrSet a i v : Surface.Pure _) cd = if i < a.size then .ok (a.set! i v) else .error (panicPayload 0x32) := by
  unfold Core.arrSet Checked.set; split <;> rfl

theorem coreTable (a : Array Nat) (i : Nat) (cd : Call) :
    (Core.tableGet a i : Surface.Pure _) cd = if i < a.size then .ok a[i]! else .error (panicPayload 0x32) := by
  unfold Core.tableGet Checked.get; split <;> rfl

-- A table! certificate justifies narrowing only in the success arm.
theorem coreTableBound (a : Array Nat) (b : Nat) (lt : ∀ i, i < a.size → a[i]! < b)
    (i : Nat) (cd : Call) : (Core.tableGet a i : Surface.Pure _) cd =
    if i < a.size then .ok (wmod a[i]! b) else .error (panicPayload 0x32) := by
  rw [coreTable]
  split
  · rename_i h
    have hb := lt i h
    rw [wmod, ite_eq_right (by omega), Nat.mod_eq_of_lt hb]
  · rfl

theorem coreWord (off : Nat) (cd : Call) :
    (Core.callWord off : Pure Nat) cd = .ok (cd.word off) := by unfold Core.callWord; rfl

theorem coreSize (cd : Call) : (Core.callSize : Pure Nat) cd = .ok (dataSize cd) := by
  unfold Core.callSize; rfl

theorem coreValue (cd : Call) : (Core.callValue : Pure Nat) cd = .ok (callValue cd) := by
  unfold Core.callValue; rfl

theorem coreHash (xs : List Nat) (cd : Call) :
    (Core.hash xs : Pure Nat) cd = .ok (keccak cd xs) := by unfold Core.hash; rfl

theorem coreHashData (o n : Nat) (cd : Call) :
    (Core.hashData o n : Pure Nat) cd = .ok (keccakBytes cd (dataBytes cd o n)) := by
  unfold Core.hashData; rfl

theorem coreHashArray (a : Array Nat) (s n w : Nat) (cd : Call) :
    (Core.hashArray a s n w : Pure Nat) cd = .ok (keccakBytes cd (arrBytes a s n w)) := by
  unfold Core.hashArray; rfl

theorem coreHashPacked (xs : List (Nat × Nat × Nat)) (cd : Call) :
    (Core.hashPacked xs : Pure Nat) cd = .ok (keccakOf cd xs) := by unfold Core.hashPacked; rfl

theorem corePrecompile (p : Precompile) (xs : List Nat) (cd : Call) :
    (Core.precompile p xs : Surface.Pure _) cd = .ok (precompileWord cd p xs) := by
  unfold Core.precompile; rfl

theorem corePreData (p : Precompile) (o n l : Nat) (cd : Call) :
    (Core.preData p o n l : Surface.Pure _) cd = .ok (Kernel.preAt cd p (dataBytes cd o n) l) := by
  unfold Core.preData; rfl

theorem corePreArray (p : Precompile) (a : Array Nat) (s n l : Nat) (cd : Call) :
    (Core.preArray p a s n l : Surface.Pure _) cd = .ok (Kernel.preAt cd p (arrBytes a s n 32) l) := by
  unfold Core.preArray; rfl

theorem coreExpect (x : Option α) (e : List Nat) (cd : Call) :
    (Core.expect x e : Pure α) cd = match x with
      | some a => .ok a
      | none => .error e := by cases x <;> rw [Core.expect.eq_def] <;> rfl

theorem coreCaseOption (x : Option α) (no : Pure β) (yes : α → Pure β) (cd : Call) :
    Core.caseOption x no yes cd = match x with
      | some a => yes a cd
      | none => no cd := by cases x <;> rw [Core.caseOption.eq_def] <;> rfl

theorem coreHashPrefix (x o n : Nat) (cd : Call) :
    (Core.hashPrefix x o n : Pure Nat) cd = .ok (keccakBytes cd (wordBytes x ++ dataBytes cd o n)) := by
  unfold Core.hashPrefix; rfl

theorem corePrePrefix (p : Precompile) (a : Array Nat) (n l : Nat) (cd : Call) :
    (Core.prePrefix p a n l : Surface.Pure _) cd = .ok (Kernel.preAt cd p (prefixBytes a n) l) := by
  unfold Core.prePrefix; rfl

theorem resumeOk (a : α) (k : α → May β) : Except.bind (.ok a) k = k a := rfl
theorem resumeFail (e : List Nat) (k : α → May β) : Except.bind (.error e) k = .error e := rfl

/-- Assemble the kernel-checked source equation. The reader exposes the
    scheduled body once. Each constructor equation of run is matched
    against the corresponding Core equation above, under the same result
    continuation (including the slot encoder for a loop or a frame). -/
theorem linkCore (μ : Nat) (cd : Call) (F : AFns) (program : Ap) (c : Trie Nat)
    (ac : Trie (Array Nat)) (r : Nat) (α : Type)
    (K : List Val → Trie Nat → Trie (Array Nat) → May α)
    (body : Ap) (meaning source : May α) (expand : program = body)
    (implementation : body.run μ cd F c ac r α K = meaning)
    (equations : meaning = source) : program.run μ cd F c ac r α K = source := by
  subst program
  exact implementation.trans equations

end Ap
namespace Read
open Lean Meta

-- Never inherit a caller's unrestricted transparency or unlimited budget.
-- Lean counts internal heartbeats in thousandths of an option unit.
def limited {α} (mode : TransparencyMode) (act : MetaM α) (budget := 200000) : MetaM α := do
  let used ← IO.getNumHeartbeats
  let ctx ← readThe Lean.Core.Context
  let cap := used - ctx.initHeartbeats + budget * 1000
  let limit := if ctx.maxHeartbeats == 0 then cap else min cap ctx.maxHeartbeats
  withTheReader Lean.Core.Context (fun c => {c with maxHeartbeats := limit}) do
    let result ← withTransparency mode act
    Lean.Core.checkMaxHeartbeats "Tarn.Read"
    return result

def coreRules : List Name := [
  ``Ap.coreRet, ``Ap.coreSeq, ``Ap.coreFail, ``Ap.coreReq, ``Ap.coreBranch, ``Ap.coreSeqStep,
  ``Ap.coreLoop, ``Ap.coreCall, ``Ap.coreNew, ``Ap.coreGet, ``Ap.coreSet, ``Ap.coreTable,
  ``Ap.coreWord, ``Ap.coreSize, ``Ap.coreValue, ``Ap.coreHash, ``Ap.coreHashData,
  ``Ap.coreHashArray, ``Ap.coreHashPacked, ``Ap.corePrecompile, ``Ap.corePreData,
  ``Ap.corePreArray, ``Ap.coreHashPrefix, ``Ap.corePrePrefix, ``Ap.coreCaseOption,
  ``Ap.coreExpect, ``Ap.resumeOk, ``Ap.resumeFail]


def coreFlag (n : Nat) : Bool := n != 0

theorem flagReq (b : Bool) (e : List Nat) :
    (Core.req b e : Surface.Pure Unit) = Core.req (coreFlag b.toNat) e := by cases b <;> rfl

theorem flagOff (n : Nat) : ((!coreFlag n) = true) = (n = 0) := by simp [coreFlag]

-- Ignore unrelated similarly named declarations. Check the full type
-- against the certificate expected by coreTableBound before using it.
def tableCertificate? (a : Expr) : MetaM (Option (Expr × Expr)) := do
  let some n := a.constName? | return none
  let name := n.appendAfter "_lt"
  let some (.thmInfo thm) := (← getEnv).find? name | return none
  let t := thm.type.getForallBody
  unless t.isAppOfArity ``LT.lt 4 do return none
  let some bound := t.appArg!.nat? | return none
  if bound == 0 || bound ≥ 2^256 then return none
  let b := mkRawNatLit bound
  let expected := (← inferType (mkApp2 (mkConst ``Ap.coreTableBound) a b)).bindingDomain!
  unless ← withReducible (isDefEq expected thm.type) do return none
  return some (b, mkConst name)

def literal (n : Nat) : Expr := mkApp (mkConst ``E.num) (mkRawNatLit n)

-- Packed hashes need their array producer exposed. Follow the unique use
-- through lets, but never move an allocation under a loop or continuation.
def linearUse (body : Expr) (idx : Nat := 0) : Bool :=
  if !body.hasLooseBVar idx then true else
  match body with
  | .bvar _ => true
  | .mdata _ b | .proj _ _ b => linearUse b idx
  | .app f a =>
    if f.hasLooseBVar idx then !a.hasLooseBVar idx && linearUse f idx
    else linearUse a idx
  | .letE _ t v b _ =>
    !t.hasLooseBVar idx &&
      (if v.hasLooseBVar idx then !b.hasLooseBVar (idx + 1) && linearUse v idx
       else linearUse b (idx + 1))
  | _ => false

/-- `#[n, m, ..]`: one literal or more, of `Nat` or of a word of 256 bits.
    `Expr.nat?` alone takes a literal of any type. -/
def numeralArray (val : Expr) : Bool :=
  val.isAppOfArity ``List.toArray 2 && words val.appFn!.appArg! &&
    !val.appArg!.isAppOf ``List.nil && numerals val.appArg!
where
  words (ty : Expr) : Bool :=
    [``Nat, `Tarn.Word256, `Tarn.U256, `Tarn.Bytes32].any ty.isAppOf
  numerals : Expr → Bool
    | .app (.app (.app (.const ``List.cons _) _) x) xs => (x.isRawNatLit || x.nat?.isSome) && numerals xs
    | xs => xs.isAppOf ``List.nil

-- An array of numerals is a table in the code and reserves no memory, so each
-- read can name it. Named once above a branch it becomes a part of the state
-- that the code after the branch takes, where no table can be.
def inlineArray (ty val body : Expr) : Bool :=
  ty.isAppOf ``Array && (numeralArray val ||
    (val.isAppOf ``List.toArray || val.isAppOf `Tarn.Surface.mapRange ||
      val.getUsedConstants.contains ``Array.push) && linearUse body)

-- Apply the environment once, without touching a continuation's body.
partial def applyCall (x cd : Expr) : Expr :=
  match x.consumeMData with
  | .letE n t v b nd => .letE n t v (applyCall b (cd.liftLooseBVars 0 1)) nd
  | f => f.beta #[cd]

end Read
end Tarn
