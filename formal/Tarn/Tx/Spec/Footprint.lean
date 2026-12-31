/- A proof-side footprint for storage predicates. -/
import Tarn.Tx.Spec.Spans
import Tarn.Tx.Spec.Lift
import Tarn.Tx.FieldProof

namespace Tarn.Tx

class Framed (I : Own → Prop) (spans : outParam (List Span)) : Prop where
  same : ∀ {s t : Own}, (∀ a ∈ spans, ∀ i, i < a.width →
    t.slot (wadd a.base i) % W = s.slot (wadd a.base i) % W) → I s → I t

variable {I J : Own → Prop} {l r : List Span}

theorem Framed.transfer [h : Framed I l] {s t : Own} (eq : Own.Same s t) : I s → I t :=
  h.same fun _ _ _ _ => eq.slot _ (Nat.mod_lt _ (by decide : W > 0))

instance [h : Framed I l] [g : Framed J r] : Framed (fun s => I s ∧ J s) (l ++ r) where
  same eq p := ⟨h.same (fun a ha => eq a (List.mem_append_left _ ha)) p.1,
    g.same (fun a ha => eq a (List.mem_append_right _ ha)) p.2⟩

theorem Framed.write [h : Framed I l] {s : Own} {q v : Nat} (off : Outside q l) (p : I s) :
    I (s.sstore q v) :=
  h.same (fun a m i lt => by simp only [Own.sstore, Own.slot, put, ite_eq_right (off a m i lt)]) p

theorem Framed.field {α : Type} (f : Field α) (bound : f.cell.slot < W) (P : α → Prop) :
    Framed (fun s => P (f.value s)) [⟨f.cell.slot,1⟩] where
  same {s t} eq p := by
    have e := eq ⟨f.cell.slot,1⟩ (by simp) 0 (Nat.zero_lt_succ 0)
    simp only [first_slot bound] at e
    have same : f.value t = f.value s := congrArg (f.codec.load f.cell) (by congr 1)
    exact same.symm ▸ p

theorem Framed.written [h : Framed I l] {s : Own} {c : Cell} {v : Nat} (off : Outside c.slot l) (p : I s) :
    I (c.written s v) :=
  h.same (fun a m i lt => by rw [Cell.written_slot _ _ _ (off a m i lt)]) p

syntax frameReaders := " [" ident,* "]"

/-- Open the given readers and specialize the frame hypothesis at each slot. -/
macro "tx_framed" fs:(frameReaders)? : tactic => do
  let fs := fs.map (fun stx => stx.raw[1].getSepArgs.map (fun f => (⟨f⟩ : Lean.Ident))) |>.getD #[]
  let op ← if fs.isEmpty then `(tactic| skip) else `(tactic| unfold $fs* at *)
  `(tactic| (constructor; intro s t eq h; $op:tactic
             simp only [List.forall_mem_cons, List.not_mem_nil, forall_const, false_implies, true_implies,
               and_true, Nat.lt_one_iff, forall_eq] at eq
             simpa only [Field.value, eq] using h))

namespace Does
variable {α β : Type} {cd : TxCall} {P : Own → Prop} {T : β → Own → Prop}

@[tx_vc_rule] theorem fieldRead {f : Field α} {k : α → Tx β}
    (g : ∀ a, Does I cd (fun s => P s ∧ a = f.value s) (k a) T) :
    Does I cd P (f.get.toTx >>= k) T :=
  fun s p tail post => g _ s ⟨p,rfl⟩ tail post

theorem fieldWrite {x : Tx Unit} {c : Cell} {v : Nat} {k : Unit → Tx β}
    (step : ∀ s, x cd s = if cd.static then .halts else .pure () (c.written s v))
    (g : Does I cd (fun t => ∃ s, P s ∧ t = c.written s v) (k ()) T) :
    Does I cd P (x >>= k) T := by
  intro s p tail post
  rw [Tx.bind_apply, Tx.bind_apply, step]
  split
  · trivial
  · exact g _ ⟨s,p,rfl⟩ tail post

@[tx_vc_rule] theorem cellWrite {c : Cell} {v : Nat} {k : Unit → Tx β}
    (g : Does I cd (fun t => ∃ s, P s ∧ t = c.written s v) (k ()) T) :
    Does I cd P (c.write v >>= k) T :=
  fieldWrite (Cell.write_apply _ _ cd) g

theorem offField [Framed I l] {f : Field α} {x : α} {v : Nat} {k : Unit → Tx β}
    (step : ∀ s, f.set x cd s = if cd.static then .halts else .pure () (f.cell.written s v))
    (off : Outside f.cell.slot l) (g : Does I cd I (k ()) T) :
    Does I cd I (f.set x >>= k) T :=
  fieldWrite step (g.weaken fun _ ⟨_,p,e⟩ => e.symm ▸ Framed.written off p)

theorem offWrite [Framed I l] {q v : Nat} {k : Unit → Tx β} (off : Outside q l)
    (g : Does I cd I (k ()) T) : Does I cd I (sstore q v >>= k) T :=
  Does.write (fun _ p => Framed.write off p) g
end Does

open Lean Meta Elab Command
/-- For a mapping path, compare the pasted reader with the actual path.
    A layout name selects all its mappings. Readers are named after the
    field with an At suffix, or supplied explicitly for a single path. -/
private def storagePaths (layout : Ident) (reader : Option Ident) (printOnly : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let mut found := false
  for (n,c) in env.constants.toList do
    if n != layout.getId && n.getPrefix != layout.getId then continue
    let some v := c.value? | continue
    unless v.getUsedConstants.contains ``mappingSlot do continue
    unless ← liftTermElabM (forallTelescope c.type fun xs _ => pure ((v.beta xs).isAppOf ``mappingSlot)) do continue
    found := true
    let id := reader.getD (mkIdent (.mkSimple (n.getString! ++ "At")))
    liftTermElabM do
      forallTelescope c.type fun xs _ => do
        let args := xs.mapIdx fun i _ => s!"k{i}"
        let mut body := toString (← ppExpr (v.beta xs).appArg!)
        for arg in args do body := s!"(hashPair cd {arg} {body})"
        let bs := if args.isEmpty then "" else s!" ({String.intercalate " " args.toList} : Nat)"
        if printOnly then
          logInfo m!"def {id.getId} (cd : TxCall){bs} := {body}"
        else
          let rn ← realizeGlobalConstNoOverloadWithInfo id
          withLocalDeclD `cd (mkConst ``TxCall) fun cd => do
            let path := mkApp2 (mkConst ``Tx.slot) (mkAppN (mkConst n) xs) cd
            let actual := mkAppN (mkApp (mkConst rn) cd) xs
            unless ← isDefEq actual path do throwErrorAt id "{rn} disagrees with {n}"
  unless found do throwErrorAt layout "no mapping paths found"

syntax storageReader := " using " ident
elab "spec_storage? " layout:ident : command => storagePaths layout none true
elab "spec_storage " layout:ident reader:(storageReader)? : command =>
  storagePaths layout (reader.map (fun s => ⟨s.raw[1]⟩)) false

end Tarn.Tx
