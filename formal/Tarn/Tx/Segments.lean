/- Each cut proves its body for every incoming environment and store.
   Only previously checked cuts can discharge a nested method edge. -/
import Tarn.Tx.Flow
import Lean

namespace Tarn.Tx.DAG
open Lean Elab Command

def Flow.methods : Flow → List Flow
  | .method p => p :: p.methods
  | .choose _ a b => a.methods ++ b.methods
  | .branch _ a b p => a.methods ++ b.methods ++ p.methods
  | .require _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p => p.methods
  | _ => []

def armAt (a : Entry) (states : List Tarn.Kernel.CState) (i : Nat) : Arm :=
  (a.body.methods.getD i .pass, states.getD i (cut 0 []))

def Checked (g : Nodes) (w : Witness) (code : List Nat) (arms : List Arm) : Prop :=
  Valid g w → ∀ cd, ∀ a ∈ arms, ∀ z k, Resume w.low code cd [] a.2 z (a.1.run g cd [] k)

theorem addArm {g w l code a} {as : List Arm}
    (h : checkWith (some as) g w l code (Prod.fst a) (Prod.snd a) none = true)
    (hs : Checked g w code as) : Checked g w code (a :: as) := by
  intro v cd b hb
  rcases List.mem_cons.mp hb with rfl | mem
  · intro z k
    exact checkWith_ok v cd [] (by decide) (by rintro _ ⟨⟩; exact hs v cd)
      _ _ none z k h (by simp)
  · exact hs v cd b mem

theorem segmented {a : Entry} {src w l code arms} (eq : src = a.run)
    (u : upper a.nodes w = true) (hs : Checked a.nodes w code arms)
    (h : checkWith (some arms) a.nodes w l code a.body (cut 0 []) none = true)
    (cd pre) : Runs cd pre code (src cd pre) := by
  subst src
  have v := upper_ok u
  exact checkWith_ok v cd [] (by decide) (by rintro _ ⟨⟩; exact hs v cd)
    _ _ none 0 (fun _ _ => .halts) h (by simp) Tarn.Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ rfl (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,Tarn.Kernel.memOk_nil' _⟩

elab "tx_segments " source:ident runtime:ident w:ident l:ident states:ident "[" names:ident,* "]" : command => do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let body := mkIdent (`_root_ ++ src ++ `read)
  let eq := mkIdent (`_root_ ++ src ++ `stdCore)
  let upperProof := mkIdent `upperCheck
  elabCommand (← `(theorem $upperProof : upper ($body).nodes $w = true := by decide +kernel))
  let labels := names.getElems
  elabCommand (← `(example : ($body).body.methods.length = $(quote labels.size) ∧
      ($states).length = $(quote labels.size) := by decide +kernel))
  let mut ids := #[]
  let mut proofs ← `(term| (show Checked ($body).nodes $w $runtime [] by simp [Checked]))
  for label in labels.reverse do
    let i := quote (labels.size - ids.size - 1)
    let id := mkIdent (label.getId.appendAfter "Arm")
    let proof := mkIdent (label.getId.appendAfter "Check")
    elabCommand (← `(def $id : Arm := armAt $body $states $i))
    elabCommand (← `(theorem $proof : checkWith (some [$ids,*]) ($body).nodes $w $l $runtime
        ($id).1 ($id).2 none = true := by decide +kernel))
    ids := #[id] ++ ids
    proofs ← `(term| addArm (a := $id) $proof $proofs)
  let all := mkIdent `arms
  let checked := mkIdent `checked
  let bytecode := mkIdent `bytecode
  elabCommand (← `(def $all : List Arm := [$ids,*]))
  elabCommand (← `(theorem $checked : checkWith (some $all) ($body).nodes $w $l $runtime
      ($body).body (cut 0 []) none = true := by decide +kernel))
  elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
      Runs cd pre $runtime ($source cd pre) :=
    segmented (arms := $all) $eq $upperProof $proofs $checked cd pre))

end Tarn.Tx.DAG
