/- Untrusted cut discovery. The compiler's runtime and the reader's tree
   propose literal entry frames and plans. Each proposal has to replay in
   the kernel, as do the routing edges and the common return sequence. -/
import Tarn.TxProto.Join
import Tarn.TxProto.Timer
import Lean

namespace Tarn.TxProto.IR
open Lean Elab Command

deriving instance ToExpr for Sym, Mem
deriving instance ToExpr for SymStore
deriving instance ToExpr for Frame
deriving instance ToExpr for Input
deriving instance ToExpr for Plan

private def nextFork (code : List Nat) (f : Frame) : Plan :=
  let stop (s : Frame) : Option Plan := do
    let (.base .jumpi, pc) ← fetch code s.pc | none
    let .lit dst :: v :: st := s.stack | none
    some (.branch v (.back {s with pc, stack := st}) (.back {s with pc := dst, stack := st}))
  walkRegion code (.start code) stop code.length f

private def skipWrites : Plan → Plan
  | .write p => skipWrites p
  | p => p

-- A guard belongs to its function. At a genuine binary fork we start
-- two fresh segments, in source order (taken, then fallthrough).
private def discover (code : List Nat) (start : Frame) (expected : Plan)
    (f : Frame) : Plan → List Arm
  | .write p => discover code start expected f p
  | .branch _ a b =>
    match skipWrites (nextFork code f) with
    | .branch _ (.back no) (.back yes) =>
      match a with
      | .revert | .error36 .. => discover code start expected yes b
      | _ => discover code yes b yes b ++ discover code no a no a
    | _ => []
  | _ => [(start, expected)]

private def propose (n : Name) (ty val : Expr) : MetaM Unit :=
  addAndCompile (.defnDecl {
    name := n, type := ty, value := ShareCommon.shareCommon val,
    levelParams := [], hints := .regular 1, safety := .safe })

theorem addArm {code pc a} {as : List Arm} (h : ArmOk code pc a)
    (hs : ∀ b ∈ as, ArmOk code pc b) : ∀ b ∈ a :: as, ArmOk code pc b := by
  simpa only [List.forall_mem_cons] using And.intro h hs

elab "tx_segments " source:ident runtime:ident join:ident "[" names:ident,* "]" : command => do
  let code ← liftTermElabM <| unsafe Term.evalTerm (List Nat) (toTypeExpr (List Nat)) runtime
  let some (pc, steps) ← liftTermElabM <| unsafe Term.evalTerm (Option (Nat × Nat))
    (toTypeExpr (Option (Nat × Nat))) join | throwError "missing return join"
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let body := mkIdent (`_root_ ++ src ++ `read)
  let p ← liftTermElabM <| unsafe Meta.evalExpr Plan (mkConst ``Plan)
    (mkApp (mkConst ``plan) (mkConst (src ++ `read)))
  let arms := discover code {pc := 0} p {pc := 0} p
  unless arms.length == names.getElems.size && !arms.isEmpty do
    throwError "found {arms.length} function segments, expected {names.getElems.size}"
  let d := quote pc
  let n := quote steps
  let common := mkIdent `checkedReturn
  elabCommand (← `(#measure_tx $common in
    theorem $common : last $runtime $d $n = true := by decide +kernel))
  let mut ids := #[]
  let mut certs := #[]
  for a in arms, label in names.getElems do
    let name := label.getId.appendAfter "Arm"
    let id := mkIdent name
    let proof := mkIdent (label.getId.appendAfter "Check")
    let qualified := (← getCurrNamespace) ++ name
    liftTermElabM do
      propose qualified (mkConst ``Arm) (← Meta.mkAppM ``Prod.mk #[toExpr a.1, toExpr a.2])
    elabCommand (← `(#measure_tx $proof in
      theorem $proof : ArmOk $runtime $d $id := by unfold ArmOk; decide +kernel))
    ids := ids.push id
    certs := certs.push proof
  let all := mkIdent `arms
  let checked := mkIdent `checked
  let bytecode := mkIdent `bytecode
  let eq := mkIdent (`_root_ ++ src ++ `stdCore)
  elabCommand (← `(def $all : List Arm := [$ids,*]))
  let label := mkIdent `dispatchCheck
  elabCommand (← `(#measure_tx $label in
    theorem $checked : dispatchOk $runtime $d $all $body = true := by decide +kernel))
  let mut proofs ← `(term| (by simp))
  for cert in certs.reverse do
    proofs ← `(term| addArm $cert $proofs)
  elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
      Runs cd pre $runtime ($source cd pre) :=
    segmented (arms := $all) $eq $common $proofs $checked cd pre))

end Tarn.TxProto.IR
