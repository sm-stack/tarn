namespace Verified
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Lean Elab Command
run_cmd do
  let ns ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdent `witness)
  let proof ← LocalProof.assemble ns.getPrefix (mkIdent `code)
  let id := mkIdent `calls
  elabCommand (← `(theorem $id : Procedure.ArrayCall.Local.Evidence code localPlan.route := $proof))

theorem checked : Does code 0 (some 0) entry :=
  LocalProof.does (a := entry) (b := entry) (w := witness) (l := cuts) (plan := localPlan)
    (fun _ _ => rfl) (upper_ok (by decide +kernel)) (by decide +kernel) calls

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code (entry.run cd pre) :=
  segmented rfl checked rfl rfl cd pre

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bytecode
end Verified
