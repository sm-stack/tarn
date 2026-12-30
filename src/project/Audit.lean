import @MODULE@
import Tarn.Machine
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

-- Derive the proposition from the source module alone. Read the compiled
-- proof as data, without loading any of its elaborator extensions.
-- @INSTANCES@
open Lean Meta in
run_meta do
  let src ← getEnv
  if [`Verified.Tarn.EVM.Runs,`Verified.Tarn.EVM.ended,`Verified.Tarn.Runs].any src.contains then
    throwError "reserved Verified.Tarn namespace shadows the audit claim"
  let configured := "@ENTRY@".toName
  let entry := if src.contains (configured ++ `entry) then configured ++ `entry else configured
  let f ← Tarn.Read.sourceEntry entry
  let (call, n, kind) ← Tarn.Read.signature f
  let dynamic := (Tarn.Prelude.returnSlots (Tarn.Prelude.routesFor src entry)).isSome
-- @RAW_TYPE@
  let raw ← rawReturn? entry
  let compiled ← Lean.importModules #[{ module := `Statements }] {}
  Instances.check compiled f
  let some (.thmInfo thm) := compiled.find? `Verified.bytecode
    | throwError "missing compiled Verified.bytecode theorem"
  let equal := Lean.Kernel.isDefEqGuarded compiled {}
  let literal := fun len num => mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit len) (mkRawNatLit num)
  unless equal (mkConst `Verified.code) (literal @LENGTH@ 0x@HEX@) do
    throwError "compiled Verified.code differs from supplied bytes"
  let pins : List (Nat × Nat × Nat) := [@PINS@]
  let expected ← withLocalDeclD `cd (mkConst `Tarn.Tx.TxCall) fun frame => do
    withLocalDeclD `own (mkConst `Tarn.Tx.Own) fun own => do
    let cd := mkApp (mkConst `Tarn.Tx.TxCall.toCall) frame
    let mut value := mkConst f
    if call then value := mkApp value cd
    for i in [:n] do
      value := mkApp value (mkApp2 (mkConst `Tarn.Call.word) cd (mkRawNatLit (4 + 32*i)))
    let returns := mkApp (mkConst `Tarn.Outcome.returns)
    let result ← if dynamic then
        pure (mkApp (mkConst (f ++ `response)) cd)
      else match kind with
        | .number => pure (returns (← mkListLit (mkConst `Nat) [value]))
        | .list => pure (returns value)
        | .outcome => pure value
        | .may => pure (mkApp (mkConst `Tarn.Outcome.of) value)
    let result := match raw with
      | some n => mkApp2 (mkConst `Tarn.Kernel.RawReturn.result) (mkRawNatLit n) result
      | none => result
    let mut goal := mkApp4 (mkConst `Tarn.EVM.Runs) frame own (mkConst `Verified.code)
      (mkApp2 (mkConst `Tarn.EVM.ended) own result)
    for (addr, len, num) in pins.reverse do
      let atAddr := mkApp2 (mkConst `Tarn.Chain.codeAt) (mkApp (mkConst `Tarn.Call.chain) cd) (mkRawNatLit addr)
      goal := ← mkArrow (← mkEq atAddr (literal len num)) goal
    mkForallFVars #[frame, own] goal
  unless thm.levelParams.isEmpty && equal thm.type expected do
    throwError "compiled Verified.bytecode has the wrong kernel type"
  IO.println "Verified.bytecode kernel type checked"
