/- Check the compiled Tx claim against Main and the supplied bytes.
   This probe does not depend on the witness's elaborator extensions. -/
import Main

open Lean Meta in
run_meta do
  let entry := "@ENTRY@".toName
  let some (.defnInfo fn) := (← getEnv).find? entry
    | throwError "expected a Tx definition from Main"
  let txType := mkApp (mkConst `Tarn.TxProto.Tx) (mkApp (mkConst `List [0]) (mkConst `Nat))
  unless fn.levelParams.isEmpty && Lean.Kernel.isDefEqGuarded (← getEnv) {} fn.type txType do
    throwError "expected a single Tx entry returning a list of words"
  let compiled ← Lean.importModules #[{ module := `Statements }] {}
  let some (.thmInfo thm) := compiled.find? `Verified.bytecode
    | throwError "missing compiled Verified.bytecode"
  let equal := Lean.Kernel.isDefEqGuarded compiled {}
  let code := mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit @LENGTH@) (mkRawNatLit 0x@HEX@)
  unless equal (mkConst `Verified.code) code do throwError "different compiled Tx runtime"
  let expected ← withLocalDeclD `cd (mkConst `Tarn.TxProto.TxCall) fun cd =>
    withLocalDeclD `pre (mkConst `Tarn.TxProto.Own) fun pre =>
      mkForallFVars #[cd, pre] (mkApp4 (mkConst `Tarn.TxProto.Runs) cd pre code
        (mkApp2 (mkConst entry) cd pre))
  unless thm.levelParams.isEmpty && equal thm.type expected do
    throwError "compiled Tx theorem has the wrong kernel type"
  let deps ← withEnv compiled (collectAxioms `Verified.bytecode)
  unless deps.all (fun n => n == `propext || n == `Quot.sound) do
    throwError "unexpected Tx proof dependencies {deps}"
  IO.println s!"Verified.bytecode Tx kernel type checked {deps.toList}"
