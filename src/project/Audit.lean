import @MODULE@

-- Derive the proposition from the source module alone. Read the compiled
-- proof as data, without loading any of its elaborator extensions.
open Lean Meta in
run_meta do
  let src ← getEnv
  if src.contains `Verified.Adder.Runs || src.contains `Verified.Adder.Returns then
    throwError "reserved Verified.Adder namespace shadows the audit claim"
  let configured := "@ENTRY@".toName
  let entry := if (Adder.ABI.routes.getState src).isEmpty then configured else configured ++ `entry
  let f ← Adder.Read.sourceEntry entry
  let (call, n, kind) ← Adder.Read.signature f
  let dynamic := (Adder.Prelude.returnSlots src).isSome
  let compiled ← Lean.importModules #[{ module := `Statements }] {}
  let some (.thmInfo thm) := compiled.find? `Verified.bytecode
    | throwError "missing compiled Verified.bytecode theorem"
  let equal := Lean.Kernel.isDefEqGuarded compiled {}
  let literal := fun len num => mkApp2 (mkConst `Adder.bytesOf) (mkRawNatLit len) (mkRawNatLit num)
  unless equal (mkConst `Verified.code) (literal @LENGTH@ 0x@HEX@) do
    throwError "compiled Verified.code differs from supplied bytes"
  let pins : List (Nat × Nat × Nat) := [@PINS@]
  let expected ← withLocalDeclD `cd (mkConst `Adder.Call) fun cd => do
    let mut value := mkConst f
    if call then value := mkApp value cd
    for i in [:n] do
      value := mkApp value (mkApp2 (mkConst `Adder.Call.word) cd (mkRawNatLit (4 + 32*i)))
    let (claim, result) ← if dynamic then
        pure (`Adder.Runs, mkApp (mkConst (f ++ `response)) cd)
      else match kind with
        | .number => pure (`Adder.Returns, ← mkListLit (mkConst `Nat) [value])
        | .list => pure (`Adder.Returns, value)
        | .outcome => pure (`Adder.Runs, value)
        | .may => pure (`Adder.Runs, mkApp (mkConst `Adder.Outcome.of) value)
    let mut goal := mkApp3 (mkConst claim) cd (mkConst `Verified.code) result
    for (addr, len, num) in pins.reverse do
      let atAddr := mkApp2 (mkConst `Adder.Chain.codeAt) (mkApp (mkConst `Adder.Call.chain) cd) (mkRawNatLit addr)
      goal := ← mkArrow (← mkEq atAddr (literal len num)) goal
    mkForallFVars #[cd] goal
  unless thm.levelParams.isEmpty && equal thm.type expected do
    throwError "compiled Verified.bytecode has the wrong kernel type"
  IO.println "Verified.bytecode kernel type checked"
