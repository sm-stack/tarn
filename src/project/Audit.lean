import @MODULE@

-- Derive the proposition from the source module alone. Read the compiled
-- proof as data, without loading any of its elaborator extensions.
open Lean Meta in
run_meta do
  let src ← getEnv
  if src.contains `Verified.Tarn.Runs || src.contains `Verified.Tarn.Returns then
    throwError "reserved Verified.Tarn namespace shadows the audit claim"
  let configured := "@ENTRY@".toName
  let entry := if (Tarn.ABI.routes.getState src).isEmpty then configured else configured ++ `entry
  let f ← Tarn.Read.sourceEntry entry
  let (call, n, kind) ← Tarn.Read.signature f
  let dynamic := (Tarn.Prelude.returnSlots src).isSome
  let compiled ← Lean.importModules #[{ module := `Statements }] {}
  let some (.thmInfo thm) := compiled.find? `Verified.bytecode
    | throwError "missing compiled Verified.bytecode theorem"
  let equal := Lean.Kernel.isDefEqGuarded compiled {}
  let literal := fun len num => mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit len) (mkRawNatLit num)
  unless equal (mkConst `Verified.code) (literal @LENGTH@ 0x@HEX@) do
    throwError "compiled Verified.code differs from supplied bytes"
  let pins : List (Nat × Nat × Nat) := [@PINS@]
  let expected ← withLocalDeclD `cd (mkConst `Tarn.Call) fun cd => do
    let mut value := mkConst f
    if call then value := mkApp value cd
    for i in [:n] do
      value := mkApp value (mkApp2 (mkConst `Tarn.Call.word) cd (mkRawNatLit (4 + 32*i)))
    let (claim, result) ← if dynamic then
        pure (`Tarn.Runs, mkApp (mkConst (f ++ `response)) cd)
      else match kind with
        | .number => pure (`Tarn.Returns, ← mkListLit (mkConst `Nat) [value])
        | .list => pure (`Tarn.Returns, value)
        | .outcome => pure (`Tarn.Runs, value)
        | .may => pure (`Tarn.Runs, mkApp (mkConst `Tarn.Outcome.of) value)
    let mut goal := mkApp3 (mkConst claim) cd (mkConst `Verified.code) result
    for (addr, len, num) in pins.reverse do
      let atAddr := mkApp2 (mkConst `Tarn.Chain.codeAt) (mkApp (mkConst `Tarn.Call.chain) cd) (mkRawNatLit addr)
      goal := ← mkArrow (← mkEq atAddr (literal len num)) goal
    mkForallFVars #[cd] goal
  unless thm.levelParams.isEmpty && equal thm.type expected do
    throwError "compiled Verified.bytecode has the wrong kernel type"
  let opts := (← getOptions)
    |>.setBool `pp.fullNames true
    |>.setBool `pp.notation false
    |>.setBool `pp.explicit true
    |>.setBool `pp.proofs true
    |>.setBool `pp.deepTerms true
    |>.set `pp.maxSteps (10000000 : Nat)
  withOptions (fun _ => opts) do
    let mut out := "-- Expanded audit statement for Verified.bytecode\n"
    out := out ++ s!"theorem Verified.bytecode : {(← Meta.ppExpr expected).pretty 100}\n"
    let mut defs ← Tarn.Read.reached f
    if dynamic then
      for n in ← Tarn.Read.reached (f ++ `response) do
        unless defs.contains n do defs := defs.push n
    for n in defs do
      let some (.defnInfo info) := src.find? n | continue
      let ty ← Meta.ppExpr info.type
      let val ← Meta.ppExpr info.value
      out := out ++ s!"\ndef {n} : {ty.pretty 100} :=\n  {val.pretty 100}\n"
    IO.FS.writeFile "AuditStatement.txt" out
  IO.println "Verified.bytecode kernel type checked"
