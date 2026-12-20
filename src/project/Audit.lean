import @MODULE@
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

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
    |>.setBool `pp.privateNames true
    |>.setBool `pp.universes true
    |>.setBool `pp.piBinderNames true
    |>.setBool `pp.deepTerms true
    |>.set `pp.maxSteps (10000000 : Nat)
  withOptions (fun _ => opts) do
    let isProject (c : Name) : Bool := match src.getModuleIdxFor? c with
      | some i => ![`Init, `Std, `Lean, `Tarn].contains src.header.moduleNames[i.toNat]!.getRoot
      | none => true
    let mut visited : NameSet := {}
    let mut order : Array Name := #[]
    let mut queue : Array Name := #[f]
    if dynamic then queue := queue.push (f ++ `response)
    for c in expected.getUsedConstants do
      if isProject c && c != `Verified.code then queue := queue.push c
    let mut idx := 0
    while idx < queue.size do
      let n := queue[idx]!
      idx := idx + 1
      if visited.contains n || !isProject n then continue
      visited := visited.insert n
      match src.find? n with
      | some (.defnInfo info) =>
        order := order.push n
        for c in info.type.getUsedConstants ++ info.value.getUsedConstants do
          if isProject c && !visited.contains c then queue := queue.push c
      | some (.inductInfo info) =>
        order := order.push n
        for c in info.type.getUsedConstants do
          if isProject c && !visited.contains c then queue := queue.push c
        for ctor in info.ctors do
          if let some (.ctorInfo ci) := src.find? ctor then
            for c in ci.type.getUsedConstants do
              if isProject c && !visited.contains c then queue := queue.push c
      | some (.ctorInfo info) =>
        if isProject info.induct && !visited.contains info.induct then
          queue := queue.push info.induct
      | some (.recInfo info) =>
        for ind in info.all do
          if isProject ind && !visited.contains ind then queue := queue.push ind
      | some (.thmInfo _) => pure ()
      | some _ =>
        throwError "unsupported project declaration in audit statement: {n}"
      | none =>
        throwError "missing project declaration in audit statement: {n}"
    let mut out := "-- Expanded audit statement for Verified.bytecode\n"
    out := out ++ s!"theorem Verified.bytecode : {(← Lean.PrettyPrinter.ppExpr expected).pretty 100}\n"
    for n in order do
      match src.find? n with
      | some (.defnInfo info) =>
        let ty ← Lean.PrettyPrinter.ppExpr info.type
        let val ← Lean.PrettyPrinter.ppExpr info.value
        out := out ++ s!"\ndef {n} : {ty.pretty 100} :=\n  {val.pretty 100}\n"
      | some (.inductInfo info) =>
        let ty ← Lean.PrettyPrinter.ppExpr info.type
        out := out ++ s!"\ninductive {n} : {ty.pretty 100}\n"
        for ctor in info.ctors do
          let some (.ctorInfo ci) := src.find? ctor
            | throwError "missing constructor in audit statement: {ctor}"
          let cty ← Lean.PrettyPrinter.ppExpr ci.type
          out := out ++ s!"  | {ctor} : {cty.pretty 100}\n"
      | _ =>
        throwError "unexpected declaration in audit statement output: {n}"
    if out.any (· == '⋯') then
      throwError "expanded audit statement was truncated by pp.maxSteps"
    IO.FS.writeFile "AuditStatement.txt" out
  IO.println "Verified.bytecode kernel type checked"
