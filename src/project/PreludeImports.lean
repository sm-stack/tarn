import Lean.Elab.Import

-- Parse the checkout's headers without executing or relying on compiled modules.
def main (args : List String) : IO Unit := do
  let mut pending := [(args.headD "Tarn.Prelude").toName]
  let mut seen : Lean.NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let stem := String.intercalate "/" (name.components.tail.map toString)
    let path := s!"Tarn/{stem}.lean"
    let (imports, _, msgs) ← Lean.Elab.parseImports (← IO.FS.readFile path) path
    if msgs.hasErrors then throw <| IO.userError s!"invalid imports in {path}"
    IO.println stem
    for dep in imports do
      if dep.module.getRoot == `Tarn then pending := dep.module :: pending
