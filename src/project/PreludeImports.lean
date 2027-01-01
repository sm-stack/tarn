import Lean.Elab.Import

-- Parse the checkout's headers without executing or relying on compiled modules.
def main (args : List String) : IO Unit := do
  -- In full mode report even imports outside Tarn, including implicit Init.
  let full := args.head? == some "--all"
  let roots := if full then args.drop 1 else [args.headD "Tarn.Prelude"]
  let mut pending := roots.map String.toName
  let mut seen : Lean.NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if full then IO.println name
    if name.getRoot != `Tarn then continue
    let stem := String.intercalate "/" (name.components.tail.map toString)
    let path := s!"Tarn/{stem}.lean"
    let (imports, _, msgs) ← Lean.Elab.parseImports (← IO.FS.readFile path) path
    if msgs.hasErrors then throw <| IO.userError s!"invalid imports in {path}"
    unless full do IO.println stem
    for dep in imports do
      if full || dep.module.getRoot == `Tarn then pending := dep.module :: pending
