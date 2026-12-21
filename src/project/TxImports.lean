import Main

open Lean in
private def reportTxImports (env : Environment) : CoreM Unit := do
  -- Check core provenance here and let Rust match every other import to
  -- a scanned project file or to the same Tarn checkout as the pins.
  let lib ← getLibDir (← getBuildDir)
  let mut modules : Array (String × String) := #[]
  for n in env.header.moduleNames do
    let path ← IO.FS.realPath (← findOLean n)
    if [`Init, `Std, `Lean].contains n.getRoot then
      unless path == modToFilePath lib n "olean" do
        throwError "unexpected core module path for {n}: {path}"
    else
      modules := modules.push (n.toString, path.toString)
  IO.println s!"Tx imports {(toJson modules).compress}"
