import Adder.PreludeSpans
import Adder.Export
@MAIN@

set_option adder.scalarFrames true
set_option adder.inlineFrames @PLAN@

open Lean Elab Command Adder.Read in
run_cmd do
  let f := `@ENTRY@
  Adder.Project.writeSpans f @OFFSET@ "@MODULE@.source"
  unless (← getEnv).contains (f ++ `kernel) do
    elabCommand (← `(plain_kernel $(mkIdent f)))
  if (← liftCoreM <| keepsArrays f) && !(← liftCoreM <| keptBelow f).isEmpty then
    let base := if (← getEnv).contains (countedName f) then countedName f else f
    elabCommand (← `(#eval IO.FS.writeFile "@MODULE@.frames" (frame_names% $(mkIdent base))))
  else
    IO.FS.writeFile "@MODULE@.frames" ""

#eval do
  let file ← IO.FS.Handle.mk "@MODULE@.graph" .write
  IO.withStdout (IO.FS.Stream.ofHandle file) (Adder.exportArrays @ENTRY@.kernel)
