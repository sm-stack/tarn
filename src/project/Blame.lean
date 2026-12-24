-- Where the reader refuses the project's source (`Tarn.Blame`).
import Tarn.Surface.PreludeBlame
import Tarn.Surface.Export
@MAIN@
set_option maxHeartbeats @HEARTBEATS@
set_option maxRecDepth 65536
set_option tarn.kernelSeconds @SECONDS@
set_option Elab.inServer false
set_option tarn.scalarFrames true
@PROJECT_ARRAYS@
set_option tarn.inlineFrames @PLAN@
set_option tarn.checkOnly true

-- `Tarn.Prelude` stays closed: its scoped `+` would reach the source again.
open Lean Elab Command in
run_cmd Tarn.Blame.run `@ENTRY@ @OFFSET@ "Blame.out" fun name => do
  let f ← Tarn.Prelude.exportContract name
  if (← get).messages.hasErrors then return
  unless ← Tarn.Prelude.lowerInputs f do elabCommand (← `(plain_kernel $(mkIdent f)))
