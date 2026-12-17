import @MODULE@
import @LIB@

-- Derive the source claim afresh from the entry checked by the reader.
open Lean Elab Command Adder.Read in
run_cmd do
@CLAIM@

#eval do
  let status ← @GEN@.main @ENTRY@.kernel "@ENTRY@.kernel" ["@MODULE@"]
    ["@MODE@", "Artifact", @INPUTS@, "@OUTPUT@"]@ROM@
  unless status == 0 do throw (IO.userError "proof generation failed")
@SPLIT@
