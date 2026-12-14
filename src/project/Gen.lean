import @MODULE@
import @LIB@

-- Derive the source claim afresh from the entry checked by the reader.
open Lean Elab Command Adder.Read in
run_cmd do
  let f ← liftTermElabM <| sourceEntry `@ENTRY@
  let (call, n, kind) ← liftTermElabM <| signature f
  let args := (if call then " cd" else "") ++
    String.join ((List.range n).map fun i => s!" (cd {4 + i * 32})")
  let value := "_root_." ++ f.toString ++ args
  let claim := match kind with
    | .number => s!"Returns [{value}]"
    | .list => s!"Returns ({value})"
    | .outcome => s!"Runs ({value})"
    | .may => s!"Runs (_root_.Adder.Outcome.of ({value}))"
  let env ← getEnv
  let claim := if Adder.Prelude.pairedReturn env then
    s!"Pair (_root_.{f}.response cd)"
  else if (Adder.Prelude.returnSlots env).isSome then
    s!"Dynamic (_root_.{f}.response cd)" else claim
  IO.FS.writeFile "@MODULE@.spec" claim

#eval do
  let status ← @GEN@.main @ENTRY@.kernel "@ENTRY@.kernel" ["@MODULE@"]
    ["@MODE@", "Artifact", @INPUTS@, "@OUTPUT@"]@ROM@
  unless status == 0 do throw (IO.userError "proof generation failed")
@SPLIT@
