/- Where each place that can revert lies in the source of a Tx entry, for
   `tarn test` after a test that failed, and which functions are behind its
   `receive` and `fallback`. No proof reads this. -/
import Main
import Tarn.Tx.Dispatch
import Tarn.Surface.PreludeSpans
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let errors := (Tarn.Tx.errors.getState env).map fun (sig,name,_) => (name,sig)
  let file := ".lake/Witness.source"
  Tarn.Project.writeSpans `@ENTRY@ 0 file "formal" errors
  let some (.defnInfo entry) := env.find? `@ENTRY@ | return
  let #[_,receive,miss] := entry.value.getAppArgs | return
  unless entry.value.isAppOf ``Tarn.Tx.External.route do return
  let mut doors := ""
  for (door,code) in [("receive",receive),("fallback",miss)] do
    for f in code.getUsedConstants do
      let some i := env.getModuleIdxFor? f | continue
      let some info := env.find? f | continue
      if (`Tarn).isPrefixOf env.header.moduleNames[i.toNat]! then continue
      if info.type.isAppOf ``Tarn.Tx.Tx then doors := doors ++ s!"door {door} {f}\n"
  IO.FS.writeFile file ((← IO.FS.readFile file) ++ doors)
