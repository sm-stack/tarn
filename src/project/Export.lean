import Tarn.Surface.PreludeSpans
import Tarn.Surface.Export
@CODEC@
@LIBRARY@
@MAIN@
@OUTLINE@
set_option maxHeartbeats @HEARTBEATS@
set_option maxRecDepth 65536
set_option Elab.inServer false
set_option tarn.scalarFrames true
set_option tarn.projectSites true
@PROJECT_ARRAYS@
set_option tarn.inlineFrames @PLAN@
@CHECK@

open Lean Elab Command Tarn.Read Tarn.Prelude in
run_cmd do
  let policy := json% @FRAMES@
  let .ok names := (fromJson? policy : Except String (Option (List String)))
    | throwError "invalid frame selection"
  for frame in names.getD [] do
    let n := frame.toName
    let some (.defnInfo _) := (← getEnv).find? n
      | throwError "build.frames: unknown definition {n}"
    unless plainFn.hasTag (← getEnv) n do
      elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ n))))
  let f ← projectEntry `@ENTRY@
  let routes := routesFor (← getEnv) f
  -- Frame discovery and lowering consult the active handlers.
  modifyEnv fun env => Tarn.ABI.routes.setState env routes
  if names.isNone then
    -- Resolve only on demand so explicit lists still work with older libraries.
    let discover := mkIdent `Tarn.Read.discoverFrames
    elabCommand (← `(run_cmd ($discover:ident $(quote f))))
  if (← get).messages.hasErrors then return
-- @RAW_TYPE@
  let raw ← liftTermElabM <| rawReturn? f
  Tarn.Project.writeSpans f @OFFSET@ "@MODULE@.source"
  unless ← @PREPARE@ do
    IO.FS.writeFile "@MODULE@.frames" ""
    IO.FS.writeFile "@MODULE@.graph" ""
    @EMPTY_DATA@
    return
  unless (← getEnv).contains (f ++ `kernel) do
    unless ← lowerInputs f do
      elabCommand (← `(plain_kernel $(mkIdent f)))
  if (← get).messages.hasErrors then return
-- @OUTPUT@
  if !(← liftCoreM <| keptBelow f).isEmpty then
    let f ← liftTermElabM <| sourceEntry f
    -- Follow plain_kernel through frontend lowering before locating frames.
    let f := if (← getEnv).contains (f ++ `lowered) then f ++ `lowered else f
    elabCommand (← `(#eval IO.FS.writeFile "@MODULE@.frames" (frame_names% $(mkIdent f))))
  else
    IO.FS.writeFile "@MODULE@.frames" ""

  let dynamic := (Tarn.Prelude.returnSlots routes).isSome
  let paired := Tarn.Prelude.pairedReturn routes
  let kernel := mkIdent (f ++ `kernel)
  if let some n := raw then
    -- The operators may be those of words here, by an `open` of the source.
    let words := Nat.div (Nat.add n 31) 32
    elabCommand (← `(#eval show IO Unit from do
      unless ($kernel).outs.length == $(quote words) do
        throw <| IO.userError s!"RawReturn {$(quote n)} takes {$(quote words)} words, not {($kernel).outs.length}"))
    if (← get).messages.hasErrors then return
  elabCommand (← `(#eval do
    @SERIALIZE@
    let file ← IO.FS.Handle.mk "@MODULE@.graph" .write
    if $(quote paired) then file.putStrLn "PAIR_RETURN"
    else if $(quote dynamic) then file.putStrLn "DYNAMIC_RETURN"
    else if let some n := ($(quote raw) : Option Nat) then file.putStrLn s!"RAW_RETURN {n}"
    IO.withStdout (IO.FS.Stream.ofHandle file) (Tarn.exportArrays $kernel)))
@DATA@
