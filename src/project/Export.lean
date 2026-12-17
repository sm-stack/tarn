import Adder.Surface.PreludeSpans
import Adder.Surface.Export
@CODEC@
@LIBRARY@
@MAIN@
@OUTLINE@
set_option maxHeartbeats @HEARTBEATS@
set_option maxRecDepth 65536
set_option adder.kernelSeconds @SECONDS@
set_option Elab.inServer false
set_option adder.scalarFrames true
@PROJECT_ARRAYS@
set_option adder.inlineFrames @PLAN@
@CHECK@

open Lean Elab Command Adder.Read Adder.Prelude in
run_cmd do
  let policy := json% @FRAMES@
  let .ok names := (fromJson? policy : Except String (Option (List String)))
    | throwError "invalid frame selection"
  for frame in names.getD [] do
    let n := frame.toName
    let some (.defnInfo _) := (← getEnv).find? n
      | throwError "build.frames: unknown definition {n}"
    unless plainFn.hasTag (← getEnv) n do
      elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ n))))
  let f ← exportContract `@ENTRY@
  if names.isNone then
    -- Resolve only on demand so explicit lists still work with older libraries.
    let discover := mkIdent `Adder.Read.discoverFrames
    elabCommand (← `(run_cmd ($discover:ident $(quote f))))
  if (← get).messages.hasErrors then return
  Adder.Project.writeSpans f @OFFSET@ "@MODULE@.source"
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
    -- Follow plain_kernel through frontend lowering before locating counted loops.
    let f := if (← getEnv).contains (f ++ `lowered) then f ++ `lowered else f
    let base := if (← getEnv).contains (countedName f) then countedName f else f
    if ← liftCoreM <| keepsArrays f then
      elabCommand (← `(#eval IO.FS.writeFile "@MODULE@.frames" (frame_names% $(mkIdent base))))
    else
      elabCommand (← `(#eval IO.FS.writeFile "@MODULE@.frames" (scalar_frame_names% $(mkIdent base))))
  else
    IO.FS.writeFile "@MODULE@.frames" ""

  let dynamic := (Adder.Prelude.returnSlots (← getEnv)).isSome
  let paired := Adder.Prelude.pairedReturn (← getEnv)
  let kernel := mkIdent (f ++ `kernel)
  elabCommand (← `(#eval do
    @SERIALIZE@
    let file ← IO.FS.Handle.mk "@MODULE@.graph" .write
    if $(quote paired) then file.putStrLn "PAIR_RETURN"
    else if $(quote dynamic) then file.putStrLn "DYNAMIC_RETURN"
    IO.withStdout (IO.FS.Stream.ofHandle file) (Adder.exportArrays $kernel)))
@DATA@
