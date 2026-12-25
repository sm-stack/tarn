/- Shared steps of the Tx fixtures' export scripts. A script writes its
   graphs, runs the optimizer command given as its arguments and then emits
   the certificates, so one Lean process with one import serves both ends.
   The Makefile keeps the optimizer's options. Nothing here is trusted. -/

namespace Pipeline

/-- Write what `act` prints to `path`. -/
def capture (path : String) (act : IO Unit) : IO Unit :=
  IO.FS.withFile path .write fun h => do
    let out ← IO.setStdout (.ofHandle h)
    try act finally discard <| IO.setStdout out

/-- Run the command, on this process's own output and errors. -/
def run : List String → IO Unit
  | [] => throw (IO.userError "expected the optimizer command")
  | cmd :: args => do
    let code ← (← IO.Process.spawn { cmd, args := args.toArray }).wait
    unless code == 0 do throw (IO.userError s!"{cmd} exited with {code}")

/-- Replace `path` only by different text, as `write_changed` does in Rust. -/
def writeChanged (path text : String) : IO Unit := do
  if ← System.FilePath.pathExists path then
    if (← IO.FS.readFile path) == text then return
  IO.FS.writeFile path text

/-- Run `act`, which rewrites `path`, and keep the old file if it is equal. -/
def keep (path : String) (act : IO Unit) : IO Unit := do
  if !(← System.FilePath.pathExists path) then act
  else
    let old ← IO.FS.readFile path
    let aside := path ++ ".old"
    IO.FS.rename path aside
    try act catch e => IO.FS.rename aside path; throw e
    if (← IO.FS.readFile path) == old then IO.FS.rename aside path
    else IO.FS.removeFile aside

end Pipeline
