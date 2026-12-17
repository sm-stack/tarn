/- Resident, data-only proof writer. No project module is loaded here.
   Statements and the generated modules are still checked by Lake. -/
import Adder.Gen.KernelJson
import Adder.Gen.GenBundle
import Adder.Gen.GenTree

open Lean Adder Adder.Kernel

private structure Link where
  address : String
  routes : List (Nat × Nat × Option Nat × List (Nat × Nat))
  deriving FromJson

private structure Request where
  cwd : String
  kernel : String
  term : String
  base : String
  links : List Link
  limit : Nat
  module : String
  mode : String
  split : Bool := false
  tree : Bool := false
  rom : Option String := none
  deriving FromJson

private def address (hex : String) : IO Nat := do
  unless hex.length == 40 && hex.toList.all (fun c => c.isDigit ||
      ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')) do
    throw (IO.userError "expected 20-byte hex address")
  return beNat (Kernel.Gen.fromHex hex.toLower) 0

private def generate (r : Request) (k : Kernel.Compiled) : IO UInt32 := do
  if r.mode == "bundle" || r.mode == "check" then
    let links ← r.links.zipIdx.mapM fun (m,i) => do
      return Kernel.Gen.ModulePlan.mk i (← address m.address) m.routes
    Kernel.Gen.bundle k r.term r.base links r.limit r.module (r.mode == "check")
    return 0
  let file := fun ext => r.base ++ "." ++ ext
  let output := if r.split then "Artifact.unsplit" else "Artifact.lean"
  if r.mode == "array" || r.mode == "modules" then
    let rom ← r.rom.mapM fun a => do
      return (← address a, Kernel.Gen.fromHex (← IO.FS.readFile (file "rom.hex")))
    return ← GenArr.main k r.term [r.module]
      [if r.mode == "modules" then "modules" else "structured", "Artifact",
       file "hex", file "facts", file "plan", file "low",
       if r.mode == "modules" then toString r.limit else output] (rom := rom)
  unless r.mode == "artifact" || r.mode == "structured" do
    throw (IO.userError "unknown generator mode")
  let status ← Adder.Gen.main k r.term [r.module]
    [r.mode, "Artifact", file "hex", file "ir", file "facts",
     file (if r.mode == "artifact" then "wit" else "plan"), output] (tree := r.tree)
  if status == 0 && r.split then
    let text ← IO.FS.readFile output
    if r.tree then Kernel.Gen.writeTreeModules "Artifact" text r.limit
    else GenArr.writeModules "Artifact" text r.limit
  return status

private def reply (line : String) (cache : IO.Ref (Option (String × Kernel.Compiled))) : IO Json := do
  try
    let r : Request ← IO.ofExcept (Json.parse line >>= fromJson?)
    let data ← IO.FS.readFile r.kernel
    let cached := (← cache.get).filter (fun item => item.1 == data)
    let k ← match cached with
      | some (_,k) => pure k
      | none => do
        let k ← IO.ofExcept (Json.parse data >>= fromJson?)
        cache.set (some (data,k))
        pure k
    let original ← IO.currentDir
    try
      IO.Process.setCurrentDir r.cwd
      let (log,status) ← IO.FS.withIsolatedStreams (generate r k)
      if status != 0 then throw (IO.userError log.trimAscii.toString)
      return Json.mkObj [("ok", .bool true)]
    finally
      IO.Process.setCurrentDir original
  catch err =>
    let message := Kernel.Gen.trialError "GenWorker" "request" err.toString
    let diag := (Json.parse (message.drop "ADDER_TRIAL_DIAG:".length).toString).toOption.getD
      (Json.mkObj [("kind", .str "internal"), ("stage", .str "GenWorker"),
        ("rule", .str "diagnostic"), ("detail", .str message)])
    return Json.mkObj [("ok", .bool false), ("diag", diag)]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let cache ← IO.mkRef none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (← reply line cache).compress
    output.flush
