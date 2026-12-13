/- Optional source locations for the project driver. This is separate from
   the kernel and its graph format. Only look inside reachable declarations
   from this file. Read parsed syntax so comments and strings are skipped. -/
import Adder.Read

namespace Adder.Project
open Lean Elab Command

partial def writeSpans (entry : Name) (offset : Nat) (file : String) : CommandElabM Unit := do
  let env ← getEnv
  let map ← getFileMap
  let ctx := Parser.mkInputContext map.source "src/Main.lean"
  let rows ← IO.mkRef #[]
  let record (scope op : String) (line : Nat) (child := "-") := do
    rows.modify (·.push s!"{scope} {op} {line - offset} {child}\n")
  let rec visit (scope : String) (s : Syntax) : IO Unit := do
    let some p := s.getPos? | return
    let line := (map.toPosition p).line
    let nested := s!"{scope}@{p.byteIdx}"
    if s.isOfKind ``Parser.Term.doFor then
      record scope "loop" line nested
      for a in s.getArgs do visit nested a
      return
    for a in s.getArgs do visit scope a
    if s.isOfKind `«term__[_]_!» then record scope "aget" line
    if s.isOfKind ``Parser.Term.app then
      let name := s[0].getId
      if name == `Array.replicate then record scope "anew" line
      if let .str _ "set!" := name then record scope "aset" line
    if s.getNumArgs > 0 && s[0].getAtomVal == "Array.fill" then
      record scope "anew" line
      record scope "loop" line nested
      record nested "aset" line
    if s.getNumArgs == 3 then
      match s[1].getAtomVal with
      | "+" => record scope "wadd" line
      | "-" => record scope "wsub" line
      | "*" => record scope "wmul" line
      | "<" => record scope "lt" line
      | "==" => record scope "eq" line
      | _ => pure ()
    if s.isOfKind ``Parser.Term.doReturn then record scope "return" line
  for f in ← liftCoreM <| Read.reached entry do
    if (env.getModuleIdxFor? f).isSome then continue
    let some r ← findDeclarationRanges? f | continue
    let start := r.range.pos
    record f.toString "def" start.line
    let (s, _, _) := Parser.parseCommand ctx {env, options := ← getOptions}
      {pos := map.ofPosition start} {}
    visit f.toString s
  IO.FS.writeFile file (String.join (← rows.get).toList)

end Adder.Project
