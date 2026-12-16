/- Optional source locations for the project driver. This is separate from
   the kernel and its graph format. Only look inside reachable declarations
   from the user's source tree. Read parsed syntax so comments and strings are skipped. -/
import Adder.Prelude

namespace Adder.Project
open Lean Elab Command

partial def writeSpans (entry : Name) (offset : Nat) (file : String) : CommandElabM Unit := do
  let env ← getEnv
  let all ← liftCoreM <| Read.reached entry
  let rows ← IO.mkRef #[]
  for (target, _) in Library.implementations.getState env do
    if all.contains target then rows.modify (·.push s!"{entry} impl {target}\n")
  let routes := ABI.routes.getState env
  if !routes.isEmpty then
    rows.modify (·.push s!"{entry} wrapper\n")
    for (f,sig) in routes do
      let .ok (id, arity, _) := ABI.route sig | continue
      let r ← findDeclarationRanges? f
      let line := (r.map (·.range.pos.line)).getD 1
      let at_ := match env.getModuleIdxFor? f with
        | none => s!"src/Main.lean:{line - offset}"
        | some i => "src/" ++ (env.header.moduleNames[i.toNat]!.toString.replace "." "/") ++ s!".lean:{line}"
      rows.modify (·.push s!"{entry} abi {at_} {id} {arity} {sig}\n{entry} apply {at_} {f}\n")
  for (f,sig) in ABI.errors.getState env do
    let .ok (id, _, _) := ABI.route sig | continue
    rows.modify (·.push s!"{f} abiError {id} {sig}\n")
  let mut maps : Std.HashMap String FileMap := {}
  for f in all do
    if f == entry && !routes.isEmpty then continue
    let some (.defnInfo info) := env.find? f | continue
    let some r ← findDeclarationRanges? f | continue
    let mut (path, map, skip) := ("src/Main.lean", ← getFileMap, offset)
    if let some i := env.getModuleIdxFor? f then
      path := "src/" ++ (env.header.moduleNames[i.toNat]!.toString.replace "." "/") ++ ".lean"
      skip := 0
      if let some cached := maps[path]? then map := cached
      else
        let src := System.FilePath.mk ("../" ++ path)
        unless ← src.pathExists do continue
        map := (← IO.FS.readFile src).toFileMap
        maps := maps.insert path map
    let ctx := Parser.mkInputContext map.source path (endPos_valid := Nat.le_refl _)
    let record (scope op : String) (line : Nat) (child := "-") := do
      rows.modify (·.push s!"{scope} {op} {path}:{line - skip} {child}\n")
    let used := info.value.getUsedConstants
    let resolve (n : Name) := used.find? fun c =>
      (c == n || c.toString.endsWith ("." ++ n.toString)) && all.contains c
    let recordError (scope : String) (line : Nat) (code : Syntax) : IO Unit := do
      if let some n := code.isNatLit? then record scope "error" line (toString n)
      else if code.isIdent then
        if let some c := resolve code.getId then
          if let some v := (env.find? c).bind (·.value?) then
            if let some n := v.nat? then record scope "error" line (toString n)
    let rec visit (scope : String) (s : Syntax) : IO Unit := do
      let some p := s.getPos? | return
      let line := (map.toPosition p).line
      -- Keep the original line-only rows for profiles. Diagnostic
      -- occurrences additionally identify the declaration and column.
      let site (op : String) (pos := p) := do
        let at_ := map.toPosition pos
        rows.modify (·.push s!"{scope} site.{op} {path}:{at_.line - skip}:{at_.column} {f}\n")
      let nested := s!"{scope}@{p.byteIdx}"
      if s.isOfKind ``Parser.Term.doFor then
        site "loop"
        record scope "loop" line nested
        for a in s.getArgs do visit nested a
        return
      for a in s.getArgs do visit scope a
      if s.isOfKind `«term__[_]_!» || s.isOfKind ``Prelude.arrayRead then record scope "aget" line
      if s.isOfKind ``Prelude.arrayWrite then record scope "aset" line
      if s.isOfKind ``Prelude.zeroArray then
        site "anew"
        record scope "anew" line
      if s.getNumArgs > 0 && ["dispatch!", "dispatchMay!"].contains s[0].getAtomVal then
        for item in s.getArgs do
          for route in item.getArgs do
            if let `(($abi:str, $_)) := route then
              if let .ok (sig, arity, _) := ABI.route abi.getString then
                let routeLine := (map.toPosition (route.getPos?.getD p)).line
                record scope "abi" routeLine s!"{sig} {arity} {abi.getString}"
            if let `(($sig:num, $arity:num, $_, $abi:str)) := route then
              let routeLine := (map.toPosition (route.getPos?.getD p)).line
              record scope "abi" routeLine s!"{sig.getNat} {arity.getNat} {abi.getString}"
      if s.getNumArgs == 2 && s[0].getAtomVal == "require!" then site "require"
      if s.getNumArgs > 0 && ["requireErr!", "revert!"].contains s[0].getAtomVal then
        recordError scope line s.getArgs.back!
      if s.isOfKind ``Parser.Term.app then
        if let `(customError $code) := s then recordError scope line code
        let name := s[0].getId
        if s[0].isIdent then
          if let some c := resolve name then
            record scope "apply" line c.toString
            if let some (_,sig) := (ABI.errors.getState env).find? (·.1 == c) then
              if let .ok (id,_,_) := ABI.route sig then record scope "error" line (toString id)
        if name == `Array.replicate then
          site "anew"
          record scope "anew" line
        if let .str _ "set!" := name then record scope "aset" line
      if s.getNumArgs > 0 && s[0].getAtomVal == "Array.fill" then
        site "anew"
        record scope "anew" line
        site "loop"
        record scope "loop" line nested
        record nested "aset" line
      if s.getNumArgs == 3 then
        match s[1].getAtomVal with
        | "+" => site "wadd" (s[1].getPos?.getD p); record scope "wadd" line
        | "-" => site "wsub" (s[1].getPos?.getD p); record scope "wsub" line
        | "*" => site "wmul" (s[1].getPos?.getD p); record scope "wmul" line
        | "/" => record scope "wdiv" line
        | "%" => record scope "wmod" line
        | "<" | ">" | "<=" | ">=" => record scope "lt" line
        | "==" | "!=" => record scope "eq" line
        | _ => pure ()
      if s.isOfKind ``Parser.Term.doReturn then record scope "return" line
    let start := r.range.pos
    let decl := r.selectionRange.pos
    rows.modify (·.push s!"{f} site.def {path}:{decl.line - skip}:{decl.column} {f}\n")
    record f.toString "def" start.line (if Read.plainFn.hasTag env f then "frame" else "-")
    let (s, _, _) := Parser.parseCommand ctx {env, options := ← getOptions}
      {pos := map.ofPosition start} {}
    if s.isOfKind ``Prelude.errorDecl then
      if let some code := info.value.nat? then record f.toString "errorDecl" start.line (toString code)
    visit f.toString s
  IO.FS.writeFile file (String.join (← rows.get).toList)

end Adder.Project
