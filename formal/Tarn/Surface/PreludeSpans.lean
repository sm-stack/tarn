/- Optional source locations for the project driver. This is separate from
   the kernel and its graph format. Only look inside reachable declarations
   from the user's source tree. Read parsed syntax so comments and strings are skipped. -/
import Tarn.Prelude

namespace Tarn.Project
open Lean Elab Command

/-- The bytes of a revert that its text gives: a string, a word or a list of
    literals. None for what the call computes. -/
private partial def payload? (s : Syntax) : Option (List Nat) := do
  if s.isOfKind ``Parser.Term.paren then return ← payload? s[1]
  if s.isOfKind `«term[_]» then return ← s[1].getSepArgs.toList.mapM (·.isNatLit?)
  unless s.isOfKind ``Parser.Term.app && s[1].getNumArgs == 1 do none
  match s[0].getId with
  | .str _ "stringPayload" => return Surface.stringPayload (← s[1][0].isStrLit?)
  | .str _ "wordBytes" => return wordBytes (← s[1][0].isNatLit?)
  | _ => none

/-- The rows of what `entry` reaches, to `file`. The sources are in `dir` of the
    project, and `errors` has the signatures of the errors declared there. -/
partial def writeSpans (entry : Name) (offset : Nat) (file : String) (dir := "src")
    (errors : Array (Name × String) := #[]) : CommandElabM Unit := do
  let env ← getEnv
  let all ← liftCoreM <| Read.reached entry
  let rows ← IO.mkRef #[]
  for (target, _) in Library.implementations.getState env do
    if all.contains target then rows.modify (·.push s!"{entry} impl {target}\n")
  let routes := ABI.routes.getState env
  let errors := ABI.errors.getState env ++ errors
  if !routes.isEmpty then
    rows.modify (·.push s!"{entry} wrapper\n")
    for (f,sig) in routes do
      let .ok (id, arity, _) := ABI.route sig | continue
      let r ← findDeclarationRanges? f
      let line := (r.map (·.range.pos.line)).getD 1
      let at_ := match env.getModuleIdxFor? f with
        | none => s!"{dir}/Main.lean:{line - offset}"
        | some i => dir ++ "/" ++ (env.header.moduleNames[i.toNat]!.toString.replace "." "/") ++ s!".lean:{line}"
      rows.modify (·.push s!"{entry} abi {at_} {id} {arity} {sig}\n{entry} apply {at_} {f}\n")
  for (f,sig) in errors do
    let .ok (id, _, _) := ABI.route sig | continue
    rows.modify (·.push s!"{f} abiError {id} {sig}\n")
  let mut maps : Std.HashMap String FileMap := {}
  for f in all do
    if f == entry && !routes.isEmpty then continue
    let some (.defnInfo info) := env.find? f | continue
    let some r ← findDeclarationRanges? f | continue
    let mut (path, map, skip) := (dir ++ "/Main.lean", ← getFileMap, offset)
    if let some i := env.getModuleIdxFor? f then
      path := dir ++ "/" ++ (env.header.moduleNames[i.toNat]!.toString.replace "." "/") ++ ".lean"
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
      let found (n : Nat) := do
        let at_ := map.toPosition (code.getPos?.getD 0)
        rows.modify (·.push s!"{scope} site.error {path}:{at_.line - skip}:{at_.column} {f}\n")
        record scope "error" line (toString n)
      if let some n := code.isNatLit? then found n
      else if code.isIdent then
        if let some c := resolve code.getId then
          if let some v := (env.find? c).bind (·.value?) then
            if let some n := v.nat? then found n
    -- A revert whose bytes can be read off the source goes with them.
    let raise (scope : String) (s data : Syntax) : IO Unit := do
      let place := map.toPosition (s.getPos?.getD 0)
      let at_ := s!"{path}:{place.line - skip}:{place.column}"
      if let some bytes := payload? data then
        let hex := String.join (bytes.map fun b => String.ofList (Nat.toDigits 16 (256 + b)).tail)
        rows.modify (·.push s!"{scope} says {at_} {if hex.isEmpty then "-" else hex}\n")
      rows.modify (·.push s!"{scope} site.raise {at_} {f}\n")
    let rec visit (scope : String) (s : Syntax) : IO Unit := do
      let some p := s.getPos? | return
      let line := (map.toPosition p).line
      -- Keep the original line-only rows for profiles. Diagnostic
      -- occurrences additionally identify the declaration and column.
      let site (op : String) (pos := p) := do
        let at_ := map.toPosition pos
        rows.modify (·.push s!"{scope} site.{op} {path}:{at_.line - skip}:{at_.column} {f}\n")
      -- Two libraries can have one macro. Only one of the readings counts.
      if s.isOfKind choiceKind then
        visit scope s[0]
        return
      let nested := s!"{scope}@{p.byteIdx}"
      if s.isOfKind ``Parser.Term.doFor then
        site "loop"
        record scope "loop" line nested
        for a in s.getArgs do visit nested a
        return
      -- `x.neg` and `x.toI24` of a stateful project test what they give.
      if s.isIdent || s.isOfKind ``Parser.Term.proj then
        let last := match if s.isIdent then s.getId else s[2].getId with | .str _ last => last | _ => ""
        if used.any (fun c => (`Tarn).isPrefixOf c && c.getString! == last) then
          if last == "neg" then site "wsub"
          else if last.startsWith "toI" || last.startsWith "toU" then site "cast"
      for a in s.getArgs do visit scope a
      if s.isOfKind `«term__[_]_!» || s.isOfKind ``Prelude.arrayRead then
        site "aget"
        record scope "aget" line
      if s.isOfKind ``Prelude.arrayWrite then
        site "aset"
        record scope "aset" line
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
      -- A requirement with bytes of its own, or a revert.
      if s.getNumArgs > 2 && s[0].getAtomVal == "require!" || s.getNumArgs == 2 && s[0].getAtomVal == "revert!" then
        raise scope s s.getArgs.back!
      if s.getNumArgs > 0 && ["requireErr!", "revert!"].contains s[0].getAtomVal then
        recordError scope line s.getArgs.back!
      if s.isOfKind ``Parser.Term.app then
        if let `(customError $code) := s then recordError scope line code
        let name := s[0].getId
        if s[0].isIdent then
          if let some c := resolve name then
            site "apply"
            record scope "apply" line c.toString
            if let some (_,sig) := errors.find? (·.1 == c) then
              if let .ok (id,_,_) := ABI.route sig then
                site "error"
                record scope "error" line (toString id)
        if name == `throw || name == `Core.req then raise scope s s[1].getArgs.back!
        if name == `Array.replicate then
          site "anew"
          record scope "anew" line
        if let .str _ "set!" := name then record scope "aset" line
        -- A read or a write with a test, which is no operator.
        if let .str _ "get" := name then
          if used.contains ``Surface.Checked.get || used.contains ``CallArray.get then site "aget"
        if let .str _ "set" := name then
          if used.contains ``Surface.Checked.set then site "aset"
        -- An element of an array in the calldata of a stateful project.
        if let .str _ "item" := name then
          if used.contains `Tarn.CallArray.item then site "item"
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
        | "/" => site "wdiv" (s[1].getPos?.getD p); record scope "wdiv" line
        | "%" => site "wmod" (s[1].getPos?.getD p); record scope "wmod" line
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

end Tarn.Project
