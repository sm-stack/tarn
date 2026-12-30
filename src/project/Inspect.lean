import @MODULE@
set_option pp.explicit @EXPLICIT@
set_option pp.fullNames true
set_option pp.notation false
set_option pp.proofs @EXPLICIT@
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
set_option maxRecDepth 65536
set_option maxHeartbeats @HEARTBEATS@
#check @ENTRY@
#print @ENTRY@
#print axioms @ENTRY@

-- Inspection only. Reuse the elaborated call graph and original syntax,
-- including sites eliminated by inlining or constant folding.
open Lean Elab Command in
run_cmd do
  activateScoped `Tarn.Prelude
  activateScoped `Tarn.Surface
  let env ← getEnv
  let mut handlers := #[]
  for (handler, sig) in Tarn.Prelude.routesFor env `@ENTRY@ do
    let .ok (id, _, _) := Tarn.ABI.route sig | throwError "invalid signature {sig}"
    let packed ← liftTermElabM <| Lean.Meta.forallTelescope (← getConstInfo handler).type fun xs _ =>
      xs.anyM fun x => do
        let t ← Lean.Meta.whnf (← Lean.Meta.inferType x)
        return (Tarn.ABI.packedParser? env t).isSome
    handlers := handlers.push (id, handler.toString, packed)
  IO.FS.writeFile "Inspect.routes" (toJson handlers).compress
  let mut maps : Std.HashMap String FileMap := {}
  let notes ← IO.mkRef #[]
  for n in ← liftCoreM <| Tarn.Read.reached `@ENTRY@ do
    let some (.defnInfo info) := env.find? n | continue
    if n != `@ENTRY@ then
      elabCommand (← `(#print $(mkIdent (`_root_ ++ n))))
    let some i := env.getModuleIdxFor? n | continue
    let some r ← findDeclarationRanges? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    let main := mod == `@MODULE@
    let path := "src/" ++ (if main then "Main" else mod.toString.replace "." "/") ++ ".lean"
    let mut start := r.range.pos
    if main then start := { start with line := start.line - @OFFSET@ }
    let map ← match maps[path]? with
      | some map => pure map
      | none => do
        let file := System.FilePath.mk ("../" ++ path)
        unless ← file.pathExists do continue
        pure (← IO.FS.readFile file).toFileMap
    maps := maps.insert path map
    -- Generated dispatcher declarations are outside the user's source.
    if start.line == 0 || start.line > map.positions.size then continue
    let ctx := Parser.mkInputContext map.source path (endPos_valid := Nat.le_refl _)
    let (syntaxTree, _, _) := Parser.parseCommand ctx {env, options := ← getOptions}
      {pos := map.ofPosition start} {}
    let used := info.value.getUsedConstants
    let word := info.type.getUsedConstants.contains ``Tarn.Surface.Word ||
      used.contains ``Tarn.Surface.Word || used.contains ``Tarn.Domain.word
    let wrapping (inst : String) := used.contains (`Tarn ++ ("w" ++ inst.toLower).toName) ||
      used.any fun c => match c with
        | .str ns id => [`Tarn.Word256, `Tarn.Address, `Tarn.Surface.Pure, `Tarn.Surface.Unchecked].contains ns &&
            (id.startsWith ("inst" ++ inst) || id.startsWith ("instH" ++ inst))
        | _ => false
    let rec visit (_stx : Syntax) (_checked _raw : Bool) : IO Unit := do
      let some pos := _stx.getPos? | return
      let note (kind op : String) (p : String.Pos.Raw) := do
        let at_ := map.toPosition p
        notes.modify (·.push s!"{path}:{at_.line}:{at_.column}  {kind} {op} in {n}\n")
      if _stx.getAtomVal == "unchecked" then note "unchecked" "do" pos
      if word && (_stx.getAtomVal == "Word" || _stx.getId == `Word || _stx.getId == `Tarn.Surface.Word) then
        note "wrapping" "Word" pos
      -- Still visit operands for unchecked reads inside a checked expression.
      let raw := _raw || _stx[0].getAtomVal == "unchecked"
      let view := used.contains `Tarn.Surface.StdDo.run
      let checked := _checked || _stx[0].getAtomVal == "checked!" ||
        ((view || used.contains `Tarn.Core.seq) && !raw && (_stx.isOfKind ``Parser.Term.doLetArrow ||
         _stx.isOfKind ``Parser.Term.doReassignArrow || _stx.isOfKind ``Parser.Term.nestedAction))
      if _stx.isOfKind `«term__[_]_!» || _stx.isOfKind ``Tarn.Prelude.arrayRead then
        if used.contains `GetElem?.getElem! || used.contains `Tarn.Surface.StdDo.uncheckedRead then
          note "unchecked" "getElem!" pos
      if raw && _stx.isOfKind `«term__[_]» && used.contains `Tarn.Surface.StdDo.uncheckedRead then
        note "unchecked" "getElem!" pos
      if (!view || raw) && _stx.isOfKind ``Tarn.Prelude.arrayWrite then note "unchecked" "set!" pos
      if let .str _ id := _stx.getId then
        if ["wadd","wsub","wmul","wdiv","wmod"].contains id && used.contains (`Tarn ++ id.toName) then
          note "wrapping" id pos
        if ["getElem!", "set!", "loadWord", "wordAt", "byteAt", "bytes32At", "readByte",
            "readBytes4", "readBytes18", "readScalar", "get", "getUnchecked"].contains id || id.startsWith "readU" then
          if used.any (fun c => c == .str c.getPrefix id &&
              ([`GetElem?.getElem!, `Array.set!, `Tarn.CallArray.getUnchecked,
                `Tarn.Prelude.ArraySlice.get, `Tarn.Prelude.PackedSlice.get].contains c ||
               (id != "get" && c.getRoot == `Tarn))) then
            note "unchecked" id pos
      if !checked && _stx.getNumArgs == 3 then
        let op := _stx[1].getAtomVal
        for (sym, inst) in [("+","Add"), ("-","Sub"), ("*","Mul"), ("/","Div"), ("%","Mod")] do
          if op != sym then continue
          -- Exclude ordinary Nat arithmetic and field operations.
          if wrapping inst then
            note "wrapping" op (_stx[1].getPos?.getD pos)
      for child in _stx.getArgs do visit child checked raw
    visit syntaxTree false false
  IO.FS.writeFile "Inspect.safety" (String.join (← notes.get).toList)
