/- Module layout for large scalar proofs. Keep each private trie forest
   with its root. A wave of independent proofs has one common parent,
   so the driver's ordinary sibling limit applies at every level. -/
import Adder.Gen.Gen
import Adder.Proof.GraphSplit

namespace Adder.Kernel.Gen

private inductive Stage where
  | data | check | transport | dependent
  deriving BEq, Inhabited

private def stageOf (decl : String) : Stage :=
  let cmd := if decl.startsWith "/--" then (decl.splitOn "-/\n").getLast?.getD decl else decl
  if ["noncomputable def ", "private noncomputable def ", "@[irreducible] noncomputable def ",
      "abbrev ", "noncomputable abbrev ", "instance "].any (fun (s : String) => cmd.startsWith s) then .data
  else if cmd.startsWith "kernel_rfl srcAt" || cmd.startsWith "theorem " &&
      (cmd.endsWith ":= by decide +kernel" || cmd.endsWith ":= by\n  decide +kernel" ||
       cmd.endsWith ":= ⟨by decide +kernel, by decide⟩" ||
       cmd.contains "graphSplit " && !cmd.contains "table_ok" || cmd.contains ":=\n  covered_of ") then .check
  else if cmd.startsWith "theorem transport" && !(cmd.drop "theorem transport".length).toString.contains "transport" &&
      !cmd.contains "combine_" then .transport
  else .dependent

-- Only closed decisions move before their peers. A transport may
-- depend on earlier functions, so only adjacent leaves are siblings.
private def stages (body : String) : Array (Stage × Array String) := Id.run do
  let mut data := #[]
  let mut checks := #[]
  let mut groups := #[]
  let mut group := #[]
  let mut prev := Stage.dependent
  for decl in body.splitOn "\n\n" do
    match stageOf decl with
    | .data => data := data.push decl
    | .check => checks := checks.push decl
    | stage =>
      if stage != prev && !group.isEmpty then
        groups := groups.push (prev, group)
        group := #[]
      group := group.push decl
      prev := stage
  return #[(.data, data), (.check, checks)] ++ groups.push (prev, group)

private def chunks (stage : Stage) (decls : Array String) (limit : Nat) : Array String := Id.run do
  let budget := match stage with
    | .data => 262144
    | .check => min limit 32768
    | .transport => 16384
    | .dependent => 65536
  let mut parts := #[]
  let mut current := ""
  let mut heavy := 0
  for decl in decls do
    -- One source conversion or graph check can cost more than hundreds
    -- of small segment decisions. Give each its own allocation arena.
    let cost := if decl.startsWith "kernel_rfl " || decl.contains "graphSplit " ||
        decl.contains ":= ⟨by decide +kernel, by decide⟩" then 8
      else if decl.startsWith "theorem rwPart" then 1
      else if decl.contains "pieceOk " then 4
      else if decl.contains "covered_of " then 2 else 0
    if !current.isEmpty && (stage != .data || current.utf8ByteSize ≥ 8192) &&
        (current.utf8ByteSize + decl.utf8ByteSize > budget || heavy + cost > 8)
        && (stage != .dependent || decl.startsWith "theorem " || decl.startsWith "/--") then
      parts := parts.push current
      current := ""
      heavy := 0
    current := current ++ decl ++ "\n\n"
    heavy := heavy + cost
  return if current.isEmpty then parts else parts.push current

def writeTreeModules (ns text : String) (limit : Nat) : IO Unit := do
  let marker := "noncomputable section\n\n"
  let [intro, body] := text.splitOn marker | throw (IO.userError "unexpected generated header")
  let options := "set_option Elab.async false\nset_option maxRecDepth 32768\nset_option maxHeartbeats 32000000\n\n" ++
    "attribute [local irreducible] Adder.Kernel.evalFrom Adder.Kernel.eval Adder.Kernel.den Adder.Kernel.aden\n\n"
  let project := ["Export", "Planned", "Refined"].find? fun m => intro.contains s!"import {m}\n"
  let intro := match project with
    | some m => intro.replace s!"import {m}\n" "import Adder.Surface.PreludeSpans\nimport Adder.Surface.Export\n"
    | none => intro
  let groups := stages body
  let mut modules := #[]
  let mut parents := []
  for (stage, decls) in groups, j in [:groups.size] do
    let parts := chunks stage decls limit
    let mut leaves := #[]
    for chunk in parts, i in [:parts.size] do
      let last := j+1 == groups.size && i+1 == parts.size
      let name := if last then ns else s!"{ns}Part{modules.size}"
      let start := if parents.isEmpty then intro ++ marker else header ⟨"", parents, ns⟩ []
      let trailer := if last then "" else s!"end\nend {ns}\n"
      let path := name ++ ".lean"
      let sourceImport := match project with
        | some m => if chunk.contains ".kernel" || last then s!"import {m}\n" else ""
        | none => ""
      let graphImport := if chunk.contains "graphSplit " then "import Adder.Proof.GraphSplit\n" else ""
      let source := graphImport ++ sourceImport ++ start ++ options ++ chunk ++ trailer
      let old ← if ← System.FilePath.pathExists path then IO.FS.readFile path else pure ""
      unless old == source do
        IO.FS.writeFile path source
      modules := modules.push name
      if stage == .check || stage == .transport then leaves := leaves.push name else parents := [name]
    unless leaves.isEmpty do parents := leaves.toList
  IO.FS.writeFile (ns ++ ".modules") (String.join (modules.toList.map (· ++ "\n")))

end Adder.Kernel.Gen
