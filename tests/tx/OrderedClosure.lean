import Statements
import Lean

-- Inspect the imports and proof of a large sharded direct entry.
open Lean in
run_cmd do
  let env ← getEnv
  for name in env.header.moduleNames do
    if name.components.take 2 == [`Tarn,`Gen] then throwError "unexpected legacy module {name}"
  let mut seen : NameSet := {}
  let mut pending := [`Verified.bytecode]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some (.thmInfo t) := env.find? n then
      pending := t.value.getUsedConstants.toList ++ pending
    if let some (.defnInfo d) := env.find? n then
      if n matches .str _ "_f" then pending := d.value.getUsedConstants.toList ++ pending
  let space := if env.contains `Verified.Flat.bytecode then `Verified.Flat else `Verified
  if space == `Verified.Flat then
    for n in [`Tarn.Tx.PackedCall.root, `Tarn.Tx.PackedCall.Page.runs, `Verified.Flat.bytecode] do
      unless seen.contains n do throwError "missing {n} in the packed proof graph"
  for n in [space ++ `checked, space ++ `upperCheck, `dispatch.stdCore, `Tarn.Tx.DAG.segmented,
      `Tarn.Tx.DAG.checkFrom_ok, `Tarn.Tx.DAG.valid_of, `Tarn.Tx.DAG.block_of, `Tarn.Tx.DAG.Stretch.join] do
    unless seen.contains n do throwError "missing {n} in the proof graph"
  logInfo m!"ordered dependencies present, zero legacy modules in {env.header.moduleNames.size} imports"
#print axioms Verified.bytecode
