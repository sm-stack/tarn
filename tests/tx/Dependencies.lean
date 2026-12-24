import Statements
import Lean

-- Guard actual reuse. Merely importing a theorem would leave the claim
-- independent of the stock checker. Only traverse proof dependencies.
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := [`Verified.bytecode]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some (.thmInfo t) := env.find? n then
      pending := t.value.getUsedConstants.toList ++ pending
    -- Recursive theorems keep their induction step in a generated definition.
    if let some (.defnInfo d) := env.find? n then
      if n matches .str _ "_f" then pending := d.value.getUsedConstants.toList ++ pending
  for n in [`Verified.transferCheck, `Verified.balanceOfCheck, `Verified.checked,
      `Verified.upperCheck, `dispatch.stdCore, `Tarn.Tx.DAG.segmented,
      `Tarn.Tx.DAG.checkFrom_ok, `Tarn.Tx.DAG.lift_segment,
      `Tarn.Kernel.cstep_next, `Tarn.Tx.DAG.upper_ok, `Tarn.Tx.DAG.reverts_ok] do
    unless seen.contains n do throwError "missing {n} in the proof graph"
