import Spec
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  -- Check the production dependency graph as well as the theorem type.
  for n in env.header.moduleNames do
    if n == `Tarn.Tx.Build || (`Test.Tx).isPrefixOf n then
      throwError "fixture import in the ERC-20 proof: {n}"
  let some (.thmInfo proof) := env.find? `Verified.bytecode | throwError "missing runtime proof"
  let used := proof.value.getUsedConstants
  for n in [`dispatch.stdCore, `Tarn.Tx.DAG.segmented, `Verified.upperCheck, `Verified.checked, `Verified.blocksFollow]
    do unless used.contains n do throwError "runtime proof skipped {n}"
  let some (.thmInfo proof) := env.find? `Verified.checked | throwError "missing the check of the blocks"
  let used := proof.value.getUsedConstants
  for n in [`Verified.program.at0Check, `Verified.initTokenCheck, `Verified.totalSupplyCheck, `Verified.balanceOfCheck,
      `Verified.allowanceCheck, `Verified.transferCheck, `Verified.approveCheck,
      `Verified.transferFromCheck, `Verified.infiniteCheck, `Verified.finiteCheck,
      `Verified.nameCheck, `Verified.symbolCheck, `Verified.decimalsCheck] do
    unless used.contains n do throwError "the check of the blocks skipped {n}"
  let some (.thmInfo proof) := env.find? `Created.bytecode | throwError "missing creation proof"
  let used := proof.value.getUsedConstants
  for n in [`create.stdCore, `Tarn.Tx.Constructor.deploys, `Created.upperCheck, `Created.checked] do
    unless used.contains n do throwError "creation proof skipped {n}"
  let mut checked : Nat := 0
  for (n, c) in env.constants do
    if let .thmInfo _ := c then
      let short := (privateToUserName? n).getD n
      if [`Tarn.Tx, `Verified, `Created, `TokenSpec, `dispatch.stdCore, `create, `transfer.stdCore,
          `layoutLocked].any (·.isPrefixOf short) then
        let deps ← collectAxioms n
        if deps.any (fun dep => dep != `propext && dep != `Quot.sound) then
          throwError "unexpected dependency on {short} {deps}"
        checked := checked + 1
  logInfo m!"Audited {checked} theorem declarations including generated declarations"
