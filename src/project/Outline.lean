-- This command runs only in the alternative project export. Keep the
-- original definitions intact and let the reader certify the new frames.
open Lean Elab Command Meta in
run_cmd do
  for item in (@PLAN@ : String).splitOn "," do
    let name := (item.drop 1).toString.toName
    let some (.defnInfo info) := (← getEnv).find? name | continue
    if ((← getEnv).getModuleIdxFor? name).isSome then continue
    let scalar ← liftTermElabM <| forallTelescope info.type fun xs result => do
      unless 1 ≤ xs.size && xs.size ≤ 4 && (← whnf result).isConstOf ``Nat do return false
      xs.allM fun x => do return (← whnf (← inferType x)).isConstOf ``Nat
    if scalar then
      elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ name))))
