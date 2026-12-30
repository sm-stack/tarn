-- @RAW_TYPE@
  let raw ← liftTermElabM <| rawReturn? @SOURCE@
  let f ← liftTermElabM <| sourceEntry @SOURCE@
  let (call, n, kind) ← liftTermElabM <| signature f
  let args := (if call then " cd" else "") ++
    String.join ((List.range n).map fun i => s!" (cd {Nat.add 4 (Nat.mul i 32)})")
  let value := "_root_." ++ f.toString ++ args
  let claim := match kind with
    | .number => s!"Returns [{value}]"
    | .list => s!"Returns ({value})"
    | .outcome => s!"Runs ({value})"
    | .may => s!"Runs (_root_.Tarn.Outcome.of ({value}))"
  let env ← getEnv
  let routes := Tarn.Prelude.routesFor env f
  let claim := if Tarn.Prelude.pairedReturn routes then
    s!"Pair (_root_.{f}.response cd)"
  else if (Tarn.Prelude.returnSlots routes).isSome then
    s!"Dynamic (_root_.{f}.response cd)"
  else match raw, kind with
    | some n, .list => s!"Raw {n} (_root_.Tarn.Outcome.returns ({value}))"
    | some n, .may => s!"Raw {n} (_root_.Tarn.Outcome.of ({value}))"
    | _, _ => claim
  let table := f ++ `methods
  let fixed := (env.find? f).any fun info => info.value?.any fun v =>
    v.getUsedConstants.contains `Tarn.ABI.dispatch && v.getUsedConstants.contains table
  IO.FS.writeFile "@MODULE@.spec" (if fixed then "Dispatch " ++ claim else claim)
