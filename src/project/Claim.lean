  let f ← liftTermElabM <| sourceEntry @SOURCE@
  let (call, n, kind) ← liftTermElabM <| signature f
  let args := (if call then " cd" else "") ++
    String.join ((List.range n).map fun i => s!" (cd {Nat.add 4 (Nat.mul i 32)})")
  let value := "_root_." ++ f.toString ++ args
  let claim := match kind with
    | .number => s!"Returns [{value}]"
    | .list => s!"Returns ({value})"
    | .outcome => s!"Runs ({value})"
    | .may => s!"Runs (_root_.Adder.Outcome.of ({value}))"
  let env ← getEnv
  let claim := if Adder.Prelude.pairedReturn env then
    s!"Pair (_root_.{f}.response cd)"
  else if (Adder.Prelude.returnSlots env).isSome then
    s!"Dynamic (_root_.{f}.response cd)" else claim
  IO.FS.writeFile "@MODULE@.spec" claim
