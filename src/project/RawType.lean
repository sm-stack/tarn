  -- How many bytes the type of an entry says it returns. The type is reduced
  -- as `signature` reduces it, a step at a time, and `RawReturn n` is read
  -- before it unfolds to the list that it is: so an alias says the same.
  let rawReturn? := fun (entry : Lean.Name) => show Lean.MetaM (Option Nat) from do
    let mut type := (← Lean.getConstInfo entry).type
    repeat
      type ← Lean.Meta.whnfCore type
      if type.isForall then type := (← Lean.Meta.forallMetaTelescope type).2.2
      else if type.isAppOfArity `Except 2 then type := type.appArg!
      else if type.isAppOfArity `Tarn.Surface.RawReturn 1 then
        let n ← Lean.Meta.whnf type.appArg!
        let some n := n.rawNatLit? <|> n.nat? | throwError "{entry}: RawReturn takes a literal number of bytes"
        return some n
      else match ← Lean.Meta.unfoldDefinition? type with
        | some next => type := next
        | none => break
    return none
