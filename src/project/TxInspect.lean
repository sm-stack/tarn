import Tarn.Tx.Dispatch
import @MODULE@

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let routes := Tarn.ABI.routes.getState env
  let mut selectors : Array (String × Nat) := #[]
  for (_, sig) in routes do
    let .ok (sel, _, _) := Tarn.ABI.route sig | throwError "invalid signature {sig}"
    selectors := selectors.push (sig, sel)
  -- Read the selector from each table literal, independently of route inference.
  let target := "@ENTRY@".toName
  let mut registered := false
  for (entry, handlers) in Tarn.Tx.External.tables.getState env do
    if entry == target then
      if handlers.isEmpty then throwError "empty tx_dispatch table for {entry}"
      registered := true
    let some (.defnInfo d) := env.find? (entry ++ `methods) | throwError "missing table {entry}"
    let mut ms := d.value
    for handler in handlers do
      let some (_, sig) := routes.find? (·.1 == handler) | throwError "missing route {handler}"
      unless ms.isAppOfArity ``List.cons 3 do throwError "missing method {handler}"
      let m := ms.getArg! 1
      unless m.isAppOfArity ``Tarn.Tx.External.method 4 do throwError "invalid method {handler}"
      let sel := m.getArg! 0
      unless sel.isAppOfArity ``OfNat.ofNat 3 do throwError "invalid selector {handler}"
      let some n ← liftTermElabM (Meta.getNatValue? (sel.getArg! 1))
        | throwError "nonliteral selector {handler}"
      unless selectors.contains (sig,n) do selectors := selectors.push (sig,n)
      ms := ms.appArg!
    unless ms.isAppOf ``List.nil do throwError "extra method in {entry}"
  let mut rows : Array (String × String) := #[]
  for (signature, name) in Tarn.Tx.events.getState env do
    let some (.defnInfo d) := env.find? name | throwError "unknown event topic {name}"
    let some n ← liftTermElabM (Meta.getNatValue? d.value) | throwError "invalid event topic {name}"
    let hex := (String.ofList (Nat.toDigits 16 n)).toLower
    rows := rows.push (signature, String.ofList (List.replicate (64 - hex.length) '0') ++ hex)
  -- Raw entries can wrap other definitions. Follow the compiled constants,
  -- including aliases, so raw_entry cannot opt an ABI interpreter out.
  let mut pending := if registered || "@ENTRY@".isEmpty then [] else [target]
  let mut seen : NameSet := {}
  let mut usesABI := false
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if n == ``Tarn.Tx.External.dispatch || n == ``Tarn.ABI.dispatch then
      usesABI := true
      break
    if let some (.defnInfo d) := env.find? n then
      pending := d.value.getUsedConstants.toList ++ pending
  let report := Json.mkObj [("selectors", toJson selectors), ("events", toJson rows),
    ("registered", toJson registered), ("uses_abi", toJson usesABI)]
  IO.println s!"Tx ABI {report.compress}"
