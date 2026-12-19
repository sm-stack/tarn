/- Extend Tarn's graph exporter with ordered edges. Scalar expressions
   compile through ecomp and exportKernelNode, including Cnd.word and hash2. -/
import Tarn.TxProto.IR
import Tarn.Surface.Export

namespace Tarn.TxProto.IR

private structure Emission where
  lines : Array String := #[]
  last : Option Nat := none

private abbrev Emit := StateT Emission (Except String)

private def appendLine (line : String) : Emit Nat := do
  let i := (← get).lines.size
  modify fun g => { g with lines := g.lines.push line }
  return i

private def scalar (ctx : Trie Nat) (x : E) : Emit Nat := do
  let r := ecomp x ctx 0 (← get).lines.size
  unless r.ok do throw "unsupported scalar in ordered Ap"
  for n in r.nodes do discard <| appendLine (← liftM (exportKernelNode n))
  return r.at_

private def effect (op : String) (xs : List Nat) : Emit Nat := do
  let prev := (← get).last.map toString |>.getD "-"
  let i ← appendLine (String.intercalate " " (["effect", op, prev] ++ xs.map toString))
  modify fun g => {g with last := some i}
  return i

private def graph (ctx : Trie Nat) : Ap → Emit Nat
  | .word i (.of x) rest => do
    let j ← scalar ctx x
    graph (ctx.put (i+1) i j) rest
  | .word i (.effect op xs) rest => do
    let name := match op with
      | .caller => "Caller" | .address => "Address"
      | .sload => "SLoad" | .sstore => "SStore"
      | .tload => "TLoad" | .tstore => "TStore" | .log => "Log"
    let j ← effect name (← xs.mapM (scalar ctx))
    graph (ctx.put (i+1) i j) rest
  | .req rev c data [] rest => do
    let x ← scalar ctx (if rev then c.word else c.nword)
    discard <| effect (if data.isEmpty then "Check" else "Panic") [x]
    graph ctx rest
  | .join c a b [false] _ _ => do
    let x ← scalar ctx c.word
    let prev := (← get).last
    let yes ← graph ctx a
    modify fun g => { g with last := prev }
    let no ← graph ctx b
    appendLine (← liftM (exportKernelNode (.ite x yes no)))
  | .ret [.w x] => do effect "Finish" [← scalar ctx x]
  | _ => throw "unsupported ordered Ap operation"

-- Reuse the regular graph printer and wire format. Only the ordered
-- fragment opts in to this instance.
scoped instance : Exports Ap where
  graph body := do
    unless closed (plan body) do throw "unsupported ordered Ap entry"
    let (i, g) ← (IR.graph .nil body).run {}
    return ⟨P, [], g.lines.toList, [i], []⟩

end Tarn.TxProto.IR
