/- Build tool only. Decode all accounts in one process, before starting
   any sibling. No proof module imports the decoder or this program. -/
import Tarn.Tx.PageSegments

open Lean Tarn.Tx.PackedCall

-- Render just the closed constructor tree supplied by ToExpr. The expected
-- type determines each constructor and its implicit type argument.
private partial def literal (e : Expr) : Except String String := do
  if let some n := e.nat? then return toString n
  let .const name _ := e.getAppFn | throw "expected a page constructor"
  let params := if [`List, `Option, `Tarn.Trie].contains name.getPrefix then 1 else 0
  let args ← (e.getAppArgs.extract params e.getAppNumArgs).mapM literal
  let head := "." ++ name.getString!
  if args.isEmpty then return head
  return "(" ++ head ++ " " ++ String.intercalate " " args.toList ++ ")"

-- Same instruction budget as tx_page. Two adjacent intervals always
-- exceed the budget, so give each interval its own sibling.
private def endpoints (p : Plan) : Except String (Array Nat) := do
  let mut ends := #[0]
  let mut used := 0
  for i in [:p.count] do
    let some line := p.lines.get i | throw s!"missing page line {i}"
    let weight := match line.rule with
      | .plain ops => ops.length
      | .send | .rom .. => 256
      | .write .. | .copy .. => 16
      | .jump .. | .load => 12
      | _ => 4
    if used + weight > 256 then
      ends := ends.push i
      used := 0
    used := used + weight
  return ends.push p.count

def main : IO Unit := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile ".lake/pages.json")
  let (flat, pages) : String × Array (Nat × String × String) ← IO.ofExcept (fromJson? json)
  let code := Tarn.Kernel.OrderedText.fromHex flat
  for (header, hex, bounds) in pages do
    let p ← IO.ofExcept <| discoverPlan code (Tarn.Kernel.OrderedText.fromHex hex) header bounds
    let cuts ← IO.ofExcept <| endpoints p
    let term ← IO.ofExcept <| literal (toExpr p)
    IO.println ("Page plan " ++ (toJson (cuts, term)).compress)
