import Tarn.Tx.Generate
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel
open Tarn.Tx.DAG.Returning
namespace Scalar
def code : List Nat := [
  0x60,1,0x5f,0x81,0x60,5,0x1b,0x90,0x60,255,0x90,0x39,
  0x60,17,0x60,19,0x56,0x5b,0,
  0x5b,0x5f,0x51,0x90,0x5f,0x51,0x90,0x56]
def nodes : Nodes := [.num 1,.num 0,.num 0,.wvar 3,.num 5,.op .shl [4,3],.op .add [5,1],
    .num 32,.op .add [6,7],.op .lt [3,0],.op .iszero [9],.wvar 11,.num 7,.op .add [3,0],.wvar 14,.wvar 15]
def zero : Head := ⟨3,2,9,13,0,[],[],false⟩
def entry : DAG.Entry := ⟨nodes,.built 0 1 (.loop zero 6 (.words 8) (.put 2 8 (.next [] []))
    (.peek 0 2 3 1 14 (.peek 0 2 3 1 15 (.done 6)))) {} .close (.finish [])⟩
def result := do
  let file ← LocalText.parse (include_str "Scalar.local")
  LocalText.discoverLocal entry (arrayWords nodes) code file

-- The result list names caller rows, even when they are not operands.
#guard match LocalText.parse ((include_str "Scalar.local").replace "2,14,15" "2,14") with
  | .error "local result missing from used" => true
  | _ => false
end Scalar

open Scalar
def main : IO Unit := do
  let (d,text) ← IO.ofExcept result
  IO.println "import Scalar\nimport Tarn.Tx.Segments\nopen Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Scalar"
  IO.println (render "Scalar" code "" (arrayWords nodes) d (more := text) (data := some 0))
  IO.println "
def wrongArity : Procedure.ArrayCall.Local.Plan :=
  {localPlan with route := match localPlan.route with
    | .call skip steps r rest => .call skip steps {r with results := [15]} rest
    | other => other}
example : wrongArity.check entry witness cuts code = false := by decide +kernel

-- Bypassing the parser must not allow an unprojected result either.
def missingResult : Procedure.ArrayCall.Local.Plan :=
  {localPlan with route := match localPlan.route with
    | .call skip steps r rest => .call skip steps {r with used := [2,14]} rest
    | other => other}
example : missingResult.check entry witness cuts code = false := by decide +kernel"
