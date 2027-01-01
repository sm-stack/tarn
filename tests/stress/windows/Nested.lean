import Tarn.Tx.Generate
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel
open Tarn.Tx.DAG.Returning
namespace Nested
def code : List Nat := [
  0x60,1,0x5f,0x81,0x60,5,0x1b,0x90,0x60,255,0x90,0x39,0x50,
  0x60,18,0x60,26,0x56,0x5b,0x60,24,0x60,26,0x56,0x5b,0,
  0x5b,0x60,32,0x60,34,0x56,0x5b,0x56,
  0x5b,0x60,7,0x5f,0x52,0x56]
def nodes : Nodes := [.num 1,.num 0,.num 0,.wvar 3,.num 5,.op .shl [4,3],.op .add [5,1],
    .num 32,.op .add [6,7],.op .lt [3,0],.op .iszero [9],.wvar 11,.num 7,.op .add [3,0]]
def zero : Head := ⟨3,2,9,13,0,[],[],false⟩
def entry : DAG.Entry := ⟨nodes,.built 0 1 (.loop zero 6 (.words 8) (.put 2 8 (.next [] []))
    (.poke 0 2 3 1 12 (.poke 0 2 3 1 12 (.done 6)))) {} .close (.finish [])⟩
def result := do
  let file ← LocalText.parse (include_str "Nested.local")
  LocalText.discoverLocal entry (arrayWords nodes) code file

-- Keep each owner's source order but split the root group in two.
private def interleaved : String :=
  let rows := (include_str "Nested.local").trimAscii.toString.splitOn "\n"
  match rows.reverse with
  | child :: parent :: rest => String.intercalate "\n" (parent :: child :: rest).reverse
  | _ => ""

#guard match LocalText.parse interleaved with
  | .error "out of order local owner" => true
  | _ => false
end Nested

open Nested
def main : IO Unit := do
  let (d,text) ← IO.ofExcept result
  IO.println "import Nested\nimport Tarn.Tx.Segments\nopen Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Nested"
  IO.println (render "Nested" code "" (arrayWords nodes) d (more := text) (data := some 0))
  IO.println "
-- The parent must return through the child's actual landing pad.
example : Procedure.ArrayCall.Local.childCheck localChild0
    (code.set 32 0) localRoute0 = false := by decide +kernel"
