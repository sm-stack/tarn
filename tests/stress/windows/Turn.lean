import Tarn.Tx.Generate
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel
open Tarn.Tx.DAG.Returning
namespace Turn
def code : List Nat := [
  0x60,1,0x5f,0x81,0x60,5,0x1b,0x90,0x60,255,0x90,0x39,0x50,0x5f,
  0x5b,0x60,1,0x81,0x10,0x60,24,0x57,0x50,0,
  0x5b,0x60,30,0x60,44,0x56,0x5b,0x60,36,0x60,44,0x56,
  0x5b,0x60,1,0x90,0x01,0x60,14,0x56,
  0x5b,0x60,7,0x5f,0x52,0x56]
def nodes : Nodes := [.num 1,.num 0,.num 0,.wvar 3,.num 5,.op .shl [4,3],.op .add [5,1],
    .num 32,.op .add [6,7],.op .lt [3,0],.op .iszero [9],.wvar 11,.num 7,.op .add [3,0],
    .wvar 14,.op .add [14,0],.op .lt [14,0]]
def zero : Head := ⟨3,2,9,13,0,[],[],false⟩
def entry : DAG.Entry := ⟨nodes,.built 0 1 (.loop zero 6 (.words 8) (.put 2 8 (.next [] []))
    (.loop ⟨14,2,16,15,0,[],[],false⟩ 6 (.bytes 0)
      (.poke 0 2 3 1 12 (.poke 0 2 3 1 12 (.next [] []))) (.done 6))) {} .close (.finish [])⟩
def result := do
  let file ← LocalText.parse (include_str "Turn.local")
  LocalText.discoverLocal entry (arrayWords nodes) code file

-- A child inside a second allocation cannot inherit the outer cursor.
-- Leave the entire allocation inline instead of crossing that boundary.
private def nested : DAG.Entry :=
  match entry.body with
  | .built base start (.loop h top pace body inner) xs o p =>
    ⟨nodes,.built base start (.loop h top pace body (.built top 0 none inner {} .close (.done top))) xs o p⟩
  | _ => entry

#guard match LocalText.parse (include_str "Turn.local") >>= fun file =>
    LocalText.discoverLocal nested (arrayWords nodes) code file with
  | .error "missing fixed turn 14" => true
  | _ => false
end Turn

open Turn
def main : IO Unit := do
  let (d,text) ← IO.ofExcept result
  IO.println "import Turn\nimport Tarn.Tx.Segments\nopen Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Turn"
  IO.println (render "Turn" code "" (arrayWords nodes) d (more := text) (data := some 0))
  IO.println "
-- A turn must jump to its own head after the second call.
example : localPlan.check entry witness cuts (code.set 42 24) = false := by decide +kernel"
