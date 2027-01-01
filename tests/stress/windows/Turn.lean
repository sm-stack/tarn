import Tarn.Tx.Generate
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel
open Tarn.Tx.DAG.Returning
namespace Turn
def code : List Nat := [
  0x60,1,0x60,32,0x81,0x60,5,0x1b,0x90,0x60,255,0x90,0x39,
  0x60,5,0x1b,0x60,32,0x01,0x5f,
  0x5b,0x60,2,0x81,0x10,0x60,35,0x57,0x80,0x5f,0x83,0x37,0x50,0x50,0,
  0x5b,0x60,41,0x60,59,0x56,0x5b,0x60,47,0x60,59,0x56,
  0x5b,0x80,0x5f,0x83,0x37,0x60,1,0x90,0x01,0x60,20,0x56,
  0x5b,0x60,7,0x60,32,0x52,0x56]
def nodes : Nodes := [.num 1,.num 32,.num 0,.wvar 3,.num 5,.op .shl [4,3],.op .add [5,1],
    .num 32,.op .add [6,7],.op .lt [3,0],.op .iszero [9],.num 2,.num 7,.op .add [3,0],
    .wvar 14,.op .add [14,0],.op .add [6,14],.op .lt [14,11]]
def zero : Head := ⟨3,2,9,13,0,[],[],false⟩
-- Copy i bytes into a temporary buffer after the calls and once more
-- on loop exit. Both copies need the bound on row 14 from the head.
def copyIndex (rest : Grow) : Grow :=
  .built 6 0 none (.raw 2 14 16 (.done 16)) {} .close rest
def entry : DAG.Entry := ⟨nodes,.built 32 1 (.loop zero 6 (.words 8) (.put 2 8 (.next [] []))
    (.loop ⟨14,2,17,15,11,[],[],false⟩ 6 (.bytes 0)
      (.poke 0 2 3 1 12 (.poke 0 2 3 1 12 (copyIndex (.next [] [])))) (copyIndex (.done 6)))) {} .close (.finish [])⟩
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
example : localPlan.check entry witness cuts (code.set 57 35) = false := by decide +kernel"
