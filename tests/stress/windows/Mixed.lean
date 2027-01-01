import Tarn.Tx.Generate
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel
open Tarn.Tx.DAG.Returning

-- The remote store from ArrayInterval in tests/tx/Remote.lean,
-- with the same local read on either side of the remote interval.
namespace Mixed
def nodes : Nodes := [.num 1,.num 96,.num 0,.wvar 3,.num 5,.op .shl [4,3],.op .add [5,1],
    .num 32,.op .add [6,7],.op .lt [3,0],.op .iszero [9],.wvar 11,.wvar 12,.op .add [3,0]]
def zero : Head := ⟨3,2,9,13,0,[],[],false⟩
def entry : DAG.Entry := ⟨nodes,.built 96 1 (.loop zero 6 (.words 8) (.put 2 8 (.next [] []))
    (.peek 0 2 3 1 11 (.poke 0 2 3 1 11 (.peek 0 2 3 1 12 (.done 6))))) {} .close (.finish [12])⟩
def code : List Nat :=
  Tarn.bytesOf 16 0x600160608160051b9062ffffff903950 ++ [
    0x60,21,0x60,73,0x56,0x5b,0x60,28,0x61,0,42,0x56,0x5b,
    0x60,34,0x60,73,0x56,0x5b,0x5f,0x52,0x60,32,0x5f,0xf3,0,
    0x5b,0x90,0x60,128,0x52,0x60,32,0x60,96,0x60,64,0x60,96,0x60,128,0x5f,0x19,0xfa,
    0x61,0,71,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xfd,0x5b,0x56,
    0x5b,0x60,96,0x51,0x90,0x56]
def result := do
  let file ← LocalText.parse (include_str "Mixed.local")
  let frame ← parseArray "array 3 1 1 96 1 11 frame 42 96 80 1 0 12 18 false 60205f6060376020356100125b90606052565b60206060f3"
  LocalText.discoverLocal entry (arrayWords nodes) code file [] [] [frame] [28]
end Mixed

open Mixed
def main : IO Unit := do
  let (d,text) ← IO.ofExcept result
  IO.println "import Mixed\nimport Tarn.Tx.Segments\nopen Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Mixed"
  IO.println (render "Mixed" code "" (arrayWords nodes) d (more := text) (data := some 0))
