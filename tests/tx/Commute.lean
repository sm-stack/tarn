import Tarn.Tx.TidyProof
open Tarn Tarn.Tx.DAG
namespace CommutedInputs
private def accepts (op : Op) (xs ys : List Nat) :=
  let graph (args : List Nat) := bare [.wvar 0,.wvar 1,.wvar 2,.op op args]
  let m : Match := ⟨graph xs,graph ys,index [0,1,2],.nil⟩
  m.pair {done := 7} 3 3
example : accepts .mul [0,1] [1,0] = true := by decide +kernel
example : accepts .mulmod [0,1,2] [1,0,2] = true := by decide +kernel
example : accepts .mulmod [0,1,2] [2,1,0] = false := by decide +kernel
example : accepts .sub [0,1] [1,0] = false := by decide +kernel
example : accepts .mul [0,1,2] [1,0,2] = false := by decide +kernel
end CommutedInputs
