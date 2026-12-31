import Main
import Tarn.WitnessText

open Tarn.Kernel.Gen

#eval do
  for line in (← IO.FS.readFile "../.tarn/replay.txt").splitOn "\n" do
    let [name, input, want] := line.splitOn " " | throw (IO.userError "bad vector")
    let data := (fromHex input).toArray
    let cd : Tarn.Tx.TxCall := {
      caller := 1
      self := 2
      static := true
      blockCtx := ⟨0,0,1,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩
      data := fun i => data[i]?.getD 0
      size := data.size
      value := 0
      chain := { hash := Tarn.ABI.keccak256 }
    }
    match dispatch cd ⟨⟨fun _ => 0,fun _ => 0,0⟩,[]⟩ with
    | .pure [x] _ =>
      unless want != "revert" && x == (fromHex want).foldl (fun a b => a*256+b) 0 do
        throw (IO.userError s!"{name} unexpected return {x}")
    | .reverts _ => unless want == "revert" do throw (IO.userError s!"{name} reverted")
    | _ => throw (IO.userError "wrong output width")
    IO.println s!"{name} passed"
