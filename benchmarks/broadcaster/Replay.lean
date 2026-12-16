import Statements
import Adder.Gen.Gen

open Adder.Kernel.Gen

#eval do
  for line in (← IO.FS.readFile "replay.txt").splitOn "\n" do
    let [name, input, want] := line.splitOn " " | throw (IO.userError "bad vector")
    let data := (fromHex input).toArray
    let cd : Adder.Call := {
      data := fun i => data[i]?.getD 0
      size := data.size
      value := 0
      chain := { hash := Adder.ABI.keccak256 }
    }
    match contract.entry cd with
    | .ok [x] =>
      unless want != "revert" && x == (fromHex want).foldl (fun a b => a*256+b) 0 do
        throw (IO.userError s!"{name} unexpected return {x}")
    | .error _ => unless want == "revert" do throw (IO.userError s!"{name} reverted")
    | _ => throw (IO.userError "wrong output width")
    IO.println s!"{name} passed"
