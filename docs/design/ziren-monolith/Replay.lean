import Export

-- Run from the staged .adder directory after building the project.
#eval do
  let data ← IO.FS.readBinFile "../raw.abi"
  let cd : Adder.Call := {
    data := fun i => (data[i]?.getD 0).toNat
    size := data.size
    value := 0
    chain := { hash := Adder.ABI.keccak256 }
  }
  match Adder.Outcome.of (verify cd) with
  | .returns [1] => IO.println "returns [1]"
  | _ => throw (IO.userError "the fixture did not verify")
