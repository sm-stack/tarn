/- Execute the source on the same bytes as revm with a concrete chain
   hash. Exercise rejection exhaustion independently of Keccak. -/
import Statements
import Tarn.Tx.OrderedText

#eval do
  for (name, expected) in [("kat0",1), ("kat16",1),
      ("norm34034726",1), ("norm34034727",0)] do
    let data := (Tarn.Kernel.OrderedText.fromHex (← IO.FS.readFile ("../.tarn/" ++ name ++ ".hex"))).toArray
    let cd : Tarn.Call := {
      data := fun i => data[i]?.getD 0
      size := data.size
      value := 0
      chain := { hash := Tarn.ABI.keccak256 }
    }
    let .ok [actual] := verify cd | throw (IO.userError name)
    unless actual == expected do throw (IO.userError name)
    let exhausted := { cd with chain := { hash := fun _ => 2^256-1 } }
    let .error [] := verify exhausted | throw (IO.userError "sampler failed open")
    IO.println s!"{name} source replay passed"
