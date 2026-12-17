import Adder.Swar
open Adder.Surface Adder.Swar
set_option adder.coreOnly true

open Adder.Prelude in
def binary : View (List Nat) :=
  Adder.Core.seq (m := View) View.context fun cd =>
  Adder.Core.seq (m := View) (Adder.Core.forLoop 4 (zeros 4) fun i out =>
    let word := xorLanes4 (argWord cd i) (argWord cd (4 + i))
    Adder.Core.ret (.cont (out.set! i word))) fun out =>
  Adder.Core.ret (returnWords! 4 out)
