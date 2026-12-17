import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder.Surface
set_option adder.coreOnly true

def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)

@[external]
def Balances.sum [CallCtx] (xs : CallArray U256) : View U256 :=
  Adder.Core.seq (m := View) (Adder.Core.forLoop xs.len ((0 : U256), xs.off) fun _ (acc, pos) =>
    let x : U256 := Adder.Word256.read Adder.currentCall pos
    Adder.Core.ret (.cont (acc + x, Adder.wadd pos 32))) fun result =>
  Adder.Core.ret result.1
