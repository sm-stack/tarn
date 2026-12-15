import Adder.Prelude
open Adder.Surface

structure Account where
  who : Address
  amount : U256

@[external] def recipient (a : Address) := a
@[external] def owner (a : Account) := a.who
@[external] def addresses (xs : Array Address) := xs[0]?.getD 0
@[external] def flags (xs : Array Bool) := xs[0]?.getD false
