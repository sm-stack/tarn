import Tarn
import Tarn.Surface.Table
open Tarn Tarn.Tx Tarn.Surface

-- First half of the powers of the primitive 512th root 11^24 mod 12289.
table! twiddles : Array Nat :=
  (Array.range 256).map fun i => (11^24 % 12289)^i % 12289

def products (i x j y : U256) : Tx (List Nat) := do
  Core.req (decide (i.val < 256) && decide (j.val < 256)) []
  let a ← Core.tableGet twiddles i.val
  let b ← Core.tableGet twiddles j.val
  return [wmulmod x.val a 12289, wmulmod y.val b 12289]

contract Twiddle [products "products(uint256,uint256,uint256,uint256)(uint256,uint256)"]
