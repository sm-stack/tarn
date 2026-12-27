import Tarn.Prelude
open Tarn Tarn.Surface
open scoped Tarn.Surface.WordOps

/- Two methods that have nothing in common but the contract. One array in `pick`
   makes the whole a kernel that keeps arrays, whose equal words are one node.
   `weigh` reads each argument twice, and with all twenty on the stack from the
   first call to the second it cost 1,389 gas in place of 1,103. -/

@[internal] def total (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : Nat) : Nat :=
  a0 + 3 * (a1 + 3 * (a2 + 3 * (a3 + 3 * (a4 + 3 * (a5 + 3 * (a6 + 3 * (a7 + 3 * (a8 + 3 * (a9 + 3 * (a10 + 3 * (a11 + 3 * (a12 + 3 * (a13 + 3 * (a14 + 3 * (a15 + 3 * (a16 + 3 * (a17 + 3 * (a18 + 3 * (a19)))))))))))))))))))

@[external "weigh(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)(uint256)"]
def weigh (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : Nat) : Nat :=
  total a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 ^^^ total a19 a18 a17 a16 a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0

@[external "pick(uint256,uint256)(uint256)"]
def pick (x i : Nat) : Pure Nat := tarn_do
  let mut a := Array.replicate 4 (0 : Nat)
  for j in [0:4] do
    a[j] := x ^^^ j
  let v ← a[i &&& 3]
  return v
