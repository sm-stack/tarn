/-
`MiMCSponge(uint256 xL_in, uint256 xR_in, uint256 k)` as the contract
circomlibjs's `mimcsponge_gencontract.js` writes computes it, for the seed
"mimcsponge" and 220 rounds: a Feistel network over the BN254 scalar field
whose round raises `xL + k + c` to the fifth power.

Written once from the generator, line by line. Not written: the entry's
test of the selector (INVALID where it is another).
-/
import Adder.Read
import Mimc.Consts

open Adder

namespace Mimc

/-- `t^5` as the generator multiplies (lines 44 to 49, 70 to 75): `t * t`,
    that by itself, that by `t`. -/
def fifth (t : Nat) : Nat :=
  let b := fmul t t
  let c := fmul b b
  fmul c t

/-- A round after the first (lines 58 to 78): `a = c + xL`, `t = a + k`,
    and the new pair is `xR + t^5` and `xL`. -/
def round (k : Nat) (s : Nat × Nat) (c : Nat) : Nat × Nat :=
  let (xL, xR) := s
  let a := fadd c xL
  let t := fadd a k
  (fadd xR (fifth t), xL)

/-- The first round adds no constant (lines 39 to 50): `t = k + xL`. After
    the last the pair is not exchanged: what the rounds leave second is
    returned first (lines 81 to 87). -/
def mimcSponge (xL xR k : Nat) : List Nat :=
  let t := fadd k xL
  let s := consts.foldl (round k) (fadd (fifth t) xR, xL)
  [s.2, s.1]

plain_kernel mimcSponge

end Mimc
