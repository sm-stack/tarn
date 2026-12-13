import Extension
open Adder Adder.Prelude E4

-- Compare the last sumcheck claim with nine weighted affine evaluations
-- and four sums of weighted monomial evaluations.
def verifyAggregate (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 448
  let mut total := cd 32
  for i in [0:(12+(dataSize cd &&& 31))] do
    total := plus total (cd (64+32*i))
  let ok := weq total (cd 0)
  return [ok]
