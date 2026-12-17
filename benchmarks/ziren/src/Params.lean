import Adder.Prelude
set_option adder.coreOnly true
open Adder.Surface

namespace Ziren

-- The fixed CompactShrink profile. All byte positions include the selector
-- and ABI head. The payload starts with a 38-byte ZKET header.
@[adder_pure] abbrev selector : Nat := 0x6b406341
@[adder_pure] abbrev packetBytes : Nat := 206726
@[adder_pure] abbrev callBytes : Nat := 206852
@[adder_pure] abbrev rawHeader : Nat := 0x5a4b45540100
@[adder_pure] abbrev profileId : Nat := 0x14d76f0a2259c36f3d728075766636989c4a2409390ae2c9e88120f7de0f4066
@[adder_pure] abbrev programRoot : Nat := 0x2fa594bbc7d900694aff89dd66c288c476a5ab78701899814e1e3f1d1a402c10
@[adder_pure] abbrev fieldCount : Nat := 20992
@[adder_pure] abbrev fieldsStart : Nat := 138
@[adder_pure] abbrev publicRoot : Nat := 1030
@[adder_pure] abbrev fractionsStart : Nat := 1062
@[adder_pure] abbrev layerStart : Nat := 8870
@[adder_pure] abbrev tracePoint : Nat := 33446
@[adder_pure] abbrev chipStart : Nat := 35478
@[adder_pure] abbrev combinedClaim : Nat := 44522
@[adder_pure] abbrev openingBase : Nat := 44538
@[adder_pure] abbrev firstReduction : Nat := 58986
@[adder_pure] abbrev reductionPoint : Nat := 60138
@[adder_pure] abbrev finalCoeffs : Nat := 80786
@[adder_pure] abbrev batchStart : Nat := 81574
@[adder_pure] abbrev secondClaim : Nat := 81690
@[adder_pure] abbrev tensorPoint : Nat := 81706
@[adder_pure] abbrev secondReduction : Nat := 82506
@[adder_pure] abbrev traceRoot : Nat := 206762
@[adder_pure] abbrev fixedRoot : Nat := 206794

-- The layer result overwrites the input header after the final reduction.
buffer! Layer [
  numer : 1, denom : 1, line : 1, digest : 1, left : 1, coords : 7
]
buffer! Outcome [
  valid : 1, numer : 1, denom : 1, line : 1, digest : 1, left : 1
]

-- The line separates the two groups of interaction weights. Once the
-- interactions have been scattered, the endpoint bases reuse their space.
buffer! Bus [
  root : 1, first : 3, line : 1, second : 4, claims : 2, complement : 1,
  trace : 21, enabled : 7 @ 150, interactions : 108 @ 160,
  traceOK : 1, reserved : 3
]
buffer! Endpoint [
  firstValue : 1 @ 1, common : 1 @ 45, secondValue : 1 @ 48,
  pointA : 3 @ 150, pointB : 3, basisA : 8 @ 160, basisB : 8
]

-- The opening vector survives both passes. Each pass uses its own header
-- and returns its answers in the first words of the array.
buffer! Openings [
  target : 1, trace : 21 @ 840, publicValues : 8, alpha : 1, beta : 1,
  gamma : 1, line : 1, reserved : 31
]
buffer! Tensor [
  total : 1, walked : 1, point : 51 @ 840, challenge : 10
]

-- The last challenge becomes the dot product. The four join tables are
-- filled as one contiguous range, then indexed separately by monomials.
buffer! Scratch [
  challenge : 10, weights : 568, joins : 448 @ 590,
  pointA : 5 @ 1040, pointB : 5, basisA : 32, basisB : 32,
  point : 51, reserved : 1
]
buffer! Joined [
  total : 1 @ 9, first : 56 @ 590, second : 176, third : 136, fourth : 80
]

-- Each nonterminal query set has q bases, two OOD values and q powers.
-- Expand the basis in place, then reuse the matrices for transcript state
-- and the four monomial sums once their rows have been consumed.
buffer! Query [
  fold : 16, initial : 21, ood : 168 @ 40, round0 : 92 @ 210, round1 : 60,
  round2 : 44, round3 : 36, terminal : 14, matrix : 64, result : 1,
  claim : 1, coeff : 32
]
buffer! QueryResult [
  sums : 4 @ 456, digest : 1 @ 515, left : 1, valid : 1
]

end Ziren
