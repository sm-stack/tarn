import Adder.Prelude

namespace Ziren

-- The fixed CompactShrink profile. All byte positions include the selector
-- and ABI head. The payload starts with a 38-byte ZKET header.
abbrev selector : Nat := 0x6b406341
abbrev packetBytes : Nat := 206726
abbrev callBytes : Nat := 206852
abbrev rawHeader : Nat := 0x5a4b45540100
abbrev profileId : Nat := 0x14d76f0a2259c36f3d728075766636989c4a2409390ae2c9e88120f7de0f4066
abbrev programRoot : Nat := 0x2fa594bbc7d900694aff89dd66c288c476a5ab78701899814e1e3f1d1a402c10
abbrev fieldCount : Nat := 20992
abbrev fieldsStart : Nat := 138
abbrev publicRoot : Nat := 1030
abbrev fractionsStart : Nat := 1062
abbrev layerStart : Nat := 8870
abbrev tracePoint : Nat := 33446
abbrev chipStart : Nat := 35478
abbrev combinedClaim : Nat := 44522
abbrev openingBase : Nat := 44538
abbrev firstReduction : Nat := 58986
abbrev reductionPoint : Nat := 60138
abbrev finalCoeffs : Nat := 80786
abbrev batchStart : Nat := 81574
abbrev secondClaim : Nat := 81690
abbrev tensorPoint : Nat := 81706
abbrev secondReduction : Nat := 82506
abbrev traceRoot : Nat := 206762
abbrev fixedRoot : Nat := 206794

-- Word counts of the arrays passed between verification stages.
abbrev layerWords : Nat := 821
abbrev busWords : Nat := 272
abbrev openingWords : Nat := 904
abbrev queryWords : Nat := 554

-- Keep the bound symbolic during kernel reduction. Masking with zero
-- preserves each of the small iteration counts used by this profile.
-- Satellite frames must use a local witness to remain calldata independent.
def localCount (n witness : Nat) : Nat :=
  Adder.wadd n (Adder.wand witness 0)

open Adder.Surface in
def fixedCount (n : Nat) : View Nat := do
  return localCount n (← View.calldataLength)

end Ziren
