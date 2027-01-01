import Tarn.Tx.PageDiscovery

namespace Test.Tx.PageTable
open Tarn.Tx.PackedCall

-- The original copy checks the byte index and the 32-byte copy length.
-- The local offset points past the final RETURN and the data separator.
private def flat : List Nat :=
  [0x80,0x60,3,0x10,0x5f,0x57,0x81,0x60,32,0x18,0x5f,0x57,
   0x60,20,0x01,0x5f,0x39,0x5f,0x5f,0xf3,7,8,9,10]

private def accepted (off last : Nat) : Bool :=
  let dst := [0x61,0,off,0x01,0x5f,0x39,0x5f,0x5f,0xf3,0xfe,7,8,9,last]
  match discoverPlan flat dst 0 "0 20 0 2" with
  | .error _ => false
  | .ok plan =>
    let page : Page := ⟨flat,dst,0,32,plan,[],none⟩
    plan.member ⟨0,0,some 2⟩ && plan.range page.check 0 plan.count

#guard accepted 10 10
#guard !accepted 11 10
#guard !accepted 10 11

end Test.Tx.PageTable
