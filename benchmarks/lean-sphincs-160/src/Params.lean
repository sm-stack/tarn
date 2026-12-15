import Adder.Prelude

namespace S160

abbrev n := 20
abbrev trees := 17
abbrev height := 10
abbrev chains := 40
abbrev target := 375
abbrev opening := (height + 1) * n
abbrev wotsBytes := 4 + chains * n
abbrev firstWots := n + trees * opening
abbrev secondWots := firstWots + wotsBytes + 5 * n
abbrev thirdWots := secondWots + wotsBytes + 5 * n
abbrev sigBytes := thirdWots + wotsBytes + 20 * n
abbrev selector := 0xf2fd7e98

-- 00 12 followed by the 18 ASCII bytes of leanSPHINCS:160-v1.
abbrev frame : Nat := 0x00126c65616e535048494e43533a3136302d7631000000000000000000000000
abbrev nibbleMask := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev byteMask := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
abbrev laneSum := 0x0001000100010001000100010001000100010001

structure Key where
  seed : Nat
  root : Nat

structure Message where
  head : Nat
  tail : Nat

-- The first 14 bytes of ADRSc precede two node-specific 32-bit fields.
structure Address where
  seed : Nat
  base : Nat

end S160
