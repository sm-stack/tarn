import Adder.Swar

/- FIPS 204, Table 1 and Algorithms 26–29. Byte offsets refer to the
   payload after the prepared key contract's leading STOP byte. -/
abbrev Q : Nat := Adder.Swar.MLDSA
abbrev N : Nat := 256
abbrev K : Nat := 4
abbrev L : Nat := 4
abbrev D : Nat := 13
abbrev ETA : Nat := 2
abbrev TAU : Nat := 39
abbrev BETA : Nat := TAU * ETA
abbrev GAMMA1 : Nat := 131072
abbrev GAMMA2 : Nat := 95232
abbrev OMEGA : Nat := 80
abbrev lambdaBits : Nat := 128
abbrev challengeBytes : Nat := lambdaBits / 4
abbrev zBits : Nat := 18
abbrev zBytes : Nat := N * zBits / 8
abbrev hintOffset : Nat := challengeBytes + L * zBytes
abbrev sigBytes : Nat := hintOffset + OMEGA + K
abbrev trBytes : Nat := 64
abbrev polyBytes : Nat := N * 4
abbrev rowBytes : Nat := L * polyBytes
abbrev matrixOffset : Nat := trBytes + K * polyBytes
abbrev keyBytes : Nat := matrixOffset + K * rowBytes
abbrev messageOffset : Nat := keyBytes + sigBytes

abbrev rate : Nat := 136
abbrev rateLanes : Nat := 17
abbrev stateLanes : Nat := 25
abbrev roundCount : Nat := 24
abbrev shakeDomain : Nat := 0x1f
abbrev endBit : Nat := 0x8000000000000000
abbrev laneMask : Nat := 0xffffffffffffffff
abbrev muLanes : Nat := 8
abbrev wBits : Nat := 6
abbrev rowLanes : Nat := N * wBits / 64
abbrev finalLanes : Nat := muLanes + K * rowLanes
abbrev finalBlocks : Nat := finalLanes / rateLanes + 1
abbrev squeezeLimit : Nat := 16777216
