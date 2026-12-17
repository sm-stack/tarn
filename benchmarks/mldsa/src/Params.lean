import Adder.Swar

/- FIPS 204, Table 1 and Algorithms 26–29. Byte offsets refer to the
   payload after the prepared key contract's leading STOP byte. -/
@[pure] abbrev Q : Nat := Adder.Swar.MLDSA
@[pure] abbrev N : Nat := 256
@[pure] abbrev K : Nat := 4
@[pure] abbrev L : Nat := 4
@[pure] abbrev D : Nat := 13
@[pure] abbrev ETA : Nat := 2
@[pure] abbrev TAU : Nat := 39
@[pure] abbrev BETA : Nat := TAU * ETA
@[pure] abbrev GAMMA1 : Nat := 131072
@[pure] abbrev GAMMA2 : Nat := 95232
@[pure] abbrev OMEGA : Nat := 80
@[pure] abbrev lambdaBits : Nat := 128
@[pure] abbrev challengeBytes : Nat := lambdaBits / 4
@[pure] abbrev zBits : Nat := 18
@[pure] abbrev zBytes : Nat := N * zBits / 8
@[pure] abbrev hintOffset : Nat := challengeBytes + L * zBytes
@[pure] abbrev sigBytes : Nat := hintOffset + OMEGA + K
@[pure] abbrev trBytes : Nat := 64
@[pure] abbrev polyBytes : Nat := N * 4
@[pure] abbrev rowBytes : Nat := L * polyBytes
@[pure] abbrev matrixOffset : Nat := trBytes + K * polyBytes
@[pure] abbrev keyBytes : Nat := matrixOffset + K * rowBytes
@[pure] abbrev messageOffset : Nat := keyBytes + sigBytes

@[pure] abbrev rate : Nat := 136
@[pure] abbrev rateLanes : Nat := 17
@[pure] abbrev stateLanes : Nat := 25
@[pure] abbrev roundCount : Nat := 24
@[pure] abbrev shakeDomain : Nat := 0x1f
@[pure] abbrev endBit : Nat := 0x8000000000000000
@[pure] abbrev laneMask : Nat := 0xffffffffffffffff
@[pure] abbrev muLanes : Nat := 8
@[pure] abbrev wBits : Nat := 6
@[pure] abbrev rowLanes : Nat := N * wBits / 64
@[pure] abbrev finalLanes : Nat := muLanes + K * rowLanes
@[pure] abbrev finalBlocks : Nat := finalLanes / rateLanes + 1
@[pure] abbrev squeezeLimit : Nat := 16777216
