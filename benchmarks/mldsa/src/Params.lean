import Adder.Swar
set_option adder.coreOnly true

/- FIPS 204, Table 1 and Algorithms 26–29. Byte offsets refer to the
   payload after the prepared key contract's leading STOP byte. -/
@[adder_pure] abbrev Q : Nat := Adder.Swar.MLDSA
@[adder_pure] abbrev N : Nat := 256
@[adder_pure] abbrev K : Nat := 4
@[adder_pure] abbrev L : Nat := 4
@[adder_pure] abbrev D : Nat := 13
@[adder_pure] abbrev ETA : Nat := 2
@[adder_pure] abbrev TAU : Nat := 39
@[adder_pure] abbrev BETA : Nat := TAU * ETA
@[adder_pure] abbrev GAMMA1 : Nat := 131072
@[adder_pure] abbrev GAMMA2 : Nat := 95232
@[adder_pure] abbrev OMEGA : Nat := 80
@[adder_pure] abbrev lambdaBits : Nat := 128
@[adder_pure] abbrev challengeBytes : Nat := lambdaBits / 4
@[adder_pure] abbrev zBits : Nat := 18
@[adder_pure] abbrev zBytes : Nat := N * zBits / 8
@[adder_pure] abbrev hintOffset : Nat := challengeBytes + L * zBytes
@[adder_pure] abbrev sigBytes : Nat := hintOffset + OMEGA + K
@[adder_pure] abbrev trBytes : Nat := 64
@[adder_pure] abbrev polyBytes : Nat := N * 4
@[adder_pure] abbrev rowBytes : Nat := L * polyBytes
@[adder_pure] abbrev matrixOffset : Nat := trBytes + K * polyBytes
@[adder_pure] abbrev keyBytes : Nat := matrixOffset + K * rowBytes
@[adder_pure] abbrev messageOffset : Nat := keyBytes + sigBytes

@[adder_pure] abbrev rate : Nat := 136
@[adder_pure] abbrev rateLanes : Nat := 17
@[adder_pure] abbrev stateLanes : Nat := 25
@[adder_pure] abbrev roundCount : Nat := 24
@[adder_pure] abbrev shakeDomain : Nat := 0x1f
@[adder_pure] abbrev endBit : Nat := 0x8000000000000000
@[adder_pure] abbrev laneMask : Nat := 0xffffffffffffffff
@[adder_pure] abbrev muLanes : Nat := 8
@[adder_pure] abbrev wBits : Nat := 6
@[adder_pure] abbrev rowLanes : Nat := N * wBits / 64
@[adder_pure] abbrev finalLanes : Nat := muLanes + K * rowLanes
@[adder_pure] abbrev finalBlocks : Nat := finalLanes / rateLanes + 1
@[adder_pure] abbrev squeezeLimit : Nat := 16777216
