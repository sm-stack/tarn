/- Compute seven powers of the selected WHIR domain generator.
   A table word holds g^(j * 8^i) for j = 0,...,7 in 32-bit lanes,
   where g = 3^((p-1)/2^24) and p = 0x7f000001. -/
import Adder.Prelude
open Adder Adder.Prelude
set_option maxHeartbeats 650000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 15

def digit (table index : Word) := (table >>> (32 * (index &&& 7))) &&& 0xffffffff

@[plain_fn] def power (index shift : Word) :=
  let x := index <<< shift
  let a0 := digit 0x74a13cda79f9d01d1ca9a3b2205d63c32d5059a668e7dd496ac49f8800000001 (x >>> 0)
  let a1 := digit 0x4fe176213440651f1e3f974a143ef899534ef3a9514ddcad484ef19b00000001 (x >>> 3)
  let a2 := digit 0x71352c4c57421f5d65d3aa2e6e2f4d7a58ff6e90163bd4996c4a8a4500000001 (x >>> 6)
  let a3 := digit 0x5f9907a9300ba3ce7e3a7e88303964b24625f2a23e687d4d45a60e6100000001 (x >>> 9)
  let a4 := digit 0x4451b86f75227a33100753d7334d48c7437ce0a47744959c768fc6fa00000001 (x >>> 12)
  let a5 := digit 0x69af7ef4654a8bad48d2e00729b75a803546ad0e17668b8a27ad539b00000001 (x >>> 15)
  let a6 := digit 0x6931c06d5af0e6ec4154af7e08dbd69c64a0e0870a28f0315c4a5b9900000001 (x >>> 18)
  let a7 := digit 0x67b1c9b100feffff16cd01b77f000000174e36507e0100026832fe4a00000001 (x >>> 21)
  let b0 := wmulmod a0 a1 0x7f000001
  let b1 := wmulmod a2 a3 0x7f000001
  let b2 := wmulmod a4 a5 0x7f000001
  let b3 := wmulmod a6 a7 0x7f000001
  wmulmod (wmulmod b0 b1 0x7f000001) (wmulmod b2 b3 0x7f000001) 0x7f000001

def verifyPowers (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 256
  let log := cd 0
  require! weq log 24 ||| weq log 23 ||| weq log 21 ||| weq log 19 ||| weq log 17
  let shift := 24 - log
  let bits := cd 32 ||| cd 64 ||| cd 96 ||| cd 128 ||| cd 160 ||| cd 192 ||| cd 224
  require! wiszero (bits >>> log)
  return [power (cd 32) shift,power (cd 64) shift,power (cd 96) shift,
    power (cd 128) shift,power (cd 160) shift,power (cd 192) shift,power (cd 224) shift]
