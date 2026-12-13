import Sponge
import Wire
open Adder Adder.Prelude KB Root
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 45

def little (x : Word) :=
  (x >>> 248) + ((x >>> 232) &&& 0xff00) + ((x >>> 216) &&& 0xff0000) + ((x >>> 200) &&& 0xff000000)

-- Input is expected digest, decoded packet length, then decoded packet.
-- The caller has decoded transport into a fixed-length buffer.
def verifyBinding (cd : Call) : May (List Nat) := do
  require! weq (cd 32) 206726
  require! weq (cd 64 >>> 208) 0x5a4b45540100
  require! weq (cd 70) 0x14d76f0a2259c36f3d728075766636989c4a2409390ae2c9e88120f7de0f4066
  let ok ← Wire.canonical cd (20992 + (dataSize cd &&& 31))
  require! ok
  require! weq (keccakBytes cd (dataBytes cd 862 64)) 0x39467d6cd70e975f7d4c1862dd1429e41572471cd9703cccc8868c1b4e994ec4
  require! weq (cd 982 >>> 160) 0x010000000100000000000000
  require! weq (keccakBytes cd (dataBytes cd 47094 368)) 0xb97c88192800f6fbd17c734b953a3927b77e3fe307e3961a28586c32abadc7da
  require! weq (keccakBytes cd (dataBytes cd 48942 368)) 0x1471841b3952f5130cdba91cd15ebbdd4e3466c90cb95b2274aec732a0ead326
  require! weq (keccakBytes cd (dataBytes cd 49590 368)) 0x636ba408847747caf382c248f1e5cb63c87084c88dad054fe5242a874431ac8c
  require! weq (keccakBytes cd (dataBytes cd 50222 368)) 0xcf12bcc0ee97bdae8e3a9fc771ac425119f4282a8db61e3260e43667c2119ff2
  require! weq (keccakBytes cd (dataBytes cd 56678 368)) 0xbeeac65e3b829569eb1f0b266c423e88e6ae84977e3db8684e653bd49689065b
  require! weq (keccakBytes cd (dataBytes cd 57294 368)) 0x3253bf75d9bd3d974fbc3fb7b83d578c76d623eef7866e0496124ae2ab8b6937
  require! weq (keccakBytes cd (dataBytes cd 57942 368)) 0x465748873f7ee95369ed8db340077de92d4c8e5a808b4ff9e4e7a18c3dd1834d
  require! weq (keccakBytes cd (dataBytes cd 58398 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58470 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58542 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58614 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58686 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58758 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58830 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (dataSize cd) 84096
  let mut matchesBytes := 1
  for i in [0:32] do
    matchesBytes := matchesBytes &&& weq (cd (102+4*i) >>> 224) ((cd i >>> 248) <<< 24)
  require! matchesBytes
  -- The first block is the approved application digest. Four output blocks
  -- follow, then exit code and seven root elements, then the last root word.
  let mut ta := 0
  let mut tb := 0
  let mut c := 0x6f5c5ce8000000005a2c8d840000000033f568ca000000001241f9a3
  let mut d := 0x385301f4000000002c55036e0000000050a53e14000000006553ff43
  for i in [0:6] do
    let block := cd (8*i)
    let a := choose (wlt i 4) (unpack block)
      (choose (weq i 4) 0x23a32a6900000000311183fa000000003d69ca410000000000000000 (821896009 + (ta >>> 64 <<< 64)))
    let b := choose (wlt i 4) (unpack (block <<< 32))
      (choose (weq i 4) 0x9af9ef9000000005f03f97d0000000069ba61f0000000006cc20e27 tb)
    let (x,y,z,w) ← permute a b c d
    ta := x
    tb := y
    c := z
    d := w
  require! weq (lane ta 0) (little (cd 994))
  require! weq (lane ta 1) (little (cd 998))
  require! weq (lane ta 2) (little (cd 1002))
  require! weq (lane ta 3) (little (cd 1006))
  require! weq (lane tb 0) (little (cd 1010))
  require! weq (lane tb 1) (little (cd 1014))
  require! weq (lane tb 2) (little (cd 1018))
  require! weq (lane tb 3) (little (cd 1022))
  return [1]
