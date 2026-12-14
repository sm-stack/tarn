import Whir
import Reduction
import Jagged
import Air
import Quartic
import Chips
import Initial
import Rounds
import Sponge
import Wire
open Adder Adder.Prelude KB Root FS
open E4 (wide reverse128 plus mul minus)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 45

set_option adder.closedFrames true

def little (x : Word) :=
  (x >>> 248) + ((x >>> 232) &&& 0xff00) + ((x >>> 216) &&& 0xff0000) + ((x >>> 200) &&& 0xff000000)

-- verify(bytes,bytes32), raw ZKET packet.
def verify (cd : Call) : May (List Nat) := do
  require! matchSelector cd 0x6b406341 2
  require! weq (cd 4) 64
  require! weq (cd 68) 206726
  require! weq (dataSize cd) 206852
  require! weq (cd 100 >>> 208) 0x5a4b45540100
  require! weq (cd 106) 0x14d76f0a2259c36f3d728075766636989c4a2409390ae2c9e88120f7de0f4066
  let count := 20992 + (dataSize cd &&& 3)
  let mut bad := 0
  for i in [0:((count >>> 5) &&& 0xffff)] do
    let pos := 138 + 128*i
    let a := Wire.flags (cd pos) ||| Wire.flags (cd (pos+32))
    let b := Wire.flags (cd (pos+64)) ||| Wire.flags (cd (pos+96))
    bad := bad ||| a ||| b
  -- Overlap the last block. The approved profile has at least 32 fields.
  for j in [0:(4+(dataSize cd &&& 3))] do
    bad := bad ||| Wire.flags (cd (138+4*count-128+32*j))
  require! wiszero (bad &&& Wire.signs)
  require! weq (keccakBytes cd (dataBytes cd 898 64)) 0x39467d6cd70e975f7d4c1862dd1429e41572471cd9703cccc8868c1b4e994ec4
  require! weq (cd 1018 >>> 160) 0x010000000100000000000000
  require! weq (keccakBytes cd (dataBytes cd 47130 368)) 0xb97c88192800f6fbd17c734b953a3927b77e3fe307e3961a28586c32abadc7da
  require! weq (keccakBytes cd (dataBytes cd 48978 368)) 0x1471841b3952f5130cdba91cd15ebbdd4e3466c90cb95b2274aec732a0ead326
  require! weq (keccakBytes cd (dataBytes cd 49626 368)) 0x636ba408847747caf382c248f1e5cb63c87084c88dad054fe5242a874431ac8c
  require! weq (keccakBytes cd (dataBytes cd 50258 368)) 0xcf12bcc0ee97bdae8e3a9fc771ac425119f4282a8db61e3260e43667c2119ff2
  require! weq (keccakBytes cd (dataBytes cd 56714 368)) 0xbeeac65e3b829569eb1f0b266c423e88e6ae84977e3db8684e653bd49689065b
  require! weq (keccakBytes cd (dataBytes cd 57330 368)) 0x3253bf75d9bd3d974fbc3fb7b83d578c76d623eef7866e0496124ae2ab8b6937
  require! weq (keccakBytes cd (dataBytes cd 57978 368)) 0x465748873f7ee95369ed8db340077de92d4c8e5a808b4ff9e4e7a18c3dd1834d
  require! weq (keccakBytes cd (dataBytes cd 58434 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58506 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58578 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58650 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58722 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58794 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  require! weq (keccakBytes cd (dataBytes cd 58866 56)) 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198
  let mut matchesBytes := 1
  for i in [0:(32+(dataSize cd &&& 3))] do
    matchesBytes := matchesBytes &&& weq (cd (138+4*i) >>> 224) ((cd (36+i) >>> 248) <<< 24)
  require! matchesBytes
  -- The first block is the approved application digest. Four output blocks
  -- follow, then exit code and seven root elements, then the last root word.
  let mut ta := 0
  let mut tb := 0
  let mut capA := 0x6f5c5ce8000000005a2c8d840000000033f568ca000000001241f9a3
  let mut capB := 0x385301f4000000002c55036e0000000050a53e14000000006553ff43
  for i in [0:(6+(dataSize cd &&& 3))] do
    let block := cd (36+8*i)
    let a := choose (wlt i 4) (unpack block)
      (choose (weq i 4) 0x23a32a6900000000311183fa000000003d69ca410000000000000000 (821896009 + (ta >>> 64 <<< 64)))
    let b := choose (wlt i 4) (unpack (block <<< 32))
      (choose (weq i 4) 0x9af9ef9000000005f03f97d0000000069ba61f0000000006cc20e27 tb)
    let (x,y,z,w) ← permute a b capA capB
    ta := x
    tb := y
    capA := z
    capB := w
  require! weq (lane ta 0) (little (cd 1030))
  require! weq (lane ta 1) (little (cd 1034))
  require! weq (lane ta 2) (little (cd 1038))
  require! weq (lane ta 3) (little (cd 1042))
  require! weq (lane tb 0) (little (cd 1046))
  require! weq (lane tb 1) (little (cd 1050))
  require! weq (lane tb 2) (little (cd 1054))
  require! weq (lane tb 3) (little (cd 1058))

  let initial ← absorb cd
  let (h0,_left0,first,second,ok0) ← draw cd initial (7+(dataSize cd &&& 3))
  require! ok0 &&& wiszero (initial &&& (0xffff3f <<< 232))
  let (x0,x1,x2,x3,x4,x5,x6) := weights first second
  let length := 8192 + (dataSize cd &&& 3)
  let count := (length >>> 5) &&& 2047
  let mut num := 0
  let mut den := 1
  for i in [0:count] do
    let left := cd (1062+16*i) >>> 128
    let right := cd (1062+(length >>> 1)+16*i) >>> 128
    -- Skip the neutral pair only after checking both raw LE encodings.
    if (wiszero left &&& weq right (1 <<< 120)) = 0 then
      let a := reverse128 left
      let b := reverse128 right
      num := plus (mul num b) (mul a den)
      den := mul den b
  require! wiszero num
  require! den
  let mut h := h0
  for i in [0:(81+(dataSize cd &&& 3))] do
    let p := 1062 + 100*i
    h := keccakOf cd [(h,0,32),(cd p,0,32),(cd (p+32),0,32),(cd (p+64),0,32),(cd (p+96),0,4)]
  h := keccakOf cd [(h,0,32),(cd 9162,0,32),(cd 9194,0,32),(cd 9226,0,28)]
  let (d1,n1,a,b,ok1) ← draw cd h (8+(dataSize cd &&& 3))
  let (d2,n2,c,d,ok2) ← draw cd d1 n1
  require! ok1 &&& ok2
  let mut layer := zeros 821
  for i in [0:(821+(dataSize cd &&& 3))] do
    layer[i] := cd (8870+32*i)
  layer[2] := a &&& wide
  layer[3] := d2
  layer[4] := n2
  layer[5] := b &&& wide
  layer[6] := a >>> 128
  layer[7] := b >>> 128
  layer[8] := c &&& wide
  layer[9] := d &&& wide
  layer[10] := c >>> 128
  layer[11] := d >>> 128
  let m ← mle cd layer 1062
  let n ← mle cd layer 5158
  layer[0] := m
  layer[1] := n
  let result ← verifyRounds cd layer
  let (roundOK,numer,denom,line,roundHash) := outcome result
  require! roundOK
  let mut s := zeros 272
  s[0] := 0x2fa594bbc7d900694aff89dd66c288c476a5ab78701899814e1e3f1d1a402c10
  s[1] := x0
  s[2] := x1
  s[3] := x2
  s[5] := x3
  s[6] := x4
  s[7] := x5
  s[8] := x6
  s[9] := numer
  s[10] := denom
  s[4] := line
  require! weq s[4]! (E4.read cd 35126)
  for i in [0:(21+(dataSize cd &&& 3))] do
    let point := E4.read cd (33446+16*i)
    require! weq point (E4.read cd (35142+16*i))
    s[12+i] := minus 1 point
  s[13] := minus 1 (E4.read cd 33446)
  s[12] := minus 1 (E4.read cd 33462)
  s[11] := minus 1 s[4]!

  let linked ← bus cd s
  let p0 ← endpoints cd linked 0
  let p1 ← endpoints cd linked 1
  require! p0 &&& p1
  let chips ← observeChips cd roundHash 0
  let (h1,l1,alpha,v1) ← squeeze cd chips (dataSize cd &&& 3)
  let (h2,l2,beta,v2) ← squeeze cd h1 l1
  let (h3,_l3,gamma,v3) ← squeeze cd h2 l2
  require! v1 &&& v2 &&& v3
  let combined ← combine cd beta gamma
  require! combined
  let mut openings := zeros 904
  -- Openings are 16 bytes apart within each vector. Skip the gaps
  -- containing the separate proof metadata and fixed zero vectors.
  let starts : Array Nat := #[44538,46298,47570,49418,50066,50698,57154,57770]
  let sizes : Array Nat := #[22,52,88,13,12,376,11,13]
  for i in [0:(8+(dataSize cd &&& 3))] do
    let firstOffset := starts[i]!
    for j in [0:(sizes[i]! &&& 511)] do
      openings[((firstOffset-44538) >>> 4)+j] := E4.read cd (firstOffset+16*j)
  for i in [0:(21+(dataSize cd &&& 3))] do
    openings[840+i] := E4.read cd (33766-16*i)
  for i in [0:(8+(dataSize cd &&& 3))] do
    openings[861+i] := E4.read cd (1030+4*i) &&& 0xffffffff
  openings[869] := alpha
  openings[870] := beta
  openings[871] := gamma
  openings[872] := line
  let evaluated ← AIR.evaluate openings
  let target := evaluated[0]!
  let quart ← quartic cd h3 target
  require! quart
  require! weq (cd 206794) 0x2fa594bbc7d900694aff89dd66c288c476a5ab78701899814e1e3f1d1a402c10

  let jagged ← observeChips cd quart 1
  let mut tensorInput := evaluated
  let mut digest := jagged
  let mut left := 0
  let mut valid := 1
  for i in [0:(10+(dataSize cd &&& 3))] do
    let (next,remaining,challenge,ok) ← squeeze cd digest left
    digest := next
    left := remaining
    valid := valid &&& ok
    tensorInput[891+i] := challenge
  require! valid
  for i in [0:(51+(dataSize cd &&& 3))] do
    tensorInput[840+i] := E4.read cd (81706+16*i)
  let tensor ← PCS.evaluate tensorInput
  let (total,walked) := PCS.answers tensor
  let (sampled,reduced,valid1) ← PCS.samples cd digest total
  require! valid1
  let (claim,seed,valid2) ← reduceSecond cd sampled
  require! valid2
  let terminal ← PCS.terminal cd
  require! PCS.closing cd reduced claim walked terminal

  let (wh,initialClaim,lambda,batchOK) ← Whir.batch cd seed
  require! batchOK
  let mut points := zeros 554
  -- Reuse the 32 spread coefficients for all 126 Horner evaluations.
  for i in [0:(32+(dataSize cd &&& 3))] do
    points[522+i] := Lanes.spread (E4.read cd (80786+16*i))
  for i in [0:(21+(dataSize cd &&& 3))] do
    points[16+i] := E4.read cd (60138+16*i)
  let finalState ← Whir.rounds cd points wh initialClaim lambda
  require! finalState[520]!
  let accepted ← Whir.aggregate cd finalState
  require! accepted
  return [1]
