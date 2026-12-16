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
open Adder.Surface Adder.Surface.View Ziren
open Adder (choose weq wlt wiszero)
open KB Root FS
open E4 (wide reverseField plus mul minus)
set_option maxRecDepth 32000

set_option adder.closedFrames true

def fieldFlags : View Nat := do
  let mut bad := 0
  for i in [0:(fieldCount / 32)] do
    let pos := fieldsStart + 128*i
    let a := Wire.flags (← View.loadWord pos) ||| Wire.flags (← View.loadWord (pos+32))
    let b := Wire.flags (← View.loadWord (pos+64)) ||| Wire.flags (← View.loadWord (pos+96))
    bad := bad ||| a ||| b
  return bad

-- Bind the public output and all profile-specific fixed openings.
def checkPacket : View Nat := do
  require! (← View.callValue) == 0
  require! (← readU32 0) == selector
  require! (← View.loadWord 4) == 64
  require! (← View.loadWord 68) == packetBytes
  require! (← View.calldataLength) == callBytes
  require! ((← View.loadWord 100) >>> 208) == rawHeader
  require! (← View.loadWord 106) == profileId
  let bad ← fieldFlags
  require! (bad &&& Wire.signs) == 0
  require! (← View.keccakBytes 898 64) == 0x39467d6cd70e975f7d4c1862dd1429e41572471cd9703cccc8868c1b4e994ec4
  require! ((← View.loadWord 1018) >>> 160) == 0x010000000100000000000000
  require! (← View.keccakBytes 47130 368) == 0xb97c88192800f6fbd17c734b953a3927b77e3fe307e3961a28586c32abadc7da
  require! (← View.keccakBytes 48978 368) == 0x1471841b3952f5130cdba91cd15ebbdd4e3466c90cb95b2274aec732a0ead326
  require! (← View.keccakBytes 49626 368) == 0x636ba408847747caf382c248f1e5cb63c87084c88dad054fe5242a874431ac8c
  require! (← View.keccakBytes 50258 368) == 0xcf12bcc0ee97bdae8e3a9fc771ac425119f4282a8db61e3260e43667c2119ff2
  require! (← View.keccakBytes 56714 368) == 0xbeeac65e3b829569eb1f0b266c423e88e6ae84977e3db8684e653bd49689065b
  require! (← View.keccakBytes 57330 368) == 0x3253bf75d9bd3d974fbc3fb7b83d578c76d623eef7866e0496124ae2ab8b6937
  require! (← View.keccakBytes 57978 368) == 0x465748873f7ee95369ed8db340077de92d4c8e5a808b4ff9e4e7a18c3dd1834d
  let mut zeroVectors := 1
  for i in [0:7] do
    let digest ← View.keccakBytes (58434+72*i) 56
    if digest != 0x3fae2acf4380513466bbd1d95e9f73cf1959b5129e29bf3aff3031899676a198 then zeroVectors := 0
  require! zeroVectors != 0
  let mut matchesBytes := 1
  for i in [0:32] do
    matchesBytes := matchesBytes &&& weq ((← View.loadWord (fieldsStart+4*i)) >>> 224) (((← View.loadWord (36+i)) >>> 248) <<< 24)
  require! matchesBytes != 0
  -- The first block is the approved application digest. Four output blocks
  -- follow, then exit code and seven root elements, then the last root word.
  let mut ta := 0
  let mut tb := 0
  let mut capA := 0x6f5c5ce8000000005a2c8d840000000033f568ca000000001241f9a3
  let mut capB := 0x385301f4000000002c55036e0000000050a53e14000000006553ff43
  for i in [0:6] do
    let block ← View.loadWord (36+8*i)
    let a := choose (wlt i 4) (unpack block)
      (choose (weq i 4) 0x23a32a6900000000311183fa000000003d69ca410000000000000000 (821896009 + (ta >>> 64 <<< 64)))
    let b := choose (wlt i 4) (unpack (block <<< 32))
      (choose (weq i 4) 0x9af9ef9000000005f03f97d0000000069ba61f0000000006cc20e27 tb)
    let (x,y,z,w) ← permute a b capA capB
    ta := x
    tb := y
    capA := z
    capB := w
  let (lo, hi) := E4.reversePair (← View.loadWord publicRoot)
  require! ta == Lanes.spread lo
  require! tb == Lanes.spread hi
  return 1

def traceValues (input : Array Nat) : View (Array Nat) := do
  let cd ← context
  let mut s := input
  let mut same := 1
  for i in [0:21] do
    let point := E4.read cd (tracePoint+16*i)
    same := same &&& weq point (E4.read cd (35142+16*i))
    s := s.set! (Bus.trace i) (minus 1 point)
  return s.set! Bus.traceOK same

-- Check the fraction sum, then reduce the GKR layers to the two bus claims.
def checkLayers : View (Nat × Nat) := do
  let cd ← context
  let initial ← absorb
  let (h0,_left0,first,second,ok0) ← draw initial 7
  require! (ok0 &&& wiszero (initial &&& (0xffff3f <<< 232))) != 0
  let (x0,x1,x2,x3,x4,x5,x6) := weights first second
  let mut num := 0
  let mut den := 1
  for i in [0:256] do
    let left := (← View.loadWord (fractionsStart+16*i)) >>> 128
    let right := (← View.loadWord (fractionsStart+4096+16*i)) >>> 128
    -- Skip the neutral pair only after checking both raw LE encodings.
    if (wiszero left &&& weq right (1 <<< 120)) = 0 then
      let a := reverseField left
      let b := reverseField right
      num := plus (mul num b) (mul a den)
      den := mul den b
  require! num == 0
  require! den != 0
  let mut h := h0
  for i in [0:81] do
    let p := fractionsStart + 100*i
    h ← View.keccakPacked [(h,0,32),((← View.loadWord p),0,32),((← View.loadWord (p+32)),0,32),((← View.loadWord (p+64)),0,32),((← View.loadWord (p+96)),0,4)]
  h ← View.keccakPacked [(h,0,32),((← View.loadWord 9162),0,32),((← View.loadWord 9194),0,32),((← View.loadWord 9226),0,28)]
  let (d1,n1,a,b,ok1) ← draw h 8
  let (d2,n2,c,d,ok2) ← draw d1 n1
  require! (ok1 &&& ok2) != 0
  let mut layer := Layer.zeros
  layer := layer.set! Layer.line (a &&& wide)
  layer := layer.set! Layer.digest d2
  layer := layer.set! Layer.left n2
  layer := layer.set! (Layer.coords 0) (b &&& wide)
  layer := layer.set! (Layer.coords 1) (a >>> 128)
  layer := layer.set! (Layer.coords 2) (b >>> 128)
  layer := layer.set! (Layer.coords 3) (c &&& wide)
  layer := layer.set! (Layer.coords 4) (d &&& wide)
  layer := layer.set! (Layer.coords 5) (c >>> 128)
  layer := layer.set! (Layer.coords 6) (d >>> 128)
  let m ← mle layer fractionsStart
  let n ← mle layer 5158
  layer := layer.set! Layer.numer m
  layer := layer.set! Layer.denom n
  let result ← verifyRounds layer
  let (roundOK,numer,denom,line,roundHash) := outcome result
  require! roundOK != 0
  let mut s := Bus.zeros
  s := s.set! Bus.root programRoot
  s := s.set! (Bus.first 0) x0
  s := s.set! (Bus.first 1) x1
  s := s.set! (Bus.first 2) x2
  s := s.set! (Bus.second 0) x3
  s := s.set! (Bus.second 1) x4
  s := s.set! (Bus.second 2) x5
  s := s.set! (Bus.second 3) x6
  s := s.set! (Bus.claims 0) numer
  s := s.set! (Bus.claims 1) denom
  s := s.set! Bus.line line
  require! s[Bus.line]! == (E4.read cd 35126)
  s ← traceValues s
  require! s[Bus.traceOK]! != 0
  s := s.set! (Bus.trace 1) (minus 1 (E4.read cd tracePoint))
  s := s.set! (Bus.trace 0) (minus 1 (E4.read cd 33462))
  s := s.set! Bus.complement (minus 1 s[Bus.line]!)

  let linked ← bus s
  let p0 ← endpoints linked 0
  let p1 ← endpoints linked 1
  require! (p0 &&& p1) != 0
  return (roundHash,line)

-- Evaluate the AIR and both jagged sumchecks before entering WHIR.
def checkOpenings (roundHash line : Nat) : View Nat := do
  let cd ← context
  let chips ← observeChips roundHash 0
  let (h1,l1,alpha,v1) ← squeeze chips 0
  let (h2,l2,beta,v2) ← squeeze h1 l1
  let (h3,_l3,gamma,v3) ← squeeze h2 l2
  require! (v1 &&& v2 &&& v3) != 0
  let combined ← combine beta gamma
  require! combined != 0
  let mut openings := Openings.zeros
  -- Openings are 16 bytes apart within each vector. Skip the gaps
  -- containing the separate proof metadata and fixed zero vectors.
  let starts : Array Nat := #[openingBase,46298,47570,49418,50066,50698,57154,57770]
  let sizes : Array Nat := #[22,52,88,13,12,376,11,13]
  for i in [0:8] do
    let firstOffset := starts[i]!
    for j in [0:(sizes[i]! &&& 511)] do
      openings := openings.set! (((firstOffset-openingBase) >>> 4)+j) (E4.read cd (firstOffset+16*j))
  for i in [0:21] do
    openings := openings.set! (Openings.trace i) (E4.read cd (33766-16*i))
  for i in [0:8] do
    openings := openings.set! (Openings.publicValues i) (E4.read cd (publicRoot+4*i) &&& 0xffffffff)
  openings := openings.set! Openings.alpha alpha
  openings := openings.set! Openings.beta beta
  openings := openings.set! Openings.gamma gamma
  openings := openings.set! Openings.line line
  let evaluated ← AIR.evaluate openings
  let target := evaluated[Openings.target]!
  let quart ← quartic h3 target
  require! quart != 0
  require! (← View.loadWord fixedRoot) == programRoot

  let jagged ← observeChips quart 1
  let mut tensorInput := evaluated
  let mut digest := jagged
  let mut left := 0
  let mut valid := 1
  for i in [0:10] do
    let (next,remaining,challenge,ok) ← squeeze digest left
    digest := next
    left := remaining
    valid := valid &&& ok
    tensorInput := tensorInput.set! (Tensor.challenge i) challenge
  require! valid != 0
  for i in [0:51] do
    tensorInput := tensorInput.set! (Tensor.point i) (E4.read cd (tensorPoint+16*i))
  let tensor ← PCS.evaluate tensorInput
  let (total,walked) := PCS.answers tensor
  let (sampled,reduced,valid1) ← PCS.samples digest total
  require! valid1 != 0
  let (claim,seed,valid2) ← reduceSecond sampled
  require! valid2 != 0
  let terminal ← PCS.terminal
  require! (PCS.closing cd reduced claim walked terminal) != 0

  return seed

-- verify(bytes,bytes32), raw ZKET packet.
def verify : View (List Nat) := do
  let _ ← checkPacket
  let (roundHash,line) ← checkLayers
  let seed ← checkOpenings roundHash line
  let cd ← context
  let (wh,initialClaim,lambda,batchOK) ← Whir.batch seed
  require! batchOK != 0
  let mut points := Query.zeros
  -- Reuse the 32 spread coefficients for all 126 Horner evaluations.
  for i in [0:32] do
    points := points.set! (Query.coeff i) (Lanes.spread (E4.read cd (finalCoeffs+16*i)))
  for i in [0:21] do
    points := points.set! (Query.initial i) (E4.read cd (reductionPoint+16*i))
  let finalState ← Whir.rounds points wh initialClaim lambda
  require! (finalState[Query.result]!) != 0
  return [1]
