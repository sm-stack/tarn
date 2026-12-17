import Whir
import Jagged
open Adder E4

-- Differential checks for the native replay executable.
namespace Parity

open Adder.Surface.View in
def legacy (x y : Nat) : Nat × Bool :=
  let (a,b) := splitPair x
  let (c,d) := splitPair y
  let m := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
  let ac := wmulmod a c m
  let bd := wmulmod b d m
  let cross := wmulmod a d m + wmulmod b c m
  let z0 := wmod ((ac &&& wide) + 3 * (bd >>> 128)) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod ((ac >>> 128) + (bd &&& wide)) prime
  let z3 := wmod (cross >>> 128) prime
  (z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96),
   decide (cross = wmulmod (a+b) (c+d) m - ac - bd))

def checkedProduct (x y : Nat) : IO Nat := do
  unless reversePair (x <<< 128 ||| y) == (reverseField x,reverseField y) do
    throw (IO.userError "paired extension byte reversal mismatch")
  let (v,exact) := legacy x y
  unless exact && product x y == v do
    throw (IO.userError s!"product mismatch for {x}, {y}")
  return v

def randomElement : IO Nat := do
  let mut x := 0
  for i in [0:4] do
    x := x + ((← IO.rand 0 (prime-1)) <<< (32*i))
  return x

def call (data : ByteArray) : Call := {
  data := fun i => (data[i]?.getD 0).toNat
  size := data.size
  value := 0
  chain := { hash := Adder.ABI.keccak256 }
}

-- Leaf positions depend only on r and j. Use a cheap hash for this second
-- pass: the real transcript, paths and terminal claim are checked by rounds.
def compareRows (cd : Call) (s : Array Nat) (r : Nat) : IO Unit := do
  let read := @E4.read ⟨cd⟩
  let n := if r == 1 then 3 else 4
  let q := #[0,29,21,17,14][r]!
  let dst := #[0,302,362,406,442][r]!
  let start := #[0,63762,67474,72850,77202][r]!
  let width := 1 <<< n
  let rows := { cd with chain := { hash := fun _ => 0 } }
  let .ok out := Whir.query s r 0 n dst 0 rows | throw (IO.userError "query failed")
  for j in [0:q] do
    let pos := start+16*width*j
    let mut value := 0
    for k in [0:width] do
      let v ← checkedProduct s[456+k]! (read (pos+16*k))
      value := plus value v
    let folded := if r == 4 then out[dst+j]! >>> 32 else out[dst+q+2+j]!
    unless folded == value do
      throw (IO.userError s!"fold mismatch in round {r}, query {j}")

-- Independently serialize the fourteen vectors before slicing the stream.
-- This checks every hand-written boundary, including adjacent short vectors.
def chipTranscript (cd : Call) : IO Unit := do
  let sizes := #[40,12,40,48,12,1,4,8,49,327,10,1,8,5]
  let starts := #[#[35670,35478,37078,36310,37734,37718,38054,37926,43350,38118,44150,44134,44390,44310],
                  #[46298,46938,47570,48210,49418,49610,50066,50130,50698,51482,57154,57314,57770,57898]]
  for stream in [0:2] do
    let mut bytes : Array Nat := #[7,0,0,0]
    for i in [0:14] do
      let n := sizes[i]!
      bytes := bytes ++ #[n % 256,n / 256,0,0]
      for j in [0:16*n] do
        bytes := bytes.push (cd.data (starts[stream]![i]!+j))
    let mut h := 123
    for block in [0:91] do
      let digestBytes := (List.range 32).map fun j => (h >>> (8*(31-j))) % 256
      h := keccakBytes cd (digestBytes ++ (bytes.extract (100*block) (100*block+100)).toList)
    let .ok digest := observeChips 123 stream cd | throw (IO.userError "chip transcript failed")
    unless bytes.size == 9100 && digest == h do
      throw (IO.userError s!"chip transcript mismatch in stream {stream}")

-- Use one linear factor at a time and a scalar Horner pass. Check
-- each suffix independently, including the one odd starting index.
def compareMono (cd : Call) (s : Array Nat) : IO Unit := do
  let .ok weights := Whir.pairWeights s cd | throw (IO.userError "pair weights failed")
  let mut dst := 210
  for (q,k) in [(45,15),(29,12),(21,8),(17,4)] do
    let mut total := 0
    for j in [0:q] do
      let mut x := s[dst+j]!
      let mut factor := s[dst+q+2+j]!
      for i in [0:k] do
        let a := s[16-k+i]!
        factor := mul factor (plus (minus 1 a) (mul a x))
        x := x*x % prime
      let mut value := 0
      for i in [0:32] do
        value := plus (mul value x) (Lanes.pack s[553-i]!)
      total := plus total (mul factor value)
    let .ok got := Whir.mono s weights dst q k cd | throw (IO.userError "monomial pass failed")
    unless got == total do throw (IO.userError s!"monomial mismatch at {dst}")
    dst := dst+2*q+2

-- Compare the delayed reductions with 565 separately reduced products.
def compareTensor (cd : Call) (p : Array Nat) : IO Unit := do
  let .ok s := PCS.tensor p (Array.replicate 1166 0) cd | throw (IO.userError "tensor failed")
  let mut total := 0
  let mut i := 0
  for (start,n) in [(46298,40),(47570,40),(49418,12),(50066,4),(50698,49),(57154,10),
                    (57770,8),(46938,12),(48210,48),(49610,1),(50130,8),(51482,327),
                    (57314,1),(57898,5)] do
    for j in [0:n] do
      if i == 163 then i := i+1
      let mut weight := 1
      for bit in [0:10] do
        let a := p[891+bit]!
        weight := mul weight (if i.testBit bit then a else minus 1 a)
      total := plus total (mul weight p[(start-Ziren.openingBase)/16+j]!)
      i := i+1
  unless i == 566 && s[9]! == total do throw (IO.userError "tensor sum mismatch")

def fixture : IO Unit := do
  let cd := call (← IO.FS.readBinFile ".adder/raw.abi")
  let read := @E4.read ⟨cd⟩
  chipTranscript cd
  -- entry.digest in the pinned proof/whir-input.json
  let seed := 0x53a345755d11a0a1715c2f36021dc140de7238e91140bf403b6563387281e04b
  let .ok (h,claim,lam,1) := Whir.batch seed cd | throw (IO.userError "batch failed")
  let mut points := Array.replicate 554 0
  for i in [0:32] do
    points := points.set! (522+i) (Lanes.spread (read (80786+16*i)))
  for i in [0:21] do
    points := points.set! (16+i) (read (60138+16*i))
  let .ok s := Whir.rounds points h claim lam cd | throw (IO.userError "rounds failed")
  unless s[520]! == 1 do throw (IO.userError "invalid rounds")
  compareMono cd s
  let .ok 1 := Whir.aggregate s cd | throw (IO.userError "invalid aggregate")
  -- The terminal values now survive until the shared Horner pass.
  -- Each comparison must independently affect the validity flag.
  for j in [442:456] do
    let bad := s.set! j (s[j]! ^^^ (1 <<< 32))
    let .ok rejected := Whir.finishQueries bad cd | throw (IO.userError "terminal pass failed")
    unless rejected[520]! == 0 do throw (IO.userError s!"missed terminal slot {j}")
  for r in [1:5] do
    let start := #[0,1,4,8,12][r]!
    let .ok weights := basis s 456 start (if r == 1 then 3 else 4) cd
      | throw (IO.userError "basis failed")
    compareRows cd weights r
  IO.println "Fixture passed all 81 rows (29, 21, 17, 14) and 14 terminal corruptions"

def randomized : IO Unit := do
  IO.setRandSeed 2729
  let hi := prime-1
  let full := hi * 0x1000000010000000100000001
  let edges := [0,1,hi,hi <<< 32,hi <<< 64,hi <<< 96,full]
  for x in edges do
    for y in edges do
      discard <| checkedProduct x y
  for _ in [0:10000] do
    discard <| checkedProduct (← randomElement) (← randomElement)
  for trial in [0:33] do
    let mut data := ByteArray.empty
    for _ in [0:1064] do
      let x ← if trial == 0 then pure full else randomElement
      for i in [0:16] do
        data := data.push (x >>> (8*i)).toUInt8
    let cd := call data
    let leaves := { cd with data := fun i => cd.data (i-63762), size := 80786 }
    for r in [1:5] do
      let mut s := Array.replicate 554 0
      for k in [0:16] do
        let w ← if trial == 0 then pure full else randomElement
        s := s.set! (456+k) w
      compareRows leaves s r
  for trial in [0:5] do
    let mut p := #[]
    for _ in [0:904] do
      p := p.push (← if trial == 0 then pure full else randomElement)
    let cd := call ByteArray.empty
    compareTensor cd p
    let mut s := p.extract 0 554
    for i in [210:442] do
      -- Only the query bases need to be scalars.
      if i < 255 || (302 ≤ i && i < 331) || (362 ≤ i && i < 383) || 406 ≤ i && i < 423 then
        s := s.set! i (s[i]! &&& 0xffffffff)
    for i in [522:554] do
      s := s.set! i (Lanes.spread s[i]!)
    compareMono cd s
  IO.println "Passed maximum and seeded tensor sums and WHIR monomial checks"
  IO.println "Passed 49 edge and 10000 random products, 81 maximum and 2592 random rows"

end Parity
