import Whir
open Adder E4

-- Native checks only. Run from the staged .adder directory.
namespace Parity

open Adder.Prelude in
def legacy (x y : Word) : Word × Bool :=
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
  let n := if r == 1 then 3 else 4
  let q := #[0,29,21,17,14][r]!
  let dst := #[0,302,362,406,442][r]!
  let start := #[0,63762,67474,72850,77202][r]!
  let width := 1 <<< n
  let rows := { cd with chain := { hash := fun _ => 0 } }
  let .ok out := Whir.query rows s r 0 n dst 0 | throw (IO.userError "query failed")
  for j in [0:q] do
    let pos := start+16*width*j
    let mut value := 0
    for k in [0:width] do
      let v ← checkedProduct s[456+k]! (E4.read cd (pos+16*k))
      value := plus value v
    let folded := if r == 4 then out[dst+j]! >>> 32 else out[dst+q+2+j]!
    unless folded == value do
      throw (IO.userError s!"fold mismatch in round {r}, query {j}")

def fixture : IO Unit := do
  let cd := call (← IO.FS.readBinFile "../raw.abi")
  -- entry.digest in the pinned proof/whir-input.json
  let seed := 0x53a345755d11a0a1715c2f36021dc140de7238e91140bf403b6563387281e04b
  let .ok (h,claim,lam,1) := Whir.batch cd seed | throw (IO.userError "batch failed")
  let mut points := Array.replicate 554 0
  for i in [0:32] do
    points := points.set! (522+i) (Lanes.spread (E4.read cd (80786+16*i)))
  for i in [0:21] do
    points := points.set! (16+i) (E4.read cd (60138+16*i))
  let .ok s := Whir.rounds cd points h claim lam | throw (IO.userError "rounds failed")
  unless s[520]! == 1 do throw (IO.userError "invalid rounds")
  let .ok 1 := Whir.aggregate cd s | throw (IO.userError "invalid aggregate")
  -- The terminal values now survive until the shared Horner pass.
  -- Each comparison must independently affect the validity flag.
  for j in [442:456] do
    let bad := s.set! j (s[j]! ^^^ (1 <<< 32))
    let .ok rejected := Whir.finishQueries bad | throw (IO.userError "terminal pass failed")
    unless rejected[520]! == 0 do throw (IO.userError s!"missed terminal slot {j}")
  for r in [1:5] do
    let start := #[0,1,4,8,12][r]!
    let .ok weights := basis s 456 start (if r == 1 then 3 else 4)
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
  IO.println "Passed 49 edge and 10000 random products, 81 maximum and 2592 random rows"

#eval fixture
#eval randomized
end Parity
