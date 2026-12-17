import Transcript
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero keccakOf)
open E4 FS
set_option maxRecDepth 32000

namespace PCS

-- Interpolate p from p(0), p(1), p(2). Half is the inverse of two.
@[plain_fn] def interpolate (a b c : Nat) :=
  let quadratic := minus (mul 1065353217 (plus a c)) b
  (minus (minus b a) quadratic,quadratic)

def samples (initial target : Nat) : View (Nat × Nat × Nat) := adder_do
  let cd ← context
  let mut digest := initial
  let mut claim := target
  let mut valid := 1
  for i in [0:24] do
    let pos := firstReduction+48*i
    let a := E4.read cd pos
    let b := E4.read cd (pos+16)
    let c := E4.read cd (pos+32)
    let (linear,quadratic) := interpolate a b c
    let pair := (((← View.loadWord pos) >>> 128) <<< 128) ||| reverseField linear
    let h ← View.keccakPacked [(digest,0,32),(pair,0,32),(reverseField quadratic,16,16)]
    let (d,_n,x,ok) ← squeeze h 8
    valid := valid &&& ok &&& weq claim (plus a b) &&& weq x (E4.read cd (reductionPoint+16*i))
    claim := plus a (mul x (plus linear (mul x quadratic)))
    digest := d
  return (digest,claim,valid)

end PCS

-- The second reduction observes its initial claim before its first
-- polynomial. The remaining 49 rounds each absorb only 48 bytes.
def reduceSecond (initial : Nat) : View (Nat × Nat × Nat) := adder_do
  let cd ← context
  let mut digest := initial
  let mut claim := E4.read cd secondClaim
  let mut left := 0
  let mut accepted := 1
  for i in [0:50] do
    let pos := secondReduction+32*i
    let a := E4.read cd pos
    let c := E4.read cd (pos+16)
    let b := minus (minus claim (plus a a)) c
    let pair := (((← View.loadWord pos) >>> 128) <<< 128) ||| reverseField b
    let h := choose (wiszero i)
        (keccakOf cd [(digest,0,32),((← View.loadWord secondClaim),0,16),(pair,0,32),((← View.loadWord (pos+16)),0,16)])
        (keccakOf cd [(digest,0,32),(pair,0,32),((← View.loadWord (pos+16)),0,16)])
    let (d,n,x,ok) ← squeeze h 8
    accepted := accepted &&& ok &&& weq x (E4.read cd (82490-16*i))
    claim := plus a (mul x (plus b (mul x c)))
    digest := d
    left := n
  return (claim,digest,accepted &&& wlt left 9)

namespace PCS

@[adder_pure] def pair (a b : Nat) := a + (b <<< 128)
@[plain_fn] def line (a b t : Nat) := plus a (mul t (minus b a))

-- Split (1-u,u) by v, then split both halves by w. Merge
-- coefficients that feed the same state of the jagged recurrence.
@[plain_fn] def weights (u v w : Nat) :=
  let s := mul u v
  let r := minus v s
  let q := minus u s
  let p := minus (minus 1 u) r
  let pw := mul p w
  let h := mul q w
  let rw := mul r w
  let j := mul s w
  let e := plus (minus s j) rw
  let f := plus (minus q h) pw
  (pair e f, pair (minus p pw) h, pair (minus r rw) j)

@[plain_fn] def half (ab cd ef gh ij : Nat) :=
  let a := ab &&& wide
  let b := ab >>> 128
  let c := cd &&& wide
  let d := cd >>> 128
  let x := plus (mul a (ef &&& wide)) (plus (mul c (gh &&& wide)) (mul d (gh >>> 128)))
  let y := plus (mul d (ef >>> 128)) (plus (mul a (ij &&& wide)) (mul b (ij >>> 128)))
  pair x y

-- Distribute interpolation over the two rows instead of expanding
-- sixteen tensor coefficients. The state is packed as (A,B) and (C,D).
@[plain_fn] def transition (ab xy u v w t : Nat) :=
  let mid := pair (line (ab &&& wide) (xy &&& wide) t) (line (ab >>> 128) (xy >>> 128) t)
  let (ef,gh,ij) := weights u v w
  (half ab mid ef gh ij, half mid xy ef gh ij)

def terminal : View Nat := adder_do
  let cd ← context
  let initial := minus 1 (E4.read cd tensorPoint)
  let mut ab := mul initial (E4.read cd 82106)
  let mut xy := initial
  for i in [0:24] do
    let u := choose (wlt i 2) 0 (E4.read cd (44506+16*i))
    let v := E4.read cd (60506-16*i)
    let w := E4.read cd (81722+16*i)
    let t := E4.read cd (82122+16*i)
    let (first,second) := transition ab xy u v w t
    ab := first
    xy := second
  return ab &&& wide

@[plain_fn] def closing (cd : Call) (target claim value result : Nat) :=
  let y := E4.read cd 60522
  let u := E4.read cd 60474
  let v := E4.read cd 60490
  let w := E4.read cd 60506
  let a := line (E4.read cd batchStart) (E4.read cd 81590) u
  let b := line (E4.read cd 81606) (E4.read cd 81622) u
  let c := line (E4.read cd 81638) (E4.read cd 81654) u
  let d := line (E4.read cd 81670) 0 u
  weq claim (mul value result) &&& weq target (mul y (E4.read cd secondClaim)) &&&
    weq (line (line a b v) (line c d v) w) y
end PCS
