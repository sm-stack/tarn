import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

namespace PCS

def pair (a b : Word) := a + (b <<< 128)
@[plain_fn] def line (a b t : Word) := plus a (mul t (minus b a))

-- Split (1-u,u) by v, then split both halves by w. Merge
-- coefficients that feed the same state of the jagged recurrence.
@[plain_fn] def weights (u v w : Word) :=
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

@[plain_fn] def half (ab cd ef gh ij : Word) :=
  let a := ab &&& wide
  let b := ab >>> 128
  let c := cd &&& wide
  let d := cd >>> 128
  let x := plus (mul a (ef &&& wide)) (plus (mul c (gh &&& wide)) (mul d (gh >>> 128)))
  let y := plus (mul d (ef >>> 128)) (plus (mul a (ij &&& wide)) (mul b (ij >>> 128)))
  pair x y

-- Distribute interpolation over the two rows instead of expanding
-- sixteen tensor coefficients. The state is packed as (A,B) and (C,D).
@[plain_fn] def transition (ab xy u v w t : Word) :=
  let mid := pair (line (ab &&& wide) (xy &&& wide) t) (line (ab >>> 128) (xy >>> 128) t)
  let (ef,gh,ij) := weights u v w
  (half ab mid ef gh ij, half mid xy ef gh ij)

end PCS

open PCS

-- Two zero coordinates extend the 22-variable zerocheck point to 24.
-- The first reduction runs backwards, the other two points forwards.
def verifyTerminal (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 1568
  let initial := minus 1 (E4.read cd 768)
  let mut ab := mul initial (E4.read cd 1168)
  let mut xy := initial
  let indices : Array Nat := #[752,736,720,704,688,672,656,640,624,608,592,576,
    560,544,528,512,496,480,464,448,432,416,400,384]
  for i in [0:24] do
    let u := E4.read cd (16*i)
    let v := E4.read cd indices[i]!
    let w := E4.read cd (784+16*i)
    let t := E4.read cd (1184+16*i)
    let (first,second) := transition ab xy u v w t
    ab := first
    xy := second
  return [ab &&& wide]
