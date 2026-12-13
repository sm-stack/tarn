import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 850000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Swap bytes within both 128-bit halves in parallel.
@[plain_fn] def littlePair (x : Word) :=
  let a := swap x 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff 8
  let b := swap a 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff 16
  let c := swap b 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff 32
  swap c 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff 64

def diagonalProducts (x y : Word) :=
  let (a,b) := splitPair x
  let (c,d) := splitPair y
  let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
  (wmulmod a c modulus,wmulmod b d modulus,wmulmod (a+b) (c+d) modulus)

-- Accumulate up to 568 products before reducing. A 128-bit lane
-- stays below 568 * 16 * p^2 for canonical inputs. Each lane of
-- both dominates the corresponding lane of ac + bd, so subtracting
-- the diagonal products cannot borrow across lanes.
@[plain_fn] def accumulate (cd : Call) (base start count : Word) : May Nat := do
  let mut ac := 0
  let mut bd := 0
  let mut both := 0
  for i in [0:((count >>> 1) &&& 511)] do
    let v := littlePair (cd (start+32*i))
    let pos := base+64*i
    let (a,b,c) := diagonalProducts (cd pos) (v >>> 128)
    ac := ac+a
    bd := bd+b
    both := both+c
    let (a,b,c) := diagonalProducts (cd (pos+32)) (v &&& wide)
    ac := ac+a
    bd := bd+b
    both := both+c
  if count &&& 1 = 1 then
    let i := count-1
    let (a,b,c) := diagonalProducts (cd (base+32*i)) (E4.read cd (start+16*i))
    ac := ac+a
    bd := bd+b
    both := both+c
  let cross := both-ac-bd
  let z0 := wmod ((ac &&& wide) + 3 * (bd >>> 128)) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod ((ac >>> 128) + (bd &&& wide)) prime
  let z3 := wmod (cross >>> 128) prime
  return z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96)
