import Adder.Prelude
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps
open Adder (choose wlt weq wmod)

namespace Airbender

@[adder_pure] abbrev p : Nat := 0x7000000000000000000000000000001
@[adder_pure] abbrev mask : Nat := 0x7ffffffffffffffffffffffffffffff
@[adder_pure] abbrev digestMask : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000
@[adder_pure] abbrev finalPc : Nat := 278032
@[adder_pure] abbrev proofBytes : Nat := 109268
@[adder_pure] abbrev whirStart : Nat := 21571

-- Circuit columns include six padding words. The point survives the handoff
-- to WHIR. The last two of the nine memory challenges are beta and delta.
buffer! State [
  columns : 112, cache : 20, gates : 120, point : 25, mem : 9,
  valid : 1 @ 420, seed : 1, cursor : 1, claim : 1,
  weight : 1, active : 1, coord : 1, delin : 1, lowLane : 1, highLane : 1,
  mixing : 1, reserved : 1
]

-- WHIR overlays expired circuit data on either side of the point.
buffer! Oracle [
  coeff : 64, powers : 142, basis : 32,
  gamma : 14 @ 277, folds : 5, cap : 16, nextCap : 16, draws : 24,
  leaf : 1, leafX : 1
]

@[adder_pure] def beta := State.mem 7
@[adder_pure] def delta := State.mem 8

-- Mark a completed update at the boundary of a counted loop.
def store (s : Array Nat)
    (i value : Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut output := s
    output[i] := value
    return output

@[adder_pure] def mul (x y : Nat) := mulmod x y p

@[adder_pure] def reduce (x : Nat) := wmod x p

@[adder_pure] def challenge (h : Nat) := reduce (h >>> 128)

@[adder_pure] def interpolate (x a b : Nat) := reduce (a + mul x (p+b-a))

@[adder_pure] def pack (a b : Nat) := (a <<< 128) ||| b

structure Run where
  start : Nat
  lanes : Nat

@[adder_pure] def Run.stop (run : Run) := run.start + ((123*run.lanes + 7) >>> 3)

@[adder_pure] def padded (cd : Call)
    (run : Run) :=
  let bits := (5*run.lanes) &&& 7
  Adder.wiszero ((cd (run.stop-1) >>> 248) &&& ((1 <<< bits)-1))

-- Each pair is a big-endian 246-bit window, possibly straddling a byte.
@[adder_pure] def pair (cd : Call)
    (base i : Nat) :=
  let bit := 246*i
  let w := cd (base+(bit >>> 3)) >>> (10-(bit &&& 7))
  let a := (w >>> 123) &&& mask
  let b := w &&& mask
  (a, b, wlt a p &&& wlt b p)

def decodePair (pos i : Nat) : View (Nat × Nat × Nat) := adder_do
  return pair (← context) pos i

-- Reverse bytes within all eight u32 lanes, preserving their order.
@[adder_pure] def swapLanes (w : Nat) :=
  let a := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  let b := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
  let t := ((w >>> 8) &&& a) ||| ((w &&& a) <<< 8)
  ((t >>> 16) &&& b) ||| ((t &&& b) <<< 16)

def work (h : Nat)
    (pos bits : Nat) : View (Nat × Nat) := adder_do
  let d ← View.keccakPrefixSlice h ⟨pos, 8⟩
  return (d, Adder.wiszero (d >>> (256-bits)))

end Airbender
