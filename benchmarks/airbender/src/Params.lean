import Adder.Prelude
open Adder.Surface
open scoped Adder.Surface.WordOps
open Adder (choose wlt weq wmod)

namespace Airbender

@[pure] abbrev p : Nat := 0x7000000000000000000000000000001
@[pure] abbrev mask : Nat := 0x7ffffffffffffffffffffffffffffff
@[pure] abbrev digestMask : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000
@[pure] abbrev finalPc : Nat := 278032
@[pure] abbrev proofBytes : Nat := 109268
@[pure] abbrev whirStart : Nat := 21571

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

@[pure] def beta := State.mem 7
@[pure] def delta := State.mem 8

-- Mark a completed update at the boundary of a counted loop.
def store (s : Array Nat)
    (i value : Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut output := s
    output[i] := value
    return output

@[pure] def mul (x y : Nat) := mulmod x y p

@[pure] def reduce (x : Nat) := wmod x p

@[pure] def challenge (h : Nat) := reduce (h >>> 128)

@[pure] def interpolate (x a b : Nat) := reduce (a + mul x (p+b-a))

@[pure] def pack (a b : Nat) := (a <<< 128) ||| b

structure Run where
  start : Nat
  lanes : Nat

@[pure] def Run.stop (run : Run) := run.start + ((123*run.lanes + 7) >>> 3)

@[pure] def padded [CallCtx] (run : Run) :=
  let bits := (5*run.lanes) &&& 7
  Adder.wiszero ((loadWord (run.stop-1) >>> 248) &&& ((1 <<< bits)-1))

-- Each pair is a big-endian 246-bit window, possibly straddling a byte.
def decodePair (pos i : Nat) : View (Nat × Nat × Nat) := adder_do
  -- Bind the caller's cursor before computing the bit offset.
  let base := pos
  let bit := 246*i
  let shift := 10-(bit &&& 7)
  let w := (← View.loadWord (base+(bit >>> 3))) >>> shift
  let a := (w >>> 123) &&& mask
  let b := w &&& mask
  return (a, b, wlt a p &&& wlt b p)

-- Reverse bytes within all eight u32 lanes, preserving their order.
@[pure] def swapLanes (w : Nat) :=
  let a := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  let b := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
  let t := ((w >>> 8) &&& a) ||| ((w &&& a) <<< 8)
  ((t >>> 16) &&& b) ||| ((t &&& b) <<< 16)

def work (h : Nat)
    (pos bits : Nat) : View (Nat × Nat) := adder_do
  let d ← View.keccakPrefixSlice h ⟨pos, 8⟩
  return (d, Adder.wiszero (d >>> (256-bits)))

end Airbender
