import Adder.Prelude
open Adder.Surface Adder.Surface.View
open Adder (choose wlt weq wmod)

namespace Airbender

abbrev p : Nat := 0x7000000000000000000000000000001
abbrev mask : Nat := 0x7ffffffffffffffffffffffffffffff
abbrev digestMask : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000
abbrev finalPc : Nat := 278032
abbrev proofBytes : Nat := 109268
abbrev whirStart : Nat := 21571

-- Word offsets in the shared buffer. The circuit inputs occupy 0..105.
abbrev cache : Nat := 112
abbrev gates : Nat := 132
abbrev point : Nat := 252
abbrev mem : Nat := 277
abbrev beta : Nat := 284
abbrev delta : Nat := 285
abbrev valid : Nat := 420
abbrev seed : Nat := 421
abbrev cursor : Nat := 422
abbrev claim : Nat := 423
abbrev mixing : Nat := 430
abbrev words : Nat := 432

-- Keep fixed iteration bounds symbolic during kernel reduction.
def count (n witness : Nat) := Adder.wadd n (Adder.wand witness 0)

-- Mark a completed update at the boundary of a counted loop.
def store (s : Array Nat)
    (i value : Nat) : View (Array Nat) := do
  return s.set! i value

def turns (n : Nat) : View Nat := do
  return count n (← View.calldataLength)

def mul (x y : Nat) := mulmod x y p

def reduce (x : Nat) := wmod x p

def challenge (h : Nat) := reduce (h >>> 128)

def interpolate (x a b : Nat) := reduce (a + mul x (p+b-a))

def pack (a b : Nat) := (a <<< 128) ||| b

structure Run where
  start : Nat
  lanes : Nat

def Run.stop (run : Run) := run.start + ((123*run.lanes + 7) >>> 3)

def padded (cd : Call)
    (run : Run) :=
  let bits := (5*run.lanes) &&& 7
  Adder.wiszero ((cd (run.stop-1) >>> 248) &&& ((1 <<< bits)-1))

-- Each pair is a big-endian 246-bit window, possibly straddling a byte.
def pair (cd : Call)
    (base i : Nat) :=
  let bit := 246*i
  let w := cd (base+(bit >>> 3)) >>> (10-(bit &&& 7))
  let a := (w >>> 123) &&& mask
  let b := w &&& mask
  (a, b, wlt a p &&& wlt b p)

def decodePair (pos i : Nat) : View (Nat × Nat × Nat) := do
  return pair (← context) pos i

def swap32 (w : Nat) :=
  let a := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  let b := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
  let t := ((w >>> 8) &&& a) ||| ((w &&& a) <<< 8)
  ((t >>> 16) &&& b) ||| ((t &&& b) <<< 16)

def work (h : Nat)
    (pos bits : Nat) : View (Nat × Nat) := do
  let d ← View.keccakPrefixSlice h ⟨pos, 8⟩
  return (d, Adder.wiszero (d >>> (256-bits)))

end Airbender
