import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 750000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

@[plain_fn] def line (a b x : Word) := plus a (mul (minus b a) x)

@[plain_fn] def bottom (cd : Call) (offset : Word) :=
  line (E4.read cd offset) (E4.read cd (offset+16)) (cd 128)

-- Close both reduction claims, then open the seven entries padded
-- by one zero at the final three coordinates of the sampled point.
def verifyClosing (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 368
  require! weq (cd 96) (mul (cd 0) (cd 32))
  let y := E4.read cd 224
  require! weq (cd 64) (mul y (E4.read cd 352))
  let a := line (bottom cd 240) (bottom cd 272) (cd 160)
  let last := line (E4.read cd 336) 0 (cd 128)
  let b := line (bottom cd 304) last (cd 160)
  return [weq (line a b (cd 192)) y]
