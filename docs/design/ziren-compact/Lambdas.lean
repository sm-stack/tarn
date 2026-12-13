/- Transpose two lambda powers after the first WHIR interpolation. -/
import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 600000
set_option maxRecDepth 32000

def lane (a i : Word) := (a >>> i) &&& 0xffffffff

@[plain_fn] def transpose (a b c d i : Word) :=
  lane a i + (lane b i <<< 64) + (lane c i <<< 128) + (lane d i <<< 192)

def verifyLambdas (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 96
  let b := mul (cd 0) (cd 64)
  let d := mul (cd 32) (cd 64)
  let a := minus (cd 0) b
  let c := minus (cd 32) d
  return [transpose a b c d 0,transpose a b c d 32,transpose a b c d 64,transpose a b c d 96]
