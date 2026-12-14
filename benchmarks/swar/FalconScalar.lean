import Adder.Swar
open Adder.Prelude Adder.Swar

def compute (cd : Call) : May (List Word) := do
  let s := cd 0
  let mut buf := zeros 32
  for j in [0:256] do
    let i := j / 8
    let shift := (j % 8) * 32
    let a := (cd (32 + 32 * i) >>> shift) &&& 4294967295
    let b := (cd (1056 + 32 * i) >>> shift) &&& 4294967295
    let y := (a * s + b) % Falcon
    buf[i] := buf[i] ||| (y <<< shift)
  return [buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7],
          buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15],
          buf[16], buf[17], buf[18], buf[19], buf[20], buf[21], buf[22], buf[23],
          buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31]]
