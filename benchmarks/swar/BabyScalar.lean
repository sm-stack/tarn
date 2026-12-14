import Adder.Swar
open Adder.Prelude Adder.Swar

def compute (cd : Call) : May (List Word) := do
  let s := cd 0
  let mut buf := zeros 64
  for j in [0:256] do
    let i := j / 4
    let shift := (j % 4) * 64
    let a := (cd (32 + 32 * i) >>> shift) &&& 18446744073709551615
    let b := (cd (2080 + 32 * i) >>> shift) &&& 18446744073709551615
    let y := (a * s + b) % BabyBear
    buf[i] := buf[i] ||| (y <<< shift)
  return [buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7],
          buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15],
          buf[16], buf[17], buf[18], buf[19], buf[20], buf[21], buf[22], buf[23],
          buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31],
          buf[32], buf[33], buf[34], buf[35], buf[36], buf[37], buf[38], buf[39],
          buf[40], buf[41], buf[42], buf[43], buf[44], buf[45], buf[46], buf[47],
          buf[48], buf[49], buf[50], buf[51], buf[52], buf[53], buf[54], buf[55],
          buf[56], buf[57], buf[58], buf[59], buf[60], buf[61], buf[62], buf[63]]
