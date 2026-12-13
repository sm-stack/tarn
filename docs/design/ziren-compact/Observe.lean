import Draw
open Adder Adder.Prelude E4 FS

-- Fourteen length-prefixed vectors follow the chip count. The 565
-- extensions and fifteen base words fill exactly 91 rate blocks.
@[plain_fn] def observeChips (cd : Call) : May Nat := do
  let mut h := cd 0
  for i in [0:91] do
    let p := 32 + 100*i
    h := keccakOf cd [(h,0,32),(cd p,0,32),(cd (p+32),0,32),(cd (p+64),0,32),(cd (p+96),0,4)]
  return h
