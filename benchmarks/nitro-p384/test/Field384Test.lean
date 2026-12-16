-- SPDX-License-Identifier: MIT
import Field384

-- Compare the actual two-limb operations with unbounded Nat arithmetic.
-- Keep WordOps out of scope so the reference expressions cannot wrap.
namespace Field384Test
open Field384

def split384 (v : Nat) : F := ⟨v / 2^256, v % 2^256⟩
def value (v : F) := v.hi * 2^256 + v.lo
def prime : Nat := 2^384 - 2^128 - 2^96 + 2^32 - 1

def samples := [0, 1, 2, 2^32 - 1, 2^96, 2^128 - 1, 2^128, 2^128 + 1,
  2^256 - 1, 2^256, 2^256 + 1, 2^383, value n, prime - 2^256, prime - 2, prime - 1]

#guard value p == prime
#guard [0, prime - 1, prime, prime + 1, 2^384, 2*prime - 1].all fun x =>
  value (normalize (split384 x)) == x % prime

#guard samples.all fun x => samples.all fun y =>
  let a := split384 x
  let b := split384 y
  let (hi, mid, lo) := wide a.hi a.lo b.hi b.lo
  (hi * 2^512 + mid * 2^256 + lo == x * y) &&
  (value (add a b) == (x + y) % prime) &&
  (value (sub a b) == (x + prime - y) % prime) &&
  (value (mul a b) == (x * y) % prime)

end Field384Test
