/-
Statement-level definitions for checked dynamic-slice returns and for a
return of a fixed number of bytes.
The exit bytecode and soundness proofs live separately in
`Tarn/Surface/DynamicReturn.lean`.
-/
import Tarn.Lang

namespace Tarn.Kernel.CountedReturn

def count (slots n : Nat) := if n < slots then n else 0

end Tarn.Kernel.CountedReturn

namespace Tarn.Kernel.DynamicReturn

open CountedReturn

-- Leave ample room for the header and rounding. The frontend rejects
-- oversized slices before scaling. Even arbitrary descriptors cannot
-- wrap a memory address or expose uninitialized scratch space.
def limit : Nat := 2^248

def payload (cd : Call) (off n : Nat) : List Nat :=
  readWords (fun i => if i < n then cd.data (off+i) else 0) 0 ((n+31)/32)

def encode (cd : Call) : List Nat → List Nat
  | h :: off :: n :: xs => xs.take (count (xs.length+1) h) ++ payload cd off (n % limit)
  | _ => []

def result (cd : Call) : Outcome → Outcome
  | .returns ws => .returns (encode cd ws)
  | x => x

namespace Pair
-- [head count, first offset/size, second offset/size, length, present, head...].
-- The optional word is the second tail's ABI length (bytes or elements).
-- Without it the descriptor also covers a single tail or a static result.
def encode (cd : Call) : List Nat → List Nat
  | h::a::n::b::k::v::p::xs =>
    xs.take (count (xs.length+1) h) ++ payload cd a (n % limit) ++
      [v].take (p % 2) ++ payload cd b (k % limit)
  | _ => []

def result (cd : Call) : Outcome → Outcome
  | .returns ws => .returns (encode cd ws)
  | x => x

end Pair
end Tarn.Kernel.DynamicReturn

/-- The words of a raw return: the call returns their first `n` bytes. -/
abbrev Tarn.Surface.RawReturn (_n : Nat) := List Nat

/-- The machine gives whole words as words and any other length as bytes. -/
def Tarn.Kernel.RawReturn.result (n : Nat) : Outcome → Outcome
  | .returns ws => if n % 32 = 0 then .returns (ws.take (n / 32)) else .raw ((wordsBytes ws).take n)
  | x => x
