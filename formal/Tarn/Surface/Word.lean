/- Typed words and calldata spans shared by the surface and the bounds lemmas. -/
import Tarn.Plain

namespace Tarn

/-- The phantom domain distinguishes arithmetic words and digests. -/
inductive Domain where
  | uint | digest | word

structure Word256 (domain : Domain) where
  val : Nat
  bound : val < 2^256

abbrev U256 := Word256 .uint
abbrev Surface.Word := Word256 .word
abbrev Bytes32 := Word256 .digest

/-- A signed lane in a 256-bit EVM word. ABI widths are multiples of 8. -/
structure IntN (bits : Nat) where
  val : Nat
  bound : val < W

abbrev I256 := IntN 256
abbrev I128 := IntN 128

structure Address where
  val : Nat
  bound : val < 2^160

structure Fp (p : Nat) where
  val : Nat
  bound : val < p

structure CallArray (α : Type) where
  off : Nat
  len : Nat

end Tarn
