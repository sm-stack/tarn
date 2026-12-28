-- SPDX-License-Identifier: MIT
/- The opcodes by the names that Yul has for them, on U256: each is the
   operation of Tarn's model with the bound of its result, and nothing else.
   Solady writes its libraries in assembly, so the ports read like it. The
   three projects of this directory that use the file have the same copy. -/
import Tarn.Tx.Schema

namespace Solady
open Tarn Tarn.Tx

def add (x y : U256) : U256 := ⟨wadd x.val y.val,Nat.mod_lt _ (by decide)⟩
def sub (x y : U256) : U256 := ⟨wsub x.val y.val,Nat.mod_lt _ (by decide)⟩
def mul (x y : U256) : U256 := ⟨wmul x.val y.val,Nat.mod_lt _ (by decide)⟩

/-- 0 where `y` is 0, and so is `mod`. -/
def div (x y : U256) : U256 := ⟨wdiv x.val y.val,by
  unfold wdiv
  split
  · decide
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.bound⟩
def mod (x y : U256) : U256 := ⟨wmod x.val y.val,by
  unfold wmod
  split
  · decide
  · exact Nat.lt_of_le_of_lt (Nat.mod_le ..) x.bound⟩

/-- `x * y % d` without a wrap. -/
def mulmod (x y d : U256) : U256 := ⟨wmulmod x.val y.val d.val,by
  unfold wmulmod
  split
  · decide
  · exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))) d.bound⟩

/-- The quotient of two signed words, rounded to 0. -/
def sdiv (x y : U256) : U256 := ⟨sdivW x.val y.val,by
  unfold sdivW
  split
  · decide
  · exact Kernel.signed_lt ..⟩

/-! The amount of a shift comes first. -/

def shl (n x : U256) : U256 := ⟨wshl n.val x.val,by
  unfold wshl
  split
  · exact Nat.mod_lt _ (by decide)
  · decide⟩
def shr (n x : U256) : U256 := ⟨wshr n.val x.val,by
  unfold wshr
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.bound
  · decide⟩

/-- The shift of a signed word, which rounds down. -/
def sar (n x : U256) : U256 := ⟨sarW n.val x.val,Kernel.sarW_lt _ x.bound⟩

def and (x y : U256) : U256 := ⟨wand x.val y.val,Nat.and_lt_two_pow _ y.bound⟩
def or (x y : U256) : U256 := ⟨wor x.val y.val,Nat.or_lt_two_pow x.bound y.bound⟩
def xor (x y : U256) : U256 := ⟨wxor x.val y.val,Nat.xor_lt_two_pow x.bound y.bound⟩
def not (x : U256) : U256 := ⟨wnot x.val,by unfold wnot; omega⟩

/-! 1 if it holds, and 0 if not. -/

def lt (x y : U256) : U256 := ⟨wlt x.val y.val,by unfold wlt; split <;> decide⟩
def eq (x y : U256) : U256 := ⟨weq x.val y.val,by unfold weq; split <;> decide⟩
def iszero (x : U256) : U256 := ⟨wiszero x.val,by unfold wiszero; split <;> decide⟩

/-- Byte `i` from the high end, 0 past the last. -/
def byte (i x : U256) : U256 := ⟨wbyte i.val x.val,by
  unfold wbyte
  split
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  · decide⟩

/-- The zeros above the highest bit, 256 for the word 0. -/
def clz (x : U256) : U256 := ⟨wclz x.val,by
  unfold wclz clzW
  dsimp only
  split <;> omega⟩

-- The reader opens these where they are called.
tx_inline add
tx_inline sub
tx_inline mul
tx_inline div
tx_inline mod
tx_inline mulmod
tx_inline sdiv
tx_inline shl
tx_inline shr
tx_inline sar
tx_inline and
tx_inline or
tx_inline xor
tx_inline not
tx_inline lt
tx_inline eq
tx_inline iszero
tx_inline byte
tx_inline clz

end Solady
