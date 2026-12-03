/-
The arithmetic of a kernel written as an ordinary Lean function.

A word is a natural number, and each operation here is what it is in
arithmetic, with nothing of the kernel language in it. A theorem about a
kernel read from a function (`Read.lean`) has that function on its right-hand
side, so this file and the function are what the right-hand side means.
`Expr.lean` proves once that each operation is the instruction of the same
name in `Lang.lean` (`un_eval`, `bin_eval`, `ter_eval`).

Words are meant below 2^256, as calldata words are and as every operation
here leaves them: `Read.lean` refuses a number that is not. A function that
may revert returns an `Outcome` (`Lang.lean`) and asks with `.require`. A
loop is `iterate`, on a number of turns that is an argument.
Not here: signed arithmetic.
-/
import Adder.Lang

namespace Adder

/-! ### Words: arithmetic modulo 2^256, as the EVM's -/

def wadd (a b : Nat) : Nat := (a + b) % 2 ^ 256

def wmul (a b : Nat) : Nat := (a * b) % 2 ^ 256

/-- `a - b`, wrapping below zero. -/
def wsub (a b : Nat) : Nat := (a + 2 ^ 256 - b) % 2 ^ 256

/-- The quotient, and 0 by zero. -/
def wdiv (a b : Nat) : Nat := if b = 0 then 0 else a / b

/-- The remainder, and 0 by zero. -/
def wmod (a b : Nat) : Nat := if b = 0 then 0 else a % b

/-- `(a + b) % n` with the sum in full, and 0 modulo zero. -/
def waddmod (a b n : Nat) : Nat := if n = 0 then 0 else (a + b) % n

/-- `(a * b) % n` with the product in full, and 0 modulo zero. -/
def wmulmod (a b n : Nat) : Nat := if n = 0 then 0 else (a * b) % n

def wexp (a b : Nat) : Nat := (a ^ b) % 2 ^ 256

/-- 1 where `a < b`, else 0. -/
def wlt (a b : Nat) : Nat := if a < b then 1 else 0

/-- 1 where `a = b`, else 0. -/
def weq (a b : Nat) : Nat := if a = b then 1 else 0

/-- 1 where `a` is zero, else 0. -/
def wiszero (a : Nat) : Nat := if a = 0 then 1 else 0

def wand (a b : Nat) : Nat := Nat.land a b

def wor (a b : Nat) : Nat := Nat.lor a b

def wxor (a b : Nat) : Nat := Nat.xor a b

/-- Every bit of a word flipped. -/
def wnot (a : Nat) : Nat := 2 ^ 256 - 1 - a

/-- `a` shifted left by `shift` bits within a word; 0 from 256 bits on. -/
def wshl (shift a : Nat) : Nat := if shift < 256 then (a * 2 ^ shift) % 2 ^ 256 else 0

/-- `a` shifted right by `shift` bits; 0 from 256 bits on. -/
def wshr (shift a : Nat) : Nat := if shift < 256 then a / 2 ^ shift else 0

/-! ### Field elements: arithmetic modulo p, the BN254 scalar field's order

An operand may be any word: it is read as its residue. -/

def fadd (a b : Nat) : Nat := (a + b) % P

def fmul (a b : Nat) : Nat := (a * b) % P

/-- The residue `-a`. -/
def fneg (a : Nat) : Nat := (P - a % P) % P

/-- A word read as a field element: its residue. -/
def felt (a : Nat) : Nat := a % P

/-! ### A choice -/

/-- `x` where `c` is not zero, `y` where it is. -/
def choose (c x y : Nat) : Nat := if c = 0 then y else x

/-! ### Requirements

A function that may revert ends in `.returns` and asks before it:

    .require (wlt a b) [] <|
    .returns [wsub b a]
-/

/-- `rest`, unless `c` is zero: then the call reverts with the bytes `data`. -/
def Outcome.require (c : Nat) (data : List Nat) (rest : Outcome) : Outcome :=
  if c = 0 then .reverts data else rest

/-- The same, reverting with a Solidity custom error that takes no
    arguments: the four bytes of its selector `error`. -/
def Outcome.requireElse (c error : Nat) (rest : Outcome) : Outcome :=
  .require c (selectorBytes error) rest

/-- The same, reverting as Solidity does where one of its own checks fails:
    with `Panic(uint256)` and this code. -/
def Outcome.requirePanic (c code : Nat) (rest : Outcome) : Outcome :=
  .require c (selectorBytes 0x4e487b71 ++ wordBytes code) rest

/-! ### A loop

    def pow (x n : Nat) : Nat := iterate n 1 fun _ acc => fmul acc x

The state is a field element or a tuple of them, and so is each step's.
-/

/-- `step` applied `n` times, from `init`. Each application is told how many
    are left, itself included: the first is told `n`, the last 1. -/
def iterate {σ : Type} : Nat → σ → (Nat → σ → σ) → σ
  | 0, s, _ => s
  | n + 1, s, step => iterate n (step (n + 1) s) step

/-- The entry of a table of constants for the turn with `r` turns left, as a
    field element: `table[r - 1]`, so that the last turn reads the first
    entry. That holds while `r` is at most the table's length. Past it the
    entry is 0 up to the next power of two, and from there `r` wraps around:
    only the bits of `r` that `maskFor` keeps are read. -/
def entryAt (table : List Nat) (r : Nat) : Nat :=
  match Nat.land r (maskFor table.length) with
  | 0 => 0
  | i + 1 => table.getD i 0 % P

end Adder
