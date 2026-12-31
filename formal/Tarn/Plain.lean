/-
The arithmetic of a kernel written as an ordinary Lean function.

A word is a natural number, and each operation here is what it is in
arithmetic, with nothing of the kernel language in it. A theorem about a
kernel read from a function (`Read.lean`) has that function on its right-hand
side, so this file and the function are what the right-hand side means.
`Expr.lean` proves once that each operation is the instruction of the same
name in `WordOp.lean` (`un_eval`, `bin_eval`, `ter_eval`).

A kernel's field arithmetic is arithmetic modulo one number, its modulus:
`Mod.add m a b` and the rest take it first, and a function uses one modulus
throughout. `fadd`, `fmul`, `fneg`, `felt` and `entryAt` are those with the
BN254 scalar field's order `P` for `m`. The modulus need not be prime: what
is proved of the bytecode asks only that it be above 0 and below 2^256.

Words are meant below 2^256, as calldata words are and as every operation
here leaves them: `Read.lean` refuses a number that is not. A function that
may revert returns an `Outcome` (`Lang.lean`) and asks with `.require`. A
loop is `iterate`, whose state is a number or a tuple of numbers of any
kind. A function may take the call itself and read its data at an offset it
computes, its length and the value sent (`dataSize`, `callValue`), and
hash words (`keccak`) or bytes of words (`keccakOf`).
A function written with `do` returns `May` and raises a revert's bytes
with `throw`; it may take bytes of the data (`dataBytes`), the last bytes
of a word (`lowBytes`) and hash bytes (`keccakBytes`). The reader does not
read such a function yet.
An array of words is Lean's own `Array Nat`: `Array.replicate n v`,
`a[i]!` (0 past its end), `a.set! i v` (nothing past its end) and
`a.size`; `arrBytes` is what a hash takes of one.
Signed arithmetic is not defined here: a function that needs it is written
with `sdivW`, `smodW`, `sltW` and `sarW` of `Lang.lean`, and those four, with
`signed`, `isNeg` and `mag` there, are then read with this file.
-/
import Tarn.Lang

namespace Tarn

/-! ### Words: arithmetic modulo 2^256, as the EVM's -/

def wadd (a b : Nat) : Nat := (a + b) % 2 ^ 256

def wmul (a b : Nat) : Nat := (a * b) % 2 ^ 256

-- The constant first: Lean's kernel takes a sum apart by the size of a literal that comes second.
/-- `a - b`, wrapping below zero. -/
def wsub (a b : Nat) : Nat := (2 ^ 256 + a - b) % 2 ^ 256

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

/-- Leading zero bits in the low 256 bits, including 256 for zero. -/
def wclz (a : Nat) : Nat := clzW a

def wand (a b : Nat) : Nat := Nat.land a b

def wor (a b : Nat) : Nat := Nat.lor a b

def wxor (a b : Nat) : Nat := Nat.xor a b

/-- Every bit of a word flipped. -/
def wnot (a : Nat) : Nat := 2 ^ 256 - 1 - a

/-- `a` shifted left by `shift` bits within a word; 0 from 256 bits on. -/
def wshl (shift a : Nat) : Nat := if shift < 256 then (a * 2 ^ shift) % 2 ^ 256 else 0

/-- `a` shifted right by `shift` bits; 0 from 256 bits on. -/
def wshr (shift a : Nat) : Nat := if shift < 256 then a / 2 ^ shift else 0

/-- Byte `i` of `a`, byte 0 being the most significant; 0 from byte 32 on. -/
def wbyte (i a : Nat) : Nat := if i < 32 then a / 256 ^ (31 - i) % 256 else 0

/-! ### Arithmetic modulo `m`


An operand may be any word: it is read as its residue. `m` is the same
number wherever one function uses these. -/

namespace Mod

def add (m a b : Nat) : Nat := (a + b) % m

def mul (m a b : Nat) : Nat := (a * b) % m

/-- The residue `-a`. -/
def neg (m a : Nat) : Nat := (m - a % m) % m

/-- A word read as a residue. -/
def of (m a : Nat) : Nat := a % m

/-- The entry of a table of constants for the turn of a loop with `r` turns
    left, as a residue: `table[r - 1]`, so that the last turn reads the
    first entry. That holds while `r` is at most the table's length. Past it
    the entry is 0 up to the next power of two, and from there `r` wraps
    around: only the bits of `r` that `maskFor` keeps are read. -/
def entry (m : Nat) (table : List Nat) (r : Nat) : Nat :=
  match Nat.land r (maskFor table.length) with
  | 0 => 0
  | i + 1 => table.getD i 0 % m

end Mod

/-! ### The same modulo p, the BN254 scalar field's order -/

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

/-- A value, or the bytes the call reverts with: a function written with
    `do` raises them with `throw`. -/
abbrev May := Except (List Nat)

/-- What a function that returns words or reverts does, as an `Outcome`. -/
def Outcome.of : May (List Nat) → Outcome
  | .ok out => .returns out
  | .error data => .reverts data

/-! ### The call

A function may take the call itself, `cd : Call` (`Lang.lean`), before the
argument words: `cd o` is the word of its data at byte offset `o`, as
CALLDATALOAD reads it, zeros past the end of the data in a real call. -/

/-- The length of the call's data in bytes, as CALLDATASIZE leaves it. -/
def dataSize (cd : Call) : Nat := cd.size % 2 ^ 256

/-- The value sent with the call, as CALLVALUE leaves it. -/
def callValue (cd : Call) : Nat := cd.value % 2 ^ 256

/-- The hash of some words, as KECCAK256 leaves it: the hash the call's
    chain gives (`Chain`, in `Lang.lean`) of their bytes, thirty-two a word,
    big end first, one word after another. Nothing is assumed of that hash;
    on the EVM it is Keccak-256. -/
def keccak (cd : Call) (words : List Nat) : Nat := cd.hashWords words

/-- The hash of bytes of some words: of each part `(word, start, len)`, the
    `len` bytes of the word from its byte `start` on, byte 0 being the most
    significant, one part's after another's (`cutBytes`, in `Lang.lean`).
    `keccak cd [a, b]` hashes what `keccakOf cd [(a, 0, 32), (b, 0, 32)]`
    does. -/
def keccakOf (cd : Call) (parts : List (Nat × Nat × Nat)) : Nat :=
  cd.hashParts (parts.map (·.1)) (parts.map (·.2))

/-- The `n` bytes of a call's data from offset `o` on: zeros past the end
    of the data in a real call. -/
def dataBytes (cd : Call) (o n : Nat) : List Nat := bytesAt cd.data o n

/-- The last `n` bytes of a word, big end first: all of it for `n = 32`. -/
def lowBytes (n w : Nat) : List Nat := (wordBytes w).drop (32 - n)

/-- The hash of some bytes, as KECCAK256 leaves it: each is read as a byte,
    whatever number it is. -/
def keccakBytes (cd : Call) (bytes : List Nat) : Nat := cd.chain.hash (bytes.map (· % 256)) % 2 ^ 256

def precompileBytes (cd : Call) (p : Precompile) (input : List Nat) : Option (List Nat) :=
  cd.chain.precompile p (input.map (· % 256))

/-- Read a single pre-zeroed output word, including short successful returns. -/
def precompileWord (cd : Call) (p : Precompile) (input : List Nat) : Option Nat :=
  (precompileBytes cd p input).map fun out =>
    beNat ((out.take 32).map (· % 256) ++ List.replicate (32 - out.length) 0) 0

def modexpWord (cd : Call) (base exp mod : Nat) : Option Nat :=
  precompileWord cd .modexp ([32, 32, 32, base, exp, mod].flatMap wordBytes)

/-- Entries `start` to `start + count` of an array as bytes, each its
    last `width`, one entry's after another's: those there are, where
    the array is shorter. What `keccakBytes` takes of an array. -/
def arrBytes (a : Array Nat) (start count width : Nat) : List Nat :=
  ((a.toList.drop start).take count).flatMap (lowBytes width)

/-! ### A loop

    def pow (x n : Nat) : Nat := iterate n 1 fun _ acc => fmul acc x

The state is a number or a tuple of numbers, and so is each step's.
-/

/-- `step` applied `n` times, from `init`. Each application is told how many
    are left, itself included: the first is told `n`, the last 1. -/
def iterate {σ : Type} : Nat → σ → (Nat → σ → σ) → σ
  | 0, s, _ => s
  | n + 1, s, step => iterate n (step (n + 1) s) step

/-- `Mod.entry` modulo p: the entry of a table of constants for the turn
    with `r` turns left, `table[r - 1]` as a field element. -/
def entryAt (table : List Nat) (r : Nat) : Nat :=
  match Nat.land r (maskFor table.length) with
  | 0 => 0
  | i + 1 => table.getD i 0 % P

namespace Kernel

/-- Projection zero preserves the original one-word interface. Every positive
    lane k reads the zero-padded word at byte offset 32 * (k - 1) on success.
    The surface reader restricts explicit output lanes to 1–8. -/
def preAt (cd : Call) (p : Precompile) (input : List Nat) : Nat → Option Nat
  | 0 => precompileWord cd p input
  | k+1 => (precompileBytes cd p input).map fun bs => loadWord (fun i => bs.getD i 0) (32*k)

end Kernel

end Tarn
