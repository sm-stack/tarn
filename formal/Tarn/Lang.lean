/-
Core call, chain, word, and outcome definitions shared by `Evm.lean`,
`Plain.lean`, and `Core.lean`.

A call's data is bytes: `Call.data` has one at every offset, and a word of
it is the 32 from an offset on, big end first (`Call.word`, which `cd o`
is). A read is total, as the EVM's is: nothing here says which offsets are
within the data.

The hash is no function defined here. A call runs on a chain (`Chain`),
which gives the hash of any bytes, and a contract's meaning takes whatever
function that is: every theorem holds for every hash function. On the EVM
it is Keccak-256.

The internal kernel graph IR (`Op`, `Node`, `Loops`, `evalNode`, `Compiled`,
`outcomeOf`) lives separately in `Tarn/IR.lean`.
-/

namespace Tarn

/-- The BN254 scalar field's order: the modulus of a kernel that names none. -/
def P : Nat := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

/-- Words are the numbers below this. -/
def W : Nat := 2 ^ 256

/-! A word read as a signed number is in two's complement: negative from
    2^255 up, where it stands for itself minus 2^256. -/

def isNeg (x : Nat) : Bool := decide (2 ^ 255 ≤ x)

/-- The magnitude of a word read as a signed number. -/
def mag (x : Nat) : Nat := if 2 ^ 255 ≤ x then W - x else x

/-- The word for a magnitude and a sign. -/
def signed (negative : Bool) (m : Nat) : Nat := if negative then (W - m % W) % W else m % W

/-- Signed quotient, rounded toward zero; 0 where `y` is zero. -/
def sdivW (x y : Nat) : Nat := if y = 0 then 0 else signed (isNeg x != isNeg y) (mag x / mag y)

/-- Signed remainder, with the sign of `x`; 0 where `y` is zero. -/
def smodW (x y : Nat) : Nat := if y = 0 then 0 else signed (isNeg x) (mag x % mag y)

/-- 1 where `x` is below `y` as signed numbers, 0 where it is not. -/
def sltW (x y : Nat) : Nat :=
  if isNeg x = isNeg y then (if x < y then 1 else 0) else (if isNeg x = true then 1 else 0)

/-- `x` shifted right by `s` bits as a signed number: the sign fills in. -/
def sarW (s x : Nat) : Nat :=
  if 2 ^ 255 ≤ x then (if s < 256 then W - 1 - (W - 1 - x) / 2 ^ s else W - 1)
  else (if s < 256 then x / 2 ^ s else 0)

/-- EIP-7939 counts leading zero bits of the low word. -/
def clzW (x : Nat) : Nat :=
  let w := x % W
  if w = 0 then 256 else 255 - w.log2

/-- The least 2^k - 1 that is at least `n`. -/
def maskFor (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, m => m
    | fuel + 1, m => if n ≤ m then m else go fuel (2 * m + 1)

/-- Pure stateless precompiles on Osaka. -/
inductive Precompile where
  | ecRecover
  | sha256
  | ripemd160
  | identity
  | modexp
  | bn254Add
  | bn254Mul
  | bn254Pairing
  | blake2f
  | kzgPointEval
  | bls12G1Add
  | bls12G1Msm
  | bls12G2Add
  | bls12G2Msm
  | bls12Pairing
  | bls12MapFpToG1
  | bls12MapFp2ToG2
  | p256Verify
  deriving DecidableEq, Repr

def Precompile.ofAddr : Nat → Option Precompile
  | 1 => some .ecRecover
  | 2 => some .sha256
  | 3 => some .ripemd160
  | 4 => some .identity
  | 5 => some .modexp
  | 6 => some .bn254Add
  | 7 => some .bn254Mul
  | 8 => some .bn254Pairing
  | 9 => some .blake2f
  | 10 => some .kzgPointEval
  | 11 => some .bls12G1Add
  | 12 => some .bls12G1Msm
  | 13 => some .bls12G2Add
  | 14 => some .bls12G2Msm
  | 15 => some .bls12Pairing
  | 16 => some .bls12MapFpToG1
  | 17 => some .bls12MapFp2ToG2
  | 0x100 => some .p256Verify
  | _ => none

/-- What the chain computes for a call, whoever makes it: the hash of some
    bytes. Nothing is asked of the function, so what is proved holds for
    any; the EVM's is Keccak-256. What a precompile computes belongs here
    too. -/
structure Chain where
  hash : List Nat → Nat
  precompile : Precompile → List Nat → Option (List Nat) := fun _ _ => none
  /-- The code of the accounts that the chain knows. `[]` says nothing of
      an account, and not that it has none. -/
  codeAt : Nat → List Nat := fun _ => []

/-- Big-endian bytes as a number. -/
def beNat : List Nat → Nat → Nat
  | [], acc => acc
  | b :: bs, acc => beNat bs (acc * 256 + b)

/-- The `n` bytes from offset `o` on, where `bytes` gives what lies at each
    offset: each is read as a byte, whatever number it is. -/
def bytesAt (bytes : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | o, n + 1 => bytes o % 256 :: bytesAt bytes (o + 1) n

/-- The word that the 32 bytes from offset `o` on make, big end first. -/
def loadWord (bytes : Nat → Nat) (o : Nat) : Nat := beNat (bytesAt bytes o 32) 0

/-- `n` words of memory from offset `off` on. -/
def readWords (mem : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | off, n + 1 => loadWord mem off :: readWords mem (off + 32) n

/-- `len` bytes of `n`, least significant first. -/
def bytesRev : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, n => n % 256 :: bytesRev len (n / 256)

/-- A big-endian number of `len` bytes as a byte list. -/
def bytesOf (len n : Nat) : List Nat := (bytesRev len n).reverse

/-- The bytes of some words, 32 each. -/
def wordsBytes : List Nat → List Nat
  | [] => []
  | w :: ws => bytesOf 32 w ++ wordsBytes ws

/-- What a call brings: its data, a byte at each offset, the length of that
    data in bytes, and the value sent with it; and the chain it runs on.
    `cd o` is the word of the data at offset `o`: the 32 bytes from there. -/
structure Call where
  data : Nat → Nat
  size : Nat
  value : Nat
  chain : Chain

/-- The word of a call's data at an offset, as CALLDATALOAD reads it. -/
def Call.word (cd : Call) (o : Nat) : Nat := loadWord cd.data o

instance : CoeFun Call (fun _ => Nat → Nat) := ⟨Call.word⟩

/-- The thirty-two bytes of a word, as the ABI writes it. -/
def wordBytes (n : Nat) : List Nat := (List.range 32).map fun i => n / 256 ^ (31 - i) % 256

/-- The hash of some words, as KECCAK256 leaves it: the chain's hash of
    their bytes, thirty-two a word and one word after another, as a word. -/
def Call.hashWords (cd : Call) (words : List Nat) : Nat := cd.chain.hash (words.flatMap wordBytes) % W

/-- The bytes of some words that a list of cuts names: of each word, in
    order, `len` bytes from its byte `start` on. A cut that runs past byte
    31 gives the bytes there are; words and cuts are taken in pairs, and
    what is left of the longer list is ignored. -/
def cutBytes : List Nat → List (Nat × Nat) → List Nat
  | w :: ws, (start, len) :: cuts => ((wordBytes w).drop start).take len ++ cutBytes ws cuts
  | _, _ => []

/-- The hash of such bytes, as KECCAK256 leaves it. -/
def Call.hashParts (cd : Call) (words : List Nat) (cuts : List (Nat × Nat)) : Nat :=
  cd.chain.hash (cutBytes words cuts) % W

/-- What a call does: aligned successes use words, other successes and reverts use bytes. -/
inductive Outcome where
  | returns (out : List Nat)
  | raw (data : List Nat)
  | reverts (data : List Nat)

/-- The four bytes of a selector. -/
def selectorBytes (s : Nat) : List Nat := [s / 2 ^ 24 % 256, s / 2 ^ 16 % 256, s / 2 ^ 8 % 256, s % 256]

end Tarn
