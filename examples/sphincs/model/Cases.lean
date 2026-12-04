/-
The model of `Evm.lean` on short codes assembled by hand, to be run beside
revm: the ways through memory that no artifact takes yet. A store that is
not at a multiple of 32 and overlaps another, a load of what was never
written, a hash that starts inside a word and has a length that is no
multiple of 32, a copy of code at such a place and past the code's end, a
revert of such a length, a calldata word that runs past the data, a byte
stored, bytes of the data copied, and a byte taken from a word.

  lake env lean --run Cases.lean

prints a line for each case: its name, the code, the call's data, and what
the model says the call does, as `evmrun call` writes it without the gas.
`make -C .. model` runs each code in revm and compares.

The model's hash is a parameter. Here it is EthLib's Keccak-256, computed
in Lean (`../spec`), so that the bytes hashed, their order and the word the
digest is read as are compared with the EVM's too. Nothing here is proved
or trusted: a difference would be a fault of `Evm.lean` to report.
-/
import Adder.Evm
import EthLib.Cryptography.Hash.Keccak

open Adder

/-- The chain whose hash is Keccak-256: the digest's bytes as a word, big
    end first. -/
def keccakChain : Chain where
  hash bytes :=
    let digest := EthLib.Cryptography.Hash.Keccak.keccak256 (ByteArray.mk (bytes.map UInt8.ofNat).toArray)
    beNat (digest.toList.map (·.toNat)) 0

/-- PUSH of `n` bytes. -/
def push (n v : Nat) : List Nat := (0x5f + n) :: bytesOf n v

def MSTORE := [0x52]
def MSTORE8 := [0x53]
def CALLDATACOPY := [0x37]
def BYTE := [0x1a]
def MLOAD := [0x51]
def KECCAK256 := [0x20]
def CODECOPY := [0x39]
def CALLDATALOAD := [0x35]
def CALLDATASIZE := [0x36]
def RETURN := [0xf3]
def REVERT := [0xfd]

/-- Two words whose every byte differs from its neighbours. -/
def A : Nat := beNat ((List.range 32).map (· + 1)) 0
def B : Nat := beNat ((List.range 32).map (0xa1 + ·)) 0

/-- MSTORE of the word `v` at `o`, and RETURN of `len` bytes from `o`. -/
def store (o v : Nat) : List Nat := push 32 v ++ push 2 o ++ MSTORE
def give (o len : Nat) : List Nat := push 2 len ++ push 2 o ++ RETURN

/-- A case: its name, its code and the call's data. -/
def cases : List (String × List Nat × List Nat) := [
  -- B over the middle of A and of the word after it.
  ("store-overlap", store 0 A ++ store 13 B ++ give 0 96, [0]),
  -- The same, and a load across the three stretches, kept and returned.
  ("load-overlap", store 0 A ++ store 13 B ++ push 1 7 ++ MLOAD ++ push 1 96 ++ MSTORE ++ give 96 32, [0]),
  -- A store over the end of an earlier one, the later bytes winning.
  ("store-twice", store 31 A ++ store 1 B ++ store 32 A ++ store 47 B ++ give 0 96, [0]),
  -- Nothing written: zero.
  ("load-unwritten", push 2 0x0123 ++ MLOAD ++ push 1 0 ++ MSTORE ++ give 0 32, [0]),
  -- Half written, half not.
  ("load-half", store 0 A ++ push 1 17 ++ MLOAD ++ push 1 64 ++ MSTORE ++ give 64 32, [0]),
  -- A return that starts inside a word.
  ("return-inside", store 0 A ++ store 32 B ++ give 5 64, [0]),
  -- 48 bytes from the sixth of a word on.
  ("hash-inside", store 0 A ++ store 32 B ++ push 1 48 ++ push 1 5 ++ KECCAK256 ++ push 1 128 ++ MSTORE ++ give 128 32,
    [0]),
  -- One byte, the last of a word.
  ("hash-byte", store 0 A ++ push 1 1 ++ push 1 31 ++ KECCAK256 ++ push 1 64 ++ MSTORE ++ give 64 32, [0]),
  -- No byte.
  ("hash-none", store 0 A ++ push 1 0 ++ push 1 9 ++ KECCAK256 ++ push 1 64 ++ MSTORE ++ give 64 32, [0]),
  -- Seven bytes never written.
  ("hash-unwritten", push 1 7 ++ push 1 3 ++ KECCAK256 ++ push 1 64 ++ MSTORE ++ give 64 32, [0]),
  -- 137 bytes, one more than Keccak-256 takes at a time, over stores that overlap.
  ("hash-long", store 0 A ++ store 32 B ++ store 64 A ++ store 77 B ++ store 109 A ++ store 130 B ++
    push 1 137 ++ push 1 1 ++ KECCAK256 ++ push 2 256 ++ MSTORE ++ give 256 32, [0]),
  -- The hash of two calldata words stored askew, as a word again.
  ("hash-data", push 1 0 ++ CALLDATALOAD ++ push 1 3 ++ MSTORE ++ push 1 32 ++ CALLDATALOAD ++ push 1 35 ++ MSTORE ++
    push 1 64 ++ push 1 3 ++ KECCAK256 ++ push 1 0 ++ MSTORE ++ give 0 32,
    bytesOf 32 B ++ bytesOf 32 A),
  -- 21 bytes of the code from its second, put at the fourth of memory.
  ("copy-askew", store 0 A ++ store 32 B ++ push 1 21 ++ push 1 1 ++ push 1 3 ++ CODECOPY ++ give 0 64, [0]),
  -- 40 bytes from 10 before the code's end: zeros after the code.
  ("copy-past", store 0 A ++ store 32 B ++ store 64 A ++ push 1 40 ++ push 1 115 ++ push 1 45 ++ CODECOPY ++
    give 0 96, [0]),
  -- From beyond the code altogether, and no byte at all.
  ("copy-beyond", store 0 A ++ push 1 9 ++ push 2 5000 ++ push 1 11 ++ CODECOPY ++
    push 1 0 ++ push 1 2 ++ push 1 30 ++ CODECOPY ++ give 0 32, [0]),
  -- Seven bytes across the end of a word.
  ("revert-odd", store 0 A ++ store 32 B ++ push 1 7 ++ push 1 29 ++ REVERT, [0]),
  -- 33 bytes over a store that overlaps.
  ("revert-overlap", store 0 A ++ store 13 B ++ push 1 33 ++ push 1 2 ++ REVERT, [0]),
  -- Five bytes never written, and none.
  ("revert-unwritten", push 1 5 ++ push 1 100 ++ REVERT, [0]),
  ("revert-none", store 0 A ++ push 1 0 ++ push 1 3 ++ REVERT, [0]),
  -- The low byte of a word over the last byte of another, and one in memory never written.
  ("byte-stored", store 0 A ++ push 2 0x1ab ++ push 1 31 ++ MSTORE8 ++ push 1 0x77 ++ push 1 40 ++ MSTORE8 ++ give 0 64, [0]),
  -- 16 bytes of the data from its fourth, put at the sixth of memory over a word.
  ("data-copied", store 0 A ++ push 1 16 ++ push 1 3 ++ push 1 5 ++ CALLDATACOPY ++ give 0 32,
    (List.range 40).map (0xc0 + ·)),
  -- 20 bytes from 10 before the data's end: zeros after it. Then no byte at all.
  ("data-copied-past", store 0 A ++ store 32 B ++ push 1 20 ++ push 1 30 ++ push 1 40 ++ CALLDATACOPY ++
    push 1 0 ++ push 1 2 ++ push 1 7 ++ CALLDATACOPY ++ give 0 64, (List.range 40).map (0xc0 + ·)),
  -- The first byte of a word, its last, and none from byte 32 on.
  ("byte-of", push 32 A ++ push 1 0 ++ BYTE ++ push 1 0 ++ MSTORE ++ push 32 A ++ push 1 31 ++ BYTE ++ push 1 32 ++ MSTORE ++
    push 32 A ++ push 1 32 ++ BYTE ++ push 1 64 ++ MSTORE ++ push 32 A ++ push 32 B ++ BYTE ++ push 1 96 ++ MSTORE ++
    give 0 128, [0]),
  -- A step of a chain as the verifier lays it out: a word, one byte over its last, a
  -- word of zeros, a word whose second half lies past what is hashed, and 48 bytes.
  ("hash-step", store 0 A ++ push 1 0x41 ++ push 1 31 ++ MSTORE8 ++ store 32 0 ++ store 40 B ++
    push 1 48 ++ push 1 8 ++ KECCAK256 ++ push 1 128 ++ MSTORE ++ give 128 32, [0]),
  -- A calldata word that starts inside the data and runs past its end, and the data's length.
  ("data-past", push 1 3 ++ CALLDATALOAD ++ push 1 0 ++ MSTORE ++ CALLDATASIZE ++ push 1 32 ++ MSTORE ++
    push 1 200 ++ CALLDATALOAD ++ push 1 64 ++ MSTORE ++ give 0 96,
    [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa])]

def hex (bytes : List Nat) : String :=
  String.ofList (bytes.flatMap fun b => (Nat.toDigits 16 (b / 16 % 16)) ++ Nat.toDigits 16 (b % 16))

def main : IO UInt32 := do
  for (name, code, data) in cases do
    let cd : Call := ⟨fun k => data.getD k 0, data.length, 0, keccakChain⟩
    let said := match exec cd code 1000 ⟨0, [], fun _ => 0⟩ with
      | some (.returns words) => s!"ret={hex (wordsBytes words)} err=none"
      | some (.reverts bytes) => s!"ret={hex bytes} err=execution reverted"
      | none => "the model fails"
    IO.println s!"{name} {hex code} {hex data} {said}"
  return 0
