/- Seven changes to the code of tests/permit around its closed call of
   ecrecover, each of which could answer for a signature that was not checked
   or leave the code. The kernel refuses each with the table of the honest
   code. `mutants.sh` runs `main` and gives each to `tarn audit --ethlib`,
   which has to find no table and say why. -/
import EthlibAudit

open Osaka.Tx

/-- PUSH1 1, PUSH0, NOT, STATICCALL: address 1 and the gas `W - 1`. -/
def call : List Nat := [0x60,1,0x5f,0x19,0xfa]

def find : List Nat → Nat → Nat
  | [], n => n
  | b :: l, n => bif (b :: l).take 5 == call then n else find l (n+1)

def code : List Nat := Verified.code
def place : Nat := find code 0

-- Behind the call: PUSH2 and JUMPI past PUSH0, PUSH0, REVERT.
example : let l := code.drop place
    (l.take 6,(l.drop 8).take 5) = (call ++ [0x61],[0x57,0x5f,0x5f,0xfd,0x5b]) := by decide +kernel

/-- What is wrong, the code, and what the audit is to say of it. -/
def mutants : List (String × List Nat × String) :=
  let set n b := code.set (place + n) b
  let doomed := "with the status 0 of a closed STATICCALL the code does more than revert"
  [("a call of address 2",set 1 2,"a closed STATICCALL of another address than 1"),
   ("the gas that is left",set 3 0x5a,"a STATICCALL whose gas is no constant"),
   ("a branch into no JUMPDEST",set 7 (code.getD (place + 7) 0 + 1),"a jump whose destination is no constant inside the code"),
   ("the status ignored",set 8 0x56,doomed),
   ("a revert with data",set 9 0x36,doomed),
   ("RETURN for REVERT",set 11 0xf3,doomed),
   ("the last byte gone",code.dropLast,"the end of the code falls through")]

example : flowCode EthlibAudit.labels false code = true := EthlibAudit.scanned
example : mutants.map (flowCode EthlibAudit.labels false ·.2.1) = List.replicate 7 false := by decide +kernel

def main : IO Unit := do
  let digits (b : Nat) := [b / 16,b % 16].map Nat.digitChar
  for (name,bytes,says) in mutants do
    IO.println s!"{String.ofList (bytes.flatMap digits)}|{name}|{says}"
