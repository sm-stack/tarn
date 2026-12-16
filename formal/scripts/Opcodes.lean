/-
Prints each opcode the model of `Evm.lean` reads, with the bytes its
instruction takes, a line each. `adder opcodes` prints the same of the
table `adder pack` reads a code by, and `make rules` requires the two to
be equal. A script: no theorem is about it, and no library module imports it.
-/
import Adder.Evm

def main : IO Unit :=
  for op in List.range 256 do
    match Adder.decode (op :: List.replicate 32 0) with
    | some (_, taken) => IO.println s!"{op} {taken}"
    | none => pure ()
