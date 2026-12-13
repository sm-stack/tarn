import Extension
open Adder Adder.Prelude E4

-- Eight ten-bit selectors address pairs of five-dimensional bases.
@[plain_fn] def entryAt (cd : Call) (pair : Word) :=
  mul (cd (32+32*(pair &&& 31))) (cd (1056+32*((pair >>> 5) &&& 31)))

def verifyJoin (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 2080
  let x := cd 0
  return [entryAt cd x,entryAt cd (x >>> 10),entryAt cd (x >>> 20),
          entryAt cd (x >>> 30),entryAt cd (x >>> 40),entryAt cd (x >>> 50),
          entryAt cd (x >>> 60),entryAt cd (x >>> 70)]
