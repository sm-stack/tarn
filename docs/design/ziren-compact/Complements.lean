/- Return seven trace-coordinate complements for the chip evaluation. -/
import Extension
open Adder Adder.Prelude E4

def verifyComplements (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 112
  return [minus 1 (E4.read cd 0), minus 1 (E4.read cd 16),
    minus 1 (E4.read cd 32), minus 1 (E4.read cd 48),
    minus 1 (E4.read cd 64), minus 1 (E4.read cd 80),
    minus 1 (E4.read cd 96)]
