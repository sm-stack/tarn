import Tarn

open Tarn.Surface
open scoped Tarn.Surface.WordOps

def scaleCells (s : Array Nat) (k n bias : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := s
    for i in [0:n] do
      let value ← Pure.loadWord (i * k)
      let word ← Pure.loadWord 0
      let size ← Pure.calldataLength
      s[i % 8] := s[i % 8] + value + word + size + bias
    return s

def stamp (s : Array Nat) (x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := s
    s[0] := x * 2
    return s

def twice : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    -- Simplification leaves a literal offset outside the direct word
    -- encoding. The load must keep its read ID across the buffer fill.
    let offset := (loadWord 64 &&& 0) + 4294967296
    let bias := loadWord offset
    let seed := Array.replicate 8 0
    let s ← scaleCells seed 3 4 bias
    let s ← stamp s 7
    let s ← scaleCells s 5 6 bias
    return [s[1] + loadWord 64]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM twice)
plain_kernel dispatch
