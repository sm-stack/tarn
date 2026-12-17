import Adder.Prelude
open Adder Adder.Prelude

error! InvalidProof()

structure Totals where
  sum : Word
  product : Word

@[internal] def step (p : Totals) : May Totals := kernel_do
  require! (0 < p.sum)
  if p.product = 0 then revert! InvalidProof
  return ⟨wadd p.sum p.product, wmul p.sum p.product⟩

@[external "totals(uint256,uint256)(uint256,uint256)"]
def totals (a b : Word) : May Totals := kernel_do
  let first ← step ⟨a,b⟩
  step first
