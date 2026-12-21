import Tarn.Tx.Build

open Tarn.Tx.DAG

-- Transient state is carried across iterations and sampled on exit.
def bump : Build Unit := do
  let key ← node (.num 5)
  let x ← read (.temp key)
  write key (← node (.op .add [x,← node (.num 3)])) true

def sweep : Build (List Nat) := do
  let n ← read (.temp (← node (.num 5)))
  let size ← read .retSize
  let balance ← read .selfbalance
  write (← node (.num 6)) n
  return [n,size,balance]

def selectAmount : Build (List Nat) := do
  let key ← node (.num 12)
  let cond ← node (.word 0)
  let amount ← node (.word 32)
  let other ← node (.num 9)
  branch cond (write key amount) (write key other)
  let x ← read (.slot key)
  let y ← node (.op .add [x,← node (.num 1)])
  let dest ← node (.num 13)
  write dest y
  log y [key,dest]
  return [x,y]

def ticker : Build (List Nat) := do
  let x ← read (.slot (← node (.num 14)))
  return [← node (.num 3),← node (.num 32),← node (.num 2),x]

def mirror : Build (List Nat) := do
  let n ← read (.slot (← node (.num 15)))
  return [← node (.num 2),← node (.num 0),n,← node (.num 32),n]
