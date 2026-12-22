import Tarn.Tx.Build

open Tarn.Tx.DAG

def sharing (depth : Nat) : Build (List Nat) := do
  let key ← node (.num 1)
  let mut x ← read (.slot key)
  for _ in [:depth] do
    x ← node (.op .mul [x,x])
  write key x
  return [x]

def diamonds (k : Nat) : Build (List Nat) := do
  for i in [:k] do
    let key ← node (.num i)
    let cond ← node (.word (32*i))
    let yes ← node (.num 1)
    let no ← node (.num 2)
    branch cond (write key yes) (write key no)
  let x ← read (.slot (← node (.num (k-1))))
  let key ← node (.num 42)
  write key x
  log x [key]
  return [x]

/-- Calls the first word on one side of a branch, and counts after it. -/
def notify : Build (List Nat) := do
  let to ← node (.op .and [← node (.word 0),← node (.num (2^160-1))])
  let cond ← node (.word 32)
  let gas ← node (.num 50000)
  let zero ← node (.num 0)
  let key ← node (.num 1)
  branch cond (do discard <| call to zero gas [cond]) (write (← node (.num 2)) cond)
  let x ← read (.slot key)
  let y ← node (.op .add [x,← node (.num 1)])
  write key y
  return [y]

/-- The size of the last reply after such a branch. No code has a proof: the
    paths to the join leave different buffers. -/
def staleSize : Build (List Nat) := do
  let to ← node (.op .and [← node (.word 0),← node (.num (2^160-1))])
  let cond ← node (.word 32)
  let gas ← node (.num 50000)
  let zero ← node (.num 0)
  discard <| call to zero gas []
  branch cond (do discard <| call to zero gas [cond]) (pure ())
  return [← read .retSize]

def increment : Build Unit := do
  let key ← node (.num 9)
  let x ← read (.slot key)
  write key (← node (.op .add [x,← node (.num 1)]))

def totals : Build (List Nat) := do
  let x ← read (.slot (← node (.num 9)))
  return [x,← node (.word 0)]

def nameWords : Build (List Nat) := do
  let n ← node (.word 0)
  write (← node (.num 10)) n
  return [n,← node (.num 32),← node (.num 4),← node (.num (0x5461726e * 2^224))]

def echoBytes : Build (List Nat) := do
  let n ← node (.word 0)
  let off ← node (.num 32)
  write (← node (.num 11)) n
  return [← node (.num 2),off,n,off,n]
