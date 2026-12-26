/- An `if` after another, after a write and after reads, as in a method that
   multiplies by one constant for each bit of a word. What such a method costs
   the kernel grows with its length. Where the link of a method left the kernel
   to look for the state or for a word at the end of each path, one more `if`
   doubled the time. -/
import Tarn.Tx.Dispatch

namespace Test.Tx.Chain
open Tarn hiding dispatch
open Tarn.Tx

storage! Book { a : U256, b : U256, c : U256, words : Mapping U256 U256 }

/-- `r` times `c` if `t` has `bit`. -/
def turn (t r : U256) (bit c : Nat) : Tx U256 :=
  if wand t.val bit = 0 then pure r else pure ⟨wmul r.val c,Nat.mod_lt _ (by decide)⟩

def turns (t r : U256) : Tx U256 := do
  let r ← turn t r 0x2 1234568
  let r ← turn t r 0x4 1234569
  let r ← turn t r 0x8 1234570
  let r ← turn t r 0x10 1234571
  let r ← turn t r 0x20 1234572
  let r ← turn t r 0x40 1234573
  let r ← turn t r 0x80 1234574
  let r ← turn t r 0x100 1234575
  let r ← turn t r 0x200 1234576
  let r ← turn t r 0x400 1234577
  let r ← turn t r 0x800 1234578
  let r ← turn t r 0x1000 1234579
  let r ← turn t r 0x2000 1234580
  let r ← turn t r 0x4000 1234581
  let r ← turn t r 0x8000 1234582
  let r ← turn t r 0x10000 1234583
  let r ← turn t r 0x20000 1234584
  turn t r 0x40000 1234585

@[external "written(uint256,uint256)"]
def written (p t : U256) : Tx Unit := do
  Book.a.set p
  Book.c.set (← turns t p)

@[external "logged(uint256,uint256)"]
def logged (p t : U256) : Tx Unit := do
  logWords [1,p.val] [t.val]
  Book.c.set (← turns t p)

/-- The log is of bytes of any length. -/
@[external "noted(bytes,uint256)"]
def noted (data : CallBytes) (t : U256) : Tx Unit := do
  logBytes [2] (encoded [.ofBytes (← data.bytes)])
  Book.c.set (← turns t t)

@[external "read(uint256)"]
def read (p : U256) : Tx Unit := do
  let t ← Book.words.get p
  let r ← Book.b.get
  Book.a.set r
  let u ← Book.words.get r
  Book.c.set (← turns u (← turns t r))

/-- The paths stand in an arm of the `if` before them, and the last test adds a
    constant that no one can count down to 0. -/
def least (t r : U256) (low high : I24) : Tx I24 := do
  if low = high then return low
  let x ← turns t r
  if (⟨wadd x.val (2^32-1),Nat.mod_lt _ (by decide)⟩ : U256) ≤ t then return high else return low

@[external "rounded(uint256,uint160,int24,int24)"]
def rounded (p t : U256) (low high : I24) : Tx Unit := do
  let x ← least t p low high
  Book.c.set ⟨x.val,x.bound⟩

set_option tarn.kernelHeartbeats 200000 in
tx_dispatch dispatch [written, logged, noted, read, rounded]

/-- info: 'Test.Tx.Chain.dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

end Test.Tx.Chain
