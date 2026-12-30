/- A zero loop with its start, count and suffix independently changed. -/
import Tarn.Tx.Cfg
import Tarn.Tx.Marking

namespace Test.Tx.ZeroWords
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

private def g : Nodes :=
  [.num 64,.num 3,.num 0,.wvar 3,.num 5,.op .shl [4,3],.op .add [5,0],.num 32,.op .add [6,7]]
private def w : Witness := ⟨g,List.range g.length,[],[],[],[]⟩
private def h : Head := ⟨3,2,0,0,1,[],[],false⟩
private def body := Grow.put 2 8 (.next [] [])
private def code := [0x81,0x60,5,0x1b,0x90,0x61,0xff,0xff,0x90,0x39]
private def start := cut 0 [.is 0,.is 1]
private def runtime (suffix : Nat) : Way :=
  {suffix := some suffix,go := some,join := fun _ => none,bad := fun _ _ => false}
private def accepts (bs : List Nat) (o : Way) (p := body) (s := start) :=
  (zeroLoop g w bs 64 o h 6 (.words 8) p ⟨none,65,[]⟩ [] {top := 0} 65 s).isSome

-- The literal count survives in the block state alongside scratch words.
private def placed :=
  (zeroCopy g w code (some 0) 64 {top := 0} h start).map (·.mem) |>.getD []
example : fixedTable placed = some (64,3) ∧ tableScratch placed = [] := by decide +kernel
example : fixedTable (Seg.word 32 (.lit 1) :: placed) = some (64,3) ∧
    fixedTable (Seg.word 33 (.lit 1) :: placed) = none := by decide +kernel
example : allocation (g.set 1 (.word 4)) 64 0 1 = none ∧ allocation g 32 0 1 = none := by decide +kernel

-- The bound includes the instructions, the image and immutable words.
example : accepts code (runtime (65535 - code.length)) = true := by decide +kernel
example : accepts code (runtime (65536 - code.length)) = false := by decide +kernel
example : accepts (code.set 6 0 |>.set 7 9) (runtime 0) = false := by decide +kernel
example : accepts [0x81,0x60,5,0x1b,0x90,0x62,0xff,0xff,0xff,0x90,0x39] (runtime 65536) = true := by decide +kernel

-- Replacing the joins in a region preserves both lengths. At the boundary
-- one extra image byte or one extra immutable word invalidates the copy.
private def account (image data : Nat) : Layout :=
  ({entry := start,joins := some .nil} : Info).layout (layout [] [] image [] (some data))
private def fits (image data : Nat) :=
  accepts code {runtime 0 with suffix := ((account image data).way w code 64).suffix}

example : fits 65493 32 = true := by decide +kernel
example : fits 65494 32 = false := by decide +kernel
example : fits 65493 64 = false := by decide +kernel
example : ¬ FitsData (account 26 32).data (32*2) := by decide +kernel

-- A word from calldata needs a bound before it can be scaled by 32.
example : (zeroLoop (g.set 1 (.word 0)) w code 64 (runtime 0) h 6 (.words 8) body
    ⟨none,65,[]⟩ [] {top := 0} 65 start).isSome = false := by decide +kernel

-- Wrong stride, count, destination and source word. No other effect is allowed.
example : accepts (code.set 2 4) (runtime 0) = false := by decide +kernel
example : accepts code (runtime 0) body (cut 0 [.is 0,.is 2]) = false := by decide +kernel
example : accepts code (runtime 0) body (cut 0 [.is 1,.is 1]) = false := by decide +kernel
example : accepts code (runtime 0) (.put 1 8 (.next [] [])) = false := by decide +kernel
example : accepts code (runtime 0) (.write false 1 2 body) = false := by decide +kernel

-- A constructor can be followed by arbitrary arguments. Marking changes code.
example : accepts code {(runtime 0) with suffix := none} = false := by decide +kernel
example : EVM.marks code 0 0 = false := by decide +kernel
example : EVM.marks (code.set 9 0x52) 0 0 = true := by decide +kernel

end Test.Tx.ZeroWords
