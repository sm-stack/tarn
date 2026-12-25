/- The order in which the generator tries the head states of a loop. It is
   compared with a list of all of them, sorted. That each is then checked is
   in the projects with a loop: tests/ticks/carried has eight words. -/
import Tarn.Tx.Generate

namespace Test.Tx.Heads
open Tarn Tarn.Tx.DAG Tarn.Kernel

/-- A stack from the bottom up, each slot with the words that it can be. -/
private abbrev Slots := List (List Nat)

private def slots (s : Slots) : List (Tag × List (Nat × Tag)) :=
  s.zipIdx.map fun (names,i) => (.lit i,names.map fun j => (j,.is j))

/-- The first `n` head states that are asked for. -/
private def first (n : Nat) (s : Slots) (ids : List Nat) : List (List Tag) := Id.run do
  let mut left := Heads.from (slots s) ids
  let mut out := []
  for _ in [:n] do
    let some (tags,more) := Heads.next left | break
    left := more
    out := tags :: out
  return out.reverse

/-- Each slot without a word, and then with each that is not taken yet, the last
    one first. -/
private def every : List (Tag × List (Nat × Tag)) → List Nat → List (List Tag)
  | [],_ => [[]]
  | (a,names)::rest,ids =>
    (every rest ids).map (a::·) ++
      (names.filter (ids.contains ·.1)).reverse.flatMap fun (i,t) => (every rest (ids.erase i)).map (t::·)

private def named (tags : List Tag) : Nat := (tags.filter fun | .is _ => true | _ => false).length

/-- All of them come, each once, those with the most words first and in the
    order of the list where they have as many. -/
private def sorted (s : Slots) (ids : List Nat) : Bool :=
  let all := (every (slots s) ids).map List.reverse
  first (all.length+1) s ids == all.mergeSort fun x y => decide (named y ≤ named x)

#guard sorted [] [] && sorted [] [0] && sorted [[]] [0] && sorted [[0]] [0]
#guard sorted [[0],[0,1],[1]] [0,1]
-- Two words that start alike, and copies of them that stay.
#guard sorted [[0,1],[],[0,1],[2],[0,1]] [0,1,2]
#guard sorted [[0,1,2],[3],[0,1,2],[3,4],[0,1,2],[4]] [0,1,2,3,4]
-- The slot that the first word could take is the only one of the second.
#guard sorted [[1,0],[0],[2,1]] [0,1,2] && sorted [[0,1],[0]] [1,0]
-- More words than slots, and a word that no slot has.
#guard sorted [[0,1,2,3]] [0,1,2,3] && sorted [[0],[0]] [0,1]

/-! Sixteen words over thirty slots. A list of them all has more than 10^10, so
this ends only where they are made one by one. -/

/-- Eight pairs of words that start alike, each pair in three slots or four. -/
private def swap : Slots := (List.range 8 ++ List.range 8 ++ List.range 14).map fun i => [2*(i%8),2*(i%8)+1]
#guard (first 3 swap (List.range 16)).map named == [16,16,16]
-- No slot is left for the last word: the most is one less, and that comes first.
#guard (first 1 swap (List.range 17)).map named == [16]
#guard (first 1 (List.replicate 30 [0,1,2]) (List.range 16)).map named == [3]

/-! ### A loop that has none

`n` words that all start as zero, over `n` slots, and STOP where the test of
the loop should be. Each order of the words is a head state, and none leads on. -/

private def stuck (n : Nat) : String :=
  let js := (List.range (n-1)).map (· + 6)
  let g : Nodes := [.num 0,.num 1,.num 3,.wvar 3,.op .add [3,1],.op .lt [3,2]] ++ js.map .wvar
  let tags : List Tag := [.lit 0,.lit 1,.lit 3,.is 3,.is 4,.is 5] ++ js.map .is
  let own := List.range g.length
  let w : Witness := ⟨g,own,g,own,(tags.zip g).mapIdx fun i (t,nd) =>
    .node ⟨i,t,match nd with | .op _ xs => xs | _ => []⟩,own⟩
  let h : Head := {i := 3,start := 0,test := 5,up := 4,count := 2,js,xs := js.map fun _ => 0}
  let body : Flow := .loop h (.next js js) (.finish [0])
  match discover ⟨g,body⟩ w (List.replicate n 0x5f ++ [0x5b,0x00]) (layout []) none body (cut 0 []) none with
  | .ok _ => "found"
  | .error e => e
-- Eight words have 40,320 orders. The error says where the loop is and why the last one failed.
#guard (stuck 8).startsWith "no head state for the loop at PC 8 among the first 1024, the last one: loop test at PC 9, "
-- Three words have 34 states in all, so none is left out.
#guard (stuck 3).startsWith "loop test at PC 4, "

end Test.Tx.Heads
