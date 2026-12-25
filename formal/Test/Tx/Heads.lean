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

end Test.Tx.Heads
