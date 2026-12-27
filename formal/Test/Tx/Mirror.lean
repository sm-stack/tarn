/- Two entries by hand that do the same, and what `mirror` refuses beside them.
   The second has the steps that two methods of the first share over nodes of
   their own, after an `alias` for the slot. -/
import Tarn.Tx.Mirror

namespace Test.Tx.Mirror
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

/-- `f` adds the first word to slot 0 where that is not zero and returns the word at 32. `g`
    does so for slot 1, and returns the slot. Each has nodes of its own. -/
private def apart : DAG.Entry := ⟨[.word 0,.num 0,.num 1,
    .wvar 3,.op .add [3,0],.word 32,
    .wvar 6,.op .add [6,0]],
  .choose 0
    (.method (.read (.slot 1) 3 (.branch 3 (.write false 1 4 .pass) .pass (.finish [5]))))
    (.method (.read (.slot 2) 6 (.branch 6 (.write false 2 7 .pass) .pass (.finish [2]))))⟩

/-- The same, with the slot in word 4 and what is there in word 5. -/
private def shared : DAG.Entry := ⟨[.word 0,.num 0,.num 1,.word 32,.wvar 4,.wvar 5,.op .add [5,0]],
  let body (x : Nat) (p : Flow) : Flow :=
    .alias x 4 (.read (.slot 4) 5 (.branch 5 (.write false 4 6 .pass) .pass p))
  .choose 0 (.method (body 1 (.finish [3]))) (.method (body 2 (.finish [2])))⟩

/-- `x` is the slot of a method, `j` what is there and `ps` what follows reads. -/
private def way (x j : Nat) (ps : List (Nat × Nat × Nat)) : Track :=
  .step (.hold (.param x (.step (.meet [] (j+2) 7 (.see [(j+1,6,1)] (.step .stop)) .stop (.drop (.see ps .stop))))))
private def track : Track := .see [(0,0,3)] (.fork (way 1 3 [(5,3,1)]) (way 2 6 []))

private def says (t : Track) (a b : DAG.Entry) : Bool :=
  mirror ⟨bare a.nodes,bare b.nodes,.nil,.nil⟩ t {} none [] a.body b.body

#guard says track apart shared
#guard named 0 apart.nodes && named 0 shared.nodes && shared.nodes.all wordy

/-- Every entry with one word of its flow or of its nodes changed is refused. -/
private def nodesOff (a : DAG.Entry) : List DAG.Entry := (List.range a.nodes.length).map fun i =>
  {a with nodes := a.nodes.set i (match a.nodes[i]? with
    | some (.op _ xs) => .op .sub xs | some (.word i) => .word (i+1) | some (.num n) => .num (n+2) | _ => .size)}
#guard (nodesOff shared).all fun b => !says track apart b
#guard (nodesOff apart).all fun a => !says track a shared

/-- The body with one operand changed, in the first method alone. -/
private def body (slot at_ x cond wslot sum : Nat) (rest : Flow) : DAG.Entry := 
  ⟨shared.nodes,.choose 0 (.method (.alias x 4 (.read (.slot slot) at_ (.branch cond (.write false wslot sum .pass) .pass rest))))
    (match shared.body with | .choose _ _ q => q | p => p)⟩
#guard says track apart (body 4 5 1 5 4 6 (.finish [3]))
#guard [body 1 5 1 5 4 6 (.finish [3]),body 4 4 1 5 4 6 (.finish [3]),body 4 5 2 5 4 6 (.finish [3]),
  body 4 5 1 4 4 6 (.finish [3]),body 4 5 1 5 1 6 (.finish [3]),body 4 5 1 5 4 5 (.finish [3])].all fun b => !says track apart b
-- What follows reads a word of the shared part, which is known no more.
#guard [5,6,4].all fun x => !says track apart (body 4 5 1 5 4 6 (.finish [x]))
#guard !says (.see [(0,0,3)] (.fork (way 1 3 [(3,5,1)]) (way 2 6 []))) apart (body 4 5 1 5 4 6 (.finish [5]))
-- The arms change places, a write is left out, a step comes twice, or an end is another.
#guard !says (.see [(0,0,3)] (.fork (way 2 6 []) (way 1 3 [(5,3,1)]))) apart shared
#guard !says track {apart with body := .choose 0 (.finish [2]) (.finish [2])} shared
#guard [.finish [3,3],.finish [],.revert (.words [3]),.pass,.method (.finish [3])].all fun q => !says track apart (body 4 5 1 5 4 6 q)

/-- The pairs that a track names, one of them another. -/
private def off (ps : List (Nat × Nat × Nat)) : List (List (Nat × Nat × Nat)) :=
  ps.zipIdx.flatMap fun ((i,j,n),k) => [(i,j+1,n),(i+1,j,n),(i+1,j+1,n)].map (ps.set k ·)
-- A wrong map. A pair that names less is refused where the node is read.
#guard (off [(0,0,3)]).all fun ps => !says (.see ps (.fork (way 1 3 [(5,3,1)]) (way 2 6 []))) apart shared
#guard (off [(5,3,1)]).all fun ps => !says (.see [(0,0,3)] (.fork (way 1 3 ps) (way 2 6 []))) apart shared
#guard [(2,3),(0,3),(3,3)].all fun (x,j) => !says (.see [(0,0,3)] (.fork (way x j [(5,3,1)]) (way 2 6 []))) apart shared
-- Without the `drop` the word at 32 comes after the parameter, and nothing is
-- known again where no `hold` was.
#guard !says (.see [(0,0,3)] (.fork (.step (.param 1 (.step (.meet [] 5 7 (.see [(4,6,1)] (.step .stop)) .stop
  (.drop (.see [(5,3,1)] .stop)))))) (way 2 6 []))) apart shared
-- A `branch` says that a word of one of its arms is known after it.
#guard !says (.see [(0,0,3)] (.fork (.step (.hold (.param 1 (.step (.meet [(4,6)] 5 7 (.see [(4,6,1)] (.step .stop)) .stop
  (.drop (.see [(5,3,1)] .stop))))))) (way 2 6 []))) apart shared

/-! ### Two parameters, and a word that is bound after the shared part -/

private def pairs : DAG.Entry := ⟨[.word 0,.word 32,.num 3,.wvar 3,.wvar 4],
  .write true 0 1 (.read (.temp 2) 3 (.read (.slot 2) 4 (.finish [4,3])))⟩
private def swapped (xs : Nat × Nat) : DAG.Entry := ⟨[.word 0,.word 32,.num 3,.wvar 3,.wvar 4,.wvar 5,.wvar 6,.wvar 7],
  .alias xs.1 4 (.alias xs.2 5 (.write true 4 5 (.read (.temp 2) 6 (.read (.slot 2) 7 (.finish [7,6])))))⟩
private def pairTrack (back : Track → Track) : Track :=
  .see [(0,0,3)] (.hold (.param 0 (.param 1 (.step (back (.step (.step .stop)))))))
#guard [Track.drop,id].all fun back => says (pairTrack back) pairs (swapped (0,1))
-- The arguments change places.
#guard !says (pairTrack .drop) pairs (swapped (1,0))
-- A word that stands before the parameters can be bound again only where they are known no more.
private def low : DAG.Entry := ⟨[.word 0,.word 32,.num 3,.wvar 3,.wvar 4,.wvar 5,.wvar 6],
  .alias 0 5 (.alias 1 6 (.write true 5 6 (.read (.temp 2) 3 (.read (.slot 2) 4 (.finish [4,3])))))⟩
#guard says (pairTrack .drop) pairs low && !says (pairTrack id) pairs low

/-! ### Arms that go on with a copy of the rest -/

/-- Both arms go on with a copy of what follows, or end. -/
private def copied (r : Nat → Flow) : DAG.Entry := ⟨[.word 0,.num 0,.word 32,.wvar 3,.wvar 4],
  .choose 0 (.method (.write false 1 2 (r 3))) (.choose 2 (.method (r 4)) (.revert (.words [])))⟩
private def rest (j : Nat) : Flow := .read (.slot 1) j (.finish [j])
private def joined (p q r : Flow) : DAG.Entry := ⟨[.word 0,.num 0,.word 32,.wvar 3],
  .branch 0 p (.choose 2 q (.revert (.words []))) r⟩
private def once : DAG.Entry := joined (.write false 1 2 .pass) .pass (rest 3)
private def rejoin : Track := .see [(0,0,3)] (.fork (.skip (.step (.back (.step .stop))))
  (.fork (.skip (.back (.step .stop))) .stop))
#guard says rejoin (copied rest) once
#guard !says rejoin (copied fun j => .read (.slot 2) j (.finish [j])) once && !says rejoin (copied fun j => .finish [j]) once
#guard [joined .pass .pass (rest 3),joined (.write false 1 2 (rest 3)) .pass (rest 3),
  joined (.write false 1 2 .pass) (.finish [0]) (rest 3),joined (.write false 1 2 .pass) .pass .pass].all fun b => !says rejoin (copied rest) b
-- The size of a reply is that from before the `branch`, so nothing after one may read it.
private def reads (j : Nat) : Flow := .read .retSize j (.finish [j])
#guard !says rejoin (copied reads) (joined (.write false 1 2 .pass) .pass (reads 3))

/-- What one does the other does. -/
theorem same : shared.Same apart :=
  mirror_same (m := ⟨bare apart.nodes,bare shared.nodes,.nil,.nil⟩) (t := track) (bare_ok _) (bare_ok _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem again : once.Same (copied rest) :=
  mirror_same (m := ⟨bare (copied rest).nodes,bare once.nodes,.nil,.nil⟩) (t := rejoin) (bare_ok _) (bare_ok _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The first two again, each side of the `choose` checked by itself. -/
private def alike : Match := ⟨bare apart.nodes,bare shared.nodes,.nil,.nil⟩
theorem halves : mirror alike track {} none [] apart.body shared.body = true :=
  mirror_fork (by decide +kernel) (by decide +kernel) (by decide +kernel)
-- Another condition in one of them, or a track that has no fork there.
#guard alike.splits track {} apart.body shared.body
#guard !alike.splits track {} apart.body (match shared.body with | .choose _ p q => .choose 1 p q | p => p)
#guard !alike.splits (.see [(0,0,3)] .stop) {} apart.body shared.body

/-- info: 'Test.Tx.Mirror.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same
/-- info: 'Test.Tx.Mirror.again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms again

end Test.Tx.Mirror
