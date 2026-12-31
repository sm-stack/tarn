/- What `fuse` leaves out of small flows, and what it must not. Each flow is
   over the same nodes: two constant keys, one of them twice, and words. -/
import Tarn.Tx.Fuse

namespace Test.Tx.Fuse
open Tarn.Tx.DAG Tarn.Kernel

-- 0 and 2 are one key, 1 is another, 3 is a key that the calldata gives.
private def nodes : Nodes :=
  [.num 5,.num 6,.num 5,.word 4,.wvar 4,.wvar 5,.wvar 6,.wvar 7,.op .add [4,0],.wvar 9,.wvar 10,.wvar 11,.wvar 12]

private def fused (p : Flow) : Flow := (Entry.mk nodes p).fuse.body
private def kept (p : Flow) : Bool := fused p == p

example : (Entry.mk nodes .pass).plain = true := by decide +kernel

/-! ### Reads -/

-- The same key again, and the word that was written.
example : fused (.read (.slot 0) 4 (.read (.slot 2) 5 (.finish [4,5]))) =
    .read (.slot 0) 4 (.alias 4 5 (.finish [4,5])) := by decide +kernel
example : fused (.write true 3 1 (.read (.temp 3) 5 (.finish [5]))) =
    .write true 3 1 (.alias 1 5 (.finish [5])) := by decide +kernel
-- A write to another constant, to the other store, a log and a check leave it known.
example : fused (.read (.slot 0) 4 (.write false 1 4 (.write true 0 1 (.log [4] [] (.require 4 []
      (.read (.slot 0) 5 (.finish [5]))))))) =
    .read (.slot 0) 4 (.write false 1 4 (.write true 0 1 (.log [4] [] (.require 4 []
      (.alias 4 5 (.finish [5])))))) := by decide +kernel
-- Both arms know what was read before the fork.
example : fused (.read (.slot 0) 4 (.choose 4 (.read (.slot 0) 5 (.finish [5])) (.finish [4]))) =
    .read (.slot 0) 4 (.choose 4 (.alias 4 5 (.finish [5])) (.finish [4])) := by decide +kernel

private def loop (body rest : Flow) : Flow := .loop ⟨9,0,3,8,1,[10],[4],false⟩ body rest

-- What stands between two reads of slot 5 and may change it, or ends what is known.
example : ([(.write false 3 1),(.create 1 none (.plain (.words [])) 6),
    (.branch 4 (.write false 0 1 .pass) .pass),(loop (.write false 3 1 (.next [10] [4]))),
    (loop (.look .gas 6 (.next [10] [4])))] : List (Flow → Flow)).all
      (fun f => kept (.read (.slot 0) 4 (f (.read (.slot 0) 5 (.finish [5]))))) = true := by decide +kernel
-- A call that may come back and write, for either store and after a write too.
example : ([(.ask (.call 1 1 1) (.words []) 6),(.ask (.callcode 1 1 1) (.words []) 6),
    (.ask (.delegate 1 1) (.words []) 6)] : List (Flow → Flow)).all (fun f =>
      kept (.read (.slot 0) 4 (f (.read (.slot 0) 5 (.finish [5])))) &&
      kept (.read (.temp 0) 4 (f (.read (.temp 0) 5 (.finish [5])))) &&
      kept (.write false 0 3 (f (.read (.slot 0) 5 (.finish [5])))) &&
      kept (.read (.slot 0) 4 (.branch 3 (f .pass) .pass (.read (.slot 0) 5 (.finish [5]))))) = true := by
  decide +kernel
-- A STATICCALL, a precompile and what is read of accounts and replies write nothing.
example : ([(.ask (.static 1 1) (.words []) 6),(.closed (.words .ecRecover) [0,0,0,0] 6),(.look .gas 6),(.look (.balance 1) 6),
    (.code 1 1 [6,7]),(.reply 0 6)] : List (Flow → Flow)).all (fun f =>
      fused (.read (.slot 0) 4 (f (.read (.slot 0) 5 (.finish [5])))) ==
        .read (.slot 0) 4 (f (.alias 4 5 (.finish [5]))) &&
      fused (.write true 0 3 (f (.read (.temp 0) 5 (.finish [5])))) ==
        .write true 0 3 (f (.alias 3 5 (.finish [5]))) &&
      fused (.read (.slot 0) 4 (.branch 3 (f .pass) .pass (.read (.slot 0) 5 (.finish [5])))) ==
        .read (.slot 0) 4 (.branch 3 (f .pass) .pass (.alias 4 5 (.finish [5])))) = true := by decide +kernel
-- Each binds a word anew: what was known of the old one ends.
example : ([(.ask (.static 1 1) (.words []) 4),(.closed (.words .ecRecover) [0,0,0,0] 4),(.look .gas 4),(.code 1 1 [4]),
    (.code 1 1 [6,4]),(.reply 0 4)] : List (Flow → Flow)).all
      (fun f => kept (.read (.slot 0) 4 (f (.read (.slot 0) 5 (.finish [5]))))) = true := by decide +kernel
-- Another key and the other store.
example : kept (.read (.slot 0) 4 (.read (.slot 1) 5 (.read (.slot 3) 6 (.read (.temp 0) 7 (.finish [5])))))
    = true := by decide +kernel

/-! ### Joins and loops -/

-- What was known before stays where no arm changes it. An arm that ends has no say.
example : ([(.branch 4 .pass .pass),(.branch 4 (.write false 1 3 .pass) (.write true 0 3 .pass)),
    (.branch 4 (.write false 0 1 (.finish [])) .pass),(.branch 4 (.revert (.words [])) (.log [1] [] .pass))] :
    List (Flow → Flow)).all (fun f => fused (.read (.slot 0) 4 (f (.read (.slot 0) 5 (.finish [5])))) ==
      .read (.slot 0) 4 (f (.alias 4 5 (.finish [5])))) = true := by decide +kernel
-- Both arms write one value, or different ones, or only one of them writes.
example : fused (.branch 3 (.write false 0 1 .pass) (.write false 2 1 .pass) (.read (.slot 0) 5 (.finish [5]))) =
    .branch 3 (.write false 0 1 .pass) (.write false 2 1 .pass) (.alias 1 5 (.finish [5])) := by decide +kernel
example : kept (.branch 3 (.write false 0 1 .pass) (.write false 2 3 .pass) (.read (.slot 0) 5 (.finish [5]))) =
    true := by decide +kernel
example : kept (.branch 3 (.write false 0 1 .pass) .pass (.read (.slot 0) 5 (.finish [5]))) = true := by
  decide +kernel

-- Known in every turn and after the last: the turns write another key.
example : fused (.read (.slot 0) 4 (loop (.read (.slot 0) 11 (.write false 1 11 (.next [10] [11])))
      (.read (.slot 0) 12 (.finish [12])))) =
    .read (.slot 0) 4 (loop (.alias 4 11 (.write false 1 11 (.next [10] [11])))
      (.alias 4 12 (.finish [12]))) := by decide +kernel
-- A turn that writes the key itself, even at its end, one that may, and one
-- that calls. A key made of a word that the turn binds is another in each.
example : ([(.write false 0 3),(.write false 3 1),(.ask (.static 1 1) (.words []) 12),
    (.create 1 none (.plain (.words [])) 12),(.choose 11 (.write false 2 1 (.next [10] [11]))),(loop (.write false 0 3 (.next [10] [4])))] :
    List (Flow → Flow)).all (fun f => kept (.read (.slot 0) 4
      (loop (.read (.slot 0) 11 (f (.next [10] [11]))) (.read (.slot 0) 12 (.finish [12]))))) = true := by decide +kernel
example : kept (loop (.read (.slot 9) 11 (.next [10] [11])) (.read (.slot 9) 12 (.finish [12]))) = true := by
  decide +kernel

/-! ### Writes -/

-- The next write covers the first, past everything on the list.
example : fused (.write false 0 1 (.write false 2 3 (.finish []))) = .write false 2 3 (.finish []) := by
  decide +kernel
example : ([id,(.arg 0 4),(.read .caller 4),(.read (.temp 0) 4),(.write true 0 1),(.write false 3 1)] :
    List (Flow → Flow)).all (fun f =>
      fused (.write false 0 1 (f (.write false 0 3 (.finish [])))) == f (.write false 0 3 (.finish []))) = true := by
  decide +kernel
-- A read of the word that goes is an alias first.
example : fused (.write false 0 1 (.read (.slot 0) 4 (.write false 0 8 (.finish [])))) =
    .alias 1 4 (.write false 0 8 (.finish [])) := by decide +kernel

-- After a write or a log that stays the frame is no static one, so checks
-- may stand between.
example : ([(.write true 0 1),(.log [1] []),(.write false 1 1)] : List (Flow → Flow)).all (fun f =>
    fused (f (.write false 0 1 (.require 3 [] (.log [1] [3] (.write false 0 3 (.finish [])))))) ==
      f (.require 3 [] (.log [1] [3] (.write false 0 3 (.finish []))))) = true := by decide +kernel
example : fused (.write false 0 1 (.log [1] [] (.require 3 [] (.write false 0 3 (.finish []))))) =
    .log [1] [] (.require 3 [] (.write false 0 3 (.finish []))) := by decide +kernel
-- What stood before in one arm says nothing of the other.
example : fused (.choose 3 (.write false 1 1 (.write false 0 1 (.require 3 [] (.write false 0 3 (.finish [])))))
      (.write false 0 1 (.require 3 [] (.write false 0 3 (.finish []))))) =
    .choose 3 (.write false 1 1 (.require 3 [] (.write false 0 3 (.finish []))))
      (.write false 0 1 (.require 3 [] (.write false 0 3 (.finish [])))) := by decide +kernel
-- A read of the store, a call and a way out still end it.
example : ([(.read (.slot 3) 4),(.look .gas 4),(.ask (.static 1 1) (.words []) 4),(.choose 3 (.finish []))] :
    List (Flow → Flow)).all (fun f => kept (.write false 1 1 (.write false 0 1 (.require 3 []
      (f (.write false 0 3 (.finish []))))))) = true := by decide +kernel

/-- Without a write before, the first one matters. A static frame halts at
    it, and without it the check reverts: `prune` must not take it. -/
theorem static_sees (cd : Tarn.Tx.TxCall) (st : cd.static = true) (zero : cd.toCall.word 4 = 0) (s) :
    let p : Flow := .require 3 [] (.write false 0 3 (.finish []))
    (Entry.mk nodes (.write false 0 1 p)).run cd s = .halts ∧ (Entry.mk nodes p).run cd s = .reverts [] := by
  constructor
  · simp [Entry.run,Entry.runWith,Flow.run,Flow.eval,st]
  · have : value nodes cd noEnv 3 = 0 :=
      (den_word _ _ _ _ _ (by decide)).trans zero
    simp [Entry.run,Entry.runWith,Flow.run,Flow.eval,this]

-- Everything else keeps it: another key of the store may be this one.
example : ([(.read (.slot 3) 4),(.require 3 []),(.closed (.words .ecRecover) [0,0,0,0] 4),(.look .gas 4),
    (.look (.balance 1) 4),(.code 1 1 [4]),(.create 1 none (.plain (.words [])) 4),(.ask (.static 1 1) (.words []) 4),
    (.reply 0 4),(.method),(fun p => .choose 3 p p),(.branch 3 .pass .pass),(loop (.next [10] [4]))] :
    List (Flow → Flow)).all (fun f => kept (.write false 0 1 (f (.write false 0 3 (.finish []))))) = true := by
  decide +kernel
example : ([.finish [],.revert (.words []),.destroys 1,.relay true,.pass,.deploy [],
    .write true 0 3 (.finish []),.write false 1 3 (.finish [])] : List Flow).all
      (fun p => kept (.write false 0 1 p)) = true := by decide +kernel
-- The key is made of a word that is bound in between.
example : kept (.write false 8 1 (.read .caller 4 (.write false 8 3 (.finish [])))) = true := by decide +kernel
example : kept (.read (.slot 8) 5 (.read .caller 4 (.read (.slot 8) 6 (.finish [6])))) = true := by decide +kernel

/-! ### Slots of one struct -/

-- 1, 3 and 4 are the first slot and the two after it, 5 is the second one
-- again with the constant first, and 6 is a slot that is known no further.
private def slots : Nodes :=
  [.num 1,.word 4,.num 2,.op .add [1,0],.op .add [1,2],.op .add [0,1],.word 36,.op .add [6,0],.wvar 8,.wvar 9,
    .num (2^256+1),.op .add [1,10],.num 0,.op .add [1,12]]
private def fusedAt (p : Flow) : Flow := (Entry.mk slots p).fuse.body
private def keptAt (p : Flow) : Bool := fusedAt p == p

example : (Entry.mk slots .pass).plain = true := by decide +kernel
-- A write of one leaves what is known of another, and no read of another
-- keeps an older write of the first.
example : ([(1,3),(3,1),(3,4),(4,5)] : List (Nat × Nat)).all (fun (x,y) =>
    fusedAt (.read (.slot x) 8 (.write false y 6 (.read (.slot x) 9 (.finish [9])))) ==
      .read (.slot x) 8 (.write false y 6 (.alias 8 9 (.finish [9]))) &&
    fusedAt (.write false x 1 (.read (.slot y) 8 (.write false x 6 (.finish [8])))) ==
      .read (.slot y) 8 (.write false x 6 (.finish [8]))) = true := by decide +kernel
-- One slot in two forms, a slot of another struct, and two constants that are
-- one word modulo 2^256.
example : ([(3,5),(3,7),(1,6),(4,7),(3,11),(1,13)] : List (Nat × Nat)).all (fun (x,y) =>
    keptAt (.read (.slot x) 8 (.write false y 6 (.read (.slot x) 9 (.finish [9])))) &&
    keptAt (.write false x 1 (.read (.slot y) 8 (.write false x 6 (.finish [8]))))) = true := by decide +kernel

-- Nothing is done where words have other numbers than their nodes.
example : (Entry.mk [.num 5,.wvar 2,.wvar 1] (.write false 0 1 (.write false 0 2 .pass))).fuse.body =
    .write false 0 1 (.write false 0 2 .pass) := by decide +kernel

/-- info: 'Tarn.Tx.DAG.fuse_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.fuse_eval

end Test.Tx.Fuse
