import Tarn.Tx.Resume

open Lean Tarn.Tx.DAG.Resume

private def task (name : Name) (weight : Nat) : Scheduled :=
  ⟨`Verified,name,.block,weight,10,.command .missing⟩

private def bins (tasks : Array Scheduled) : Array (Array Name) :=
  (partition 10 tasks).map fun xs => xs.map (·.name)

-- A complete second body fits in one bin. Leave room unused in the
-- previous sibling instead of cutting the second body in two.
#guard bins #[task `p.block0 6,task `q.block0 4,task `q.block1 5] ==
  #[#[`p.block0],#[`q.block0,`q.block1]]

-- Oversized bodies can still be divided at declaration boundaries.
#guard bins #[task `p.part0 7,task `p.part1 3,task `p.part2 6,task `q.part0 4] ==
  #[#[`p.part0,`p.part1],#[`p.part2,`q.part0]]
