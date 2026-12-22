/- What `tidyOk` lets go because of what is known at a point, and what it
   must not. Each case is a small entry, the one that `Tidying.find` makes of
   it, and entries that differ in the fact alone: for those the same proposal
   is wrong, and the check has to refuse it. The last part does the same for
   a CALL whose address no mask cuts. -/
import Tarn.Tx.TidyProof
import Tarn.Tx.Tidying
import Tarn.Tx.Patch

namespace Test.Tx.Tidy
open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

private def addr : Nat := 2^160-1
private def m64 : Nat := 2^64-1
private def low : Nat := 2^128-1
private def high : Nat := 2^256-2^128

/-- What the search makes of an entry, checked. -/
private def tidied (a : DAG.Entry) : Option (DAG.Entry × DAG.Tidy) :=
  match Tidying.find a with
  | .ok r => if tidyOk a r.entry r.tidy then some (r.entry,r.tidy) else none
  | .error _ => none

private def becomes (g : Nodes) (p q : Flow) : Bool := (tidied ⟨g,p⟩).any (·.1.body == q)

/-- The proposal for `a` holds for it and for none of the others. -/
private def only (a : DAG.Entry) (others : List DAG.Entry) : Bool :=
  (tidied a).any fun (b,t) => others.all fun o => !tidyOk o b t

/-- The checks are left as they are. -/
private def requires : Flow → Nat
  | .require _ _ p => requires p + 1
  | .read _ _ p | .write _ _ _ p | .alias _ _ p => requires p
  | .choose _ p q => requires p + requires q
  | .loop _ p q => requires p + requires q
  | _ => 0

/-- The checks that are left cannot go either, though a plan says that they
    hold and all else is as proposed. -/
private def needed (g : Nodes) (p : Flow) : Bool :=
  (tidied ⟨g,p⟩).any fun (b,t) => requires b.body != 0 && allNeeded ⟨g,p⟩ b t

private def checks (g : Nodes) (p : Flow) : Option Nat := (tidied ⟨g,p⟩).map (requires ·.1.body)

/-! ### Bits -/

-- A counter of 64 bits and one more: no sum of the two wraps.
private def count (mask : Nat) : Nodes :=
  [.num 0,.wvar 1,.num mask,.op .and [1,2],.num 1,.op .add [3,4],.op .lt [5,3],.op .iszero [6],.wvar 8,.wvar 9]
private def bump : Flow := .read (.slot 0) 1 (.require 7 [] (.finish [5]))
#guard becomes (count m64) bump (.read (.slot 0) 1 (.finish [5]))
#guard checks (count (2^256-1)) bump = some 1
#guard only ⟨count m64,bump⟩ [⟨count (2^256-1),bump⟩,⟨count (2^64),bump⟩]

-- The counter is taken out of its slot once more for the test, by other nodes.
private def again (mask : Nat) : Nodes :=
  [.num 0,.wvar 1,.num m64,.op .and [1,2],.num 1,.op .add [3,4],.num mask,.op .and [1,6],.op .lt [5,7],
   .op .iszero [8],.wvar 10,.wvar 11]
private def bumped : Flow := .read (.slot 0) 1 (.require 9 [] (.finish [5]))
#guard becomes (again m64) bumped (.read (.slot 0) 1 (.finish [5]))
#guard checks (again (2^64)) bumped = some 1
#guard only ⟨again m64,bumped⟩ [⟨again (2^64),bumped⟩]

-- CALLER is an address. A word of the store or of the calldata is not.
private def who : Nodes := [.wvar 0,.num addr,.op .and [0,1],.num 0,.op .shl [3,2],.op .or [4,3],.wvar 6]
#guard becomes who (.read .caller 0 (.finish [5])) (.read .caller 0 (.finish [0]))
#guard becomes who (.read .address 0 (.finish [5])) (.read .address 0 (.finish [0]))
/-- Node `i`, a mask over `x`, is said to be `x`. -/
private def bareWord (g : Nodes) (p : Flow) (i x : Nat) (q : Flow) : Bool :=
  (tidied ⟨g,p⟩).any fun (b,t) => (t.to.getD i none).isSome && t.to.getD i none != t.to.getD x none &&
    !tidyOk ⟨g,p⟩ ⟨b.nodes,q⟩ {t with to := t.to.set i (t.to.getD x none)}
#guard bareWord who (.read .origin 0 (.finish [2])) 2 0 (.read .origin 0 (.finish [0]))
#guard only ⟨who,.read .caller 0 (.finish [2])⟩ [⟨who,.read .origin 0 (.finish [2])⟩,
  ⟨who.set 1 (.num (addr-1)),.read .caller 0 (.finish [2])⟩]
#guard only ⟨who,.read .caller 0 (.finish [5])⟩ [⟨who.set 3 (.num 1),.read .caller 0 (.finish [5])⟩]

/-! ### Tests on the way -/

-- `x ≤ addr` and then `x & addr`.
private def ranged (bound : Nat) : Nodes := [.word 4,.num bound,.op .lt [1,0],.op .iszero [2],.wvar 4,.num addr,.op .and [0,5],.wvar 7,.wvar 8]
#guard becomes (ranged addr) (.require 3 [] (.finish [6])) (.require 3 [] (.finish [0]))
#guard only ⟨ranged addr,.require 3 [] (.finish [6])⟩ [
  ⟨ranged (addr+1),.require 3 [] (.finish [6])⟩,⟨ranged addr,.require 2 [] (.finish [6])⟩,
  ⟨ranged addr,.finish [6]⟩]
#guard bareWord (ranged (addr+1)) (.require 3 [] (.finish [6])) 6 0 (.require 3 [] (.finish [0]))
#guard bareWord (ranged addr) (.require 2 [] (.finish [6])) 6 0 (.require 2 [] (.finish [0]))
-- The arm where the test failed knows nothing of the kind, whatever is proposed.
private def sides : Nodes := [.word 4,.num addr,.op .lt [1,0],.op .iszero [2],.op .and [0,1],.wvar 5,.op .and [0,1],.wvar 7,.wvar 8]
private def fork : Tarn.Tx.DAG.Entry := ⟨sides,.choose 3 (.finish [4]) (.finish [6])⟩
#guard (tidied fork).any fun (b,t) => match b.body with
  | .choose i (.finish [0]) (.finish [j]) => j != 0 &&
      !tidyOk fork ⟨b.nodes,.choose i (.finish [0]) (.finish [0])⟩ {t with to := t.to.set 6 (some 0)}
  | _ => false

-- Two lengths that are equal need one test against the index.
private def lengths : Nodes :=
  [.word 4,.word 36,.op .eq [0,1],.wvar 3,.word 68,.op .lt [4,0],.wvar 6,.op .lt [4,1],.wvar 8,.wvar 9]
private def twice (p : Flow) : Flow := .require 5 [] (.require 7 [] p)
#guard becomes lengths (.require 2 [] (twice (.finish [4]))) (.require 2 [] (.require 5 [] (.finish [4])))
#guard checks [.word 4,.word 36,.word 68,.op .lt [2,0],.wvar 4,.op .lt [2,1],.wvar 6,.wvar 7]
  (.require 3 [] (.require 5 [] (.finish [2]))) = some 2
#guard only ⟨lengths,.require 2 [] (twice (.finish [4]))⟩ [⟨lengths.set 2 (.op .lt [0,1]),.require 2 [] (twice (.finish [4]))⟩,
  ⟨lengths,.require 2 [] (.require 7 [] (.require 7 [] (.finish [4])))⟩,⟨lengths,twice (.finish [4])⟩]

-- A test inside its own arm holds, and in the other it does not.
private def ways : Nodes := [.word 4,.word 36,.op .lt [0,1],.op .lt [1,0],.wvar 4,.wvar 5,.wvar 6,.wvar 7,.wvar 8]
private def arms (i j : Nat) : Flow := .choose i (.require j [] (.finish [0])) (.require j [] (.finish [1]))
#guard becomes ways (arms 2 2) (.choose 2 (.finish [0]) (.require 2 [] (.finish [1])))
#guard only ⟨ways,arms 2 2⟩ [⟨ways,arms 2 3⟩,⟨ways,arms 3 2⟩]
-- What one arm knew is not known in the other.
#guard checks ways (.choose 2 (.finish []) (.require 2 [] (.finish []))) = some 1

-- A turn knows its test. That the next turn has one is another matter.
private def turns : Nodes :=
  [.num 0,.word 4,.num 1,.wvar 3,.wvar 4,.op .add [3,2],.wvar 6,.op .lt [3,1],.op .lt [5,1],
   .wvar 9,.wvar 10,.wvar 11,.wvar 12,.wvar 13,.wvar 14]
private def loop (p q : Flow) : Flow := .loop ⟨3,0,7,5,1,[4],[0]⟩ p q
private def walk (i : Nat) : Flow := loop (.require i [] (.next [4] [5])) (.finish [4])
#guard checks turns (walk 7) = some 0
#guard checks turns (walk 8) = some 1
#guard only ⟨turns,walk 7⟩ [⟨turns,walk 8⟩]
-- After the last turn it failed.
#guard checks turns (loop (.next [4] [5]) (.require 7 [] (.finish [4]))) = some 1

-- What does not hold cannot be left out: a sum that may wrap, a test under
-- other words than those that are equal, in the other arm, of the next turn
-- and after the last.
#guard needed (count (2^256-1)) bump
#guard needed (again (2^64)) bumped
#guard needed (lengths.set 2 (.op .lt [0,1])) (.require 2 [] (twice (.finish [4])))
#guard needed ways (arms 2 2) && needed ways (arms 3 2)
#guard needed turns (walk 8)
#guard needed turns (loop (.next [4] [5]) (.require 7 [] (.finish [4])))

/-! ### A slot written field by field -/

-- The word there, with its low half and then its high half taken from the calldata.
private def halves (keep : Nat) : Nodes :=
  [.num 0,.wvar 1,.num low,.word 4,.word 36,.num 128,.num high,.num keep,
   .op .and [1,6],.op .and [3,2],.op .or [8,9],        -- the low half
   .op .and [10,7],.op .and [4,2],.op .shl [5,12],.op .or [11,13],.wvar 15,.wvar 16]
private def packed : Flow := .read (.slot 0) 1 (.write false 0 14 (.finish []))
-- All of the slot is new, so what was there is not read.
#guard (tidied ⟨halves low,packed⟩).any fun (b,_) => match b.body with
  | .write false _ _ (.finish []) => true
  | _ => false
-- One bit more of what was there and the read counts.
#guard (tidied ⟨halves (low+2^128),packed⟩).any fun (b,_) => match b.body with
  | .read .. => true
  | _ => false
#guard only ⟨halves low,packed⟩ [⟨halves (low+2^128),packed⟩,⟨halves (low-1),packed⟩,
  ⟨(halves low).set 6 (.num (high+1)),packed⟩,⟨(halves low).set 5 (.num 127),packed⟩]

/-! ### Proposals that are wrong on their own -/

private def yes (p : Plan) : Plan := .step 0 9 true p .done
private def id_ (n : Nat) : List (Option Nat) := (List.range n).map some

-- A check left out without a reason, a mask said to do nothing, and bits
-- that a word does not have.
example : tidyOk ⟨[.word 4,.wvar 1],.require 0 [] (.finish [])⟩ ⟨[.word 4,.wvar 1],.finish []⟩
    ⟨id_ 1,[],.step 0 1 true (.step 1 1 false .done .done) .done⟩ = false := by decide +kernel
example : tidyOk ⟨[.word 4,.num addr,.op .and [0,1]],.finish [2]⟩ ⟨[.word 4,.num addr],.finish [0]⟩
    ⟨[some 0,some 1,some 0],[],.step 0 3 false .done .done⟩ = false := by decide +kernel
example : tidyOk ⟨[.word 4,.num addr,.op .and [0,1]],.finish [2]⟩ ⟨[.word 4,.num addr],.finish [0]⟩
    ⟨[some 0,some 1,some 0],[(0,addr)],.step 0 3 false .done .done⟩ = false := by decide +kernel
-- Words read under other keys, and another order of what is returned.
example : tidyOk ⟨[.num 1,.num 2,.wvar 2],.read (.slot 0) 2 (.finish [2])⟩ ⟨[.num 1,.num 2,.wvar 2],.read (.slot 1) 2 (.finish [2])⟩
    ⟨id_ 3,[],.step 0 2 false (.step 2 2 false .done .done) .done⟩ = false := by decide +kernel
example : tidyOk ⟨[.num 1,.num 2],.finish [0,1]⟩ ⟨[.num 1,.num 2],.finish [1,0]⟩
    ⟨id_ 2,[],.step 0 2 false .done .done⟩ = false := by decide +kernel
-- A write or a log is never left out.
example : tidyOk ⟨[.num 1],.write false 0 0 (.finish [])⟩ ⟨[.num 1],.finish []⟩
    ⟨id_ 1,[],yes (.step 1 1 false .done .done)⟩ = false := by decide +kernel
example : tidyOk ⟨[.num 1],.log [0] [] (.finish [])⟩ ⟨[.num 1],.finish []⟩
    ⟨id_ 1,[],yes (.step 1 1 false .done .done)⟩ = false := by decide +kernel

/-! ### Addresses that no mask cuts -/

private def facts (g : Nodes) (yes : Bool) (x : Nat) : List Nat := learn (bare g) 16 yes x []

-- `!(addr < x)` and `x < 2^160` say it, a bound one higher does not, and
-- neither does the arm where the test came out the other way.
example : facts (ranged addr) true 3 = [0] ∧ facts (ranged addr) false 2 = [0] := by decide +kernel
example : facts (ranged addr) false 3 = [] ∧ facts (ranged addr) true 2 = [] ∧
    facts (ranged (addr+1)) true 3 = [] := by decide +kernel
example : facts [.word 4,.num (2^160),.op .lt [0,1]] true 2 = [0] ∧
    facts [.word 4,.num (2^160+1),.op .lt [0,1]] true 2 = [] ∧
    facts [.word 4,.word 36,.op .lt [0,1]] true 2 = [] := by decide +kernel
-- Both sides of a conjunction that held, neither of one that failed.
private def two : Nodes := [.word 4,.word 36,.num (2^160),.op .lt [0,2],.op .lt [1,2],.op .and [3,4]]
example : facts two true 5 = [1,0] ∧ facts two false 5 = [] := by decide +kernel
-- A fact about a word goes when the word is bound again.
example : kept [.word 4,.wvar 1,.op .add [0,1]] [1] [0,1,2] = [0] := by decide +kernel

/-- info: 'Tarn.Tx.DAG.tidy_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.tidy_eval

end Test.Tx.Tidy
