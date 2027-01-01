/- What `tidyOk` lets go because of what is known at a point, and what it
   must not. Each case is a small entry, the one that `Tidying.find` makes of
   it, and entries that differ in the fact alone: for those the same proposal
   is wrong, and the check has to refuse it. The last part does the same for
   a CALL whose address no mask cuts. -/
import Tarn.Tx.Parts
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
  | .branch _ p q r => requires p + requires q + requires r
  | _ => 0

/-- The checks that are left cannot go either, though a plan says that they
    hold and all else is as proposed. -/
private def needed (g : Nodes) (p : Flow) : Bool :=
  (tidied ⟨g,p⟩).any fun (b,t) => requires b.body != 0 && allNeeded ⟨g,p⟩ b t

private def checks (g : Nodes) (p : Flow) : Option Nat := (tidied ⟨g,p⟩).map (requires ·.1.body)

-- Only the first two reply words are consumed, but the checked probe step
-- binds all four positions together.
private def shortReply : Flow :=
  .closed (.probe .modexp 32) [0] 1
    (.read (.padded 0) 2 (.read (.padded 1) 3 (.read (.padded 2) 4 (.read (.padded 3) 5 (.finish [2,3])))))

#guard becomes [.word 0,.wvar 1,.wvar 2,.wvar 3,.wvar 4,.wvar 5,.wvar 6] shortReply shortReply
-- A read at the same offset as a direct word shares its name. The same
-- proposal must fail for a different offset or one taken from the call.
private def atFour (offset : Node) : Nodes := [.word 4,offset,.read 1,.wvar 3]
#guard becomes (atFour (.num 4)) (.finish [0,2]) (.finish [0,0])
#guard only ⟨atFour (.num 4),.finish [0,2]⟩
  [⟨atFour (.num 36),.finish [0,2]⟩,⟨atFour (.word 36),.finish [0,2]⟩]

-- The graph format stores direct offsets in a u32. A wider offset must
-- stay a read of a full word, including at the first value that overflows.
private def folded (off : Nat) : Option Node := do
  let (a,_) ← tidied ⟨atFour (.num off),.finish [0,2]⟩
  let .finish [_,j] := a.body | none
  a.nodes[j]?

#guard folded (2^32-1) == some (.word (2^32-1))
#guard folded (2^32) == some (.read 1)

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

-- What a product, a quotient, a remainder and a shift leave of the bits.
private def product (a b : Nat) : Nodes :=
  [.word 4,.num a,.op .and [0,1],.word 36,.num b,.op .and [3,4],.op .mul [2,5],.num low,.op .and [6,7],.wvar 9]
#guard becomes (product m64 m64) (.finish [8]) (.finish [6])
#guard only ⟨product m64 m64,.finish [8]⟩ [⟨product m64 (2^65-1),.finish [8]⟩,⟨product (2^65-1) m64,.finish [8]⟩,
  ⟨product (2^256-1) m64,.finish [8]⟩,⟨(product m64 m64).set 7 (.num (low-1)),.finish [8]⟩]
#guard bareWord (product m64 (2^65-1)) (.finish [8]) 8 6 (.finish [6])

private def part (o : Tarn.Op) (bits : Nat) (xs : List Nat) : DAG.Entry :=
  ⟨[.word 4,.num bits,.op .and [0,1],.word 36,.op o xs,.num m64,.op .and [4,5],.wvar 7],.finish [6]⟩
#guard [Tarn.Op.div,.mod].all fun o => (tidied (part o m64 [2,3])).any (·.1.body == .finish [4]) &&
  only (part o m64 [2,3]) [part o (2^65-1) [2,3],part o (2^256-1) [2,3],part .add m64 [2,3]] &&
  bareWord (part o (2^65-1) [2,3]).nodes (.finish [6]) 6 4 (.finish [4])
-- The divisor bounds no quotient.
#guard only (part .div m64 [2,3]) [part .div m64 [3,2]]

private def shifted (by_ : Tarn.Kernel.Node) : Nodes := [.word 4,by_,.op .shr [1,0],.num addr,.op .and [2,3],.wvar 5]
#guard becomes (shifted (.num 96)) (.finish [4]) (.finish [2])
#guard only ⟨shifted (.num 96),.finish [4]⟩ [⟨shifted (.num 95),.finish [4]⟩,⟨shifted (.word 36),.finish [4]⟩]
#guard bareWord (shifted (.num 95)) (.finish [4]) 4 2 (.finish [2])
#guard bareWord (shifted (.word 36)) (.finish [4]) 4 2 (.finish [2])

-- OR and XOR have the bits of both sides, and a comparison has one.
private def joined (o : Tarn.Op) (bits : Nat) : DAG.Entry :=
  ⟨[.word 4,.num bits,.op .and [0,1],.word 36,.num 255,.op .and [3,4],.op o [2,5],.op .and [6,4],.wvar 8],.finish [7]⟩
#guard [Tarn.Op.or,.xor].all fun o => only (joined o 255) [joined o 256,joined o (2^256-1),joined .add 255]
private def sign (o : Tarn.Op) : DAG.Entry := ⟨[.word 4,.word 36,.op o [0,1],.num 1,.op .and [2,3],.wvar 5],.finish [4]⟩
#guard [Tarn.Op.lt,.eq].all fun o => (tidied (sign o)).any (·.1.body == .finish [2]) &&
  only (sign o) [sign .sub,sign .xor,sign .or]

-- Nothing is added by zero, and one is.
#guard [Tarn.Op.or,.xor,.add].all fun o => [[0,1],[1,0]].all fun xs =>
  only ⟨[.word 4,.num 0,.op o xs,.wvar 3],.finish [2]⟩ [⟨[.word 4,.num 1,.op o xs,.wvar 3],.finish [2]⟩]
#guard [Tarn.Op.shl,.shr].all fun o =>
  only ⟨[.word 4,.num 0,.op o [1,0],.wvar 3],.finish [2]⟩ [⟨[.word 4,.num 1,.op o [1,0],.wvar 3],.finish [2]⟩]

-- A comparison with a constant that the bits decide, either way.
private def below (bits c : Nat) : Nodes := [.word 4,.num bits,.op .and [0,1],.num c,.op .lt [2,3],.wvar 5,.wvar 6]
private def above (bits c : Nat) : Nodes :=
  [.word 4,.num bits,.op .and [0,1],.num c,.op .lt [3,2],.op .iszero [4],.wvar 6,.wvar 7]
#guard checks (below m64 (2^64)) (.require 4 [] (.finish [2])) = some 0
#guard checks (above m64 m64) (.require 5 [] (.finish [2])) = some 0
#guard only ⟨below m64 (2^64),.require 4 [] (.finish [2])⟩ [⟨below m64 m64,.require 4 [] (.finish [2])⟩,
  ⟨below (2^65-1) (2^64),.require 4 [] (.finish [2])⟩]
#guard only ⟨above m64 m64,.require 5 [] (.finish [2])⟩ [⟨above m64 (m64-1),.require 5 [] (.finish [2])⟩,
  ⟨above (2^65-1) m64,.require 5 [] (.finish [2])⟩]

-- The address of a creation is one, and no other answer is known to be.
private def child : Nodes := [.num 0,.wvar 1,.num addr,.op .and [1,2],.wvar 4]
private def creates (salt : Option Nat) (p : Flow) : Flow := .create 0 salt (.plain (.words [])) 1 p
#guard [none,some 0].all fun salt => becomes child (creates salt (.finish [3])) (creates salt (.finish [1])) &&
  only ⟨child,creates salt (.finish [3])⟩ [⟨child.set 2 (.num (addr-1)),creates salt (.finish [3])⟩,
    ⟨child.set 2 (.num (2^159-1)),creates salt (.finish [3])⟩]
#guard ([.look .gas 1,.look (.codeHash 0) 1,.reply 0 1,.arg 0 1,.closed (.words .ecRecover) [0,0,0,0] 1,.read .origin 1] : List (Flow → Flow)).all
  fun f => bareWord child (f (.finish [3])) 3 1 (f (.finish [1]))
-- That it has one bit less is no proposal that passes.
#guard (tidied ⟨child,creates none (.finish [3])⟩).any fun (b,t) =>
  t.bits.contains (1,addr) && !tidyOk ⟨child,creates none (.finish [3])⟩ b {t with bits := (1,2^159-1) :: t.bits.erase (1,addr)}

-- A call answers with a flag, and nothing else does.
private def sent : Nodes := [.num 0,.wvar 1,.num 1,.op .and [1,2],.wvar 4]
#guard becomes sent (.ask (.call 0 0 0) (.words []) 1 (.finish [3])) (.ask (.call 0 0 0) (.words []) 1 (.finish [1]))
#guard ([.look .gas 1,.reply 0 1,.arg 0 1] : List (Flow → Flow)).all fun f => bareWord sent (f (.finish [3])) 3 1 (f (.finish [1]))

/-! ### Tests on the way -/

-- `x ≤ addr` and then `x & addr`.
private def ranged (bound : Nat) : Nodes := [.word 4,.num bound,.op .lt [1,0],.op .iszero [2],.wvar 4,.num addr,.op .and [0,5],.wvar 7,.wvar 8]
#guard becomes (ranged addr) (.require 3 [] (.finish [6])) (.require 3 [] (.finish [0]))
#guard only ⟨ranged addr,.require 3 [] (.finish [6])⟩ [
  ⟨ranged (addr+1),.require 3 [] (.finish [6])⟩,⟨ranged addr,.require 2 [] (.finish [6])⟩,
  ⟨ranged addr,.finish [6]⟩]
#guard bareWord (ranged (addr+1)) (.require 3 [] (.finish [6])) 6 0 (.require 3 [] (.finish [0]))
#guard bareWord (ranged addr) (.require 2 [] (.finish [6])) 6 0 (.require 2 [] (.finish [0]))
-- `x < c` bounds `x` too, if `c` has no more bits.
private def under (c : Nat) : DAG.Entry :=
  ⟨[.word 4,.num c,.op .lt [0,1],.wvar 3,.num addr,.op .and [0,4],.wvar 6],.require 2 [] (.finish [5])⟩
#guard only (under addr) [under (2^160+1),under (2^256-1)]
-- Both sides of an AND that is not zero are not, and both of an OR that is zero are.
private def sided (o : Tarn.Op) (a b : Nat) : DAG.Entry :=
  ⟨[.word 4,.word 36,.op o [0,1],.op .iszero [2],.wvar 4,.op .iszero [0],.op .iszero [1],.wvar 7,.wvar 8],
   .require a [] (.require b [] (.finish []))⟩
#guard [0,1].all fun b => only (sided .and 2 b) [sided .or 2 b,sided .xor 2 b,sided .add 2 b,sided .and 3 b]
#guard [5,6].all fun b => only (sided .or 3 b) [sided .and 3 b,sided .xor 3 b,sided .add 3 b,sided .or 2 b]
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

-- A word that is equal to one of 64 bits has no more.
private def equals (test : Tarn.Kernel.Node) : Nodes :=
  [.word 4,.word 36,.num m64,.op .and [1,2],test,.wvar 5,.op .and [0,2],.wvar 7,.wvar 8]
private def told : Flow := .require 4 [] (.finish [6])
#guard becomes (equals (.op .eq [0,3])) told (.require 4 [] (.finish [0]))
-- Equal to a word without a bound, not equal, equal words of others, and no test.
#guard only ⟨equals (.op .eq [0,3]),told⟩ [⟨equals (.op .eq [0,1]),told⟩,⟨equals (.op .xor [0,3]),told⟩,
  ⟨equals (.op .eq [1,3]),told⟩,⟨equals (.op .eq [0,3]),.finish [6]⟩]
#guard [Tarn.Kernel.Node.op .eq [0,1],.op .xor [0,3],.op .eq [1,3]].all fun test =>
  bareWord (equals test) told 6 0 (.require 4 [] (.finish [0]))
-- The arm where the words differ keeps its mask.
private def either : DAG.Entry :=
  ⟨[.word 4,.word 36,.num m64,.op .and [1,2],.op .eq [0,3],.op .and [0,2],.wvar 6,.op .and [0,2],.wvar 8,.wvar 9],
   .choose 4 (.finish [5]) (.finish [7])⟩
#guard (tidied either).any fun (b,t) => match b.body with
  | .choose i (.finish [0]) (.finish [j]) => j != 0 &&
      !tidyOk either ⟨b.nodes,.choose i (.finish [0]) (.finish [0])⟩ {t with to := t.to.set 7 (some 0)}
  | _ => false
-- A flag is one where it equals one. A word of two bits, and zero, are not that.
private def flag (bits c : Nat) : Nodes := [.word 4,.num bits,.op .and [0,1],.num c,.op .eq [2,3],.wvar 5]
#guard becomes (flag 1 1) (.finish [4]) (.finish [2])
#guard only ⟨flag 1 1,.finish [4]⟩ [⟨flag 3 1,.finish [4]⟩,⟨flag 1 0,.finish [4]⟩,⟨flag 3 2,.finish [4]⟩]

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
private def loop (p q : Flow) : Flow := .loop ⟨3,0,7,5,1,[4],[0],false⟩ p q
private def walk (i : Nat) : Flow := loop (.require i [] (.next [4] [5])) (.finish [4])
#guard checks turns (walk 7) = some 0
#guard checks turns (walk 8) = some 1
#guard only ⟨turns,walk 7⟩ [⟨turns,walk 8⟩]
-- After the last turn it failed.
#guard checks turns (loop (.next [4] [5]) (.require 7 [] (.finish [4]))) = some 1

-- There the index is the count, and `i < n` is false. In a turn neither is so.
private def last : Nodes := turns.set 11 (.op .iszero [7]) |>.set 8 (.wvar 8)
#guard checks last (loop (.next [4] [5]) (.require 11 [] (.finish [4]))) = some 0
#guard needed (turns.set 8 (.op .iszero [7])) (loop (.require 8 [] (.next [4] [5])) (.finish [4]))
private def stored (turn : Bool) : DAG.Entry := ⟨turns,if turn then loop (.write false 0 3 (.next [4] [5])) (.finish [4])
  else loop (.next [4] [5]) (.write false 0 3 (.finish [4]))⟩
/-- The count is stored in place of the index. -/
private def asCount (turn : Bool) : Bool := (tidied (stored turn)).any fun (b,t) =>
  let n := (t.to.getD 1 none).getD 0
  match b.body with
  | .loop h (.write false k v p) q => v != n && tidyOk (stored turn) ⟨b.nodes,.loop h (.write false k n p) q⟩ t
  | .loop h p (.write false k v q) => v != n && tidyOk (stored turn) ⟨b.nodes,.loop h p (.write false k n q)⟩ t
  | _ => false
#guard asCount false && !asCount true && (tidied (stored true)).isSome
-- An index has no more bits than the count.
private def bounded (bits : Nat) : DAG.Entry :=
  ⟨[.num 0,.word 4,.num bits,.op .and [1,2],.num 1,.wvar 5,.op .add [5,4],.wvar 7,.op .lt [5,3],
    .num m64,.op .and [5,9],.wvar 11,.wvar 12,.wvar 13,.wvar 14,.wvar 15],
   .loop ⟨5,0,8,6,3,[],[],false⟩ (.write false 0 10 (.next [] [])) (.finish [])⟩
#guard only (bounded m64) [bounded (2^65-1),bounded (2^256-1)]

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

/-! ### Arms that meet -/

-- `x < c`, a word of each arm for the join, and what is asked after it. The
-- lines are the end of each arm, the join and its word.
private def meets : Nodes :=
  [.word 4,.word 36,.num m64,.op .and [1,2],.op .lt [0,1],.wvar 5,.wvar 6,.wvar 7,.wvar 8,
   .op .and [8,2],.op .lt [8,0],.op .lt [8,1],.wvar 12,.wvar 13]
private def meet (y n : Nat) (p : Flow) : Flow := .branch 4 (.alias y 8 .pass) (.alias n 8 .pass) p
-- What was known before the test is known after the join.
private def before : DAG.Entry :=
  ⟨[.word 4,.word 36,.op .lt [0,1],.wvar 3,.op .lt [1,0],.wvar 5,.wvar 6,.wvar 7,.wvar 8,.wvar 9,.wvar 10],
   .require 2 [] (.branch 4 (.alias 0 8 .pass) (.alias 1 8 .pass) (.require 2 [] (.finish [8])))⟩
#guard (tidied before).any fun (b,_) => requires b.body == 1
-- What an arm knew is not, and neither is that the test failed or held.
#guard checks meets (meet 0 1 (.require 4 [] (.finish [8]))) = some 1
#guard needed meets (meet 0 1 (.require 4 [] (.finish [8])))
-- The word has whatever bits an arm gives it, though both give 64.
#guard (tidied ⟨meets,meet 3 3 (.finish [9])⟩).any fun (b,t) => match b.body with
  | .branch i p q (.finish [k]) => t.to.getD 8 none != some k &&
      !tidyOk ⟨meets,meet 3 3 (.finish [9])⟩ ⟨b.nodes,.branch i p q (.finish [(t.to.getD 8 none).getD 0])⟩
        {t with to := t.to.set 9 (t.to.getD 8 none)}
  | _ => false
/-- `f` makes another second entry of the proposal, and that is refused. -/
private def spoilt (a : DAG.Entry) (f : DAG.Entry → DAG.Tidy → Option (DAG.Entry × DAG.Tidy)) : Bool :=
  (tidied a).any fun (b,t) => (f b t).any fun (b,t) => !tidyOk a b t
private def met : DAG.Entry := ⟨meets,meet 0 1 (.finish [8])⟩
-- An arm gives the word of the other arm, or none.
#guard spoilt met fun b t => match b.body with
  | .branch i (.alias _ j .pass) (.alias y k .pass) r => some (⟨b.nodes,.branch i (.alias y j .pass) (.alias y k .pass) r⟩,t)
  | _ => none
#guard spoilt met fun b t => match b.body with
  | .branch i p (.alias ..) r => some (⟨b.nodes,.branch i p .pass r⟩,t)
  | _ => none
-- The arms change places.
#guard spoilt met fun b t => match b.body with
  | .branch i p q r => some (⟨b.nodes,.branch i q p r⟩,t)
  | _ => none
-- The plan leaves out the join's word, or says that the arms bind it later.
#guard spoilt met fun b t => match t.plan with
  | .step lo hi s p (.step _ h s' q o) => some (b,{t with plan := .step lo hi s p (.step h h s' q o)})
  | _ => none
#guard spoilt met fun b t => match t.plan with
  | .step lo hi s p (.step l h s' q o) => some (b,{t with plan := .step lo hi s p (.step l (h-1) s' q o)})
  | _ => none
-- A word that nothing reads after the join goes from both arms, whether the
-- word beside it that is read comes before it or after it.
private def pair (p : Flow) : DAG.Entry :=
  ⟨[.word 4,.word 36,.op .lt [0,1],.wvar 3,.wvar 4,.wvar 5,.wvar 6,.wvar 7,.op .add [6,0],.op .add [7,0],.wvar 10],
   .branch 2 (.alias 0 6 (.alias 1 7 .pass)) (.alias 1 6 (.alias 0 7 .pass)) p⟩
private def unread : DAG.Entry := ⟨meets,meet 0 1 (.finish [0])⟩
#guard (tidied unread).any (·.1.body matches .branch _ .pass .pass (.finish [0]))
#guard [8,9].all fun x => (tidied (pair (.finish [x]))).any (·.1.body matches
  .branch _ (.alias _ _ .pass) (.alias _ _ .pass) (.finish [_]))
#guard (tidied (pair (.finish [8,9]))).any (·.1.body matches .branch _ (.alias _ _ (.alias ..)) (.alias _ _ (.alias ..)) _)
-- The same proposal is wrong where the word is read. It has no node then, and
-- `at_` says 0 for it, which is what the second entry returns here.
#guard only unread [met]
#guard only (pair (.finish [8])) [pair (.finish [9]),pair (.finish [8,9])]
#guard only (pair (.finish [9])) [pair (.finish [8]),pair (.finish [8,9])]
-- Only one arm leaves it out.
#guard spoilt met fun b t => match b.body,t.plan with
  | .branch i (.alias _ _ p) q r,.step lo hi s (.step l h _ p' o) o' =>
    some (⟨b.nodes,.branch i p q r⟩,{t with plan := .step lo hi s (.step l h true p' o) o'})
  | _,_ => none
-- A write of an arm stays.
#guard spoilt ⟨[.word 4,.word 36,.op .lt [0,1],.wvar 3,.wvar 4,.wvar 5,.wvar 6,.wvar 7,.wvar 8],
    .branch 2 (.write false 0 1 (.alias 0 7 .pass)) (.alias 1 7 .pass) (.finish [7])⟩ fun b t => match b.body with
  | .branch i (.write _ _ _ p) q r => some (⟨b.nodes,.branch i p q r⟩,t)
  | _ => none

/-! ### Entries that are left as they are -/

-- Arms that meet again without a line for the join: the trace says why, and
-- the entry is that of `fuse`.
private def silent : DAG.Entry :=
  ⟨[.word 4,.wvar 1,.wvar 2,.op .iszero [0],.wvar 4],.branch 0 .pass .pass (.finish [0])⟩
#guard silent.tidied.1.body == silent.fuse.body && silent.tidied.2 == some "tidy skipped: a join has no line"
#guard (DAG.Entry.mk (count m64) bump).tidied.2 == none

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
    facts [.word 4,.word 36,.op .lt [0,1]] false 2 = [] := by decide +kernel
-- A test of two words is a fact itself, and says of neither that it is an address.
example : facts [.word 4,.word 36,.op .lt [0,1]] true 2 = [2] := by decide +kernel
-- Both sides of a conjunction that held, neither of one that failed.
private def two : Nodes := [.word 4,.word 36,.num (2^160),.op .lt [0,2],.op .lt [1,2],.op .and [3,4]]
example : facts two true 5 = [1,0] ∧ facts two false 5 = [] := by decide +kernel
-- Both sides of a disjunction that failed, neither of one that held.
private def oneOf : Nodes := [.word 4,.num addr,.op .lt [1,0],.word 36,.op .lt [1,3],.op .or [2,4]]
example : facts oneOf false 5 = [3,0] ∧ facts oneOf true 5 = [] := by decide +kernel
-- A word that is a constant below 2^160, whichever comes first. The arm where
-- it is not, a larger constant and another word say nothing.
example : facts [.word 4,.num 64,.op .eq [0,1]] true 2 = [0] ∧ facts [.word 4,.num 64,.op .eq [1,0]] true 2 = [0] ∧
    facts [.word 4,.num 64,.op .eq [0,1]] false 2 = [] ∧ facts [.word 4,.num (2^160),.op .eq [0,1]] true 2 = [] ∧
    facts [.word 4,.word 36,.op .eq [0,1]] true 2 = [] := by decide +kernel
-- A length that a mask bounds keeps one test, since the checker of the code
-- learns it from nothing else. Where no bytes are copied both tests go.
private def masked : Nodes :=
  [.word 4,.num 0xffffffff,.op .and [0,1],.num (2^64),.op .lt [2,3],.wvar 5,.num 0xffffffff,.op .and [0,6],
   .op .lt [7,3],.wvar 9,.wvar 10,.num 128,.op .add [11,2],.wvar 13,.wvar 14,.wvar 15]
private def copied : Flow := .built 128 11 (.raw 0 2 12 (.done 2)) {} (.log []) (.finish [])
#guard checks masked (.require 4 [] (.require 8 [] copied)) = some 1
#guard checks (masked.take 11) (.require 4 [] (.require 8 [] (.finish [2]))) = some 0
-- The same while a buffer is open, where the test and the copy have a length
-- each. `len k c` is node `k` as the length of word `c`, from the constant
-- before it.
private def mask32 (k c : Nat) : Nodes := [.num 0xffffffff,.op .and [c,k-1]]
private def mask16 (k c : Nat) : Nodes := [.num 0xffff,.op .and [c,k-1]]
private def top32 (k c : Nat) : Nodes := [.num 224,.op .shr [k-1,c]]
private def testing (c : Nat) (tested copied : Nat → Nat → Nodes) : DAG.Entry :=
  ⟨[.word 4,.word 36,.wvar 2,.num 128] ++ tested 5 c ++ [.num (2^64),.op .lt [5,6],.wvar 8] ++ copied 10 0 ++
    [.op .add [3,10],.wvar 12,.wvar 13,.wvar 14],
   .built 128 3 (.require 7 [] (.raw 1 10 11 (.done 10))) {} (.log []) (.finish [])⟩
/-- For each length that is copied, whether the checker of the code knows it. -/
private def bounds (a : DAG.Entry) : Option (List Bool) :=
  (tidied a).map fun (b,_) => (Tidying.lengths b.nodes (· == ·) b.body []).map (·.2)

#guard [mask32,mask16,top32].all fun len => bounds (testing 0 len len) == some [true]
-- The test is of another word, or of other bits of it.
#guard bounds (testing 1 mask32 mask32) == some [false] && bounds (testing 0 mask16 mask32) == some [false] &&
  bounds (testing 0 mask32 mask16) == some [false] && bounds (testing 0 top32 mask32) == some [false]
#guard only (testing 0 mask32 mask32) [testing 1 mask32 mask32,testing 0 mask16 mask32,testing 0 mask32 mask16]

/-- Both sides of a test copy the bytes, and the first alone tests the length. -/
private def oneSide : DAG.Entry :=
  ⟨[.word 4,.word 36,.wvar 2,.num 128] ++ mask32 5 0 ++ [.num (2^64),.op .lt [5,6],.wvar 8] ++ mask32 10 0 ++
    [.op .add [3,10],.wvar 12] ++ mask32 14 0 ++ [.op .add [3,14],.wvar 16,.wvar 17,.wvar 18,.wvar 19],
   .built 128 3 (.fork 1 (.require 7 [] (.raw 1 10 11 (.done 10))) (.raw 1 14 15 (.done 14))) {} (.log []) (.finish [])⟩
#guard bounds oneSide == some [true,false]

-- A fact about a word goes when the word is bound again.
example : kept [.word 4,.wvar 1,.op .add [0,1]] [1] [0,1,2] = [0] := by decide +kernel

-- A buffer may start higher than in the source. Where it ends moves with it, as
-- the word that a loop carries does, and how many bytes it has does not.
private def ends : Nodes :=
  [.word 4,.num 0,.num 32,.num 1,.wvar 4,.num 64,.wvar 6,.wvar 7,.op .lt [6,0],.op .add [6,3],.op .sub [7,5],.wvar 11,.wvar 12,
   .op .add [7,2]] ++ (List.range 12).map fun k => .wvar (14+k)
/-- Lists the slots 0, 1 and on, as many as the call says, or `x` in place of each. -/
private def listed (x : Nat := 12) (size : Nat := 10) : DAG.Entry := ⟨ends,.built 64 5
  (.loop ⟨6,1,8,9,0,[7],[5],false⟩ 7 (.bytes 32) (.read (.slot 6) 12 (.put x 13 (.next [7] [13]))) (.done size)) {} (.log []) (.finish [])⟩

-- A dominating equality may name the literal by an earlier argument.
-- The buffer exit still has to certify the count named by the loop.
private def equalCount : DAG.Entry :=
  ⟨[.word 4,.num 256,.op .eq [0,1],.wvar 3,.num 0,.num 32,.num 1,.wvar 7,.num 64,
    .wvar 9,.wvar 10,.op .lt [9,1],.op .iszero [11],.op .add [9,6],.op .sub [10,8],
    .wvar 15,.wvar 16,.op .add [10,5]] ++ (List.range 12).map (fun k => .wvar (18+k)),
   .require 2 [] (.built 64 8 (.loop ⟨9,4,11,13,1,[10],[8],false⟩ 10 (.bytes 32)
     (.read (.slot 9) 16 (.put 16 17 (.next [10] [17]))) (.done 14)) {} (.log []) (.finish []))⟩

#guard (tidied equalCount).any fun (b,_) => match b.body with
  | .require _ _ (.built _ _ (.loop h ..) ..) =>
    b.nodes[h.count]? == some (.num 256) && (filledFacts b.nodes h []).contains (h.test+1)
  | _ => false

-- An ordinary loop needs the same count for headOk, even without
-- the adjacent exit comparison that establishes the fill bound.
#guard (tidied {equalCount with nodes := equalCount.nodes.set 12 (.num 0)}).any fun (b,_) =>
  match b.body with
  | .require _ _ (.built _ _ (.loop h ..) ..) =>
    b.nodes[h.test]? == some (.op .lt [h.i,h.count]) && !(filledFacts b.nodes h []).contains (h.test+1)
  | _ => false

private def raised (a : DAG.Entry) (to : Nat) : Option (DAG.Entry × DAG.Tidy) :=
  match Tidying.find a (under := [to]) with
  | .ok r => if tidyOk a r.entry r.tidy then some (r.entry,r.tidy) else none
  | .error _ => none
private def starts (b : DAG.Entry) (base : Nat) : Bool := match b.body with
  | .built at_ i (.loop h ..) .. => at_ == base && b.nodes[i]? == some (.num base) && h.xs == [i]
  | .built at_ i .. => at_ == base && b.nodes[i]? == some (.num base)
  | _ => false

#guard [64,320].all fun to => (raised listed to).any (starts ·.1 to)
-- Lower than it was there is no such start.
#guard (raised listed 32).any (starts ·.1 64)
-- The length and its test are one from there too.
#guard (raised (testing 0 mask32 mask32) 320).any fun (b,_) => starts b 320 &&
  (Tidying.lengths b.nodes (· == ·) b.body []).map (·.2) == [true]
-- The list may not have its own end as a word: from another start that is
-- another one.
#guard (tidied (listed 7)).isSome && (raised (listed 7) 320).isNone
-- Where the end is also how many bytes are handed over, that stays as it was.
#guard (raised (listed 12 7) 320).any fun (b,_) => match b.body with
  | .built _ _ (.loop _ _ _ _ (.done n)) .. => match b.nodes[n]? with
    | some (.op .sub [7,k]) => b.nodes[k]? == some (.num 256)
    | _ => false
  | _ => false
#guard (raised listed 320).any fun (b,t) => [listed 7,listed 6].all fun o => !tidyOk o b t

/-! ### Guards and identities while a buffer is open -/

-- A cell at (x + 0) has address (base + (x << 5)) + 0. Even the
-- zero displacement has to occur on both sides of the spot check.
private def displaced : DAG.Entry :=
  ⟨[.wvar 0,.num 64,.word 0,.num 1,.op .and [2,3],.num 0,.op .add [4,5],
    .num 5,.op .shl [7,4],.op .add [8,1],.op .add [9,5],.num 2,.num 64,.wvar 13,.wvar 14],
   .built 64 1 (.poke 0 6 11 10 3 (.done 12)) {} .ret .pass⟩

#guard [64,320].all fun base => (raised displaced base).any fun (b,_) =>
  match b.body with
  | .built _ start (.poke _ i n a _ _) .. =>
    spot (bare b.nodes) (· == start) (some base) a i && isBelow (bare b.nodes) [] i n
  | _ => false


-- The address for 1 + 1 ends in an absolute address for cell 1.
-- Its equal-valued payload and the relative stride must stay fixed.
private def absoluteCell : DAG.Entry :=
  ⟨[.wvar 0,.num 64,.num 1,.op .add [2,2],.num 96,.num 32,.op .add [4,5],
    .num 3,.num 96,.wvar 9,.wvar 10],
   .built 64 1 (.poke 0 3 7 6 8 (.done 8)) {} .ret .pass⟩

#guard [64,320].all fun base => (raised absoluteCell base).any fun (b,_) =>
  match b.body with
  | .built _ start (.poke _ i _ a x _) .. =>
    spot (bare b.nodes) (· == start) (some base) a i && b.nodes[x]? == some (.num 96)
  | _ => false

-- A poke can be the first use of a long scalar chain. Each addition
-- shares its operands, so walking paths instead of nodes is infeasible.
private def deepPoke (base : Nat) (off := 4) : DAG.Entry :=
  let chain : Nodes := (List.range 97).map fun i => .op .add [4+i,4+i]
  ⟨[.wvar 0,.num base,.num 0,.num 1,.word off] ++ chain ++ [.num 32,.wvar 103,.wvar 104],
   .built base 1 (.poke 0 2 3 1 101 (.done 102)) {} .ret .pass⟩

private def deepPlan : DAG.Tidy := ⟨id_ 105,[],.step 0 0 false .done .done⟩

#guard (tidied (deepPoke 64)).isSome
#guard (raised (deepPoke 64) 320).any (starts ·.1 320)
#guard !tidyOk (deepPoke 64) (deepPoke 320 36) deepPlan

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem deepPoke_same : (deepPoke 320).Same (deepPoke 64) :=
  tidy_eval (t := deepPlan) (by decide +kernel)

/-- info: 'Test.Tx.Tidy.deepPoke_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deepPoke_same

/-- The mask and the sum are both absent from the proposed graph. -/
private def pushed (mask add : Nat) : DAG.Entry :=
  ⟨[.word 4,.wvar 1,.num 64,.num mask,.op .and [0,3],.num add,.op .add [4,5],
    .num 32,.op .add [2,7],.wvar 9,.wvar 10],
   .built 64 2 (.put 6 8 (.done 7)) {} .ret .pass⟩
private def barePush : DAG.Entry :=
  ⟨[.word 4,.wvar 1,.num 64,.num 32,.op .add [2,3],.wvar 5,.wvar 6],
   .built 64 2 (.put 0 4 (.done 3)) {} .ret .pass⟩
private def pushPlan : DAG.Tidy :=
  ⟨[some 0,some 1,some 2,none,some 0,none,some 0,some 3,some 4,some 5,some 6],[(5,0)],
    .step 0 1 false .done .done⟩

example : tidyOk (pushed (2^256-1) 0) barePush pushPlan = true := by decide +kernel
example : tidyOk (pushed (2^256-2) 0) barePush pushPlan = false ∧
    tidyOk (pushed (2^256-1) 1) barePush pushPlan = false := by decide +kernel
#guard becomes (pushed (2^256-1) 0).nodes (pushed (2^256-1) 0).body barePush.body

/-- The item guard repeats the turn test at a different node. The word
    after the loop must still be checked, even if there were no turns. -/
private def items (x y : Nat) (check : Bool) (after_ := false) : DAG.Entry :=
  let guard := fun p => if check then Grow.require 12 [] p else p
  let body := Grow.put 14 15 (.next [7] [15])
  ⟨ends.take 12 ++ [.op .lt [x,y],.wvar 13,.read 6,.op .add [7,2]] ++
    (List.range 9).map (fun k => .wvar (16+k)),
   .built 64 5 (.loop ⟨6,1,8,9,0,[7],[5],false⟩ 7 (.bytes 32)
     (if after_ then body else guard body) (if after_ then guard (.done 10) else .done 10)) {} .ret .pass⟩

private def turnPlan : DAG.Tidy := ⟨id_ 25,[],.step 0 4 false .done .done⟩
example : tidyOk (items 6 0 true) (items 6 0 false) turnPlan = true := by decide +kernel
-- A different length, the length itself as index, and the same test at exit.
example : tidyOk (items 6 3 true) (items 6 3 false) turnPlan = false ∧
    tidyOk (items 0 0 true) (items 0 0 false) turnPlan = false ∧
    tidyOk (items 6 0 true true) (items 6 0 false) turnPlan = false := by decide +kernel
#guard (tidied (items 6 0 true)).any fun (b,_) => match b.body with
  | .built _ _ (.loop _ _ _ (.put ..) _) .. => true
  | _ => false
#guard only (items 6 0 true) [items 6 3 true,items 0 0 true]

-- The bit mask for a remainder is a whole word. Bounds.two gives 0 through
-- 9, enough for the first test, but the remainder can be 9.
private def remainder (limit : Nat) (check : Bool) : DAG.Entry :=
  let p := Grow.put 4 9 (.done 8)
  ⟨[.word 4,.wvar 1,.num 64,.num 10,.op .mod [0,3],.num limit,.op .lt [4,5],
    .wvar 7,.num 32,.op .add [2,8],.wvar 10,.wvar 11],
   .built 64 2 (if check then .require 6 [] p else p) {} .ret .pass⟩
private def modPlan : DAG.Tidy := ⟨id_ 12,[(3,10)],.step 0 1 false .done .done⟩
example : tidyOk (remainder 10 true) (remainder 10 false) modPlan = true ∧
    tidyOk (remainder 9 true) (remainder 9 false) modPlan = false := by decide +kernel
#guard only (remainder 10 true) [remainder 9 true]

-- A fork learns its own test only after evaluating it. The opposite arm
-- cannot borrow the fact, even when it repeats exactly the same check.
private def guarded (left right : Bool) : DAG.Entry :=
  let guard := fun yes => if yes then Grow.require 3 [] (.done 4) else .done 4
  ⟨[.word 4,.wvar 1,.num 64,.op .iszero [0],.num 0,.wvar 5,.wvar 6,.wvar 7,.wvar 8],
   .built 64 2 (.fork 3 (guard left) (guard right)) {} .ret .pass⟩

example : tidyOk (guarded true true) (guarded false true) ⟨id_ 9,[],.step 0 1 false .done .done⟩ = true ∧
    tidyOk (guarded true true) (guarded false false) ⟨id_ 9,[],.step 0 1 false .done .done⟩ = false := by decide +kernel
#guard (tidied (guarded true true)).any fun (b,_) => match b.body with
  | .built _ _ (.fork i (.done _) (.require j _ _)) .. => i == j && b.nodes[i]? == some (.op .iszero [0])
  | _ => false

#guard (raised (guarded true true) 320).any fun (b,_) => starts b 320

-- Each addition reads the same dropped child twice. The last node has
-- over a billion paths to the leaf, but only 32 nodes to visit. No source
-- node can claim a match in the empty target.
private def diamond : Match :=
  let g := [.word 4] ++ (List.range 31).map fun i => .op .add [i,i]
  ⟨bare g,bare [],.nil,.nil⟩

-- Successive writes share a dropped cone. Only the source walk is
-- reusable, and a new arm must be able to learn from its guard.
#guard let w := diamond.pairing.wants [31] [0] {}
       let z := diamond.pairing.wants [31,30,29] [0,0,0] w
       w.walked == 2^32-1 && z.walked == w.walked && z.done == 0 &&
         (diamond.pairing.arm z true 0).walked == 0
private def writes (base : Nat) : DAG.Entry :=
  {deepPoke base with body := .built base 1 (.poke 0 2 3 1 100 (.poke 0 2 3 1 101 (.done 102))) {} .ret .pass}

#guard tidyOk (writes 64) (writes 320) deepPlan
#guard (diamond.prepare 32 31 {}).seen == 2^32-1
example : (diamond.prepare 32 31 {}).done = 0 := by decide +kernel

/-- info: 'Tarn.Tx.DAG.tidy_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.tidy_eval

-- Checked additions and a subtraction. The second test refers to the
-- result of arithmetic that used to run only after the first check.
private def sums (d := panicBytes 17) : DAG.Entry :=
  ⟨[.word 4,.word 36,.op .add [0,1],.op .lt [2,0],.op .iszero [3],.wvar 5,
    .op .add [2,1],.op .lt [6,2],.op .iszero [7],.wvar 9,
    .op .lt [6,0],.op .iszero [10],.wvar 12,.wvar 13],
   .require 4 (panicBytes 17) (.require 8 d (.require 11 (panicBytes 17) (.finish [6])))⟩

-- The product check is a choice whose false arm names the selector
-- and code separately. The subtraction has a literal payload.
private def checkedProduct (code := 17) : DAG.Entry :=
  ⟨[.word 4,.word 36,.op .mul [0,1],.op .div [2,0],.op .eq [3,1],
    .op .iszero [0],.op .or [5,4],.op .lt [2,1],.op .iszero [7],.wvar 9,
    .wvar 10,.num 0x4e487b71,.num code,.wvar 13,.wvar 14],
   .choose 6 (.require 8 (panicBytes 17) (.finish [2])) (.revert (.typed 11 [12]))⟩

private def oneCheck (a : DAG.Entry) : Bool :=
  (tidied a).any fun (b,_) => match b.body with
    | .require _ d (.finish _) => d == panicBytes 17
    | _ => false

#guard oneCheck sums
#guard oneCheck checkedProduct
#guard only sums [sums (panicBytes 18),
  {sums with body := .require 4 (panicBytes 17) (.write false 0 2 (.require 8 (panicBytes 17)
    (.require 11 (panicBytes 17) (.finish [6]))))}]
#guard only checkedProduct [checkedProduct 18]

-- When a checked product becomes a require, the cut must still check
-- the false arm's panic code before proving the continuation separately.
private def productGuard (code := 17) : DAG.Entry :=
  {checkedProduct code with body := .choose 6 (.finish [2]) (.revert (.typed 11 [12]))}

#guard (tidied productGuard).any fun (b,t) =>
  let m := t.paired productGuard b
  let changed := t.paired (productGuard 18) b
  match m.split 2 productGuard.body t.plan {} b.body with
  | .cut (1,1) on _ =>
    m.cuts (1,1) productGuard.body t.plan {} b.body on &&
    !changed.cuts (1,1) productGuard.body t.plan {} b.body on
  | _ => false

#guard checks sums.nodes (sums (panicBytes 18)).body == some 3

-- A hash between two guards cannot be charged to the first failure,
-- even if the result turns out to be dead on the successful path.
private def spaced (gap : Tarn.Kernel.Node) : DAG.Entry :=
  ⟨[.word 4,.word 36,.op .lt [0,1],.op .iszero [2],.wvar 4,gap,
    .op .lt [1,0],.op .iszero [6],.wvar 8,.wvar 9],
   .require 3 (panicBytes 17) (.require 7 (panicBytes 17) (.finish [0]))⟩

#guard only (spaced (.num 1)) [spaced (.keccak [0]),spaced (.op .exp [0,1]),spaced .size]
#guard (tidied (spaced (.keccak [0]))).any fun (b,_) => requires b.body == 2

-- A checked square bounds the word tightly enough to double it.
private def doubling (shift : Nat) : DAG.Entry :=
  ⟨[.word 4,.num shift,.op .shr [1,0],.op .iszero [2],.wvar 4,
    .op .add [0,0],.op .lt [5,0],.op .iszero [6],.wvar 8,.wvar 9],
   .require 3 (panicBytes 17) (.require 7 (panicBytes 17) (.finish [5]))⟩

#guard only (doubling 128) [doubling 256]
#guard only (doubling 255) [doubling 256]

private def factor (op : Tarn.Op) (x : Nat) : DAG.Entry :=
  ⟨[.word 4,.word 36,.op op [0,1],.wvar 3,.wvar 4,.wvar 5],
   .require 2 (panicBytes 18) (.require x (panicBytes 18) (.finish [2]))⟩

#guard only (factor .mul 0) [factor .add 0]
#guard only (factor .mul 1) [factor .add 1]

-- The unit distance test may replace either direction of the comparison,
-- but cannot stand for the distance itself or a test with a larger radius.
private def adjacent (x y radius : Nat) : DAG.Entry :=
  ⟨[.word 4,.word 36,.op .lt [x,y],.num 0,.op .eq [2,3],.op .iszero [4],
    .op .sub [y,x],.wvar 7,.op .sub [x,y],.wvar 9,.wvar 10,.wvar 11,
    .num radius,.op .lt [11,12],.wvar 14],
   .branch 5 (.alias 6 11 .pass) (.alias 8 11 .pass) (.finish [13])⟩

#guard (tidied (adjacent 0 1 2)).any (·.1.body matches .finish [_])
#guard (tidied (adjacent 1 0 2)).any (·.1.body matches .finish [_])
#guard only (adjacent 0 1 2) [adjacent 0 1 3,
  {(adjacent 0 1 2) with body := .branch 5 (.alias 6 11 .pass) (.alias 8 11 .pass) (.finish [11])}]

end Test.Tx.Tidy
