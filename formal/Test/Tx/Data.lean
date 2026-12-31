/- Tables of constants: what the reader refuses, what it does with an index that
   is known, and when the rule takes an index or a table. What compiles is in
   tests/tables. -/
import Tarn
import Tarn.Tx.Generate
import Tarn.Surface.Table

namespace Test.Tx.Data
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface Tarn.Tx.DAG

table! primes : Array Nat := #[2,3,5,7]
table! none_ : Array Nat := #[]

/-! ### What the reader refuses -/

-- An entry that an argument gives is in no table of the code.
def mixed (x i : U256) : Tx U256 := do
  return .ofNat (← Core.tableGet #[x.val,2] i.val)
/--
error: a table is a constant of the contract, a `table!`
-/
#guard_msgs (substring := true) in contract mixeds [mixed "mixed(uint256,uint256)(uint256)"]

def nothing (i : U256) : Tx U256 := do
  return .ofNat (← Core.tableGet none_ i.val)
/--
error: a table of constants has no entry
-/
#guard_msgs (substring := true) in contract nothings [nothing "nothing(uint256)(uint256)"]

/-! ### What it reads -/

def known : Tx U256 := do return .ofNat (← Core.tableGet primes 3)
def masked (i : U256) : Tx U256 := do return .ofNat (← Core.tableGet primes (i &&& 3).val)
def tested (i : U256) : Tx U256 := do return .ofNat (← Core.tableGet primes i.val)
-- A mask of 7 leaves indices past the end.
def wide (i : U256) : Tx U256 := do return .ofNat (← Core.tableGet primes (i &&& 7).val)

contract knowns [known "known()(uint256)"]
contract maskeds [masked "masked(uint256)(uint256)"]
contract testeds [tested "tested(uint256)(uint256)"]
contract wides [wide "wide(uint256)(uint256)"]

/-- How many entries the steps read, and how many panics with 0x32 they have. -/
private def counts (e : Entry) : Nat × Nat := go e.body
where
  go : Flow → Nat × Nat
    | .read (.data xs _) _ p => let (a,b) := go p; (a + (if xs = [2,3,5,7] then 1 else 100),b)
    | .choose _ a b => let (x,y) := (go a,go b); (x.1 + y.1,x.2 + y.2)
    | .read _ _ p | .require _ _ p | .method p => go p
    | .revert (.typed ..) => (0,1)
    | _ => (0,0)

example : counts knowns.read = (0,0) := by decide +kernel
example : counts maskeds.read = (1,0) := by decide +kernel
example : counts testeds.read = (1,1) := by decide +kernel
example : counts wides.read = (1,1) := by decide +kernel

/-! ### The index -/

-- 0 is a word of the call, 2 its mask, 4 and 6 tests of it.
private def nodes : Nodes := [.wvar 0,.num 3,.op .and [0,1],.num 4,.op .lt [0,3],.num 5,.op .lt [0,5]]

example : indexed (bare nodes) [] 2 4 = true := by decide +kernel
example : indexed (bare nodes) [] 2 3 = false := by decide +kernel
example : indexed (bare nodes) [] 0 4 = false := by decide +kernel
example : indexed (bare nodes) [4] 0 4 = true := by decide +kernel
/-- A test against a larger number. -/
example : indexed (bare nodes) [6] 0 4 = false := by decide +kernel
/-- A test of another word. -/
example : indexed (bare nodes) [4] 5 4 = false := by decide +kernel
example : indexed (bare nodes) [] 1 4 = true := by decide +kernel

/-! ### The bytes -/

example : lies 1 [2,3] [2,3,9] = true := by decide +kernel
example : lies 2 [2,772] [0,2,3,4] = true := by decide +kernel
example : lies 1 [2,3] [2,4] = false := by decide +kernel
/-- A table that is cut off, and an entry that its width does not hold. -/
example : lies 2 [2,3] [0,2,0] = false := by decide +kernel
example : lies 1 [258] [2] = false := by decide +kernel

/-! ### The place in memory

An entry goes to the first word. A buffer that starts there would lose bytes. -/

private def g : Nodes := nodes ++ [.wvar 7]
private def w : Witness := ⟨g,List.range g.length,g,[],[],[]⟩
/-- A read of entry `i &&& 3` of a table right behind it. -/
private def code : List Nat := [0x60,10,0x01,0x5f,0x39,0x5f,0x51,0x60,0xf8,0x1c,2,3,5,7]
private def read (xs : List Nat) (i : Kernel.Tag) := dataAt g w code ⟨0,[i,.lit 32],[.word 0 (.is 1),.word 32 (.is 1)]⟩ [] xs 2 7
private def below (base : Nat) := (loadB g w {top := 1} code base [] ⟨0,[.is 2,.lit 32],[]⟩ (.data [2,3,5,7] 2) 7).isSome

example : read [2,3,5,7] (.is 2) = some ⟨10,[.is 7],[.word 0 .any,.word 0 (.is 1),.word 32 (.is 1)]⟩ := by decide +kernel
/-- Another entry, another index and a table that goes on past the code. -/
example : read [2,3,5,8] (.is 2) = none := by decide +kernel
example : read [2,3,5,7] (.is 0) = none := by decide +kernel
example : read [2,3,5,7,0] (.is 2) = none := by decide +kernel
example : (below 0,below 31,below 32,below 64) = (false,false,true,true) := by decide +kernel

/-! ### Literal runs and input staging -/

private def runCopy (src : Nat) :=
  [0x60,64,0x60,src,0x60,128,0x39] ++ bytesOf 32 2 ++ bytesOf 32 3
private def staged (src : Nat) := stageInputs (runCopy src) 2 ⟨0,[],[.word 96 (.lit 5)]⟩

example : (staged 7).pc = 7 := by decide +kernel
example : Kernel.lookupWord (staged 7).mem 160 = some (.lit 3) := by decide +kernel
-- The last byte would be supplied by the deployment suffix.
example : inputCopy (runCopy 8) ⟨0,[],[]⟩ = none := by decide +kernel

private def arguments (mem : List Kernel.Seg) :=
  Kernel.checkOuts P (bare [.num 5,.num 2,.num 3]) mem 96 [0,1,2]
example : arguments (staged 7).mem = true := by decide +kernel
example : arguments [.word 160 (.lit 3),.word 96 (.lit 5),.word 128 (.lit 2)] = true := by decide +kernel
-- An overlapping late write invalidates the direct input, even if its
-- starting address differs from every argument's address.
example : arguments (.word 97 (.lit 5) :: (staged 7).mem) = false := by decide +kernel

private def preimage : List Kernel.Seg := [.word 0 (.is 1)]
example : keeps 2 preimage (.word 32 (.is 3) :: preimage) = true := by decide +kernel
example : keeps 2 preimage preimage = true := by decide +kernel
example : keeps 2 preimage (.word 31 (.lit 9) :: preimage) = false := by decide +kernel
example : keeps 1 preimage preimage = false := by decide +kernel

private def cached (dst : Nat) (xs : List Nat) :=
  residentAt g w [0x60,32,0x01,0x51,0x60,0xf8,0x1c,2,3,5,7] ⟨0,[.is 2],[]⟩ [] xs 2 7 ⟨7,dst,4⟩

example : (cached 32 [2,3,5,7]).isSome := by decide +kernel
-- Neither a shifted base nor a different last entry is the cached table.
example : cached 33 [2,3,5,7] = none := by decide +kernel
example : cached 32 [2,3,5,8] = none := by decide +kernel

end Test.Tx.Data
