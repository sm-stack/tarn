/- One concrete call of a stateless contract, down to the bytes: the runtime
   of examples/highlevel returns 10 for the calldata of `sum([2, 3, 5])`.
   The kernel checks that the ABI codec writes these bytes, that the
   arguments are canonical, and what the source answers. Run by
   `highlevel_frontend` against the `Statements` that `tarn verify` writes. -/
import Statements

open Tarn Tarn.Tx
namespace Verified

/-- What `cast calldata "sum(uint256[])" "[2,3,5]"` prints: the selector, the
    offset 32, the length 3 and the three elements. -/
def sumBytes : List Nat := bytesOf 164
  0x0194db8e00000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000005

/-- A call with those bytes and no value. -/
def sumInput (chain : Chain) : Call := ⟨fun i => sumBytes.getD i 0, 164, 0, chain⟩

/-- The method, by its place in the table that the entry routes through. -/
def sum : ABI.Method := contract.entry.methods[0]

def sumArgs : List SolidityABI.AbiValue := [.seq [.num 2,.num 3,.num 5]]

theorem sumEncoded (chain : Chain) : sumInput chain = sum.input chain sumArgs := by
  have bytes : sumBytes = (SolidityABI.encodeCall sum.selector
      (ABI.abiTypes sum.params) sumArgs).data.toList.map UInt8.toNat := by
    decide +kernel
  have size : 164 = (SolidityABI.encodeCall sum.selector
      (ABI.abiTypes sum.params) sumArgs).size := by
    decide +kernel
  unfold sumInput ABI.MethodOf.input ABI.callOf
  rw [bytes,← size]

-- The source on that call, computed by the kernel.
kernel_rfl sumAnswer : ∀ chain : Chain, sum.handler (sumInput chain)
    (ABI.decodeArgs sum.params sumArgs) = .ok [10]

-- Without the seal the elaborator runs the source to see what `Runs` says.
seal Tarn.EVM.Runs in
/-- From any caller, in any block and any state of the account, which stays
    as it was. -/
theorem sumCall (cd : TxCall) (own : Own) :
    EVM.Runs {cd with toCall := sumInput cd.chain} own code (.pure [10] own) := by
  have run := encodedCall sum (List.getElem_mem (l := contract.entry.methods) (n := 0) (by decide +kernel)) sumArgs
    (by decide +kernel) {cd with toCall := sumInput cd.chain} own (sumEncoded cd.chain)
  exact Eq.mp (congrArg (fun answer => EVM.Runs {cd with toCall := sumInput cd.chain} own code
    (EVM.ended own (ABI.ReturnEncoding.apply (sumInput cd.chain) answer .words))) (sumAnswer cd.chain)) run

/-- info: 'Verified.sumCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumCall

end Verified
