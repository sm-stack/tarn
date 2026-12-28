/- One contract whose code lies at several accounts. The router is the code of
   the contract. It sends a call on to a facet with DELEGATECALL, and the
   facet's code then runs on the router's account. `RunsBundle` says what they
   do together, as the tree of one frame.

   It adds one reading to Machine.lean and changes none: a DELEGATECALL is a
   question there, whatever it is answered. Here it is closed, as a STATICCALL
   is there, where the gas operand is `W - 1` and the chain knows the code of
   the address, which is no precompile. Its answer is then what that code does,
   and what that code asks is asked by the frame. Any other DELEGATECALL stays
   a question. So does a closed one if the tree has it as a question.

   As for a closed STATICCALL, a callee that runs out of gas and the limit of
   1024 calls are outside the model. No tree of the callee shows them, so the
   caller has to fail after every failed reply, one that the callee's tree has
   or not: where the model does not follow the chain, the frame fails. A
   DELEGATECALL has no closed reading where
   - the caller goes on after a failed reply. The chain then also undid what
     the callee asked for, which the tree of one frame has no way to say;
   - the callee ends in SELFDESTRUCT: no tree says what its caller does next.

   Definitions only: the proofs are in Facet. -/
import Tarn.Machine

namespace Tarn.Tx

/-- The calldata of a real call: bytes, zero past the end, as many as a word
    can say. A copy of it has the same words at every offset. -/
def TxCall.Padded (cd : TxCall) : Prop :=
  cd.size < W ∧ (∀ i, cd.data i < 256) ∧ ∀ i, cd.size ≤ i → cd.data i = 0

/-- The frame of a DELEGATECALL. The account, the caller, the value and
    whether the frame is static are those of the frame that calls. -/
def TxCall.delegated (cd : TxCall) (input : List Nat) : TxCall :=
  { cd with data := fun i => input.getD i 0, size := input.length }

/-- The frame ends here, and nothing it did stays. -/
def Run.Fails : Run → Prop
  | .reverts _ | .halts => True
  | _ => False

/-- `whole` is the callee's tree with the caller's `next` at its ends. The
    callee starts with the caller's account in state `own` and hands it back as
    it leaves it. A callee that halts took all of its gas along and answers no
    data. -/
def Run.Graft (own : Own) (next : Reply → Run) : (callee whole : Run) → Prop
  | .pure ws s, r => r = next (.ok (ws.flatMap wordBytes) s.store (s.logs.drop own.logs.length))
  | .raw d s, r => r = next (.ok d s.store (s.logs.drop own.logs.length))
  | .reverts d, r => r = next (.failed d)
  | .halts, r => r = next (.failed [])
  | .destroys .., _ => False
  | .ask q s k, r => ∃ k', r = .ask q s k' ∧ ∀ a, Graft own next (k a) (k' a)

end Tarn.Tx

namespace Tarn.EVM
open Tx

/-- `From` where a DELEGATECALL may be closed. The callee may close others. -/
inductive Enters : TxCall → List Nat → State → Run → Prop
  | done {cd code m r} (fuel : Nat) (h : segment cd code fuel m = some (.done r)) : Enters cd code m r
  | ask {cd code m q s f} (fuel : Nat) (k : q.Answer → State)
      (h : segment cd code fuel m = some (.ask q s k))
      (next : ∀ a, Enters cd code (k a) (f a)) : Enters cd code m (.ask q s f)
  | enter {cd code m s addr input callee f r} (fuel : Nat) (k : Reply → State)
      (h : segment cd code fuel m = some (.ask (.delegate addr (W - 1) input) s k))
      (plain : Precompile.ofAddr addr = none) (known : cd.chain.codeAt addr ≠ [])
      (runs : Enters (cd.delegated input) (cd.chain.codeAt addr) (start s) callee)
      (next : ∀ a, Enters cd code (k a) (f a)) (fails : ∀ d, (f (.failed d)).Fails)
      (graft : callee.Graft s f r) : Enters cd code m r

/-- `Runs` for a contract with facets: called as `cd` with its account in
    state `own`, the code and what it enters behave as the tree says. -/
def RunsBundle (cd : TxCall) (own : Own) (code : List Nat) (r : Run) : Prop :=
  Enters cd code (start own) r

end Tarn.EVM
