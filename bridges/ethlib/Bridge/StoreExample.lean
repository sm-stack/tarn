/- Concrete frames after message setup, each proved one EVM step at a time.
   They show that the hypotheses of the bridge can hold together, and that
   its conclusion refuses a wrong tree or a wrong reply. StoreExample asks
   nothing, GasExample asks for the gas left, LogExample calls an account
   that logs and ReentryExample is called back while it waits. -/
import Bridge.Drive

namespace Osaka.Tx.StoreExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx Drive
open Tarn hiding Address U256 Bytes32

def addr := toAddressMasked 768
def msg : Msg := {
  blockEnv := {
    chainId := 1, coinbase := addr, number := 1, gasLimit := 30000000,
    timestamp := 1, difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 1,
    prevRandao := fun _ => U256.toBeBytes 0, excessBlobGas := fun _ => 0,
    parentBeaconBlockRoot := fun _ => U256.toBeBytes 0, slotNumber := fun _ => 0}
  txEnv := {origin := addr, gasPrice := 1, blobVersionedHashes := fun _ => []}
  caller := addr, target := some addr, currentTarget := addr, gas := 30000,
  value := 0, data := .empty, codeAddress := some addr, code := ⟨#[0x60,1,0x5f,0x55,0]⟩,
  depth := 0, shouldTransferValue := false, isStatic := false, disablePrecompiles := false }

/-- The account exists before the transaction, as a contract does. -/
def tx : TransactionState :=
  .ofBlock ⟨⟨(∅ : Std.ExtTreeMap Address Account).insert addr ⟨1,0,EMPTY_CODE_HASH⟩,∅,∅⟩,∅,∅,∅,∅⟩

def cd : TxCall := callOf msg
def pre : Own := ⟨⟨fun _ => 0,fun _ => 0,0⟩,[]⟩
def root := start msg tx .empty 30000

trail run : root [(2,[1],29997), (3,[0,1],29995)]
def stored := after (put root (3,[0,1],29995))
def z := after stored
theorem trace {H : Msg → Prop} : Trace H root z :=
  run (.skip (by decide +kernel) (.last (by decide +kernel)))

theorem funded_store :
    Execution cd pre [0x60,1,0x5f,0x55,0] msg tx .empty 30000 z true ∧
    Funded root z ∧ z.error = none ∧ (z.state.getStorage addr (U256.toBeBytes 0)).toNat = 1 :=
  ⟨(trace (H := fun _ => True)).execution rfl ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩ (.inl (by decide +kernel)) _,
    (trace (H := fun _ => True)).funded,by decide +kernel,by decide +kernel⟩

end Osaka.Tx.StoreExample

namespace Osaka.Tx.GasExample
open EthLib.Base EthLib.Execution.Evm Tarn.Tx StoreExample Drive
open Tarn hiding Address U256 Bytes32

def code : List Nat := [0x5a,0x5f,0x55,0x5f,0x5f,0xf3]
def msg : Msg := {StoreExample.msg with code := ⟨#[0x5a,0x5f,0x55,0x5f,0x5f,0xf3]⟩}
def cd : TxCall := callOf msg
def root := start msg tx .empty 30000

trail run : root [(1,[29998],29998), (2,[0,29998],29996)]
def stored := after (put root (2,[0,29998],29996))
trail run1 : stored [(4,[0],7894), (5,[0,0],7892)]
def z := after (put stored (5,[0,0],7892))
theorem trace {H : Msg → Prop} : Trace H root z :=
  run (.skip (by decide +kernel) (run1 (.last (by decide +kernel))))

/-- The source: ask, then store the answer. -/
def tree : Run := .ask .gas pre fun g => .pure [] (pre.sstore 0 (g % W))

theorem model : Runs cd pre code tree :=
  ⟨1,_,rfl,fun _ => ⟨6,rfl⟩⟩

/-- 30,000 gas less the 2 that GAS itself costs is what the slot holds. -/
theorem funded_gas :
    Execution cd pre code msg tx .empty 30000 z true ∧
    Funded root z ∧ z.error = none ∧ (z.state.getStorage addr (U256.toBeBytes 0)).toNat = 29998 :=
  ⟨(trace (H := fun _ => True)).execution rfl ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩ (.inl (by decide +kernel)) _,
    (trace (H := fun _ => True)).funded,by decide +kernel,by decide +kernel⟩

/-- The bridge follows the question to EthLib's frame. -/
theorem agrees : Agree root z tree :=
  runs_refines_ethlib_fusaka funded_gas.1 model funded_gas.2.1

/-- `Agree` is not satisfied by any tree with this question. Here the
    source stores 1 in place of the answer. -/
theorem refuted : ¬ Agree root z (.ask .gas pre fun _ => .pure [] (pre.sstore 0 1)) := by
  rintro ⟨_,f,_,_,_,_,msg,_,_,w,_⟩
  have eq := w.slot 0
  rw [msg] at eq
  exact absurd (eq.trans funded_gas.2.2.2) (by decide)

end Osaka.Tx.GasExample

namespace Osaka.Tx.LogExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx StoreExample Drive
open Tarn hiding Address U256 Bytes32

def callee := toAddressMasked 512
def calleeHash := U256.toBeBytes 1
def calleeCode : ByteArray := ⟨#[0x60,7,0x5f,0x5f,0xa1]⟩

/-- LOG0, a CALL of 512 and LOG1 of the status, then RETURN. The callee emits
    LOG1 with topic 7. -/
def code : List Nat :=
  [0x5f,0x5f,0xa0,0x5f,0x5f,0x5f,0x5f,0x5f,0x61,2,0,0x61,0xff,0xff,0xf1,
   0x5f,0x5f,0xa1,0x5f,0x5f,0xf3]
def msg : Msg := {StoreExample.msg with
  code := ⟨#[0x5f,0x5f,0xa0,0x5f,0x5f,0x5f,0x5f,0x5f,0x61,2,0,0x61,0xff,0xff,0xf1,
    0x5f,0x5f,0xa1,0x5f,0x5f,0xf3]⟩}
def tx : TransactionState := {StoreExample.tx with
  accountWrites := (∅ : Std.ExtTreeMap Address (Option Account)).insert callee
    (some ⟨1,0,calleeHash⟩)
  codeWrites := (∅ : Std.ExtTreeMap Hash32 ByteArray).insert calleeHash calleeCode}
def cd : TxCall := callOf msg
def root := start msg tx .empty 30000

trail run0 : root [(1,[0],29998), (2,[0,0],29996)]
def e1 := after (put root (2,[0,0],29996))
trail run1 : e1 [(4,[0],29619), (5,[0,0],29617), (6,[0,0,0],29615), (7,[0,0,0,0],29613),
  (8,[0,0,0,0,0],29611), (11,[512,0,0,0,0,0],29608), (14,[65535,512,0,0,0,0,0],29605)]
def asks := put e1 (14,[65535,512,0,0,0,0,0],29605)
def c0 := inside asks
trail run2 : c0 [(2,[7],26581), (3,[0,7],26579), (4,[0,0,7],26577)]
def c1 := after (put c0 (4,[0,0,7],26577))
def e2 := back asks (after c1)
trail run3 : e2 [(16,[0,1],26246), (17,[0,0,1],26244)]
def e3 := after (put e2 (17,[0,0,1],26244))
trail run4 : e3 [(19,[0],25492), (20,[0,0],25490)]
def z := after (put e3 (20,[0,0],25490))

theorem trace : Trace (fun _ => True) root z :=
  run0 (.skip (by decide +kernel) (run1 (.child (by decide +kernel) (by decide +kernel) trivial
    (run2 (.skip (by decide +kernel) (.last (by decide +kernel))))
    (run3 (.skip (by decide +kernel) (run4 (.last (by decide +kernel))))))))

/-- EthLib keeps three logs in order. The one in the middle is the callee's. -/
theorem emitters : z.error = none ∧
    z.substate.logs.toList.map (fun l => (l.address,l.topics)) =
      [(addr,[]),(callee,[U256.toBeBytes 7]),(addr,[U256.toBeBytes 1])] := by
  decide +kernel

def first : Tarn.Tx.Log := ⟨[],[]⟩
def second (status : Nat) : Tarn.Tx.Log := ⟨[status],[]⟩

/-- The source. What it emits after the call follows its own logs from
    a reentrant call. -/
def tree : Run := .ask (.call 512 0 65535 []) (pre.emit first) fun
  | .ok _ st added => .pure [] (((pre.emit first).afterCall st added).emit (second 1))
  | .failed _ => .pure [] ((pre.emit first).emit (second 0))

theorem model : Runs cd pre code tree := by
  refine ⟨16,_,rfl,fun a => ?_⟩
  cases a <;> exact ⟨16,rfl⟩

/-- Where `tree` ends if the call succeeds and adds no log of this account. -/
def post : Own := (pre.emit first).emit (second 1)

private theorem logs : post.logs.map (emitted addr) = (own addr z.substate).map observed := by
  decide +kernel
kernel_rfl slots : ∀ k : U256,
  post.slot k.toNat % W = (z.state.getStorage addr (U256.toBeBytes k)).toNat
kernel_rfl temps : ∀ k : U256,
  post.temp k.toNat % W = (z.state.getTransientStorage addr (U256.toBeBytes k)).toNat
kernel_rfl balance : post.store.balance = (z.state.getAccount addr).balance.toNat

/-- The callee's log does not break the relation. -/
theorem world : World addr post z.state z.substate := ⟨slots,temps,balance,logs⟩

/-- Every own log is compared, before and after the call. -/
theorem missing_refused :
    ¬ World addr (pre.emit first) z.state z.substate ∧
    ¬ World addr (pre.emit (second 1)) z.state z.substate := by
  constructor <;> exact fun h => absurd (h.logs.trans logs.symm) (by decide)

/-- The callee's log cannot pass for one of this account. -/
theorem foreign_refused :
    ¬ World addr (((pre.emit first).emit ⟨[7],[]⟩).emit (second 1)) z.state z.substate :=
  fun h => absurd (h.logs.trans logs.symm) (by decide)

/-- The whole run follows the source through the open call. -/
theorem agrees : Agree root z tree :=
  no_oog_forgery_under_arbitrary_gas
    (trace.execution rfl ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩ (.inl (by decide +kernel)) _) model trace.discipline emitters.1

/-- The reply is that of the callee: a success without a log of this
    account. A reply that adds one is refused. -/
theorem answered : ∃ a f d st, Quiet root a ∧
    Answered (pre.emit first) a f (.call 512 0 65535 []) (.ok d st []) ∧
    ∀ d st l, l ≠ [] → ¬ Answered (pre.emit first) a f (.call 512 0 65535 []) (.ok d st l) := by
  obtain ⟨a,f,ans,path,_,answered,same,rest⟩ := agrees
  cases ans with
  | failed d =>
    have w := rest.2.2.1.logs
    rw [same] at w
    exact absurd (w.trans logs.symm) (by decide)
  | ok d st added =>
    have w := rest.2.2.1.logs
    rw [same] at w
    have none : added = [] := by
      have len := congrArg List.length (w.trans logs.symm)
      simp [Own.emit,Own.afterCall,post,pre] at len
      exact len
    subst none
    refine ⟨a,f,d,st,path,answered,fun d' st' l some h => some ?_⟩
    have eq : (first :: l).map (emitted f.message.currentTarget) = [first].map _ :=
      h.world.logs.trans answered.world.logs.symm
    simpa using congrArg List.length eq

end Osaka.Tx.LogExample

namespace Osaka.Tx.ReentryExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx StoreExample Drive
open Tarn hiding Address U256 Bytes32

def other := toAddressMasked 512
def hash := U256.toBeBytes 1
def otherHash := U256.toBeBytes 2

/-- With transient slot 0 clear: set it and CALL 512. Otherwise store 7 in
    slot 1. So the second entry writes while the first one waits. -/
def code : List Nat :=
  [0x5f,0x5c,0x60,0x18,0x57,0x60,1,0x5f,0x5d,0x5f,0x5f,0x5f,0x5f,0x5f,0x61,2,0,0x61,0xff,0xff,0xf1,
   0x5f,0x5f,0xf3,0x5b,0x60,7,0x60,1,0x55]
def image : ByteArray := ⟨(code.map UInt8.ofNat).toArray⟩
/-- CALL 768. -/
def caller : ByteArray := ⟨#[0x5f,0x5f,0x5f,0x5f,0x5f,0x61,3,0,0x61,0xff,0xff,0xf1]⟩

def msg : Msg := {StoreExample.msg with code := image}
def tx : TransactionState := {StoreExample.tx with
  accountWrites := ((∅ : Std.ExtTreeMap Address (Option Account)).insert other
    (some ⟨1,0,otherHash⟩)).insert addr (some ⟨1,0,hash⟩)
  codeWrites := ((∅ : Std.ExtTreeMap Hash32 ByteArray).insert hash image).insert otherHash caller}
def cd : TxCall := callOf msg
def root := start msg tx .empty 200000

trail run0 : root [(1,[0],199998), (2,[0],199898), (4,[24,0],199895), (5,[],199885), (7,[1],199882),
  (8,[0,1],199880)]
def e1 := after (put root (8,[0,1],199880))
trail run1 : e1 [(10,[0],199778), (11,[0,0],199776), (12,[0,0,0],199774), (13,[0,0,0,0],199772),
  (14,[0,0,0,0,0],199770), (17,[512,0,0,0,0,0],199767), (20,[65535,512,0,0,0,0,0],199764)]
def asks := put e1 (20,[65535,512,0,0,0,0,0],199764)

def b0 := inside asks
trail run2 : b0 [(1,[0],65533), (2,[0,0],65531), (3,[0,0,0],65529), (4,[0,0,0,0],65527),
  (5,[0,0,0,0,0],65525), (8,[768,0,0,0,0,0],65522), (11,[65535,768,0,0,0,0,0],65519)]
def callsBack := put b0 (11,[65535,768,0,0,0,0,0],65519)

def c0 := inside callsBack
trail run3 : c0 [(1,[0],61934), (2,[1],61834), (4,[24,1],61831), (24,[],61821), (25,[],61820),
  (27,[7],61817), (29,[1,7],61814)]
def c1 := after (put c0 (29,[1,7],61814))

def b1 := back callsBack (after c1)
def e2 := back asks (after b1)
trail run4 : e2 [(22,[0,1],172324), (23,[0,0,1],172322)]
def z := after (put e2 (23,[0,0,1],172322))

/-- What `locked_sound` and `invariant_sound` ask of each message. -/
def Known (m : Msg) : Prop := m.currentTarget = addr → code = bytes m.code
instance (m : Msg) : Decidable (Known m) := inferInstanceAs (Decidable (_ → _))

theorem trace : Trace Known root z :=
  run0 (.skip (by decide +kernel) (run1 (.child (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (run2 (.child (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (run3 (.skip (by decide +kernel) (.last (by decide +kernel))))
      (.last (by decide +kernel))))
    (run4 (.last (by decide +kernel))))))

def held : Own := pre.tstore 0 1
def tree : Run := .ask (.call 512 0 65535 []) held fun
  | .ok _ st added => .pure [] (held.afterCall st added)
  | .failed _ => .pure [] held

theorem model : Runs cd pre code tree := by
  refine ⟨20,_,rfl,fun a => ?_⟩
  cases a <;> exact ⟨8,rfl⟩

/-- Slot 1 is 7 where the outer frame ends, which only the inner one wrote. -/
theorem rewritten : z.error = none ∧ (z.state.getStorage addr (U256.toBeBytes 1)).toNat = 7 := by
  decide +kernel

theorem agrees : Agree root z tree :=
  no_oog_forgery_under_arbitrary_gas
    (trace.execution (by decide +kernel) ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩ (.inl (by decide +kernel)) _) model trace.discipline rewritten.1

/-- EthLib's reply to the call carries a store that the callee changed by
    calling back. A reply that keeps the old store, one with another value,
    and one that claims failure are all refused. -/
theorem answered : ∃ a f d st added, Quiet root a ∧
    Answered held a f (.call 512 0 65535 []) (.ok d st added) ∧
    st.slot 1 % W = 7 ∧ held.slot 1 = 0 ∧
    (∀ d' st' l, Answered held a f (.call 512 0 65535 []) (.ok d' st' l) → st'.slot 1 % W = 7) ∧
    ∀ d', ¬ Answered held a f (.call 512 0 65535 []) (.failed d') := by
  obtain ⟨a,f,ans,path,_,answered,msg,rest⟩ := agrees
  have last := answered.world
  cases ans with
  | failed d =>
    have bad := rest.2.2.1.slot 1
    rw [msg] at bad
    exact absurd (bad.trans rewritten.2) (by decide)
  | ok d st added =>
    have seven : st.slot 1 % W = 7 := by
      have w := rest.2.2.1.slot 1
      rw [msg] at w
      exact w.trans rewritten.2
    have now := (last.slot 1).symm.trans seven
    exact ⟨a,f,d,st,added,path,answered,seven,rfl,
      fun _ _ _ h => (h.world.slot 1).trans now,
      fun _ h => absurd (show held.slot 1 % W = 7 from (h.world.slot 1).trans now) (by decide)⟩

end Osaka.Tx.ReentryExample
