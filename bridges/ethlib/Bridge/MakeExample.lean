/- One concrete factory. It runs CREATE2 on ten bytes of initcode, calls the
   new contract, and that one destroys itself in the transaction that made
   it. Each EVM step is a theorem of its own. -/
import Bridge.StoreExample

namespace Osaka.Tx.MakeExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx StoreExample Drive
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Tarn hiding Address U256 Bytes32

/-- CALLER, SELFDESTRUCT. -/
def runtime : List Nat := [0x33,0xff]
/-- Returns `runtime`. -/
def init : List Nat := [0x61,0x33,0xff,0x5f,0x52,0x60,2,0x60,30,0xf3]
/-- CREATE2 with the salt 7, then CALL what it answered with all gas. -/
def code : List Nat := 0x69 :: init ++ [0x5f,0x52,0x60,7,0x60,10,0x60,22,0x5f,0xf5,
  0x5f,0x5f,0x5f,0x5f,0x5f,0x85,0x5a,0xf1,0x5f,0x5f,0xf3]
def msg : Msg := {StoreExample.msg with code := ⟨(code.map UInt8.ofNat).toArray⟩}
def tx : TransactionState := {StoreExample.tx with
  accountWrites := (∅ : Std.ExtTreeMap Address (Option Account)).insert addr (some ⟨1,5,ReentryExample.hash⟩)}
def cd : TxCall := callOf msg
def pre : Own := ⟨⟨fun _ => 0,fun _ => 0,5⟩,[]⟩
def root := start msg tx .empty 200000

def word : U256 := 459028734303289542188787
/-- Where EIP-1014 puts the child of 768 for the salt 7 and `init`. -/
def place : Nat := 1028962967916896141159639602267513839840337457532
def at_ : U256 := BitVec.ofNat 256 place

trail run0 : root [(11,[word],199997), (12,[0,word],199995)]
def e1 := after (put root (12,[0,word],199995))
trail run1 : e1 [(15,[7],199986), (17,[10,7],199983), (19,[22,10,7],199980), (20,[0,22,10,7],199978)]
def asks := put e1 (20,[0,22,10,7],199978)

def b0 := opened asks
trail run2 : b0 [(3,[13311],165343), (4,[0,13311],165341)]
def b1 := after (put b0 (4,[0,13311],165341))
trail run3 : b1 [(7,[2],165332), (9,[30,2],165329)]
def b2 := after (put b1 (9,[30,2],165329))

def e2 := leaves asks b2
trail run4 : e2 [(22,[0,at_],167551), (23,[0,0,at_],167549), (24,[0,0,0,at_],167547),
  (25,[0,0,0,0,at_],167545), (26,[0,0,0,0,0,at_],167543), (27,[at_,0,0,0,0,0,at_],167540),
  (28,[167538,at_,0,0,0,0,0,at_],167538)]
def calls_ := put e2 (28,[167538,at_,0,0,0,0,0,at_],167538)

def c0 := inside calls_
trail run5 : c0 [(1,[768],164820)]
def c1 := after (put c0 (1,[768],164820))
def e3 := back calls_ c1
trail run6 : e3 [(30,[0,1,at_],159834), (31,[0,0,1,at_],159832)]
def z := after (put e3 (31,[0,0,1,at_],159832))

private theorem births {H : Msg → Prop} : Trace H b0 b2 :=
  run2 (.skip (by decide +kernel) (run3 (.last (by decide +kernel))))
private theorem makes_ : makes asks = true := by decide +kernel
private theorem settles : (settled asks b2).isOk = true := by decide +kernel
private theorem onwards {H : Msg → Prop} (all : ∀ m, H m) : Trace H asks z :=
  .birth makes_ settles (all _) births
    (run4 (.child (by decide +kernel) (by decide +kernel) (all _) (run5 (.last (by decide +kernel)))
      (run6 (.last (by decide +kernel)))))
theorem trace {H : Msg → Prop} (all : ∀ m, H m) : Trace H root z :=
  run0 (.skip (by decide +kernel) (run1 (onwards all)))

/-- EthLib's own state where the factory goes on, and where it ends. The
    child has its code to the end, and is one of the accounts that the
    transaction deletes. -/
theorem born_and_gone : z.error = none ∧
    (codeOf e2.state (toAddressMasked at_)).toOption.map bytes = some runtime ∧
    toAddressMasked at_ ∉ e2.substate.accountsToDelete ∧
    (codeOf z.state (toAddressMasked at_)).toOption.map bytes = some runtime ∧
    toAddressMasked at_ ∈ z.substate.accountsToDelete ∧ addr ∉ z.substate.accountsToDelete := by
  decide +kernel

def told : Created → Nat
  | .failed _ => 0
  | .ok a _ _ => a % 2^160
def left : Created → Own
  | .failed _ => pre
  | .ok _ st added => pre.afterCall st added
/-- The factory once CREATE2 has pushed `b`. -/
def rest (b : Nat) (s : Own) : Run := .ask .gas s fun g => .ask (.call b 0 (g % W) []) s fun q =>
  .pure [] (match q with
    | .ok _ st added => s.afterCall st added
    | .failed _ => s)
def tree : Run := .ask (.create 0 (some 7) init) pre fun r => rest (told r) (left r)

private theorem at_call {b : Nat} (low : ¬ 2^160 ≤ b) (g : Nat) (s : Own) (mem : Nat → Nat) (ret : List Nat) :
    segment cd code 1 ⟨⟨28,[g,b,0,0,0,0,0,b],mem⟩,s,ret⟩ =
      some (.ask (.call b 0 g []) s (replied 29 [b] mem 0 0 s)) := by
  have calm : (cd.static && decide (0 > 0)) = false := by cases cd.static <;> rfl
  have at_ : fetch code 28 = some (.call,29) := rfl
  simp only [segment,Tarn.Tx.step,at_,Tarn.Tx.execute,ite_eq_right low,calm,Bool.false_eq_true,ite_false]
  rfl

private theorem tail {b : Nat} (low : ¬ 2^160 ≤ b) (s : Own) (mem : Nat → Nat) (ret : List Nat) :
    From cd code ⟨⟨21,[b],mem⟩,s,ret⟩ (rest b s) := by
  refine ⟨7,fun g => ⟨⟨28,[g % W,b,0,0,0,0,0,b],mem⟩,s,ret⟩,rfl,fun g =>
    ⟨1,_,at_call low (g % W) s mem ret,fun q => ⟨3,?_⟩⟩⟩
  cases q <;> rfl

theorem model : Runs cd pre code tree := by
  refine ⟨9,_,rfl,fun r => ?_⟩
  cases r with
  | failed d => exact tail (b := 0) (by decide) pre _ d
  | ok a st added => exact tail (b := a % 2^160) (Nat.not_le.mpr (Nat.mod_lt _ (by decide))) (pre.afterCall st added) _ []

/-- What the initcode returns, for any caller and storage. -/
theorem constructor_ (cd : TxCall) (s : Own) : Runs cd s init (.raw runtime s) := ⟨6,rfl⟩

theorem assumptions : Execution cd pre code msg tx .empty 200000 z true ∧ Funded root z :=
  ⟨(trace (H := fun _ => True) fun _ => trivial).execution (by decide +kernel) ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩
    (.inl (by decide +kernel)) _,(trace (H := fun _ => True) fun _ => trivial).funded⟩

theorem agrees : Agree root z tree := runs_refines_ethlib_fusaka assumptions.1 model assumptions.2

kernel_rfl eip1014 : (create2Address addr 7 ⟨(init.map UInt8.ofNat).toArray⟩).toU256.toNat = place

theorem formula : create2At cd.chain.hash (cd.self % 2^160) 7 init = place := by
  have eq := create2_word (env msg tx .empty 200000).hash addr 7 ⟨(init.map UInt8.ofNat).toArray⟩
  rw [eip1014] at eq
  exact eq.symm

kernel_rfl at_create2 : extension (Tarn.drop asks.pc (bytes asks.code)) = some .create2
private theorem no_base : decode (Tarn.drop asks.pc (bytes asks.code)) = none := by decide +kernel
kernel_rfl stacked : e2.stack.val.map BitVec.toNat = [place]
kernel_rfl grown : asks.memory.size = 32
kernel_rfl flags : asks.validJumpDestinations = validJumpDestinations asks.code

private theorem related : Rel cd (state asks pre) asks :=
  ⟨⟨rfl,rfl,rfl,by rw [show _ = 32 from grown],flags⟩,(env msg tx .empty 200000).move rfl,
    ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩,rfl⟩

kernel_rfl operands : asks.stack.val.map BitVec.toNat = [0,22,10,7]
private theorem input_ : bytesAt (mem asks.memory) 22 10 = init := by decide +kernel
private theorem makes_child : ∃ o w, Made asks e2 o (some w) ∧ o.salt.isSome = true :=
  (births (H := fun _ => True)).creates makes_ settles (create2_dispatch at_create2)
private theorem live : asks.running = true := rfl

/-- CREATE2 in the model, at any frame. -/
private theorem create2_at {cd : TxCall} {e : Frame} {s : Own} {v o n x : Nat} {st : List Nat}
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some .create2)
    (stack : e.stack.val.map BitVec.toNat = v :: o :: n :: x :: st)
    (calm : (cd.static || decide (initLimit < n)) = false) :
    Tarn.Tx.step cd (bytes e.code) (state e s) =
      .exit (.ask (.create v (some x) (bytesAt (mem e.memory) o n)) s
        (created (e.pc+1) st (mem e.memory) s)) := by
  have pc : (view e).pc = e.pc := rfl
  simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,ext,Option.map_some,state]
  simp only [Tarn.Tx.execute,view,stack,calm,Bool.false_eq_true,ite_false]

seal asks e2 b0 b2

/-- EthLib answers with the address of EIP-1014. -/
theorem answered : ∃ st added, Answered pre asks e2 (.create 0 (some 7) init) (.ok place st added) := by
  obtain ⟨o,w,made,salted⟩ := makes_child
  have at_ : AtMake (o.salt.map BitVec.toNat) asks := by
    unfold AtMake; rw [Option.isSome_map,salted]; exact at_create2
  obtain ⟨q,k,ans,s',ask,answered,next,_⟩ := made.meets related (.inl (by decide +kernel)) no_base at_
  rw [create2_at no_base at_create2 operands (by decide +kernel),input_] at ask
  cases ask
  have top : (state e2 s').stack = [place] := stacked
  cases ans with
  | failed d => rw [← next] at top; exact absurd (List.cons.inj top).1 (by decide)
  | ok a st added =>
    have eq := create2_answer related.env answered
    rw [formula] at eq
    exact ⟨st,added,eq ▸ answered⟩

/-- The new account has the code that its constructor returned. -/
theorem lives : ∃ (a : Address) (code : ByteArray), a.toU256.toNat = place ∧ ¬ Occupied a asks.state ∧
    codeOf e2.state a = .ok code ∧ bytes code = runtime := by
  obtain ⟨st,added,answered⟩ := answered
  obtain ⟨a,cd',s,u,eq,free,_,_,_,_,_,_,all⟩ := factory_installs constructor_ answered
    fun _ _ _ hs new _ => (onwards (H := fun _ => True) fun _ => trivial).builds live hs new
  obtain ⟨code,same,has,_⟩ := all runtime s rfl fun b eq => by
    have : b = ⟨#[0x33,0xff]⟩ := ByteArray.ext (Array.toList_inj.mp
      ((List.map_inj_right fun _ _ h => UInt8.toNat_inj.mp h).mp (eq.trans (by rfl : runtime = bytes ⟨#[0x33,0xff]⟩))))
    subst this
    exact fun h => absurd (congrArg Vector.toList h) (by decide +kernel)
  exact ⟨a,code,eq.symm,free,has,same⟩

end Osaka.Tx.MakeExample
