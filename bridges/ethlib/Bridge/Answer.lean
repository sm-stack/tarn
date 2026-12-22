/- What EthLib answers to a question of the Tx model. An answer names the
   callee's own run and the state it left, so none can be chosen freely.
   The gas left for the callee is not part of a question. -/
import Bridge.Closed
import Bridge.Isolate
import Tarn.Tx.Answers
import Tarn.Proof.WordBounds

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

/-- The frame is at the opcode of this kind. -/
def At (kind : CallKind) (e : Frame) : Prop :=
  match kind with
  | .call => extension (Tarn.drop e.pc (bytes e.code)) = some .call
  | .callcode => extension (Tarn.drop e.pc (bytes e.code)) = some .callcode
  | .delegatecall => extension (Tarn.drop e.pc (bytes e.code)) = some .delegate
  | .staticcall => AtCall e

/-- The frame `e` makes the call that a question describes, and `f` is where
    it goes on. The callee ended as `w`, or none started. -/
def Calls (kind : CallKind) (e f : Frame) (addr value gas : Nat) (input : List Nat)
    (w : Option Frame) : Prop :=
  At kind e ∧ ∃ o : Operands, Went kind e f o w ∧ o.addr.toNat = addr ∧ o.value.toNat = value ∧
    o.gas.toNat = gas ∧ bytesAt (mem e.memory) o.src.toNat o.len.toNat = input

/-- A reply is what became of the callee `w`. A failed one left the account
    as it was. A call that started no callee returned no data. -/
def Replied (s : Own) (f : Frame) : Option Frame → Reply → Prop
  | some child, .ok d st added => child.error = none ∧ d = bytes child.output ∧
      World f.message.currentTarget (s.afterCall st added) f.state f.substate
  | some child, .failed d => child.error ≠ none ∧ d = bytes child.output ∧
      World f.message.currentTarget s f.state f.substate
  | none, .failed d => d = [] ∧ World f.message.currentTarget s f.state f.substate
  | none, .ok .. => False

/-- What the step from `e` to `f` says to a question. One without a case has
    no answer, and `Agree` is false of it. -/
def Answers (s : Own) (e f : Frame) : (q : Question) → q.Answer → Prop
  | .gas, g => extension (Tarn.drop e.pc (bytes e.code)) = some .gas ∧
      EthLib.Execution.Evm.step .fusaka e = .ok (.next f) ∧ g = f.gas
  | .call addr value gas input, r => ∃ w, Calls .call e f addr value gas input w ∧ Replied s f w r
  | .callcode addr value gas input, r => ∃ w, Calls .callcode e f addr value gas input w ∧ Replied s f w r
  | .delegate addr gas input, r => ∃ w, Calls .delegatecall e f addr 0 gas input w ∧ Replied s f w r
  | .static addr gas input, r => ∃ w, Calls .staticcall e f addr 0 gas input w ∧ r = told w ∧
      World f.message.currentTarget s f.state f.substate
  | .codeSize addr, n => extension (Tarn.drop e.pc (bytes e.code)) = some .codeSize ∧
      EthLib.Execution.Evm.step .fusaka e = .ok (.next f) ∧
      ∃ x code, e.stack.val.head? = some x ∧ x.toNat % 2^160 = addr ∧
        codeOf e.state (toAddressMasked x) = .ok code ∧ n = code.size
  | _, _ => False

/-- The step from `e`, whose account is `s`, to `f` answers the question. -/
def Answered (s : Own) (e f : Frame) (q : Question) (ans : q.Answer) : Prop :=
  e.running = true ∧ Answers s e f q ans

/-- The account where a call's reply is taken. -/
theorem Answered.world {s : Own} {e f : Frame} {addr value gas : Nat} {input : List Nat} {r : Reply}
    (h : Answered s e f (.call addr value gas input) r) :
    World f.message.currentTarget (s.after (.call addr value gas input) r) f.state f.substate := by
  obtain ⟨_,w,_,h⟩ := h
  cases w <;> cases r <;> first | exact h.2.2 | exact h.2 | cases h

/-- The account `a` as Tx reads it, with no log. -/
def seen (a : Address) (t : TransactionState) : Own :=
  ⟨⟨fun k => (t.getStorage a (U256.toBeBytes (BitVec.ofNat 256 k))).toNat,
    fun k => (t.getTransientStorage a (U256.toBeBytes (BitVec.ofNat 256 k))).toNat,
    (t.getAccount a).balance.toNat⟩,[]⟩

theorem topic (t : Bytes32) : ∃ n, U256.toBeBytes (BitVec.ofNat 256 n) = t := by
  refine ⟨beNat (t.toList.map UInt8.toNat) 0,?_⟩
  have len : (t.toList.map UInt8.toNat).length = 32 := by simp
  have eq := word_eq (BitVec.ofNat 256 (beNat (t.toList.map UInt8.toNat) 0))
  rw [BitVec.toNat_ofNat] at eq
  have low : ∀ b ∈ t.toList.map UInt8.toNat, b < 256 := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact x.toNat_lt
  have back := bytesOf_beNat _ low
  rw [len] at back
  have small := Kernel.beNat_lt _ 0 0 low (by decide)
  rw [len] at small
  rw [Nat.mod_eq_of_lt (show _ < 2^256 from small),back] at eq
  have eq : (U256.toBeBytes (BitVec.ofNat 256 (beNat (t.toList.map UInt8.toNat) 0))).toList.map UInt8.toNat =
    t.toList.map UInt8.toNat := eq
  exact Vector.toList_inj.mp (List.map_inj_right (fun _ _ h => UInt8.toNat_inj.mp h) |>.mp eq)

/-- Every log of `a` is the image of one that Tx can write. -/
theorem decoded (a : Address) : ∀ l : List EthLib.Execution.Blocks.Log, (∀ x ∈ l, x.address = a) →
    ∃ added : List Tarn.Tx.Log, added.map (emitted a) = l.map observed
  | [], _ => ⟨[],rfl⟩
  | x :: l, own => by
    obtain ⟨rest,hr⟩ := decoded a l fun y hy => own y (.tail _ hy)
    have topics : ∀ ts : List Bytes32, ∃ ns : List Nat,
        (ns.map fun n => U256.toBeBytes (BitVec.ofNat 256 n)) = ts := by
      intro ts
      induction ts with
      | nil => exact ⟨[],rfl⟩
      | cons t ts ih =>
        obtain ⟨n,hn⟩ := topic t
        obtain ⟨ns,hs⟩ := ih
        exact ⟨n::ns,by rw [List.map_cons,hn,hs]⟩
    obtain ⟨ns,hn⟩ := topics x.topics
    refine ⟨⟨ns,bytes x.data⟩ :: rest,?_⟩
    rw [List.map_cons,List.map_cons,hr]
    simp only [emitted,observed,hn,own x (.head _)]

theorem World.of_seen {a : Address} {t : TransactionState} {u : Substate} {l : List Tarn.Tx.Log}
    (logs : l.map (emitted a) = (own a u).map observed) : World a ⟨(seen a t).store,l⟩ t u := by
  have word (x : U256) : x.toNat % W = x.toNat := Nat.mod_eq_of_lt x.isLt
  refine ⟨fun k => ?_,fun k => ?_,rfl,logs⟩ <;>
    simp only [seen,Own.slot,Own.temp,BitVec.ofNat_toNat,BitVec.setWidth_eq,word]

theorem World.still {a : Address} {s : Own} {t p : TransactionState} {u v : Substate}
    (w : World a s t u) (h : Still a t p) (logs : v.logs = u.logs) : World a s p v :=
  ⟨fun k => (w.slot k).trans (by rw [h.slot]),fun k => (w.temp k).trans (by rw [h.temp]),
    w.balance.trans (by rw [h.account]),by unfold own; rw [logs]; exact w.logs⟩

/-- A failed callee leaves the state its caller had. -/
theorem failed_world {c child : Frame} {msg : Msg} (run : ChildRun c msg child)
    (bad : child.error ≠ none) : world child.state = world c.state := by
  cases child_ends run with
  | failed _ state => exact state
  | call _ _ _ good eq => exact absurd (eq ▸ good) bad
  | create _ _ _ _ _ _ _ fine => exact absurd fine bad

variable {cd : TxCall} {s : Own} {e f : Frame}

/-- A call always has a reply, and the model goes on from it as EthLib does. -/
theorem Went.replied {kind : CallKind} {o : Operands} {w : Option Frame}
    (h : Rel cd (state e s) e) (g : Went kind e f o w) :
    ∃ r s', Replied s f w r ∧
      Tarn.Tx.replied (e.pc+1) (o.rest.map BitVec.toNat) (mem e.memory) o.dst.toNat o.cap.toNat s r =
        state f s' ∧ Rel cd (state f s') f ∧ f.code = e.code ∧ f.message = e.message := by
  obtain ⟨rel,ret,code,msg⟩ := g.machine h.base
  have rel' : StateRel (view f) f := rel.machine ▸ rel
  have env := h.env.move msg
  have world := h.world
  cases g with
  | refused _ why =>
    have w : World f.message.currentTarget s f.state f.substate := by
      rw [msg]; exact world.still (.of_world why.held.state) why.held.logs
    refine ⟨.failed [],s,⟨rfl,w⟩,?_,⟨rel',env,w,rfl⟩,code,msg⟩
    simp only [Tarn.Tx.replied,resume,state,← rel.machine,ret]
    rfl
  | @ran c m k child hs launch body back =>
    obtain ⟨st,_,_,logs⟩ := launch.returns back
    by_cases ok : child.error = none
    · obtain ⟨added,ha⟩ := decoded e.message.currentTarget (own e.message.currentTarget child.substate)
        fun x hx => by simpa [own] using (List.mem_filter.mp hx).2
      have w : World f.message.currentTarget (s.afterCall (seen e.message.currentTarget f.state).store added)
          f.state f.substate := by
        rw [msg]
        refine World.of_seen ?_
        have old := world.logs
        rw [List.map_append,ha]
        unfold own at old ⊢
        rw [logs,ok]
        simp only [Option.isNone_none,ite_true,Array.toList_append,List.filter_append,List.map_append,
          launch.held.logs]
        exact congrArg (· ++ _) old
      refine ⟨.ok (bytes child.output) _ added,_,⟨ok,rfl,w⟩,?_,⟨rel',env,w,rfl⟩,code,msg⟩
      simp only [Tarn.Tx.replied,resume,state,← rel.machine,ret,told,ok,Option.isNone_none]
      rfl
    · have bad : child.error.isNone = false := by
        cases h : child.error <;> first | exact absurd h ok | rfl
      have w : World f.message.currentTarget s f.state f.substate := by
        rw [msg]
        refine world.still (.of_world (st ▸ (failed_world body ok).trans launch.held.state)) ?_
        rw [logs,bad]; exact launch.held.logs
      refine ⟨.failed (bytes child.output),s,⟨ok,rfl,w⟩,?_,⟨rel',env,w,rfl⟩,code,msg⟩
      simp only [Tarn.Tx.replied,resume,state,← rel.machine,ret,told,bad]

/-- A STATICCALL tells a status and bytes. The account is untouched. -/
theorem Went.told_static {o : Operands} {w : Option Frame} (h : Rel cd (state e s) e)
    (alive : Occupied e.message.currentTarget e.state) (g : Went .staticcall e f o w) :
    World f.message.currentTarget s f.state f.substate ∧
      resume (e.pc+1) (o.rest.map BitVec.toNat) (mem e.memory) o.dst.toNat o.cap.toNat s
        (told w).1 (told w).2 = state f s ∧ Rel cd (state f s) f ∧ f.code = e.code ∧
      f.message = e.message := by
  obtain ⟨rel,ret,code,msg⟩ := g.machine h.base
  have rel' : StateRel (view f) f := rel.machine ▸ rel
  have w : World f.message.currentTarget s f.state f.substate := by
    rw [msg]
    cases g with
    | refused _ why => exact World.still h.world (.of_world why.held.state) why.held.logs
    | @ran c m k child hs launch body back =>
      obtain ⟨st,_,_,logs⟩ := launch.returns back
      obtain ⟨still,none⟩ := call_static launch body (.inl rfl) alive
      refine World.still h.world (st ▸ still) (logs.trans ?_)
      split
      · rename_i ok
        rw [none (by simpa using ok),launch.held.logs]; simp
      · exact launch.held.logs
  refine ⟨w,?_,⟨rel',h.env.move msg,w,rfl⟩,code,msg⟩
  simp only [resume,state,← rel.machine,ret]

/-- The model asks at `e`, EthLib answers with its step to `f`, and both go
    on together. -/
def Meets (cd : TxCall) (s : Own) (e f : Frame) (action : Action) : Prop :=
  ∃ q k ans s', action = .exit (.ask q s k) ∧ Answered s e f q ans ∧ k ans = state f s' ∧
    Rel cd (state f s') f ∧ f.code = e.code ∧ f.message = e.message

theorem Went.stack {kind : CallKind} {o : Operands} {w : Option Frame} (g : Went kind e f o w) :
    e.stack.val = o.stack kind := by
  cases g with
  | refused _ why => exact why.stack
  | ran _ launch => exact launch.stack

theorem Went.free {kind : CallKind} {o : Operands} {w : Option Frame} (g : Went kind e f o w)
    (none : kind.sendsValue = false) : o.value.toNat = 0 := by
  cases g with
  | refused _ why => rw [why.valued none]; rfl
  | ran _ launch => rw [launch.valued none]; rfl

/-- The three calls that can change the caller's account. -/
theorem Went.meets {kind : CallKind} {o : Operands} {w : Option Frame} (h : Rel cd (state e s) e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none) (at_ : At kind e) (ne : kind ≠ .staticcall)
    (g : Went kind e f o w) (dynamic : kind = .call → e.message.isStatic = true → o.value = 0) :
    Tarn.Tx.step cd (bytes e.code) (state e s) = .stuck ∨
      Meets cd s e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  obtain ⟨r,s',replied,next,rest⟩ := g.replied h
  have stack := g.stack
  have pc : (view e).pc = e.pc := rfl
  by_cases high : 2^160 ≤ o.addr.toNat
  · left
    cases kind <;> simp only [At,Operands.stack] at at_ stack <;> try contradiction
    all_goals
      simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,at_,Option.map_some,state]
      simp only [Tarn.Tx.execute,view,stack,List.map_cons,ite_eq_left high]
  right
  cases kind <;> try contradiction
  case call =>
    have calm : (cd.static && decide (o.value.toNat > 0)) = false := by
      rw [h.env.static]
      cases hs : e.message.isStatic with
      | false => rfl
      | true => rw [dynamic rfl hs]; rfl
    have at' := at_
    simp only [At,Operands.stack] at at' stack
    refine ⟨.call o.addr.toNat o.value.toNat o.gas.toNat (bytesAt (mem e.memory) o.src.toNat o.len.toNat),_,r,s',
      ?_,⟨h.base.running,w,⟨at_,o,g,rfl,rfl,rfl,rfl⟩,replied⟩,next,rest⟩
    simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,at',Option.map_some,state]
    simp only [Tarn.Tx.execute,view,stack,List.map_cons,ite_eq_right high,calm,Bool.false_eq_true,ite_false]
  case callcode =>
    have at' := at_
    simp only [At,Operands.stack] at at' stack
    refine ⟨.callcode o.addr.toNat o.value.toNat o.gas.toNat (bytesAt (mem e.memory) o.src.toNat o.len.toNat),_,r,s',
      ?_,⟨h.base.running,w,⟨at_,o,g,rfl,rfl,rfl,rfl⟩,replied⟩,next,rest⟩
    simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,at',Option.map_some,state]
    simp only [Tarn.Tx.execute,view,stack,List.map_cons,ite_eq_right high]
  case delegatecall =>
    have at' := at_
    simp only [At,Operands.stack] at at' stack
    refine ⟨.delegate o.addr.toNat o.gas.toNat (bytesAt (mem e.memory) o.src.toNat o.len.toNat),_,r,s',
      ?_,⟨h.base.running,w,⟨at_,o,g,rfl,g.free rfl,rfl,rfl⟩,replied⟩,next,rest⟩
    simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,at',Option.map_some,state]
    simp only [Tarn.Tx.execute,view,stack,List.map_cons,ite_eq_right high]

/-- A STATICCALL that is not closed. -/
theorem Went.meets_static {o : Operands} {w : Option Frame} (h : Rel cd (state e s) e)
    (alive : Occupied e.message.currentTarget e.state) (at_ : AtCall e) (opened : ¬ Sealed e)
    (g : Went .staticcall e f o w) :
    Tarn.Tx.step cd (bytes e.code) (state e s) = .stuck ∨
      Meets cd s e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  obtain ⟨world,next,rest⟩ := g.told_static h alive
  have stack := g.stack
  have pc : (view e).pc = e.pc := rfl
  have gas : ¬ o.gas.toNat = W - 1 := fun eq => opened ⟨at_,by rw [stack]; exact congrArg some eq⟩
  have dec := at_
  unfold AtCall at dec
  simp only [Operands.stack] at stack
  by_cases low : o.addr.toNat < 2^160
  case neg =>
    left
    simp only [Tarn.Tx.step,fetch,decodeAt,dec,state,Tarn.Tx.execute,baseStep,view,stack,
      List.map_cons,ite_eq_right gas,ite_eq_right low]
  right
  refine ⟨.static o.addr.toNat o.gas.toNat (bytesAt (mem e.memory) o.src.toNat o.len.toNat),
    fun a => resume (e.pc+1) (o.rest.map BitVec.toNat) (mem e.memory) o.dst.toNat o.cap.toNat s a.1 a.2,told w,s,
    ?_,⟨h.base.running,w,⟨at_,o,g,rfl,g.free rfl,rfl,rfl⟩,rfl,world⟩,next,rest⟩
  simp only [Tarn.Tx.step,fetch,decodeAt,dec,state,Tarn.Tx.execute,baseStep,view,stack,
    List.map_cons,ite_eq_right gas,ite_eq_left low]

/-- EXTCODESIZE reads the code as it is at this step. -/
theorem size_meets (h : Rel cd (state e s) e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some .codeSize)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    Meets cd s e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  have run := hs
  rw [size_dispatch ext] at run
  cases hr : extcodesizeStep e with
  | error => rw [hr] at run; cases run
  | ok g =>
  rw [hr] at run
  cases run
  obtain ⟨⟨x,e1⟩,h1,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e2,h2,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨code,h3,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e3,h4,hr⟩ := bind_ok_iff.mp hr
  cases hr
  have first := (popped h1).trans (accessed (x := toAddressMasked x))
  have all := (first.trans (charged h2)).trans (touched (x := toAddressMasked x))
  have found : codeOf e.state (toAddressMasked x) = .ok code := (same_code all.state _).symm.trans (mapped h3)
  have at_ : e.stack.val.head? = some x := by
    rcases e with ⟨_,⟨_|⟨_,_⟩,_⟩,_⟩ <;> cases h1; rfl
  have w : World e.message.currentTarget s (advance e3).state (advance e3).substate := by
    have last : Held e (advance e3) := all.trans ((pushed h4).trans ⟨rfl,rfl,rfl,rfl⟩)
    exact World.still h.world (.of_world last.state) last.logs
  have base := h.base
  refine ⟨.codeSize (x.toNat % 2^160),
    fun n => ⟨⟨e.pc+1,n % W :: e.stack.val.tail.map BitVec.toNat,mem e.memory⟩,s,bytes e.returnData⟩,
    code.size,s,?_,⟨h.base.running,ext,hs,x,code,at_,rfl,found,rfl⟩,?_⟩
  · clear hs first all found w
    have pc : (view e).pc = e.pc := rfl
    simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,ext,Option.map_some,state]
    rcases e with ⟨p,⟨_|⟨y,st⟩,_⟩,_⟩ <;> cases h1
    rfl
  clear hs first all found at_ ext dec h3
  have env := h.env
  rcases e with ⟨p,⟨_|⟨y,st⟩,hy⟩,m,cd',j,g,r,msg,o,t,a,u,z⟩ <;> cases h1
  obtain ⟨_,-,h2⟩ := bind_ok_iff.mp h2
  cases h2
  obtain ⟨q,hq,h4⟩ := bind_ok_iff.mp h4
  cases h4
  unfold Stack.push at hq
  split at hq <;> cases hq
  refine ⟨?_,⟨⟨rfl,base.running,base.clean,base.aligned,base.flags⟩,env.move rfl,w,rfl⟩,rfl,rfl⟩
  simp only [state,view,advance,recordAccountRead,List.map_cons,BitVec.toNat_ofNat,List.tail_cons]
  rfl

end Osaka.Tx
