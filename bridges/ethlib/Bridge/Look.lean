/- What EthLib answers about an account: its balance, and the size, the hash
   and the bytes of its code. Each is read at the step itself, so an earlier
   call may have changed it. The code is the account's own. Under EIP-7702
   that can be a designator, and a call then runs the code of another. -/
import Bridge.Answer

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {cd : TxCall} {s : Own} {e f : Frame}

/-- An instruction that turns an address into a word about its account. -/
private theorem pushes {x v : U256} {n : Nat} {e1 e2 e3 : Frame} (h : Rel cd (state e s) e)
    (h1 : popWord e = .ok (x,e1)) (h2 : chargeGas (accessAddress e1 (toAddressMasked x)).2 n = .ok e2)
    (h3 : pushWord (recordAccountRead e2 (toAddressMasked x)) v = .ok e3) :
    world e2.state = world e.state ∧ e.stack.val.head? = some x ∧
      (⟨⟨e.pc+1,v.toNat % W :: e.stack.val.tail.map BitVec.toNat,mem e.memory⟩,s,bytes e.returnData⟩ : Tarn.Tx.State) =
        state (advance e3) s ∧
      Rel cd (state (advance e3) s) (advance e3) ∧ (advance e3).code = e.code ∧ (advance e3).message = e.message := by
  have paid := ((popped h1).trans (accessed (x := toAddressMasked x))).trans (charged h2)
  have last : Held e (advance e3) :=
    (paid.trans (touched (x := toAddressMasked x))).trans ((pushed h3).trans ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩)
  have w := World.still h.world (.of_world last.state) last.logs
  have base := h.base
  have env := h.env
  refine ⟨paid.state,?_⟩
  clear paid last
  rcases e with ⟨p,⟨_|⟨y,st⟩,hy⟩,m,cd',j,g,r,msg,o,t,a,u,z⟩ <;> cases h1
  obtain ⟨_,-,h2⟩ := bind_ok_iff.mp h2
  cases h2
  obtain ⟨q,hq,h3⟩ := bind_ok_iff.mp h3
  cases h3
  unfold Stack.push at hq
  split at hq <;> cases hq
  refine ⟨rfl,?_,⟨⟨rfl,base.running,base.clean,base.aligned,base.flags⟩,env.move rfl,w,rfl⟩,rfl,rfl⟩
  simp only [state,view,advance,recordAccountRead,List.map_cons,List.tail_cons,
    Nat.mod_eq_of_lt (show v.toNat < W from v.isLt)]
  rfl

theorem ran {run : Frame → Except EvmError Frame}
    (eq : EthLib.Execution.Evm.step .fusaka e = (.next <$> run e))
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) : run e = .ok f := by
  rw [eq] at hs
  cases hr : run e <;> rw [hr] at hs <;> cases hs
  rfl

theorem size_meets (h : Rel cd (state e s) e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some .codeSize)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    Meets cd s e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  have hr := ran (size_dispatch ext) hs
  obtain ⟨⟨x,e1⟩,h1,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e2,h2,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨code,h3,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e3,h4,hr⟩ := bind_ok_iff.mp hr
  cases hr
  obtain ⟨same,at_,next,rest⟩ := pushes h h1 h2 h4
  have found : codeOf e.state (toAddressMasked x) = .ok code :=
    (same_code (p := (recordAccountRead e2 (toAddressMasked x)).state) same _).symm.trans (mapped h3)
  refine ⟨.codeSize (x.toNat % 2^160),
    fun n => ⟨⟨e.pc+1,n % W :: e.stack.val.tail.map BitVec.toNat,mem e.memory⟩,s,bytes e.returnData⟩,
    code.size,s,?_,⟨h.base.running,ext,hs,x,code,at_,rfl,found,rfl⟩,?_,rest⟩
  · clear hs same next rest found
    have pc : (view e).pc = e.pc := rfl
    simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,ext,Option.map_some,state]
    rcases e with ⟨p,⟨_|⟨y,st⟩,_⟩,_⟩ <;> cases h1
    rfl
  · rw [← next,BitVec.toNat_ofNat]
    exact congrArg (fun n => (⟨⟨e.pc+1,n :: _,_⟩,s,_⟩ : Tarn.Tx.State)) (Nat.mod_mod _ _).symm

theorem balance_meets (h : Rel cd (state e s) e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some .balance)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    Meets cd s e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  have hr := ran (balance_dispatch ext) hs
  obtain ⟨⟨x,e1⟩,h1,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e2,h2,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e3,h4,hr⟩ := bind_ok_iff.mp hr
  cases hr
  obtain ⟨same,at_,next,rest⟩ := pushes h h1 h2 h4
  have found := same_account (p := (recordAccountRead e2 (toAddressMasked x)).state) same (toAddressMasked x)
  refine ⟨.balance (x.toNat % 2^160),
    fun n => ⟨⟨e.pc+1,n % W :: e.stack.val.tail.map BitVec.toNat,mem e.memory⟩,s,bytes e.returnData⟩,
    _,s,?_,⟨h.base.running,ext,hs,x,at_,rfl,congrArg (·.balance.toNat) found⟩,next,rest⟩
  clear hs same next rest found
  have pc : (view e).pc = e.pc := rfl
  simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,ext,Option.map_some,state]
  rcases e with ⟨p,⟨_|⟨y,st⟩,_⟩,_⟩ <;> cases h1
  rfl

theorem hash_meets (h : Rel cd (state e s) e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some .codeHash)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    Meets cd s e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  have hr := ran (hash_dispatch ext) hs
  obtain ⟨⟨x,e1⟩,h1,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e2,h2,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e3,h4,hr⟩ := bind_ok_iff.mp hr
  cases hr
  obtain ⟨same,at_,next,rest⟩ := pushes h h1 h2 h4
  have found := same_account (p := (recordAccountRead e2 (toAddressMasked x)).state) same (toAddressMasked x)
  refine ⟨.codeHash (x.toNat % 2^160),
    fun n => ⟨⟨e.pc+1,n % W :: e.stack.val.tail.map BitVec.toNat,mem e.memory⟩,s,bytes e.returnData⟩,
    _,s,?_,⟨h.base.running,ext,hs,x,at_,rfl,congrArg (fun a => (codeHashWord a).toNat) found⟩,next,rest⟩
  clear hs same next rest found
  have pc : (view e).pc = e.pc := rfl
  simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,ext,Option.map_some,state]
  rcases e with ⟨p,⟨_|⟨y,st⟩,_⟩,_⟩ <;> cases h1
  rfl

/-- The frame copies code of an account that `ch` has none for. -/
def Blank (ch : Chain) (e : Frame) : Prop :=
  ∃ x, e.stack.val.head? = some x ∧ ch.codeAt (x.toNat % 2^160) = []

private theorem copies (h : Rel cd (state e s) e) (hr : extcodecopyStep e = .ok f) :
    ∃ x d o l st code, e.stack.val = x::d::o::l::st ∧ codeOf e.state (toAddressMasked x) = .ok code ∧
      (⟨⟨e.pc+1,st.map BitVec.toNat,copyCode (bytes code) o.toNat d.toNat l.toNat (mem e.memory)⟩,s,
        bytes e.returnData⟩ : Tarn.Tx.State) = state f s ∧
      Rel cd (state f s) f ∧ f.code = e.code ∧ f.message = e.message := by
  rcases e with ⟨p, ⟨_|⟨v,_|⟨x,_|⟨y,_|⟨w,st⟩⟩⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  · cases hr
  · cases hr
  simp only [extcodecopyStep, popWord, Stack.pop, accessAddress, show Fork.fusaka ≥ .berlin by decide,
    ↓reduceIte, chargeGasAndMemory, chargeGas, GasMeter.charge, bindIf, bindOk, bindErr, Pure.pure,
    Except.pure] at hr
  split at hr
  · cases hr
  obtain ⟨b,hb,hr⟩ := bind_ok_iff.mp hr
  cases hr
  have hb := mapped hb
  have hg := growth m [(x,w)] h.base.aligned
  obtain ⟨sz,wr⟩ := copy_eq (hg.2 (x,w) (by simp)) (padded b y.toNat w.toNat)
  refine ⟨v,x,y,w,st,b,rfl,hb,?_,⟨⟨rfl,h.base.running,h.base.clean,sz.symm ▸ hg.1,h.base.flags⟩,
    h.env.move rfl,⟨h.world.slot,h.world.temp,h.world.balance,h.world.logs⟩,rfl⟩,rfl,rfl⟩
  simp only [state,view,advance,recordAccountRead,asGrow,wr,mem_grow]
  unfold copyCode
  simp only [asMem,mem_mod]

/-- EXTCODECOPY that is a question. The bytes are all of the account's code
    at this step. The model pads them as EthLib does. -/
theorem code_meets {n : Nat} (h : Rel cd (state e s) e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n)) (none : Blank cd.chain e)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    Meets cd s e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  obtain ⟨op,tr,eq⟩ := decode_eq e dec
  obtain ⟨rfl,hr⟩ : n = 1 ∧ extcodecopyStep e = .ok f := by
    cases op <;> cases tr
    exact ⟨rfl,ran eq hs⟩
  obtain ⟨x,d,o,l,st,code,stack,found,next,rest⟩ := copies h hr
  obtain ⟨x',hx,none⟩ := none
  rw [stack] at hx
  cases hx
  refine ⟨.code (x.toNat % 2^160),
    fun bs => ⟨⟨e.pc+1,st.map BitVec.toNat,copyCode bs o.toNat d.toNat l.toNat (mem e.memory)⟩,s,bytes e.returnData⟩,
    bytes code,s,?_,⟨h.base.running,dec,hs,x,code,by rw [stack]; rfl,rfl,found,rfl⟩,next,rest⟩
  clear hs hr next rest found eq
  have pc : (view e).pc = e.pc := rfl
  simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,state,Tarn.Tx.execute]
  simp only [baseStep,view,stack,List.map_cons,none,List.isEmpty_nil,ite_true]

/-! ### What the answers say -/

private theorem split_rev (m n v : Nat) : bytesRev (m+n) v = bytesRev m v ++ bytesRev n (v / 256^m) := by
  induction m generalizing v with
  | zero => simp [bytesRev]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [bytesRev,ih,List.cons_append,Nat.div_div_eq_div_mul,Nat.pow_succ']

/-- The low 160 bits of a word are the bytes of an address. -/
theorem masked_bytes (x : U256) : (toAddressMasked x).toList.map UInt8.toNat = bytesOf 20 x.toNat := by
  have h : (U256.toBeBytes x).toList.map UInt8.toNat = bytesOf 32 x.toNat := word_eq x
  unfold toAddressMasked
  rw [Vector.toList_drop,List.map_drop,h]
  unfold bytesOf
  rw [split_rev 20 12,List.reverse_append,List.drop_left' (by simp [Kernel.bytesRev_length])]

private theorem low_byte (a : Address) : ∀ b ∈ a.toList.map UInt8.toNat, b < 256 := by
  intro b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  exact x.toNat_lt

theorem address_word (a : Address) : a.toU256.toNat = beNat (a.toList.map UInt8.toNat) 0 := by
  have low := Kernel.beNat_lt _ 0 0 (low_byte a) (by decide)
  rw [show (a.toList.map UInt8.toNat).length = 20 by simp] at low
  unfold Address.toU256
  rw [BitVec.toNat_ofNat,ofBE_eq,Nat.mod_eq_of_lt (Nat.lt_trans low (by decide))]

theorem masked_word (x : U256) : (toAddressMasked x).toU256.toNat = x.toNat % 2^160 := by
  rw [address_word,masked_bytes,Kernel.beNat_bytesOf]

theorem address_inj {a b : Address} (h : a.toU256.toNat = b.toU256.toNat) : a = b := by
  have ha := bytesOf_beNat _ (low_byte a)
  have hb := bytesOf_beNat _ (low_byte b)
  rw [show (a.toList.map UInt8.toNat).length = 20 by simp,← address_word] at ha
  rw [show (b.toList.map UInt8.toNat).length = 20 by simp,← address_word] at hb
  exact Vector.toList_inj.mp (List.map_inj_right (fun _ _ h => UInt8.toNat_inj.mp h) |>.mp (by rw [← ha,← hb,h]))

theorem masked_self {x : U256} {a : Address} (h : x.toNat % 2^160 = a.toU256.toNat) : toAddressMasked x = a :=
  address_inj ((masked_word x).trans h)

/-- BALANCE of the own account is the balance that SELFBALANCE reads. -/
theorem own_balance {n : Nat} (env : Env cd e) (w : World e.message.currentTarget s e.state e.substate)
    (h : Answered s e f (.balance (cd.self % 2^160)) n) : n = s.store.balance := by
  obtain ⟨_,_,_,x,_,eq,rfl⟩ := h
  rw [masked_self (eq.trans env.self),w.balance]

/-- EIP-1052: an account that is not there, or is empty, has the hash 0. -/
theorem dead_hash {addr n : Nat} (h : Answered s e f (.codeHash addr) n)
    (dead : ∀ x : U256, x.toNat % 2^160 = addr → e.state.getAccount (toAddressMasked x) = EMPTY_ACCOUNT) :
    n = 0 := by
  obtain ⟨_,_,_,x,_,eq,rfl⟩ := h
  rw [dead x eq,codeHashWord,ite_eq_left rfl]
  rfl

/-- Any other account has the hash that its state records. One without code
    has the hash of no bytes. -/
theorem live_hash {addr n : Nat} (h : Answered s e f (.codeHash addr) n)
    (live : ∀ x : U256, x.toNat % 2^160 = addr → e.state.getAccount (toAddressMasked x) ≠ EMPTY_ACCOUNT) :
    ∃ x : U256, x.toNat % 2^160 = addr ∧
      n = (U256.fromBeBytes (e.state.getAccount (toAddressMasked x)).codeHash).toNat := by
  obtain ⟨_,_,_,x,_,eq,rfl⟩ := h
  exact ⟨x,eq,by rw [codeHashWord,ite_eq_right (live x eq)]⟩

/-- Where the state records the true hash of an account's code, EXTCODEHASH
    is KECCAK256 of the bytes that EXTCODECOPY copies. This also gives the
    hash of an account that holds ether and no code. -/
theorem known_hash {addr n : Nat} {code : ByteArray} (env : Env cd e) (h : Answered s e f (.codeHash addr) n)
    (live : ∀ x : U256, x.toNat % 2^160 = addr → e.state.getAccount (toAddressMasked x) ≠ EMPTY_ACCOUNT)
    (recorded : ∀ x : U256, x.toNat % 2^160 = addr →
      (e.state.getAccount (toAddressMasked x)).codeHash = EthLib.Cryptography.Hash.Keccak.keccak256 code) :
    n = cd.chain.hash (bytes code) % W := by
  obtain ⟨x,eq,rfl⟩ := live_hash h live
  rw [recorded x eq,env.hash]
  rfl

end Osaka.Tx
