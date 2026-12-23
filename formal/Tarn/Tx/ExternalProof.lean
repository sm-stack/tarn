import Tarn.Tx.Run
import Tarn.Machine
import Tarn.Tx.External
import Tarn.Proof.AbiDispatch
import Tarn.Proof.AbiTuple

namespace Tarn.Tx.External

theorem dispatch_encodeCall {ms : List Method} {m : Method} {vs : List SolidityABI.AbiValue}
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (ok : ABI.Canonical m vs)
    (cd : TxCall) (pre : Own) (pay : m.payable = true ∨ cd.value = 0) :
    dispatch ms (input m vs cd) pre = invoked m vs cd (input m vs cd) pre := by
  obtain ⟨sel,size,args,_,good⟩ := ok.layout cd.chain cd.value
  have value : m.payable = true ∨ callValue (input m vs cd).toCall = 0 := by
    refine pay.imp_right fun e => ?_
    change cd.value % W = 0
    rw [e]; rfl
  unfold dispatch invoked
  rw [show (input m vs cd).toCall = m.input cd.chain vs cd.value from rfl, ABI.paid_hit _ distinct mem sel value size good]
  unfold ABI.MethodOf.invoke
  rw [args.apply]

theorem runs_encodeCall {ms : List Method} {m : Method} {vs : List SolidityABI.AbiValue}
    {code : List Nat} (distinct : ABI.Distinct ms) (mem : m ∈ ms) (ok : ABI.Canonical m vs)
    (cd : TxCall) (pre : Own) (pay : m.payable = true ∨ cd.value = 0)
    (model : Runs (input m vs cd) pre code (dispatch ms (input m vs cd) pre)) :
    Runs (input m vs cd) pre code (invoked m vs cd (input m vs cd) pre) := by
  rwa [← dispatch_encodeCall distinct mem ok cd pre pay]

-- Rewrite a closed table to ordinary ordered binds. Only these lemmas
-- need to know the decoder's implementation.
def serve (m : Method) : Entry := fun cd =>
  if 4 ≤ dataSize cd.toCall then run (ABI.paidArm cd.toCall m) cd else fun _ => .reverts []

-- Accumulate the scalar ABI failures before the first effect. A decoder
-- is read-only and all its failures have the same empty payload.
def args (bad w i : Nat) (ps : List Scalar) (k : ABI.ParamsType (ps.map param) → Entry) : Entry :=
  fun cd => if bad = 0 then run (ABI.readParams cd.toCall w (ps.map param) i fun xs => .ok (k xs)) cd
    else fun _ => .reverts []

private theorem bad_zero (x y : Nat) : wor x y = 0 ↔ x = 0 ∧ y = 0 := Nat.or_eq_zero_iff

private theorem req (p : Prop) [Decidable p] (k : Entry) (cd : TxCall) (s : Own) :
    (Core.req (decide p) [] >>= fun _ => k) cd s =
      if p then k cd s else .reverts [] := by
  unfold Core.req
  by_cases h : p <;> simp [h] <;> rfl

private theorem getSize (k : Nat → Entry) (cd : TxCall) (s : Own) :
    (Core.callSize >>= k) cd s = k (dataSize cd.toCall) cd s := by
  unfold Core.callSize; rfl

private theorem getValue (k : Nat → Entry) (cd : TxCall) (s : Own) :
    (Core.callValue >>= k) cd s = k (callValue cd.toCall) cd s := by
  unfold Core.callValue; rfl

private theorem getArg (i : Nat) (k : Nat → Entry) (cd : TxCall) (s : Own) :
    (Core.callWord (wadd 4 (wmul 32 i)) >>= k) cd s = k (Prelude.argWord cd.toCall i) cd s := by
  unfold Core.callWord; rfl

private theorem getWord (a : Nat) (k : Nat → Entry) (cd : TxCall) (s : Own) :
    (Core.callWord a >>= k) cd s = k (cd.toCall a) cd s := by
  unfold Core.callWord; rfl

theorem nil : dispatch [] = throw [] := by
  funext cd s
  simp only [dispatch, ABI.dispatch, ABI.selectMethod,ite_self]
  rfl

theorem cons (m : Method) (ms : List Method) :
    dispatch (m :: ms) = (Core.callWord 0 >>= fun x => selector x >>= fun sig =>
      if sig = m.selector.toNat then serve m else dispatch ms) := by
  funext cd s
  unfold Core.callWord
  change _ = (if Prelude.selector cd.toCall = m.selector.toNat then serve m else dispatch ms) cd s
  by_cases h : Prelude.selector cd.toCall = m.selector.toNat <;>
    by_cases hn : 4 ≤ dataSize cd.toCall <;>
    simp [dispatch,ABI.dispatch,serve,ABI.selectMethod,weq,h,hn] <;> rfl

/-! ### Arrays -/

private theorem bit_and (p q : Prop) [Decidable p] [Decidable q] :
    wand (if p then 1 else 0) (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases p <;> by_cases q <;> simp [*,wand]

private theorem bit_not (p : Prop) [Decidable p] :
    wiszero (if p then 1 else 0) = if ¬p then 1 else 0 := by
  by_cases p <;> simp [*,wiszero]

/-- What the decoder of an array in slot `i` asks. `cap` is how many
    elements that many whole words hold. -/
private abbrev Lies (cap : Nat → Nat) (n rel len w i : Nat) : Prop :=
  i < w ∧ ¬ n < 4 ∧ wmod rel 32 = 0 ∧ ¬ wdiv rel 32 < w ∧ ¬ wsub n 4 < rel ∧
  ¬ wsub n (wadd 4 rel) < 32 ∧ ¬ cap (wdiv (wsub n (wadd (wadd 4 rel) 32)) 32) < len

/-- Zero where the array lies as the decoder asks. -/
def misplaced (n rel len w i : Nat) : Nat :=
  wor (wiszero (wlt i w)) (wor (wlt n 4) (wor (wmod rel 32) (wor (wlt (wdiv rel 32) w)
    (wor (wlt (wsub n 4) rel) (wor (wlt (wsub n (wadd 4 rel)) 32)
      (wlt (wdiv (wsub n (wadd (wadd 4 rel) 32)) 32) len))))))

/-- The same for `bytes`, whose length counts bytes. -/
def misplacedBytes (n rel len w i : Nat) : Nat :=
  wor (wiszero (wlt i w)) (wor (wlt n 4) (wor (wmod rel 32) (wor (wlt (wdiv rel 32) w)
    (wor (wlt (wsub n 4) rel) (wor (wlt (wsub n (wadd 4 rel)) 32)
      (wlt (wmul (wdiv (wsub n (wadd (wadd 4 rel) 32)) 32) 32) len))))))

private def lost (bytes : Bool) : Nat → Nat → Nat → Nat → Nat → Nat :=
  if bytes then misplacedBytes else misplaced

private def room (bytes : Bool) : Nat → Nat := if bytes then fun n => wmul n 32 else id

private theorem lost_zero (b n rel len w i) : lost b n rel len w i = 0 ↔ Lies (room b) n rel len w i := by
  have lt (a b : Nat) : wlt a b = 0 ↔ ¬ a < b := by unfold wlt; split <;> simp [*]
  have iz (a b : Nat) : wiszero (wlt a b) = 0 ↔ a < b := by
    unfold wiszero wlt; by_cases h : a < b <;> simp [h]
  cases b <;> simp only [lost,room,misplaced,misplacedBytes,Lies,bad_zero,lt,iz,Bool.false_eq_true,ite_true,ite_false,id]

private theorem readTail_eq (cd : Call) (w i : Nat) (z : Bool) :
    let rel := Prelude.argWord cd i
    let len := cd (wadd 4 rel)
    ABI.readTail cd w i z false =
      if lost z (dataSize cd) rel len w i = 0 then .ok (wadd (wadd 4 rel) 32,len) else .error [] := by
  intro rel len
  have slot : cd (wadd 4 (wmul i 32)) = rel := by
    show _ = cd (wadd 4 (wmul 32 i))
    unfold wmul; rw [Nat.mul_comm]
  have small : wmul len 1 = len := by
    unfold wmul; rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (cd.word_lt _)
  simp only [ABI.readTail,Bool.false_eq_true,ite_false,Prelude.abiTailAt,Prelude.withAbiPointer,slot]
  rw [ite_congr (propext (lost_zero ..)) (fun _ => rfl) (fun _ => rfl)]
  rw [show (if z = true then fun n => wmul n 32 else id) = room z from rfl]
  have iz (x : Nat) : wiszero x = if x = 0 then 1 else 0 := rfl
  simp only [wlt,bit_not,iz (wmod rel 32),bit_and]
  by_cases a : i < w <;> by_cases b : dataSize cd < 4 <;> by_cases c : wmod rel 32 = 0 <;>
    by_cases d : wdiv rel 32 < w <;> by_cases e : wsub (dataSize cd) 4 < rel <;>
    simp only [Lies,a,b,c,d,e,not_true_eq_false,not_false_eq_true,and_self,and_true,true_and,and_false,false_and,
      ite_true,ite_false,Nat.one_ne_zero,choose]
  by_cases f : wsub (dataSize cd) (wadd 4 rel) < 32 <;>
    by_cases g : room z (wdiv (wsub (dataSize cd) (wadd (wadd 4 rel) 32)) 32) < cd (wadd 4 rel) <;>
    simp only [f,g,not_true_eq_false,not_false_eq_true,and_self,and_true,true_and,and_false,false_and,
      ite_true,ite_false,Nat.one_ne_zero]
  · exact (ite_eq_right (not_not_intro g)).symm
  · exact (congrArg (fun x => Except.ok (wadd (wadd 4 rel) 32,x)) small).trans (ite_eq_left g).symm

private theorem scalar_error {cd : Call} {w i p α} {k : (param p).Value → May α}
    (h : ∀ x, k x = .error []) : ABI.readParam cd w i (param p) k = .error [] := by
  cases p <;> simp only [param,ABI.readParam]
  case word => exact h _
  case addr => unfold Prelude.checkedAddress Prelude.checkedWord; split <;> first | rfl | exact h _
  case flag => unfold Prelude.checkedBool; split <;> first | rfl | exact h _
  case digest => exact h _
  case byte => unfold Prelude.checkedWord; split <;> first | rfl | exact h _
  case uint => unfold Prelude.checkedWord; split <;> first | rfl | exact h _
  case int bits =>
    split
    · unfold Prelude.checkedSigned
      repeat' split
      all_goals first | rfl | exact h _
    · exact h _
  all_goals
    rw [readTail_eq]
    split <;> first | rfl | exact h _

/-- An array whose offset points into the head: its decoder refuses it. -/
private theorem overlap_error (cd : Call) (w : Nat) {α} : ∀ (ps : List Scalar) i
    (k : ABI.ParamsType (ps.map param) → May α), (∃ x ∈ ABI.overlaps cd w (ps.map param) i, x ≠ 0) →
    ABI.readParams cd w (ps.map param) i k = .error []
  | [], _, _, ⟨_,h,_⟩ => by cases h
  | p::ps, i, k, ⟨x,h,ne⟩ => by
    have rest (h : x ∈ ABI.overlaps cd w (ps.map param) (i+(param p).width)) :
        ABI.readParams cd w ((p::ps).map param) i k = .error [] :=
      scalar_error fun _ => overlap_error cd w ps _ _ ⟨x,h,ne⟩
    simp only [List.map_cons,ABI.overlaps] at h
    split at h
    · rename_i d
      rcases List.mem_cons.mp h with rfl | h
      · have small : Prelude.argWord cd i < 32*w := Decidable.byContradiction fun no => ne (by simp [wlt,no])
        have no (b) : lost b (dataSize cd) (Prelude.argWord cd i) (cd (wadd 4 (Prelude.argWord cd i))) w i ≠ 0 := by
          rw [Ne,lost_zero]
          rintro ⟨_,_,_,far,_⟩
          exact far (by unfold wdiv; simp; omega)
        cases p <;> simp only [param,ABI.AbiParam.dynamic,Bool.false_and,Bool.false_eq_true] at d
        all_goals
          show (ABI.readTail cd w i _ false).bind _ = _
          rw [readTail_eq,ite_eq_right (no _)]
          rfl
      · exact rest h
    · exact rest h

private theorem all_zero : ∀ (xs : List Nat) a, xs.foldl wor a = 0 ↔ a = 0 ∧ ∀ x ∈ xs, x = 0
  | [], a => by simp
  | x::xs, a => by
    rw [List.foldl_cons,all_zero xs,bad_zero]
    simp [and_assoc]

private theorem checkSize (cd : Call) (sel pay ps k) :
    let m := method sel pay ps k
    ABI.arm cd 0 m =
      (if ABI.width m.params = 0 then m.invoke cd else
        if 4+32*ABI.width m.params ≤ dataSize cd then m.invoke cd else .error []) := by
  intro m
  let w := ABI.width m.params
  by_cases bad : ∃ x ∈ ABI.overlaps cd w m.params 0, x ≠ 0
  · have fails : m.invoke cd = .error [] := overlap_error cd w ps 0 _ bad
    rw [fails,ite_self,ite_self]
    unfold ABI.arm
    dsimp only
    split
    · exact fails
    · rw [fails]; split <;> rfl
  · have zero : ∀ x ∈ ABI.overlaps cd w m.params 0, x = 0 := fun x h =>
      Decidable.byContradiction fun ne => bad ⟨x,h,ne⟩
    unfold ABI.arm
    dsimp only
    split
    · rename_i eq
      have := (List.append_eq_nil_iff.mp eq).2
      split at this <;> simp_all
    · rename_i h t eq
      have sum : t.foldl wor h = 0 ↔ ∀ x ∈ h::t, x = 0 := by
        rw [all_zero]; simp
      rw [← eq] at sum
      by_cases hz : ABI.width m.params = 0
      · have : t.foldl wor h = 0 := sum.mpr fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact zero x hx
          · rw [ite_eq_left hz] at hx; cases hx
        simp [this,hz]
      · by_cases fit : 4+32*ABI.width m.params ≤ dataSize cd
        · have : t.foldl wor h = 0 := sum.mpr fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact zero x hx
            · rw [ite_eq_right hz] at hx
              rw [List.mem_singleton.mp hx]
              simp [wlt,Nat.not_lt.mpr fit]
          simp [this,hz,fit]
        · have : t.foldl wor h ≠ 0 := fun s => by
            have := sum.mp s (wlt (dataSize cd) (4+32*ABI.width m.params))
              (List.mem_append_right _ (by rw [ite_eq_right hz]; exact List.mem_singleton_self _))
            simp [wlt,Nat.lt_of_not_le fit] at this
          simp [this,hz,fit]

theorem paid (sel pay ps k) :
    serve (method sel pay ps k) =
    (let w := ABI.width (ps.map param)
     Core.callSize >>= fun n =>
       if pay then args (wlt n (4+32*w)) w 0 ps k else
         Core.callValue >>= fun v => args (wor v (wlt n (4+32*w))) w 0 ps k) := by
  funext cd s
  have hit := checkSize cd.toCall sel pay ps k
  dsimp only [method] at hit
  rw [getSize]
  have ok : wlt (dataSize cd.toCall) (4+32*ABI.width (ps.map param)) = 0 ↔ 4+32*ABI.width (ps.map param) ≤ dataSize cd.toCall := by
    simp [wlt]
  cases pay <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  · rw [getValue]
    simp only [serve,ABI.paidArm,method,Bool.false_or,beq_iff_eq,hit,args,bad_zero,ok]
    by_cases size : 4+32*ABI.width (ps.map param) ≤ dataSize cd.toCall
    · have h := Nat.le_trans (Nat.le_add_right 4 _) size
      simp only [size,h,ite_true,and_true,ite_self]
      repeat' first | rfl | split
    · by_cases h : 4 ≤ dataSize cd.toCall
      · have nz : ABI.width (ps.map param) ≠ 0 := fun eq => size (by rw [eq]; exact h)
        simp only [size,nz,h,ite_true,ite_false,and_false]
        repeat' first | rfl | split
      · simp only [size,h,ite_false,and_false]
  · simp only [serve,ABI.paidArm,method,Bool.true_or,ite_true,hit,args,ok]
    by_cases size : 4+32*ABI.width (ps.map param) ≤ dataSize cd.toCall
    · have h := Nat.le_trans (Nat.le_add_right 4 _) size
      simp only [size,h,ite_true,ite_self]
      repeat' first | rfl | split
    · by_cases h : 4 ≤ dataSize cd.toCall
      · have nz : ABI.width (ps.map param) ≠ 0 := fun eq => size (by rw [eq]; exact h)
        simp only [size,nz,h,ite_true,ite_false]
        repeat' first | rfl | split
      · simp only [size,h,ite_false]

theorem empty (bad w i k) : args bad w i [] k =
    (Core.req (decide (bad = 0)) [] >>= fun _ => k ()) := by
  funext cd s
  rw [req]
  unfold args
  split <;> rfl

theorem word (bad w i ps k) : args bad w i (.word :: ps) k =
    (argument (4+i*32) >>= fun x => args bad w (i+1) ps fun xs => k (x,xs)) := by
  funext cd s
  change _ = args bad w (i+1) ps (fun xs => k (Word256.read cd.toCall (4+i*32),xs)) cd s
  unfold args
  split <;> rfl

theorem addr (bad w i ps k) : args bad w i (.addr :: ps) k =
    (Core.callWord (wadd 4 (wmul 32 i)) >>= fun x =>
      args (wor bad (wlt (2^160-1) x)) w (i+1) ps fun xs => k (Address.ofWord x,xs)) := by
  funext cd s
  rw [getArg]
  let x := Prelude.argWord cd.toCall i
  have e : x < 1 <<< 160 ↔ x ≤ 2^160-1 := by
    rw [show 1 <<< 160 = (2^160-1 : Nat).succ by decide]
    exact Nat.lt_succ_iff
  change (if bad = 0 then run ((Prelude.checkedAddress x).bind (fun y => ABI.readParams cd.toCall w
    (ps.map param) (i+1) fun xs => .ok (k (Address.ofWord y,xs)))) cd else fun _ => .reverts []) s = _
  unfold args
  simp only [bad_zero]
  have ok : wlt (2^160-1) x = 0 ↔ x ≤ 2^160-1 := by simp [wlt]
  simp only [show Prelude.argWord cd.toCall i = x from rfl,ok]
  unfold Prelude.checkedAddress Prelude.checkedWord wlt
  simp only [e]
  by_cases h : bad = 0 <;> by_cases a : x ≤ 2^160-1 <;> simp only [h,a,ite_true,ite_false,
    true_and,false_and,Nat.one_ne_zero] <;> rfl

theorem flag (bad w i ps k) : args bad w i (.flag :: ps) k =
    (Core.callWord (wadd 4 (wmul 32 i)) >>= fun x =>
      args (wor bad (wlt 1 x)) w (i+1) ps fun xs => k (decide (x = 1),xs)) := by
  funext cd s
  rw [getArg]
  let x := Prelude.argWord cd.toCall i
  have e : x < 2 ↔ x ≤ 1 := Nat.lt_succ_iff
  change (if bad = 0 then run ((Prelude.checkedBool x).bind (fun y => ABI.readParams cd.toCall w
    (ps.map param) (i+1) fun xs => .ok (k (decide (y = 1),xs)))) cd else fun _ => .reverts []) s = _
  unfold args
  simp only [bad_zero]
  have ok : wlt (1) x = 0 ↔ x ≤ 1 := by simp [wlt]
  simp only [show Prelude.argWord cd.toCall i = x from rfl,ok]
  unfold Prelude.checkedBool wlt
  simp only [e]
  by_cases h : bad = 0 <;> by_cases a : x ≤ 1 <;> simp only [h,a,ite_true,ite_false,
    true_and,false_and,Nat.one_ne_zero] <;> rfl

theorem digest (bad w i ps k) : args bad w i (.digest :: ps) k =
    (argument (4+i*32) >>= fun x => args bad w (i+1) ps fun xs => k (⟨x.val,x.bound⟩,xs)) := by
  funext cd s
  change _ = args bad w (i+1) ps (fun xs => k (Word256.read cd.toCall (4+i*32),xs)) cd s
  unfold args
  split <;> rfl

theorem byte (bad w i ps k) : args bad w i (.byte :: ps) k =
    (Core.callWord (wadd 4 (wmul 32 i)) >>= fun x =>
      args (wor bad (wlt 255 x)) w (i+1) ps fun xs => k (Fp.ofWord x,xs)) := by
  funext cd s
  rw [getArg]
  let x := Prelude.argWord cd.toCall i
  have e : x < 256 ↔ x ≤ 255 := Nat.lt_succ_iff
  change (if bad = 0 then run ((Prelude.checkedWord x 256).bind (fun y => ABI.readParams cd.toCall w
    (ps.map param) (i+1) fun xs => .ok (k (Fp.ofWord y,xs)))) cd else fun _ => .reverts []) s = _
  unfold args
  simp only [bad_zero]
  have ok : wlt 255 x = 0 ↔ x ≤ 255 := by simp [wlt]
  simp only [show Prelude.argWord cd.toCall i = x from rfl,ok]
  unfold Prelude.checkedWord wlt
  simp only [e]
  by_cases h : bad = 0 <;> by_cases a : x ≤ 255 <;> simp only [h,a,ite_true,ite_false,
    true_and,false_and,Nat.one_ne_zero] <;> rfl

/-- A narrow number of a call, as the code reads it. -/
def cut (bits x : Nat) : Fp (2^bits) := ⟨wmod x (2^bits),by
  have pos := Nat.two_pow_pos bits
  unfold wmod
  rw [ite_eq_right (Nat.ne_of_gt pos)]
  exact Nat.mod_lt _ pos⟩

theorem uint (bits bad w i ps k) : args bad w i (.uint bits :: ps) k =
    (Core.callWord (wadd 4 (wmul 32 i)) >>= fun x =>
      args (wor bad (wlt (2^bits-1) x)) w (i+1) ps fun xs => k (cut bits x,xs)) := by
  funext cd s
  rw [getArg]
  let x := Prelude.argWord cd.toCall i
  have e : x < 2^bits ↔ x ≤ 2^bits-1 := Nat.lt_iff_le_pred (Nat.two_pow_pos bits)
  change (if bad = 0 then run ((Prelude.checkedWord x (2^bits)).bind (fun y => ABI.readParams cd.toCall w
    (ps.map param) (i+1) fun xs => .ok (k (cut bits y,xs)))) cd else fun _ => .reverts []) s = _
  unfold args
  simp only [bad_zero]
  have ok : wlt (2^bits-1) x = 0 ↔ x ≤ 2^bits-1 := by simp [wlt]
  simp only [show Prelude.argWord cd.toCall i = x from rfl,ok]
  unfold Prelude.checkedWord wlt
  simp only [e]
  by_cases h : bad = 0 <;> by_cases a : x ≤ 2^bits-1 <;> simp only [h,a,ite_true,ite_false,
    true_and,false_and,Nat.one_ne_zero] <;> rfl

private theorem signed_ok (x bits : Nat) :
    wlt (2^bits-1) (wadd (2^(bits-1)) x) = 0 ↔ (bits < 256 → Prelude.signedFits x bits ≠ 0) := by
  have pos : 0 < 2^bits := Nat.two_pow_pos bits
  have key : wlt (2^bits-1) (wadd (2^(bits-1)) x) = 0 ↔ wadd (2^(bits-1)) x < 2^bits := by
    unfold wlt; split <;> simp <;> omega
  rw [key]
  unfold Prelude.signedFits
  rw [Nat.one_shiftLeft,Nat.one_shiftLeft]
  by_cases small : bits < 256
  · simp only [small,forall_const]
    unfold wlt; split <;> simp [*]
  · simp only [small,false_implies,iff_true]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt small))

theorem int (bits bad w i ps k) : args bad w i (.int bits :: ps) k =
    (argument (wadd 4 (wmul 32 i)) >>= fun x => args (wor bad (wlt (2^bits-1) (wadd (2^(bits-1)) x.val))) w (i+1) ps
      fun xs => k (⟨x.val,x.bound⟩,xs)) := by
  funext cd s
  change _ = args (wor bad (wlt (2^bits-1) (wadd (2^(bits-1)) (cd.toCall (wadd 4 (wmul 32 i)))))) w (i+1) ps
    (fun xs => k (⟨cd.toCall (wadd 4 (wmul 32 i)),cd.toCall.word_lt _⟩,xs)) cd s
  have slot : cd.toCall (wadd 4 (wmul i 32)) = cd.toCall (wadd 4 (wmul 32 i)) := by
    unfold wmul; rw [Nat.mul_comm]
  have same : (IntN.read cd.toCall (wadd 4 (wmul i 32)) : IntN bits) = ⟨cd.toCall (wadd 4 (wmul 32 i)),cd.toCall.word_lt _⟩ :=
    (IntN.eqVal _ _).mpr slot
  unfold args
  simp only [bad_zero,signed_ok]
  by_cases h : bad = 0
  · simp only [h,true_and,ite_true]
    change run ((if bits < 256 then _ else _)) cd s = _
    by_cases small : bits < 256
    · rw [ite_eq_left small,slot,same]
      unfold Prelude.checkedSigned
      rw [ite_eq_right (Nat.ne_of_lt small)]
      by_cases ok : Prelude.signedFits (cd.toCall (wadd 4 (wmul 32 i))) bits = 0
      · rw [ite_eq_left ok,ite_eq_right fun e => e small ok]; rfl
      · rw [ite_eq_right ok,ite_eq_left fun _ => ok]; rfl
    · rw [ite_eq_right small,same,ite_eq_left fun e => absurd e small]; rfl
  · simp only [h,false_and,ite_false]

/-- Every word is an `int256`. -/
theorem int256 (bad w i ps k) : args bad w i (.int 256 :: ps) k =
    (argument (wadd 4 (wmul 32 i)) >>= fun x => args bad w (i+1) ps fun xs => k (⟨x.val,x.bound⟩,xs)) := by
  rw [int]
  congr 1
  funext x
  have none : wlt (2^256-1) (wadd (2^(256-1)) x.val) = 0 := (signed_ok ..).mpr fun e => absurd e (Nat.lt_irrefl _)
  rw [none]
  congr 1
  exact Nat.or_zero _

private theorem array (p : Scalar) (el : Option SolidityABI.AbiType) (hp : param p = .tail el false)
    (bad w i ps) (k : ABI.ParamsType ((p::ps).map param) → Entry) : args bad w i (p :: ps) k =
    (Core.callSize >>= fun n => Core.callWord (wadd 4 (wmul 32 i)) >>= fun rel =>
      Core.callWord (wadd 4 rel) >>= fun len =>
      args (wor bad (lost el.isNone n rel len w i)) w (i+1) ps fun xs =>
        k (cast (congrArg ABI.AbiParam.Value hp.symm) (wadd (wadd 4 rel) 32,len),xs)) := by
  funext cd s
  rw [getSize,getArg,getWord]
  unfold args
  simp only [bad_zero]
  by_cases h : bad = 0 <;> simp only [h,ite_true,ite_false,true_and,false_and]
  have step : ABI.readParams cd.toCall w ((p::ps).map param) i (fun xs => .ok (k xs)) =
      (ABI.readTail cd.toCall w i el.isNone false).bind fun x => ABI.readParams cd.toCall w (ps.map param) (i+1)
        fun xs => .ok (k (cast (congrArg ABI.AbiParam.Value hp.symm) x,xs)) := by
    clear h
    revert k
    show ∀ k : (param p).Value × ABI.ParamsType (ps.map param) → Entry, ABI.readParam cd.toCall w i (param p)
      (fun x => ABI.readParams cd.toCall w (ps.map param) (i+(param p).width) fun xs => .ok (k (x,xs))) = _
    generalize param p = q at hp
    subst hp
    exact fun _ => rfl
  rw [step,readTail_eq]
  split <;> rfl

theorem words (bad w i ps k) : args bad w i (.words :: ps) k =
    (Core.callSize >>= fun n => Core.callWord (wadd 4 (wmul 32 i)) >>= fun rel =>
      Core.callWord (wadd 4 rel) >>= fun len =>
      args (wor bad (misplaced n rel len w i)) w (i+1) ps fun xs => k ((wadd (wadd 4 rel) 32,len),xs)) :=
  array .words (some .uint256) rfl ..

theorem addrs (bad w i ps k) : args bad w i (.addrs :: ps) k =
    (Core.callSize >>= fun n => Core.callWord (wadd 4 (wmul 32 i)) >>= fun rel =>
      Core.callWord (wadd 4 rel) >>= fun len =>
      args (wor bad (misplaced n rel len w i)) w (i+1) ps fun xs => k ((wadd (wadd 4 rel) 32,len),xs)) :=
  array .addrs (some .address) rfl ..

theorem bytes (bad w i ps k) : args bad w i (.bytes :: ps) k =
    (Core.callSize >>= fun n => Core.callWord (wadd 4 (wmul 32 i)) >>= fun rel =>
      Core.callWord (wadd 4 rel) >>= fun len =>
      args (wor bad (misplacedBytes n rel len w i)) w (i+1) ps fun xs => k ((wadd (wadd 4 rel) 32,len),xs)) :=
  array .bytes none rfl ..

/-! ### `receive` and `fallback` -/

/-- One test for each method, on a key no selector equals when the calldata
    is shorter than one. -/
def tree (ms : List Method) (key : Nat) (miss : Entry) : Entry :=
  match ms with
  | [] => miss
  | m :: ms => if key = m.selector.toNat then serve m else tree ms key miss

def routeKey (n x : Nat) : Nat := wor (wshr 224 x) (wshl 32 (wlt n 4))

private theorem key_short {n x : Nat} (h : n < 4) (sel : BitVec 32) : routeKey n x ≠ sel.toNat := by
  have big : 2^32 ≤ routeKey n x := by
    unfold routeKey
    rw [show wlt n 4 = 1 by simp [wlt,h],show wshl 32 1 = 2^32 from by decide +kernel]
    exact Nat.right_le_or
  have := sel.isLt
  omega

private theorem key_long {n x : Nat} (h : 4 ≤ n) : routeKey n x = wshr 224 x := by
  unfold routeKey
  rw [show wlt n 4 = 0 by simp [wlt,Nat.not_lt.mpr h],show wshl 32 0 = 0 from by decide +kernel]
  exact Nat.or_zero _

private theorem tree_miss {key : Nat} {miss : Entry} : ∀ {ms : List Method},
    (∀ m ∈ ms, key ≠ m.selector.toNat) → tree ms key miss = miss
  | [], _ => rfl
  | m :: ms, h => by
    rw [tree,ite_eq_right (h m (List.mem_cons_self ..))]
    exact tree_miss fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem named_cons (m : Method) (ms : List Method) (cd : Call) (enough : 4 ≤ dataSize cd) :
    named (m :: ms) cd = (Prelude.selector cd == m.selector.toNat || named ms cd) := by
  simp [named,enough]

private theorem tree_eq (cd : TxCall) (s : Own) (miss : Entry) (enough : 4 ≤ dataSize cd.toCall) : ∀ ms : List Method,
    tree ms (Prelude.selector cd.toCall) miss cd s = (if named ms cd.toCall then dispatch ms cd else miss cd) s
  | [] => by simp [tree,named]
  | m :: ms => by
    have hit : dispatch (m :: ms) cd =
        (if Prelude.selector cd.toCall = m.selector.toNat then serve m else dispatch ms) cd := by
      rw [cons]; unfold Core.callWord; rfl
    rw [tree,named_cons _ _ _ enough,hit]
    by_cases eq : Prelude.selector cd.toCall = m.selector.toNat
    · rw [ite_eq_left eq,ite_eq_left eq,beq_iff_eq.mpr eq,Bool.true_or,ite_eq_left rfl]
    · rw [ite_eq_right eq,ite_eq_right eq,beq_eq_false_iff_ne.mpr eq,Bool.false_or]
      exact tree_eq cd s miss enough ms

private theorem keyed (ms : List Method) (miss : Entry) (cd : TxCall) (s : Own) :
    tree ms (routeKey (dataSize cd.toCall) (cd.toCall 0)) miss cd s =
      (if named ms cd.toCall then dispatch ms cd else miss cd) s := by
  by_cases enough : 4 ≤ dataSize cd.toCall
  · rw [key_long enough]; exact tree_eq cd s miss enough ms
  · rw [tree_miss fun m _ => key_short (Nat.lt_of_not_le enough) m.selector]
    simp [named,enough]

theorem route_none (ms : List Method) (miss : Entry) :
    route ms none miss = (Core.callSize >>= fun n => Core.callWord 0 >>= fun x =>
      tree ms (routeKey n x) miss) := by
  funext cd s
  rw [getSize,getWord,keyed]
  rfl

theorem route_some (ms : List Method) (f miss : Entry) :
    route ms (some f) miss = (Core.callSize >>= fun n =>
      if n = 0 then f else Core.callWord 0 >>= fun x => tree ms (routeKey n x) miss) := by
  funext cd s
  rw [getSize]
  by_cases z : dataSize cd.toCall = 0
  · simp only [route,z,ite_true]
  · simp only [route,z,ite_false]
    rw [getWord,keyed]

theorem tree_nil (key : Nat) (miss : Entry) : tree [] key miss = miss := rfl
theorem tree_cons (m : Method) (ms : List Method) (key : Nat) (miss : Entry) :
    tree (m :: ms) key miss =
      (if key = m.selector.toNat then serve m else tree ms key miss : Tx (List Nat)) := rfl

/-! ### A table that splits its selectors -/

theorem tree_append (key : Nat) (miss : Entry) : ∀ as bs : List Method,
    tree (as ++ bs) key miss = tree as key (tree bs key miss)
  | [], _ => rfl
  | a :: as, bs => by rw [List.cons_append,tree,tree,tree_append key miss as bs]

/-- Leaving out methods that the key does not name changes nothing. -/
private theorem tree_filter {key : Nat} {miss : Entry} {keep : Method → Bool}
    (named : ∀ m : Method, key = m.selector.toNat → keep m = true) : ∀ ms : List Method,
    tree (ms.filter keep) key miss = tree ms key miss
  | [] => rfl
  | m :: ms => by
    by_cases h : key = m.selector.toNat
    · rw [List.filter_cons_of_pos (named m h),tree,tree,ite_eq_left h,ite_eq_left h]
    · by_cases k : keep m = true
      · rw [List.filter_cons_of_pos k,tree,tree,tree_filter named ms]
      · rw [List.filter_cons_of_neg k,tree,ite_eq_right h,tree_filter named ms]

/-- One comparison leaves the methods on its side of `p`. -/
theorem tree_split {ms lo hi : List Method} {miss : Entry} (key p : Nat)
    (hl : ms.filter (fun m => decide (m.selector.toNat < p)) = lo)
    (hh : ms.filter (fun m => decide (¬ m.selector.toNat < p)) = hi) :
    tree ms key miss = if key < p then tree lo key miss else tree hi key miss := by
  subst hl hh
  split
  · exact (tree_filter (fun m h => decide_eq_true (by omega)) ms).symm
  · exact (tree_filter (fun m h => decide_eq_true (by omega)) ms).symm

/-- The table without doors as `tree`. A selector is read past the end of
    short calldata, and each method checks the length itself. -/
theorem dispatch_tree (ms : List Method) :
    dispatch ms = (Core.callWord 0 >>= fun x => selector x >>= fun key => tree ms key (throw [])) := by
  induction ms with
  | nil => rw [nil]; funext cd s; unfold Core.callWord; rfl
  | cons m ms ih =>
    rw [cons,ih]
    funext cd s
    unfold Core.callWord
    show (if _ then _ else _ : Entry) cd s = (tree (m :: ms) _ _ : Entry) cd s
    rw [tree]
    split <;> rfl

/-- Empty calldata runs `receive`, with whatever value. -/
theorem route_empty (ms : List Method) (f miss : Entry) (cd : TxCall) (h : dataSize cd.toCall = 0) :
    route ms (some f) miss cd = f cd := by simp only [route,h,ite_true]

/-- Calldata without a selector of the table runs `fallback`. Without a
    `receive` that includes empty calldata. -/
theorem route_miss (ms : List Method) (receive : Option Entry) (miss : Entry) (cd : TxCall)
    (h : named ms cd.toCall = false) (some : receive = none ∨ dataSize cd.toCall ≠ 0) :
    route ms receive miss cd = miss cd := by
  cases receive with
  | none => simp only [route,h,Bool.false_eq_true,ite_false]
  | some f =>
    have some : dataSize cd.toCall ≠ 0 := some.resolve_left (by simp)
    simp only [route,h,some,Bool.false_eq_true,ite_false]

/-- An encoded call of a method in the table never reaches the other two. -/
theorem route_encodeCall {ms : List Method} {m : Method} {vs : List SolidityABI.AbiValue}
    (receive : Option Entry) (miss : Entry)
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (ok : ABI.Canonical m vs)
    (cd : TxCall) (pre : Own) (pay : m.payable = true ∨ cd.value = 0) :
    route ms receive miss (input m vs cd) pre = invoked m vs cd (input m vs cd) pre := by
  obtain ⟨sel,size,_,_,_⟩ := ok.layout cd.chain cd.value
  have enough : 4 ≤ dataSize (input m vs cd).toCall := Nat.le_trans (Nat.le_add_right ..) size
  have hit : named ms (input m vs cd).toCall = true := by
    simp only [named,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq]
    exact ⟨enough,m,mem,sel⟩
  rw [← dispatch_encodeCall distinct mem ok cd pre pay]
  have some : dataSize (input m vs cd).toCall ≠ 0 := by omega
  cases receive <;> simp only [route,hit,some,ite_true,ite_false]

theorem runs_route {ms : List Method} {m : Method} {vs : List SolidityABI.AbiValue}
    {code : List Nat} {receive : Option Entry} {miss : Entry}
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (ok : ABI.Canonical m vs)
    (cd : TxCall) (pre : Own) (pay : m.payable = true ∨ cd.value = 0)
    (model : Runs (input m vs cd) pre code (route ms receive miss (input m vs cd) pre)) :
    Runs (input m vs cd) pre code (invoked m vs cd (input m vs cd) pre) := by
  rwa [← route_encodeCall receive miss distinct mem ok cd pre pay]

end Tarn.Tx.External
