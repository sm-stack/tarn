import Tarn.Tx.Machine
import Tarn.Tx.External
import Tarn.Proof.AbiDispatch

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

private theorem flat (cd w i) (ps : List Scalar) :
    ABI.overlaps cd w (ps.map param) i = [] := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [ABI.overlaps,param,ABI.AbiParam.dynamic,ih]

private theorem checkSize (cd : Call) (m : Method)
    (h : ABI.overlaps cd (ABI.width m.params) m.params 0 = []) :
    ABI.arm cd 0 m =
      (if ABI.width m.params = 0 then m.invoke cd else
        if 4+32*ABI.width m.params ≤ dataSize cd then m.invoke cd else .error []) := by
  unfold ABI.arm
  simp only [h, List.nil_append]
  by_cases hz : ABI.width m.params = 0 <;> simp [hz,wlt]
  by_cases h : dataSize cd < 4 + 32 * ABI.width m.params
  · rw [ite_eq_left h,ite_eq_right (Nat.not_le.mpr h)]
  · rw [ite_eq_right h,ite_eq_left (Nat.le_of_not_lt h)]

theorem paid (sel pay ps k) :
    serve (method sel pay ps k) =
    (let w := ABI.width (ps.map param)
     Core.callSize >>= fun n =>
       if pay then args (wlt n (4+32*w)) w 0 ps k else
         Core.callValue >>= fun v => args (wor v (wlt n (4+32*w))) w 0 ps k) := by
  funext cd s
  have hit := checkSize cd.toCall (method sel pay ps k) (flat ..)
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

end Tarn.Tx.External
