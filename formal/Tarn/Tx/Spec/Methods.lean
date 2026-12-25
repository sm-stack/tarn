/- From calldata to the method that runs and its arguments, and back, for a
   Spec about the calls of a table of `tx_dispatch`. `dispatch_all` turns a
   claim about every call into one for each method, with its selector and what
   its arguments are in the calldata. `dispatch_method` says what a call with a
   given selector and given words runs. Both say the arguments by `Decodes`,
   whose rules for one argument at a time are here too.

   No statement of a contract reads this file and compilation does not use it. -/
import Tarn.Tx.Cases

namespace Tarn.ABI
open Surface

private theorem param_decodes (cd : Call) (n i : Nat) (p : AbiParam) :
    (∃ e, ∀ {β : Type} (k : p.Value → May β), readParam cd n i p k = .error e) ∨
    ∃ x, ∀ {β : Type} (k : p.Value → May β), readParam cd n i p k = k x := by
  have both {X : Type} (r : May X) (f : X → p.Value) :
      (∃ e, ∀ {β : Type} (k : p.Value → May β), r.bind (fun x => k (f x)) = .error e) ∨
      ∃ x, ∀ {β : Type} (k : p.Value → May β), r.bind (fun x => k (f x)) = k x := by
    cases r
    · exact .inl ⟨_,fun _ => rfl⟩
    · exact .inr ⟨_,fun _ => rfl⟩
  cases p with
  | tail | bool | address | field => exact both _ _
  | tuple _ _ d => cases d; exact .inr ⟨_,fun _ => rfl⟩; exact both _ _
  | uint256 | bytes32 | nat => exact .inr ⟨_,fun _ => rfl⟩
  | int bits =>
    unfold readParam
    dsimp only
    split
    · exact both _ fun _ => IntN.read cd _
    · exact .inr ⟨_,fun _ => rfl⟩

/-- The decoder reverts whatever follows it, or it has read `xs`. -/
theorem params_decode {α : Type} (cd : Call) (n : Nat) : ∀ (ps : List AbiParam) (i : Nat)
    (k : ParamsType ps → May α),
    (∃ e, readParams cd n ps i k = .error e) ∨ ∃ xs, Decodes cd n ps i xs ∧ readParams cd n ps i k = k xs
  | [], i, _ => .inr ⟨(),.nil i,rfl⟩
  | p :: ps, i, k => by
    rcases param_decodes cd n i p with ⟨e,h⟩ | ⟨x,h⟩
    · exact .inl ⟨e,h _⟩
    · rw [readParams, h]
      rcases params_decode cd n ps (i+p.width) (fun xs => k (x,xs)) with g | ⟨xs,dec,g⟩
      · exact .inl g
      · exact .inr ⟨(x,xs),.cons h dec,g⟩

namespace Decodes
variable {cd : Call} {n i : Nat} {ps : List AbiParam}

/-! One argument, read off the calldata. -/

theorem address_eq {xs : ParamsType (.address :: ps)} (h : Decodes cd n (.address :: ps) i xs) :
    xs.1 = Address.ofWord (Prelude.argWord cd i) ∧ Decodes cd n ps (i+1) xs.2 := by
  cases h with
  | cons head rest =>
    refine ⟨?_,rest⟩
    have h := head (β := Address) .ok
    change (Prelude.checkedAddress (Prelude.argWord cd i)).bind _ = _ at h
    unfold Prelude.checkedAddress Prelude.checkedWord at h
    split at h
    · cases h
    · exact (Except.ok.inj h).symm
theorem word_eq {xs : ParamsType (.uint256 :: ps)} (h : Decodes cd n (.uint256 :: ps) i xs) :
    xs.1 = Word256.read cd (4 + i * 32) ∧ Decodes cd n ps (i+1) xs.2 := by
  cases h with
  | cons head rest => exact ⟨(Except.ok.inj (head (β := U256) .ok)).symm,rest⟩

theorem flag_eq {xs : ParamsType (.bool :: ps)} (h : Decodes cd n (.bool :: ps) i xs) :
    xs.1 = decide (Prelude.argWord cd i = 1) ∧ Decodes cd n ps (i+1) xs.2 := by
  cases h with
  | cons head rest =>
    refine ⟨?_,rest⟩
    have h := head (β := Bool) .ok
    change (Prelude.checkedBool (Prelude.argWord cd i)).bind _ = _ at h
    unfold Prelude.checkedBool at h
    split at h
    · cases h
    · exact (Except.ok.inj h).symm
theorem digest_eq {xs : ParamsType (.bytes32 :: ps)} (h : Decodes cd n (.bytes32 :: ps) i xs) :
    xs.1 = Word256.read cd (4 + i * 32) ∧ Decodes cd n ps (i+1) xs.2 := by
  cases h with
  | cons head rest => exact ⟨(Except.ok.inj (head (β := Bytes32) .ok)).symm,rest⟩
theorem field_eq {p : Nat} [NeZero p] {xs : ParamsType (.field p :: ps)} (h : Decodes cd n (.field p :: ps) i xs) :
    xs.1 = Fp.ofWord (Prelude.argWord cd i) ∧ Prelude.argWord cd i < p ∧ Decodes cd n ps (i+1) xs.2 := by
  cases h with
  | cons head rest =>
    have h := head (β := Fp p) .ok
    change (Prelude.checkedWord (Prelude.argWord cd i) p).bind _ = _ at h
    unfold Prelude.checkedWord at h
    split at h
    · cases h
    · rename_i small
      refine ⟨(Except.ok.inj h).symm,?_,rest⟩
      simpa [wlt] using small

/-! One argument that the decoder takes. -/

theorem address {xs : ParamsType ps} (small : Prelude.argWord cd i < 2^160) (rest : Decodes cd n ps (i+1) xs) :
    Decodes cd n (.address :: ps) i (Address.ofWord (Prelude.argWord cd i),xs) :=
  .cons (fun _ => by
    change (Prelude.checkedAddress (Prelude.argWord cd i)).bind _ = _
    rw [Tx.External.checked_address small]; rfl) rest
theorem word {xs : ParamsType ps} (rest : Decodes cd n ps (i+1) xs) :
    Decodes cd n (.uint256 :: ps) i (Word256.read cd (4 + i * 32),xs) := .cons (fun _ => rfl) rest
theorem flag {xs : ParamsType ps} (small : Prelude.argWord cd i < 2) (rest : Decodes cd n ps (i+1) xs) :
    Decodes cd n (.bool :: ps) i (decide (Prelude.argWord cd i = 1),xs) :=
  .cons (fun _ => by
    change (Prelude.checkedBool (Prelude.argWord cd i)).bind _ = _
    unfold Prelude.checkedBool wlt
    rw [ite_eq_left small]; rfl) rest
theorem digest {xs : ParamsType ps} (rest : Decodes cd n ps (i+1) xs) :
    Decodes cd n (.bytes32 :: ps) i (Word256.read cd (4 + i * 32),xs) := .cons (fun _ => rfl) rest
theorem field {p : Nat} [NeZero p] {xs : ParamsType ps} (small : Prelude.argWord cd i < p)
    (rest : Decodes cd n ps (i+1) xs) : Decodes cd n (.field p :: ps) i (⟨Prelude.argWord cd i,small⟩,xs) := by
  have same : (Fp.ofWord (Prelude.argWord cd i) : Fp p) = ⟨Prelude.argWord cd i,small⟩ := by
    unfold Fp.ofWord wmod
    congr 1
    rw [ite_eq_right (NeZero.ne p), Nat.mod_eq_of_lt small]
  refine .cons (fun _ => ?_) rest
  change (Prelude.checkedWord (Prelude.argWord cd i) p).bind _ = _
  unfold Prelude.checkedWord wlt
  rw [ite_eq_left small, ← same]; rfl
end Decodes
end Tarn.ABI

namespace Tarn.Tx.External
open Surface

/-- A call reverts in the decoder or runs the method of its selector on what
    its calldata says. -/
theorem dispatch_decoded (ms : List Method) (cd : TxCall) (s : Own) :
    (∃ e, dispatch ms cd s = .reverts e) ∨ ∃ m ∈ ms, Prelude.selector cd.toCall = m.selector.toNat ∧
      ∃ xs, ABI.Decodes cd.toCall (ABI.width m.params) m.params 0 xs ∧
        dispatch ms cd s = run (m.handler cd.toCall xs) cd s := by
  have select (hit : Method → May Entry) (miss : May Entry) : ∀ ms : List Method,
      ABI.selectMethod cd.toCall hit miss ms = miss ∨ ∃ m ∈ ms, Prelude.selector cd.toCall = m.selector.toNat ∧
        ABI.selectMethod cd.toCall hit miss ms = hit m := by
    intro ms
    induction ms with
    | nil => exact .inl rfl
    | cons m ms ih =>
      unfold ABI.selectMethod
      split
      · rename_i h
        refine .inr ⟨m,List.mem_cons_self ..,Decidable.byContradiction fun ne => h ?_,rfl⟩
        exact ite_eq_right ne
      · exact ih.imp_right fun ⟨x,mem,h⟩ => ⟨x,List.mem_cons_of_mem _ mem,h⟩
  have arm (m : Method) : (∃ e, ABI.paidArm cd.toCall m = .error e) ∨ ∃ xs,
      ABI.Decodes cd.toCall (ABI.width m.params) m.params 0 xs ∧
          ABI.paidArm cd.toCall m = m.handler cd.toCall xs := by
    unfold ABI.paidArm ABI.arm
    dsimp only
    repeat' split
    all_goals first | exact .inl ⟨_,rfl⟩ | exact ABI.params_decode ..
  unfold dispatch ABI.dispatch
  dsimp only
  split
  · rcases select (ABI.paidArm cd.toCall) (.error []) ms with h | ⟨m,mem,sel,h⟩ <;> rw [h]
    · exact .inl ⟨_,rfl⟩
    · rcases arm m with ⟨e,g⟩ | ⟨xs,dec,g⟩ <;> rw [g]
      · exact .inl ⟨e,rfl⟩
      · exact .inr ⟨m,mem,sel,xs,dec,rfl⟩
  · exact .inl ⟨_,rfl⟩

/-- A claim about every call follows from one about a revert and one about
    each method. `simp only [dispatch.methods, List.forall_mem_cons]` splits the
    second by the table. -/
theorem dispatch_all {ms : List Method} {cd : TxCall} {s : Own} {P : Run → Prop} (fails : ∀ e, P (.reverts e))
    (each : ∀ m ∈ ms, Prelude.selector cd.toCall = m.selector.toNat →
      ∀ xs, ABI.Decodes cd.toCall (ABI.width m.params) m.params 0 xs → P (run (m.handler cd.toCall xs) cd s)) :
    P (dispatch ms cd s) := by
  rcases dispatch_decoded ms cd s with ⟨e,h⟩ | ⟨m,mem,sel,xs,dec,h⟩ <;> rw [h]
  · exact fails e
  · exact each m mem sel xs dec

/-- What a call runs whose selector names `m` and whose words are `xs`. Bytes
    after them are allowed. -/
theorem dispatch_method {ms : List Method} {m : Method} {cd : TxCall} {s : Own} {xs : ABI.ParamsType m.params}
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (sel : Prelude.selector cd.toCall = m.selector.toNat)
    (pay : m.payable = true ∨ callValue cd.toCall = 0) (size : 4 + 32 * ABI.width m.params ≤ dataSize cd.toCall)
    (args : ABI.Decodes cd.toCall (ABI.width m.params) m.params 0 xs)
    (good : ∀ b ∈ ABI.overlaps cd.toCall (ABI.width m.params) m.params 0, b = 0 := by intro _ h; cases h) :
    dispatch ms cd s = run (m.handler cd.toCall xs) cd s := by
  unfold dispatch
  rw [ABI.paid_hit _ distinct mem sel pay size good]
  exact congrFun (congrFun (congrArg run (args.apply _)) cd) s

end Tarn.Tx.External
