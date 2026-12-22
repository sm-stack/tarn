/- One-instruction simulation and the checked-tree theorem. A back edge
   needs its own continuation proof. A fuel limit only bounds reflection. -/
import Test.Tx.Check
import Test.Tx.History
import Tarn.Proof.Simplify

namespace Tarn.Tx
open Kernel
open EVM (From segment ofStock)

private theorem stack_rel (e : Env) (xs : List Sym) :
    Rel (fun x v => x.den e = v) xs (xs.map (Sym.den e)) := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl, ih⟩

private theorem stack_eq (e : Env) {xs : List Sym} {vs : List Nat}
    (h : Rel (fun x v => x.den e = v) xs vs) : vs = xs.map (Sym.den e) := by
  induction xs generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons _ _ ih =>
    obtain ⟨_, _, rfl, rfl, ht⟩ := rel_cons h
    rw [List.map_cons, ih ht]

private theorem mask_address (a : Nat) : Nat.land (2^160 - 1) a = a % 2^160 := by
  change (2^160 - 1) &&& a = a % 2^160
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Kernel.Simplify.bit_mask, Nat.testBit_mod_two_pow]

private theorem protected_step {cd code m m' r}
    (h : EVM.step cd code m = if cd.static then .exit (.done .halts) else .next m') (tail : From cd code m' r) :
    From cd code m (if cd.static then .halts else r) := by
  split at h
  · rename_i hs
    rw [ite_eq_left hs, From]
    exact ⟨1, by rw [segment, h]⟩
  · rename_i hs
    rw [ite_eq_right hs]
    exact onward h tail

private theorem stopped {cd code m b} (h : EVM.step cd code m = .exit b) : segment cd code 1 m = some b := by
  rw [segment, h]

private theorem empty_copy (dst : Nat) (d : List Nat) (m : Nat → Nat) : copyBytes d dst 0 m = m := by
  funext i
  simp [copyBytes] <;> omega

private theorem split_topics (e : Env) {n : Nat} {st ts rest : List Sym}
    (h : splitN n st = some (ts, rest)) :
    splitN n (st.map (Sym.den e)) = some (ts.map (Sym.den e), rest.map (Sym.den e)) := by
  induction n generalizing st ts with
  | zero => cases h; rfl
  | succ n ih =>
    cases st with
    | nil => contradiction
    | cons a st =>
      simp only [splitN] at h
      split at h
      · rename_i _ _ hs
        cases h
        simp only [List.map_cons, splitN, ih hs]
      · contradiction

private theorem split_parts {n : Nat} {l a b : List Nat} (h : splitN n l = some (a, b)) :
    n ≤ l.length ∧ l.take n = a ∧ l.drop n = b := by
  rw [EVM.splitN_eq] at h
  split at h
  · cases h; exact ⟨‹_›, rfl, rfl⟩
  · contradiction

/-- The frame that a call goes back to. -/
private def resume (pc : Nat) (st : List Nat) (mem : Nat → Nat) (o l : Nat) (own : Own) (b : Bool)
    (d : List Nat) : EVM.State := ⟨pc, (if b then 1 else 0) :: st, EVM.writeReply mem o l d, own, d⟩

private theorem output_den (m : Mem) (e : Env) (i dst len : Nat) :
    (m.output i dst len).den e = copyBytes (e.replies i) dst len (m.den e) := by
  unfold Mem.output
  split
  · subst len; rw [empty_copy]
  · simp [Mem.den]

private theorem resume_same (e : Env) (s : SymStore) (st : List Sym) (m : Mem)
    (pc r o l : Nat) (b : Bool) (d : List Nat) (ok : inScope s r st m = true) :
    Frame.den (e.reply r d) ⟨pc, .lit (if b then 1 else 0)::st, m.output (r+1) o l, s, r+1⟩ =
      resume pc (st.map (Sym.den e)) (m.den e) o l (s.den e) b d := by
  simp only [inScope, Bool.and_eq_true] at ok
  have h := reply_extends e s.gen r d
  simp only [Frame.den, List.map_cons, Sym.den, output_den, h.stack ok.1.1, h.live.2 m ok.1.2,
    h.store ok.2, resume, EVM.frame, EVM.reply_eq]
  simp [Env.reply]

private theorem resume_ok (e : Env) (s : SymStore) (st : List Sym) (m : Mem)
    (pc r o l : Nat) (w : Own) (d : List Nat) (ok : inScope s r st m = true) :
    Frame.den (e.success s.gen r w d)
      ⟨pc, .lit 1::st, m.output (r+1) o l, .root (s.gen+1), r+1⟩ =
      resume pc (st.map (Sym.den e)) (m.den e) o l w true d := by
  simp only [inScope, Bool.and_eq_true] at ok
  have h := success_extends e s.gen r w d
  simp only [Frame.den, List.map_cons, Sym.den, output_den, h.stack ok.1.1, h.live.2 m ok.1.2,
    SymStore.den, resume, EVM.frame, EVM.reply_eq]
  simp [Env.success, Env.reply]

theorem pair_bytes (mem : Nat → Nat) (k b : Nat) :
    bytesAt (storeWord (storeWord mem 32 b) 0 k) 0 64 =
      bytesOf 32 (k % W) ++ bytesOf 32 (b % W) := by
  rw [show 64 = 32+32 from rfl, bytesAt_add, bytesAt_word, bytesAt_word,
    loadWord_store_same, loadWord_store_other _ _ rfl rfl (by decide), loadWord_store_same]

theorem pair_forward (mem : Nat → Nat) (k b : Nat) :
    bytesAt (storeWord (storeWord mem 0 k) 32 b) 0 64 =
      bytesOf 32 (k % W) ++ bytesOf 32 (b % W) := by
  rw [show 64 = 32+32 from rfl, bytesAt_add, bytesAt_word, bytesAt_word,
    loadWord_store_other _ _ rfl rfl (by decide), loadWord_store_same, loadWord_store_same]

private theorem error_bytes (mem : Nat → Nat) (a b : Nat) :
    bytesAt (storeWord (storeWord mem 0 a) 32 b) 0 36 =
      bytesOf 32 (a % W) ++ (bytesOf 32 (b % W)).take 4 := by
  rw [show 36 = 32+4 from rfl, bytesAt_add, ← bytesAt_take _ (0+32) (show 4 ≤ 32 by decide),
    bytesAt_word, bytesAt_word, loadWord_store_other _ _ rfl rfl (by decide),
    loadWord_store_same, loadWord_store_same]

private def Sound (code : List Nat) (tail : Tail) (cont : Env → Run) (needs : Env → Prop) (go : Frame → Plan) :=
  ∀ e s, (go s).Needs needs code tail e →
    From e.cd code (s.den e) ((go s).eval cont tail e)

private theorem branch_ready (needs code tail e c f j) :
    (branchOn c f j).Needs needs code tail e =
      (if c.den e = 0 then f.Needs needs code tail e else j.Needs needs code tail e) := by
  cases c <;> try rfl
  simp only [branchOn, Sym.den]
  split <;> simp_all

private theorem branch_den (cont tail e c f j) :
    (branchOn c f j).eval cont tail e =
      (if c.den e = 0 then f.eval cont tail e else j.eval cont tail e) := by
  cases c <;> try rfl
  simp only [branchOn, Sym.den]
  split <;> simp_all

theorem Sym.addrOK_lt (e : Env) (a : Sym) (h : a.addrOK = true) : a.den e < 2^160 := by
  cases a <;> simp only [Sym.addrOK, decide_eq_true_eq] at h <;> try contradiction
  · exact h
  all_goals exact Nat.mod_lt _ (by decide)

private theorem forkValStep {P : Prop} (cd : Call) (code : List Nat) (pc next d v : Nat)
    (st : List Nat) (mem : Nat → Nat) (hd : isDest code d = true)
    (taken : Chosen v true →
      execI cd code .jumpi next ⟨pc, d :: v :: st, mem⟩ = .next ⟨d, st, mem⟩ → P)
    (fall : Chosen v false →
      execI cd code .jumpi next ⟨pc, d :: v :: st, mem⟩ = .next ⟨next, st, mem⟩ → P) : P := by
  by_cases hz : v = 0
  · exact fall hz (by simp only [execI, hz, ite_true])
  · exact taken hz (by simp only [execI, hz, hd, ite_false, ite_true])

set_option maxHeartbeats 1500000 in
private theorem tick_sound {code tail cont needs go} {destOK : Nat → Bool}
    (dest_sound : ∀ d, destOK d = true → isDest code d = true) (ih : Sound code tail cont needs go)
    (e : Env) (old pc : Nat) (s : SymStore) (r : Nat) (op : EVM.Instr) (st : List Sym) (mem : Mem)
    (h : EVM.fetch code old = some (op, pc)) :
    let p := tick destOK go pc s r op st mem
    p.Needs needs code tail e → From e.cd code (Frame.den e ⟨old, st, mem, s, r⟩) (p.eval cont tail e) := by
  have hs : EVM.step e.cd code (Frame.den e ⟨old, st, mem, s, r⟩) =
      EVM.execute e.cd code (Frame.den e ⟨old, st, mem, s, r⟩) pc op := by
    unfold EVM.step
    simp only [Frame.den, EVM.frame, h]
  clear h
  -- The stock instructions, by what `execI` says of them.
  have stock {i : Instr} {m'} (is : op = ofStock i)
      (run : execI e.cd.toCall code i pc ⟨old, st.map (Sym.den e), mem.den e⟩ = .next m')
      (plain : i ≠ .staticcall ∧ i ≠ .extcodecopy := by exact ⟨nofun, nofun⟩) :
      EVM.step e.cd code (Frame.den e ⟨old, st, mem, s, r⟩) = .next (EVM.frame m' (s.den e) (e.replies r)) :=
    hs.trans (is ▸ stock_next run _ _ plain)
  have ends {i : Instr} {out} (is : op = ofStock i)
      (run : execI e.cd.toCall code i pc ⟨old, st.map (Sym.den e), mem.den e⟩ = .done out)
      (plain : i ≠ .staticcall ∧ i ≠ .extcodecopy := by exact ⟨nofun, nofun⟩) :
      segment e.cd code 1 (Frame.den e ⟨old, st, mem, s, r⟩) = some (.done (EVM.ended (s.den e) out)) :=
    stopped (hs.trans (is ▸ stock_done run _ _ plain))
  unfold tick
  dsimp only
  split
  all_goals try first
    | (have on := stock (i := .sub) rfl rfl; exact fun h => onward on (ih e _ h))
    | (have on := stock (i := .shr) rfl rfl; exact fun h => onward on (ih e _ h))
    | (have on := stock (i := .shl) rfl rfl; exact fun h => onward on (ih e _ h))
    | (have on := stock (i := .mstore) rfl rfl; exact fun h => onward on (ih e _ h))
    | exact fun h => onward hs (ih e _ h)
    | exact fun h => protected_step hs (ih e _ h)
    -- CALLER, whose address the symbol cuts again.
    | (have on := hs.trans (congrArg (fun a => EVM.Action.next ⟨pc, a :: _, _, _, _⟩) (Nat.mod_mod _ _).symm)
       exact fun h => onward on (ih e _ h))
  · split
    · rename_i dup
      obtain ⟨_, hd, ht⟩ := rel_dupN (stack_rel e _) dup
      rw [stack_eq e ht] at hd
      exact fun h => onward (stock (i := .dup _) rfl (by simp only [execI, hd])) (ih e _ h)
    · exact fun h => False.elim h
  · split
    · rename_i swap
      obtain ⟨_, hd, ht⟩ := rel_swapN (stack_rel e _) swap
      rw [stack_eq e ht] at hd
      exact fun h => onward (stock (i := .swap _) rfl (by simp only [execI, hd])) (ih e _ h)
    · exact fun h => False.elim h
  · rw [Plan.Needs, Plan.eval]
    intro hr
    simp only [Frame.den, EVM.frame, List.map_cons, EVM.execute, Sym.den] at hs
    split <;> rename_i bound
    · rw [ite_eq_left bound, ← EVM.reply_part _ _ _ _ _ bound] at hs
      exact onward hs (ih e _ hr)
    · rw [ite_eq_right bound] at hs
      rw [From]
      exact ⟨1, stopped hs⟩
  · split
    · subst_vars
      exact fun h => onward (stock (i := .and) rfl (by
        simp only [List.map_cons, execI, Sym.den]; rw [mask_address])) (ih e _ h)
    · exact fun h => False.elim h
  · intro hr
    exact onward (stock (i := .keccak) rfl (by
      simp only [List.map_cons, execI, Sym.den, Mem.den, pair_bytes]; rfl)) (ih e _ hr)
  · intro hr
    exact onward (stock (i := .keccak) rfl (by
      simp only [List.map_cons, execI, Sym.den, Mem.den, pair_forward]; rfl)) (ih e _ hr)
  · intro hr
    refine onward hs ?_
    simpa only [Frame.den, EVM.frame, List.map_cons, SymStore.load_den, Bool.false_eq_true,
      ite_false] using ih e _ hr
  · intro hr
    refine onward hs ?_
    simpa only [Frame.den, EVM.frame, List.map_cons, SymStore.load_den, ite_true] using ih e _ hr
  · split
    · rename_i topics
      intro hr
      obtain ⟨fits, taken, left⟩ := split_parts (split_topics e topics)
      simp only [Frame.den, EVM.frame, List.map_cons, EVM.execute, Sym.den, ite_eq_left fits, taken, left,
        Mem.den, bytesAt_word, loadWord_store_same] at hs
      exact protected_step hs (ih e _ hr)
    · exact fun h => False.elim h
  · split
    · rename_i d c st dest
      rw [branch_ready, branch_den]
      refine forkValStep e.cd.toCall code old pc d (c.den e) (st.map (Sym.den e))
        (mem.den e) (dest_sound _ dest) ?_ ?_
      · intro nz hop
        change c.den e ≠ 0 at nz
        rw [ite_eq_right nz, ite_eq_right nz]
        exact fun h => onward (stock (i := .jumpi) rfl hop) (ih e _ h)
      · intro z hop
        change c.den e = 0 at z
        rw [ite_eq_left z, ite_eq_left z]
        exact fun h => onward (stock (i := .jumpi) rfl hop) (ih e _ h)
    · exact fun h => False.elim h
  · split
    · rename_i dest
      have found := dest_sound _ dest
      replace hs := stock (i := .jump) rfl (by simp only [List.map_cons, execI, Sym.den, found, ite_true]; rfl)
      split
      · exact fun h => onward hs h
      · exact fun h => onward hs (ih e _ h)
    · exact fun h => False.elim h
  · intro _
    rw [Plan.eval, From]
    exact ⟨1, ends (i := .ret) (out := .returns []) rfl (by simp [execI, Sym.den, readWords])⟩
  · intro _
    rw [Plan.eval, From]
    exact ⟨1, ends (i := .ret) (out := .returns [_]) rfl (by
      simp only [List.map_cons, execI, Sym.den, Mem.den, readWords, loadWord_store_same]; rfl)⟩
  · intro _
    rw [Plan.eval, From]
    exact ⟨1, ends (i := .revert) (out := .reverts []) rfl rfl⟩
  · intro _
    rw [Plan.eval, From]
    exact ⟨1, ends (i := .revert) (out := .reverts _) rfl (by
      simp only [List.map_cons, execI, Sym.den, Mem.den, error_bytes])⟩
  · split
    · rename_i o l st clean
      obtain ⟨addrOk, clean⟩ := Bool.and_eq_true_iff.mp clean
      have small := Sym.addrOK_lt e _ addrOk
      rw [Plan.eval, Plan.Needs]
      intro hr
      simp only [Frame.den, EVM.frame, List.map_cons, EVM.execute, Sym.den, Nat.not_le.mpr small, ite_false] at hs
      rw [Nat.mod_eq_of_lt small]
      split <;> rename_i guard
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
        rw [ite_eq_left guard] at hs
        rw [From]
        exact ⟨1, stopped hs⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
        rw [From]
        rw [ite_eq_right guard] at hs
        refine ⟨1, ?_⟩
        simp only [segment, Frame.den, EVM.frame, List.map_cons, Sym.den, hs, Input.den]
        refine ⟨_, rfl, ?_⟩
        intro reply
        cases reply with
        | failed d =>
          have post := ih _ _ (hr.1 d)
          have eq := resume_same e s st mem pc r o l false d clean
          simp only [Bool.false_eq_true, ite_false] at eq
          rw [eq] at post
          exact post
        | ok d w added =>
          have post := ih _ _ (hr.2 d w added)
          rw [resume_ok e s _ _ _ r _ _ _ d clean] at post
          exact post
    · exact fun h => False.elim h
  · split
    · rename_i o l st clean
      obtain ⟨guards, clean⟩ := Bool.and_eq_true_iff.mp clean
      obtain ⟨gasOk, addrOk⟩ := Bool.and_eq_true_iff.mp guards
      have small := Sym.addrOK_lt e _ addrOk
      rw [Plan.eval, Plan.Needs, From]
      rintro ⟨hf, hk⟩
      rw [Nat.mod_eq_of_lt small]
      simp only [Frame.den, EVM.frame, List.map_cons, EVM.execute, Sym.den, Nat.not_le.mpr small, ite_true,
        ne_eq, not_false_eq_true, of_decide_eq_true gasOk, ite_false] at hs
      refine ⟨1, ?_⟩
      simp only [segment, Frame.den, EVM.frame, List.map_cons, Sym.den, hs, Input.den]
      refine ⟨_, rfl, ?_⟩
      rintro ⟨b, d⟩
      cases b
      · have post := ih _ _ (hf d)
        have eq := resume_same e s st mem pc r o l false d clean
        simp only [Bool.false_eq_true, ite_false] at eq
        rw [eq] at post
        exact post
      · have post := ih _ _ (hk d)
        have eq := resume_same e s st mem pc r o l true d clean
        simp only [ite_true] at eq
        rw [eq] at post
        exact post
    · exact fun h => False.elim h
  · exact fun h => False.elim h

structure Cursor.Valid (code : List Nat) (c : Cursor) : Prop where
  suffix : drop c.pc code = c.bytes
  dest : ∀ d, elem d (jumpdests c.bytes c.pc c.skip) = true → isDest code d = true

theorem Cursor.start_valid (code) : (Cursor.start code).Valid code := ⟨rfl, fun _ h => h⟩

theorem Cursor.Valid.advance {code c} (h : Cursor.Valid code c) (n : Nat) :
    (c.advance n).Valid code := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    obtain ⟨pc, bytes, skip⟩ := c
    cases bytes with
    | nil => exact h
    | cons op rest =>
      rw [Cursor.advance.eq_def]
      dsimp only
      apply ih
      constructor
      · have eq : drop pc code = op :: rest := h.suffix
        change drop (pc + 1) code = rest
        rw [← drop_drop, eq]
        rfl
      · intro d hd
        apply h.dest d
        cases skip with
        | succ => exact hd
        | zero =>
          simp only [jumpdests]
          split
          · rw [elem]
            split
            · rfl
            · exact hd
          · exact hd

theorem Cursor.Valid.fetch {code c} (h : Cursor.Valid code c) (pc : Nat) :
    c.fetch code pc = EVM.fetch code pc := by
  unfold Cursor.fetch
  split
  · rfl
  · rw [← h.suffix, drop_drop, Nat.add_sub_of_le (by omega), EVM.drop_eq]
    rfl

theorem Cursor.Valid.isDest {code c} (h : Cursor.Valid code c) (d : Nat) :
    c.dest code d = true → Tarn.isDest code d = true := by
  unfold Cursor.dest
  split
  · exact id
  · exact h.dest d

-- Use the same pointwise transport as Kernel.choose_sound. A stateful
-- continuation must see the very same store and returndata buffer too.
theorem Frame.join_sound (e : Env) (a b : Frame) (h : a.joinOk b = true) :
    a.den e = b.den e := by
  unfold joinOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨pc, tags⟩, ⟨mem, store⟩, ret⟩ := h
  have slots := all2_rel (p := fun a b : Sym => decide (a = b)) (R' := fun x v => Sym.den e x = v)
    (fun _ _ _ he hv => (of_decide_eq_true he) ▸ hv) _ _ _ tags (stack_rel e a.stack)
  have eq := stack_eq e slots
  simp only [den, pc, eq, mem, store, ret]

private theorem join_step {stop : Option Frame} {a : Frame} {e : Env} {code r}
    (ok : stop.any a.joinOk = true)
    (next : ∀ f, stop = some f → From e.cd code (Frame.den e f) r) :
    From e.cd code (a.den e) r := by
  cases stop with
  | none => contradiction
  | some b =>
    rw [Frame.join_sound e a b ok]
    exact next _ rfl

-- The suffix proof is parametric in the history at the cut, including
-- all the worlds and returndata supplied by preceding calls.
theorem walkRegion_sound {code tail cont needs c} {cut : Frame → Option Plan}
    (hc : Cursor.Valid code c)
    (next : ∀ (e : Env) (f : Frame) (p : Plan), cut f = some p →
      p.Needs needs code tail e → From e.cd code (f.den e) (p.eval cont tail e))
    (n : Nat) (e : Env) (f : Frame) :
    (walkRegion code c cut n f).Needs needs code tail e →
      From e.cd code (f.den e) ((walkRegion code c cut n f).eval cont tail e) := by
  induction n generalizing e f with
  | zero =>
    rw [walkRegion]
    split
    · exact next e f _ ‹_›
    · exact fun h => False.elim h
  | succ n ih =>
    rw [walkRegion]
    split
    · exact next e f _ ‹_›
    cases f with
    | mk pc st mem s r =>
      dsimp only
      rw [hc.fetch]
      cases hf : EVM.fetch code pc with
      | none => exact fun h => False.elim h
      | some pair =>
        obtain ⟨op, pc'⟩ := pair
        exact tick_sound hc.isDest ih e pc pc' s r op st mem hf

private theorem walkTo_sound {code tail cont needs stop c}
    (hc : Cursor.Valid code c)
    (next : ∀ (e : Env) (f : Frame), stop = some f → needs e → From e.cd code (f.den e) (cont e))
    (n : Nat) : Sound code tail cont needs (walkTo code c stop n) := by
  apply walkRegion_sound hc
  intro e f p eq
  unfold frameCut at eq
  split at eq
  · cases eq
    split
    · exact fun h => join_step (e := e) ‹_› (fun b hb => next e b hb h)
    · exact fun h => False.elim h
  · contradiction

theorem checkAt_sound {code c stop n start p tail cont needs}
    (hc : Cursor.Valid code c) (checked : checkAt code c stop n start p = true)
    (next : ∀ (e : Env) (f : Frame), stop = some f → needs e → From e.cd code (f.den e) (cont e))
    (e : Env) (ready : p.Needs needs code tail e) :
    From e.cd code (start.den e) (p.eval cont tail e) := by
  have he := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  rw [← he] at ready ⊢
  exact walkTo_sound hc next n e start ready

theorem check_sound {code n start p} (checked : check code n start p = true)
    (tail : Tail) (e : Env) (ready : p.Ready code tail e) :
    From e.cd code (start.den e) (p.den tail e) :=
  checkAt_sound (Cursor.start_valid code) checked (fun _ _ h => nomatch h) e ready

theorem checkSegments_sound {code path} (checked : checkSegments code path = true)
    (tail : Tail) (e : Env) (ready : path.Ready code tail e) :
    From e.cd code (path.start.den e) (path.den tail e) := by
  unfold checkSegments at checked
  have hc := Cursor.start_valid code
  generalize Cursor.start code = c at hc checked
  induction path generalizing e c with
  | last =>
    exact checkAt_sound hc checked (fun _ _ h => nomatch h) e ready
  | link f n p rest ih =>
    obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp checked
    exact checkAt_sound (cont := rest.den tail) (needs := rest.Ready code tail)
      hc here (fun e' _ eq hr => by cases eq; exact ih e' hr _ (hc.advance _) later) e ready

end Tarn.Tx
