/- A byte prefix of words, and the success flag and padded output of one
   STATICCALL. The source decides what to do on failure. -/
import Tarn.Tx.ClosedSlice
import Tarn.Tx.Code
import Tarn.Tx.Open

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame)

def lane (bs : List Nat) (i : Nat) : Nat := loadWord (fun k => bs.getD k 0) (32*i) % W

private theorem lane_eq (bs : List Nat) (i : Nat) :
    lane bs i = loadWord (fun k => bs.getD k 0) (32*i) := Nat.mod_eq_of_lt (loadWord_lt _ _)

def probeCode (p : Precompile) (len : Nat) : List (Nat × Instr × Nat) :=
  [(0,.push 0,1),(1,.push 0,2),(2,.mstore,3),
   (3,.push 0,4),(4,.push 32,6),(6,.mstore,7),
   (7,.push 0,8),(8,.push 64,10),(10,.mstore,11),
   (11,.push 0,12),(12,.push 96,14),(14,.mstore,15),
   (15,.push 128,17),(17,.push 0,18),(18,.push len,21),(21,.push 128,23),
   (23,.push p.callAddress,26),(26,.push 0,27),(27,.not,28),(28,.staticcall,29)]

private def clear (m : Nat → Nat) :=
  storeWord (storeWord (storeWord (storeWord m 0 0) 32 0) 64 0) 96 0

private theorem clear_out (m : Nat → Nat) (k : Nat) (h : 128 ≤ k) : clear m k = m k := by
  unfold clear
  repeat rw [storeWord_out _ _ _ (by omega)]

private theorem clear_in (m : Nat → Nat) (k : Nat) (h : k < 128) : clear m k = 0 := by
  have zero (μ : Nat → Nat) (o : Nat) (a : o ≤ k) (b : k < o + 32) : storeWord μ o 0 k = 0 := by
    rw [storeWord_in _ _ _ a b,show bytesOf 32 0 = List.replicate 32 0 by decide,
      getD_of_lt _ (by rw [List.length_replicate]; omega),List.getElem_replicate]
  unfold clear
  by_cases h₃ : 96 ≤ k
  · exact zero _ _ h₃ h
  rw [storeWord_out _ _ _ (by omega)]
  by_cases h₂ : 64 ≤ k
  · exact zero _ _ h₂ (by omega)
  rw [storeWord_out _ _ _ (by omega)]
  by_cases h₁ : 32 ≤ k
  · exact zero _ _ h₁ (by omega)
  rw [storeWord_out _ _ _ (by omega)]
  exact zero _ _ (by omega) (by omega)

private def result (m : Nat → Nat) (bs : List Nat) :=
  copyBytes bs 0 (min 128 bs.length) (clear m)

private theorem result_word (m : Nat → Nat) (bs : List Nat) (i : Nat) (hi : i < 4) :
    loadWord (result m bs) (32*i) = lane bs i := by
  rw [lane_eq]
  unfold loadWord
  apply congrArg (fun xs => beNat xs 0)
  apply bytesAt_congr
  intro k hk
  simp only [result,copyBytes,Nat.sub_zero]
  by_cases h : 32*i+k < bs.length
  · rw [ite_eq_left (by constructor <;> omega),Nat.mod_mod]
  rw [ite_eq_right (by omega),clear_in _ _ (by omega),getD_of_ge _ (by omega)]

private theorem untouched {g cd e mem ws} (h : Holding g cd e ws mem) (bs : List Nat) :
    Holding g cd e (Rom.lost 0 128 :: ws) (result mem bs) := by
  have same (k : Nat) (hk : 128 ≤ k) : result mem bs k = mem k := by
    simp only [result,copyBytes]
    rw [ite_eq_right (by omega),clear_out _ _ hk]
  intro asm given
  obtain ⟨word,byte⟩ := h asm given
  constructor
  · intro k t ht
    change (if k + 32 ≤ 0 ∨ 128 ≤ k then wordTag asm ws k else none) = some t at ht
    split at ht <;> try contradiction
    rw [loadWord_congr (g := mem) (fun i _ => same _ (by omega))]
    exact word k t ht
  · intro k t i ht
    change (if 0 ≤ k ∧ k < 128 then none else byteTag asm ws k) = some (t,i) at ht
    split at ht <;> try contradiction
    rename_i no
    rw [same k (Nat.le_of_not_gt (fun h => no ⟨Nat.zero_le _,h⟩))]
    exact byte k t i ht

private def retain (w : Witness) (js : List Nat) (ws : List Seg) :=
  remember (fun t => js.all fun j => live (w.atN j) t) ws

private theorem retain_ok {w : Witness} {cd e mem ws} {js : List Nat} {ts : List Tag}
    (fr : ∀ j ∈ js, fresh w.low j (w.atN j) ts = true)
    (h : Holding w.low cd e ws mem) (xs : List Nat) :
    Holding w.low cd (assign e js xs) (retain w js ws) mem := by
  refine remember_ok (fun t x ht hx => ?_) h
  have one (j) (hj : j ∈ js) : fresh w.low j (w.atN j) [t] = true := by
    have f := fr j hj
    simp only [fresh,Bool.and_eq_true] at f
    exact Bool.and_eq_true_iff.mpr ⟨f.1,by simpa using List.all_eq_true.mp ht j hj⟩
  exact (rebinds (ts := [t]) (st := [x]) js xs (fun j hj => ⟨_,one j hj⟩) ⟨hx,trivial⟩).1

def checkProbeAt (g : Nodes) (w : Witness) (code : List Nat) (s : CState)
    (p : Precompile) (len : Nat) (xs : List Nat) (j : Nat) (js : List Nat) : Option CState :=
  let ts := Tag.is (w.atN j) :: s.tags
  if ((probeCode p len).all fun (k,i,n) => decide (opcode code (s.pc+k) = some (ofStock i,s.pc+n))) = true ∧
      len ≤ 32 * xs.length ∧ allBelowB g.length xs = true ∧
      checkOuts P (bare w.low) s.mem 128 (xs.map w.atN) = true ∧
      (bare w.low).node (w.atN j) = some (.wvar j) ∧ fresh w.low j (w.atN j) s.tags = true ∧
      js.length ≤ 4 ∧ js.Nodup ∧ (js.all fun x => decide ((bare w.low).node (w.atN x) = some (.wvar x)) &&
        fresh w.low x (w.atN x) ts) = true then
    some ⟨s.pc+29,ts,atWords 0 (js.map w.atN) ++ Rom.lost 0 128 :: retain w js (remember (live (w.atN j)) s.mem)⟩
  else none

def checkProbe (g : Nodes) (w : Witness) (code : List Nat) (s : CState)
    (p : Precompile) (len : Nat) (xs : List Nat) (j : Nat) (js : List Nat) : Option CState :=
  checkProbeAt g w code (stageInputs code xs.length s) p len xs j js

theorem probe_okAt {z g w code cd p len} {ex : Extra} {s xs j js t} {k : List Nat → Tail} (v : Valid g w)
    (h : checkProbeAt g w code s p len xs j js = some t)
    (next : ∀ d, Resume w.low code cd {ex with ret := d} t (Reach (j::js) z) (k d)) :
    Resume w.low code cd ex s z fun e own =>
      closedRun cd (.probe p len) (xs.map (value g cd e)) fun d a =>
        k d (assign (bindWord e j a) js (pick (lane d) js.length 0)) own := by
  intro e own m hz he hm
  letI : Modulus P := ⟨by decide, by decide⟩
  have addr : Precompile.ofAddr p.callAddress = some p := by cases p <;> rfl
  have small := Nat.not_le_of_lt (PureCall.precompile_addr_lt addr)
  simp only [checkProbeAt,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨steps,le,lt,outs,node,fr,size,nd,named⟩ := ok
  simp only [probeCode,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at steps
  obtain ⟨d0,d1,d2,d3,d4,d6,d7,d8,d10,d11,d12,d14,d15,d17,d18,d21,d23,d26,d27,d28⟩ := steps
  rw [Nat.add_zero] at d0
  have mem := checkOuts_sound v.low hm.2.2 _ _ outs
  rw [List.length_map,refs v cd e he xs lt] at mem
  obtain ⟨pc,st,μ⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  let input := (wordsBytes (xs.map (value g cd e))).take len
  have read : bytesAt (clear μ) 128 len = input := by
    unfold input
    rw [← mem,← bytesAt_words,bytesAt_take _ _ le]
    exact bytesAt_congr _ _ _ fun i _ => by rw [clear_out _ _ (by omega)]
  have norm : input.map (· % 256) = input := by
    rw [← read]
    simpa using List.map_congr_left (l := bytesAt (clear μ) 128 len) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesAt_lt _ _ _ b hb))
  have call : cd.chain.precompile p (bytesAt (clear μ) 128 len) = precompileBytes cd.toCall p input := by
    rw [read,precompileBytes,norm]
  have go (bs : List Nat) (a : Nat) (ha : a < W) : From cd (ex.full code)
      (frame ⟨s.pc+29,a::st,result μ bs⟩ own bs)
      (k bs (assign (bindWord e j a) js (pick (lane bs) js.length 0)) own) := by
    have name {x} (hx : x ∈ js) : (bare w.low).node (w.atN x) = some (.wvar x) ∧
        fresh w.low x (w.atN x) (.is (w.atN j) :: s.tags) = true := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp named x hx
    have stack := bound v ha node fr hm.2.1
    have low : Bounded (assign (bindWord e j a) js (pick (lane bs) js.length 0)) :=
      assign_lt _ _ (bounded he ha) fun x hx => by
        obtain ⟨i,rfl⟩ := pick_mem hx
        exact Nat.mod_lt _ (by decide)
    refine next bs _ own ⟨s.pc+29,a::st,result μ bs⟩ (reach_step _ ⟨_,reach_bind hz j a,same_assign _ js _⟩) low
      ⟨rfl,rebinds js _ (fun x hx => ⟨_,(name hx).2⟩) stack,heldOver
        (untouched (retain_ok (fun x hx => (name hx).2) (rebind_mem fr a hm.2.2) _) bs) _ _ fun i q hq => ?_⟩
    rw [List.getElem?_map] at hq
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hq
    have small : i < js.length := (List.getElem?_eq_some_iff.mp hx).1
    rw [Nat.zero_add,result_word _ _ _ (by omega)]
    have val := assigned (bindWord e j a) js _ nd (pick_size _ _ _).symm (x,lane bs i)
      (zipped hx (by rw [picked _ _ _ _ small,Nat.zero_add]))
    rw [show value w.low cd _ (w.atN x) = _ from
      Kernel.den_wvar _ _ _ _ _ (ctx_node v.low (name (List.mem_of_getElem? hx)).1)]
    exact val.symm
  let m1 := storeWord μ 0 0
  let m2 := storeWord m1 32 0
  let m3 := storeWord m2 64 0
  refine onward (m' := frame ⟨s.pc+1,0::st,μ⟩ own ex.ret) (step_next (ex.fetch d0) rfl) <|
    onward (m' := frame ⟨s.pc+2,0::0::st,μ⟩ own ex.ret) (step_next (ex.fetch d1) rfl) <|
    onward (m' := frame ⟨s.pc+3,st,m1⟩ own ex.ret) (step_next (ex.fetch d2) rfl) <|
    onward (m' := frame ⟨s.pc+4,0::st,m1⟩ own ex.ret) (step_next (ex.fetch d3) rfl) <|
    onward (m' := frame ⟨s.pc+6,32::0::st,m1⟩ own ex.ret) (step_next (ex.fetch d4) rfl) <|
    onward (m' := frame ⟨s.pc+7,st,m2⟩ own ex.ret) (step_next (ex.fetch d6) rfl) <|
    onward (m' := frame ⟨s.pc+8,0::st,m2⟩ own ex.ret) (step_next (ex.fetch d7) rfl) <|
    onward (m' := frame ⟨s.pc+10,64::0::st,m2⟩ own ex.ret) (step_next (ex.fetch d8) rfl) <|
    onward (m' := frame ⟨s.pc+11,st,m3⟩ own ex.ret) (step_next (ex.fetch d10) rfl) <|
    onward (m' := frame ⟨s.pc+12,0::st,m3⟩ own ex.ret) (step_next (ex.fetch d11) rfl) <|
    onward (m' := frame ⟨s.pc+14,96::0::st,m3⟩ own ex.ret) (step_next (ex.fetch d12) rfl) <|
    onward (m' := frame ⟨s.pc+15,st,clear μ⟩ own ex.ret) (step_next (ex.fetch d14) rfl) <|
    onward (m' := frame ⟨s.pc+17,128::st,clear μ⟩ own ex.ret) (step_next (ex.fetch d15) rfl) <|
    onward (m' := frame ⟨s.pc+18,0::128::st,clear μ⟩ own ex.ret) (step_next (ex.fetch d17) rfl) <|
    onward (m' := frame ⟨s.pc+21,len::0::128::st,clear μ⟩ own ex.ret) (step_next (ex.fetch d18) rfl) <|
    onward (m' := frame ⟨s.pc+23,128::len::0::128::st,clear μ⟩ own ex.ret) (step_next (ex.fetch d21) rfl) <|
    onward (m' := frame ⟨s.pc+26,p.callAddress::128::len::0::128::st,clear μ⟩ own ex.ret) (step_next (ex.fetch d23) rfl) <|
    onward (m' := frame ⟨s.pc+27,0::p.callAddress::128::len::0::128::st,clear μ⟩ own ex.ret) (step_next (ex.fetch d26) rfl) <|
    onward (m' := frame ⟨s.pc+28,(W-1)::p.callAddress::128::len::0::128::st,clear μ⟩ own ex.ret) (step_next (ex.fetch d27) rfl) ?_
  simp only [closedRun]
  cases out : precompileBytes cd.toCall p input with
  | none =>
    rw [out] at call
    refine onward (m' := frame ⟨s.pc+29,0::st,clear μ⟩ own []) ?_ ?_
    · exact (step_precompile (ex.fetch d28) small addr).trans (by rw [call])
    · have empty : result μ [] = clear μ := by funext i; simp [result,copyBytes]
      simpa only [empty] using go [] 0 (by decide)
  | some bs =>
    rw [out] at call
    refine onward (m' := frame ⟨s.pc+29,1::st,result μ bs⟩ own bs) ?_ (go bs 1 (by decide))
    exact (step_precompile (ex.fetch d28) small addr).trans (by rw [call]; rfl)

theorem probe_ok {z g w code cd p len} {ex : Extra} {s xs j js t} {k : List Nat → Tail} (v : Valid g w)
    (h : checkProbe g w code s p len xs j js = some t)
    (next : ∀ d, Resume w.low code cd {ex with ret := d} t (Reach (j::js) z) (k d)) :
    Resume w.low code cd ex s z fun e own =>
      closedRun cd (.probe p len) (xs.map (value g cd e)) fun d a =>
        k d (assign (bindWord e j a) js (pick (lane d) js.length 0)) own :=
  stageInputs_ok xs.length (probe_okAt v h next)

/-- info: 'Tarn.Tx.DAG.probe_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms probe_ok

end Tarn.Tx.DAG
