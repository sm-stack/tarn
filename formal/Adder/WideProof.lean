import Adder.RefineArr
import Adder.WideBlock

namespace Adder.Kernel.PureCall
open Rom

def stage : List Instr :=
  [.dup 3,.dup 3,.dup 3,.push 256,.add,.cdcopy,.swap 1,.pop,.dup 1,.push 256,.add,.swap 1]

theorem staged (cd : Call) (code : List Nat) (d o n : Nat) (s : List Nat) (m : Nat → Nat)
    (hd : d+256 < W) : Block cd code stage (d::o::n::s) m (d::(d+256)::n::s)
      (copyData cd.data o (d+256) n m) := by
  let a := copyData cd.data o (d+256) n m
  exact .cons (t := n::d::o::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := o::n::d::o::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := d::o::n::d::o::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := 256::d::o::n::d::o::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (d+256)::o::n::d::o::n::s) (n := m) (fun _ _ => by
      simp only [execI,Nat.add_comm 256 d,Nat.mod_eq_of_lt hd]) <|
    .cons (t := d::o::n::s) (n := a) (fun _ _ => rfl) <|
    .cons (t := o::d::n::s) (n := a) (fun _ _ => rfl) <|
    .cons (t := d::n::s) (n := a) (fun _ _ => rfl) <|
    .cons (t := d::d::n::s) (n := a) (fun _ _ => rfl) <|
    .cons (t := 256::d::d::n::s) (n := a) (fun _ _ => rfl) <|
    .cons (t := (d+256)::d::n::s) (n := a) (fun _ _ => by
      simp only [execI,Nat.add_comm 256 d,Nat.mod_eq_of_lt hd]) <|
    .cons (fun _ _ => rfl) .nil

def sourceOk (μ : Nat) (c : Ctx) (s : CState) (tb tl : Tag) : Part → Bool
  | .data x y => exactIs μ c tb x && exactIs μ c tl y
  | .arr a st cnt 32 =>
    match baseOf s.mem tb, tl with
    | some i, .size sz =>
      match regionAt i s.mem 0 with
      | some (_, .arr arr) => decide (arr = a ∧ sameLen c sz a = true ∧
          isNum c st 0 = true ∧ lenNode c cnt a = true)
      | _ => false
    | _, _ => false
  | _ => false

def inputStage : Part → List Instr
  | .data .. => stage
  | _ => []

abbrev Outputs := List (Nat × Nat)

def wideProgram (part : Part) (addr len : Nat) (outs : Outputs) :=
  inputStage part ++ wide addr len (outs.map Prod.snd)

def wideOk (μ : Nat) (c : Ctx) (j lo flag addr len : Nat) (outs : Outputs) (s u : CState) : Bool :=
  match Precompile.ofAddr addr, s.tags, c.node flag with
  | some p, b::tb::tl::ts, some (.pre q true [a] 0) =>
    decide (p = q ∧ c.code.length < W ∧ len ≤ 256 ∧
      sourceOk μ c s tb tl a = true ∧ Slice.scratch s.mem b j lo = true ∧
      (Node.pre p true [a]).readsB flag = true ∧
      outs.all (fun (r,k) => decide (32*k+32 ≤ len ∧ c.node r = some (.pre p false [a] (k+1)) ∧
        (Node.pre p false [a] (k+1)).readsB r = true)) = true ∧
      trace c (wideProgram a addr len outs) s.pc = some u.pc ∧
      u.tags = .is flag :: (outs.map (fun x => Tag.is x.1) ++ ts) ∧ u.mem = s.mem)
  | _, _, _ => false

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

set_option maxHeartbeats 1200000 in
theorem wide_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo flag addr len outs s u} (h : wideOk μ c j lo flag addr len outs s u = true)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,stack,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  unfold wideOk at h
  split at h <;> try cases h
  rename_i p b tb tl ts q a ep et hf
  obtain ⟨rfl,code,limit,src,hd,bf,checks,tr,ut,um⟩ := of_decide_eq_true h
  rw [et] at hs
  obtain ⟨d,t,rfl,ht,hs⟩ := rel_cons hs
  obtain ⟨o,n,rest,rfl,ho,hl,tail⟩ := rel_cons2 hs
  have room := (Slice.location hr ht hd).2.1
  let input := partBytes cd (evalFrom μ cd L env g [] []).1 (evalFrom μ cd L env g [] []).2 a
  obtain ⟨m',o',same,prep,read⟩ : ∃ m' o', Same d (2*W) mem m' ∧
      Block cd c.code (inputStage a) (d::o::n::rest) mem (d::o'::n::rest) m' ∧
      bytesAt (zeros c.code d len m') o' n = input := by
    unfold sourceOk at src
    split at src <;> try cases src
    · rename_i x y
      obtain ⟨xo,yn⟩ := Bool.and_eq_true_iff.mp src
      obtain ⟨rfl',_⟩ := exactIs_sound hc ho xo
      obtain ⟨rn,small⟩ := exactIs_sound hc hl yn
      let buf := copyData cd.data o (d+256) n mem
      refine ⟨buf,d+256,fun i hi => if_neg (by omega),staged _ _ _ _ _ _ _ (by omega),?_⟩
      rw [show bytesAt (zeros c.code d len buf) (d+256) n = bytesAt buf (d+256) n from
        bytesAt_congr _ _ _ (fun i _ => by rw [zeros_out _ _ _ _ _ (by omega)])]
      unfold buf
      rw [Slice.copied,rfl',rn]
      rfl
    · rename_i arr st cnt
      split at src <;> try cases src
      rename_i i sz base _
      split at src <;> try cases src
      rename_i cap arr' reg
      obtain ⟨rfl,hsl,hst,hcnt⟩ := of_decide_eq_true src
      refine ⟨mem,o,fun _ _ => rfl,.nil,?_⟩
      let z := zeros c.code d len mem
      have rz := (Slice.memory hr hw ht hd (m := z) (fun i hi => zeros_out _ _ _ _ _ (by omega))).2
      have hb := baseOf_sound hr ho base
      obtain ⟨w0, hw0, hw0p, _⟩ := regionAt_mem _ _ 0 _ _ reg
      have fits := (rz.fit w0 _ _ hw0 hw0p).fitsW
      obtain ⟨hcap, hent⟩ := rz.holds _ _ _ reg _ rfl
      have hlen := sameLen_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hsl
      have hn : n = 32 * (aden μ cd L env g sz).length % W := hl
      rw [← hcap] at fits
      have hW32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits
      have read := readWords_eq z (aden μ cd L env g _) (env.base i) (fun j hj => hent j (by omega))
      change bytesAt z o n = (((aden μ cd L env g arr').drop
        (den μ cd L env g st)).take (den μ cd L env g cnt)).flatMap wordBytes
      rw [isNum_sound hc hst,lenNode_sound hc (by omega) hcnt,List.drop_zero,List.take_length,
        flatMap_wordBytes,hb,hn,hlen,Nat.mod_eq_of_lt hW32,bytesAt_words,read]
  simp only [List.all_eq_true,decide_eq_true_eq] at checks
  have fit : ∀ i ∈ outs.map Prod.snd, 32*i+32 ≤ len := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (checks x hx).1
  obtain ⟨m,sm,run⟩ := wide_block cd c.code p addr d o' n len _ rest m' input ep code (by omega) limit fit read
  obtain ⟨hm',hr'⟩ := Slice.memory hr hw ht hd (m := m) (fun i hi =>
    (sm i (by omega)).trans (same i hi))
  apply (prep.append run).back hc hq tr
  apply k
  have proj : ∀ r status lane, c.node r = some (.pre p status [a] lane) →
      (Node.pre p status [a] lane).readsB r = true →
      den μ cd L env g r = projectCall status (preAt cd p input lane) := by
    intro r status lane node hb
    rw [den_eq μ cd L env g r _ (ctx_node hc node) (readsB_sound _ hb)]
    simp only [evalNode,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  rw [AState,StateOk,ut,um]
  refine ⟨⟨rfl,⟨⟨(proj _ _ _ hf bf).symm,pre_lt cd p true input⟩,?_⟩,hm'⟩,hr'⟩
  clear h tr ut fit prep run
  induction outs with
  | nil => exact tail
  | cons x xs ih =>
    have he := checks x (by simp)
    exact ⟨⟨(proj _ _ _ he.2.1 he.2.2).symm,preAt_lt ..⟩, ih (fun y hy => checks y (by simp [hy]))⟩

end Adder.Kernel.PureCall

/-- info: 'Adder.Kernel.PureCall.wide_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.PureCall.wide_to
