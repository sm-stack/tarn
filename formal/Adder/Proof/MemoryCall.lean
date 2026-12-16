import Adder.Proof.Precompile

namespace Adder.Kernel.PureCall
open Rom

def direct (addr : Nat) : List Instr :=
  [.push 0,.dup 2,.mstore,.push 32,.dup 2,.swap 4,.swap 1,.swap 3,
   .push addr,.push 0,.not,.staticcall,.swap 1,.mload,.swap 1]

theorem direct_block (cd : Call) (code : List Nat) (p : Precompile) (addr d o n : Nat)
    (s : List Nat) (mem : Nat → Nat) (input : List Nat)
    (hp : Precompile.ofAddr addr = some p)
    (hi : bytesAt (storeWord mem d 0) o n = input) :
    ∃ m, Same d (d+32) mem m ∧ projectCall false (precompileWord cd p input) < W ∧
    Block cd code (direct addr) (d::o::n::s) mem
      (projectCall true (precompileWord cd p input)::projectCall false (precompileWord cd p input)::s) m := by
  let z := storeWord mem d 0
  have norm : input.map (· % 256) = input := by
    rw [← hi]
    simpa using List.map_congr_left (l := bytesAt (storeWord mem d 0) o n) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesAt_lt _ _ _ b hb))
  have call : cd.chain.precompile p (bytesAt z o n) = precompileBytes cd p input := by
    rw [hi,precompileBytes,norm]
  let out := precompileBytes cd p input
  let m := match out with
    | some bs => copyBytes bs d (min 32 bs.length) z
    | none => z
  have value : loadWord m d = projectCall false (precompileWord cd p input) := by
    change loadWord m d = projectCall false (out.map _)
    unfold m
    cases out with
    | none => exact loadWord_store_same mem d 0
    | some bs => exact padded mem d bs
  refine ⟨m, ?_, value ▸ loadWord_lt m d, ?_⟩
  · intro i hi'
    have hz : z i = mem i := storeWord_out _ _ _ (by omega)
    unfold m
    cases out with
    | none => exact hz
    | some bs => simp only [copyBytes,ite_eq_right (by omega : ¬(d ≤ i ∧ i < d + min (min 32 bs.length) bs.length)),hz]
  rw [← value]
  let ok := projectCall true (precompileWord cd p input)
  exact .cons (t := 0::d::o::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::0::d::o::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::o::n::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := 32::d::o::n::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := d::32::d::o::n::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := n::32::d::o::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := 32::n::d::o::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := o::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := addr::o::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := 0::addr::o::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := (W-1)::addr::o::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := ok::d::s) (n := m) (fun _ _ => by
      simp only [execI,ne_eq,not_true_eq_false,ite_false,
        ite_eq_right (Nat.not_le.mpr (precompile_addr_lt hp)),hp,call,ok,m,out,precompileWord]
      cases precompileBytes cd p input <;> rfl) <|
    .cons (t := d::ok::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := loadWord m d::ok::s) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

def memOk (c : Ctx) (j lo flag val addr : Nat) (s u : CState) : Bool :=
  match Precompile.ofAddr addr, s.tags, c.node flag with
  | some p, b::tb::.size sz::ts, some (.pre q true [.arr a st cnt 32] 0) =>
    match baseOf s.mem tb with
    | some i =>
      match regionAt i s.mem 0 with
      | some (_, .arr arr) => decide (
          p = q ∧ arr = a ∧ c.node val = some (.pre p false [.arr a st cnt 32]) ∧
          a < flag ∧ st < flag ∧ cnt < flag ∧ a < val ∧ st < val ∧ cnt < val ∧
          sameLen c sz a = true ∧ isNum c st 0 = true ∧ lenNode c cnt a = true ∧
          Slice.scratch s.mem b j lo = true ∧ trace c (direct addr) s.pc = some u.pc ∧
          u.tags = .is flag :: .is val :: ts ∧ u.mem = s.mem)
      | _ => false
    | none => false
  | _, _, _ => false

theorem mem_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo flag val addr s u} (h : memOk c j lo flag val addr s u = true)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,stack,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  unfold memOk at h
  split at h <;> try cases h
  rename_i p b tb sz ts q a st cnt ep et hf
  split at h <;> try cases h
  rename_i i base
  split at h <;> try cases h
  rename_i cap arr reg
  obtain ⟨rfl,rfl,hv,a1,s1,n1,a2,s2,n2,hsl,hst,hcnt,hd,tr,ut,um⟩ := of_decide_eq_true h
  rw [et] at hs
  obtain ⟨d,t,rfl,ht,hs⟩ := rel_cons hs
  obtain ⟨o,n,rest,rfl,ho,hl,tail⟩ := rel_cons2 hs
  have room := (Slice.location hr ht hd).2.1
  let z := storeWord mem d 0
  have rz := (Slice.memory hr hw ht hd (m := z) (fun i hi => storeWord_out _ _ _ (by omega))).2
  have hb := baseOf_sound hr ho base
  obtain ⟨w0, hw0, hw0p, _⟩ := regionAt_mem _ _ 0 _ _ reg
  have fits := (rz.fit w0 _ _ hw0 hw0p).fitsW
  obtain ⟨hcap, hent⟩ := rz.holds _ _ _ reg _ rfl
  have hlen := sameLen_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hsl
  have hn : n = 32 * (aden μ cd L env g sz).length % W := hl
  rw [← hcap] at fits
  have hW32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits
  have read := readWords_eq z (aden μ cd L env g _) (env.base i) (fun j hj => hent j (by omega))
  have proj : ∀ r status, c.node r = some (.pre p status [.arr arr st cnt 32]) →
      arr < r → st < r → cnt < r →
      den μ cd L env g r = projectCall status (precompileWord cd p (bytesAt z o n)) := by
    intro r status node ha hs' hn'
    rw [den_eq μ cd L env g r _ (ctx_node hc node) ⟨⟨ha,hs',hn'⟩,trivial⟩]
    simp only [evalNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,partBytes]
    change projectCall status (precompileWord cd p ((((aden μ cd L env g arr).drop
      (den μ cd L env g st)).take (den μ cd L env g cnt)).flatMap wordBytes)) = _
    rw [isNum_sound hc hst,lenNode_sound hc (by omega) hcnt,List.drop_zero,List.take_length,
      flatMap_wordBytes,hb,hn,hlen,Nat.mod_eq_of_lt hW32,bytesAt_words,read]
  obtain ⟨m,sm,bound,run⟩ := direct_block cd c.code p addr d o n rest mem _ ep rfl
  obtain ⟨hm',hr'⟩ := Slice.memory hr hw ht hd (m := m) (fun i hi => sm i (by omega))
  apply run.back hc hq tr
  apply k
  have bit : projectCall true (precompileWord cd p (bytesAt z o n)) < W := by
    cases precompileWord cd p (bytesAt z o n) <;> first | exact (by decide : 1 < W) | exact (by decide : 0 < W)
  rw [AState,StateOk,ut,um]
  exact ⟨⟨rfl,⟨⟨(proj _ _ hf a1 s1 n1).symm,bit⟩,⟨(proj _ _ hv a2 s2 n2).symm,bound⟩,tail⟩,hm'⟩,hr'⟩

end Adder.Kernel.PureCall
