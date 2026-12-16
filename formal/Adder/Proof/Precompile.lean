/- A single-word precompile result and its status. The input is staged
   above the output so neither depends on the initial scratch contents. -/
import Adder.Proof.Slice

namespace Adder.Kernel.PureCall
open Rom

theorem precompile_addr_lt {addr : Nat} {p : Precompile} (hp : Precompile.ofAddr addr = some p) :
    addr < 2^160 := by
  unfold Precompile.ofAddr at hp
  split at hp <;> first | decide | contradiction

theorem padded (mem : Nat → Nat) (d : Nat) (out : List Nat) :
    loadWord (copyBytes out d (min 32 out.length) (storeWord mem d 0)) d =
      beNat ((out.take 32).map (· % 256) ++ List.replicate (32 - out.length) 0) 0 := by
  let m := copyBytes out d (min 32 out.length) (storeWord mem d 0)
  let k := min 32 out.length
  have head : bytesAt m d k = (out.take 32).map (· % 256) := by
    have f := bytesAt_list (fun i => out.getD (i-d) 0) (out.take 32) d (fun i hi => by
      rw [List.length_take] at hi
      rw [Nat.add_sub_cancel_left,getD_of_lt out (by omega),getD_of_lt (out.take 32) (by simp; omega),
          List.getElem_take])
    rw [List.length_take] at f
    rw [← f]
    apply bytesAt_congr
    intro i hi
    unfold k at hi
    simp only [m,copyBytes,Nat.min_eq_left (Nat.min_le_right 32 out.length),
      ite_eq_left (And.intro (Nat.le_add_right d i) (Nat.add_lt_add_left hi d)),Nat.mod_mod]
  have tail : bytesAt m (d+k) (32-out.length) = List.replicate (32-out.length) 0 := by
    have zero : bytesOf 32 0 = List.replicate 32 0 := by decide
    have h : ∀ n o, bytesAt (fun _ => 0) o n = List.replicate n 0 := by
      intro n
      induction n with
      | zero => intro o; rfl
      | succ n ih => intro o; rw [bytesAt, ih, List.replicate_succ]
    rw [← h _ 0]
    apply bytesAt_congr
    intro i hi
    unfold k
    simp only [m,copyBytes,ite_eq_right (by omega : ¬(d ≤ d+min 32 out.length+i ∧
      d+min 32 out.length+i < d+min (min 32 out.length) out.length))]
    rw [storeWord_in _ _ _ (by omega) (by omega),zero]
    rw [getD_of_lt _ (by rw [List.length_replicate]; omega),List.getElem_replicate]
  change beNat (bytesAt m d 32) 0 = _
  rw [show bytesAt m d 32 = _ from (congrArg (bytesAt m d)
    (show 32 = k+(32-out.length) by unfold k; omega)).trans (bytesAt_add ..), head, tail]

def finish (addr : Nat) : List Instr :=
  [.push 0,.dup 2,.mstore,.swap 1,.push 32,.dup 3,.swap 1,.swap 2,.dup 2,.push 32,.add,
   .push addr,.push 0,.not,.staticcall,.swap 1,.mload,.swap 1]

def Same (d top : Nat) (a b : Nat → Nat) := ∀ i, i < d ∨ top ≤ i → b i = a i

theorem finish_block (cd : Call) (code : List Nat) (p : Precompile) (addr d n : Nat)
    (s : List Nat) (mem : Nat → Nat) (input : List Nat)
    (hp : Precompile.ofAddr addr = some p) (hd : d+32 < W)
    (hi : bytesAt mem (d+32) n = input) :
    ∃ m, Same d (d+32) mem m ∧ projectCall false (precompileWord cd p input) < W ∧
    Block cd code (finish addr) (d::n::s) mem
      (projectCall true (precompileWord cd p input)::projectCall false (precompileWord cd p input)::s) m := by
  let z := storeWord mem d 0
  have read : bytesAt z (d+32) n = input := by
    rw [← hi]
    exact bytesAt_congr _ _ _ fun i _ => by rw [show z (d+32+i) = mem (d+32+i) from storeWord_out _ _ _ (by omega)]
  have norm : input.map (· % 256) = input := by
    rw [← hi]
    simpa using List.map_congr_left (l := bytesAt mem (d+32) n) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesAt_lt _ _ _ b hb))
  have call : cd.chain.precompile p (bytesAt z (d+32) n) = precompileBytes cd p input := by
    rw [read,precompileBytes,norm]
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
  exact .cons (t := 0::d::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::0::d::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::n::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := n::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := 32::n::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := d::32::n::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := 32::d::n::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := d::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := 32::d::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := (d+32)::n::d::32::d::s) (n := z)
      (fun _ _ => by simp only [execI,Nat.add_comm 32 d,Nat.mod_eq_of_lt hd]) <|
    .cons (t := addr::(d+32)::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := 0::addr::(d+32)::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := (W-1)::addr::(d+32)::n::d::32::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := ok::d::s) (n := m) (fun _ _ => by
      simp only [execI,ne_eq,not_true_eq_false,ite_false,
        ite_eq_right (Nat.not_le.mpr (precompile_addr_lt hp)),hp,call,ok,m,out,precompileWord]
      cases precompileBytes cd p input <;> rfl) <|
    .cons (t := d::ok::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := loadWord m d::ok::s) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil

def stores (k : Nat) : Nat → List Instr
  | 0 => []
  | n+1 => [.swap 1,.dup 2,.push k,.add,.mstore] ++ stores (k+32) n

theorem stores_block (cd : Call) (code : List Nat) (d : Nat) (s : List Nat) :
    ∀ (xs : List Nat) (k : Nat) (mem : Nat → Nat), d+k+32*xs.length < W →
      ∃ m, Same (d+k) (d+k+32*xs.length) mem m ∧ bytesAt m (d+k) (32*xs.length) = xs.flatMap wordBytes ∧
      Block cd code (stores k xs.length) (d :: (xs ++ s)) mem (d::s) m
  | [], _, mem, _ => ⟨mem, fun _ _ => rfl, rfl, .nil⟩
  | x::xs, k, mem, h => by
    simp only [List.length_cons] at h ⊢
    let a := storeWord mem (d+k) x
    obtain ⟨m,same,read,tail⟩ := stores_block cd code d s xs (k+32) a (by omega)
    refine ⟨m, ?_, ?_, ?_⟩
    · intro i hi
      rw [same i (by omega)]
      exact storeWord_out _ _ _ (by omega)
    · have front := bytesAt_list m (bytesOf 32 x) (d+k) (fun i hi => by
        rw [bytesOf_length] at hi
        rw [same _ (.inl (by omega))]
        simp only [a,storeWord_in _ _ _ (by omega : d+k ≤ d+k+i) (by omega : d+k+i < d+k+32),
          Nat.add_sub_cancel_left])
      have norm : (bytesOf 32 x).map (· % 256) = bytesOf 32 x := by
        simpa using List.map_congr_left (l := bytesOf 32 x) (f := (· % 256)) (g := id)
          (fun b hb => Nat.mod_eq_of_lt (bytesOf_lt 32 x b hb))
      rw [bytesOf_length,norm,← wordBytes_eq] at front
      rw [show 32*(xs.length+1) = 32+32*xs.length by omega,bytesAt_add,front,Nat.add_assoc d k 32,read,List.flatMap_cons]
    · let t := xs ++ s
      exact .cons (t := x::d::t) (n := mem) (fun _ _ => rfl) <|
        .cons (t := d::x::d::t) (n := mem) (fun _ _ => rfl) <|
        .cons (t := k::d::x::d::t) (n := mem) (fun _ _ => rfl) <|
        .cons (t := (d+k)::x::d::t) (n := mem)
          (fun _ _ => by simp only [execI,Nat.add_comm k d,Nat.mod_eq_of_lt (by omega : d+k < W)]) <|
        .cons (fun _ _ => rfl) tail

def prepare (data : Bool) (count : Nat) : List Instr :=
  if data then [.swap 1,.dup 3,.swap 1,.dup 3,.push 32,.add,.cdcopy]
  else stores 32 count ++ [.push (32*count),.swap 1]

theorem prepare_block (cd : Call) (code : List Nat) (d : Nat) (s xs : List Nat)
    (data : Bool) (mem : Nat → Nat) (hd : d+32+32*xs.length < W)
    (hx : data = true → xs.length = 2) (hw : ∀ x ∈ xs, x < W) :
    ∃ m n, Same d (if data then 2*W else d+32+32*xs.length) mem m ∧ bytesAt m (d+32) n = callInput cd data xs ∧
      Block cd code (prepare data xs.length) (d :: (xs ++ s)) mem (d::n::s) m := by
  cases data with
  | false =>
    obtain ⟨m,same,read,b⟩ := stores_block cd code d s xs 32 mem hd
    refine ⟨m,32*xs.length,fun i hi => same i (by simp at hi; omega),read,b.append ?_⟩
    exact .cons (t := (32*xs.length)::d::s) (n := m) (fun _ _ => rfl) <|
      .cons (fun _ _ => rfl) .nil
  | true =>
    specialize hx rfl
    match xs with
    | [o,n] =>
      let m := copyData cd.data o (d+32) n mem
      have hn := hw n (by simp)
      refine ⟨m,n,fun i hi => ite_eq_right (by simp at hi; omega), Slice.copied .., ?_⟩
      exact .cons (t := o::d::n::s) (n := mem) (fun _ _ => rfl) <|
        .cons (t := n::o::d::n::s) (n := mem) (fun _ _ => rfl) <|
        .cons (t := o::n::d::n::s) (n := mem) (fun _ _ => rfl) <|
        .cons (t := d::o::n::d::n::s) (n := mem) (fun _ _ => rfl) <|
        .cons (t := 32::d::o::n::d::n::s) (n := mem) (fun _ _ => rfl) <|
        .cons (t := (d+32)::o::n::d::n::s) (n := mem)
          (fun _ _ => by simp only [execI,Nat.add_comm 32 d,Nat.mod_eq_of_lt (by omega : d+32 < W)]) <|
        .cons (fun _ _ => rfl) .nil
    | [] | [_] | _::_::_::_ => simp at hx

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

theorem below {k : Nat} {data : Bool} {xs : List Nat} (h : allBelow k xs) :
    partsBelow k (callParts data xs) := by
  have words : ∀ ys, allBelow k ys → partsBelow k (ys.map fun x => Part.word x 0 32) := by
    intro ys
    induction ys with
    | nil => exact fun _ => trivial
    | cons x ys ih => exact fun a => ⟨a.1, ih a.2⟩
  cases data
  · exact words xs h
  · match xs with
    | [_,_] => exact ⟨⟨h.1,h.2.1⟩,trivial⟩
    | [] | [_] | _::_::_::_ => exact words _ h

theorem projection (hc : CtxOk g c) {r p status data xs}
    (h : c.node r = some (.pre p status (callParts data xs))) (hb : allBelowB r xs = true) :
    den μ cd L env g r =
      projectCall status (precompileWord cd p (callInput cd data (xs.map (den μ cd L env g)))) := by
  rw [den_eq μ cd L env g r _ (ctx_node hc h) (below (data := data) (allBelowB_sound _ hb))]
  simp only [evalNode,input_parts]
  rfl

/-- When another allocation can follow, save the scratch pointer and
    clear the temporary words using CODECOPY from beyond the code. -/
def save (clear : Bool) : List Instr := if clear then [.swap 1,.dup 2] else []

def wipe (n : Nat) : List Instr :=
  [.push (32+32*n),.push 0,.not,.dup 5,.codecopy,.swap 2,.pop,.swap 1]

def program (addr : Nat) (data clear : Bool) (n : Nat) :=
  prepare data n ++ (save clear ++ (finish addr ++ if clear then wipe n else []))

theorem wipe_block (cd : Call) (code : List Nat) (ok v d n : Nat) (s : List Nat)
    (m mem : Nat → Nat) (hc : code.length < W) (hz : ∀ i, d ≤ i → mem i = 0)
    (hs : Same d (d+32+32*n) mem m) :
    Block cd code (wipe n) (ok::v::d::s) m (ok::v::s) mem := by
  let len := 32+32*n
  have eq : copyCode code (W-1) d len m = mem := by
    funext i
    simp only [copyCode]
    refine Decidable.byCases (p := d ≤ i ∧ i < d + len) (fun h => ?_) (fun h => ?_)
    · rw [ite_eq_left h, getD_of_ge _ (by omega),hz i h.1]
    · rw [ite_eq_right h]
      apply hs i
      cases Nat.lt_or_ge i d with
      | inl a => exact .inl a
      | inr a =>
        right
        rw [Nat.add_assoc]
        exact Nat.le_of_not_lt (fun lt => h ⟨a,lt⟩)
  exact .cons (t := len::ok::v::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := 0::len::ok::v::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (W-1)::len::ok::v::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := d::(W-1)::len::ok::v::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := ok::v::d::s) (n := mem) (fun _ _ => by simp only [execI,eq]) <|
    .cons (t := d::v::ok::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := v::ok::s) (n := mem) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil

def clearable (lo : Nat) (w : Seg) : Bool :=
  match w.place with
  | .gone o => decide (o + w.len ≤ lo)
  | _ => true

theorem untouched {ws mem b d j lo} (hr : RegsOk μ cd L env g ws mem)
    (ht : TagOk μ cd L env g b d) (hd : Slice.scratch (Slice.reserve::ws) b j lo = true)
    (hc : ws.all (clearable lo) = true) :
    d + 512 < W ∧ ∀ i, d ≤ i → mem i = 0 := by
  have ext : RegsOk μ cd L env g (Slice.reserve::ws) mem :=
    regsOk_grew ⟨[Slice.reserve],rfl,by simp [Slice.reserve,Seg.plain],fun _ _ => rfl⟩ hr
  obtain ⟨hle,room,ha⟩ := Slice.location ext ht hd
  refine ⟨room, hr.fresh d ?_⟩
  simp only [Slice.scratch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
  intro w hw k hk
  have h := hd.1.2 w (List.mem_cons_of_mem _ hw)
  have h' := List.all_eq_true.mp hc w hw
  have := hd.1.1.1
  cases e : w.place with
  | region i l =>
    have := ha i l ⟨w,List.mem_cons_of_mem _ hw,e⟩
    simp only [Seg.covers,e] at hk
    omega
  | _ => simp [Slice.before,clearable,Seg.covers,e] at h h' hk <;> omega

def ok (μ : Nat) (c : Ctx) (j lo flag val addr : Nat) (data clear : Bool) (xs : List Nat)
    (s u : CState) : Bool :=
  match Precompile.ofAddr addr, s.tags with
  | some p, b::ts => decide (
      c.node flag = some (.pre p true (callParts data xs)) ∧
      c.node val = some (.pre p false (callParts data xs)) ∧
      allBelowB flag xs = true ∧ allBelowB val xs = true ∧
      (data = true → xs.length = 2) ∧ xs.length ≤ 14 ∧
      Slice.scratch (if clear then Slice.reserve::s.mem else s.mem) b j lo = true ∧
      (clear = true → data = false ∧ c.code.length < W ∧ s.mem.all (clearable lo) = true) ∧ exactAll μ c ts xs = true ∧
      trace c (program addr data clear xs.length) s.pc = some u.pc ∧
      u.tags = .is flag :: .is val :: drop xs.length ts ∧ u.mem = s.mem)
  | _, _ => false

theorem call_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo flag val addr data clear xs s u} (h : ok μ c j lo flag val addr data clear xs s u = true)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,st,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  unfold ok at h
  split at h
  · rename_i p b ts ep et
    rw [et] at hs
    obtain ⟨d,t,rfl,ht,hs⟩ := rel_cons hs
    obtain ⟨hf,hv,bf,bv,hx,hl,hd,hclear,he,tr,ut,um⟩ := of_decide_eq_true h
    obtain ⟨rest,rfl,small,tail⟩ := exactAll_sound hc _ _ _ he hs
    have room : d+512 < W := by
      cases clear
      · exact (Slice.location hr ht hd).2.1
      · exact (untouched hr ht hd (hclear rfl).2.2).1
    let vs := xs.map (den μ cd L env g)
    obtain ⟨a,n,sa,read,put⟩ := prepare_block cd c.code d rest vs data mem
      (by simp only [vs,List.length_map]; omega) (by simpa [vs] using hx) small
    let input := callInput cd data vs
    let bit := projectCall true (precompileWord cd p input)
    let val' := projectCall false (precompileWord cd p input)
    have len : vs.length = xs.length := List.length_map _
    rw [len] at put
    obtain ⟨m,hm',hr',bound,run⟩ : ∃ m, MemOk μ cd L env g s.mem m ∧
        RegsOk μ cd L env g s.mem m ∧ val' < W ∧
        Block cd c.code (program addr data clear xs.length) (d::(vs ++ rest)) mem (bit::val'::rest) m := by
      cases clear
      · obtain ⟨m,sm,bound,run⟩ := finish_block cd c.code p addr d n rest a _ ep (by omega) read
        obtain ⟨hm',hr'⟩ := Slice.memory hr hw ht hd (m := m) (fun i hi =>
          (sm i (by omega)).trans (sa i (by split <;> omega)))
        refine ⟨m,hm',hr',bound,?_⟩
        simpa only [program,save,Bool.false_eq_true,ite_false,List.nil_append,List.append_nil] using
          (show Block cd c.code (prepare data xs.length ++ finish addr) _ _ _ _ from put.append run)
      · obtain ⟨rfl,code,can⟩ := hclear rfl
        have hz := (untouched hr ht hd can).2
        obtain ⟨m,sm,bound,run⟩ := finish_block cd c.code p addr d n (d::rest) a _ ep (by omega) read
        have saved : Block cd c.code (save true) (d::n::rest) a (d::n::d::rest) a :=
          .cons (t := n::d::rest) (n := a) (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil)
        have wipe' := wipe_block cd c.code bit val' d xs.length rest m mem code hz
          (fun i hi => (sm i (by omega)).trans (sa i (by simp only [Bool.false_eq_true,ite_false,len]; exact hi)))
        exact ⟨mem,hw,hr,bound,put.append (saved.append (run.append wipe'))⟩
    apply run.back hc hq tr
    apply k
    have bit : projectCall true (precompileWord cd p (callInput cd data vs)) < W := by
      cases precompileWord cd p (callInput cd data vs) <;> first | exact (by decide : 1 < W) | exact (by decide : 0 < W)
    rw [AState,StateOk,ut,um]
    exact ⟨⟨rfl,⟨⟨(projection hc hf bf).symm,bit⟩,⟨(projection hc hv bv).symm,bound⟩,tail⟩,hm'⟩,hr'⟩
  · cases h

end Adder.Kernel.PureCall
