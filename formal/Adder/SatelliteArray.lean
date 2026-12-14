/- A cold, length-preserving transformation of one array. The child owns a
   fresh region. Only the result overwrites the caller's input region. -/
import Adder.Satellite
import Adder.WordCopy

namespace Adder.Kernel.Dense
open Rom
variable {μ : Nat} {cd : Call} {c : Ctx} {g : List Node}

theorem readAt (m : Nat → Nat) (base n i : Nat) (h : i < n) :
    loadWord m (base + 32*i) = nth (readWords m base n) i := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readWords,nth]
    | succ i =>
      rw [readWords,nth,← ih (base+32) i (by omega),show base+32+32*i=base+32*(i+1) by omega]

def count (cd : Call) := cd 32 % 2^32
def payload (cd : Call) := readWords cd.data 64 (count cd)
-- Use the same recurrence as the scratch allocator, so adjacency also
-- holds by reduction under nested function and loop environments.
def regionEnv (lo n : Nat) : Env :=
  { word := fun _ => 0, arr := fun _ => [], base := layBase lo (fun _ => n), cap := fun _ => n }

def mapped (μ : Nat) (bs : List Body) (f : Nat) (g : List Node) (y : Nat) (cd : Call) :=
  aden μ cd (loopsBelow μ cd bs f) (callEnv ⟨[],[payload cd]⟩) g y

def unpackArray (lo r e : Nat) : List Instr :=
  [.jumpdest,.push (2^32),.push 32,.cdload,.mod,.dup 1,.push 32,.mul,
   .dup 1,.push 64,.push lo,.cdcopy,.push lo,.add,.swap 1,.push lo,.push r,.push e]

def arrayView (lo a : Nat) : List Seg := [⟨.region 0 lo,0,.arr a,0⟩,Seg.word 0 (.lit 0),Slice.reserve]

set_option maxHeartbeats 1800000 in
theorem arrayFrame (hc : CtxOk g c) {bs f y lo a e pc j r}
    (hl : 32 ≤ lo ∧ lo < 2^32) (var : c.node a = some (.avar 0))
    (start : trace c (unpackArray lo r e) pc = some j)
    (jump : c.instr j = some (.jump,1)) (dest : c.dest e = true)
    (body : ∀ m, AState μ cd (loopsBelow μ cd bs f)
      (withRegs (regionEnv lo (count cd)) (callEnv ⟨[],[payload cd]⟩)) g
      ⟨e,[.lit r,.addr 0,.len a,.addr 1],arrayView lo a⟩ m →
      endpoint cd c.code (mapped μ bs f g y cd) m) :
    At cd c.code pc (.returns (mapped μ bs f g y cd)) := by
  let n := count cd
  let L := loopsBelow μ cd bs f
  let env := withRegs (regionEnv lo n) (callEnv ⟨[],[payload cd]⟩)
  let z := fun _ : Nat => 0
  let m := copyData cd.data 64 lo (32*n) z
  have hn : n < 2^32 := Nat.mod_lt _ (by decide)
  have big : 2^64 < W := by decide
  have fit : Fit env 0 lo := by
    refine ⟨hl.1,rfl,(fun _ => rfl),by decide,hn,?_⟩
    change lo + 32*n < 2^64 * (0+1)
    omega
  have hlen : (payload cd).length = n := (readProps cd.data n 64).1
  have val : aden μ cd L env g a = payload cd := aden_avar _ _ _ _ _ (ctx_node hc var)
  have read : readWords m lo n = payload cd := by
    apply read_congr
    intro i hi
    simp [m,copyData,hi]
  have fresh := Slice.seal_ok (u := ⟨0,[],[Seg.word 0 (.lit 0),Slice.reserve]⟩) (by decide +kernel)
    (zero_ok (b := ⟨0,[],[Seg.word 0 (.lit 0)]⟩) (by decide +kernel) (astart_ok μ cd L env g))
  obtain ⟨hw,hr⟩ := region_stored fresh.1.2.2 fresh.2 (mem' := m) (r := a) fit
    (by intro k hk; simp [m,copyData,Nat.not_le.mpr hk,z])
    (by
      intro k _ hk
      rw [fit.base0] at hk
      change k < lo ∨ lo + 32*n ≤ k at hk
      exact if_neg (by omega))
    (by rw [val,hlen]; rfl)
    (by intro i hi; rw [fit.base0,val,← read]; exact readAt _ _ _ _ hi)
  have blk : Block cd c.code (unpackArray lo r e) [] z (e::r::lo::n::[lo+32*n]) m := by
    unfold unpackArray
    refine .cons (t := []) (n := z) (fun _ _ => rfl) <|
      .cons (t := [2^32]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [32,2^32]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [cd 32,2^32]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [n]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [n,n]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [32,n,n]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [32*n,n]) (n := z) (fun _ _ => by simp [execI,Nat.mod_eq_of_lt (show 32*n < W by omega)]) <|
      .cons (t := [32*n,32*n,n]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [64,32*n,32*n,n]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [lo,64,32*n,32*n,n]) (n := z) (fun _ _ => rfl) <|
      .cons (t := [32*n,n]) (n := m) (fun _ _ => rfl) <|
      .cons (t := [lo,32*n,n]) (n := m) (fun _ _ => rfl) <|
      .cons (t := [lo+32*n,n]) (n := m) (fun _ _ => by simp [execI,Nat.mod_eq_of_lt (show lo+32*n < W by omega)]) <|
      .cons (t := [n,lo+32*n]) (n := m) (fun _ _ => rfl) <|
      .cons (t := [lo,n,lo+32*n]) (n := m) (fun _ _ => rfl) <|
      .cons (t := [r,lo,n,lo+32*n]) (n := m) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  apply blk.back hc (endpointBack ..) start
  apply (endpointBack ..).next _ ⟨e,[r,lo,n,lo+32*n],m⟩ (by simp [step,instr_decode hc jump,execI,dest_sound hc dest])
  apply body
  refine ⟨⟨rfl,⟨rfl,⟨fit.base0.symm,by omega⟩,⟨?_,by omega⟩,⟨?_,by omega⟩,trivial⟩,hw⟩,hr⟩
  · exact (val ▸ hlen : (aden μ cd L env g a).length = n).symm
  · rfl

def arrayReturn : List Instr := [.jumpdest,.swap 1,.push 32,.mul,.swap 1]

theorem finishArray (hc : CtxOk g c) {L env E} {s : CState} {m y t j lo a}
    (tags : s.tags = [.addr j,.len a]) (size : sameLen c a y = true)
    (live : regionAt j s.mem 0 = some (lo,.arr y))
    (l : trace c arrayReturn s.pc = some t) (z : c.instr t = some (.ret,1))
    (hm : AState μ cd L (withRegs E env) g s m) :
    endpoint cd c.code (aden μ cd L env g y) m := by
  rw [← aden_regs μ cd L E env g y]
  let env := withRegs E env
  obtain ⟨pc,st,mem⟩ := m
  obtain ⟨len,get⟩ := hm.2.holds _ _ _ live _ rfl
  obtain ⟨w,hw,hp,_⟩ := regionAt_mem _ _ _ _ _ live
  have fit := hm.2.fit w j lo hw hp
  have read := readWords_eq mem _ (env.base j) (fun i hi => get i (by omega))
  rw [len] at read
  obtain ⟨⟨eq,h,_⟩,_⟩ := hm
  change pc = s.pc at eq
  subst pc
  rw [tags] at h
  change Rel _ _ st at h
  obtain _|⟨d,_|⟨n,_|⟨_,_⟩⟩⟩ := st <;> simp only [Rel,TagOk,and_false] at h
  have hd := h.1.1
  have hn := h.2.1.1
  rw [hd,hn,sameLen_sound hc size,len]
  let b := env.base j
  let k := env.cap j
  have bound : 32 * k < W := Nat.lt_of_le_of_lt (Nat.le_add_left ..) fit.fitsW
  have blk : Block cd c.code arrayReturn [b,k] mem [b,32*k] mem :=
    .cons (t := [b,k]) (n := mem) (fun _ _ => rfl) <|
    .cons (t := [k,b]) (n := mem) (fun _ _ => rfl) <|
    .cons (t := [32,k,b]) (n := mem) (fun _ _ => rfl) <|
    .cons (t := [32*k,b]) (n := mem) (fun _ _ => by simp [execI,Nat.mod_eq_of_lt bound]) <|
    .cons (fun _ _ => rfl) .nil
  apply blk.back hc (endpointBack ..) l
  refine ⟨reaches_done ?_,?_⟩
  · simp [step,instr_decode hc z,execI,b,k]; exact read
  · rw [← read]; exact (readProps ..).2

def headerArray (f done : Nat) : List Instr :=
  [.jumpdest,.swap 3,.push f,.dup 2,.mstore,.dup 3,.push 32,.dup 3,.add,.mstore,
   .dup 3,.iszero,.push done]
def prepareArray : List Instr :=
  [.dup 3,.push 32,.mul,.dup 3,.add,.dup 3,.push 64,.dup 4,.add,.sub,.dup 4]
def invokeArray (addr : Nat) : List Instr :=
  [.jumpdest,.dup 3,.push 32,.mul,.dup 3,.dup 2,.push 64,.add,.dup 4,.push addr,.push 0,.not]

def packet (f n d b : Nat) (mem : Nat → Nat) :=
  WordCopy.move n b (d+64) (storeWord (storeWord mem d f) (d+32) n)

set_option maxHeartbeats 1200000 in
theorem packArray (hc : CtxOk g c) {f r e j loop done d b n mem s} {Q : Machine → Prop}
    (back : Back cd c.code Q)
    (h : trace c (headerArray f done) e = some j) (op : c.instr j = some (.jumpi,1))
    (dest : c.dest done = true) (prep : trace c prepareArray (j+1) = some loop)
    (copy : WordCopy.check c loop = true) (endPc : loop+21 = done)
    (high : d+64+32*n < W) (apart : b+32*n ≤ d)
    (k : Q ⟨done,d::b::n::r::s,packet f n d b mem⟩) :
    Q ⟨e,r::b::n::d::s,mem⟩ := by
  let m := storeWord mem d f
  let u := storeWord m (d+32) n
  let tail := d::b::n::r::s
  have blk : Block cd c.code (headerArray f done) (r::b::n::d::s) mem
      (done::(if n=0 then 1 else 0)::tail) u :=
    .cons (t := r::b::n::d::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := tail) (n := mem) (fun _ _ => rfl) <|
    .cons (t := f::tail) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::f::tail) (n := mem) (fun _ _ => rfl) <|
    .cons (t := tail) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::tail) (n := m) (fun _ _ => rfl) <|
    .cons (t := 32::n::tail) (n := m) (fun _ _ => rfl) <|
    .cons (t := d::32::n::tail) (n := m) (fun _ _ => rfl) <|
    .cons (t := (d+32)::n::tail) (n := m) (fun _ _ => by simp [execI,Nat.mod_eq_of_lt (show d+32 < W by omega)]) <|
    .cons (t := tail) (n := u) (fun _ _ => rfl) <|
    .cons (t := n::tail) (n := u) (fun _ _ => rfl) <|
    .cons (t := (if n=0 then 1 else 0)::tail) (n := u) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil
  apply blk.back hc back h
  cases n with
  | zero =>
    apply back.next _ _ _ k
    simp [step,instr_decode hc op,execI,dest_sound hc dest,packet,WordCopy.move,tail,u,m]
  | succ n =>
    apply back.next _ ⟨j+1,tail,u⟩ (by simp [step,instr_decode hc op,execI])
    let bytes := 32*(n+1)
    let stop := b+bytes
    let delta := (d+64+W-b)%W
    have block : Block cd c.code prepareArray tail u (b::delta::stop::tail) u :=
      .cons (t := (n+1)::tail) (n := u) (fun _ _ => rfl) <|
      .cons (t := 32::(n+1)::tail) (n := u) (fun _ _ => rfl) <|
      .cons (t := bytes::tail) (n := u) (fun _ _ => by simp [execI,bytes,Nat.mod_eq_of_lt (show 32*(n+1) < W by omega)]) <|
      .cons (t := b::bytes::tail) (n := u) (fun _ _ => rfl) <|
      .cons (t := stop::tail) (n := u) (fun _ _ => by simp [execI,stop,Nat.mod_eq_of_lt (show b+bytes < W by omega)]) <|
      .cons (t := b::stop::tail) (n := u) (fun _ _ => rfl) <|
      .cons (t := 64::b::stop::tail) (n := u) (fun _ _ => rfl) <|
      .cons (t := d::64::b::stop::tail) (n := u) (fun _ _ => rfl) <|
      .cons (t := (d+64)::b::stop::tail) (n := u) (fun _ _ => by simp [execI,Nat.mod_eq_of_lt (show d+64 < W by omega)]) <|
      .cons (t := delta::stop::tail) (n := u) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
    apply block.back hc back prep
    apply WordCopy.back hc back copy n b (d+64) delta tail u (by omega) high
    · unfold delta
      rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    · rw [endPc]; exact k

theorem packetWords (cd : Call) (f n d b : Nat) (mem : Nat → Nat)
    (hf : f < W) (hn : n < W) (apart : b+32*n ≤ d) :
    readWords (satelliteInput cd (packet f n d b mem) d (32*(n+1+1))).data 0 (n+1+1) =
      f::n::readWords mem b n := by
  let m := storeWord mem d f
  let u := storeWord m (d+32) n
  have eq : readWords (packet f n d b mem) d (n+1+1) = f::n::readWords mem b n := by
    have head (o : Nat) (ho : o+32 ≤ d+64) : loadWord (packet f n d b mem) o = loadWord u o :=
      loadWord_congr fun _ hi => WordCopy.outside _ _ _ _ (by omega)
    rw [readWords,readWords,head _ (by omega), head _ (by omega),show d+32+32=d+64 by omega]
    have first : loadWord u d = loadWord m d :=
      loadWord_congr fun _ hi => storeWord_out _ _ _ (by omega)
    rw [first,packet,WordCopy.copied _ _ _ _ (by omega),
        WordCopy.unchanged n b (m := mem) (by
          intro i _ hi
          rw [storeWord_out _ _ _ (by omega),storeWord_out _ _ _ (by omega)])]
    simp only [m,u,loadWord_store_same,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hn]
  refine Eq.trans (read_congr _ _ _ ?_) eq
  intro i hi
  simp [satelliteInput,hi]

set_option maxHeartbeats 2500000 in
theorem stubArray (hc : CtxOk g c) {bs f addr code pc j ok t e r lo region a y i loop done branch}
    {xs : List Nat} {E : Env} {rest : List Tag} {cursor : Tag} {view : List Seg}
    {m : Machine} {Q : Machine → Prop}
    (back : Back cd c.code Q)
    (checked : ∀ n, satelliteOk ⟨addr,code,f,n+1,n⟩ ⟨addr,code,f,n+1,n⟩ = true)
    (pin : cd.chain.codeAt addr = code)
    (pureBody : g.all closed = true) (pureBelow : safeBelow bs f g = true)
    (remote : ∀ input : Call, input 0 = f → At input code 0 (.returns (mapped μ bs f g y input)))
    (var : c.node a = some (.avar 0)) (len : sameLen c y a = true)
    (live : regionAt i view 0 = some (lo,.arr a))
    (safe : Slice.scratch view cursor region lo = true)
    (h : trace c (headerArray f done) e = some branch) (op : c.instr branch = some (.jumpi,1))
    (dest : c.dest done = true) (prep : trace c prepareArray (branch+1) = some loop)
    (copy : WordCopy.check c loop = true) (endPc : loop+21 = done)
    (start : trace c (invokeArray addr) done = some pc)
    (b : c.instr pc = some (.staticcall,1))
    (jump : trace c [.push ok] (pc+1) = some j) (cond : c.instr j = some (.jumpi,1))
    (hdest : c.dest ok = true) (get : trace c [.jumpdest,.pop,.swap 1,.swap 2] ok = some t)
    (endOp : c.instr t = some (.jump,1)) (hr : c.dest r = true)
    (hm : AState μ cd (loopsBelow μ cd bs f) (withRegs E (callEnv ⟨[],[xs]⟩)) g
        ⟨e,.lit r :: .addr i :: .len a :: cursor::rest,view⟩ m)
    (kont : ∀ m', AState μ cd (loopsBelow μ cd bs f) (withRegs E (callEnv ⟨[],[xs]⟩)) g
        ⟨r,.addr i :: .len y :: rest,⟨.region i lo,0,.arr y,0⟩::view⟩ m' → Q m') : Q m := by
  let env := withRegs E (callEnv ⟨[],[xs]⟩)
  let L := loopsBelow μ cd bs f
  let ws := aden μ cd L env g y
  obtain ⟨p,st,mem⟩ := m
  have hp : p = e := hm.1.1
  subst p
  obtain _|⟨ret,_|⟨base,_|⟨n,_|⟨d,below⟩⟩⟩⟩ := st <;> try solve
    | have hst := hm.1.2.1; simp only [Rel,and_false] at hst
  have hst := hm.1.2.1
  change ret = r ∧ (base = env.base i ∧ base < W) ∧
    (n = (aden μ cd L env g a).length ∧ n < W) ∧ TagOk μ cd L env g cursor d ∧
    Rel (TagOk μ cd L env g) rest below at hst
  obtain ⟨rfl,baseEq,hn,ht,hrest⟩ := hst
  obtain ⟨w,hw,hp,_⟩ := regionAt_mem _ _ _ _ _ live
  have fit : Fit env i lo := hm.2.fit _ i lo hw hp
  obtain ⟨hl,hv⟩ := hm.2.holds _ _ _ live _ rfl
  have val : aden μ cd L env g a = xs := aden_avar _ _ _ _ _ (ctx_node hc var)
  have nc : n = env.cap i := hn.1.trans hl
  have nx : n = xs.length := by rw [hn.1,val]
  have size : ws.length = n := (sameLen_sound hc len).trans hn.1.symm
  have ns : n < 2^32 := nc.symm ▸ fit.small
  have apart : base+32*n ≤ d := by
    rw [baseEq.1,nc]
    exact (Slice.location hm.2 ht safe).2.2 i lo ⟨w,hw,hp⟩
  have high : d+64+32*n < W := by
    have := (Slice.location hm.2 ht safe).2.1
    have hd : d < 2^132 := by
      have lok := safe
      simp only [Slice.scratch,Bool.and_eq_true,decide_eq_true_eq] at lok
      split at lok
      · have h0 := of_decide_eq_true lok.2
        subst cursor
        have : d = lo := ht
        omega
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at lok
        obtain ⟨rfl,hrg⟩ := lok.2
        simp only [hasRegion,List.any_eq_true] at hrg
        obtain ⟨v,hv,hv'⟩ := hrg
        split at hv'
        · rename_i k l hk
          have eq := Nat.eq_of_beq_eq_true hv'
          have hf : Fit env k l := hm.2.fit _ _ _ hv hk
          have he : d = env.base region := ht.1
          have few := hf.few
          have fits := hf.fits
          rw [he,show region = k+1 by omega,hf.adj]
          omega
        · cases hv'
    have : 2^133 < W := by decide
    omega
  have hf : f < W := by
    have h0 := checked n
    simp only [satelliteOk,Bool.and_eq_true,decide_eq_true_eq] at h0
    exact h0.2.2.2
  let u := packet f n d base mem
  let input := satelliteInput cd u d (32*(n+1+1))
  have read : readWords mem base n = xs := by
    rw [nx,baseEq.1]
    apply readWords_eq
    intro q hq
    rw [← val]
    exact hv _ (by change q < env.cap i; omega)
  have same := packetWords cd f n d base mem hf hn.2 apart
  rw [read,readWords,readWords,List.cons.injEq,List.cons.injEq] at same
  have hcount : count input = n := (congrArg (· % 2^32) same.2.1).trans (Nat.mod_eq_of_lt ns)
  have res : mapped μ bs f g y input = ws := by
    have ch : input.chain = cd.chain := rfl
    unfold mapped payload ws env L
    rw [hcount,show readWords input.data 64 n = xs from same.2.2,
      aden_regs,aden,aden,sameBelow ch pureBelow _,sameEval ch _ _ pureBody]
  have run := remote input same.1
  rw [res] at run
  let z := copyBytes (wordsBytes ws) base (32*n) u
  have outside (q : Nat) (hq : q < base ∨ base+32*n ≤ q) : z q = u q :=
    if_neg (by omega)
  obtain ⟨hm',hr'⟩ := Slice.memory (m := u) hm.2 hm.1.2.2 ht safe (by
    intro q hq
    unfold u packet
    rw [WordCopy.outside _ _ _ _ (by omega),storeWord_out _ _ _ (by omega),storeWord_out _ _ _ (by omega)])
  obtain ⟨hw',hz⟩ := region_stored hm' hr' (mem' := z) (r := y) fit
    (by intro q hq; rw [outside q (by have := fit.lo_le; omega)])
    (by intro q _ hq; change q < env.base i ∨ env.base i + 32 * env.cap i ≤ q at hq; exact outside q (by omega)) (size.trans nc)
    (by
      intro q hq
      have readOut := copied cd ws u base run.2
      rw [size] at readOut
      change q < env.cap i at hq
      change loadWord z (env.base i + 32*q) = nth ws q
      rw [← baseEq.1,← readOut]
      exact readAt _ _ _ _ (by omega))
  have next := kont ⟨ret,base::n::below,z⟩ ⟨⟨rfl,⟨baseEq,⟨size.symm,hn.2⟩,hrest⟩,hw'⟩,hz⟩
  apply packArray hc back h op dest prep copy endPc high apart
  apply back.through _ _ _ next
  intro extra out tail
  let s := below ++ extra
  let stack := d::base::n::ret::s
  let l := 32*(n+1+1)
  have blk : Block cd c.code (invokeArray addr) stack u
      ((W-1)::addr::d::l::base::(32*n)::stack) u :=
    .cons (t := stack) (n := u) (fun _ _ => rfl) <|
    .cons (t := n::stack) (n := u) (fun _ _ => rfl) <|
    .cons (t := 32::n::stack) (n := u) (fun _ _ => rfl) <|
    .cons (t := (32*n)::stack) (n := u) (fun _ _ => by simp [execI,Nat.mod_eq_of_lt (show 32*n < W by omega)]) <|
    .cons (t := base::(32*n)::stack) (n := u) (fun _ _ => rfl) <|
    .cons (t := (32*n)::base::(32*n)::stack) (n := u) (fun _ _ => rfl) <|
    .cons (t := 64::(32*n)::base::(32*n)::stack) (n := u) (fun _ _ => rfl) <|
    .cons (t := l::base::(32*n)::stack) (n := u) (fun _ _ => by
      simp [execI,Nat.mod_eq_of_lt (show l < W by omega),show 64+32*n=l by omega]) <|
    .cons (t := d::l::base::(32*n)::stack) (n := u) (fun _ _ => rfl) <|
    .cons (t := addr::d::l::base::(32*n)::stack) (n := u) (fun _ _ => rfl) <|
    .cons (t := 0::addr::d::l::base::(32*n)::stack) (n := u) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  apply blk.back hc (back_reaches ..) start
  apply satellite_sound (checked n) pin (instr_decode hc b) same.1 (fun _ _ eq => eq.symm ▸ run.1) size
  have push : Block cd c.code [.push ok] (1::stack) z (ok::1::stack) z := .cons (fun _ _ => rfl) .nil
  apply push.back hc (back_reaches ..) jump
  apply reaches_next (m' := ⟨ok,stack,z⟩) (by simp [step,instr_decode hc cond,execI,dest_sound hc hdest])
  have finish : Block cd c.code [.jumpdest,.pop,.swap 1,.swap 2] stack z (ret::base::n::s) z :=
    .cons (t := stack) (n := z) (fun _ _ => rfl) <|
    .cons (t := base::n::ret::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := n::base::ret::s) (n := z) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  apply finish.back hc (back_reaches ..) get
  exact reaches_next (by simp [step,instr_decode hc endOp,execI,dest_sound hc hr,s]) tail

end Adder.Kernel.Dense
