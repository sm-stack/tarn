import Adder.Columns
import Arr.Resize
import Arr.CompactLayout

open Adder
open Adder.Kernel
open Adder.Kernel.WordCopy
namespace Arr.CompactArtifact
set_option maxRecDepth 8192
set_option maxHeartbeats 70000

def walk (cd : Call) : Nat → Machine → Option Machine
  | 0, m => some m
  | k+1, m => match Adder.step cd code m with
    | .next t => walk cd k t
    | _ => none

theorem back {cd : Call} {out : Outcome} (k : Nat) {m : Machine} (t : Machine)
    (h : walk cd k m = some t) (ht : Reaches cd code t out) :
    Reaches cd code m out := by
  induction k generalizing m with
  | zero => cases Option.some.inj h; exact ht
  | succ k ih =>
    rw [walk] at h
    split at h
    next e => exact back_reaches cd code out _ _ e (ih h)
    next => contradiction

def count (cd : Call) := Nat.land (cd 4) 15
@[irreducible] def row (n r : Nat) (a : List Nat) :=
  Kernel.setAt (List.replicate (Op.sub.eval [n,Op.sub.eval [n,r]]) 0) 0 (Op.add.eval [nth a 0,1])
def rows (f : Nat → List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, a => a
  | r+1, a => rows f r (f (r+1) a)
def answer (cd : Call) (a : List Nat) : Outcome :=
  .returns [a.length % W, cd.chain.hash (((a.drop 0).take (a.length % W)).flatMap
    (fun e => (wordBytes e).drop (32-32)) ++ []) % W]

def body : Kernel.Body := ⟨[.wvar 0,.avar 0,.wvar 1,.op .sub [0,2],.op .sub [0,3],.num 0,
  .anew 4 5,.num 0,.aget 1 7,.num 0,.num 1,.op .add [8,10],.aset 6 9 11,.num 0],[0],[12],[],none⟩
def top : List Kernel.Node :=
  [.word 4,.num 15,.op .and [0,1],.num 0,.num 0,.anew 3 4,.loop 0 2 [2] [5] (.arr 0),
   .alen 6,.alen 6,.num 0,.hashOf [.arr 6 9 8 32]]
theorem graph : compact.kernel.nodes = top := by decide +kernel
theorem bs : compact.kernel.bodies = [body] := by decide +kernel
set_option adder.kernelSeconds 1
kernel_rfl source' : ∀ (cd : Call) (L : Kernel.Loops), Kernel.outcomeOf P cd L Kernel.noEnv top [7,10] [] =
  answer cd (Kernel.anth (L.turned 0 (count cd) ⟨[count cd],[[]]⟩).arrs 0)
theorem simpleAny (cd : Call) (r : Nat) (σ : St) (g : List Kernel.Node) :
    Kernel.turn P cd Kernel.noLoops ⟨g,[0],[12],[],none⟩ r σ =
      let e := Kernel.loopEnv 1 σ r
      Kernel.Step.go ⟨[Kernel.den P cd Kernel.noLoops e g 0],[aden P cd Kernel.noLoops e g 12]⟩ := by rfl

theorem turnAny (cd : Call) (r : Nat) (σ : St) :
    Kernel.turn P cd Kernel.noLoops body r σ = .go ⟨[nth σ.words 0],[row (nth σ.words 0) r (anth σ.arrs 0)]⟩ := by
  rw [show body = ⟨body.nodes,[0],[12],[],none⟩ from rfl,simpleAny]
  generalize he : Kernel.loopEnv 1 σ r = e
  simp only [aden_aset P cd Kernel.noLoops e body.nodes (r := 12) (a := 6) (i := 9) (v := 11) rfl (by decide) (by decide) (by decide),
    aden_anew P cd Kernel.noLoops e body.nodes (r := 6) (n := 4) (v := 5) rfl (by decide) (by decide),
    Kernel.den_op P cd Kernel.noLoops e body.nodes (r := 4) (o := .sub) (args := [0,3]) rfl ⟨by decide,by decide,trivial⟩,
    Kernel.den_op P cd Kernel.noLoops e body.nodes (r := 3) (o := .sub) (args := [0,2]) rfl ⟨by decide,by decide,trivial⟩,
    Kernel.den_op P cd Kernel.noLoops e body.nodes (r := 11) (o := .add) (args := [8,10]) rfl ⟨by decide,by decide,trivial⟩,
    den_aget P cd Kernel.noLoops e body.nodes (r := 8) (a := 1) (i := 7) rfl (by decide) (by decide),
    aden_avar P cd Kernel.noLoops e body.nodes (r := 1) (j := 0) rfl,
    Kernel.den_num P cd Kernel.noLoops e body.nodes (r := 5) (c := 0) rfl,
    Kernel.den_num P cd Kernel.noLoops e body.nodes (r := 7) (c := 0) rfl,
    Kernel.den_num P cd Kernel.noLoops e body.nodes (r := 9) (c := 0) rfl,
    Kernel.den_num P cd Kernel.noLoops e body.nodes (r := 10) (c := 1) rfl,
    Kernel.den_wvar P cd Kernel.noLoops e body.nodes (r := 0) (j := 0) rfl,
    Kernel.den_wvar P cd Kernel.noLoops e body.nodes (r := 2) (j := 1) rfl,
    List.map, show e 0 = nth σ.words 0 by rw [← he]; rfl, show e 1 = r by rw [← he]; rfl, show e.arr 0 = anth σ.arrs 0 by rw [← he]; rfl, row]

theorem nextAny (cd : Call) (r : Nat) (σ : St) :
    aturn P cd noLoops body 1 r σ =
      ⟨[nth σ.words 0],[row (nth σ.words 0) r (anth σ.arrs 0)]⟩ := by
  have eq (g : List Kernel.Node) :
      Kernel.turn P cd noLoops ⟨g,[0],[12],[],none⟩ r σ =
      Kernel.Step.go (aturn P cd noLoops ⟨g,[0],[12],[],none⟩ 1 r σ) := rfl
  have step := turnAny cd r σ
  rw [show body = ⟨body.nodes,[0],[12],[],none⟩ from rfl,eq] at step
  exact Kernel.Step.go.inj step

theorem turnOnce (cd : Call) (n r : Nat) (a : List Nat) :
    Kernel.turn P cd Kernel.noLoops body r ⟨[n],[a]⟩ = .go ⟨[n],[row n r a]⟩ :=
  turnAny cd r ⟨[n],[a]⟩

kernel_rfl start : ∀ (cd : Call), walk cd 34 ⟨0,[],fun _ => 0⟩ =
    some ⟨210,[Nat.land 15 (cd 4),Nat.land 15 (cd 4),128,0,128,128],reserve code (fun _ => 0) 96 0⟩
def headState (m : Memory) (n r p l : Nat) : Machine :=
  ⟨210,[r,n,p,l,p+32*l,128],m⟩

kernel_rfl lastSteps : ∀ (cd : Call) (m : Memory) (n p l : Nat),
    walk cd 17 ⟨216,[0,n,p,l,p+32*l,128],m⟩ =
    some ⟨236,[0,64],storeWord (storeWord m 0 l) 32 (cd.chain.hash (bytesAt m p (l*32%W)) % W)⟩
kernel_rfl doneStep : ∀ (cd : Call) (m : Memory), Adder.step cd code ⟨236,[0,64],m⟩ =
    .done (.returns [loadWord m 0,loadWord m 32])
kernel_rfl writeSteps : ∀ (cd : Call) (m : Memory) (n p l h r : Nat),
    walk cd 48 ⟨69,[h+32,r,r,n,p,l,32*r,128],m⟩ =
    let u := storeWord m 64 r
    let b := if 0 < r then 1 else 0
    let v := (1+loadWord u (((if 0 < l then 1 else 0)*((0+p)%W))%W))%W
    some (Machine.mk 122 [((32*r)+32)%W, (h+32+W-32)%W,128,n,h+32,r,32*r,128]
      (storeWord u ((b*((h+32+0)%W))%W) ((b*v)%W)))
theorem finish (cd : Call) (m : Memory) (n p l : Nat) (a : List Nat)
    (hr : readWords m p l = a) (hl : a.length = l) (small : l ≤ 15) :
    Reaches cd code ⟨216,[0,n,p,l,p+32*l,128],m⟩ (answer cd a) := by
  have big : 10000 < W := by decide
  let v := cd.chain.hash (bytesAt m p (l*32%W)) % W
  refine back 17 ⟨236,[0,64],storeWord (storeWord m 0 l) 32 v⟩ (lastSteps cd m n p l) (reaches_done ?_)
  rw [doneStep]
  change Adder.Step.done (.returns [loadWord (storeWord (storeWord m 0 l) 32 v) 0,
    loadWord (storeWord (storeWord m 0 l) 32 v) 32]) = _
  rw [loadWord_store_other _ _ (by decide) (by decide) (by decide),loadWord_store_same,loadWord_store_same]
  simp only [answer,hl,Nat.mod_eq_of_lt (show l < W by omega),List.drop_zero,List.append_nil,
    v,Nat.mod_mod,Nat.mul_comm l 32,Nat.mod_eq_of_lt (show 32*l < W by omega),bytesAt_words,hr,
    show 32-32 = 0 by decide,flatMap_wordBytes,show a.take l = a by rw [← hl,List.take_length]]

theorem walkRow (cd : Call) (m : Memory) (n p l h r : Nat) (pos : 0 < r)
    (lo : 128 ≤ h) (small : h ≤ 700) (hp : p ≤ 160) (hr : r ≤ 15) :
    walk cd 48 ⟨69,[h+32,r,r,n,p,l,32*r,128],m⟩ =
      some ⟨122,[32*(r+1),h,128,n,h+32,r,32*r,128],
        storeWord (storeWord m 64 r) (h+32)
          ((1+loadWord (storeWord m 64 r) (if 0 < l then p else 0)) % W)⟩ := by
  have big : 10000 < W := by decide
  rw [writeSteps]
  have he : (h+32+W-32)%W = h := by rw [show h+32+W-32=h+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  simp only [if_pos pos,Nat.one_mul,Nat.add_zero, Nat.mod_mod,Nat.zero_add,he,
    Nat.mod_eq_of_lt (show h+32 < W by omega), Nat.mod_eq_of_lt (show p < W by omega),
    Nat.mod_eq_of_lt (show 32*r+32 < W by omega), Nat.mul_add,Nat.mul_one]
  split <;> simp [Nat.mod_eq_of_lt (show p < W by omega)]

theorem goStep (cd : Call) (b : Kernel.Body) (r : Nat) (s t : Kernel.St)
    (step : Kernel.turn P cd Kernel.noLoops b (r+1) s = .go t) :
    Kernel.turns P cd Kernel.noLoops b (r+1) s = Kernel.turns P cd Kernel.noLoops b r t := by
  rw [Kernel.turns,step]

theorem meaningAux (f : Nat → List Nat → List Nat) (cd : Call) (n : Nat) (b : Kernel.Body)
    (one : ∀ r a, Kernel.turn P cd Kernel.noLoops b (r+1) ⟨[n],[a]⟩ =
      .go ⟨[n],[f (r+1) a]⟩) (r : Nat) (a : List Nat) :
    Kernel.turns P cd Kernel.noLoops b r ⟨[n],[a]⟩ = .done ⟨[n],[rows f r a]⟩ := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [rows,goStep cd b r _ _ (one r a),ih]

theorem spec (cd : Call) : compact.kernel.outcome cd = answer cd (rows (row (count cd)) (count cd) []) := by
  unfold Kernel.Compiled.outcome
  rw [graph,bs,show compact.kernel.outs = [7,10] by decide +kernel,
    show compact.kernel.requires = [] by decide +kernel,
    show compact.kernel.modulus = P by decide +kernel,source']
  let n := count cd
  have h : (Kernel.loopsOf P cd [body]).turned 0 n ⟨[n],[[]]⟩ = .done ⟨[n],[rows (row n) n []]⟩ :=
    meaningAux (row n) cd n body (fun r a => turnOnce cd n (r+1) a) n []
  rw [h]
  rfl

def sub (n r : Nat) := (n + W - r) % W
theorem restore (n r : Nat) (le : r ≤ n) (small : n ≤ 15) : sub n (sub n r) = r := by
  have big : 10000 < W := by decide
  unfold sub
  rw [show n+W-r=n-r+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (show n-r < W by omega),
    show n+W-(n-r)=r+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

kernel_rfl beginRow : ∀ (cd : Call) (m : Memory) (n r p l : Nat),
    walk cd 3 ⟨42,[r+1,n,p,l,p+32*l,128],m⟩ =
    some ⟨45,[n,r+1,r+1,n,p,l,p+32*l,128],m⟩
kernel_rfl subtract : ∀ (cd : Call) (m : Memory) (n r : Nat) (s : List Nat),
    walk cd 1 ⟨45,n::r::s,m⟩ = some ⟨46,((n+W-r)%W)::s,m⟩
kernel_rfl subtractAgain : ∀ (cd : Call) (m : Memory) (n i r : Nat) (s : List Nat),
    walk cd 2 ⟨46,i::r::n::s,m⟩ = some ⟨48,((n+W-i)%W)::r::n::s,m⟩
kernel_rfl sizeRow : ∀ (cd : Call) (m : Memory) (n r p l h : Nat),
    walk cd 5 ⟨48,[r,r,n,p,l,h,128],m⟩ = some ⟨54,[r,h,r,r,n,p,l,(r*32)%W,128],m⟩

kernel_rfl endRow : ∀ (cd : Call) (m : Memory) (n r h : Nat),
    walk cd 13 ⟨163,[128,n,h+32,r,32*r,128],m⟩ =
    some ⟨210,[(loadWord m 64+(W-1))%W,n,160,r,(160+32*r)%W,128],m⟩

theorem nextRow (n r : Nat) (a : List Nat) (le : r+1 ≤ n) (small : n ≤ 15) :
    row n (r+1) a = ((1+nth a 0)%W)::List.replicate r 0 := by
  have s : Op.sub.eval [n,Op.sub.eval [n,r+1]] = r+1 := by
    rw [show ∀ x y, Op.sub.eval [x,y] = sub x y from fun _ _ => rfl,
        show ∀ x y, Op.sub.eval [x,y] = sub x y from fun _ _ => rfl,restore n (r+1) le small]
  unfold row
  rw [s,List.replicate_succ,Kernel.setAt]
  rw [show Op.add.eval [nth a 0,1] = (nth a 0+1)%W from rfl,Nat.add_comm]

def bodyCtx : Ctx := {ctx with graph := Gen.ofList body.nodes, nodes := 14}
theorem bodyOk : CtxOk body.nodes bodyCtx := ⟨by decide +kernel,checked.table⟩
def Clean (m : Memory) := ∀ k, 2*W ≤ k → m k = 0
def layoutFor (σ : St) (_ : Nat) := laid 128 (nth (caps [anth σ.arrs 0]))
def view (pc : Nat) (t : Tag) : CState :=
  ⟨pc,[t,.exact 0,.addr 1,.len 1,.addr 2,.lit 128],Seg.word 0 (.lit 0) :: segments 128 0 [1]⟩
def headView := view 210 (.exact 1)
def turnView := view 42 (.pos 1)
def exitView := view 216 (.lit 0)
def Ready (cd : Call) (n r : Nat) (a : List Nat) (m : Memory) :=
  AState P cd noLoops (aenv (layoutFor ⟨[n],[a]⟩ r) 1 ⟨[n],[a]⟩ r)
    body.nodes headView (headState m n r 160 a.length)
theorem fork : aforkOk P bodyCtx 3 headView 1 turnView exitView [] = true := by decide +kernel

def physical := CState.mk 210 (fields [.exact 1,.exact 0,.addr 2,.lit 128,.lit 0] 0 [1]) (segments 128 0 [1])
theorem schedule : columnsOk 128 [2,3,0,1,4,5] [6] [(0,.lit 0)] physical headView = true := by decide +kernel

-- Keep the payload abstract until the checked descriptor permutation is complete.
theorem handAux (cd : Call) (B : Kernel.Body) (c : Ctx) (hc : CtxOk B.nodes c)
    (bind : bindArrays c B.anext [1] [12] = true) (arr : Kernel.nodeAt B.nodes 1 = some (.avar 0)) (outs : B.anext = [12]) (n r : Nat) (a : List Nat) (h : Nat) (b : List Nat) (len : b.length = r+1)
    (le : r+1 ≤ n) (small : n ≤ 15) (low : 128 ≤ h) (room : h + 32*(r+1+1) < W)
    (m t : Memory) (tail : Clean m) (move : Transfer 0 m t h 128 (r+1))
    (zero : loadWord t 0 = 0) (data : readWords m h (r+1+1) = (r+1)::b)
    (step : aturn P cd noLoops B 1 (r+1) ⟨[n],[a]⟩ = ⟨[n],[b]⟩) :
    AState P cd noLoops (aenv (layoutFor ⟨[n],[b]⟩ r) 1 ⟨[n],[b]⟩ r)
      B.nodes headView (headState t n r 160 (b).length) := by
  let s : St := ⟨[n],[a]⟩
  have res : [12].map (aden P cd noLoops (loopEnv 1 s (r+1)) B.nodes) = [b] :=
    by have e := congrArg St.arrs step; simp only [aturn,outs] at e; exact e
  have vals : [1].map (aden P cd noLoops (loopEnv 1 ⟨[n],[b]⟩ r) B.nodes) = [b] := by
    rw [List.map,aden_avar _ _ _ _ _ (j := 0) arr]; rfl
  have used := slide_turn (μ := P) (cd := cd) (L := noLoops) (n := 1) (r := r) (σ := s)
    (lo := 128) (floor := 0) (ps := [h]) (u := t) (pc := 210)
    (tags := [.exact 1,.exact 0,.addr 2,.lit 128,.lit 0]) (stack := [r,n,160+32*b.length,128,0])
    (ids := [1]) (outs := [12]) hc bind
    (by decide) (by decide) (by decide) (by decide) tail
  dsimp only at used
  rw [step,vals,res] at used
  have big : 10000 < W := by decide
  have state := used (by exact ⟨by rw [len]; exact data,trivial⟩)
    (by simp only [downward,width,Bool.and_true,decide_eq_true_eq,len]; exact ⟨low,room⟩)
    (.cons (by rw [len]; exact move) (.nil _ _))
    (by simp only [List.mem_singleton]; rintro _ rfl; omega)
    ⟨⟨rfl,by omega⟩,⟨rfl,by omega⟩,⟨rfl,by omega⟩,rfl,rfl,trivial⟩
  refine columns_ok (vs := [r,n,160,b.length,160+32*b.length,128]) schedule state ?_ ?_
  · simp [selects,all2,descriptors,nth?]
  · simp [selects,all2,descriptors,nth?,zero]

theorem hand (cd : Call) (n r : Nat) (a : List Nat) (h : Nat)
    (le : r+1 ≤ n) (small : n ≤ 15) (low : 128 ≤ h) (room : h + 32*(r+1+1) < W)
    (m t : Memory) (tail : Clean m) (move : Transfer 0 m t h 128 (r+1))
    (zero : loadWord t 0 = 0) (data : readWords m h (r+1+1) = (r+1)::row n (r+1) a) :
    Ready cd n r (row n (r+1) a) t :=
  handAux cd body bodyCtx bodyOk (by decide +kernel) rfl rfl n r a h _ (by rw [nextRow n r a le small];simp) le small low room m t tail move zero data (nextAny cd (r+1) ⟨[n],[a]⟩)

theorem stepRow (cd : Call) (m : Memory) (n r p l : Nat) (a : List Nat)
    (hr : readWords m p l = a) (hl : l ≤ 15) (hp : 128 ≤ p) (hp' : p ≤ 160)
    (hz : loadWord m 0 = 0) (le : r+1 ≤ n) (small : n ≤ 15)
    (tail : Clean m) (out : Outcome)
    (cont : ∀ u : Memory, Ready cd n r (row n (r+1) a) u →
      Reaches cd code (headState u n r 160 (r+1)) out) :
    Reaches cd code ⟨42,[r+1,n,p,l,p+32*l,128],m⟩ out := by
  have big : 10000 < W := by decide
  let h := p+32*l
  have low : 128 ≤ h := by unfold h; omega
  have high : h ≤ 700 := by unfold h; omega
  have room : h + 32*(r+1+1) < W := by omega
  refine back 3 _ (beginRow cd m n r p l) ?_
  refine back 1 _ (subtract cd m n (r+1) [r+1,n,p,l,h,128]) ?_
  have step2 := subtractAgain cd m n ((n+W-(r+1))%W) (r+1) [p,l,h,128]
  have subeq : (n+W-((n+W-(r+1))%W))%W = r+1 := restore n (r+1) le small
  rw [subeq] at step2
  refine back 2 _ step2 ?_
  have step3 := sizeRow cd m n (r+1) p l h
  rw [Nat.mul_comm (r+1) 32,Nat.mod_eq_of_lt (by omega)] at step3
  refine back 5 _ step3 ?_
  have hq := back_reaches cd code out
  refine (reserveBlock code m [r+1,r+1,n,p,l,32*(r+1),128] h (r+1) room).back checked hq
    (pc := 54) (pc' := 69) reserveAt54 ?_
  let z := reserve code m h (r+1)
  let u := storeWord z 64 (r+1)
  have keep : ∀ k, k+32 ≤ h → (k = 0 ∨ 128 ≤ k) → loadWord u k = loadWord m k := by
    intro k hk hk'
    apply loadWord_congr
    intro i hi
    exact (storeWord_out _ _ _ (by omega)).trans (reserveOutside _ _ _ _ _ (by omega))
  have read : loadWord u (if 0 < l then p else 0) = nth a 0 := by
    subst a
    cases l with
    | zero => exact (keep 0 (by omega) (.inl rfl)).trans hz
    | succ l => exact keep p (by unfold h; omega) (.inr hp)
  have write := walkRow cd z n p l h (r+1) (by omega) low high hp' (by omega)
  rw [show loadWord (storeWord z 64 (r+1)) (if 0 < l then p else 0) = nth a 0 from read] at write
  refine back 48 _ write ?_
  let v := (1+nth a 0)%W
  let dst := storeWord u (h+32) v
  refine transferInline checked hq (pc := 122) (floor := 0) transferAt122
    (r+1) h 128 [n,h+32,r+1,32*(r+1),128] dst room (by omega) (.inl low) ?_
  intro t move
  have before : ∀ k, k+32 ≤ 128 → loadWord t k = loadWord u k := by
    intro k hk
    apply loadWord_congr
    intro i hi
    exact (move.frame _ (by omega) (.inl (by omega))).trans (storeWord_out _ _ _ (by omega))
  have last := endRow cd t n (r+1) h
  have cnt : loadWord t 64 = r+1 := by
    rw [before _ (by decide)]
    unfold u
    rw [loadWord_store_same,Nat.mod_eq_of_lt (by omega)]
  rw [cnt,show r+1+(W-1)=r+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (show r < W by omega),
    Nat.mod_eq_of_lt (by omega)] at last
  refine back 13 _ last (cont t ?_)
  have fresh : Clean dst := by
    intro k hk
    unfold dst u z
    rw [storeWord_out _ _ _ (by omega),storeWord_out _ _ _ (by omega),reserveOutside _ _ _ _ _ (by omega),tail k hk]
  refine hand cd n r a h le small low room dst t fresh move
    ((before 0 (by decide)).trans ((keep 0 (by omega) (.inl rfl)).trans hz)) ?_
  have blank := reserveHolds code m h (r+1) (by decide +kernel) room
  simp only [WordCopy.Holds,List.length_cons,List.length_replicate,readWords,List.cons.injEq,List.replicate_succ] at blank
  rw [nextRow n r a le small,readWords,readWords]
  have header : loadWord dst h = r+1 := by
    refine Eq.trans ?_ blank.1.1
    apply loadWord_congr
    intro i hi
    exact (storeWord_out _ _ _ (by omega)).trans (storeWord_out _ _ _ (by omega))
  unfold dst
  unfold dst at header
  rw [header,loadWord_store_same,show v%W=v from Nat.mod_mod _ _]
  congr 2
  refine (unchanged r (h+32+32) (m := z) ?_).trans ?_
  · intro k kl kh
    rw [storeWord_out _ _ _ (by omega)]
    exact storeWord_out _ _ _ (by omega)
  · exact blank.1.2.2

def inv : List Bound := [.le (.one (.node 2)) (.one (.node 0)),
  .le (.one (.node 0)) (.one (.lit 15)), .le (.one (.len 1)) (.one (.lit 15))]
def valid (cd : Call) (E : Kernel.Env) (r : Nat) (σ : St) :=
  BoundsHold P cd noLoops (aenv E 1 σ r) body.nodes (fun _ => 0) inv

theorem valid_iff (cd : Call) (E : Kernel.Env) (r : Nat) (σ : St) :
    valid cd E r σ ↔ r ≤ nth σ.words 0 ∧ nth σ.words 0 ≤ 15 ∧ (anth σ.arrs 0).length ≤ 15 := by
  let e := aenv E 1 σ r
  have x : Kernel.den P cd noLoops e body.nodes 2 = r := Kernel.den_wvar _ _ _ _ _ (j := 1) rfl
  have y : Kernel.den P cd noLoops e body.nodes 0 = nth σ.words 0 := Kernel.den_wvar _ _ _ _ _ (j := 0) rfl
  have z : aden P cd noLoops e body.nodes 1 = anth σ.arrs 0 := aden_avar _ _ _ _ _ (j := 0) rfl
  change BoundsHold P cd noLoops e body.nodes (fun _ => 0) inv ↔ _
  simp [BoundsHold, inv, Bound.Holds, Side.one, Side.val, sumVal, Qty.val,x,y,z]

theorem readView (cd : Call) (σ : St) (r k pc : Nat) (m : Machine) (t : Tag)
    (ht : ∀ v, TagOk P cd noLoops (aenv (layoutFor σ r) 1 σ r) body.nodes t v → v = k)
    (short : (anth σ.arrs 0).length ≤ 15)
    (hm : AState P cd noLoops (aenv (layoutFor σ r) 1 σ r) body.nodes (view pc t) m) :
    let l := (anth σ.arrs 0).length
    m = ⟨pc,[k,nth σ.words 0,160,l,160+32*l,128],m.mem⟩ ∧
    readWords m.mem 160 l = anth σ.arrs 0 ∧ loadWord m.mem 0 = 0 ∧ Clean m.mem := by
  intro l
  let E := aenv (layoutFor σ r) 1 σ r
  have val : aden P cd noLoops E body.nodes 1 = anth σ.arrs 0 := aden_avar _ _ _ _ _ (j := 0) rfl
  have base : E.base 1 = 160 := rfl
  have cap : E.cap 1 = l := rfl
  have last : E.base 2 = 160+32*l := rfl
  have first : E 0 = nth σ.words 0 := rfl
  obtain ⟨⟨p,hs,hw⟩,hr⟩ := hm
  have words := hr.holds 1 128 (.arr 1) rfl 1 rfl
  have hz := mem_lookup (μ := P) _ _ 0 (.lit 0) hw rfl
  refine ⟨?_,?_,hz,?_⟩
  · rcases m with ⟨p',st,u⟩
    change Rel (TagOk P cd noLoops E body.nodes) [t,.exact 0,.addr 1,.len 1,.addr 2,.lit 128] st at hs
    rcases st with _|⟨k',_|⟨n,_|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp only [Rel,and_false] at hs
    obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := hs
    simp only [TagOk,first,base,val,last] at h2 h3 h4 h5 h6
    change p' = pc at p
    rw [p,ht _ h1,h2.1,h3.1,h4.1,h5.1,h6]
  · apply readWords_eq
    change ∀ i, i < l → loadWord m.mem (160+32*i) = nth (anth σ.arrs 0) i
    have h := words.2
    change ∀ i, i < l → loadWord m.mem (160+32*i) = nth (aden P cd noLoops E body.nodes 1) i at h
    rw [val] at h
    exact h
  · refine hr.fresh (2*W) ?_
    intro w h k cov
    have big : 10000 < W := by decide
    simp only [view,segments,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · change 0 ≤ k ∧ k < 0+32 at cov; omega
    · change k < 32 ∨ 160 ≤ k ∧ k < 160 + 32*(anth σ.arrs 0).length at cov; omega
    · exact cov.2

local instance : Modulus P := ⟨by decide, by decide⟩
set_option maxHeartbeats 11000
theorem resume (cd : Call) (out : Outcome) (E : Kernel.Env) (x i : Nat) (a : List Nat)
    (hi : i+1 ≤ x) (hn : x ≤ 15) (len : a.length = i+1) (next : St)
    (eq : next = ⟨[x],[a]⟩) (t : Memory) (h : Ready cd x i a t)
    (go : ∀ u, AState P cd noLoops (aenv (layoutFor next i) 1 next i) body.nodes headView u →
      valid cd E i next → Reaches cd code u out) :
    Reaches cd code (headState t x i 160 (i+1)) out := by
  subst next
  rw [← len]
  exact go _ h ((valid_iff cd _ _ _).mpr ⟨Nat.le_of_succ_le hi,hn,Nat.le_trans
    (Nat.le_of_eq len) (Nat.le_trans hi hn)⟩)

theorem finishLoop (cd : Call) (n : Nat) (a : List Nat) (σ : St) (j : Nat) (u : Machine)
    (eq : σ = ⟨[n],[a]⟩)
    (hx : AState P cd noLoops (aenv (layoutFor σ j) 1 σ j) body.nodes exitView u)
    (hi : valid cd (layoutFor σ j) j σ) : Reaches cd code u (answer cd a) := by
  subst σ
  have ha := ((valid_iff cd _ _ _).mp hi).2.2
  obtain ⟨e,read,_,_⟩ := readView cd _ j 0 216 u (.lit 0) (fun _ h => h) ha hx
  rw [e]
  exact finish cd u.mem n 160 _ a read rfl ha

theorem runLoop (cd : Call) (n r : Nat) (a : List Nat) (m : Memory)
    (small : n ≤ 15) (le : r ≤ n) (short : a.length ≤ 15) (ready : Ready cd n r a m) :
    Reaches cd code (headState m n r 160 a.length) (answer cd (rows (row n) r a)) := by
  let out := answer cd (rows (row n) r a)
  have eq := meaningAux (row n) cd n body (fun i b => turnOnce cd n (i+1) b) r a
  refine floop_layout (μ := P) (Lb := noLoops) (X := fun _ => False)
    (B := body) (reqs := []) (size := 1) (ρ := fun _ => 0) (inv := inv)
    bodyOk (back_reaches cd code out) layoutFor rfl rfl fork ?_ r ⟨[n],[a]⟩ _ ready
    ((valid_iff cd _ _ _).mpr ⟨le,small,short⟩) ?_ (by intro d h; rw [eq] at h; cases h)
  · intro i σ m' next env ht bounds go _ _
    obtain ⟨hi,hn,ha⟩ := (valid_iff cd _ _ _).mp bounds
    obtain ⟨eq,read,zero,clean⟩ := readView cd σ (i+1) (i+1) 42 m' (.pos 1) (fun _ h => h.1) ha ht
    rw [eq]
    let x := nth σ.words 0
    let b := anth σ.arrs 0
    have len : (row x (i+1) b).length = i+1 := by rw [nextRow x i b hi hn]; simp
    refine stepRow cd m'.mem x i 160 b.length b read ha (by decide) (by decide) zero hi hn clean out ?_
    intro t h
    have eqNext : next = ⟨[x],[row x (i+1) b]⟩ := nextAny cd _ _
    exact resume cd out (layoutFor σ (i+1)) x i _ hi hn len next eqNext t h
      (fun u => go u Held.nil rfl)
  · intro σ j u done' hx hi
    rw [eq] at done'
    exact finishLoop cd n _ σ j u (Ended.done.inj done').symm hx hi

set_option adder.kernelSeconds 3
kernel_rfl firstRow : ∀ (cd : Call) (m : Memory) (r n p l e : Nat),
    walk cd 4 ⟨210,[r+1,n,p,l,e,128],m⟩ =
    some ⟨42,[r+1,n,p,l,e,128],m⟩
kernel_rfl noRows : ∀ (cd : Call) (m : Memory),
    walk cd 4 (headState m 0 0 128 0) = some ⟨216,[0,0,128,0,128,128],m⟩

-- The zero-length input's header is below the reusable frame.
-- After the first move every head starts at the same frame floor.
theorem startLoop (cd : Call) (r : Nat) (a : List Nat) (m : Memory)
    (small : r+1 ≤ 15) (len : a.length = r+1) (h : Ready cd (r+1) r a m) :
    Reaches cd code (headState m (r+1) r 160 (r+1)) (answer cd (rows (row (r+1)) r a)) := by
  have next := runLoop cd (r+1) r a m small (by omega) (by rw [len]; exact small) h
  rw [len] at next
  exact next

theorem enter (cd : Call) (n : Nat) (small : n ≤ 15) (m : Memory)
    (zero : loadWord m 0 = 0) (tail : Clean m) :
    Reaches cd code (headState m n n 128 0) (answer cd (rows (row n) n [])) := by
  cases n with
  | zero => exact back 4 _ (noRows cd m) (finish cd m 0 128 0 [] rfl rfl (by decide))
  | succ r =>
    rw [rows]
    refine back 4 _ (firstRow cd m r (r+1) 128 0 128) (stepRow cd m (r+1) r 128 0 [] rfl (by decide)
      (by decide) (by decide) zero (Nat.le_refl _) small tail _ ?_)
    intro u h
    have len : (row (r+1) (r+1) []).length = r+1 := by rw [nextRow _ _ _ (Nat.le_refl _) small]; simp
    exact startLoop cd r _ u small len h

theorem runs (cd : Call) : Runs cd code (compact.kernel.outcome cd) := by
  rw [spec]
  have init := start cd
  rw [show Nat.land 15 (cd 4) = count cd from Nat.and_comm _ _] at init
  refine back 34 _ init (enter cd (count cd) Nat.and_le_right _ ?_ ?_)
  · apply loadWord_zero
    intro i hi
    exact reserveOutside _ _ _ _ _ (.inl (by omega))
  · intro k hk
    have big : 10000 < W := by decide
    exact reserveOutside _ _ _ _ _ (.inr (by omega))

#print axioms runs
end Arr.CompactArtifact
