/- CREATE and CREATE2 in generated code. The initcode is written to memory
   right before the instruction: words, a typed input or all the calldata as
   for a call, or the image that follows the checked code with words after
   it. The image is copied by one CODECOPY that the rule fixes, so no tag
   says anything of its bytes.

   The rule ends at one point of the code and what follows is proved for
   every answer. Memory is known after it as before, but for an initcode that
   is copied over it, and no effect or read moves across it. Which address
   the chain gives and what it installs there is not said here: see
   bridges/ethlib. -/
import Tarn.Tx.Open

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- What a creation runs. -/
inductive Init where
  | plain (x : Input)
  /-- The image after the code, then words. -/
  | image (xs : List Nat)
  deriving Repr, DecidableEq

def Init.bytes (image : List Nat) (cd : Call) (v : Nat → Nat) : Init → List Nat
  | .plain x => x.bytes cd v
  | .image xs => embed image (xs.map v)

/-- The answer as the code sees it: the return buffer, the address or zero
    and what is left of the account. -/
def born (s : Own) (k : List Nat → Nat → Own → Run) : Created → Run
  | .failed d => k d 0 s
  | .ok a st added => k [] (a % 2^160) (s.afterCall st added)

def creates (cd : TxCall) (s : Own) (value : Nat) (salt : Option Nat) (init : List Nat)
    (k : List Nat → Nat → Own → Run) : Run :=
  if (cd.static || decide (EVM.initLimit < init.length)) = true then .halts
  else .ask (.create value salt init) s (born s k)

def createOp (salt : Option Nat) : EVM.Instr := if salt.isSome then .create2 else .create

/-- Where the instruction is, for code at `pc` that puts the initcode in
    memory. -/
def Init.start (code : List Nat) (pc : Nat) : Init → Option Nat
  | .plain x => x.copied code pc
  | .image _ => if opcode code pc = some (ofStock .codecopy,pc+1) then some (pc+1) else none

/-- The stack there. CODECOPY takes the whole image to 0. -/
def Init.stack (code : List Nat) (image : Nat) (ts : List Tag) : Init → Option (List Tag)
  | .plain _ => some ts
  | .image _ => match ts with
    | .lit dst :: .lit off :: .lit n :: ts =>
      if dst = 0 ∧ off = code.length ∧ n = image then some ts else none
    | _ => none

/-- The words that come after the image are in memory already. -/
def Init.lies (g : Nodes) (w : Witness) (image : Nat) (s : CState) (off : Nat) (len : Tag) : Init → Bool
  | .plain x => x.lies g w s off len
  | .image xs => decide (off = 0 ∧ len = .lit (image + 32 * xs.length)) && allBelowB g.length xs &&
      checkOuts P (bare w.low) s.mem image (xs.map w.atN)

/-- What is still known of memory at the instruction, as for a call. -/
def Init.keeps (s : CState) : Init → List Seg
  | .plain x => x.keeps s
  | .image _ => []

/-- The creation at `s`. The address becomes word `j`. -/
def make (g : Nodes) (w : Witness) (code : List Nat) (image : Nat) (s : CState)
    (value : Nat) (salt : Option Nat) (x : Init) (j : Nat) : Option CState :=
  (x.start code s.pc).bind fun pc => (x.stack code image s.tags).bind fun tags =>
    match drop 1 tags with
    | .lit off :: len :: rest =>
      let r := w.atN j
      let ts := drop salt.toList.length rest
      if (opcode code pc = some (createOp salt,pc+1) ∧ operands g w tags [value] = true ∧
          operands g w rest salt.toList = true) ∧ x.lies g w image s off len = true ∧
          (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
        some ⟨pc+1,.is r :: ts,remember (live r) (x.keeps s)⟩
      else none
    | _ => none

/-- The instruction. The stack and the initcode are given. -/
theorem creates_ok {code cd} {ex : Extra} {pc v off len : Nat} {salt : Option Nat} {own : Own}
    {rest : List Nat} {mem : Nat → Nat} {e : Kernel.Env} {j : Nat} {k : List Nat → Tail}
    (dec : EVM.fetch (ex.full code) pc = some (createOp salt,pc+1))
    (next : ∀ d a own, a < 2^160 → From cd (ex.full code) (frame ⟨pc+1,a::rest,mem⟩ own d) (k d (bindWord e j a) own)) :
    From cd (ex.full code) (frame ⟨pc,v::off::len::(salt.toList ++ rest),mem⟩ own ex.ret)
      (creates cd own v salt (bytesAt mem off len) fun d a s => k d (bindWord e j a) s) := by
  have after : ∀ f : Created → EVM.State,
      (∀ d, f (.failed d) = frame ⟨pc+1,0::rest,mem⟩ own d) →
      (∀ a st l, f (.ok a st l) = frame ⟨pc+1,a % 2^160::rest,mem⟩ (own.afterCall st l) []) →
      ∀ r, From cd (ex.full code) (f r) (born own (fun d a s => k d (bindWord e j a) s) r) := by
    intro f no yes r
    cases r with
    | failed d => rw [no]; exact next _ _ _ (by decide)
    | ok a st l =>
      rw [yes]
      exact next _ _ _ (Nat.mod_lt _ (by decide))
  unfold creates
  rw [bytesAt_length]
  cases salt <;> (
    split
    · rename_i yes
      replace yes : cd.static = true ∨ EVM.initLimit < len := by
        simpa only [Bool.or_eq_true,decide_eq_true_eq] using yes
      rw [From]
      exact ⟨1,by simp only [segment,EVM.step,frame,dec,createOp,EVM.execute,Option.isSome,Option.toList,List.cons_append,
        List.nil_append,ite_true,ite_false,Bool.false_eq_true,ite_eq_left yes]⟩
    · rename_i no
      replace no : ¬ (cd.static = true ∨ EVM.initLimit < len) := by
        simpa only [Bool.or_eq_true,decide_eq_true_eq] using no
      rw [From]
      refine ⟨1,_,by simp only [segment,EVM.step,frame,dec,createOp,EVM.execute,Option.isSome,Option.toList,List.cons_append,
        List.nil_append,ite_true,ite_false,Bool.false_eq_true,ite_eq_right no]; rfl,?_⟩
      exact after _ (fun _ => rfl) fun _ _ _ => rfl)

/-- The initcode is in memory at the instruction, and the code up to it
    takes only what CODECOPY needs from the stack. -/
theorem init_ok {g w code cd} {ex : Extra} {s x pc tags e m own} (v : Valid g w) (he : Bounded e)
    (hm : At w.low cd e s m) (start : Init.start code s.pc x = some pc)
    (stack : x.stack code ex.image.length s.tags = some tags) :
    ∃ st, Stack w.low cd e tags st ∧ ∀ off len n, TagOk P cd.toCall Kernel.noLoops e w.low len n →
      x.lies g w ex.image.length s off len = true →
      ∃ mem, bytesAt mem off n = x.bytes ex.image cd.toCall (value g cd e) ∧ Holding w.low cd e (x.keeps s) mem ∧ ∀ r,
        From cd (ex.full code) (frame ⟨pc,st,mem⟩ own ex.ret) r → From cd (ex.full code) (frame m own ex.ret) r := by
  cases x with
  | plain x =>
    cases stack
    exact ⟨m.stack,hm.2.1,fun off len n hn lies => input_ok v he hm hn start lies⟩
  | image xs =>
    simp only [Init.start,opcode_eq] at start
    split at start <;> try contradiction
    rename_i dec
    cases start
    replace dec := ex.fetch dec
    simp only [Init.stack] at stack
    split at stack <;> try contradiction
    rename_i dst off n ts eq
    split at stack <;> try contradiction
    rename_i ok
    cases stack
    obtain ⟨rfl,rfl,rfl⟩ := ok
    have hs := hm.2.1
    rw [eq] at hs
    obtain ⟨_,_,eq,ha,h1⟩ := rel_cons hs
    obtain ⟨_,_,rfl,hb,h2⟩ := rel_cons h1
    obtain ⟨_,r,rfl,hc,h3⟩ := rel_cons h2
    cases ha; cases hb; cases hc
    refine ⟨r,h3,fun off len n hn lies => ?_⟩
    simp only [Init.lies,Bool.and_eq_true,decide_eq_true_eq] at lies
    obtain ⟨⟨⟨rfl,rfl⟩,lt⟩,outs⟩ := lies
    change n = ex.image.length + 32 * xs.length at hn
    subst n
    have read := checkOuts_sound v.low hm.2.2 _ _ outs
    rw [List.length_map,refs v cd e he xs lt] at read
    refine ⟨copyCode (ex.full code) code.length 0 ex.image.length m.mem,?_,memOk_nil' _,fun q run => ?_⟩
    · rw [image_bytes ex code xs.length m.mem,read]
      rfl
    · exact onward (step_next (hm.1.symm ▸ dec) (by simp only [execI,eq,hm.1])) run

theorem make_ok {z g w code cd} {ex : Extra} {image s value salt x j t} {k : List Nat → Tail} (v : Valid g w)
    (size : ex.image.length = image) (h : make g w code image s value salt x j = some t)
    (next : ∀ d, Resume w.low code cd {ex with ret := d} t (fun e => Reach [j] z e ∧ e j < 2^160) (k d)) :
    Resume w.low code cd ex s z fun e own =>
      creates cd own (DAG.value g cd e value) (salt.map (DAG.value g cd e))
        (x.bytes ex.image cd.toCall (DAG.value g cd e)) fun d a s => k d (bindWord e j a) s := by
  intro e own m hz he hm
  subst size
  obtain ⟨pc,start,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tags,stack,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i off len rest eq
  dsimp only at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨dec,args,salted⟩,lies,node,fr⟩ := ok
  rw [opcode_eq] at dec
  replace dec := ex.fetch dec
  obtain ⟨st,hs,put⟩ := init_ok v (own := own) he hm start stack
  obtain ⟨below,rfl,h0⟩ := pop v args he hs
  change Stack w.low cd e (drop 1 tags) below at h0
  rw [eq] at h0
  obtain ⟨o,_,rfl,ho,h1⟩ := rel_cons h0
  obtain ⟨n,_,rfl,hn,h2⟩ := rel_cons h1
  change o = off at ho
  subst o
  obtain ⟨r,rfl,h3⟩ := pop v salted he h2
  obtain ⟨mem,bytes,held,go⟩ := put off len n hn lies
  refine go _ ?_
  dsimp only
  rw [← bytes]
  have same : salt.toList.map (DAG.value g cd e) = (salt.map (DAG.value g cd e)).toList := by cases salt <;> rfl
  have op : createOp salt = createOp (salt.map (DAG.value g cd e)) := by cases salt <;> rfl
  rw [op] at dec
  rw [same]
  exact creates_ok dec fun d a own near =>
    have lt := Nat.lt_trans near (by decide : 2^160 < W)
    next d _ _ _ ⟨reach_bind hz j _,by simpa [bindWord_eq,Tx.put] using near⟩ (bounded he lt)
      ⟨rfl,bound v lt node fr h3,rebind_mem fr a held⟩

end Tarn.Tx.DAG
