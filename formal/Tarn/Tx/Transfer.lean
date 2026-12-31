/- Check the actual instructions which move a packed frame across a
   satellite boundary. PUSH widths come from the account's decoder. -/
import Tarn.Tx.RemoteData
import Tarn.Tx.Transport
import Tarn.Tx.Relay

namespace Tarn.Tx.PackedCall
open EVM (From frame)

/-- Match a straight sequence starting at pc, returning the first PC after it. -/
def path (code : List Nat) (pc : Nat) : List Instr → Option Nat
  | [] => some pc
  | i :: is => do
    let (op,next) ← DAG.opcode code pc
    if op = EVM.ofStock i then path code next is else none

theorem cons {code pc i is stop} (h : path code pc (i::is) = some stop) :
    ∃ next, EVM.fetch code pc = some (EVM.ofStock i,next) ∧ path code next is = some stop := by
  rw [path,DAG.opcode_eq] at h
  obtain ⟨⟨op,next⟩,dec,h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h <;> try contradiction
  subst op
  exact ⟨next,dec,h⟩

/-- A page may rebuild a wide literal from smaller operands. The proposal
    supplies those operands. Check the decoded path and its full word value. -/
inductive Literal where
  | direct (x : Nat)
  | inverted (x : Nat)
  | shifted (x bits : Nat) (low : Option Nat)

private def high (x bits : Nat) := if bits < 256 then (x * 2 ^ bits) % W else 0

def Literal.value : Literal → Nat
  | .direct x => x
  | .inverted x => W - 1 - x
  | .shifted x bits none => high x bits
  | .shifted x bits (some y) => (y + high x bits) % W

def Literal.ops : Literal → List Instr
  | .direct x => [.push x]
  | .inverted x => [.push x,.not]
  | .shifted x bits none => [.push x,.push bits,.shl]
  | .shifted x bits (some y) => [.push x,.push bits,.shl,.push y,.add]

def literalAt (page : List Nat) (pc value : Nat) (form : Literal) : Option Nat :=
  if form.value = value then path page pc form.ops else none

theorem literalAt_ok {page pc value form stop cd own ret out st mem}
    (h : literalAt page pc value form = some stop)
    (k : From cd page (frame ⟨stop,value::st,mem⟩ own ret) out) :
    From cd page (frame ⟨pc,st,mem⟩ own ret) out := by
  unfold literalAt at h
  split at h <;> try contradiction
  subst value
  cases form with
  | direct x =>
    obtain ⟨_,p,h⟩ := cons h
    cases h
    exact onward (step_next (i := .push x) p rfl) k
  | inverted x =>
    obtain ⟨a,p,h⟩ := cons h
    obtain ⟨_,n,h⟩ := cons h
    cases h
    exact onward (m' := frame ⟨a,x::st,mem⟩ own ret) (step_next (i := .push x) p rfl)
      (onward (step_next (i := .not) n rfl) k)
  | shifted x bits low =>
    cases low <;>
      obtain ⟨a,p,h₁⟩ := cons h <;>
      obtain ⟨b,q,h₂⟩ := cons h₁ <;>
      obtain ⟨c,r,rest⟩ := cons h₂ <;>
      refine onward (m' := frame ⟨a,x::st,mem⟩ own ret) (step_next (i := .push x) p rfl)
        (onward (m' := frame ⟨b,bits::x::st,mem⟩ own ret) (step_next (i := .push bits) q rfl)
          (onward (m' := frame ⟨c,high x bits::st,mem⟩ own ret) (step_next (i := .shl) r rfl) ?_))
    · cases rest; exact k
    case some y =>
      obtain ⟨d,s,h⟩ := cons rest
      obtain ⟨_,t,h⟩ := cons h
      cases h
      exact onward (m' := frame ⟨d,y::high x bits::st,mem⟩ own ret) (step_next (i := .push y) s rfl)
        (onward (step_next (i := .add) t rfl) k)

/-- A fall-through may need a jump to a transfer stub when the
    continuation is laid out at the end of a page. -/
def edge (page : List Nat) (pc dest : Nat) : Bool :=
  pc == dest || (EVM.isDest page dest && (path page pc [.push dest,.jump]).isSome)

theorem edge_ok {page pc dest cd own ret out st mem}
    (h : edge page pc dest = true)
    (k : From cd page (frame ⟨dest,st,mem⟩ own ret) out) :
    From cd page (frame ⟨pc,st,mem⟩ own ret) out := by
  rcases Bool.or_eq_true_iff.mp h with eq | h
  · rw [eq_of_beq eq]; exact k
  obtain ⟨valid,jump⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,jump⟩ := Option.isSome_iff_exists.mp jump
  obtain ⟨a,p,jump⟩ := cons jump
  obtain ⟨_,j,_⟩ := cons jump
  refine onward (m' := frame ⟨a,dest::st,mem⟩ own ret) (step_next (i := .push dest) p rfl)
    (onward ?_ k)
  simp only [EVM.step,frame,j,EVM.execute,EVM.ofStock,valid,ite_true]

/-- A branch in a packed account uses the new destination. Check both
    possible successors against the mapping. The original PUSH width
    does not determine the size of the relocated instruction. -/
def mappedJump (page : List Nat) (loc : Nat → Option Nat)
    (pc dest fall : Nat) (conditional : Bool) : Bool :=
  match loc pc, loc dest with
  | some p, some d =>
    EVM.isDest page d &&
      match path page p [.push d, if conditional then .jumpi else .jump] with
      | some q => !conditional || (loc fall).any (edge page q)
      | none => false
  | _,_ => false

theorem mappedJump_ok {page loc pc dest fall conditional cd own ret mem st out}
    (h : mappedJump page loc pc dest fall conditional = true)
    (test : Nat) {p : Nat} (atPc : loc pc = some p)
    (k : ∀ q, loc (if conditional && test == 0 then fall else dest) = some q →
      From cd page (frame ⟨q,st,mem⟩ own ret) out) :
    From cd page (frame ⟨p,if conditional then test::st else st,mem⟩ own ret) out := by
  unfold mappedJump at h
  rw [atPc] at h
  cases to : loc dest with
  | none => simp [to] at h
  | some d =>
    simp only [to,Bool.and_eq_true] at h
    obtain ⟨valid,h⟩ := h
    split at h <;> try contradiction
    rename_i q ops
    obtain ⟨a,u,ops⟩ := cons ops
    obtain ⟨_,j,ops⟩ := cons ops
    cases ops
    refine onward (m' := frame ⟨a,d::(if conditional then test::st else st),mem⟩ own ret)
      (step_next (i := .push d) u rfl) ?_
    cases conditional with
    | false =>
      refine onward ?_ (k d to)
      simp only [Bool.false_eq_true,ite_false] at j ⊢
      simp only [EVM.step,frame,j,EVM.execute,EVM.ofStock,valid,ite_true]
    | true =>
      simp only [ite_true] at j ⊢
      cases test with
      | zero =>
        obtain ⟨next,atNext,go⟩ := (Option.any_eq_true _ _).mp h
        refine onward ?_ (edge_ok go (k next atNext))
        simp only [EVM.step,frame,j,EVM.execute,EVM.ofStock,ite_true]
      | succ n =>
        refine onward ?_ (k d to)
        simp only [EVM.step,frame,j,EVM.execute,EVM.ofStock,valid,Nat.succ_ne_zero,ite_false,ite_true]

/-- Relocating a ROM read changes the offset literal and the copy
    instruction. Check the entire replacement, including the scratch address. -/
def tableRead (page : List Nat) (pc dest addr : Nat) : Option Nat := do
  let site ← path page pc [.push dest,.add,.push 0,.push addr]
  let (op,next) ← DAG.opcode page site
  if op = .extcodecopy then some next else none

theorem tableRead_ok {cd : TxCall} {page code data own ret out}
    {base dest len offset addr pc stop st mem}
    (h : tableRead page pc dest addr = some stop)
    (ok : tableAt code data base dest len = true) (inBounds : offset < len)
    (fits : dest + len ≤ W) (small : addr < 2^160)
    (pin : cd.chain.codeAt addr = data) (known : data ≠ [])
    (k : From cd page (frame ⟨stop,st,copyCode code (base+offset) 0 32 mem⟩ own ret) out) :
    From cd page (frame ⟨pc,offset::32::st,mem⟩ own ret) out := by
  unfold tableRead at h
  obtain ⟨site,ops,h⟩ := Option.bind_eq_some_iff.mp h
  rw [DAG.opcode_eq] at h
  obtain ⟨⟨op,next⟩,dec,h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h <;> try contradiction
  subst op
  cases h
  obtain ⟨a,p,ops⟩ := cons ops
  obtain ⟨b,q,ops⟩ := cons ops
  obtain ⟨c,r,ops⟩ := cons ops
  obtain ⟨_,s,ops⟩ := cons ops
  cases ops
  let off := dest + offset
  have sum : (dest + offset) % W = off := Nat.mod_eq_of_lt (by omega)
  refine onward (m' := frame ⟨a,dest::offset::32::st,mem⟩ own ret) (step_next (i := .push dest) p rfl) ?_
  refine onward (m' := frame ⟨b,off::32::st,mem⟩ own ret) (step_next (i := .add) q (by simp only [execI,sum])) ?_
  refine onward (m' := frame ⟨c,0::off::32::st,mem⟩ own ret) (step_next (i := .push 0) r rfl) ?_
  refine onward (m' := frame ⟨site,addr::0::off::32::st,mem⟩ own ret) (step_next (i := .push addr) s rfl) ?_
  exact onward (relocated ok inBounds dec small pin known) k

/-- A zero fill is a CODECOPY past both images. A literal that is only
    past the end of the smaller page could copy actual table bytes in
    the original program. Check both lengths and the stack permutation. -/
def zeroFill (code page : List Nat) (pc off : Nat) : Option Nat :=
  if code.length ≤ off ∧ page.length ≤ off then path page pc [.push off,.swap 1,.codecopy]
  else none

theorem zeroFill_ok {cd code page own ret out pc off stop dst len st mem}
    (h : zeroFill code page pc off = some stop)
    (k : From cd page (frame ⟨stop,st,copyCode code off dst len mem⟩ own ret) out) :
    From cd page (frame ⟨pc,dst::len::st,mem⟩ own ret) out := by
  unfold zeroFill at h
  split at h <;> try contradiction
  rename_i bounds
  obtain ⟨a,p,h⟩ := cons h
  obtain ⟨b,s,h⟩ := cons h
  obtain ⟨_,c,h⟩ := cons h
  cases h
  have bytes : EVM.bytesFrom page off = EVM.bytesFrom code off := by
    funext i
    simp only [EVM.bytesFrom,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : code.length ≤ off+i),
      List.getElem?_eq_none (by omega : page.length ≤ off+i)]
  refine onward (m' := frame ⟨a,off::dst::len::st,mem⟩ own ret) (step_next (i := .push off) p rfl) ?_
  refine onward (m' := frame ⟨b,dst::off::len::st,mem⟩ own ret) (step_next (i := .swap 1) s rfl) ?_
  refine onward (step_next (i := .codecopy) c ?_) k
  change execI cd.toCall page .codecopy stop ⟨b,dst::off::len::st,mem⟩ = .next ⟨stop,st,EVM.write mem dst len (EVM.bytesFrom code off)⟩
  rw [← bytes]
  rfl

def stores (base : Nat) : Nat → List Instr
  | 0 => []
  | n+1 => .push base :: .mstore :: stores (base+32) n

def loads (base : Nat) : Nat → List Instr
  | 0 => []
  | n+1 => loads (base+32) n ++ [.push base,.cdload]

theorem stores_ok {cd code own ret out} (st : List Nat) (mem : Nat → Nat) {base pc stop : Nat}
    (h : path code pc (stores base st.length) = some stop)
    (k : From cd code (frame ⟨stop,[],save mem base st⟩ own ret) out) :
    From cd code (frame ⟨pc,st,mem⟩ own ret) out := by
  induction st generalizing base pc mem with
  | nil => cases h; exact k
  | cons x xs ih =>
    obtain ⟨a,p,h⟩ := cons h
    obtain ⟨b,s,h⟩ := cons h
    refine onward (m' := frame ⟨a,base::x::xs,mem⟩ own ret) (step_next (i := .push base) p rfl) ?_
    exact onward (step_next (i := .mstore) s rfl) (ih (storeWord mem base x) h k)

private theorem append {code : List Nat} {pc last : Nat} {xs ys : List Instr}
    (h : path code pc (xs ++ ys) = some last) :
    ∃ mid, path code pc xs = some mid ∧ path code mid ys = some last := by
  induction xs generalizing pc with
  | nil => exact ⟨pc,rfl,h⟩
  | cons i xs ih =>
    obtain ⟨a,f,h⟩ := cons h
    obtain ⟨mid,p,q⟩ := ih h
    exact ⟨mid,by simp [path,DAG.opcode_eq,f,p],q⟩

theorem loads_ok {cd : TxCall} {code own ret out} (st : List Nat) (mem : Nat → Nat) {base pc stop : Nat}
    (slots : ∀ i, (lt : i < st.length) → loadWord cd.data (base+32*i) = st[i])
    (h : path code pc (loads base st.length) = some stop)
    (k : From cd code (frame ⟨stop,st,mem⟩ own ret) out) :
    From cd code (frame ⟨pc,[],mem⟩ own ret) out := by
  induction st generalizing base stop with
  | nil => cases h; exact k
  | cons x xs ih =>
    obtain ⟨mid,f,h⟩ := append h
    obtain ⟨a,p,h⟩ := cons h
    obtain ⟨b,l,h⟩ := cons h
    cases h
    refine ih (base := base+32) (fun i lt => ?_) f ?_
    · rw [show base+32+32*i = base+32*(i+1) by omega]
      exact slots (i+1) (Nat.succ_lt_succ lt)
    refine onward (m' := frame ⟨a,base::xs,mem⟩ own ret) (step_next (i := .push base) p rfl) ?_
    have first : cd.word base = x := by
      have e := slots 0 (Nat.zero_lt_succ _)
      rw [Nat.mul_zero,Nat.add_zero] at e
      exact e
    exact onward (step_next (i := .cdload) l (by simp [execI,first])) k

def prologue (base height : Nat) : List Instr :=
  .push base :: .push 0 :: .push 0 :: .cdcopy :: loads base height

/-- What the satellite sees just after the initial copy. -/
def restored (mem : Nat → Nat) (base : Nat) (k : Nat) :=
  if k < base then mem k % 256 else 0

theorem prologue_ok {cd : TxCall} {code out} {addr base stop : Nat}
    (st : List Nat) (mem : Nat → Nat) (small : ∀ x ∈ st, x < W)
    (h : path code 0 (prologue base st.length) = some stop)
    (k : From (child cd addr mem base st) code
      (frame ⟨stop,st,restored mem base⟩ EVM.blank []) out) :
    EVM.Runs (child cd addr mem base st) EVM.blank code out := by
  obtain ⟨a,p,h⟩ := cons h
  obtain ⟨b,q,h⟩ := cons h
  obtain ⟨c,r,h⟩ := cons h
  obtain ⟨d,s,h⟩ := cons h
  let m : Nat → Nat := fun _ => 0
  have copied : copyData (child cd addr mem base st).data 0 0 base m = restored mem base := by
    funext i
    simp only [copyData,restored,Nat.zero_add,Nat.sub_zero,Nat.zero_le,true_and]
    split
    · rename_i lt
      rw [memory _ _ _ _ _ lt,Nat.mod_mod]
    · rfl
  change From _ _ (frame ⟨0,[],m⟩ EVM.blank []) _
  refine onward (m' := frame ⟨a,[base],m⟩ EVM.blank []) (step_next (i := .push base) p rfl) ?_
  refine onward (m' := frame ⟨b,[0,base],m⟩ EVM.blank []) (step_next (i := .push 0) q rfl) ?_
  refine onward (m' := frame ⟨c,[0,0,base],m⟩ EVM.blank []) (step_next (i := .push 0) r rfl) ?_
  refine onward (m' := frame ⟨d,[],restored mem base⟩ EVM.blank [])
    (step_next (i := .cdcopy) s (by simp only [execI,copied])) ?_
  exact loads_ok st _ (stack addr base st mem small) h k

def visibleSize (header : Nat) : List Instr :=
  if header = 0 then [.cdsize] else [.push header,.cdsize,.sub]

theorem visibleSize_ok {cd : TxCall} {code own ret out} {header n pc stop : Nat}
    {st : List Nat} {mem : Nat → Nat}
    (len : cd.size = header+n) (room : header+n < W)
    (h : path code pc (visibleSize header) = some stop)
    (k : From cd code (frame ⟨stop,n::st,mem⟩ own ret) out) :
    From cd code (frame ⟨pc,st,mem⟩ own ret) out := by
  unfold visibleSize at h
  split at h
  · subst header
    obtain ⟨a,p,h⟩ := cons h
    cases h
    rw [Nat.zero_add] at len room
    exact onward (step_next (i := .cdsize) p (by simp only [execI,len,Nat.mod_eq_of_lt room])) k
  obtain ⟨a,p,h⟩ := cons h
  obtain ⟨b,q,h⟩ := cons h
  obtain ⟨c,r,h⟩ := cons h
  cases h
  refine onward (m' := frame ⟨a,header::st,mem⟩ own ret) (step_next (i := .push header) p rfl) ?_
  refine onward (m' := frame ⟨b,cd.size%W::header::st,mem⟩ own ret) (step_next (i := .cdsize) q rfl) ?_
  exact onward (step_next (i := .sub) r (by
    simp only [execI,len,Nat.mod_eq_of_lt room]
    rw [show header+n+W-header = W+n by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : n < W)])) k

def prepare (header base height addr : Nat) : List Instr :=
  let next := base + 32*height
  stores base height ++ (visibleSize header ++
    [.push header,.push next,.cdcopy,.push 0,.push 0] ++ visibleSize header ++
    [.push next,.add,.push 0,.push addr,.push 0,.not])

/-- The parent may itself be a satellite. Copy only the original calldata
    so successive calls replace, rather than concatenate, their headers. -/
theorem prepare_ok {cd original : TxCall} {code own ret out} {header base addr pc stop : Nat}
    (st : List Nat) (mem : Nat → Nat)
    (len : cd.size = header+original.size) (room : header+original.size < W)
    (data : ∀ i, i < original.size → cd.data (header+i) = original.data i)
    (fits : base+32*st.length+original.size < W)
    (h : path code pc (prepare header base st.length addr) = some stop)
    (k : From cd code (frame ⟨stop,[W-1,addr,0,base+32*st.length+original.size,0,0],
      pack mem base st original⟩ own ret) out) :
    From cd code (frame ⟨pc,st,mem⟩ own ret) out := by
  let n := base+32*st.length
  let m := save mem base st
  let d := pack mem base st original
  have copied : copyData cd.data header n original.size m = d := by
    funext i
    simp only [copyData,d,pack,EVM.write,m,n]
    split
    · rw [data _ (by omega)]
    · rfl
  simp only [prepare,List.append_assoc] at h
  obtain ⟨_,s,h⟩ := append h
  obtain ⟨_,v,h⟩ := append h
  refine stores_ok st mem s (visibleSize_ok len room v ?_)
  obtain ⟨a,p,h⟩ := cons h
  obtain ⟨b,q,h⟩ := cons h
  obtain ⟨c,r,h⟩ := cons h
  obtain ⟨e,t,h⟩ := cons h
  obtain ⟨f,u,h⟩ := cons h
  obtain ⟨_,w,h⟩ := append (xs := visibleSize header) h
  refine onward (m' := frame ⟨a,[header,original.size],m⟩ own ret) (step_next (i := .push header) p rfl) ?_
  refine onward (m' := frame ⟨b,[n,header,original.size],m⟩ own ret) (step_next (i := .push n) q rfl) ?_
  refine onward (m' := frame ⟨c,[],d⟩ own ret) (step_next (i := .cdcopy) r (by simp only [execI,copied])) ?_
  refine onward (m' := frame ⟨e,[0],d⟩ own ret) (step_next (i := .push 0) t rfl) ?_
  refine onward (m' := frame ⟨f,[0,0],d⟩ own ret) (step_next (i := .push 0) u rfl) (visibleSize_ok len room w ?_)
  obtain ⟨a,p,h⟩ := cons h
  obtain ⟨b,q,h⟩ := cons h
  obtain ⟨c,r,h⟩ := cons h
  obtain ⟨e,t,h⟩ := cons h
  obtain ⟨f,u,h⟩ := cons h
  obtain ⟨_,v,h⟩ := cons h
  cases h
  let l := n+original.size
  have sum : (n+original.size)%W = l := Nat.mod_eq_of_lt fits
  refine onward (m' := frame ⟨a,[n,original.size,0,0],d⟩ own ret) (step_next (i := .push n) p rfl) ?_
  refine onward (m' := frame ⟨b,[l,0,0],d⟩ own ret) (step_next (i := .add) q (by simp only [execI,sum])) ?_
  refine onward (m' := frame ⟨c,[0,l,0,0],d⟩ own ret) (step_next (i := .push 0) r rfl) ?_
  refine onward (m' := frame ⟨e,[addr,0,l,0,0],d⟩ own ret) (step_next (i := .push addr) t rfl) ?_
  refine onward (m' := frame ⟨f,[0,addr,0,l,0,0],d⟩ own ret) (step_next (i := .push 0) u rfl) ?_
  exact onward (step_next (i := .not) v rfl) k

/-- A whole boundary from a live stack in the caller to the first
    instruction of the satellite body and back to the caller's result. -/
theorem transfer_ok {cd original : TxCall} {code satellite own ret out}
    {header base addr pc site after target body : Nat}
    (st : List Nat) (mem : Nat → Nat)
    (len : cd.size = header+original.size) (room : header+original.size < W)
    (data : ∀ i, i < original.size → cd.data (header+i) = original.data i)
    (fits : base+32*st.length+original.size < W) (words : ∀ x ∈ st, x < W)
    (small : addr < 2^160) (plain : Precompile.ofAddr addr = none)
    (pin : cd.chain.codeAt addr = satellite) (known : satellite ≠ [])
    (safe : EVM.Satellite.independent satellite 0 = true)
    (send : path code pc (prepare header base st.length addr) = some site)
    (call : EVM.fetch code site = some (.staticcall,after))
    (reply : checked code after target = true)
    (receive : path satellite 0 (prologue base st.length) = some body)
    (k : From (EVM.callee cd addr (pack mem base st original) 0 (base+32*st.length+original.size))
      satellite (frame ⟨body,st,restored mem base⟩ EVM.blank []) (EVM.ended EVM.blank out)) :
    From cd code (frame ⟨pc,st,mem⟩ own ret) (EVM.ended own out) := by
  let payload := {cd with data := original.data, size := original.size}
  exact prepare_ok st mem len room data fits send
    (tail_ok call small plain pin known safe
      (prologue_ok (cd := payload) (addr := addr) st mem words receive k) reply)

/-- Check both sides of a page boundary against the same live stack height
    and memory prefix. The satellite may jump past a loop body to its entry. -/
def crossing (code satellite : List Nat) (pc header base height addr entry : Nat) : Bool :=
  decide (addr < 2^160 ∧ Precompile.ofAddr addr = none ∧ satellite ≠ []) &&
    EVM.Satellite.independent satellite 0 &&
    (path code pc (.jumpdest :: prepare header base height addr)).any fun site =>
      (DAG.opcode code site).any fun (op,after) =>
        decide (op = .staticcall) && checked code after (after+11) &&
        (path satellite 0 (prologue base height)).any fun body => edge satellite body entry

theorem crossing_ok {cd original : TxCall} {code satellite own ret out}
    {pc header base addr entry : Nat} (st : List Nat) (mem : Nat → Nat)
    (h : crossing code satellite pc header base st.length addr entry = true)
    (len : cd.size = header+original.size) (room : header+original.size < W)
    (data : ∀ i, i < original.size → cd.data (header+i) = original.data i)
    (fits : base+32*st.length+original.size < W) (words : ∀ x ∈ st, x < W)
    (pin : cd.chain.codeAt addr = satellite)
    (k : From (EVM.callee cd addr (pack mem base st original) 0 (base+32*st.length+original.size))
      satellite (frame ⟨entry,st,restored mem base⟩ EVM.blank []) (EVM.ended EVM.blank out)) :
    From cd code (frame ⟨pc,st,mem⟩ own ret) (EVM.ended own out) := by
  simp only [crossing,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,DAG.opcode_eq] at h
  obtain ⟨⟨⟨small,plain,known⟩,safe⟩,site,send,⟨op,after⟩,call,⟨same,reply⟩,body,receive,go⟩ := h
  change op = .staticcall at same
  subst op
  obtain ⟨start,mark,send⟩ := cons send
  exact onward (m' := frame ⟨start,st,mem⟩ own ret) (step_next (i := .jumpdest) mark rfl)
    (transfer_ok st mem len room data fits words small plain pin known safe send call reply receive
      (edge_ok go k))

/-- Decode the exact overflow mask emitted for a satellite calldata offset. -/
def shiftOps (header : Nat) : List Instr :=
  [.push header,.add,.dup 1,.push header,.gt,.push 0,.sub,.or]

theorem shiftOps_ok {cd code own ret out header offset pc stop st mem}
    (h : path code pc (shiftOps header) = some stop)
    (k : From cd code (frame ⟨stop,shifted header offset::st,mem⟩ own ret) out) :
    From cd code (frame ⟨pc,offset::st,mem⟩ own ret) out := by
  obtain ⟨a,p,h⟩ := cons h
  obtain ⟨b,q,h⟩ := cons h
  obtain ⟨c,r,h⟩ := cons h
  obtain ⟨d,s,h⟩ := cons h
  obtain ⟨e,t,h⟩ := cons h
  obtain ⟨f,u,h⟩ := cons h
  obtain ⟨g,v,h⟩ := cons h
  obtain ⟨_,w,h⟩ := cons h
  cases h
  let x := wadd header offset
  let y := wlt x header
  refine onward (m' := frame ⟨a,header::offset::st,mem⟩ own ret) (step_next (i := .push header) p rfl) ?_
  refine onward (m' := frame ⟨b,x::st,mem⟩ own ret) (step_next (i := .add) q rfl) ?_
  refine onward (m' := frame ⟨c,x::x::st,mem⟩ own ret) (step_next (i := .dup 1) r rfl) ?_
  refine onward (m' := frame ⟨d,header::x::x::st,mem⟩ own ret) (step_next (i := .push header) s rfl) ?_
  refine onward (m' := frame ⟨e,y::x::st,mem⟩ own ret) (step_next (i := .gt) t rfl) ?_
  refine onward (m' := frame ⟨f,0::y::x::st,mem⟩ own ret) (step_next (i := .push 0) u rfl) ?_
  refine onward (m' := frame ⟨g,wsub 0 y::x::st,mem⟩ own ret)
    (step_next (i := .sub) v (by simp only [execI,Nat.zero_add,wsub,Nat.add_zero,W])) ?_
  exact onward (step_next (i := .or) w rfl) k

def loadOps (header : Nat) := shiftOps header ++ [.cdload]

def copyOps (header : Nat) := .swap 1 :: (shiftOps header ++ [.swap 1,.cdcopy])

/-- The view of the original input at any depth of a chain of pages.
    The immediate caller can change at each crossing. The chain, visible
    bytes and size are relative to the original entry throughout. -/
structure Input (original cd : TxCall) (header : Nat) : Prop where
  real : original.Padded
  chain : cd.chain = original.chain
  size : cd.size = header + original.size
  room : header + original.size < W
  data : ∀ i, i < original.size → cd.data (header+i) = original.data i
  read : ∀ offset, offset < W → ∀ i,
    cd.data ((if header = 0 then offset else shifted header offset) + i) = original.data (offset+i)

theorem Input.root {cd : TxCall} (real : cd.Padded) : Input cd cd 0 :=
  ⟨real,rfl,by simp,by simpa using real.1,by simp,by simp⟩

theorem Input.child {original cd header} (v : Input original cd header)
    (addr base : Nat) (st : List Nat) (mem : Nat → Nat)
    (fits : base+32*st.length+original.size < W) :
    Input original (EVM.callee cd addr (pack mem base st original) 0
      (base+32*st.length+original.size)) (base+32*st.length) := by
  refine ⟨v.real,v.chain,rfl,fits,?_,?_⟩
  · intro i hi
    simp only [EVM.callee,Nat.zero_add,Nat.add_lt_add_iff_left,ite_eq_left hi,
      payload v.real mem base st i hi,Nat.mod_eq_of_lt (v.real.2.1 i)]
  · intro off small i
    have h := at_byte v.real fits (payload v.real mem base st) small addr i
    split
    · rename_i zero
      rw [show shifted (base+32*st.length) off = off by
        rw [zero]
        unfold shifted wadd wsub wlt wor
        change (W + 0 - (if (0+off)%W < 0 then 1 else 0))%W ||| (0+off)%W = off
        rw [Nat.zero_add,Nat.mod_eq_of_lt small,ite_eq_right (Nat.not_lt_zero _),
          Nat.add_zero,Nat.sub_zero,Nat.mod_self,Nat.zero_or]] at h
      exact h
    · exact h

def inputLoad (header : Nat) := if header = 0 then [Instr.cdload] else loadOps header
def inputCopy (header : Nat) := if header = 0 then [Instr.cdcopy] else copyOps header

theorem loadOps_ok {original cd : TxCall} {header code own ret out pc stop offset st mem}
    (v : Input original cd header) (small : offset < W)
    (h : path code pc (inputLoad header) = some stop)
    (k : From cd code (frame ⟨stop,original.word offset::st,mem⟩ own ret) out) :
    From cd code (frame ⟨pc,offset::st,mem⟩ own ret) out := by
  have eq : cd.word (if header = 0 then offset else shifted header offset) = original.word offset := by
    unfold Call.word loadWord
    congr 1
    exact Kernel.bytesAt_congr _ _ _ fun i _ => congrArg (· % 256) (v.read offset small i)
  unfold inputLoad at h
  split at h
  · rename_i z
    rw [ite_eq_left z] at eq
    obtain ⟨_,dec,h⟩ := PackedCall.cons h
    cases h
    rw [← eq] at k
    exact onward (step_next (i := .cdload) dec rfl) k
  · rename_i z
    rw [ite_eq_right z] at eq
    obtain ⟨_,p,q⟩ := append h
    obtain ⟨_,dec,q⟩ := PackedCall.cons q
    cases q
    rw [← eq] at k
    exact shiftOps_ok p (onward (step_next (i := .cdload) dec rfl) k)

theorem copyOps_ok {original cd : TxCall} {header code own ret out pc stop offset dst len st mem}
    (v : Input original cd header) (small : offset < W)
    (h : path code pc (inputCopy header) = some stop)
    (k : From cd code (frame ⟨stop,st,copyData original.data offset dst len mem⟩ own ret) out) :
    From cd code (frame ⟨pc,dst::offset::len::st,mem⟩ own ret) out := by
  have copied : copyData cd.data (if header = 0 then offset else shifted header offset) dst len mem =
      copyData original.data offset dst len mem := by
    funext i
    simp only [copyData,v.read offset small]
  rw [← copied] at k
  unfold inputCopy at h
  split at h
  · rename_i z
    rw [ite_eq_left z] at k
    obtain ⟨_,dec,h⟩ := cons h
    cases h
    exact onward (step_next (i := .cdcopy) dec rfl) k
  · rename_i z
    rw [ite_eq_right z] at k
    obtain ⟨a,p,h⟩ := cons h
    obtain ⟨b,q,h⟩ := append h
    obtain ⟨c,r,h⟩ := cons h
    obtain ⟨_,s,h⟩ := cons h
    cases h
    refine onward (m' := frame ⟨a,offset::dst::len::st,mem⟩ own ret) (step_next (i := .swap 1) p rfl)
      (shiftOps_ok q ?_)
    exact onward (m' := frame ⟨c,dst::shifted header offset::len::st,mem⟩ own ret)
      (step_next (i := .swap 1) r rfl) (onward (step_next (i := .cdcopy) s rfl) k)

end Tarn.Tx.PackedCall
