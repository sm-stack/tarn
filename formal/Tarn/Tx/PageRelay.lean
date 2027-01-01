/- A direct-jump page can carry arbitrary table data. Use the same
   prologue, memory transport and reply proofs as the ordinary relay.
   Only the justification of the closed call changes. -/
import Tarn.Tx.Direct
import Tarn.Tx.PageCheck

namespace Tarn.Tx.PackedCall.Relay
open EVM (From frame fetch start blank closed segment)

/-- A terminal satellite is run against a blank account. The caller
    returns its outcome while retaining its own account. -/
private theorem tail {cd : TxCall} {code satellite : List Nat} {own : Own}
    {pc after target addr len : Nat} {mem : Nat → Nat} {ret : List Nat} {out : Outcome}
    (call : fetch code pc = some (.staticcall,after))
    (small : addr < 2^160) (plain : Precompile.ofAddr addr = none)
    (pin : cd.chain.codeAt addr = satellite) (known : satellite ≠ [])
    {limit} (safe : EVM.Direct.scan limit satellite 0 0 false = true)
    (runs : Runs (EVM.callee cd addr mem 0 len) EVM.blank satellite (EVM.ended EVM.blank out))
    (relayOk : checked code after target = true) :
    From cd code (frame ⟨pc,[W-1,addr,0,len,0,0],mem⟩ own ret) (EVM.ended own out) := by
  have shape := EVM.From.shaped (EVM.start_words _) runs
  have via (ok : Bool) (d : List Nat)
      (answer : EVM.answer (EVM.ended EVM.blank out) = some (ok,d))
      (same : (if ok then output (replyBytes d) own else .reverts (replyBytes d)) =
        EVM.ended own out) :
      From cd code (frame ⟨pc,[W-1,addr,0,len,0,0],mem⟩ own ret) (EVM.ended own out) := by
    rw [← same]
    obtain ⟨n,run⟩ := EVM.Direct.closed_of_runs safe runs answer
    let k := fun b : Bool × List Nat => frame ⟨after,[if b.1 then 1 else 0],
      EVM.writeReply mem 0 0 b.2⟩ own b.2
    have step : EVM.step cd code (frame ⟨pc,[W-1,addr,0,len,0,0],mem⟩ own ret) =
        .invoke (EVM.callee cd addr mem 0 len) satellite k := by
      cases satellite with
      | nil => contradiction
      | cons => simp only [EVM.step,frame,call,EVM.execute,ite_eq_right (Nat.not_le.mpr small),
          ne_eq,not_true_eq_false,ite_false,plain,pin,k]
    have reply : From cd code (k (ok,d))
        (if ok then output (replyBytes d) own else .reverts (replyBytes d)) :=
      checked_ok relayOk _ ok d
    have lift {j b} (t : segment cd code j (k (ok,d)) = some b) :
        segment cd code (n+j+1) (frame ⟨pc,[W-1,addr,0,len,0,0],mem⟩ own ret) = some b := by
      rw [segment,step]
      dsimp only
      rw [EVM.closed_more n j _ _ _ _ run,Nat.add_comm n j]
      exact EVM.segment_more j n _ _ _ _ t
    rw [same] at reply ⊢
    cases out <;> obtain ⟨_,h⟩ := reply <;> exact ⟨_,lift h⟩
  cases out with
  | returns ws =>
    obtain ⟨short,words⟩ := shape
    apply via true (wordsBytes ws) (by rw [EVM.ended,EVM.answer,Kernel.flatMap_wordBytes])
    rw [replyBytes_same (by rw [wordsBytes_length]; exact short) (wordsBytes_lt ws),output_words words]
    rfl
  | raw d =>
    obtain ⟨short,odd,bytes⟩ := shape
    apply via true d rfl
    rw [replyBytes_same short bytes,output,ite_eq_right odd]
    rfl
  | reverts d =>
    obtain ⟨short,bytes⟩ := shape
    apply via false d rfl
    rw [replyBytes_same short bytes]
    rfl

def check (s : Page) (limit : Nat) (l : Line) : Bool :=
  match l.rule with
  | .send => s.target.any fun t =>
    let x := l.point
    decide (0 < s.base ∧ x.depth = some t.height ∧ x.pc = t.entry.pc ∧
      t.addr < 2^160 ∧ Precompile.ofAddr t.addr = none ∧ t.code ≠ []) &&
    EVM.Direct.scan limit t.code 0 0 false &&
    (path s.page x.pos (.jumpdest :: prepare s.header s.base t.height t.addr)).any fun site =>
      (DAG.opcode s.page site).any fun (op,after) =>
        decide (op = .staticcall) && checked s.page after (after+11) &&
        (path t.code 0 (prologue s.base t.height)).any fun body => edge t.code body t.entry.pos
  | _ => false

theorem sound {s : Page} {limit} {cd : TxCall} (ready : s.ready cd)
    (l : Line) (ok : check s limit l = true) :
    Valid (s.image cd) (fun x => s.plan.member x = true) l.point := by
  unfold check at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,DAG.opcode_eq] at ok
  obtain ⟨t,ht,⟨⟨pos,depth,pc,small,plain,known⟩,safe⟩,site,send,⟨op,after⟩,call,
    ⟨same,reply⟩,body,receive,go⟩ := ok
  change op = .staticcall at same
  subst op
  obtain ⟨start,mark,send⟩ := cons send
  obtain ⟨pin,fits,suffix⟩ := ready.2.2 t ht
  intro n _ current owner own st mem out input _ len words within run
  have height := len _ depth
  change Input cd current s.header at input
  change cd.chain.codeAt t.addr = t.code at pin
  change s.base + 32*t.height + cd.size < W at fits
  rw [← height] at send receive fits
  refine onward (m' := frame ⟨start,st,mem⟩ own []) (step_next (i := .jumpdest) mark rfl)
    (prepare_ok st mem input.size input.room input.data fits send
      (tail call small plain (by rwa [input.chain] : current.chain.codeAt t.addr = t.code)
        known safe ?_ reply))
  let payload := {current with data := cd.data, size := cd.size}
  refine prologue_ok (cd := payload) (addr := t.addr) st mem words receive (edge_ok go ?_)
  change Within s.base mem at within
  rw [within.restore]
  have data := input.child t.addr s.base st mem fits
  rw [← height] at suffix
  dsimp only [Page.image] at suffix
  rw [pc] at run
  exact suffix n data (by intro eq; dsimp at eq; exfalso; omega) (by simp) words within run

/-- The ordinary page checks cover the prefix. The direct relay must
    account for exactly the last line, including its original Point. -/
def Covered (s : Page) (limit : Nat) : Prop :=
  ∃ n, s.plan.count = n+1 ∧ s.plan.range s.check 0 n = true ∧
    s.plan.range (check s limit) n 1 = true

private theorem extend {p : Plan} {a b : Line → Bool} {n start}
    (imp : ∀ l, a l = true → b l = true) (h : p.range a start n = true) :
    p.range b start n = true := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [Plan.range,Bool.and_eq_true,Option.any_eq_true] at h ⊢
    obtain ⟨⟨l,get,ok⟩,tail⟩ := h
    exact ⟨⟨l,get,imp l ok⟩,ih tail⟩

theorem runs {s : Page} {limit} {cd : TxCall} {x : Point} (ready : s.ready cd)
    (all : Covered s limit) (start : s.plan.member x = true) :
    ∀ n, At (s.image cd) x n := by
  obtain ⟨n,count,prior,last⟩ := all
  refine Plan.complete (test := fun l => s.check l || check s limit l) ?_ ?_ start
  · intro l h
    exact (Bool.or_eq_true_iff.mp h).elim (Page.sound ready l) (sound ready l)
  · rw [count]
    refine Plan.range_add (m := n) (n := 1) (extend (fun _ h => by rw [h]; exact rfl) prior) ?_
    rw [Nat.zero_add]
    exact extend (fun _ h => by simp only [h,Bool.or_true]) last

end Tarn.Tx.PackedCall.Relay
