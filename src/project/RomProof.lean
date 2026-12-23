-- `runs_of_pins` for one ROM. Its first byte is STOP, which no stock run
-- passes, so a call of it fails and its bytes need no `copiesKnown`: data
-- there may look like an EXTCODECOPY.
namespace Rom
open _root_.Tarn _root_.Tarn.EVM
open _root_.Tarn.Tx (TxCall Own)

theorem idle (code : List Nat) (first : code.headD 0 = 0) (cd : Call) :
    ∀ n, Served cd code n ⟨0,[],fun _ => 0⟩
  | 0 => trivial
  | n+1 => by
    have none_ : Tarn.decode (Tarn.drop 0 code) = none := by
      cases code with
      | nil => rfl
      | cons op rest => cases first; rfl
    refine ⟨fun _ d => (nomatch none_.symm.trans d),?_⟩
    unfold Tarn.step
    rw [none_]
    trivial

theorem backed (ch : Chain) (code : List Nat) (cd : Call) (chain : cd.chain = ch) (m : Tarn.Machine)
    (here : Here (knows ch) code m) : BackedStep cd code m := by
  intro k d a top
  obtain ⟨pushed,scan,known⟩ := here
  rw [drop_eq] at d
  cases s : code.drop m.pc with
  | nil => rw [s] at d; cases d
  | cons op rest =>
    rw [s] at d scan
    cases (decode_shape d).2.2.2 rfl
    cases pushed with
    | false => rw [copies_cons,Bool.and_eq_true] at scan; cases scan.1
    | true =>
      obtain ⟨v,st,e,k⟩ := known rfl
      rw [e] at top; cases top
      rw [chain]
      exact (Bool.not_eq_true' _).mp k

theorem served (ch : Chain) (idles : ∀ a, (ch.codeAt a).headD 0 = 0) (code : List Nat)
    (ok : copiesKnown (knows ch) code = true) (cd : Call) (chain : cd.chain = ch) :
    ∀ (n : Nat) (m : Tarn.Machine), Here (knows ch) code m → Served cd code n m
  | 0, _, _ => trivial
  | n+1, m, here => by
    refine ⟨backed ch code cd chain m here,?_⟩
    cases s : Tarn.step cd code m with
    | done | fail => trivial
    | next m' =>
      unfold Tarn.step at s
      split at s
      · rename_i d
        exact served ch idles code ok cd chain n m' (here.on ok d (goes s))
      · cases s
    | invoke input target k =>
      unfold Tarn.step at s
      split at s
      · rename_i d
        obtain ⟨⟨a,rfl⟩,_⟩ := invokes s
        obtain ⟨rfl,back⟩ := calls_back s
        exact ⟨idle _ (by rw [chain]; exact idles a) input n,fun out _ =>
          served ch idles code ok cd chain n (k out) (here.on ok d (.inr ⟨back out,nofun,nofun,nofun,nofun⟩))⟩
      · cases s

theorem runs {code rom : List Nat} {addr : Nat} {F : Call → Outcome} (first : rom.headD 0 = 0)
    (root : copiesKnown (Pins.has [(addr,rom)]) code = true)
    (stock : ∀ cd : Call, cd.chain.codeAt addr = rom → Tarn.Runs cd code (F cd))
    (cd : TxCall) (pin : cd.chain.codeAt addr = rom) (own : Own) :
    EVM.Runs cd own code (ended own (F cd.toCall)) := by
  let l : Pins := [(addr,rom)]
  have at_ (a : Nat) : l.codeAt a = [] ∨ (a = addr ∧ l.codeAt a = rom) :=
    (l.found a).imp_right fun mem => Prod.mk.inj (List.mem_singleton.mp mem)
  have ext : Extends (l.on cd.chain) cd.chain := by
    refine ⟨rfl,rfl,fun a some_ => ?_⟩
    rcases at_ a with none | ⟨e,is⟩
    · exact absurd none some_
    · exact (e ▸ pin).trans is.symm
  have idles (a : Nat) : (l.codeAt a).headD 0 = 0 := by
    rcases at_ a with none | ⟨_,is⟩
    · rw [none]; rfl
    · rw [is]; exact first
  have served (n : Nat) : Served (onChain cd (l.on cd.chain)).toCall code n ⟨0,[],fun _ => 0⟩ :=
    Rom.served (l.on cd.chain) idles code root _ rfl n _ ⟨false,root,nofun⟩
  have self : l.codeAt addr = rom := by
    have found : l.find? (fun p => p.1 == addr) = some (addr,rom) := List.find?_cons_of_pos (Nat.beq_refl addr)
    rw [Pins.codeAt,found]; rfl
  have small := stock (onChain cd (l.on cd.chain)).toCall self
  have once : F (onChain cd (l.on cd.chain)).toCall = F cd.toCall := by
    obtain ⟨fuel,h⟩ := small
    exact ends_once ⟨fuel,exec_mono cd.chain fuel _ code _ _ ext (served fuel) h⟩ (stock cd.toCall pin)
  have run := lift_runs small own served
  rw [once] at run
  exact run.mono ext (by cases F cd.toCall <;> trivial)
end Rom
