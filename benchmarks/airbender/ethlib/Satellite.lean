/- `Matching` and `Discipline` for a whole run: the frame of a code that
   `guarded` takes and those of its satellite, which makes no closed call.

   `Hosted` is what stays a premise. It speaks of the state of the chain:
   the satellite's account holds its code at each call, and the transaction
   does not map its address to a precompile, as a simulation may. -/
import Guarded

namespace AirFrame
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32
open Osaka Osaka.Tx

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- The account that the word `sat` names. -/
def account (sat : Nat) : Address := toAddressMasked (BitVec.ofNat 256 sat)

structure Hosted (sat : Nat) (callee : ByteArray) (root z : Evm fork Meter) : Prop where
  map : root.message.txEnv.precompiles (account sat) = none
  code : ∀ ⦃e⦄, Visit root z e z → e.running = true → Sealed e → codeOf e.state (account sat) = .ok callee

variable {sat : Nat} {code front tail : List Nat} {t : Labels} {callee : ByteArray}
  {e c child root z : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter}

/-- A call of the satellite runs its code. -/
theorem hosted_message (at_ : e.stack.val[1]?.map BitVec.toNat = some sat)
    (map : e.message.txEnv.precompiles (account sat) = none) (holds : codeOf e.state (account sat) = .ok callee)
    (plain : delegatedAddress callee = none) (hc : callStep .staticcall e = .ok (.child c msg k)) :
    precompileAddress fork msg = none ∧ msg.code = callee := by
  rcases call_cases hc with ⟨_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨c,msg,k,o,eq,l⟩ <;> cases eq
  have addr : toAddressMasked o.addr = account sat := by
    rw [l.stack] at at_
    have : o.addr.toNat = sat := Option.some.inj at_
    rw [account,← this,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨own,has,way⟩ := l.loads
  rw [addr] at has way
  have own : own = callee := Except.ok.inj (has.symm.trans ((same_code l.held.state _).trans holds))
  subst own
  rcases way with ⟨to,is,_⟩ | ⟨_,to,_⟩
  · refine ⟨?_,is⟩
    unfold precompileAddress
    rw [to,l.around.2,Option.bind_some,map]
  · rw [plain] at to; cases to

section
variable (full : guarded sat code 0 false 0 = true)
  (read : flowCode t false front false false = true) (whole : bytes callee = front ++ tail)
  (plain : delegatedAddress callee = none) (first : Here sat code root) (hosted : Hosted sat callee root z)
include full read whole plain first hosted

/-- Each frame that the run visits is that of the code or one of the satellite. -/
theorem visited {y : Evm fork Meter} (vis : Visit root z e y) (live : e.running = true) :
    (y = z ∧ e.message = root.message ∧ Here sat code e) ∨
    Labelled t false false false front tail false e := by
  induction vis with
  | start => exact .inl ⟨rfl,rfl,first⟩
  | next here running hs _ ih =>
    have reach : Reach _ _ := .next running hs .refl
    rcases ih running with ⟨eq,same,h⟩ | h
    · exact .inl ⟨eq,(reach.keeps (b := account sat)).1.trans same,h.next full running hs (.inl rfl) live⟩
    · exact .inr (h.next read running hs (.inl rfl) live).1
  | resume here running hs body back _ ih =>
    have reach : Reach _ _ := .child running hs body back .refl
    rcases ih running with ⟨eq,same,h⟩ | h
    · exact .inl ⟨eq,(reach.keeps (b := account sat)).1.trans same,
        h.next full running hs (.inr ⟨_,_,_,_,rfl,back⟩) live⟩
    · exact .inr (h.next read running hs (.inr ⟨_,_,_,_,rfl,back⟩) live).1
  | enter here running shut hs body _ _ _ _ ih =>
    rcases ih running with ⟨rfl,same,h⟩ | h
    · rw [call_step shut] at hs
      have is := (hosted_message (h.closed shut).1 (same ▸ hosted.map) (hosted.code here running shut) plain hs).2
      exact .inr ⟨rfl,(congrArg bytes is).trans whole,_,_,read,List.mem_singleton_self _,trivial⟩
    · exact absurd (h.closed shut).1 nofun

theorem disciplined : Discipline root z := by
  intro e y f vis live shut after run zero
  rcases visited full read whole plain first hosted vis live with ⟨rfl,_,h⟩ | h
  · exact h.disciplined live shut after run zero
  · exact absurd (h.closed shut).1 nofun

theorem matching {ch : Chain} {mode : Bool} (ordinary : Precompile.ofAddr sat = none)
    (known : ch.codeAt sat = bytes callee) : Matching ch root z mode := by
  intro e y vis live _
  rcases visited full read whole plain first hosted vis live with ⟨rfl,same,h⟩ | h
  · refine ⟨fun _ _ _ dec => (h.no_copy dec).elim,fun shut c msg k child a hc p _ _ => ?_⟩
    have at_ := (h.closed shut).1
    obtain ⟨none_,is⟩ := hosted_message at_ (same ▸ hosted.map) (hosted.code vis live shut) plain hc
    have addr : a.addr.toNat = sat := by rw [p.stack] at at_; exact Option.some.inj at_
    unfold Target
    rw [addr,ordinary]
    exact ⟨none_,by rw [is]; exact known⟩
  · exact ⟨fun _ _ _ dec => absurd (h.copy_ok dec) nofun,fun shut => absurd (h.closed shut).1 nofun⟩
end

end AirFrame
