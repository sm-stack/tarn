/- Relocate a straight span between ordered control, table and calldata
   operations. Compare decoded instructions so that changing a PUSH width
   does not change which operation is proved. -/
import Tarn.Tx.Prefix

namespace Tarn.Tx.PackedCall
open EVM (From frame)

/-- Instructions independent of the account, input, layout and call value.
    KECCAK uses the chain shared by the caller and all its satellites. -/
def stationary : Instr → Bool
  | .staticcall | .extcodecopy | .codecopy | .cdload | .cdsize | .cdcopy
  | .mstore | .mstore8 | .mcopy | .callvalue | .jump | .jumpi | .ret | .revert => false
  | _ => true

/-- The same fallthrough instructions occur in both images. A transfer
    stub, if needed, comes after the last instruction of the span. -/
def straight (code page : List Nat) (pc p next dest : Nat) (ops : List Instr) : Bool :=
  ops.all stationary && decide (path code pc ops = some next) &&
    (path page p ops).any fun stop => edge page stop dest

/-- Height after an instruction that the span checker accepts. A
    terminating execution supplies the stack operands for each step. -/
def height (n : Nat) : Instr → Nat
  | .push _ | .dup _ => n+1
  | .addmod | .mulmod => n-2
  | .not | .iszero | .clz | .swap _ | .jumpdest | .mload => n
  | _ => n-1

private theorem set_length (xs : List Nat) (i a : Nat) : (setN xs i a).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [setN,ih]

private theorem placed {original cd : TxCall} {i : Instr}
    (same : original.chain = cd.chain) (ok : stationary i = true)
    (code page : List Nat) (pc p next q : Nat) (st : List Nat) (mem : Nat → Nat) :
    execI original.toCall code i next ⟨pc,st,mem⟩ = .fail ∨
    ∃ st', execI original.toCall code i next ⟨pc,st,mem⟩ = .next ⟨next,st',mem⟩ ∧
      execI cd.toCall page i q ⟨p,st,mem⟩ = .next ⟨q,st',mem⟩ ∧
      st'.length = height st.length i := by
  cases i <;> try contradiction
  all_goals
    simp only [execI,same,dupN,swapN]
    repeat' first | exact Or.inl rfl | exact Or.inr ⟨_,rfl,rfl,rfl⟩ | split
  all_goals
    rename_i h
    repeat' split at h <;> try contradiction
    all_goals cases h; exact Or.inr ⟨_,rfl,rfl,by simp [height,set_length]⟩

/-- A span in the flat execution consumes exactly one unit of fuel for
    each instruction. Its continuation may have a different fuel, account,
    and outcome in the packed execution. -/
theorem straight_ok {original cd : TxCall} {code page own ret out owner buffer result next dest}
    (same : original.chain = cd.chain) (ops : List Instr) {pc p st mem fuel}
    (ok : straight code page pc p next dest ops = true)
    (run : EVM.segment original code fuel (frame ⟨pc,st,mem⟩ owner buffer) = some (.done result))
    (words : ∀ x ∈ st, x < W)
    (k : ∀ st', st'.length = ops.foldl height st.length → (∀ x ∈ st', x < W) →
      EVM.segment original code (fuel-ops.length)
      (frame ⟨next,st',mem⟩ owner buffer) = some (.done result) →
      From cd page (frame ⟨dest,st',mem⟩ own ret) out) :
    From cd page (frame ⟨p,st,mem⟩ own ret) out := by
  induction ops generalizing pc p st fuel with
  | nil =>
    simp only [straight,path,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq,Option.any_some] at ok
    obtain ⟨⟨_,rfl⟩,go⟩ := ok
    exact edge_ok go (k st rfl words run)
  | cons i ops ih =>
    simp only [straight,Bool.and_eq_true,List.all_cons,decide_eq_true_eq,Option.any_eq_true] at ok
    obtain ⟨⟨⟨plain,rest⟩,src⟩,stop,dst,go⟩ := ok
    obtain ⟨a,here,src⟩ := PackedCall.cons src
    obtain ⟨b,there,dst⟩ := PackedCall.cons dst
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have closed : i ≠ .staticcall ∧ i ≠ .extcodecopy := by
        constructor <;> intro eq <;> subst i <;> contradiction
      rw [EVM.segment,EVM.step,show EVM.fetch code (frame ⟨pc,st,mem⟩ owner buffer).pc = _ from here] at run
      dsimp only at run
      rcases placed same plain code page pc p a b st mem with fail | ⟨st',left,right,len⟩
      · have stuck := EVM.base_step original code (frame ⟨pc,st,mem⟩ owner buffer) a i (by
          unfold EVM.Opens
          split
          · exact absurd rfl closed.1
          · exact absurd rfl closed.2
          · exact id)
        change EVM.Agrees owner _ (execI original.toCall code i a ⟨pc,st,mem⟩) _ at stuck
        rw [fail] at stuck
        rw [show EVM.execute _ _ _ _ _ = .stuck from stuck] at run
        contradiction
      · rw [stock_next left owner buffer closed] at run
        have bounded := EVM.step_words original code (frame ⟨pc,st,mem⟩ owner buffer) words
        rw [step_next here left closed] at bounded
        refine onward (step_next there right closed) (ih ?_ run bounded ?_)
        · simp only [straight,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true]
          exact ⟨⟨rest,src⟩,stop,dst,go⟩
        · simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub,List.foldl_cons,len] using k

private def pageRead (page : List Nat) (p start : Nat) : Option Nat → Option Nat
  | some addr => tableRead page p start addr
  | none => path page p [.push start,.add,.push 0,.codecopy]

/-- The page-local copy reads the same 32 bytes even when the last
    window straddles the end of the source table. -/
private theorem localRead_ok {cd : TxCall} {page code own ret out}
    {base dest len offset pc stop st mem}
    (h : path page pc [.push dest,.add,.push 0,.codecopy] = some stop)
    (ok : tableAt code page base dest len = true) (inBounds : offset < len)
    (fits : dest + len ≤ W)
    (k : From cd page (frame ⟨stop,st,copyCode code (base+offset) 0 32 mem⟩ own ret) out) :
    From cd page (frame ⟨pc,offset::32::st,mem⟩ own ret) out := by
  obtain ⟨a,p,h⟩ := cons h
  obtain ⟨b,q,h⟩ := cons h
  obtain ⟨c,r,h⟩ := cons h
  obtain ⟨_,s,h⟩ := cons h
  cases h
  let off := dest + offset
  have sum : (dest + offset) % W = off := Nat.mod_eq_of_lt (by omega)
  refine onward (m' := frame ⟨a,dest::offset::32::st,mem⟩ own ret) (step_next (i := .push dest) p rfl) ?_
  refine onward (m' := frame ⟨b,off::32::st,mem⟩ own ret) (step_next (i := .add) q (by simp only [execI,sum])) ?_
  refine onward (m' := frame ⟨c,0::off::32::st,mem⟩ own ret) (step_next (i := .push 0) r rfl) ?_
  refine onward (m' := frame ⟨stop,st,copyCode page off 0 32 mem⟩ own ret) (step_next (i := .codecopy) s rfl) ?_
  rw [← tableAt_ok ok inBounds] at k
  exact k

def tableSource (cd : TxCall) (page : List Nat) : Option Nat → List Nat
  | some addr => cd.chain.codeAt addr
  | none => page

/-- Check the flat table guards, the entire copy on each side and the
    bytes of the selected image, including the final scratch window. -/
def packedRead (code page data : List Nat) (pc p next dest base start upper : Nat) (addr : Option Nat) : Bool :=
  decide (base + upper < W ∧ start + upper < W ∧ addr.getD 0 < 2^160 ∧ data ≠ []) &&
    tableAt code data base start (upper+1) &&
    (path code pc (Test.ceiling.ops 1 upper)).any fun m =>
      (path code m (Test.equal.ops 2 32)).any fun n =>
        decide (path code n [.push base,.add,.push 0,.codecopy] = some next) &&
          (pageRead page p start addr).any fun stop => edge page stop dest

/-- The packed program needs no assumption on the table index or the
    copy length. They follow from the terminating ordered execution. -/
theorem packedRead_ok {original cd : TxCall} {code page data own ret out owner buffer result}
    {pc p next dest base start upper addr st mem fuel}
    (invalid : EVM.isDest code 0 = false)
    (pin : tableSource cd page addr = data)
    (ok : packedRead code page data pc p next dest base start upper addr = true)
    (run : EVM.segment original code fuel (frame ⟨pc,st,mem⟩ owner buffer) = some (.done result))
    {limitBytes : Nat} (within : Within limitBytes mem) (fits : 32 ≤ limitBytes)
    (k : ∀ st' mem', st' = st.drop 2 → Within limitBytes mem' →
      EVM.segment original code (fuel-14)
      (frame ⟨next,st',mem'⟩ owner buffer) = some (.done result) →
      From cd page (frame ⟨dest,st',mem'⟩ own ret) out) :
    From cd page (frame ⟨p,st,mem⟩ own ret) out := by
  simp only [packedRead,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨flat,room,small,known⟩,bytes⟩,m,range,n,size,ops,stop,read,go⟩ := ok
  obtain ⟨⟨offset,loc,limit⟩,r⟩ := Test.extract invalid range run
  obtain ⟨⟨length,slot,same⟩,r⟩ := Test.extract invalid size r
  change length = 32 at same
  change offset ≤ upper at limit
  subst length
  match st with
  | [] => contradiction
  | [_] => contradiction
  | x::y::rest =>
    cases loc
    cases slot
    obtain ⟨a,u,ops⟩ := cons ops
    obtain ⟨b,v,ops⟩ := cons ops
    obtain ⟨c,w,ops⟩ := cons ops
    obtain ⟨_,copy,ops⟩ := cons ops
    cases ops
    have r := advance (m' := frame ⟨a,base::offset::32::rest,mem⟩ owner buffer)
      (step_next (i := .push base) u rfl) r
    have r := advance (m' := frame ⟨b,(base+offset)::32::rest,mem⟩ owner buffer)
      (step_next (i := .add) v (by simp only [execI,Nat.mod_eq_of_lt (by omega : base+offset < W)])) r
    have r := advance (m' := frame ⟨c,0::(base+offset)::32::rest,mem⟩ owner buffer)
      (step_next (i := .push 0) w rfl) r
    have r := advance (m' := frame ⟨next,rest,copyCode code (base+offset) 0 32 mem⟩ owner buffer)
      (step_next (i := .codecopy) copy rfl) r
    rw [show fuel-5-5-1-1-1-1 = fuel-14 by omega] at r
    have cont := edge_ok go (k _ _ rfl (within.table fits _ _) r)
    cases addr with
    | some addr => exact tableRead_ok read bytes (by omega) (by omega) small pin known cont
    | none =>
      change page = data at pin
      subst data
      exact localRead_ok read bytes (by omega) (by omega) cont

end Tarn.Tx.PackedCall
