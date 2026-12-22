/- Route a word to one of two handlers, then notify the caller n times.
   Both successful arms enter one continuation. The loop has its own
   certificate, independent of the number of iterations. -/
import Test.Tx.Programs
import Test.Tx.Sound
import Tarn.Tx.Normalize

namespace Tarn.Tx.Relay

-- Calldata words are count, route flag, primary address, alternate address.
-- The loop is laid out first so both edges to its head are backward JUMPs.
def sendWord (target : List Nat) : List Nat :=
  [0x5f,0x5f,0x60,32,0x5f,0x5f] ++ target ++ [0x5f,0x19,0xf1]

def body := sendWord [0x33] ++ [0x50,0x60,1,0x90,0x03,0x60,3,0x56]
def exitPC := 3 + 6 + body.length
def loopCode := [0x5b,0x80,0x15,0x60,exitPC,0x57] ++ body ++
  [0x5b,0x5f,0x5f,0x5d,0x3d,0x5f,0x52,0x60,32,0x5f,0xf3]

-- Keep count live on the stack, stage a write and an event before routing.
def setup : List Nat := [0x5b,0x5f,0x35,0x80,0x60,7,0x55,0x60,1,0x5f,0x5d,
  0x80,0x5f,0x52,0x60,32,0x5f,0xa0]
def forkPC := 3 + loopCode.length + setup.length
def route (offset dest : Nat) :=
  sendWord ([0x60,offset,0x35] ++ narrowAddress) ++ [0x60,dest,0x57] ++ abortCode
def alternatePC := forkPC + 7 + (route 64 0).length
def joinPC := alternatePC + 1 + (route 96 0).length

def code : List Nat :=
  [0x60,3 + loopCode.length,0x56] ++ loopCode ++ setup ++
  [0x5b,0x60,32,0x35,0x60,alternatePC,0x57] ++ route 64 joinPC ++
  [0x5b] ++ route 96 joinPC ++
  [0x5b,0x60,32,0x3d,0x14,0x60,joinPC + 12,0x57] ++ abortCode ++
  [0x5b,0x60,3,0x56]

def payload := Mem.store .empty 0 (.arg 0)
def pending := SymStore.log (.temp (.slot .init (.lit 7) (.arg 0)) (.lit 0) (.lit 1)) [] (.arg 0)
def fork : Frame := ⟨forkPC, [.arg 0], payload, pending, 0⟩
def joined : Frame := ⟨joinPC, [.arg 0], payload, .root 1, 1⟩
def arm (offset : Nat) : Plan :=
  .calls pending (.low160 (.arg offset)) (.lit 0) (W-1) { mem := payload, len := 32 } .revert .join
def diamond : Plan := .branch (.arg 32) (arm 64) (arm 96)
def continuation : Plan :=
  .branch (.eq (.size 1) (.lit 32)) .revert (.back { joined with pc := 3 })

def dispatch : Segments :=
  .link entry 18 (.write (.write (.write .join))) <|
  .link fork 26 diamond <|
  .last joined 12 continuation

-- The invariant reinstantiates the head with the actual latest Own and
-- returndata. No value from an earlier iteration is used except calldata.
def headFrame : Frame := ⟨3, [.count], payload, .root 1, 1⟩
def back (gen : Nat) : Plan :=
  .back ⟨3, [.sub .count (.lit 1)], payload, .root gen, 2⟩
def notify : Plan := .calls (.root 1) .caller (.lit 0) (W-1)
  { retId := 1, mem := payload, len := 32 } (back 1) (back 2)
def loopPath : Segments :=
  .link headFrame 24 (.branch (.zero .count) notify .join) <|
  .last { headFrame with pc := exitPC } 12
    (.write (.ret (.temp (.root 1) (.lit 0) (.lit 0)) (some (.size 1))))

theorem dispatch_checked : checkSegments code dispatch = true := by
  tx_check_segments dispatch

theorem loop_checked : checkSegments code loopPath = true := by
  tx_check_segments loopPath

def message (cd : TxCall) := bytesOf 32 (cd.toCall 0 % W)

def notifications (cd : TxCall) : Nat → Own → List Nat → Run
  | 0, s, d => if cd.static then .halts else .pure [d.length % W] (s.tstore 0 0)
  | n+1, s, _ => .ask (.call cd.sender 0 (W-1) (message cd)) s fun
    | .failed d => notifications cd n s d
    | .ok d w added => notifications cd n (s.afterCall w added) d

def resumeLoop (cd : TxCall) : Tail :=
  fun m => notifications cd (m.stack.headD 0) m.own m.ret

theorem notifications_sound (cd : TxCall) (n : Nat) (s : Own) (d : List Nat) (hn : n < W) :
    EVM.From cd code ⟨3, [n], storeWord (fun _ => 0) 0 (cd.toCall 0), s, d⟩
      (notifications cd n s d) := by
  induction n generalizing s d with
  | zero =>
    rw [notifications, ← Nat.mod_mod d.length W]
    apply checkSegments_sound loop_checked (resumeLoop cd) (Env.start cd s 0 d)
      (by simp [loopPath, Segments.Ready, Plan.Ready, Plan.Needs, Sym.den, Env.start])
  | succ n ih =>
    have small := Nat.mod_eq_of_lt (show n < W by omega)
    have h := checkSegments_sound loop_checked (resumeLoop cd) (Env.start cd s (n+1) d)
      (by simp [loopPath, Segments.Ready, Plan.Needs, Sym.den, notify, back, Frame.den, EVM.frame,
        Mem.den, payload, SymStore.den, SymStore.gen, Env.start, Env.reply, Env.success,
        resumeLoop, small, ih _ _ (by omega)])
    rw [notifications]
    simp [loopPath, Segments.start, Segments.den, headFrame, Frame.den, EVM.frame, Plan.eval,
      notify, back, resumeLoop, Env.start, Env.reply, Env.success, payload, Mem.den,
      Sym.den, SymStore.den, SymStore.gen, small, Input.den, Kernel.bytesAt_word,
      Kernel.loadWord_store_same, message, TxCall.sender] at h ⊢
    refine Eq.mp (congrArg (EVM.From cd code _) ?_) h
    apply congrArg (RunWith.ask _ _)
    funext r
    cases r <;> rfl

def relay (cd : TxCall) (s : Own) : Run :=
  if cd.static then .halts else
  let target := cd.toCall (if cd.toCall 32 = 0 then 64 else 96)
  let staged := ((s.sstore 7 (cd.toCall 0)).tstore 0 1).emit ⟨[], message cd⟩
  .ask (.call (target % 2^160) 0 (W-1) (message cd)) staged fun
    | .failed _ => .reverts []
    | .ok d w added => if d.length % W = 32 then notifications cd (cd.toCall 0) (staged.afterCall w added) d else .reverts []

end Tarn.Tx.Relay
