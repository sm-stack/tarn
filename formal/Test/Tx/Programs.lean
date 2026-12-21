/- Hand-assembled runtimes and independent symbolic certificates.
   The batch certificate covers one trip, ending at a checked JUMP. -/
import Test.Tx.Check

namespace Tarn.Tx

-- Expose only the list of cuts. Each decision gets one local walk.
macro "tx_check_segments " path:ident : tactic =>
  `(tactic| (
    simp only [checkSegments, $path:term, checkFrom, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel))

def entry : Frame := { pc := 0 }

def abortCode : List Nat := [0x5b, 0x5f, 0x5f, 0xfd]

-- Solidity mapping at slot zero. Start with key on top of the stack.
def balanceKey : List Nat := [0x5f,0x60,32,0x52,0x5f,0x52,0x60,64,0x5f,0x20]

def transferCode : List Nat :=
  let guardBalance := [0x60,32,0x35,0x33] ++ balanceKey ++ [0x54,0x81,0x81,0x10]
  let debit := [0x03,0x33] ++ balanceKey ++ [0x55]
  let receiver := [0x5f,0x35] ++ balanceKey
  -- Read after the debit. Abort if the wrapped sum is less than the amount.
  let credit := receiver ++ [0x54,0x60,32,0x35,0x01,0x80,0x60,32,0x35,0x90,0x10]
  let finish := receiver ++ [
    0x55,0x60,32,0x35,0x5f,0x52,                -- SSTORE, event data
    0x5f,0x35,0x33,0x60,1,0x60,32,0x5f,0xa3,   -- LOG3
    0x60,1,0x5f,0x52,0x60,32,0x5f,0xf3]         -- return 1
  let fail := guardBalance.length + debit.length + credit.length + finish.length + 6
  let guard := [0x60,fail,0x57]
  guardBalance ++ guard ++ debit ++ credit ++ guard ++ finish ++ abortCode

def transferPlan : Plan :=
  let src := Sym.hash .caller (.lit 0)
  let dst := Sym.hash (.arg 0) (.lit 0)
  let bal := Sym.slot 0 src
  let amt := Sym.arg 32
  let debit := SymStore.slot .init src (.sub bal amt)
  let sum := Sym.add amt (debit.load false dst)
  let final := (debit.slot dst sum).log [.lit 1, .caller, .arg 0] amt
  let credit := Plan.branch (.lt sum amt) (.write (.write (.ret final (some (.lit 1))))) .revert
  .branch (.lt bal amt) (.write credit) .revert

-- Recompute both destinations even for shortened mutation tests.
def withdrawWith (lock debit : List Nat) : List Nat :=
  let guardLock := [0x5f,0x5c]
  let guardBalance := [0x5f,0x35,0x33,0x54,0x81,0x81,0x10]
  let pay := [0x5f,0x5f,0x5f,0x5f, 0x5f,0x35, 0x33,0x5f,0x19,0xf1]
  let fail := guardLock.length + lock.length + guardBalance.length +
    debit.length + pay.length + 9 -- three PUSH1/JUMPI pairs
  let guard := [0x60,fail,0x57]
  guardLock ++ guard ++ lock ++ guardBalance ++ guard ++ debit ++ pay ++
    [0x60,fail + abortCode.length,0x57] ++ abortCode ++
    [0x5b,0x5f,0x5f,0x5d,0x5f,0x5f,0xf3]

def acquire : List Nat := [0x60,1,0x5f,0x5d]
def subtract : List Nat := [0x03,0x33,0x55]
def withdrawCode := withdrawWith acquire subtract

def release (s : SymStore) : Plan := .write (.ret (s.temp (.lit 0) (.lit 0)) none)

def withdrawPlanWith (remaining : Sym) : Plan :=
  let locked := SymStore.temp .init (.lit 0) (.lit 1)
  let debit := locked.slot .caller remaining
  let pay := Plan.calls debit .caller (.arg 0) (W-1) {} .revert (release (.root 1))
  .branch (.temp 0 (.lit 0))
    (.write (.branch (.lt (.slot 0 .caller) (.arg 0)) (.write pay) .revert)) .revert

def withdrawPlan := withdrawPlanWith (.sub (.slot 0 .caller) (.arg 0))

def loopHead : Frame := { pc := 2, stack := [.count] }

def batchCode : List Nat :=
  let head := [0x5f,0x35, 0x5b,0x80,0x15]
  let body := [
    0x5f,0x5f,0x5f,0x5f,0x5f,0x33,0x5f,0x19,0xf1,0x50, -- CALL, POP
    0x60,1,0x90,0x03, 0x60,2,0x56]                      -- n - 1, JUMP
  head ++ [0x60,head.length + 3 + body.length,0x57] ++ body ++
    [0x5b,0x5f,0x5f,0xf3]

def batchPlan := countedPlan 2 .caller

-- Jump past REVERT when the top word is nonzero.
def requireTop (code : List Nat) : List Nat :=
  code ++ [0x60,code.length + 3 + abortCode.length,0x57] ++ abortCode ++ [0x5b]

-- Dynamic targets are explicitly narrowed before either call opcode.
def narrowAddress : List Nat := [0x73] ++ List.replicate 20 0xff ++ [0x16]

def deltaWith (afterRead : List Nat) : List Nat :=
  let pay := [
    0x30,0x54,                                    -- keep before on stack
    0x60,32,0x35,0x60,32,0x52,0x30,0x5f,0x52,    -- input [self, amount]
    0x60,32,0x5f,0x60,64,0x5f,0x5f,0x5f,0x35] ++ narrowAddress ++ [0x5f,0x19,0xf1]
  let sized := requireTop (requireTop pay ++ [0x60,32,0x3d,0x14])
  let accepted := requireTop (sized ++ [0x60,1,0x5f,0x51,0x14])
  accepted ++ afterRead ++ [0x03,0x5f,0x52,0x60,32,0x5f,0xf3]

def deltaCode := deltaWith [0x30,0x54]

def deltaInput := Mem.store (.store .empty 32 (.arg 32)) 0 .address

def deltaEnd : Plan :=
  let answer := Sym.read (deltaInput.copy 1 0 0 32) 0
  let delta := Sym.sub (.slot 1 .address) (.slot 0 .address)
  let accepted := Plan.branch (.eq answer (.lit 1)) .revert (.ret (.root 1) (some delta))
  .branch (.eq (.size 1) (.lit 32)) .revert accepted

def deltaRequest (success : Plan) :=
  Plan.calls .init (.low160 (.arg 0)) (.lit 0) (W-1) {mem := deltaInput, len := 64} .revert success

def deltaPlan := deltaRequest deltaEnd

-- The success JUMPDEST carries a generation-zero balance and the new
-- output window. The next SLOAD must use the generation-one world.
-- The failure arm needs 27 steps including the final REVERT.
def deltaPath : Segments :=
  let next := Frame.mk (30 + narrowAddress.length) [.slot 0 .address] (deltaInput.copy 1 0 0 32) (.root 1) 1
  .link entry 27 (deltaRequest .join) (.last next 24 deltaEnd)

theorem delta_segments_checked : checkSegments deltaCode deltaPath = true := by
  tx_check_segments deltaPath

-- An open STATICCALL (gas W - 2) with no output window. Return bytes [1,33) of either
-- success or revert data. A short response causes an exceptional halt.
def copyCode : List Nat := [
  0x5f,0x5f,0x5f,0x5f,0x5f,0x35] ++ narrowAddress ++ [0x60,1,0x19,0xfa,0x50,
  0x60,32,0x60,1,0x60,32,0x3e,0x60,32,0x51,0x5f,0x52,0x60,32,0x5f,0xf3]

def copyPlan : Plan :=
  let out := Sym.read (.copy .empty 1 32 1 32) 32
  let read := Plan.bounds 1 33 (.ret .init (some out))
  .asks .init (.low160 (.arg 0)) (W-2) {} read read

theorem delta_checked : check deltaCode 48 entry deltaPlan = true := by decide +kernel
theorem copy_checked : check copyCode 26 entry copyPlan = true := by decide +kernel

theorem transfer_checked : check transferCode 80 entry transferPlan = true := by decide +kernel
theorem withdraw_checked : check withdrawCode 40 entry withdrawPlan = true := by decide +kernel
theorem batch_checked : check batchCode 24 loopHead batchPlan = true := by decide +kernel

end Tarn.Tx
