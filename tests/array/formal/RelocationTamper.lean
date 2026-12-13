import Adder.Select
import Adder.HeapRegion
import Adder.CountedReturn
import Arr.CompactArtifact

open Adder Adder.Kernel Adder.Kernel.WordCopy Arr.CompactArtifact

-- Check instruction boundaries too. Each mutant changes one byte of
-- the production runtime, then the decoder rebuilds the table from it.
private def accepts (bs : List Nat) : Bool :=
  let c : Ctx := ⟨.nil,0,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  decide (Rom.trace c reserveCode 54 = some 69) &&
  decide (Rom.trace c [.push 32,.dup 4,.sub,.push 32,.dup 7,.add] 114 = some 122) &&
  Snapshot.check c 122 &&
  decide (Rom.trace c [.push 32,.add,.push (W-1),.push 64,.mload,.add,.swap 5,
    .dup 2,.add,.swap 3,.pop,.swap 2,.swap 4] 163 = some 210)

example : accepts code = true := by decide +kernel
-- Dirty tail, header offset, transfer length, overlapping copy delta,
-- write destination, next cursor and final order of the handoff.
example : accepts (setN code 68 0x50) = false := by decide +kernel
example : accepts (setN code 115 31) = false := by decide +kernel
example : accepts (setN code 119 0) = false := by decide +kernel
example : accepts (setN code 137 0x82) = false := by decide +kernel
example : accepts (setN code 145 0x81) = false := by decide +kernel
example : accepts (setN code 164 64) = false := by decide +kernel
example : accepts (setN code 209 0x92) = false := by decide +kernel

-- An unequal-length swap uses the out-of-line transfer routine.
private def swapCode := bytesOf 351 0x60a0600435600f166040600983528260208101908261001c610130565b9283506002905282016060600782528160208101908261003a610130565b918250600390528101600391600291948594610101565b85835082509095508480825260051b90602001905f1982398460051b9283610077610130565b8083018480825260051b90602001905f1982398460051b9283610098610130565b8083018890506020909203602085019560805290946100b5610130565b60200180920160208403602083016100cb610130565b602001947fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff019250840160805190949093929091905b806100515750825f105f60051b8092010251845f10955091019093025193505f5260205260405260605260805ff35b9291908061013f57505061015c565b810181830390915b80518282015260200180831415610147575050505b9056
private def linked (bs : List Nat) : Bool :=
  let c : Ctx := ⟨.nil,0,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  [21,51,112,145,174,196].all fun pc => sharedCopy c pc 304

example : linked swapCode = true := by decide +kernel
example : linked (setN swapCode 23 29) = false := by decide +kernel
example : linked (setN swapCode 26 49) = false := by decide +kernel
example : linked (setN swapCode 305 0x91) = false := by decide +kernel
example : linked (setN swapCode 350 0x50) = false := by decide +kernel
#print axioms sharedBack

-- Handoff checks the logical array order separately from the byte trace.
private def pairCtx : Ctx := ⟨Gen.ofList [.avar 0,.avar 1],2,.nil,0,[],[]⟩
example : handoff pairCtx [7,4] [0,1] = true := by decide +kernel
example : handoff pairCtx [7,4] [1,0] = false := by decide +kernel
example : bindArrays pairCtx [7,4] [0,1] [7,7] = false := by decide +kernel
example : downward 128 [128,160] [[42],[]] = false := by decide +kernel
example : downward 128 [96] [[]] = false := by decide +kernel
#print axioms transferShared
#print axioms stageTransfer
#print axioms slide_turn
#print axioms reclaim_turn

-- A borrowed memory word is indexed beyond the saved stack. Moving the
-- slot or changing its origin must invalidate the transfer.
private def parkedCtx : Ctx := ⟨Gen.ofList [.wvar 0,.wvar 1],2,.nil,0,[],[]⟩
private def frame (t : Tag) : CState := ⟨0,[],[Seg.word 64 t]⟩
private def restored (i n : Nat) :=
  aexitParkOk parkedCtx parkedCtx 0 1 [] [] [] (frame (.lit 7)) (frame (.kept i)) (frame (.lit n))
example : borrow (frame (.lit 7)) literalView 64 (.kept 64) (.lit 7) = true := by decide +kernel
example : borrow (frame (.lit 7)) literalView 96 (.kept 64) (.lit 7) = false := by decide +kernel
example : fixedSlot parkedCtx [4] [0] (.is 4) (.is 0) = true := by decide +kernel
example : fixedSlot parkedCtx [5] [0] (.is 4) (.is 0) = false := by decide +kernel
example : fixedSlot parkedCtx [4] [1] (.is 4) (.is 0) = false := by decide +kernel
example : fixedSlot parkedCtx [4] [0] (.is 4) (.is 1) = false := by decide +kernel
example : restored 64 7 = true := by decide +kernel
example : restored 96 7 = false := by decide +kernel
example : restored 64 8 = false := by decide +kernel
#print axioms aentry_transfer
#print axioms aexitPark_at

private def tailOk (bs : List Nat) : Bool :=
  let c : Ctx := ⟨.nil,0,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  decide (Rom.trace c (CountedReturn.program 3) 0 = some 13) &&
    decide (c.instr 13 = some (.ret,1))
private def epilogue := bytesOf 14 0x5f5180600390100260051b6020f3
example : tailOk epilogue = true := by decide +kernel
example : tailOk (setN epilogue 4 4) = false := by decide +kernel
example : tailOk (setN epilogue 6 0x11) = false := by decide +kernel
example : tailOk (setN epilogue 12 0) = false := by decide +kernel
#print axioms CountedReturn.finish

-- Actual empty allocation in compact. The tail may already be dirty.
private def allocCtx : Ctx :=
  { ctx with graph := Gen.ofList [.num 0,.anew 0 0,.alen 1], nodes := 3 }
private def cursor : CState := ⟨14,[.lit 0,.lit 96],[Slice.reserve]⟩
private def payload : CState :=
  ⟨29,[.addr 1],[⟨.region 1 96,0,.arr 1,0⟩,Slice.reserve]⟩
example : openOk P allocCtx 0 96 1 0 cursor payload = true := by decide +kernel
example : openOk P allocCtx 0 96 1 0 {cursor with mem := []} payload = false := by decide +kernel
example : openOk P allocCtx 0 96 1 0 {cursor with tags := [.lit 1,.lit 96]} payload = false := by decide +kernel
example : openOk P allocCtx 0 96 1 0 cursor {payload with tags := [.addr 0]} = false := by decide +kernel
private def aliasIn := {payload with tags := [.entry 1 2,.lit 0]}
private def aliasOut := {payload with tags := [.addr 2,.is 2]}
example : capacityOk P allocCtx 1 0 1 aliasIn aliasOut = true := by decide +kernel
example : capacityOk P allocCtx 1 0 1 aliasIn {aliasOut with tags := [.addr 1,.is 2]} = false := by decide +kernel
example : capacityOk P allocCtx 1 0 1 aliasIn {aliasOut with tags := [.addr 2,.len 2]} = false := by decide +kernel
#print axioms open_checked
#print axioms capacity_ok

private def lengths : Ctx := { ctx with graph := Gen.ofList [.avar 0,.avar 1], nodes := 2 }
private def observed (a : Nat) : CState :=
  ⟨0,[.len a],[⟨.region 1 96,0,.arr a,0⟩,Slice.reserve]⟩
private def returned := { observed 1 with tags := [.len 0] }
example : rebindOk lengths 1 0 1 (observed 0) returned (observed 1) = true := by decide +kernel
example : rebindOk lengths 3 0 1 (observed 0) returned (observed 1) = false := by decide +kernel
example : rebindOk lengths 1 0 1 (observed 1) returned (observed 1) = false := by decide +kernel
#print axioms rebind_ok

private def sourceCtx : Ctx :=
  ⟨Gen.ofList [.avar 0,.alen 0,.num 0,.num 1,.anew 1 2,.aite 3 0 4],
    6,(Gen.tableOf swapCode).1,swapCode.length,swapCode,[]⟩
private def toCopy : CState :=
  ⟨21,[.size 0,.addr 1,.addr 3],[⟨.region 3 96,0,.arr 4,0⟩,⟨.region 1 96,0,.arr 0,0⟩]⟩
example : (linkedSnapshot 304 sourceCtx 5 toCopy).isSome = true := by decide +kernel
example : (linkedSnapshot 305 sourceCtx 5 toCopy).isSome = false := by decide +kernel
example : (linkedSnapshot 304 sourceCtx 5 {toCopy with tags := [.size 0,.addr 3,.addr 1]}).isSome = false := by decide +kernel
private def fromCopy := {toCopy with tags := [.len 4]}
private def asSource := {toCopy with tags := [.len 0]}
example : copiedLenOk sourceCtx 3 1 1 4 0 fromCopy asSource = true := by decide +kernel
example : copiedLenOk sourceCtx 1 3 1 4 0 fromCopy asSource = false := by decide +kernel
example : copiedLenOk sourceCtx 3 1 2 4 0 fromCopy asSource = false := by decide +kernel
private def parked (a o : Nat) := { observed 1 with mem := Seg.word o (.len a) :: (observed 1).mem }
example : rebindOk lengths 1 0 1 (observed 0) (parked 0 64) (parked 1 64) = true := by decide +kernel
example : rebindOk lengths 1 0 1 (observed 0) (parked 0 64) (parked 1 96) = false := by decide +kernel
example : Simplify.fits sourceCtx 3 0 (2^32-1) = true := by decide +kernel
example : Simplify.fits sourceCtx 3 0 0 = false := by decide +kernel
#print axioms fits32
#print axioms linkedSnapshot_to
#print axioms copiedLen_ok

private def indexFrom := {payload with tags := [.entry 3 2]}
private def indexTo := {payload with tags := [.entry 3 0]}
example : entryOk allocCtx indexFrom indexTo = true := by decide +kernel
example : entryOk allocCtx indexFrom {indexTo with tags := [.entry 1 0]} = false := by decide +kernel
example : entryOk allocCtx indexFrom {indexTo with tags := [.entry 3 1]} = false := by decide +kernel
#print axioms entry_ok

-- Scheduled descriptor order, parked column and the dirty tail of
-- the loop head are independently checked.
#print axioms columns_ok
example : columnsOk 128 [2,3,1,0,4,5] [6] [(0,.lit 0)] physical headView = false := by decide +kernel
example : columnsOk 128 [2,3,0,1,4,5] [5] [(0,.lit 0)] physical headView = false := by decide +kernel
example : columnsOk 128 [2,3,0,1,4,5] [6] [(128,.lit 0)] physical
    {headView with mem := Seg.word 128 (.lit 0) :: segments 128 0 [1]} = false := by decide +kernel
example : columnsOk 128 [2,3,0,1,4,5] [6] [(0,.lit 0)] physical
    {headView with mem := headView.mem.take 2} = false := by decide +kernel

-- No arguments or results pass through these scalar calls. Every
-- restored word and hidden array must still come from the caller.
private def enterLoan (i : Nat) :=
  aenterOk 17 parkedCtx parkedCtx [] [] (frame (.lit 7)) (frame (.kept i))
private def backLoan (i n : Nat) :=
  abackOk 17 parkedCtx parkedCtx 0 [] [] [] [] (frame (.lit 7)) (frame (.kept i)) (frame (.lit n))
example : enterLoan 64 = true := by decide +kernel
example : enterLoan 96 = false := by decide +kernel
example : backLoan 64 7 = true := by decide +kernel
example : backLoan 64 8 = false := by decide +kernel
example : backLoan 96 7 = false := by decide +kernel

private def hidden (t : Tag) : CState := ⟨0,[],[⟨.region 1 128,0,t,0⟩]⟩
private def reveal (i a : Nat) :=
  abackOk 17 pairCtx pairCtx 0 [] [] [] [] (hidden (.arr 1)) (hidden (.kept i)) (hidden (.arr a))
example : aenterOk 17 pairCtx pairCtx [] [] (hidden (.arr 1)) (hidden (.kept 2)) = true := by decide +kernel
example : aenterOk 17 pairCtx pairCtx [] [] (hidden (.arr 1)) (hidden (.kept 0)) = false := by decide +kernel
example : reveal 2 1 = true := by decide +kernel
example : reveal 2 0 = false := by decide +kernel
example : reveal 3 1 = false := by decide +kernel
#print axioms aenter_transfer
#print axioms aback_transfer

-- LT between folded constants must carry the actual index and extent.
private def guardCtx : Ctx :=
  ⟨Gen.ofList [.num 0,.num 4,.anew 1 0],3,(Gen.tableOf [0x10]).1,1,[0x10],[]⟩
private def operandPair (n : Nat) : CState := ⟨0,[.lit 0,.lit n],[]⟩
example : literalGuard 17 guardCtx (operandPair 4) 0 2 =
    some ⟨1,[.inside 0 2 none],[]⟩ := by decide +kernel
example : (literalGuard 17 guardCtx (operandPair 3) 0 2).isSome = false := by decide +kernel
example : (literalGuard 17 guardCtx (operandPair 4) 1 2).isSome = false := by decide +kernel
example : (literalGuard 17 guardCtx (operandPair 4) 0 1).isSome = false := by decide +kernel
#print axioms literalGuard_to

-- Compute x + (y - x) * ISZERO(c). Changing either arm, the order
-- of the subtraction or the final operation must invalidate the view.
private def selectCode := [0x15,0x90,0x80,0x92,0x03,0x02,0x01]
private def selectResult (bs : List Nat) (x y : Nat) :=
  let c : Ctx := ⟨Gen.ofList [.wvar 0,.wvar 1,.wvar 2,.ite 0 x y],
    4,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  decide (Select.run 17 c ⟨0,[.is 0,.is 1,.is 2],[]⟩ 3 = some (7,⟨7,[.is 3],[]⟩))
example : selectResult selectCode 1 2 = true := by decide +kernel
example : selectResult selectCode 2 1 = false := by decide +kernel
example : selectResult selectCode 1 0 = false := by decide +kernel
example : selectResult (setN selectCode 0 0x19) 1 2 = false := by decide +kernel
example : selectResult (setN selectCode 3 0x91) 1 2 = false := by decide +kernel
example : selectResult (setN selectCode 4 0x01) 1 2 = false := by decide +kernel
example : selectResult (setN selectCode 5 0x03) 1 2 = false := by decide +kernel
example : selectResult (setN selectCode 6 0x02) 1 2 = false := by decide +kernel
#print axioms Select.run_to

-- Only the boundary address may be kept across a change to the tail.
-- A stale pointer can be on the stack or parked in a caller slot.
private def boundary (stack slot : Tag) : CState :=
  ⟨0,[stack],[Seg.word 32 slot,⟨.region 1 128,0,.arr 0,0⟩,Slice.reserve]⟩
example : prefixOk 2 128 (boundary (.addr 2) (.entry 1 9)) = true := by decide +kernel
example : prefixOk 1 128 (boundary (.addr 1) (.addr 1)) = false := by decide +kernel
example : prefixOk 2 128 (boundary (.addr 3) (.addr 1)) = false := by decide +kernel
example : prefixOk 2 128 (boundary (.addr 1) (.addr 3)) = false := by decide +kernel
example : prefixOk 2 128 (boundary (.entry 3 9) (.addr 1)) = false := by decide +kernel
example : prefixOk 2 128 (boundary (.addr 2) (.guarded 3 9 0 none)) = false := by decide +kernel
example : prefixOk 2 96 (boundary (.addr 2) (.addr 1)) = false := by decide +kernel
#print axioms extend_ok
#print axioms open_local
