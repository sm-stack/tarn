import Adder.Proof.PackLow
import Adder.Proof.Carried
import Adder.Gen.GenHandoff
import Adder.Proof.PrefixHash
import Adder.Proof.Rewrite
import Adder.Proof.Select
import Adder.Proof.HeapRegion
import Adder.Proof.CountedReturn
import Arr.CompactArtifact

open Adder Adder.Kernel Adder.Kernel.WordCopy Arr.CompactArtifact

-- Check instruction boundaries too. Each mutant changes one byte of
-- the production runtime, then the decoder rebuilds the table from it.
private def accepts (bs : List Nat) : Bool :=
  let c : Ctx := ⟨.nil,0,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  decide (Rom.trace c reserveCode 54 = some 69) &&
  decide (Rom.trace c [.push 32,.dup 4,.sub,.push 32,.dup 7,.add] 114 = some 122) &&
  Snapshot.bulkCheck c 122 &&
  decide (Rom.trace c [.push 32,.add,.push (W-1),.push 64,.mload,.add,.swap 5,
    .dup 2,.add,.swap 3,.pop,.swap 2,.swap 4] 125 = some 172)

example : accepts code = true := by decide +kernel
-- Dirty tail, header offset, transfer length, operand order,
-- write destination, opcode, next cursor and final order of the handoff.
example : accepts (setN code 68 0x50) = false := by decide +kernel
example : accepts (setN code 115 31) = false := by decide +kernel
example : accepts (setN code 119 0) = false := by decide +kernel
example : accepts (setN code 122 0x91) = false := by decide +kernel
example : accepts (setN code 123 0x81) = false := by decide +kernel
example : accepts (setN code 124 0x37) = false := by decide +kernel
example : accepts (setN code 126 64) = false := by decide +kernel
example : accepts (setN code 171 0x92) = false := by decide +kernel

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
private def sizeNode (n : Nat) := {fromCopy with tags := [.is n]}
example : allocationView sourceCtx fromCopy (sizeNode 1) = true := by decide +kernel
example : allocationView sourceCtx fromCopy (sizeNode 0) = false := by decide +kernel
example : allocationView sourceCtx asSource (sizeNode 1) = false := by decide +kernel
example : allocationView sourceCtx fromCopy {(sizeNode 1) with mem := []} = false := by decide +kernel
#print axioms allocationView_ok
example : copiedLenOk sourceCtx 3 1 1 4 0 toCopy toCopy fromCopy asSource = true := by decide +kernel
example : copiedLenOk sourceCtx 1 3 1 4 0 toCopy toCopy fromCopy asSource = false := by decide +kernel
example : copiedLenOk sourceCtx 3 1 2 4 0 toCopy toCopy fromCopy asSource = false := by decide +kernel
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

-- A bound on the exponent only certifies the same exponent, with
-- a one-bit seed. The strict comparison permits 31, never 32.
private def powerCtx (bound seed index : Nat) : Ctx :=
  ⟨Gen.ofList [.word 4,.num seed,.num bound,.op .lt [index,2],.op .shl [0,1]],
    5,.nil,0,[],[]⟩
example : extentPow (powerCtx 32 1 0) 4 3 = true := by decide +kernel
example : extentPow (powerCtx 33 1 0) 4 3 = false := by decide +kernel
example : extentPow (powerCtx 32 2 0) 4 3 = false := by decide +kernel
example : extentPow (powerCtx 32 1 1) 4 3 = false := by decide +kernel
#print axioms extentPow_ok

private def storeJoin (flag offset yes no : Nat) : Bool :=
  let ns : List Adder.Kernel.Node := [.word 4,.num flag,.num 0,.num 3,.anew 3 2,
    .anew 3 1,.aite 1 4 5,.aset 6 offset 1,.aset 4 2 3,.ite 0 yes no]
  Simplify.version ⟨Gen.ofList ns,10,.nil,0,[],[]⟩ (.aite 0 7 8) (.aset 4 2 9)
example : storeJoin 1 2 1 3 = true := by decide +kernel
example : storeJoin 0 2 1 3 = false := by decide +kernel
example : storeJoin 1 1 1 3 = false := by decide +kernel
example : storeJoin 1 2 3 1 = false := by decide +kernel
#print axioms Simplify.version_ok

-- Seed, stride, destination, return address, and length header.
private def seeded := bytesOf 21 0x825281602001828260051b610012610130565b9152 ++
  List.replicate 283 0x5f ++ swapCode.drop 304
private def seedOk (bs : List Nat) :=
  fillCheck ⟨.nil,0,(Gen.tableOf bs).1,bs.length,bs,[]⟩ 0 304 21
example : seedOk seeded = true := by decide +kernel
example : seedOk (setN seeded 0 0x81) = false := by decide +kernel
example : seedOk (setN seeded 4 31) = false := by decide +kernel
example : seedOk (setN seeded 6 0x81) = false := by decide +kernel
example : seedOk (setN seeded 13 17) = false := by decide +kernel
example : seedOk (setN seeded 20 0x50) = false := by decide +kernel

-- A prefix hash uses the exact array and clamps the requested count.
private def prefixBytes := bytesOf 14 0x81811090820302900360051b9020
private def prefixOkAt (bs : List Nat) (x j : Nat) : Bool :=
  let g : List Adder.Kernel.Node := [.avar 0,.num 0,.word 4,.hashOf [.arr 0 1 2 32]]
  let c : Ctx := ⟨Gen.ofList g,4,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  let s : CState := ⟨0,[.is x,.len 0,.addr j],[⟨.region 1 128,0,.arr 0,0⟩]⟩
  PrefixHash.check 17 c 3 0 1 2 1 128 s {s with pc := 14, tags := [.is 3]}
example : prefixOkAt prefixBytes 2 1 = true := by decide +kernel
example : prefixOkAt prefixBytes 1 1 = false := by decide +kernel
example : prefixOkAt prefixBytes 2 0 = false := by decide +kernel
example : prefixOkAt (setN prefixBytes 2 0x11) 2 1 = false := by decide +kernel
example : prefixOkAt (setN prefixBytes 10 4) 2 1 = false := by decide +kernel
#print axioms PrefixHash.run_to
#print axioms history_ok

-- Distinct array names can share a capacity, but the generator must
-- still supply an equality of the two selected capacities.
private def twins := {toCopy with mem := [⟨.region 3 96,0,.arr 5,0⟩,⟨.region 1 96,0,.arr 0,0⟩]}
example : twinCaps sourceCtx twins 3 1 0 = true := by decide +kernel
example : twinCaps sourceCtx toCopy 3 1 0 = false := by decide +kernel
example : twinCaps sourceCtx twins 3 2 0 = false := by decide +kernel
example : twinCaps sourceCtx twins 3 1 4 = false := by decide +kernel
#print axioms twinCaps_ok
#print axioms historyAcross_ok
example : equalCap sourceCtx 3 1 4 0 fromCopy asSource = true := by decide +kernel
example : equalCap sourceCtx 1 3 4 0 fromCopy asSource = false := by decide +kernel
example : equalCap sourceCtx 3 1 4 0 fromCopy {asSource with pc := 22} = false := by decide +kernel
example : snapshotCap sourceCtx toCopy 1 1 0 = true := by decide +kernel
example : snapshotCap sourceCtx toCopy 3 1 0 = false := by decide +kernel
example : snapshotCap sourceCtx toCopy 1 2 0 = false := by decide +kernel
#print axioms equalCap_ok
#print axioms snapshotCap_ok

private def zeroCtx : Ctx :=
  ⟨Gen.ofList [.num 0, .num 1, .alit [], .alit [0], .op .shl [1,0]],5,.nil,0,[],[]⟩
example : allocationAt zeroCtx 2 0 = some (.anew 0 0) := by decide +kernel
example : allocationAt zeroCtx 2 1 = none := by decide +kernel
example : allocationAt zeroCtx 3 0 ≠ some (.anew 0 0) := by decide +kernel
example : shiftedOk zeroCtx 4 0 1 1 = true := by decide +kernel
example : shiftedOk zeroCtx 4 0 1 2 = false := by decide +kernel
example : shiftedOk zeroCtx 4 1 0 1 = false := by decide +kernel
#print axioms shifted_ok
#print axioms open_checked

-- Both sources are live. A different arm, pointer, destination or
-- length owner must not pass the descriptor-copy rule.
private def bulkState := {toCopy with pc := 122}
private def chooseCtx := {sourceCtx with table := ctx.table, code := code, graph := Gen.ofList [.avar 0,.alen 0,.num 0,.word 4,.anew 1 2,.aite 3 0 4]}
private def arm (nz : Bool) (src dst len : Nat) :=
  (materialize chooseCtx [(3,nz)] 5 src dst len bulkState).isSome
example : arm true 1 3 1 = true := by decide +kernel
example : arm false 1 3 1 = false := by decide +kernel
example : arm true 3 3 1 = false := by decide +kernel
example : arm true 1 1 1 = false := by decide +kernel
example : arm true 1 3 3 = false := by decide +kernel
example : (materialize chooseCtx [] 5 1 3 1 bulkState).isSome = false := by decide +kernel
example : (materialize chooseCtx [(3,true)] 5 1 3 1 {bulkState with pc := 123}).isSome = false := by decide +kernel
#print axioms materialize_to

-- An empty allocation advances exactly one descriptor. The semantic
-- lemma additionally needs the zero capacity and layout adjacency.
private def cursorState (p r : Nat) : CState := ⟨p,[.addr r,.lit 0],[]⟩
example : emptyCursor 3 (cursorState 7 3) (cursorState 7 4) = true := by decide +kernel
example : emptyCursor 3 (cursorState 7 3) (cursorState 7 5) = false := by decide +kernel
example : emptyCursor 3 (cursorState 7 3) (cursorState 8 4) = false := by decide +kernel
#print axioms emptyCursor_ok
#print axioms WordCopy.literalSize_ok

private def clampCtx (k : Nat) (op : Op) : Ctx :=
  ⟨Gen.ofList [.word 4,.num k,.op op [0,1],.ite 2 0 1,.num 1,.op .shl [3,4]],6,.nil,0,[],[]⟩
example : cappedPow (clampCtx 31 .lt) 5 3 2 0 1 4 31 = true := by decide +kernel
example : cappedPow (clampCtx 32 .lt) 5 3 2 0 1 4 32 = false := by decide +kernel
example : cappedPow (clampCtx 31 .eq) 5 3 2 0 1 4 31 = false := by decide +kernel
example : cappedPow (clampCtx 31 .lt) 5 3 2 1 0 4 31 = false := by decide +kernel
example : cappedMin (clampCtx 31 .lt) 3 2 0 1 31 = true := by decide +kernel
example : cappedMin (clampCtx 31 .lt) 3 2 0 1 32 = false := by decide +kernel
example : cappedMin (clampCtx 31 .eq) 3 2 0 1 31 = false := by decide +kernel
example : cappedMin (clampCtx (2^32) .lt) 3 2 0 1 (2^32) = false := by decide +kernel
#print axioms cappedMin_ok
#print axioms cappedPow_ok

private def counter : Kernel.Body :=
  ⟨[.wvar 0,.num 1,.word 4,.op .add [0,1],.ite 2 3 0],[4],[],[],none⟩
private def countCtx : Ctx :=
  ⟨Gen.ofList [.num 0,.word 4,.loop 0 1 [0] [] (.word 0)],3,.nil,0,[],[]⟩
example : countedSizeOk countCtx 2 0 1 0 0 [0] [] = true := by decide +kernel
example : countedSizeOk countCtx 2 0 0 0 0 [0] [] = false := by decide +kernel
example : tallyOk counter 0 4 2 3 0 1 = true := by decide +kernel
example : tallyOk counter 0 4 2 3 0 0 = false := by decide +kernel
#print axioms tallyBelow

private def predicateCtx := {sourceCtx with graph := Gen.ofList [.avar 0,.alen 0,.word 4,.op .lt [2,1]], nodes := 4}
private def testGuard := {toCopy with tags := [.inside 2 0 none]}
private def predicate := {testGuard with tags := [.is 3]}
example : guardView predicateCtx 1 2 0 1 3 testGuard predicate = true := by decide +kernel
example : guardView predicateCtx 3 2 0 1 3 testGuard predicate = false := by decide +kernel
example : guardView predicateCtx 1 2 0 1 2 testGuard predicate = false := by decide +kernel
example : guardView predicateCtx 1 2 0 1 3 {testGuard with tags := [.inside 2 0 (some 2)]} predicate = false := by decide +kernel
#print axioms guardView_ok

-- After closing a local payload the entire tail is dirty. The cursor
-- itself survives, a pointer to the discarded payload cannot.
private def localState (r : Nat) : CState :=
  ⟨7,[.addr r],[⟨.region 3 96,0,.arr 4,0⟩,⟨.region 1 96,0,.arr 0,0⟩,Slice.reserve]⟩
private def outerState (r : Nat) := {(localState r) with mem := (localState r).mem.tail}
example : retire 2 96 (localState 2) (outerState 2) = true := by decide +kernel
example : retire 2 96 (localState 3) (outerState 3) = false := by decide +kernel
example : retire 2 96 (localState 2) (outerState 1) = false := by decide +kernel
example : retire 2 96 (localState 2) {(outerState 2) with mem := (outerState 2).mem.take 1} = false := by decide +kernel
example : retire 2 96 (localState 2) (localState 2) = false := by decide +kernel
#print axioms retire_ok

#print axioms Moves.reopenSuffix
#print axioms Transfer.withScratch
#print axioms sizedBack

-- Trace a retained projection through a total loop and a fallible
-- one. A test on a different invocation cannot justify this read.
namespace ProjectionChecks
private def inner : Adder.Kernel.Body :=
  ⟨[.avar 0,.word 4],[],[0],[.nonzero 1 [] []],none⟩
private def pass : Adder.Kernel.Body := ⟨[.avar 0],[],[0],[],none⟩
private def outer : Adder.Kernel.Body :=
  ⟨[.avar 0,.num 3,.loop 0 1 [] [0] (.arr 0),.loop 1 1 [] [2] (.arr 0)],[],[3],[.ran 2],none⟩
private def g : List Adder.Kernel.Node :=
  [.avar 0,.num 2,.num 3,.loop 2 1 [] [0] (.arr 0),.loop 2 2 [] [0] (.word 0)]
private def c : Ctx := ⟨Gen.ofList g,5,.nil,0,[],[]⟩
private def accept (b : Adder.Kernel.Body) (qs : List Req) :=
  rootsOk [inner,pass,b] g c ⟨[],[],3⟩ ⟨[[],[],[0]],[],3⟩ 4 qs
example : accept outer [.ran 3] = true := by decide +kernel
example : accept outer [] = false := by decide +kernel
example : accept outer [.ran 4] = false := by decide +kernel
example : accept {outer with «requires» := []} [.ran 3] = false := by decide +kernel
example : accept {outer with anext := [1]} [.ran 3] = false := by decide +kernel
/-- info: 'Adder.Kernel.EntryA.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.EntryA.after
end ProjectionChecks

-- Only fresh, ordered regions may be used for a downward transfer.
-- The second payload skips an unrelated temporary.
namespace SourceChecks
private def live : List Seg :=
  [⟨.region 9 96,0,.arr 11,0⟩,⟨.region 7 96,0,.lit 0,0⟩,⟨.region 5 96,0,.arr 10,0⟩]
example : sources live 96 4 [(4,10),(8,11)] = true := by decide +kernel
example : sources live 96 5 [(4,10),(8,11)] = false := by decide +kernel
example : sources live 96 4 [(8,11),(4,10)] = false := by decide +kernel
example : sources live 96 4 [(4,10),(4,10)] = false := by decide +kernel
example : sources live 96 4 [(4,10),(6,11)] = false := by decide +kernel
example : sources live 96 4 [(4,11),(8,10)] = false := by decide +kernel
example : sources live 128 4 [(4,10),(8,11)] = false := by decide +kernel
#print axioms Adder.Kernel.WordCopy.sources_ok
end SourceChecks

-- A capped table stride multiplied by a tally of a shrinking column.
namespace CarriedChecks
private def tally : Adder.Kernel.Body :=
  ⟨[.wvar 0,.num 1,.op .add [0,1],.ite 1 2 0],[3],[],[],none⟩
private def loop : Adder.Kernel.Body :=
  ⟨[.num 0,.num 1,.num 3,.avar 0,.alen 3,.loop 0 4 [0] [] (.word 0),
    .anew 5 0,.wvar 0,.op .lt [7,2],.ite 8 7 2,.op .shl [9,1],.alen 6,
    .op .mul [10,11]],[7],[6],[],none⟩
private def c : Ctx := ⟨Gen.ofList loop.nodes,13,.nil,0,[],[]⟩
private def casesB := [tally,loop]
example : shrinks casesB 1 loop c 0 = true := by decide +kernel
example : shrinks casesB 0 loop c 0 = false := by decide +kernel
example : shrinks casesB 1 loop c 1 = false := by decide +kernel
example : tableSmall casesB 1 loop.nodes c 12 0 17 3 = true := by decide +kernel
example : tableSmall casesB 1 loop.nodes c 12 0 17 2 = false := by decide +kernel
example : tableSmall casesB 1 loop.nodes c 12 0 (2^29) 3 = false := by decide +kernel
example : tableSmall casesB 1 loop.nodes c 12 1 17 3 = false := by decide +kernel
example : tableSmall [{tally with next := [2]},loop] 1 loop.nodes c 12 0 17 3 = false := by decide +kernel
#print axioms startsSmall_ok
#print axioms shrinks_ok
#print axioms tableSmall_ok
#print axioms Adder.Kernel.aloop_preserving
end CarriedChecks

-- Two payloads after three prefix regions, followed by the new cursor.
namespace SuffixChecks
private def slots : CState :=
  ⟨80,fields [.addr 7] 3 [1,2],segments 128 3 [1,2]⟩
private def resume : CState :=
  ⟨80,[.addr 4,.addr 6,.len 1,.len 2,.addr 7],slots.mem⟩
private def schedule (u : CState) := columnsOk 128 [0,2,1,3,4] [] [] slots u
example : schedule resume = true := by decide +kernel
example : schedule {resume with tags := resume.tags.set 0 (.addr 2)} = false := by decide +kernel
example : schedule {resume with tags := resume.tags.set 4 (.addr 3)} = false := by decide +kernel
example : schedule {resume with mem := resume.mem.take 2} = false := by decide +kernel
example : schedule {resume with mem := segments 128 2 [1,2]} = false := by decide +kernel
#print axioms Adder.Kernel.WordCopy.packedSuffix
#print axioms Adder.Kernel.WordCopy.cleanTail
end SuffixChecks

-- Parked pointers into the moved suffix must be discarded. The old
-- logical column and its physical offset must both survive the move.
namespace FixedChecks
private def c : Ctx := ⟨Gen.ofList [.avar 0],1,.nil,0,[],[]⟩
private def old : List Seg :=
  [Seg.word 32 (.addr 1),Seg.word 64 (.addr 4),⟨.region 1 128,0,.arr 8,0⟩]
private def test := fixedOk P c [] [8] 0 128 3 64 old
example : test [(1,0)] [(32,.addr 1)] = true := by decide +kernel
example : test [(1,1)] [(32,.addr 1)] = false := by decide +kernel
example : test [(2,0)] [(32,.addr 1)] = false := by decide +kernel
example : test [(1,0)] [(32,.addr 2)] = false := by decide +kernel
example : fixedOk P c [] [8] 0 128 3 63 old [] [(32,.addr 1)] = false := by decide +kernel
example : fixedOk P c [] [8] 0 128 3 96 old [] [(64,.addr 4)] = false := by decide +kernel
example : fixedOk P c [] [8] 0 128 1 64 old [(1,0)] [] = false := by decide +kernel
#print axioms Adder.Kernel.WordCopy.fixedPrefix
end FixedChecks

#print axioms Adder.Kernel.WordCopy.relocating

-- A packed hash has two independent immediates for the width, plus
-- two jumps and a final shuffle that positions the length for KECCAK.
namespace PackChecks
private def ops : List Nat :=
  [0x82,0x80,0x91,0x01,0x91,0x90,0x61,0,26,0x56,
   0x5b,0x81,0x51,0x60,64,0x1b,0x81,0x52,0x60,24,0x01,0x90,0x60,32,0x01,0x90,
   0x5b,0x82,0x81,0x14,0x15,0x61,0,10,0x57,0x50,0x50,0x50,
   0x95,0x50,0x90,0x94,0x20]
private def test (bs : List Nat) : Bool :=
  let ns := [Kernel.Node.avar 0,.wvar 0,.wvar 1,.hashOf [.arr 0 1 2 24]]
  let c : Ctx := ⟨Gen.ofList ns,4,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  PackLow.hashCheck c 0 24 3 0 1 2
example : test ops = true := by decide +kernel
example : test (ops.set 8 10) = false := by decide +kernel
example : test (ops.set 12 0x50) = false := by decide +kernel
example : test (ops.set 14 56) = false := by decide +kernel
example : test (ops.set 17 0x53) = false := by decide +kernel
example : test (ops.set 19 32) = false := by decide +kernel
example : test (ops.set 23 24) = false := by decide +kernel
example : test (ops.set 30 0x50) = false := by decide +kernel
example : test (ops.set 33 26) = false := by decide +kernel
example : test (ops.set 41 0x93) = false := by decide +kernel
example : test (ops.set 42 0x01) = false := by decide +kernel
#print axioms Adder.Kernel.PackLow.hashBack
end PackChecks

-- The low words are protected up to the spill window. Scratch must
-- start after the last payload and the dirty tail must survive.
namespace PackFrame
private def keep : List Seg := [Seg.word 0 (.lit 0),⟨.region 1 128,0,.arr 4,0⟩,Slice.reserve]
private def before : CState := ⟨0,[],Seg.word 64 (.is 2) :: keep⟩
private def after : CState := ⟨1,[],Seg.word 64 (.is 3) :: keep⟩
private def test := PackLow.frameOk before after keep [(64,.is 3)]
example : test 64 2 128 = true := by decide +kernel
example : test 31 2 128 = false := by decide +kernel
example : test 64 1 128 = false := by decide +kernel
example : test 64 3 128 = false := by decide +kernel
example : test 64 2 160 = false := by decide +kernel
example : PackLow.frameOk before after keep [(64,.is 2)] 64 2 128 = false := by decide +kernel
example : PackLow.frameOk before after (keep.take 2) [(64,.is 3)] 64 2 128 = false := by decide +kernel
#print axioms Adder.Kernel.PackLow.reframe
#print axioms Adder.Kernel.WordCopy.Buffer.stepRow
#print axioms Adder.Kernel.WordCopy.moving_pack
end PackFrame
