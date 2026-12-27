/- Safe v1.4.1, the singleton behind each Safe's proxy, method by method as in
   the Solidity original. Each section has the name of the file that it is
   from. README.md says what differs and why. -/
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

namespace Safe

-- The slots of the original in its order, `singleton` of the proxy first.
storage! S {
  singleton : Address,
  modules : Mapping Address Address,
  owners : Mapping Address Address,
  ownerCount : U256,
  threshold : U256,
  nonce : U256,
  _deprecatedDomainSeparator : Bytes32,
  signedMessages : Mapping Bytes32 U256,
  approvedHashes : Mapping Address (Mapping Bytes32 U256)
}

abbrev SENTINEL_MODULES : Address := 1
abbrev SENTINEL_OWNERS : Address := 1

/-- `keccak256("fallback_manager.handler.address")`. -/
abbrev FALLBACK_HANDLER_STORAGE_SLOT : Nat := 0x6c9a6c4a39284e37ed1cf53d337577d14212a4870fb976a4366c693b939918d5
/-- `keccak256("guard_manager.guard.address")`. -/
abbrev GUARD_STORAGE_SLOT : Nat := 0x4a204f620c8c5ccdca3fd54d003badd85ba500436a431f0cbda4f558c93c34c8

abbrev DOMAIN_SEPARATOR_TYPEHASH : Nat := 0x47e79534a245952e8b16893a336b85a3d9ea9fa8c573f3d803afb92a79469218
abbrev SAFE_TX_TYPEHASH : Nat := 0xbb8310d486368db6bd6f849402fdd73ad53d316b5a4b2644ad6efe0f941286d8

abbrev EIP1271_MAGIC_VALUE : Bytes32 := ⟨0x20c13b0b00000000000000000000000000000000000000000000000000000000, by decide⟩
/-- `type(Guard).interfaceId`. -/
abbrev GUARD_ID : Bytes32 := ⟨0xe6d7a83a00000000000000000000000000000000000000000000000000000000, by decide⟩

event! AddedOwner (indexed owner : Address)
event! RemovedOwner (indexed owner : Address)
event! ChangedThreshold (threshold : U256)
event! EnabledModule (indexed module : Address)
event! DisabledModule (indexed module : Address)
event! ExecutionFromModuleSuccess (indexed module : Address)
event! ExecutionFromModuleFailure (indexed module : Address)
event! ChangedFallbackHandler (indexed handler : Address)
event! ChangedGuard (indexed guard : Address)
event! SafeReceived (indexed sender : Address) (value : U256)
event! SafeSetup (indexed initiator : Address) (owners : CallArray Address) (threshold : U256)
  (initializer : Address) (fallbackHandler : Address)
event! ApproveHash (indexed approvedHash : Bytes32) (indexed owner : Address)
event! SignMsg (indexed msgHash : Bytes32)
event! ExecutionFailure (indexed txHash : Bytes32) (payment : U256)
event! ExecutionSuccess (indexed txHash : Bytes32) (payment : U256)

interface! Guard {
  "supportsInterface(bytes4)(bool)" view (interfaceId : Bytes4) : Bool
  "checkTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes,address)()"
    (to : Address) (value : U256) (data : CallBytes) (operation : U8) (safeTxGas : U256) (baseGas : U256)
    (gasPrice : U256) (gasToken : Address) (refundReceiver : Address) (signatures : CallBytes)
    (msgSender : Address) : Unit
  "checkAfterExecution(bytes32,bool)()" (txHash : Bytes32) (success : Bool) : Unit
}

interface! ISignatureValidator {
  "isValidSignature(bytes,bytes)(bytes4)" view (data : CallBytes) (signature : CallBytes) : Bytes4
}

interface! Token {
  "transfer(address,uint256)(bool)" (receiver : Address) (amount : U256) : Bool
}

def sender : View Address := do return Address.ofWord (← View.caller)
def this : View Address := do return Address.ofWord (← View.address)

/-! `a && b` and `a || b` of Solidity, where `b` reads storage: only if `a` does
not decide. Lean's own would read it first. -/

def andThen (a : Prop) [Decidable a] (b : View Bool) : View Bool := if a then b else return false
def orElse (a : Prop) [Decidable a] (b : View Bool) : View Bool := if a then return true else b

/-! ### external/SafeMath.sol: a revert has no data -/

def SafeMath.mul (a b : U256) : Tx U256 := do
  let c := Word256.ofNat (wmul a.val b.val)
  Core.req (a = 0 || decide (wdiv c.val a.val = b.val)) []
  return c

def SafeMath.sub (a b : U256) : Tx U256 := do
  Core.req (b ≤ a) []
  return Word256.ofNat (wsub a.val b.val)

def SafeMath.add (a b : U256) : Tx U256 := do
  let c := Word256.ofNat (wadd a.val b.val)
  Core.req (c ≥ a) []
  return c

def SafeMath.max (a b : U256) : U256 := if a ≥ b then a else b

/-! ### common/SelfAuthorized.sol -/

def authorized : Tx Unit := do
  Core.req ((← sender) = (← this)) (stringPayload "GS031")

/-! ### base/Executor.sol -/

/-- An operation other than these two is refused where it is decoded. -/
def isOperation (operation : U256) : Query Unit := Core.req (operation ≤ 1) []

def execute (to : Address) (value : U256) (data : CallBytes) (operation txGas : U256) : Tx (Bool × List Nat) := do
  if operation = 1 then Tx.delegate to.val txGas.val (← data.bytes)
  else Tx.call to.val value.val txGas.val (← data.bytes)

/-! ### base/OwnerManager.sol -/

def setupOwners (owners : CallArray Address) (threshold : U256) : Tx Unit := do
  Core.req ((← S.threshold.get) = 0) (stringPayload "GS200")
  Core.req (decide (threshold.val ≤ owners.len)) (stringPayload "GS201")
  Core.req (threshold ≥ 1) (stringPayload "GS202")
  let mut currentOwner := SENTINEL_OWNERS
  for i in [0:owners.len] do
    let owner ← owners.item i
    Core.req (owner ≠ 0 && owner ≠ SENTINEL_OWNERS && owner ≠ (← this) && currentOwner ≠ owner) (stringPayload "GS203")
    Core.req ((← S.owners.get owner) = 0) (stringPayload "GS204")
    S.owners.set currentOwner owner
    currentOwner := owner
  S.owners.set currentOwner SENTINEL_OWNERS
  S.ownerCount.set (Word256.ofNat owners.len)
  S.threshold.set threshold

/-- What `changeThreshold` does behind `authorized`. -/
def changeThreshold (threshold : U256) : Tx Unit := do
  authorized
  Core.req (threshold ≤ (← S.ownerCount.get)) (stringPayload "GS201")
  Core.req (threshold ≥ 1) (stringPayload "GS202")
  S.threshold.set threshold
  ChangedThreshold.emit (← S.threshold.get)

@[external "changeThreshold(uint256)()"]
def changeThreshold_ (_threshold : U256) : Tx Unit := changeThreshold _threshold

@[external "addOwnerWithThreshold(address,uint256)()"]
def addOwnerWithThreshold (owner : Address) (_threshold : U256) : Tx Unit := do
  authorized
  Core.req (owner ≠ 0 && owner ≠ SENTINEL_OWNERS && owner ≠ (← this)) (stringPayload "GS203")
  Core.req ((← S.owners.get owner) = 0) (stringPayload "GS204")
  S.owners.set owner (← S.owners.get SENTINEL_OWNERS)
  S.owners.set SENTINEL_OWNERS owner
  S.ownerCount.set (Word256.ofNat (wadd (← S.ownerCount.get).val 1))
  AddedOwner.emit owner
  if (← S.threshold.get) ≠ _threshold then changeThreshold _threshold

@[external "removeOwner(address,address,uint256)()"]
def removeOwner (prevOwner owner : Address) (_threshold : U256) : Tx Unit := do
  authorized
  Core.req (decide (_threshold.val ≤ wsub (← S.ownerCount.get).val 1)) (stringPayload "GS201")
  Core.req (owner ≠ 0 && owner ≠ SENTINEL_OWNERS) (stringPayload "GS203")
  Core.req ((← S.owners.get prevOwner) = owner) (stringPayload "GS205")
  S.owners.set prevOwner (← S.owners.get owner)
  S.owners.set owner 0
  S.ownerCount.set (Word256.ofNat (wsub (← S.ownerCount.get).val 1))
  RemovedOwner.emit owner
  if (← S.threshold.get) ≠ _threshold then changeThreshold _threshold

@[external "swapOwner(address,address,address)()"]
def swapOwner (prevOwner oldOwner newOwner : Address) : Tx Unit := do
  authorized
  Core.req (newOwner ≠ 0 && newOwner ≠ SENTINEL_OWNERS && newOwner ≠ (← this)) (stringPayload "GS203")
  Core.req ((← S.owners.get newOwner) = 0) (stringPayload "GS204")
  Core.req (oldOwner ≠ 0 && oldOwner ≠ SENTINEL_OWNERS) (stringPayload "GS203")
  Core.req ((← S.owners.get prevOwner) = oldOwner) (stringPayload "GS205")
  S.owners.set newOwner (← S.owners.get oldOwner)
  S.owners.set prevOwner newOwner
  S.owners.set oldOwner 0
  RemovedOwner.emit oldOwner
  AddedOwner.emit newOwner

@[external "getThreshold()(uint256)"]
def getThreshold : View U256 := S.threshold.get

@[external "isOwner(address)(bool)"]
def isOwner (owner : Address) : View Bool := do
  andThen (owner ≠ SENTINEL_OWNERS) (do if (← S.owners.get owner) ≠ 0 then return true else return false)

/-- The array has `ownerCount` words whatever the list has. -/
@[external "getOwners()(address[])"]
def getOwners : Tx (List Nat) := do
  let count ← S.ownerCount.get
  Core.req (decide (count.val < 2^64)) (Surface.panicPayload 0x41)
  let mut currentOwner ← S.owners.get SENTINEL_OWNERS
  let mut array : List Nat := []
  for _ in [0:count.val] do
    if currentOwner = SENTINEL_OWNERS then
      array := array ++ [0]
    else
      array := array ++ [currentOwner.val]
      currentOwner ← S.owners.get currentOwner
  Core.req (currentOwner = SENTINEL_OWNERS) (Surface.panicPayload 0x32)
  returnBytes (encoded [.ofWords array])

/-! ### base/ModuleManager.sol -/

def isContract (account : Address) : Tx Bool := do
  let size ← codeSize account.val
  return decide (size > 0)

def setupModules (to : Address) (data : CallBytes) : Tx Unit := do
  Core.req ((← S.modules.get SENTINEL_MODULES) = 0) (stringPayload "GS100")
  S.modules.set SENTINEL_MODULES SENTINEL_MODULES
  if to ≠ 0 then
    Core.req (← isContract to) (stringPayload "GS002")
    let r ← execute to 0 data 1 (Word256.ofNat (W - 1))
    Core.req r.1 (stringPayload "GS000")

@[external "enableModule(address)()"]
def enableModule (module : Address) : Tx Unit := do
  authorized
  Core.req (module ≠ 0 && module ≠ SENTINEL_MODULES) (stringPayload "GS101")
  Core.req ((← S.modules.get module) = 0) (stringPayload "GS102")
  S.modules.set module (← S.modules.get SENTINEL_MODULES)
  S.modules.set SENTINEL_MODULES module
  EnabledModule.emit module

@[external "disableModule(address,address)()"]
def disableModule (prevModule module : Address) : Tx Unit := do
  authorized
  Core.req (module ≠ 0 && module ≠ SENTINEL_MODULES) (stringPayload "GS101")
  Core.req ((← S.modules.get prevModule) = module) (stringPayload "GS103")
  S.modules.set prevModule (← S.modules.get module)
  S.modules.set module 0
  DisabledModule.emit module

/-- What both methods below do, with the reply of the call. -/
def fromModule (to : Address) (value : U256) (data : CallBytes) (operation : U256) : Tx (Bool × List Nat) := do
  isOperation operation
  let module ← sender
  Core.req (← andThen (module ≠ SENTINEL_MODULES)
      (do if (← S.modules.get module) ≠ 0 then return true else return false)) (stringPayload "GS104")
  let r ← execute to value data operation (Word256.ofNat (W - 1))
  if r.1 then ExecutionFromModuleSuccess.emit module else ExecutionFromModuleFailure.emit module
  return r

@[external "execTransactionFromModule(address,uint256,bytes,uint8)(bool)"]
def execTransactionFromModule (to : Address) (value : U256) (data : CallBytes) (operation : U256) : Tx Bool := do
  let r ← fromModule to value data operation
  return r.1

@[external "execTransactionFromModuleReturnData(address,uint256,bytes,uint8)(bool,bytes)"]
def execTransactionFromModuleReturnData (to : Address) (value : U256) (data : CallBytes) (operation : U256) :
    Tx (List Nat) := do
  let r ← fromModule to value data operation
  Core.req (decide ((← replySize r.2) < 2^64)) []
  returnBytes (encoded [.word (boolWord r.1), .ofBytes (replyBytes r.2)])

@[external "isModuleEnabled(address)(bool)"]
def isModuleEnabled (module : Address) : View Bool := do
  andThen (SENTINEL_MODULES ≠ module) (do if (← S.modules.get module) ≠ 0 then return true else return false)

@[external "getModulesPaginated(address,uint256)(address[],address)"]
def getModulesPaginated (start : Address) (pageSize : U256) : Tx (List Nat) := do
  Core.req (← orElse (start = SENTINEL_MODULES) (isModuleEnabled start)) (stringPayload "GS105")
  Core.req (pageSize > 0) (stringPayload "GS106")
  Core.req (decide (pageSize.val < 2^64)) (Surface.panicPayload 0x41)
  let mut next ← S.modules.get start
  let mut last : Address := 0
  let mut array : List Nat := []
  for _ in [0:pageSize.val] do
    if next = 0 then break
    if next = SENTINEL_MODULES then break
    array := array ++ [next.val]
    last := next
    next ← S.modules.get next
  Core.req (next = SENTINEL_MODULES || last ≠ 0) (Surface.panicPayload 0x11)
  let next_ := if next = SENTINEL_MODULES then next else last
  returnBytes (encoded [.ofWords array, .word next_.val])

/-! ### base/FallbackManager.sol -/

def internalSetFallbackHandler (handler : Address) : Tx Unit := do
  Core.req (handler ≠ (← this)) (stringPayload "GS400")
  sstore FALLBACK_HANDLER_STORAGE_SLOT handler.val

@[external "setFallbackHandler(address)()"]
def setFallbackHandler (handler : Address) : Tx Unit := do
  authorized
  internalSetFallbackHandler handler
  ChangedFallbackHandler.emit handler

def fallback_ : Tx (List Nat) := do
  let handler ← readSlot FALLBACK_HANDLER_STORAGE_SLOT
  if handler = 0 then return []
  else
    Core.req (decide ((← Core.callSize) < 2^64)) []
    let r ← Tx.call handler.val 0 (← gas) ((← Tx.calldata) ++ bytesOf 20 (← caller))
    succeed r
    relay r.2

/-! ### base/GuardManager.sol -/

@[external "setGuard(address)()"]
def setGuard (guard : Address) : Tx Unit := do
  authorized
  if guard ≠ 0 then
    Core.req (← Guard.supportsInterface guard GUARD_ID) (stringPayload "GS300")
  sstore GUARD_STORAGE_SLOT guard.val
  ChangedGuard.emit guard

def getGuard : Tx Address := do return Address.ofWord (← readSlot GUARD_STORAGE_SLOT).val

/-! ### common/NativeCurrencyPaymentFallback.sol -/

def receive_ : Tx Unit := do SafeReceived.emit (← sender) (← received)

/-! ### common/SecuredTokenTransfer.sol -/

def transferToken (token receiver : Address) (amount : U256) : Tx Bool := do
  let r ← Tx.call token.val 0 (wsub (← gas) 10000) (callData 0xa9059cbb [receiver.val, amount.val])
  let size ← replySize r.2
  if size = 0 then return r.1
  else if size = 32 then
    let word ← replyWord r.2 0
    return decide (r.1 = true ∧ word ≠ 0)
  else return false

/-! ### common/StorageAccessible.sol -/

@[external "getStorageAt(uint256,uint256)(bytes)"]
def getStorageAt (offset length : U256) : Tx (List Nat) := do
  Core.req (decide (length.val < 2^59)) (Surface.panicPayload 0x41)
  let mut result : List Nat := []
  for index in [0:length.val] do
    let word ← readSlot (wadd offset.val index)
    result := result ++ [word.val]
  returnBytes (encoded [.ofBytes (wordsBytes result)])

@[external "simulateAndRevert(address,bytes)()"]
def simulateAndRevert (targetContract : Address) (calldataPayload : CallBytes) : Tx (List Nat) := do
  let r ← Tx.delegate targetContract.val (← gas) (← calldataPayload.bytes)
  let size ← replySize r.2
  Core.req (decide (size < 2^64)) []
  throw (wordsBytes [boolWord r.1, size] ++ replyBytes r.2)

/-! ### common/SignatureDecoder.sol -/

/-- `v`, `r` and `s` of the 65 bytes at `pos`. -/
def signatureSplit (signatures : CallBytes) (pos : Nat) : Tx (U256 × Bytes32 × Bytes32) := do
  let signaturePos := wmul 0x41 pos
  let r ← signatures.wordAt signaturePos
  let s ← signatures.wordAt (wadd signaturePos 0x20)
  let v ← signatures.wordAt (wadd signaturePos 0x21)
  return (Word256.ofNat (wand v.val 0xff), Word256.ofNat r.val, Word256.ofNat s.val)

/-! ### Safe.sol -/

@[external "getChainId()(uint256)"]
def getChainId : View U256 := do return Word256.ofNat (← View.chainid)

@[external "domainSeparator()(bytes32)"]
def domainSeparator : View Bytes32 := do
  let h ← hashBytes (wordsBytes [DOMAIN_SEPARATOR_TYPEHASH, ← View.chainid, ← View.address])
  return Word256.ofNat h

/-- The 66 bytes of a transaction that its owners sign. -/
def transactionData (to : Address) (value : U256) (data : CallBytes) (operation safeTxGas baseGas gasPrice : U256)
    (gasToken refundReceiver : Address) (_nonce : U256) : View (List Nat) := do
  let dataHash ← hashBytes (← data.bytes)
  let safeTxHash ← hashBytes (wordsBytes [SAFE_TX_TYPEHASH, to.val, value.val, dataHash, operation.val,
    safeTxGas.val, baseGas.val, gasPrice.val, gasToken.val, refundReceiver.val, _nonce.val])
  let domain ← domainSeparator
  return bytesOf 1 0x19 ++ bytesOf 1 0x01 ++ bytesOf 32 domain.val ++ bytesOf 32 safeTxHash

@[external "encodeTransactionData(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,uint256)(bytes)"]
def encodeTransactionData (to : Address) (value : U256) (data : CallBytes)
    (operation safeTxGas baseGas gasPrice : U256) (gasToken refundReceiver : Address) (_nonce : U256) :
    Tx (List Nat) := do
  isOperation operation
  returnBytes (encoded [.ofBytes
    (← transactionData to value data operation safeTxGas baseGas gasPrice gasToken refundReceiver _nonce)])

@[external "getTransactionHash(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,uint256)(bytes32)"]
def getTransactionHash (to : Address) (value : U256) (data : CallBytes)
    (operation safeTxGas baseGas gasPrice : U256) (gasToken refundReceiver : Address) (_nonce : U256) :
    Query Bytes32 := do
  isOperation operation
  let h ← hashBytes
    (← transactionData to value data operation safeTxGas baseGas gasPrice gasToken refundReceiver _nonce)
  return Word256.ofNat h

@[external "approveHash(bytes32)()"]
def approveHash (hashToApprove : Bytes32) : Tx Unit := do
  Core.req ((← S.owners.get (← sender)) ≠ 0) (stringPayload "GS030")
  S.approvedHashes.set (← sender) hashToApprove 1
  ApproveHash.emit hashToApprove (← sender)

@[external "nonce()(uint256)"]
def nonce : View U256 := S.nonce.get

@[external "signedMessages(bytes32)(uint256)"]
def signedMessages (hash : Bytes32) : View U256 := S.signedMessages.get hash

@[external "approvedHashes(address,bytes32)(uint256)"]
def approvedHashes (owner : Address) (hash : Bytes32) : View U256 := S.approvedHashes.get owner hash

@[external "VERSION()(string)"]
def VERSION : View (List Nat) := return abiString! "1.4.1"

/-- `isValidSignature(data, signature)` of the contract `owner`. The stub of
    `interface!` sends bytes of the calldata, and `data` can be made here. -/
def isValidSignature (owner : Address) (data : List Nat) (signature : CallBytes) : Tx Bytes32 := do
  let r ← Tx.static owner.val (W - 2) (bytesOf 4 ISignatureValidator.isValidSignature.selector ++
    encoded [.ofBytes data, .ofBytes (← signature.bytes)])
  succeed r
  Core.req (decide (32 ≤ (← replySize r.2))) []
  let answer ← replyWord r.2 0
  Core.req (decide (wand answer.val (2^224-1) = 0)) []
  return Word256.ofNat answer.val

def checkNSignatures_ (dataHash : Bytes32) (data : List Nat) (signatures : CallBytes) (requiredSignatures : U256) :
    Tx Unit := do
  Core.req (decide ((← SafeMath.mul requiredSignatures 65).val ≤ signatures.len)) (stringPayload "GS020")
  let mut lastOwner : Address := 0
  for i in [0:requiredSignatures.val] do
    let (v, r, s) ← signatureSplit signatures i
    let currentOwner ← if v = 0 then do
        Core.req (decide ((← hashBytes data) = dataHash.val)) (stringPayload "GS027")
        let currentOwner := Address.ofWord r.val
        let s : U256 := Word256.ofNat s.val
        Core.req (s ≥ (← SafeMath.mul requiredSignatures 65)) (stringPayload "GS021")
        Core.req (decide ((← SafeMath.add s 32).val ≤ signatures.len)) (stringPayload "GS022")
        let contractSignatureLen ← signatures.wordAt s.val
        Core.req (decide ((← SafeMath.add (← SafeMath.add s 32) contractSignatureLen).val ≤ signatures.len))
          (stringPayload "GS023")
        let contractSignature ← signatures.slice (wadd s.val 32) contractSignatureLen.val
        Core.req ((← isValidSignature currentOwner data contractSignature) = EIP1271_MAGIC_VALUE) (stringPayload "GS024")
        pure currentOwner
      else if v = 1 then do
        let currentOwner := Address.ofWord r.val
        Core.req (← orElse ((← sender) = currentOwner)
            (do if (← S.approvedHashes.get currentOwner dataHash) ≠ 0 then return true else return false))
          (stringPayload "GS025")
        pure currentOwner
      else if v > 30 then do
        let h ← hashBytes (bytesOf 28 0x19457468657265756d205369676e6564204d6573736167653a0a3332 ++ bytesOf 32 dataHash.val)
        pure (Address.ofWord (← Tx.recover h (wsub v.val 4) r.val s.val))
      else do
        pure (Address.ofWord (← Tx.recover dataHash.val v.val r.val s.val))
    Core.req (← andThen (currentOwner > lastOwner)
        (do if (← S.owners.get currentOwner) ≠ 0 ∧ currentOwner ≠ SENTINEL_OWNERS then return true else return false))
      (stringPayload "GS026")
    lastOwner := currentOwner

def checkSignatures_ (dataHash : Bytes32) (data : List Nat) (signatures : CallBytes) : Tx Unit := do
  let _threshold ← S.threshold.get
  Core.req (_threshold > 0) (stringPayload "GS001")
  checkNSignatures_ dataHash data signatures _threshold

@[external "checkSignatures(bytes32,bytes,bytes)()"]
def checkSignatures (dataHash : Bytes32) (data signatures : CallBytes) : Tx Unit := do
  checkSignatures_ dataHash (← data.bytes) signatures

@[external "checkNSignatures(bytes32,bytes,bytes,uint256)()"]
def checkNSignatures (dataHash : Bytes32) (data signatures : CallBytes) (requiredSignatures : U256) : Tx Unit := do
  checkNSignatures_ dataHash (← data.bytes) signatures requiredSignatures

def handlePayment (gasUsed baseGas gasPrice : U256) (gasToken refundReceiver : Address) : Tx U256 := do
  let origin ← Tx.origin
  let receiver := if refundReceiver = 0 then Address.ofWord origin else refundReceiver
  if gasToken = 0 then
    let price : U256 := Word256.ofNat (← Tx.gasprice)
    let payment ← SafeMath.mul (← SafeMath.add gasUsed baseGas) (if gasPrice < price then gasPrice else price)
    let sent ← Tx.call receiver.val payment.val (if payment = 0 then 2300 else 0) []
    Core.req sent.1 (stringPayload "GS011")
    return payment
  else
    let payment ← SafeMath.mul (← SafeMath.add gasUsed baseGas) gasPrice
    Core.req (← transferToken gasToken receiver payment) (stringPayload "GS012")
    return payment

@[external "setup(address[],uint256,address,bytes,address,address,uint256,address)()"]
def setup (_owners : CallArray Address) (_threshold : U256) (to : Address) (data : CallBytes)
    (fallbackHandler paymentToken : Address) (payment : U256) (paymentReceiver : Address) : Tx Unit := do
  setupOwners _owners _threshold
  if fallbackHandler ≠ 0 then internalSetFallbackHandler fallbackHandler
  setupModules to data
  if payment > 0 then let _ ← handlePayment payment 0 1 paymentToken paymentReceiver
  SafeSetup.emit (← sender) _owners _threshold to fallbackHandler

@[external "execTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes)(bool)", payable]
def execTransaction (to : Address) (value : U256) (data : CallBytes) (operation safeTxGas baseGas gasPrice : U256)
    (gasToken refundReceiver : Address) (signatures : CallBytes) : Tx Bool := do
  isOperation operation
  let nonce ← S.nonce.get
  let txHashData ← transactionData to value data operation safeTxGas baseGas gasPrice gasToken refundReceiver nonce
  S.nonce.set (Word256.ofNat (wadd nonce.val 1))
  let txHash : Bytes32 := Word256.ofNat (← hashBytes txHashData)
  checkSignatures_ txHash txHashData signatures
  let guard ← getGuard
  if guard ≠ 0 then
    Guard.checkTransaction guard to value data operation safeTxGas baseGas gasPrice gasToken refundReceiver signatures
      (← sender)
  let least := SafeMath.max (Word256.ofNat (wdiv (wmul safeTxGas.val 64) 63)) (Word256.ofNat (wadd safeTxGas.val 2500))
  Core.req (decide (wadd least.val 500 ≤ (← gas))) (stringPayload "GS010")
  let before : U256 := Word256.ofNat (← gas)
  let txGas ← if gasPrice = 0 then pure (Word256.ofNat (wsub (← gas) 2500)) else pure safeTxGas
  let (success, _) ← execute to value data operation txGas
  let gasUsed ← SafeMath.sub before (Word256.ofNat (← gas))
  Core.req (success || safeTxGas ≠ 0 || gasPrice ≠ 0) (stringPayload "GS013")
  let payment ← if gasPrice > 0 then handlePayment gasUsed baseGas gasPrice gasToken refundReceiver else pure 0
  if success then ExecutionSuccess.emit txHash payment else ExecutionFailure.emit txHash payment
  if guard ≠ 0 then Guard.checkAfterExecution guard txHash success
  return success

set_option maxRecDepth 64000 in
tx_dispatch dispatch [addOwnerWithThreshold, removeOwner, swapOwner, changeThreshold_, getThreshold, isOwner, getOwners,
  enableModule, disableModule, execTransactionFromModule, execTransactionFromModuleReturnData, isModuleEnabled,
  getModulesPaginated, setFallbackHandler, setGuard, getStorageAt, simulateAndRevert,
  getChainId, domainSeparator, encodeTransactionData, getTransactionHash, approveHash, nonce, signedMessages, approvedHashes, VERSION,
  checkSignatures, checkNSignatures, setup, execTransaction]
  receive receive_ fallback fallback_

def construct : Tx Unit := S.threshold.set 1

tx_constructor create := construct

end Safe
