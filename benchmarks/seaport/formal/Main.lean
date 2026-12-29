-- SPDX-License-Identifier: MIT
/- Seaport 1.6, basic-order path (P1): the two names of `fulfillBasicOrder` and
   all that they reach, with the views and the counter. Each section has the
   name of the file that it is from. README.md says what is left out and what
   differs. -/
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

namespace Seaport

struct! OrderStatus { isValidated : Bool, isCancelled : Bool, numerator : U120, denominator : U120 }

-- The slots of the original in its order.
storage! S {
  _counters : Mapping Address U256,
  _orderStatus : Mapping Bytes32 OrderStatus,
  _contractNonces : Mapping Address U256
}

immutables! I { CHAIN_ID : U256, DOMAIN_SEPARATOR : U256, CONDUIT_CONTROLLER : Address, CONDUIT_CREATION_CODE_HASH : U256 }

event! CounterIncremented (newCounter : U256) (indexed offerer : Address)

error! BadContractSignature
error! BadReturnValueFromERC20OnTransfer (token : Address) (from : Address) (to : Address) (amount : U256)
error! InsufficientNativeTokensSupplied
error! InvalidBasicOrderParameterEncoding
error! InvalidCallToConduit (conduit : Address)
error! InvalidConduit (conduitKey : Bytes32) (conduit : Address)
error! InvalidERC721TransferAmount (amount : U256)
error! InvalidMsgValue (value : U256)
error! InvalidRestrictedOrder (orderHash : Bytes32)
error! InvalidSignature
error! InvalidSigner
error! InvalidTime (startTime : U256) (endTime : U256)
error! MissingItemAmount
error! MissingOriginalConsiderationItems
error! NativeTokenTransferGenericFailure (account : Address) (amount : U256)
error! NoContract (account : Address)
error! NoReentrantCalls
error! OrderIsCancelled (orderHash : Bytes32)
error! OrderPartiallyFilled (orderHash : Bytes32)
error! TokenTransferGenericFailure (token : Address) (from : Address) (to : Address) (identifier : U256) (amount : U256)
error! UnusedItemParameters
/-- `BadSignatureV(uint8)`, whose argument `error!` has no type for. -/
def BadSignatureV (v : Nat) : List Nat := callData 0x1f003d0a [v]
tx_inline BadSignatureV

/-! ### ConsiderationConstants.sol -/

/-- The slot of the guard, transient. 1 is entered, 2 entered and native tokens
    are taken. -/
abbrev REENTRANCY_GUARD_SLOT : Nat := 0x929eee14

abbrev OFFER_ITEM_TYPEHASH : Nat := 0xa66999307ad1bb4fde44d13a5d710bd7718e0c87c1eef68a571629fbf5b93d02
abbrev CONSIDERATION_ITEM_TYPEHASH : Nat := 0x42d81c6929ffdc4eb27a0808e40e82516ad42296c166065de7f812492304ff6e
abbrev ORDER_TYPEHASH : Nat := 0xfa445660b7e21515a59617fcd68910b487aa5808b8abda3d78bc85df364b2c2f
abbrev DOMAIN_TYPEHASH : Nat := 0x8b73c3c69bb8fe3d512ecc4cf759cc79239f7b179b0ffacaa9a75d522b39400f
/-- `keccak256("Seaport")` and `keccak256("1.6")`. -/
abbrev NAME_HASH : Nat := 0x32b5c112df393a49218d7552f96b2eeb829dfb4272f4f24eef510a586b85feef
abbrev VERSION_HASH : Nat := 0x95f740a33d720b7cd93c75d515ac95ca3bbaa2594cce46ea48e00974ea8fcd14
/-- The topic of `OrderFulfilled(bytes32,address,address,address,(uint8,address,uint256,uint256)[],(uint8,address,uint256,uint256,address)[])`. -/
abbrev ORDER_FULFILLED : Nat := 0x9d9af8e38d66c62e2c12f0225249fd9d721c54b83f48d9352c97c6cacdcb6f31
abbrev EIP1271_SELECTOR : Nat := 0x1626ba7e00000000000000000000000000000000000000000000000000000000
abbrev EXECUTE : Nat := 0x4ce34aa2
abbrev AUTHORIZE_ORDER : Nat := 0x01e4d72a
abbrev VALIDATE_ORDER : Nat := 0x17b1f942

/-! Where the words of `BasicOrderParameters` lie, `BasicOrder_*_cdPtr`. -/

abbrev considerationToken : Nat := 0x24
abbrev considerationIdentifier : Nat := 0x44
abbrev considerationAmount : Nat := 0x64
abbrev offerer : Nat := 0x84
abbrev zone : Nat := 0xa4
abbrev offerToken : Nat := 0xc4
abbrev offerIdentifier : Nat := 0xe4
abbrev offerAmount : Nat := 0x104
abbrev basicOrderType : Nat := 0x124
abbrev startTime : Nat := 0x144
abbrev endTime : Nat := 0x164
abbrev zoneHash : Nat := 0x184
abbrev salt : Nat := 0x1a4
abbrev offererConduit : Nat := 0x1c4
abbrev fulfillerConduit : Nat := 0x1e4
abbrev totalOriginal : Nat := 0x204
abbrev recipientsHead : Nat := 0x224
abbrev signatureHead : Nat := 0x244
abbrev recipientsLength : Nat := 0x264
abbrev recipientsData : Nat := 0x284

def word (at_ : Nat) : View Nat := do return (← View.argument at_).val
def addressAt (at_ : Nat) : View Address := do return Address.ofWord (← word at_)
def sender : View Address := do return Address.ofWord (← View.caller)
tx_inline word
tx_inline addressAt
tx_inline sender

/-! ### ReentrancyGuard.sol -/

def assertNonReentrant : Tx Unit := do
  Core.req ((← tload REENTRANCY_GUARD_SLOT) = 0) NoReentrantCalls

def setReentrancyGuard : Tx Unit := do
  assertNonReentrant
  tstore REENTRANCY_GUARD_SLOT 1

def clearReentrancyGuard : Tx Unit := tstore REENTRANCY_GUARD_SLOT 0

def assertAcceptingNativeTokens : Tx Unit := do
  Core.req ((← tload REENTRANCY_GUARD_SLOT) = 2) (InvalidMsgValue (← received))

/-! ### LowLevelHelpers.sol -/

/-- `_revertWithReasonIfOneIsReturned`. -/
def revertWithReasonIfAny (reply : List Nat) : Tx Unit := do
  if (← replySize reply) ≠ 0 then bubble reply

/-- The first word of a reply, or zero for a shorter one. -/
def firstWord (reply : List Nat) : Tx U256 := do
  if 32 ≤ (← replySize reply) then replyWord reply 0 else return 0

/-! ### CounterManager.sol -/

@[external "incrementCounter()(uint256)"]
def incrementCounter : Tx U256 := do
  assertNonReentrant
  let quasiRandomNumber := wshr 128 (← Tx.blockhash (wsub (← Tx.number) 1))
  let newCounter : U256 := Word256.ofNat (wadd quasiRandomNumber (← S._counters.get (← sender)).val)
  S._counters.set (← sender) newCounter
  CounterIncremented.emit newCounter (← sender)
  return newCounter

@[external "getCounter(address)(uint256)"]
def getCounter (offerer : Address) : View U256 := S._counters.get offerer

/-! ### ConsiderationBase.sol and GettersAndDerivers.sol -/

def deriveDomainSeparator : View Nat := do
  hashBytes (wordsBytes [DOMAIN_TYPEHASH, NAME_HASH, VERSION_HASH, ← View.chainid, ← View.address])

def domainSeparator : View U256 := do
  if (← View.chainid) = (← I.CHAIN_ID).val then I.DOMAIN_SEPARATOR
  else return Word256.ofNat (← deriveDomainSeparator)

@[external "information()(string,bytes32,address)"]
def information : Tx (List Nat) := do
  let domainSeparator ← domainSeparator
  returnBytes (encoded [.ofBytes (bytesOf 3 0x312e36), .word domainSeparator.val, .word (← I.CONDUIT_CONTROLLER).val])

@[external "name()(string)"]
def name : View (List Nat) := return abiString! "Seaport"

def deriveEIP712Digest (domainSeparator orderHash : Nat) : View Nat :=
  hashBytes (bytesOf 2 0x1901 ++ wordsBytes [domainSeparator, orderHash])

/-- The address that CREATE2 gives the conduit of a key. -/
def deriveConduit (conduitKey : Nat) : View Address := do
  return Address.ofWord (← hashBytes (bytesOf 1 0xff ++ bytesOf 20 (← I.CONDUIT_CONTROLLER).val ++
    wordsBytes [conduitKey, (← I.CONDUIT_CREATION_CODE_HASH).val]))

def ternary (c : Prop) [Decidable c] (a b : Nat) : Nat := wxor b (wmul (boolWord (decide c)) (wxor b a))

/-- `_lookupBulkOrderTypehash`: the type hash of a tree of orders by its height. -/
def lookupBulkOrderTypehash (h : Nat) : View Nat := do
  if h < 9 then
    if h < 5 then
      if h < 3 then
        return ternary (h = 1)
          0x3ca2711d29384747a8f61d60aad3c450405f7aaff5613541dee28df2d6986d32
          0xbf8e29b89f29ed9b529c154a63038ffca562f8d7cd1e2545dda53a1b582dde30
      else
        return ternary (h = 3)
          0x53c6f6856e13104584dd0797ca2b2779202dc2597c6066a42e0d8fe990b0024d
          0xa02eb7ff164c884e5e2c336dc85f81c6a93329d8e9adf214b32729b894de2af1
    else
      if h < 7 then
        return ternary (h = 5)
          0x39c9d33c18e050dda0aeb9a8086fb16fc12d5d64536780e1da7405a800b0b9f6
          0x1c19f71958cdd8f081b4c31f7caf5c010b29d12950be2fa1c95070dc47e30b55
      else
        return ternary (h = 7)
          0xca74fab2fece9a1d58234a274220ad05ca096a92ef6a1ca1750b9d90c948955c
          0x7ff98d9d4e55d876c5cfac10b43c04039522f3ddfb0ea9bfe70c68cfb5c7cc14
  else if h < 17 then
    if h < 13 then
      if h < 11 then
        return ternary (h = 9)
          0xbed7be92d41c56f9e59ac7a6272185299b815ddfabc3f25deb51fe55fe2f9e8a
          0xd1d97d1ef5eaa37a4ee5fbf234e6f6d64eb511eb562221cd7edfbdde0848da05
      else
        return ternary (h = 11)
          0x896c3f349c4da741c19b37fec49ed2e44d738e775a21d9c9860a69d67a3dae53
          0xbb98d87cc12922b83759626c5f07d72266da9702d19ffad6a514c73a89002f5f
    else
      if h < 15 then
        return ternary (h = 13)
          0xe6ae19322608dd1f8a8d56aab48ed9c28be489b689f4b6c91268563efc85f20e
          0x6b5b04cbae4fcb1a9d78e7b2dfc51a36933d023cf6e347e03d517b472a852590
      else
        return ternary (h = 15)
          0xd1eb68309202b7106b891e109739dbbd334a1817fe5d6202c939e75cf5e35ca9
          0x1da3eed3ecef6ebaa6e5023c057ec2c75150693fd0dac5c90f4a142f9879fde8
  else
    if h < 21 then
      if h < 19 then
        return ternary (h = 17)
          0xeee9a1392aa395c7002308119a58f2582777a75e54e0c1d5d5437bd2e8bf6222
          0xc3939feff011e53ab8c35ca3370aad54c5df1fc2938cd62543174fa6e7d85877
      else
        return ternary (h = 19)
          0x0efca7572ac20f5ae84db0e2940674f7eca0a4726fa1060ffc2d18cef54b203d
          0x5a4f867d3d458dabecad65f6201ceeaba0096df2d0c491cc32e6ea4e64350017
    else
      if h < 23 then
        return ternary (h = 21)
          0x80987079d291feebf21c2230e69add0f283cee0b8be492ca8050b4185a2ff719
          0x3bd8cff538aba49a9c374c806d277181e9651624b3e31111bc0624574f8bca1d
      else
        return ternary (h = 23)
          0x5d6a3f098a0bc373f808c619b1bb4028208721b3c4f8d6bc8a874d659814eb76
          0x1d51df90cba8de7637ca3e8fe1e3511d1dc2f23487d05dbdecb781860c21ac1c

/-! ### Verifiers.sol and SignatureVerification.sol -/

/-- `_computeBulkOrderProof`: the root over a leaf. A bit of the key says on
    which side the node of a level is. -/
def bulkOrderRoot (key : Nat) (proof height leaf : Nat) : Tx U256 := tarn_do
  let mut node : U256 := Word256.ofNat leaf
  for i in [0:height] do
    let sibling ← word (wadd proof (wmul 32 i))
    if wand (wshr i key) 1 = 0 then
      node := Word256.ofNat (← hashBytes (wordsBytes [node.val, sibling]))
    else
      node := Word256.ofNat (← hashBytes (wordsBytes [sibling, node.val]))
  return node

/-- `isValidSignature` of the signer. `length` is that of the signature without
    the proof of a bulk order, and `v` its last byte. -/
def assertValidEIP1271Signature (signer : Address) (originalDigest : Nat) (signature : CallBytes) (length v : Nat) : Tx Unit := do
  let reply ← Tx.static signer.val (W-2) (bytesOf 4 0x1626ba7e ++
    wordsBytes [originalDigest, 0x40, signature.len] ++ (← signature.bytes))
  if ¬ reply.1 then
    revertWithReasonIfAny reply.2
    throw BadContractSignature
  if (← firstWord reply.2).val ≠ EIP1271_SELECTOR then
    if (← codeSize signer.val) ≠ 0 then throw BadContractSignature
    if wsub 65 length > 1 then throw InvalidSignature
    if length = 65 then Core.req (decide (v = 27 ∨ v = 28)) (BadSignatureV v)
    throw InvalidSigner

def verifySignature (offerer : Address) (orderHash : Nat) (signature : CallBytes) : Tx Unit := do
  if offerer ≠ (← sender) then
    let domainSeparator ← domainSeparator
    let originalDigest ← deriveEIP712Digest domainSeparator.val orderHash
    let mut length : U256 := Word256.ofNat signature.len
    let mut digest : U256 := Word256.ofNat originalDigest
    -- `_isValidBulkOrderSize`: 64 or 65 bytes, a key of 3 and 1 to 24 words.
    if wsub length.val 0x63 < 0x2e2 ∧ wand (wadd length.val 0x1d) 31 < 2 then
      let signatureLength := wsub 65 (wand length.val 1)
      let height := wshr 5 (wsub length.val signatureLength)
      let keyAt := wadd signature.off signatureLength
      let root ← bulkOrderRoot (wshr 232 (← word keyAt)) (wadd keyAt 3) height orderHash
      let bulkOrderHash ← hashBytes (wordsBytes [← lookupBulkOrderTypehash height, root.val])
      digest := Word256.ofNat (← deriveEIP712Digest domainSeparator.val bulkOrderHash)
      length := Word256.ofNat signatureLength
    let mut recoveredSigner : U256 := 0
    let mut v : U256 := 0
    if wsub 65 length.val ≤ 1 then
      let originalS ← word (wadd signature.off 32)
      let mut s : U256 := Word256.ofNat originalS
      v := Word256.ofNat (wshr 248 (← word (wadd signature.off 64)))
      if length ≠ 65 then
        v := Word256.ofNat (wadd (wshr 255 originalS) 27)
        s := Word256.ofNat (wand originalS (2^255-1))
      recoveredSigner := Word256.ofNat (← Tx.recover digest.val v.val (← word signature.off) s.val)
    if ¬ (offerer.val = recoveredSigner.val ∧ offerer.val > 0) then
      assertValidEIP1271Signature offerer originalDigest signature length.val v.val

/-! ### OrderValidator.sol -/

@[external "getOrderStatus(bytes32)(bool,bool,uint256,uint256)"]
def getOrderStatus (orderHash : Bytes32) : View (List Nat) := do
  let status ← S._orderStatus.at orderHash
  return [boolWord (← OrderStatus.isValidated.getAt status), boolWord (← OrderStatus.isCancelled.getAt status),
    (← OrderStatus.numerator.getAt status).val, (← OrderStatus.denominator.getAt status).val]

@[external "getContractOffererNonce(address)(uint256)"]
def getContractOffererNonce (contractOfferer : Address) : View U256 := S._contractNonces.get contractOfferer

/-- `_validateBasicOrder`, with the checks of `_verifyOrderStatus`. -/
def validateBasicOrder (orderHash : Bytes32) : Tx (At OrderStatus) := do
  let status ← S._orderStatus.at orderHash
  Core.req (!(← OrderStatus.isCancelled.getAt status)) (OrderIsCancelled orderHash)
  Core.req ((← OrderStatus.numerator.getAt status) = 0) (OrderPartiallyFilled orderHash)
  if ¬ (← OrderStatus.isValidated.getAt status) then
    let lengthAt := wadd 0x24 (wand (← word signatureHead) 0xffffffff)
    verifySignature (← addressAt offerer) orderHash.val ⟨wadd lengthAt 32, wand (← word lengthAt) 0xffffffff⟩
  return status

/-- `OrderStatus_ValidatedAndNotCancelledAndFullyFilled`. -/
def updateBasicOrderStatus (status : At OrderStatus) : Tx Unit :=
  sstore status.base 0x10000000000000000000000000000010001

/-! ### TokenTransferrer.sol -/

def performERC20Transfer (token from_ to : Address) (amount : U256) : Tx Unit := do
  let reply ← Tx.call token.val 0 (← gas) (callData 0x23b872dd [from_.val, to.val, amount.val])
  if ¬ reply.1 then
    revertWithReasonIfAny reply.2
    throw (TokenTransferGenericFailure token from_ to 0 amount)
  if (← replySize reply.2) = 0 then
    Core.req (decide ((← codeSize token.val) ≠ 0)) (NoContract token)
  else
    Core.req (decide ((← firstWord reply.2).val = 1)) (BadReturnValueFromERC20OnTransfer token from_ to amount)

def performERC721Transfer (token from_ to : Address) (identifier : U256) : Tx Unit := do
  Core.req (decide ((← codeSize token.val) ≠ 0)) (NoContract token)
  let reply ← Tx.call token.val 0 (← gas) (callData 0x23b872dd [from_.val, to.val, identifier.val])
  if ¬ reply.1 then
    revertWithReasonIfAny reply.2
    throw (TokenTransferGenericFailure token from_ to identifier 1)

def performERC1155Transfer (token from_ to : Address) (identifier amount : U256) : Tx Unit := do
  Core.req (decide ((← codeSize token.val) ≠ 0)) (NoContract token)
  let reply ← Tx.call token.val 0 (← gas) (callData 0xf242432a [from_.val, to.val, identifier.val, amount.val, 0xa0, 0])
  if ¬ reply.1 then
    revertWithReasonIfAny reply.2
    throw (TokenTransferGenericFailure token from_ to identifier amount)

/-! ### Executor.sol -/

def assertNonZeroAmount (amount : U256) : Tx Unit := do
  Core.req (amount ≠ 0) MissingItemAmount

def transferNativeTokens (to : Address) (amount : U256) : Tx Unit := do
  assertNonZeroAmount amount
  let reply ← Tx.call to.val amount.val (← gas) []
  if ¬ reply.1 then
    revertWithReasonIfAny reply.2
    throw (NativeTokenTransferGenericFailure to amount)

/-- What `_callConduitUsingOffsets` asks of the reply. -/
def checkConduit (conduitKey : Nat) (conduit : Address) (reply : Bool × List Nat) : Tx Unit := do
  if ¬ reply.1 then
    revertWithReasonIfAny reply.2
    throw (InvalidCallToConduit conduit)
  Core.req (decide (wshr 224 (← firstWord reply.2).val = EXECUTE)) (InvalidConduit (Word256.ofNat conduitKey) conduit)

/-- One `ConduitTransfer`. -/
def item (itemType : Nat) (token from_ to : Address) (identifier amount : U256) : List Nat :=
  [itemType, token.val, from_.val, to.val, identifier.val, amount.val]

/-- `_trigger` for a single item. -/
def execute (conduitKey : Nat) (itemType : Nat) (token from_ to : Address) (identifier amount : U256) : Tx Unit := do
  let conduit ← deriveConduit conduitKey
  checkConduit conduitKey conduit (← Tx.call conduit.val 0 (← gas)
    (callData EXECUTE [0x20, 1, itemType, token.val, from_.val, to.val, identifier.val, amount.val]))
tx_inline item

/-! ### ZoneInteraction.sol and ConsiderationEncoder.sol -/

/-- One `ReceivedItem`, for the additional recipient at a place. -/
def receivedItem (itemType token : Nat) (at_ : Nat) : View (List Nat) := do
  return [itemType, token, 0, ← word at_, ← word (wadd at_ 32)]
tx_inline receivedItem

/-- `isRestrictedAndCallerNotZone`. -/
def callsZone (orderType : Nat) : View Bool := do
  return decide (orderType > 1 ∧ (← View.caller) ≠ (← word zone))

/-- A call of `authorizeOrder` or of `validateOrder`. The zone answers with the
    selector. `hashes` is the array of the hashes of all orders with its length:
    empty before the order is filled, and then this one. -/
def callZone (selector : Nat) (orderHash : Nat) (offered received additional token : Nat) (hashes : List Nat) : Tx Unit := tarn_do
  let count ← word recipientsLength
  let mut items : List Nat := []
  for i in [0:count] do
    items := items ++ (← receivedItem additional token (wadd recipientsData (wmul 64 i)))
  let after := wadd 0x2a0 (wmul 0xa0 count)
  let reply ← Tx.call (← word zone) 0 (← gas) (bytesOf 4 selector ++ (wordsBytes [0x20,
    orderHash, ← caller, ← word offerer, 0x140, 0x1e0, after, wadd after 32, ← word startTime, ← word endTime, ← word zoneHash,
    1, offered, ← word offerToken, ← word offerIdentifier, ← word offerAmount,
    wadd count 1, received, ← word considerationToken, ← word considerationIdentifier, ← word considerationAmount, ← word offerer] ++
    wordsBytes items ++ wordsBytes (0 :: hashes)))
  if ¬ reply.1 then
    revertWithReasonIfAny reply.2
    throw (InvalidRestrictedOrder (Word256.ofNat orderHash))
  Core.req (decide ((← firstWord reply.2).val = wshl 224 selector)) (InvalidRestrictedOrder (Word256.ofNat orderHash))
tx_inline callsZone

/-! ### BasicOrderFulfiller.sol -/

/-- `_assertValidBasicOrderParameters`. -/
def assertValidBasicOrderParameters : Tx Unit := do
  Core.req (decide ((← word 4) = 0x20) && decide ((← word recipientsHead) = 0x240) &&
    decide ((← word signatureHead) = wadd 0x260 (wshl 6 (← word recipientsLength))) &&
    decide ((← word basicOrderType) < 24) &&
    decide (wor (wor (← word offerer) (← word zone)) (wor (← word offerToken) (← word considerationToken)) < 2^160))
    InvalidBasicOrderParameterEncoding

/-- `_prepareBasicFulfillmentFromCalldata` up to the event. -/
def prepareBasicFulfillment (orderType received additional token offered : Nat) : Tx Nat := tarn_do
  setReentrancyGuard
  assertValidBasicOrderParameters
  let now ← Tx.timestamp
  let start ← word startTime
  let end_ ← word endTime
  Core.req (decide (start ≤ now) && decide (end_ > now)) (InvalidTime (Word256.ofNat start) (Word256.ofNat end_))
  let count ← word recipientsLength
  Core.req (decide (count ≥ (← word totalOriginal))) MissingOriginalConsiderationItems
  Core.req (decide (count < 2^59)) []
  let total ← word totalOriginal
  -- It follows from the two before. The loop asks for the bound by itself.
  Core.req (decide (total < 2^59)) []
  -- The hashes of the recipients that the offerer signed.
  let mut considerationHashes : List Nat := []
  for i in [0:total] do
    let at_ := wadd recipientsData (wmul 64 i)
    let amount ← word at_
    considerationHashes := considerationHashes ++
      [← hashBytes (wordsBytes [CONSIDERATION_ITEM_TYPEHASH, additional, token, 0, amount, amount, ← word (wadd at_ 32)])]
  let primary ← hashBytes (wordsBytes [CONSIDERATION_ITEM_TYPEHASH, received, ← word considerationToken, ← word considerationIdentifier,
    ← word considerationAmount, ← word considerationAmount, ← word offerer])
  let considerations ← hashBytes (wordsBytes [primary] ++ wordsBytes considerationHashes)
  -- The items of all recipients for the event, and the bits of every address.
  let mut items : List Nat := []
  let mut combined : U256 := 0
  for i in [0:count] do
    let at_ := wadd recipientsData (wmul 64 i)
    let recipient ← word (wadd at_ 32)
    combined := Word256.ofNat (wor combined.val recipient)
    items := items ++ [additional, token, 0, ← word at_, recipient]
  Core.req (decide (combined.val < 2^160)) InvalidBasicOrderParameterEncoding
  let offer ← hashBytes (wordsBytes [OFFER_ITEM_TYPEHASH, offered, ← word offerToken, ← word offerIdentifier, ← word offerAmount, ← word offerAmount])
  let offers ← hashBytes (wordsBytes [offer])
  let counter ← S._counters.get (← addressAt offerer)
  let orderHash ← hashBytes (wordsBytes [ORDER_TYPEHASH, ← word offerer, ← word zone, offers, considerations, orderType,
    start, end_, ← word zoneHash, ← word salt, ← word offererConduit, counter.val])
  logBytes [ORDER_FULFILLED, ← word offerer, ← word zone] (wordsBytes [orderHash, ← caller, 0x80, 0x120,
    1, offered, ← word offerToken, ← word offerIdentifier, ← word offerAmount,
    wadd count 1, received, ← word considerationToken, ← word considerationIdentifier, ← word considerationAmount, ← word offerer] ++
    wordsBytes items)
  return orderHash

/-- `_transferIndividual721Or1155Item`. -/
def transferIndividual721Or1155Item (itemType conduitKey : Nat) : Tx Unit := do
  let token ← addressAt offerToken
  let from_ ← addressAt offerer
  let identifier ← argument offerIdentifier
  let amount ← argument offerAmount
  if conduitKey ≠ 0 then execute conduitKey itemType token from_ (← sender) identifier amount
  else if itemType = 2 then
    Core.req (amount = 1) (InvalidERC721TransferAmount amount)
    performERC721Transfer token from_ (← sender) identifier
  else performERC1155Transfer token from_ (← sender) identifier amount

/-- `_transferNativeTokensAndFinalize`. -/
def transferNativeTokensAndFinalize : Tx Unit := tarn_do
  let mut nativeTokensRemaining ← received
  let count ← word recipientsLength
  for i in [0:count] do
    let at_ := wadd recipientsData (wmul 64 i)
    let additionalRecipientAmount ← argument at_
    let recipient ← addressAt (wadd at_ 32)
    Core.req (additionalRecipientAmount ≤ nativeTokensRemaining) InsufficientNativeTokensSupplied
    nativeTokensRemaining := Word256.ofNat (wsub nativeTokensRemaining.val additionalRecipientAmount.val)
    transferNativeTokens recipient additionalRecipientAmount
  let amount ← argument considerationAmount
  Core.req (amount ≤ nativeTokensRemaining) InsufficientNativeTokensSupplied
  transferNativeTokens (← addressAt offerer) amount
  if nativeTokensRemaining > amount then
    transferNativeTokens (← sender) (Word256.ofNat (wsub nativeTokensRemaining.val amount.val))

/-- What is left of the amount of the offerer after a recipient, who gets some. -/
def less (fromOfferer : Bool) (amount additional : U256) : Tx U256 := do
  let left ← amount - (if fromOfferer then additional else 0)
  assertNonZeroAmount additional
  return left

/-- Sends the items `first`, one for each additional recipient and the last one
    in one call of a conduit. -/
def accumulateAndTrigger (fromOfferer : Bool) (conduitKey : Nat) (token from_ to : Address) (whole : U256) (elements : Nat) (first : List Nat) : Tx Unit := tarn_do
  let conduit ← deriveConduit conduitKey
  let count ← word recipientsLength
  let mut amount := whole
  let mut items : List Nat := []
  for i in [0:count] do
    let at_ := wadd recipientsData (wmul 64 i)
    let additionalRecipientAmount ← argument at_
    amount ← less fromOfferer amount additionalRecipientAmount
    items := items ++ item 1 token from_ (← addressAt (wadd at_ 32)) 0 additionalRecipientAmount
  assertNonZeroAmount amount
  checkConduit conduitKey conduit (← Tx.call conduit.val 0 (← gas) (bytesOf 4 EXECUTE ++
    (wordsBytes ([0x20, elements] ++ first) ++ wordsBytes items ++ wordsBytes (item 1 token from_ to 0 amount))))

/-- `_transferERC20AndFinalize` and the last `_triggerIfArmed`. The accumulator
    holds the item of `nft` where `nftKey` is not zero. -/
def transferERC20AndFinalize (fromOfferer : Bool) (nftKey : Nat) (nftType : Nat) (nft nftFrom nftTo : Address) (nftId nftAmount : U256) : Tx Unit := tarn_do
  let base := if fromOfferer then 0xc4 else 0x24
  let token ← addressAt base
  Core.req ((← argument (wadd base 32)) = 0) UnusedItemParameters
  let conduitKey ← word (if fromOfferer then offererConduit else fulfillerConduit)
  let whole ← argument (wadd base 64)
  let mut from_ ← sender
  let mut to ← addressAt offerer
  if fromOfferer then
    from_ ← addressAt offerer
    to ← sender
  let count ← word recipientsLength
  if nftKey ≠ 0 ∧ nftKey ≠ conduitKey then
    -- The first transfer sends what is there, once its own amount is checked.
    if count ≠ 0 then
      let _ ← less fromOfferer whole (← argument recipientsData)
    else assertNonZeroAmount whole
    execute nftKey nftType nft nftFrom nftTo nftId nftAmount
  if conduitKey = 0 then
    let mut amount := whole
    for i in [0:count] do
      let at_ := wadd recipientsData (wmul 64 i)
      let additionalRecipientAmount ← argument at_
      amount ← less fromOfferer amount additionalRecipientAmount
      performERC20Transfer token from_ (← addressAt (wadd at_ 32)) additionalRecipientAmount
    assertNonZeroAmount amount
    performERC20Transfer token from_ to amount
  else
    if nftKey = conduitKey then
      accumulateAndTrigger fromOfferer conduitKey token from_ to whole (wadd count 2) (item nftType nft nftFrom nftTo nftId nftAmount)
    else accumulateAndTrigger fromOfferer conduitKey token from_ to whole (wadd count 1) []

/-- `_validateAndFulfillBasicOrder`. -/
def validateAndFulfillBasicOrder : Tx (List Nat) := do
  -- What solc asks of a pointer to a struct of 18 words.
  let size ← Core.callSize
  Core.req (decide (size ≥ 36)) []
  Core.req (decide ((← word 4) < 2^64) && decide (size ≥ wadd (← word 4) 0x244)) []
  let type ← word basicOrderType
  let orderType := wand type 3
  let route := wshr 2 type
  let value ← received
  let additional := boolWord (decide (route > 1))
  Core.req (decide (additional = boolWord (decide (value = 0)))) (InvalidMsgValue value)
  let fromOfferer := decide (route > 3)
  let token ← word (wadd considerationToken (wmul (boolWord fromOfferer) 0xa0))
  let received := wbyte route 0x0000010102030000000000000000000000000000000000000000000000000000
  let offered := wbyte route 0x0203020301010000000000000000000000000000000000000000000000000000
  let orderHash ← prepareBasicFulfillment orderType received additional token offered
  let status ← validateBasicOrder (Word256.ofNat orderHash)
  if (← callsZone orderType) then callZone AUTHORIZE_ORDER orderHash offered received additional token [0]
  updateBasicOrderStatus status
  let conduitKey ← word (if fromOfferer then fulfillerConduit else offererConduit)
  if additional = 0 then
    Core.req (decide (wor (← word considerationToken) (← word considerationIdentifier) = 0)) UnusedItemParameters
    transferIndividual721Or1155Item offered conduitKey
    transferNativeTokensAndFinalize
  else
    let base := if fromOfferer then 0x24 else 0xc4
    let nft ← addressAt base
    let identifier ← argument (wadd base 32)
    let amount ← argument (wadd base 64)
    let mut from_ ← addressAt offerer
    let mut to ← sender
    if fromOfferer then
      from_ ← sender
      to ← addressAt offerer
    let nftType := if route = 2 ∨ route = 4 then 2 else 3
    if nftType = 3 then assertNonZeroAmount amount
    if conduitKey = 0 then
      if nftType = 2 then
        Core.req (amount = 1) (InvalidERC721TransferAmount amount)
        performERC721Transfer nft from_ to identifier
      else performERC1155Transfer nft from_ to identifier amount
    transferERC20AndFinalize fromOfferer conduitKey nftType nft from_ to identifier amount
  if (← callsZone orderType) then callZone VALIDATE_ORDER orderHash offered received additional token [1, orderHash]
  clearReentrancyGuard
  return [1]

/-! ### Consideration.sol -/

@[external "fulfillBasicOrder((address,uint256,uint256,address,address,address,uint256,uint256,uint8,uint256,uint256,bytes32,uint256,bytes32,bytes32,uint256,(uint256,address)[],bytes))(bool)", payable]
def fulfillBasicOrder : Tx (List Nat) := validateAndFulfillBasicOrder

@[external "fulfillBasicOrder_efficient_6GL6yc((address,uint256,uint256,address,address,address,uint256,uint256,uint8,uint256,uint256,bytes32,uint256,bytes32,bytes32,uint256,(uint256,address)[],bytes))(bool)", payable]
def fulfillBasicOrder_efficient_6GL6yc : Tx (List Nat) := validateAndFulfillBasicOrder

def receive_ : Tx Unit := assertAcceptingNativeTokens

set_option maxRecDepth 64000 in
tx_dispatch dispatch [raw fulfillBasicOrder, raw fulfillBasicOrder_efficient_6GL6yc, incrementCounter, getOrderStatus, getCounter, information,
  getContractOffererNonce, name] receive receive_

/-! ### Deployment -/

/-- What the constructor keeps: the chain, the domain of EIP-712, the controller
    and the first word of its `getConduitCodeHashes()`. The original asks the
    controller for that. A constructor of Tarn makes no call. -/
def construct (conduitController : Address) (conduitCreationCodeHash : U256) : Tx (List Nat) := do
  let separator ← Core.hashPacked [(DOMAIN_TYPEHASH,0,32), (NAME_HASH,0,32), (VERSION_HASH,0,32), (← Tx.chainid,0,32), (← address,0,32)]
  return I.words (Word256.ofNat (← Tx.chainid)) (Word256.ofNat separator) conduitController conduitCreationCodeHash

tx_constructor create := construct

end Seaport
