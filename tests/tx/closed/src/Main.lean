/- Word inputs and two widths of STATICCALL address. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx

def sha2Word (b : Bytes32) : Tx Bytes32 := do
  let digest ← Tx.precompile .sha256 [b.val]
  return Word256.ofNat digest

def p256 (x : U256) : Tx U256 := do
  let result ← Tx.precompile .p256Verify [x.val,0,0,0,0]
  return Word256.ofNat result

def echoWords (x y : U256) : Tx (List Nat) := do
  let data ← Tx.precompileReply .identity [x.val,y.val]
  Tx.relay data

def addPoint (x y u v : U256) : Tx (List Nat) := do
  let data ← Tx.precompileReply .bn254Add [x.val,y.val,u.val,v.val]
  Tx.relay data

def mulPoint (x y n : U256) : Tx (List Nat) := do
  let data ← Tx.precompileReply .bn254Mul [x.val,y.val,n.val]
  let a ← Tx.replyWord data 0
  let b ← Tx.replyWord data 32
  return [a.val,b.val]

def pairing (input : CallBytes) : Tx U256 := do
  return Word256.ofNat (← Tx.precompileSlice .bn254Pairing input.off input.len)

def power (input : CallBytes) : Tx (List Nat) := do
  let data ← Tx.precompileSliceReply .modexp input.off input.len
  Tx.relay data

def ripemd (x : U256) : Tx U256 := do
  return Word256.ofNat (← Tx.precompile .ripemd160 [x.val])

def signature (h v r s : U256) : Tx U256 := do
  return Word256.ofNat (← Tx.precompile .ecRecover [h.val,v.val,r.val,s.val])

contract dispatch [
  sha2Word "sha2(bytes32)(bytes32)",
  p256 "verify(uint256)(uint256)",
  echoWords "echo(uint256,uint256)(uint256,uint256)",
  addPoint "ecAdd(uint256,uint256,uint256,uint256)(uint256,uint256)",
  mulPoint "ecMul(uint256,uint256,uint256)(uint256,uint256)",
  pairing "pair(bytes)(uint256)",
  power "power(bytes)(uint256,uint256)",
  ripemd "ripemd(uint256)(uint256)",
  signature "recover(uint256,uint256,uint256,uint256)(uint256)"
]
