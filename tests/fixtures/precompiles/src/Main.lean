import Tarn
open Tarn.Surface

def hashInput [CallCtx] (b : CallBytes) : May Bytes32 := sha256 b

def recover [CallCtx] (h : Bytes32) (v r s : U256) : May Address := ecrecover h v r s

def verifyP256 [CallCtx] (h : Bytes32) (r s x y : U256) : May Bool := p256Verify h r s x y

def power [CallCtx] (b e m : U256) : May U256 := modexp b e m

contract [hashInput "hashInput(bytes)(bytes32)", recover "recover(bytes32,uint256,uint256,uint256)(address)", verifyP256 "verifyP256(bytes32,uint256,uint256,uint256,uint256)(bool)", power "power(uint256,uint256,uint256)(uint256)"]
