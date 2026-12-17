import Adder.Precompiles
open Adder.Surface

@[external "hashInput(bytes)(bytes32)"]
def hashInput [CallCtx] (b : BytesSlice) : May Bytes32 := sha256 b

@[external "recover(bytes32,uint256,uint256,uint256)(address)"]
def recover [CallCtx] (h : Bytes32) (v r s : U256) : May Address := ecrecover h v r s

@[external "verifyP256(bytes32,uint256,uint256,uint256,uint256)(bool)"]
def verifyP256 [CallCtx] (h : Bytes32) (r s x y : U256) : May Bool := p256Verify h r s x y

@[external "power(uint256,uint256,uint256)(uint256)"]
def power [CallCtx] (b e m : U256) : May U256 := modexp b e m
