-- SPDX-License-Identifier: MIT
/- The SHA2-256 helpers of EfficientHashLib.sol of Solady: the hash of a word, of
   some bytes and of a part of them, by the precompile at address 2. The
   original has the last three twice, for bytes in the memory of a caller in
   Solidity and in the calldata. A call of a contract has them in the calldata,
   so here is one of each. Where the precompile fails, which no input makes it
   do, the original ends with `invalid` and this reverts with no data. -/
import Tarn.Precompiles

open Tarn.Surface

/-- The hash of the bytes from `first` up to `last`, which is not past their
    end, and of none if `last` is no higher. -/
def between [CallCtx] (b : BytesSlice) (first last : Nat) : May Bytes32 :=
  sha256 ⟨Tarn.wadd b.off first, if first < last then Tarn.wsub last first else 0⟩

/-- The same with any `last`, which is cut to the length. -/
def part [CallCtx] (b : BytesSlice) (first last : U256) : May Bytes32 :=
  between b first.val (if b.len < last.val then b.len else last.val)

def rest [CallCtx] (b : BytesSlice) (first : U256) : May Bytes32 :=
  between b first.val b.len

@[external "sha2(bytes32)(bytes32)"]
def sha2Word [CallCtx] (b : Bytes32) : May Bytes32 := sha256Words #[⟨b.val, b.bound⟩]

@[external "sha2(bytes,uint256,uint256)(bytes32)"]
def sha2Part [CallCtx] (b : BytesSlice) (first last : U256) : May Bytes32 := part b first last

@[external "sha2(bytes,uint256)(bytes32)"]
def sha2From [CallCtx] (b : BytesSlice) (first : U256) : May Bytes32 := rest b first

@[external "sha2(bytes)(bytes32)"]
def sha2All [CallCtx] (b : BytesSlice) : May Bytes32 := sha256 b
