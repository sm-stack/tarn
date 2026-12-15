import Adder.Precompiles
open Adder.Surface

@[external] def copy [CallCtx] (input : BytesSlice) : May BytesSlice :=
  Adder.Surface.datacopy input
