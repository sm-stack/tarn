# Initcode and immutable words behind one runtime

The account has the checked code, then `Child.code`, then the operator:

```
Verified.code ++ Child.code ++ data        data.length = 32
```

`Verified.bytecode` says that these bytes do what `dispatch` in
[Main.lean](formal/Main.lean) does, wherever the account's own code is these
bytes. `Created.bytecode` says that the constructor returns them.

`make` runs `Child.code` with CREATE2. The operator may call it, and anyone
may once `open(true)` was called. The conditions of `make` and `setOpen` use
`¬`, `≠` and `||`.

`Tarn.toml` has `namespace = "Deployer"`, so the build writes
`formal/Deployer/Witness.lean` and `formal/Deployer/Creation.lean`.

[Negative.lean](formal/Negative.lean) has the changed codes that the checker
refuses. `evmrun/tests/deployer.rs` deploys and calls the bytes in revm.
