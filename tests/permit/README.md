# EIP-2612 permit

[Main.lean](formal/Main.lean) takes an allowance from a signature and spends
it with `transferFrom`. The digest is EIP-712's for the name "Tarn Permit",
version "1", the chain and this account. Precompile 1 names the signer. The
high root of a signature is refused, as OpenZeppelin does and EIP-2612 does
not ask. There is no `approve`, `transfer` or `name`.
Deploy `out/Creation.hex` followed by two ABI words, `owner` and `amount`.

## What is proved

`Verified.bytecode` in [Statements](formal/Statements.lean) states that the
1,089-byte runtime behaves as `dispatch` for every call and storage.
`Created.bytecode` covers the creation frame. [Spec](formal/Spec.lean)
derives `permit_result`: a permit that returned was in time, had the low `s`,
and ecrecover answered with the owner for the digest at the owner's nonce.
The nonce and the allowance are its only writes, with the Approval event.

Not proved: that ecrecover's answer is the account whose key signed, and
anything of Keccak-256. Both are parameters of the model. The type hashes are
compared with their texts by `#guard`, which evaluates and proves nothing.

## The status of ecrecover

The precompile fails only for lack of gas, which the model does not have. The
checker still requires that status zero reaches REVERT with empty data right
after the call ([Recover](../../formal/Tarn/Tx/Recover.lean)).
[Negative](formal/Negative.lean) drops that guard in four ways, and changes
the gas, the address, the input, the output and the tests of the source.
Each is refused.

## Checks

```sh
make -C tests/permit check audit   # offline
make -C tests/permit osaka         # needs forge and an installed solc 0.8.34
```

The [runner](../../evmrun/examples/tokens.rs) signs with secp256k1 code of its
own and sends 1,584 calls to revm Osaka: valid permits, then each field
changed by itself, another key, an expired deadline, a wrong nonce, a replay,
zero and out of range `r` and `s`, the high root and a dirty `v`. It then
repeats one valid permit at rising gas limits. At 85 of them ecrecover ran
out and the call reverted at the guard, with nothing stored.

Mean receipt gas of the successful calls, both at 2,000 runs.

| Method | Calls | Tarn | solc | Difference |
| --- | ---: | ---: | ---: | ---: |
| `permit` | 513 | 39,558 | 40,356 | −798 |
| `transferFrom` | 129 | 39,931 | 40,037 | −106 |
| `DOMAIN_SEPARATOR` | 1 | 21,362 | 21,560 | −198 |
| `allowance` | 1 | 24,217 | 24,490 | −273 |
| `balanceOf` | 2 | 23,730 | 23,900 | −170 |
| `nonces` | 2 | 23,774 | 23,922 | −148 |
| `totalSupply` | 1 | 23,255 | 23,311 | −56 |
| Runtime bytes | | 1,089 | 1,450 | −361 |
| Init code bytes | | 1,224 | 1,631 | −407 |
