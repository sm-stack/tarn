# Minimal ERC-721

[Main.lean](formal/Main.lean) has `balanceOf`, `ownerOf`, `getApproved`,
`approve` and `transferFrom` with both events, and a `mint` for the account
its constructor names. It is **not a complete ERC-721**: there are no
operators (`setApprovalForAll`), no `safeTransferFrom` with its call of the
receiver, no metadata and no ERC-165. Deploy `out/Creation.hex` followed by
one ABI word, the minter, which becomes the immutable word of the runtime.

## What is proved

`Verified.bytecode` in [Statements](formal/Statements.lean) states that the
672-byte runtime followed by the minter's word behaves as `dispatch`, **if
the account's code is exactly that**. `Created.bytecode` covers the creation
frame. [Spec](formal/Spec.lean) derives `transfer_result`: a transfer that
returned was of a token its `src` owned, was sent by that owner or the
approved account, and leaves `dst` as the owner.

That `balanceOf` counts the tokens of an account is not proved, nor that the
approval is clear afterwards in storage where two hashes collide.

## Checks

```sh
make -C tests/erc721 check audit   # offline
make -C tests/erc721 osaka         # needs forge and an installed solc 0.8.34
```

[Negative](formal/Negative.lean) keeps the approval, lets anybody transfer or
approve, credits two tokens, drops a write or a topic, mints twice, stops too
early or without the word it owes, and goes on where it has to stop. Each
is refused. The [runner](../../evmrun/examples/tokens.rs) sends 1,657 calls
to revm Osaka and compares output, logs and storage with a model.

Mean receipt gas of the successful calls, both at 2,000 runs.

| Method | Calls | Tarn | solc | Difference |
| --- | ---: | ---: | ---: | ---: |
| `approve` | 368 | 40,257 | 40,438 | −181 |
| `balanceOf` | 15 | 23,740 | 23,956 | −216 |
| `getApproved` | 300 | 25,665 | 25,767 | −102 |
| `mint` | 7 | 58,354 | 58,659 | −305 |
| `ownerOf` | 6 | 23,652 | 23,814 | −162 |
| `transferFrom` | 380 | 40,339 | 40,701 | −362 |
| Runtime bytes | | 672 | 1,085 | −413 |
| Init code bytes | | 732 | 1,211 | −479 |
