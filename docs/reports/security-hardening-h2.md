# Stage h-2 security hardening

## What an audit establishes

The CLI embeds SHA-256 digests of `Lang.lean`, `Plain.lean`, `Evm.lean` and
`Check.lean` at build time. Audit requires byte-identical files at the
selected Adder checkout before and after checking the proof. These four
files are unchanged from `55f6ba9`.

Generated statements use root-qualified names. Audit constructs the expected
proposition from the configured entry, ABI routing and source signature.
It asks the Lean kernel to compare that proposition with the compiled
`Verified.bytecode` type and to compare `Verified.code` with the decoded
runtime. Every `codeAt` premise includes the address and exact bytes from
the corresponding `.adder/out/sat_N.hex` or ROM, including leading zeroes.
Audit reads local files and any supplied runtime bytes. It does not query a chain.

The source scan rejects prohibited proof and metaprogramming tokens,
unterminated comments and multiline strings. Lean 4.33's `leanchecker --fresh`
replays a single import closure from an empty environment. This includes
the export containing Main, all other project source modules, proof shards,
satellites and Statements. Replaying dependencies adds time even on cache hits.

Use a trusted CLI, checkout and toolchain. Isolate third-party builds because
Lake and Lean can execute project code. Review `src/Main.lean`, its imports
and generated wrappers, Prelude/Surface, Types, Cursor, ABI routing,
DynamicReturn (slice lengths wrap modulo `2^248`), Lang, Plain and Evm
to decide whether the specification expresses the intended behavior.

## Deployment and calls

Rebuild old outputs with `adder build` and refresh statements with
`adder verify` before running `adder audit`. Deploy satellites in reverse
manifest order or install the external ROM first. Main's constructor checks
each pinned address with `EXTCODEHASH` against the Keccak-256 of its runtime
and reverts on missing, empty or different code. Use the regenerated Main
CREATE2 address. Dependency addresses and runtime bytes stay unchanged.
The guards cost deployment gas only. The theorem still requires the pinned
code on every call and gives no gas bound.

The scalar and array satellite stub proofs require a decoded trace from
the fallthrough of `JUMPI` through `PUSH0 PUSH0 REVERT` to the success
destination. The generator supplies this proof by kernel reduction.

## Regression coverage

`make test` exercises altered core files, hidden tokens, namespace shadowing,
a forged compiled theorem with unchanged source, changed satellite bytes and
a failure branch changed to `POP` with consistent manifest metadata. The revm
tests check deployment order, wrong dependencies and successful calls with
identical output and gas. The c10 bundle, multi and consumer projects exercise
verification and fresh replay. Both generated Foundry deployment paths were
also exercised on the c10 bundle.
