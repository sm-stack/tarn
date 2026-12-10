# Modules, examples, tests, and code that is not ours

The verifier the language grows toward, each module of the library and
the optimizer, what each example and each test holds, and the code of
others kept in the repository with its licence.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## What was decided first

- The source language is Lean. We do not optimize existing Solidity or solc
  bytecode.
- The optimizer (Rust) is untrusted. A checker written in Lean is proved sound
  once, and every artifact is checked with `decide +kernel`. We do not prove
  the compiler.
- The default output is a contract of its own, deployed once and called from
  Solidity through an `interface` or an external `library` function. The
  theorem then covers every deployed byte and solc is not involved.
- The EVM model is our own, in Lean core. Proving it agrees with an existing
  Lean model is later work, in a separate package.

## The verifier the language grows toward

- The verifier the language grows toward is the leanSPHINCS verifier
  (`LeanSphincsLayeredAsm.sol` of partylikeits1983/leanSPHINCS, MIT; the
  scheme is EthLib's, PR #152): one pure function with a Lean
  specification, whose authors list as not proved what the checker here
  proves of a code, where each value lies in memory and which bytes each
  hash takes. The specification is EthLib's at commit `cad48a9`, the last
  with the verifier's bytes, where the hash is a parameter
  (`verifyWith H`): `examples/sphincs/spec` keeps its 18 modules
  unchanged, a package of its own with no dependency, which builds on
  Lean 4.33. That specification is no longer kept upstream: EthLib changed
  the layout to FIPS 205's and then removed the module, the version that
  lives is leanVM's, in that layout, and no EVM verifier follows it. So
  this verifier is the benchmark problem, taken for the features it draws
  out of the language. The whole verifier is one function here, proved
  to be what its bytecode does (`examples/sphincs`); that the function is
  that definition is not yet begun. StarkWare's verifier for Cairo is set aside after one
  periodic column (`examples/starknet`); leanVM's WHIR verifier and the
  SNARK verifiers are not targets.

## Modules, crates, examples and tests

- `formal/Adder/`: the Lean library. `Lang.lean` (the language and `eval`),
  `Kernel.lean` (the language the checker is proved about: `Lang.lean`'s
  and arrays, loops that stop or fail; not trusted), `Bridge.lean` (a
  kernel of `Lang.lean` there has the outcome it has here: the way of a
  kernel written with `Build`, not of one read from a function),
  `KernelProps.lean` (a node's word by its constructor, loops over words),
  `Build.lean` (writing a kernel with `do`), `Export.lean` (graph text),
  `Evm.lean` (opcode semantics with a program counter), `Trie.lean` (lookup
  the kernel evaluates quickly), `Check.lean` (the checker), `Sound.lean`
  (its soundness), `Refine.lean` (the upper check and its soundness),
  `Loop.lean` (the rule for a loop with an input number of
  turns), `Frame.lean` (what a stretch of checked code leaves of memory,
  and the rules for a region), `Call.lean` (the rule for a call of a
  function of the kernel, and what a function's code does as a statement
  of its own), `Aside.lean` (the rule for memory put aside over a loop),
  `Dispatch.lean` (the rules for a contract of several functions),
  `Plain.lean` (the arithmetic of a kernel written as a function),
  `Expr.lean` (such a function as a body and as nodes, and that they
  agree), `Do.lean` (untrusted: the body of a function written with `do`, and
  that it is such a body where its arithmetic is bounded), `For.lean`
  (untrusted: a `for` over a range is `loopExc` of its body, proved
  against the loop core runs a range with, by name), `Read.lean`
  (untrusted: reads the function, `plain_kernel`),
  `ReadTest.lean` (what the reader reads and what it refuses),
  `PlainProps.lean` (what `Plain.lean`'s definitions come to, for proofs
  about functions written with them, and a loop taken several turns at
  a time),
  `Gen.lean` (untrusted: writes artifact and tamper files).
- `src/`: the optimizer, a library plus the `adder` binary. `graph.rs`
  (hash-consed graph, its text form, the Rust recorder), `period.rs` (loop
  detection), `lower.rs` (ADD vs ADDMOD from value bounds), `words.rs` (the
  kernel of words and its certificate), `arrays.rs` (arrays into
  stretches of memory, every access tested), `hint.rs` (the certificate of a
  kernel of words lowered from a second graph of the function, found by
  linear algebra), `codegen.rs`
  (stack scheduling by beam search; standalone and fragment forms; its
  `structured` child lays out branches and input-counted loops and writes
  the plan), `lift.rs`
  (bytecode back to a graph, the Rust check, the witness for Lean), `yul.rs`
  (wrapper object, IR function replacement, driving solc on Yul), `pack.rs`
  (the init code and the Solidity file a project takes of a code, as
  text: `packaging.md`).
- `evmrun/`: a workspace crate over revm (Osaka) for gas profiles,
  differential runs, calls across several contracts and a code deployed
  through the deterministic deployment proxy (`packaging.md`). Library and
  binary.
- `examples/<name>/`: one worked example each, with its own Makefile:
  `poseidon2` (the Poseidon2 sponge of a Solidity library, an ordinary
  function that branches and reverts with a custom error, its
  permutation a function that is called; its baselines are that library
  built by solc and, for two and three inputs, the Huff contract of
  zemse/poseidon2-evm as deployed, each behind a Solidity caller; its
  crate holds the permutation in Rust for the unproved `evm` and
  `verbatim` targets), `babyjubjub` (a public-key check with comparisons and
  requirements, taken from a Solidity library, alone and as a contract),
  `math` (word arithmetic only: the 512-bit `mulDiv`, with `Build` and as
  an ordinary function, one-line library functions, and the product in the
  binary field of 2^128 elements as leanVM writes it, a bit at a time and
  by integer products, against a Solidity that follows the definition
  and leanVM's vectors), `algebra`
  (field arithmetic written plainly, for what sharing and folding save,
  and as an ordinary function; a round over the Goldilocks prime, and a
  contract of that and a BN254 function; the products in two extensions
  of the KoalaBear field, as their definitions read and, on elements
  packed in one word, as sol-whir-p3 computes them, beside that library), `calldata` (an array read from
  calldata: its sum, a state of words, and a polynomial by Horner's rule, a
  residue and a word, each with Solidity's checks and without; inputs laid
  out as the ABI does come from its crate), `merkle` (a Merkle path of Keccak-256
  read from calldata, its depth an input, with Solidity's checks and
  without, and one hash of two words; its baselines are Solady's
  `MerkleProofLib` and OpenZeppelin's `MerkleProof`, each behind one
  external function, and a Solidity loop written here for the path by the
  place of its leaf; its crate writes paths with the answer expected) and `poseidon` (the Poseidon of circom's
  library, T3, as an ordinary function, built from a second
  graph its crate writes, the partial rounds with fewer products; its
  baseline is the code
  deployed for poseidon-solidity's library, not a build of ours: solc
  0.7.6, which it is built with, does not run on this machine, and
  solc 0.8.34 via-IR makes the T3 source 58,278 gas and too large to
  deploy), and `starknet` (a periodic column of the Cairo verifier,
  `PedersenHashPointsXColumn`: a polynomial of 512 coefficients modulo the
  Stark prime by Horner's rule, a fold over the table of coefficients,
  with the theorem that it is the polynomial's value; its baseline is the
  code at the column's address on mainnet, and its crate reads the
  coefficients from the Solidity source; also as a contract that reverts
  where the one deployed does) and `sphincs` (the leanSPHINCS verifier,
  whole, as one function, `Sphincs/Verify.lean`, proved: the checks of
  the verifier's code in its order, the decoder's and its own two
  reverts with their bytes, then `accepts`, a function that is called,
  with the scheme's own hashes, of 64, of 48, of 804 and of 1,056 bytes:
  a FORS tree is a function called 24 times and a layer one called three
  times, its 64 chains in a function of four that is called 16 times and
  writes their ends where the leaf's hash takes them. `make diff` runs
  it beside the verifier's own code, built with its settings, called
  directly and from a Solidity contract: on the verifier's six known
  answers, on eight signatures with one digit changed, on calls the
  checks refuse, each with the bytes it must revert with, on 200
  signatures the example's crate signs (`sign.rs`, a signer trusted for
  nothing, which signs the known answers again from their seeds) and on
  each of those 24 times with one bit changed, in every part of a
  signature, the root and the message; `make gas` prints both by stretch and by unit
  with `evmrun stretches`. It looks at no selector and has no early
  `false`; that it is EthLib's definition is not proved, and no `cost`
  compares it, since no call can be made to take its costlier path. In
  `spec/` and `baseline/`, the definition and the verifier themselves,
  which `make spec` runs on the known answers and on the eight
  signatures both must refuse; and, in `model/`, the model of `Evm.lean`
  itself beside revm on codes assembled by hand, with EthLib's
  Keccak-256 for its hash: `make model`), `mimc` (MiMCSponge of
  circomlib, 220 rounds written out, an ordinary function that is a
  fold over the constants; its baseline is the code circomlibjs's
  generator writes, kept as bytes, a contract of its own written opcode
  by opcode, and its crate reads the constants out of those bytes) and
  `imt` (the check of a path of zk-kit's incremental Merkle tree,
  `InternalBinaryIMT._verify`, over the Poseidon of `examples/poseidon`:
  a loop whose turn calls the hash, a function of the kernel built from
  that example's second graph; its baseline is the library's file as it
  is behind a contract that stores a root and a depth, hashing with
  poseidon-solidity's library as deployed; its crate writes calls of
  thirteen kinds with the answer expected, the library's own code run
  in revm for the hashes).
- `tests/<name>/`: kernels written to take a rule of the checker or a path
  of the optimizer, in the shape of an example, with its Makefile:
  `meaning` (not of that shape: four kernels of `Kernel.lean`'s language
  written by hand beside the functions they are to mean, `rpow`, a
  tree's `_verify`, a sort with its duplicates dropped and a Merkle
  layer, each with its function's outcome on sample calls by `decide`;
  no code is compiled from them, so its Makefile has `lean` alone),
  `do` (two of the examples' functions, `exp64`'s `powChecked` and
  `calldata`'s `sumChecked`, written with `do`, `throw` and Nat's own
  arithmetic, each held to the example's code, which is its baseline:
  its package requires the two examples'; and the `if`s of a held-out
  verifier's loop body, read and not compiled),
  `straight` (field arithmetic in a straight line: `mix`, sixteen wide
  constants each read twice, which do not all fit on the stack, so that
  the less read are kept in memory, the one artifact that takes
  `store_beyond`; `sixteen`, sixteen rounds written out, built
  straight-line and, the round found again by `period.rs`, as a loop of
  a fixed number of turns over a table, the one artifact that takes
  that path; and `sixteenBuild`, the same rounds with `Build`, the same
  bytes, for `Agree.lean`. A round there starts from products, so that
  every turn is lowered alike: where the first reads calldata words the
  loop is refused, "iterations lowered differently"),
  `control` (a loop that reads a table, as an ordinary function, whose
  bytes each check compares with those of the same loop written with
  `Build`, and a table loop written with `Build` over the Goldilocks
  prime; kernels with functions: a loop whose turn calls a function that
  calls twice a function that holds a loop, a function that branches,
  called twice, a function called twice that is kept in place, one with
  a chain of tests that is a jump by a table, `twoWaysPlain`, and that
  chain in a kernel's own code with a side that has no code,
  `skipWayPlain`; functions that write memory, one called in every
  turn of a loop that reads a table, one after the kernel's own hash;
  and a function that writes its results where a hash takes them,
  `landThen`, whose hash has a part after the results, `landIn`,
  where the calls that write are made by a function's code, and
  `landWays`, where the function that writes jumps by a table on a
  masked node and its sides join with what both wrote), `hash`
  (three pieces of the leanSPHINCS verifier, hashes of bytes of words,
  of 64 bytes and of 48: a tree's climb written out, `climb8`, whose
  tamper file has the cases only the rules on bytes of memory refuse,
  and as a loop whose head keeps bytes of a word no turn changes,
  `climb`, kept a turn at a time; and three steps of a chain in a
  line, `chain3`; its baseline is the verifier's own statements for the
  same pieces behind Solidity functions, `Pieces.sol`, built with the
  verifier's settings, and its crate writes paths and chains).

## An example's `pack/`

`examples/mimc`, `examples/imt`, `examples/poseidon`, `examples/exp64`
and `examples/babyjubjub` (its contract of two functions) each have a
`pack/`: a forge project as a user's would be, with a contract that calls
the code through what `adder pack` writes and a test of it. `make pack`
copies it to `out/pack`, writes the packed files beside it and runs forge
there, on no chain (`packaging.md`). It has no library of forge's: the
files declare the cheatcodes they call. Only the project is committed;
what `adder pack` writes is under `out/`.

## An example that uses another's

`examples/imt` hashes with `examples/poseidon`'s T3, and holds no copy
of it. Decided on 2026-12-08, each tie a path from one directory to the
other:

- Lean: `examples/imt/formal/lakefile.toml` requires the package
  `poseidon` at `../../poseidon/formal`, and `Imt/Verify.lean` imports
  `Poseidon.T3`. Lake builds the modules imported (the function, its
  S-box and its constants) in that package's own `.lake`, once for both;
  the other example's artifact and statements are not built for this
  one. The theorem of `imt` then states a function whose hash is the
  other example's source, which its `Statements.lean` names among what
  is read.
- The baseline: `baseline/foundry.toml` reads `PoseidonT3.sol` through a
  remapping to `../../poseidon/baseline/src/`, linked at the address the
  library has on every chain, and the runs put the code of
  `../poseidon/baseline/deployed/` there.
- The hint: `regen` asks `poseidon-rs sparse` for the second graph of
  the hash, from the same library file. The crate `imt-rs` depends on
  `evmrun` and `ruint` and on no other example's crate.

What this costs: `examples/poseidon` cannot be removed or its function
renamed without `examples/imt`, and a change to `Poseidon/T3.lean`
rebuilds both. A copy of the function was not taken, since two copies of
one hash are two things to read; a third package for what examples share
was not made for one user. Nothing under `formal/Adder/`, `src/` or
`evmrun/` names either. `make check` takes the examples in the order of
their names, so `imt` builds the three modules of `poseidon` before that
example's own check does.

## The workspace's members

`Cargo.toml`
names `tests/*/rust` among the workspace's members, since `tests/hash`
has a crate (cargo refuses a pattern that matches nothing), and sets
`autotests = false`, since cargo would take `tests/` for the tests of the
`adder` crate.

## Code of others in the repository

- The repository is private, and `examples/poseidon2/baseline/` holds a copy
  of `Poseidon2T4.sol` from privacy-boost-backend (Apache-2.0, Sunnyside
  Labs), as `examples/babyjubjub/baseline/` does of `LibBabyJubJub.sol`;
  `examples/poseidon2/baseline/deployed/` the code deployed for the Huff
  contract of zemse/poseidon2-evm (MIT);
  `examples/poseidon/baseline/` holds `PoseidonT3.sol`
  from poseidon-solidity (MIT) and the code deployed from it;
  `examples/merkle/baseline/` holds `MerkleProofLib.sol` from Solady (MIT)
  and `MerkleProof.sol` and `Hashes.sol` from OpenZeppelin Contracts
  (MIT); `examples/algebra/baseline/src/whir/` holds three field
  libraries from sol-whir-p3 (MIT); `examples/starknet/baseline/` holds
  `PedersenHashPointsXColumn.sol` (Apache-2.0, StarkWare) as verified at
  its mainnet address, and the code deployed there;
  `examples/sphincs/baseline/` holds `LeanSphincsLayeredAsm.sol`, its
  interface and its known answers, and `tests/hash/baseline/` statements
  of it in `Pieces.sol` (MIT, Nicolas Consigny); `examples/sphincs/spec/EthLib/` holds 18
  modules of EthLib (CC0);
  `examples/mimc/baseline/generated/MiMCSponge.hex` is the code
  circomlibjs's generator returned (`createCode("mimcsponge", 220)` of
  `src/mimcsponge_gencontract.js`, circomlibjs 0.1.8 at commit
  `48b3ab3`): the package's `package.json` says GPL-3.0, the generator
  file's own header "License: LGPL-3.0+", and the commit has no licence
  file at its root; the generator itself is not in the repository, and
  `examples/mimc/formal/Mimc/Consts.lean` is 219 constants read out of
  those bytes; `examples/imt/baseline/src/zk-kit/` holds
  `InternalBinaryIMT.sol` and `Constants.sol` of zk-kit.solidity
  (`packages/imt/contracts`, `imt.sol` 2.0.0-beta.12 at commit
  `d76931c`), unchanged, with the repository's `LICENSE` beside them
  (MIT; the SPDX line of `InternalBinaryIMT.sol` says MIT and that of
  `Constants.sol` UNLICENSED);
  `examples/exp64/baseline/src/` holds `Exp64x64.sol` and
  `Math64x64.sol` of yieldspace-tv (`src/`, at commit `850faa47`),
  unchanged: GPL-3.0-or-later by the SPDX line of each, the second
  there only because the first imports it. Ask before
  anything that would make them public: the code under GPL-3.0 or
  LGPL-3.0 the more, since what is given out with it takes on its
  terms. `evmrun/src/lib.rs` holds the 69 bytes of code at the
  deterministic deployment proxy's address on mainnet (Arachnid's
  `deterministic-deployment-proxy`, a fork of Zoltu's: its `LICENSE`
  is The Unlicense, a release into the public domain, as read at
  `master` on 2026-12-08). The proxy's address and the hash of those
  bytes are also in the forge files `adder pack` writes.
