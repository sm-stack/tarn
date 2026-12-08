# Packaging: a contract of its own, handed to a Solidity project

A design, written on 2026-12-08. Its stages 1 to 3 are built: each is
recorded at the end, with what changed from the design. What a user
is given beside the code and its theorem, how the code gets to an
address, how Solidity calls it, what says the code at the address is the
code proved, and what the theorem covers of all that. The inlined form
is `verbatim.md`'s and is not this.

Every figure was measured in revm (Osaka) with `evmrun`, on the codes of
`examples/mimc` (C), `examples/imt` (A) and the held-out Honk relations
(B, `testing.md`), from contracts written for this evaluation under
`.context/heldout/packaging`, which git ignores (solc 0.8.34, via-IR,
500 runs). Nothing was sent to a chain or a testnet.

## What a user is given

1. The runtime code, `<name>.hex`: the bytes the theorem is about. It is
   there today.
2. The init code, `<name>.init.hex`: ten bytes and the runtime code.

       61 LLLL   PUSH2 the length
       80        DUP1
       60 0a     PUSH1 10, where the runtime code begins
       5f 39     PUSH0 CODECOPY
       5f f3     PUSH0 RETURN

3. A Solidity file, `I<Name>.sol`: the interface, the address the init
   code gets by CREATE2 (below), the hash of the runtime code, and one
   function that requires the code at the address to have that hash.
4. The theorem: the example's `Statements.lean` and its artifact file,
   as today.
5. A forge script that deploys, and a forge test that deploys locally
   and compares.

## Who writes the init code, and what answers for it

`adder` writes it, and `adder` is not trusted. Nothing has to answer for
the init code itself: the theorem is about the runtime bytes, so the one
thing to establish is that the code at the address is those bytes, by
whatever road it came there.

- The theorem's bytes and the file. The artifact file states the code
  as one number written in hex, `codeNat`, with its length; the theorem
  is about `bytesOf codeLen codeNat`. That literal and `<name>.hex` are
  the same text, and `make pack` would compare them (`cmp`), as it
  would compare the tail of the init code.
- The file and the chain. EXTCODEHASH of the address equals the
  Keccak-256 of `<name>.hex`. Three places it can be asked, and the
  design gives all three:
  - once, in the constructor of the contract that calls (or in its
    initializer): nothing at run time;
  - in the deploy script and the forge test, off the chain: `cast code`
    beside the file is the same check by the bytes themselves;
  - at each call: 122 gas over the call on C (20,153 for 20,031,
    measured), since the hash's read pays the first access to the
    address and the call that follows is warm. With another code at the
    address the call reverts (run: the generator's code there, 2,750
    gas).
- Once is enough. A code at an address does not change: the code proved
  has no instruction that writes state, calls or destroys (the model
  has none, and the checker refuses a code that reaches a byte it does
  not know), and since EIP-6780 no code is removed after the
  transaction that made it.
- What this rests on and no theorem says: that two codes do not share a
  Keccak-256 (the hash is a parameter of every theorem here), the tool
  or the person that computed the constant (anyone can again: `cast
  keccak`), and the chain running the ten bytes as revm does.

Run here: the init codes of C and A through CREATE2 from a contract, in
revm. The code at the new address has the hash of the runtime file and
its length, both: 11,082 B and 13,613 B. The creation took 2,251,169 and
2,758,594 gas over the same call creating nothing, of which the 200 a
byte are 2,216,400 and 2,722,600; a transaction adds its own 21,000 and
its data.

## Whether CREATE2 is needed

Not for the proof: the hash check holds for a code at any address, and
the caller can take the address as a constructor argument and keep it
`immutable`, which costs a call what a constant costs.

It is what makes the address a constant in the source:

- Through the deterministic deployment proxy (`0x4e59...956C`;
  poseidon-solidity's address is made this way, by its README, which
  was not run here) with a fixed salt, the address
  is a function of the init code alone: the same on every chain, known
  before anything is deployed, and written into `I<Name>.sol` by the
  tool. Anyone may deploy it; nobody can put other code there.
- An external library function is linked at an address when the caller
  is compiled, so that shape needs the address beforehand.
- The address then answers for the code by itself, as far as the proxy
  on that chain is the proxy. The hash check is still written: it costs
  nothing at run time and does not rest on the proxy.

So: CREATE2 through the proxy by default, the address and the hash both
in the file, and a constructor argument where a chain has no proxy. A
code must be at most 24,576 bytes and its init code 49,152 (EIP-170,
EIP-3860); the largest here is 19,122. The codes use PUSH0 (12 in A's,
2 in C's), so a chain before Shanghai does not run them.

## How Solidity calls it

Two shapes, the same code at the address for both.

- An interface and the address: `I<Name>(ADDRESS).f(...)`, a STATICCALL
  where the interface says `pure` or `view`.
- An external library function: a `library` whose function has a body
  that is never deployed, linked at the address, called as
  `Lib.f(...)`: a DELEGATECALL. It is how `examples/poseidon` stands in
  for poseidon-solidity's library with nothing changed in the caller.

solc tests neither for code at the address; it requires an answer of
the length the interface gives, so a call to an address with no code
reverts in both (run: 3,018 gas each).

Gas over the code called directly, and over the same external function
of the caller doing nothing. "Later" is a second call in the same
transaction: a contract that calls twice less the one that calls once
and less the direct call. The first call to an address is 2,600 of each
figure in the first row and a later one 100 of each in the second.

| | C: three words in, two out | A: three words and two arrays of n | B: 77 words |
|---|---|---|---|
| interface, first call | 2,900 | 3,120 at n = 0, 3,269 at 1, 5,507 at 16, 6,105 at 20, 7,899 at 32 | 3,315 |
| interface, later call | 580 | 931, 1,040, 2,675, 3,111, 4,419 | 649 |
| library function, first call | 2,900 | the same five | 3,315 |
| library function, later call | 616 | 925, 1,034, 2,669, 3,105, 4,413 | 665 |
| what the function itself costs, called directly | 16,964 | 242, 12,403, 194,818, 243,462, 389,394 | 7,711 |

- The two shapes cost the same on a first call, to the gas, and within
  36 on a later one. The caller's code is 17 bytes longer with the
  library here, which is a linked address of twenty bytes for the
  test's of three.
- Passing the arguments, which is the figure less the address: 300 for
  three words; 715 for 77 words copied from the caller's calldata; 520
  and 149 a level for A's two arrays on a first call (831 and 109 a
  level on a later one, the memory being paid for). Where the level's
  gas goes in solc's encoder was not traced.
- Where the caller holds the words in memory already, as B's verifier
  does, asking costs 129 over the direct call with the address warm and
  nothing copied, and 902 with the 77 words copied (`testing.md`, the
  verifier written by hand).
- `examples/poseidon` has the library shape for `hash(uint256[2])`:
  3,442 and 731.

The interface is the shape to give by default. The library shape costs
the same and has two things a user must know:

- Under DELEGATECALL the code sees the value of the caller's own call.
  A kernel that requires no value (`callValue`, the builds with
  Solidity's checks) then reverts inside a `payable` function. The
  theorem holds as it is stated, of the call the code is given.
- The library needs a body in Solidity, which is never the code that
  runs. Deploying the library the usual way puts the body at an
  address, and nothing but the hash check says so.

## The interface's types and the calldata the code reads

The code does not look at the selector, and checks of the call's data
only what the source requires. The theorem is about words: `verify cd
(cd 4) (cd 36) ...`. The interface says `address`, `int24`, `uint8[]`,
`bool`. Between them:

- Written in two places: in `I<Name>.sol`, a comment on each parameter
  saying what the code reads there (the word at its offset; for an
  array, the offset word and what lies at it) and for which words the
  function is the library's; and in `Statements.lean`, under what the
  theorem does not say, as `examples/imt` has it.
- What makes the promise hold for a call through the interface is solc:
  its encoder writes every value in its type's canonical form (a
  `uint8` below 256, an address of 160 bits, offsets and lengths that
  agree). A caller that goes through the interface cannot give the code
  a word the Solidity it replaces would have refused. That is a
  property of solc and of the caller's source, and no theorem here.
- What checks that the interface is the function's: runs. `make diff`
  already calls each code from a Solidity contract through an interface
  on 5,000 inputs; the packaged file would be the one it calls through.
  One check the tool can add: the head of the signature has as many
  words as the function takes from the call (five for `verify`), or
  `adder pack` refuses.
- A call that does not come through the interface (from outside, or
  bytes forwarded by a low-level call) gets the function of the words
  as they are. The code keeps no state and answers only its caller, so
  such a call misleads nobody else. A project that forwards bytes it
  has not decoded needs the source to require what a decoder would
  (`examples/calldata`: 173 gas for the six of an array).
- The selector. One function alone answers any selector, so a wrong
  name in the interface still works. Where that matters the function
  is packaged as a contract of one, with the dispatcher's test, 22 gas,
  and the theorem covers it (`dispatch`).
- The answer. solc decodes it by the interface's type and reverts on a
  `bool` that is neither 0 nor 1. That the function's result is of its
  type is not stated by the theorem today; for `verify` it is `weq`, 0
  or 1 by definition.

## Into a forge project

What the user types, as designed:

    make -C examples/imt regen            # the code and its theorem, today
    adder pack artifacts/verify.hex \
      'verify(uint256,uint256,uint256,uint256[],uint8[])(bool)' ImtVerify pkg/
    cp pkg/IImtVerify.sol pkg/DeployImtVerify.s.sol pkg/ImtVerify.t.sol <project>/src ...
    cp pkg/ImtVerify.init.hex pkg/ImtVerify.hex <project>/adder/
    forge test --match-contract ImtVerifyTest
    forge script DeployImtVerify --rpc-url <rpc> --broadcast
    cast code <address> --rpc-url <rpc>   # beside ImtVerify.hex

- The test runs locally: it sends the init code to the proxy, and
  requires the address to be the file's constant and the code there to
  be `ImtVerify.hex`, byte for byte.
- The script does the same on a chain, and is the user's to run. It
  does nothing where the code is already there.
- Both read the hex files with `vm.readFile`, where a constant would
  put the whole code in the script's own, so `foundry.toml` needs read
  permission for that directory: a line the user adds.
- In the user's contract: `import {IImtVerify, IMT_VERIFY, check} from
  ...`, `check()` in the constructor, `IImtVerify(IMT_VERIFY).verify(...)`.

## What the theorem covers, and what it does not

Covers: every call of the runtime bytes, whatever its data and value,
returns or reverts as the Lean function says, in the model of
`Evm.lean`.

Does not cover:

- the Solidity that calls, and solc;
- the ABI encoding of the arguments and the decoding of the answer, and
  that the interface's types are what the function reads;
- the init code, the proxy, the deployment, and that the code at the
  address is the code proved: the hash check and `cast code` are for
  that, and rest on Keccak-256;
- gas: the model has none. A call given too little fails, and the
  caller's high-level call reverts;
- the chain's EVM being the model's: `evmrun` runs each code in revm
  beside its baseline, and that is a test;
- under DELEGATECALL, anything about the caller's storage: the code
  has no instruction that reads or writes it, which the checker's table
  of instructions shows and no theorem states as such.

## Lines and stages, estimated

Estimated, and counted from what is there: `yul.rs`, which writes the
wrapper of the inlined form from text, is 171 lines; `evmrun`'s library
is 231, and puts a code at an address without running any init code;
the contracts written for this evaluation are 168 lines for three
functions in two shapes and 39 for a deployment and a hash check; an
example's Solidity caller is 13 to 104 lines.

| Stage | What | Lines, estimated | Rests on |
|---|---|---|---|
| 1 | the init code, and `evmrun deploy`: the init code through the proxy's code in revm, printing the address, the hash and the gas; a Rust test that the code there is the file | 100 to 150 | revm; no dependency added |
| 2 | `adder pack`: the interface from a signature, the constants, the comments on each parameter, the check of the head's words | 150 to 250 | Keccak-256 for the hash and the address, which `adder` does not have: taken from `evmrun deploy`'s output, or a dependency that would be asked for |
| 3 | the forge script and test as templates; `make pack` in `examples/mimc`, `examples/imt` and `examples/poseidon`, each run locally; the README's output forms | 100 to 150, and 6 lines a Makefile | forge-std in the user's project |
| 4, only if wanted | one function as a contract of one, for the selector | under 50 | `Gen.contract`, which is there |

350 to 600 lines in all, none in `Lang.lean`, `Plain.lean`, `Evm.lean`
or `Check.lean`, and no new rule. Not estimated: a proof about the init
code. The model's RETURN gives whole words and it has no creation, so
that would be a change to what is trusted, for ten bytes a run checks.

## Built: stage 1, the init code and `evmrun deploy` (2026-12-08)

- `evmrun`'s library has the proxy's address and its code, `init_code`
  (the ten bytes and the code), `create2_address`, and `World::create`:
  a salt and an init code sent to the proxy, the state kept, so that the
  contract is there for the calls that follow. The proxy's code is the
  69 bytes at its address on Ethereum mainnet, read with `eth_getCode`
  from a public node on 2026-12-08 (the request held the address and
  nothing else).
- `evmrun deploy <code> [init:<file>] [at:<address>]` sends the init
  code with a salt of zero and prints the address, the Keccak-256 of
  the code there, its length, the gas, and the init code's length and
  hash. It fails unless the code at the address is the file's, byte for
  byte, and the address the one given where one is. `cast create2`
  gives the same address from the proxy, the salt and the init code's
  hash (run for C).
- Eight tests in `evmrun`, on codes of a few bytes: the code at the
  address is the runtime code and the address is CREATE2's; a code of
  more than 255 bytes comes back whole; a second creation at the same
  address and a code over 24,576 bytes are errors; a check of the hash
  written in bytes passes on the code deployed, and reverts on another
  code at the address and on no code; a call of an address with no
  code succeeds and brings back nothing. The same of the Solidity that
  stage 2 writes is stage 3's forge test.

Measured (`evmrun deploy`, revm, Osaka; the gas is the proxy's call
without the transaction's 21,000 and its data):

| Code | Address | Length | Gas |
|---|---|---|---|
| `examples/mimc`, `sponge` | `0xd561fA906F96D480a3344d4676B84a0cC45298B1` | 11,082 | 2,255,907 |
| `examples/imt`, `verify` | `0x0d2FA2Aaaec2495b068CfdB34752eceaA551c868` | 13,613 | 2,763,925 |
| `examples/poseidon`, `t3` | `0xF4037e7972a582F66D6af2A1d939B7C9CaE51664` | 13,199 | 2,680,823 |

The design's 2,251,169 and 2,758,594 were a CREATE2 from a contract
written for the evaluation, less the same call creating nothing; these
are the proxy's whole call, 4,738 and 5,331 more.

Changed from the design: the salt is zero and not an argument; `deploy`
builds the init code itself unless given one, so that the hash and the
address exist before `adder pack` runs, and takes `init:` and `at:` to
hold the file `adder pack` writes to the same address.

## Built: stage 2, `adder pack` (2026-12-08)

    adder pack <code.hex> <signature> <Name> <outdir> <codehash> <address>
               [--theorem <name>] [--statements <file>]

- `src/pack.rs`. It writes `<Name>.hex`, the init code `<Name>.init.hex`
  and `I<Name>.sol`: the interface, `address constant <NAME>`, `bytes32
  constant <NAME>_CODEHASH`, the error `<Name>CodeMismatch(address at,
  bytes32 found)` and the free function `check<Name>()`, which reverts
  with it unless the address's code hash is the constant.
- The hash and the address are arguments, as `evmrun deploy` printed
  them: `adder` computes no Keccak-256 and has no new dependency. The
  file therefore holds whatever it was given; what holds the two to the
  code is `evmrun deploy ... init:<file> at:<address>` after it, and
  stage 3's forge test.
- The signature is `name(type [name], ...)(type, ...)`, cast's form with
  names allowed. The types are the ABI's words, `bytes`, `string` and
  arrays of them; a tuple is refused, since it would need a struct
  declared.
- The head. The kernel of words beside the code (`.ir`, which `adder
  lean` writes) names each calldata word it reads at a fixed offset
  (`W <offset>`). `pack` requires that the offsets below the head's end
  are exactly 4, 36, ... one for each head word of the signature, that
  an offset past the head is read only where some argument is dynamic,
  and, where the answer has no dynamic type, that the signature returns
  as many words as the kernel. A word read at a computed offset (`read`)
  is not looked at: an array's own data.
- The fork. The code is read from its first byte as instructions of the
  model of `Evm.lean`, up to the first byte that is none (what follows
  is data: a table of jumps, the bytes of an error), and the latest
  fork of any is the one needed: REVERT is Byzantium's, SHL, SHR and SAR
  Constantinople's, PUSH0 Shanghai's. The comment lists each instruction
  that is not Frontier's with its count. The table of opcodes is a
  second copy of the model's list, in Rust: an instruction added to
  `Evm.lean` and not here stops the scan early and is not counted.
  Since 2026-12-08 `make rules` holds the two to each other:
  `formal/Opcodes.lean` prints each byte `decode` reads with the bytes
  it takes, `adder opcodes` the same of the table, and `diff` must find
  them equal (29 lines in all). With SAR taken out of the table and
  MCOPY put in, it fails on both lines. The names and the forks are in
  the table alone and are not compared.
- The comments say only what the tool has: for each parameter its type
  and the offset of its word (or words, or of the offset to its data),
  and that no decoder checks it; in the head of the file, that the
  selector is not examined, that the canonical form of a value is the
  calling encoder's, and the theorem and the `Statements.lean` to read
  for which inputs the function is the one it stands in for.
- No library shape, and `examples/poseidon`'s own harness is as it was.

Refused, each with exit code 1 and `<Name> is not packed: ...` (run on
`examples/mimc`'s code, whose kernel reads the words at 4, 36 and 68 and
returns two):

| Given | Refused with |
|---|---|
| a signature of two words | `the signature's head is 2 words and no argument has data after it, and the kernel reads 1 more: at 68` |
| a signature of four words | `the signature's head is 4 words, at offsets 4, 36, 68, 100, and of those the kernel reads 3: at 4, 36, 68` |
| one word returned | `the signature returns 1 words and the kernel 2` |
| `uint` for `uint256` | `` `uint` is no type of the ABI as a signature writes it (`uint256`, not `uint`) `` |
| a code of 24,577 bytes | `the code is 24577 bytes, and a contract may have 24576` |
| a code with no `.ir` beside it | `no kernel of words beside the code, <path>.ir` |
| `mimc` as the name, a hash of four digits | `` `mimc` is no name for a contract ... ``, `` `0x1234` is no hash: 0x and 64 digits `` |

Measured: the three files written for `examples/mimc`'s `sponge`,
`examples/imt`'s `verify` (`verify(uint256 root, uint256 depth, uint256
leaf, uint256[] proofSiblings, uint8[] proofPathIndices)(bool)`) and
`examples/poseidon`'s `t3` (`hash(uint256[2] inputs)(uint256)`) compile
with solc 0.8.34 (`forge build`). All three need Shanghai: `sponge` for
2 PUSH0; `verify` has REVERT 4 times, SHL 4 and PUSH0 12.

Changed from the design:

- `check` is `check<Name>` and the constants carry the name, so that a
  project that takes two codes imports both.
- The interface's function is `pure`: a call through it is a
  STATICCALL. The design did not say.
- The head check is stronger than a count of words: the offsets
  themselves, and the words returned.
- The fork comment is new (asked for after the design), and is from
  every instruction and not PUSH0 alone.
- No comment says for which inputs the function is the library's: the
  tool does not know, and points to `Statements.lean`.
- Lines: 570 in `src/pack.rs` and 40 in `src/main.rs`, against 150 to
  250 estimated. Of the 570, 136 are twelve tests, about 130 the types
  and the signature, 75 the instructions and the fork, 50 the head, and
  125 the text of the file. The estimate had a signature as a string to
  copy and no fork.

## Built: stage 3, the forge files and `make pack` (2026-12-08)

`adder pack` now writes a tree to copy into a forge project:

    <outdir>/src/I<Name>.sol              stage 2's file
    <outdir>/test/<Name>.t.sol            <Name>Deployed and <Name>Test
    <outdir>/script/Deploy<Name>.s.sol    Deploy<Name>
    <outdir>/adder/<Name>.hex             the code, `0x` and a newline
    <outdir>/adder/<Name>.init.hex        the init code, the same form

- forge-std is not used and nothing was found that needs it. Each file
  declares the cheatcodes it calls as an interface at forge's address
  (`0x7109709ECfa91a80626fF3989D68f67F5b1DD12D`): `readFile`, `trim` and
  `parseBytes` in both, `etch` in the test, `startBroadcast` and
  `stopBroadcast` in the script. A test is a contract with `test`
  functions that `require`, a script a contract with `run()`.
- `<Name>Deployed` is abstract, for the test of a contract that calls
  the code to inherit: `deploy<Name>()` requires the proxy's code hash
  at the proxy's address and sends it the init code with a salt of
  zero, as a chain would. forge's own EVM has the proxy at its address
  already. `<Name>Test` has four tests: the init code puts the code at
  the address the file names, the code there is `adder/<Name>.hex` and
  has the hash the file names; the check reverts on that code with its
  last bit changed; the check reverts where no code is; a call through
  the interface reverts where no code is.
- `Deploy<Name>.run()` sends the init code to the proxy unless code is
  at the address already, then requires the check to pass and the code
  there to be the file's. Run with no `--rpc-url` it is run in forge's
  own EVM and sends nothing.
- `examples/<name>/pack/` in `mimc`, `imt` and `poseidon` is a project
  as a user's would be: `foundry.toml` (solc 0.8.34, Osaka, `offline`,
  read permission for `./adder`), a contract that calls `check<Name>()`
  in its constructor and then through the interface, and its test,
  which deploys with `<Name>Deployed` and requires the answer the
  example's baseline gives (`evmrun call` of the baseline, written in
  the test as a constant) and that the contract is not made where the
  code is not.
- `make pack` in each: `evmrun deploy` for the hash and the address,
  `adder pack` into `out/pack` beside a copy of `pack/`, `evmrun deploy
  ... init: at:` to hold the init code written to that address, then
  `forge test` and `forge script` there. Nothing under `out/` is
  committed.

What a user types, for `examples/mimc` (run as written, into a project
with the one `fs_permissions` line; forge 1.7.1):

    evmrun deploy examples/mimc/artifacts/sponge.hex
    adder pack examples/mimc/artifacts/sponge.hex \
      'MiMCSponge(uint256 xL_in, uint256 xR_in, uint256 k)(uint256 xL, uint256 xR)' \
      MimcSponge pkg <codehash> <address> \
      --theorem mimcSponge_bytecode --statements examples/mimc/formal/Mimc/Statements.lean
    evmrun deploy examples/mimc/artifacts/sponge.hex init:pkg/adder/MimcSponge.init.hex at:<address>
    cp -R pkg/. <project>/
    # in <project>/foundry.toml: fs_permissions = [{ access = "read", path = "./adder" }]
    forge test --match-contract MimcSpongeTest
    forge script script/DeployMimcSponge.s.sol                   # in forge's own EVM
    forge script script/DeployMimcSponge.s.sol --rpc-url <rpc> --broadcast   # the user's to run; not run here
    cast code <address> --rpc-url <rpc>                          # beside adder/MimcSponge.hex; not run here

Measured (`make pack`, each from an empty `out/pack`, so with solc's
run; the gas of the script is forge's figure for the whole of `run()`):

| Example | Tests passed | Script, gas | `make pack`, seconds |
|---|---:|---:|---:|
| `mimc`, `MiMCSponge(1, 2, 3)` | 6 | 2,470,130 | 0.94 |
| `imt`, a path of depth one on each side | 7 | 3,049,601 | 0.57 |
| `poseidon`, `hash([1, 2])` | 6 | 2,954,021 | 0.59 |

Run by hand once, and in no Makefile:

- `adder pack` given `imt`'s address for `mimc`'s code: the test fails
  with `the init code goes to another address`, the contract that
  checks with `MimcSpongeCodeMismatch(<address>, 0x00...)`, and the
  script with the first. Given a hash with its last digit changed: `the
  code there has another hash`, and the error with the hash found.
- Two codes in one project (`mimc`'s and `poseidon`'s trees copied into
  one, a test that inherits both `Deployed` contracts): compiles and
  passes.
- The script's other branch, from a test: `run()` passes where the code
  is already at the address, and reverts on another code there.
- The files `adder pack` writes compile with solc 0.8.15 too (`forge
  build`, London for solc). 0.8.4, which the pragma allows, was not
  run: custom errors and `bytes.concat` are what set it.

Changed from the design:

- No forge-std in the user's project either: the design's stage 3
  rested on it.
- A tree and not five files side by side, and `cp -R pkg/. <project>/`
  for the design's two `cp`. The test and the script read `adder/` and
  import `../src/`, so they hold for a project laid out as forge's
  default.
- The hex files begin with `0x`: `vm.parseBytes` wants it, and `cast
  code` prints it. `evmrun` reads either.
- The test `adder pack` writes does not test what the code answers: it
  knows no answer, and a function may require of its arguments what
  zeros are not. The example's own test does, with one input (two for
  `imt`); the 5,000 of `make diff` are of the artifact's bytes, which
  the test holds the address's code to.
- `examples/<name>/pack/` is a new directory of an example: 199 lines
  for the three (30 of them three copies of `foundry.toml`).
- Lines: 191 added to `src/pack.rs` (the text of the two templates
  about 130, the two tests of them 25) and 20 to `src/main.rs`, against
  100 to 150 estimated; the Makefiles 20 to 24 lines each with their
  comments, against 6. The estimate had no project of a user's.

Not done, and not covered:

- Nothing was sent to a chain or a testnet, and the script was never
  given an `--rpc-url`. That a chain has the proxy at its address with
  the code forge has is what the script's first `require` tests there.
- `make pack` was not part of `check` when this stage was committed.
  It takes 0.6 to 0.9 seconds an example, 2.1 for the three, and needs
  nothing `check` does not (forge, solc 0.8.34). It is the one place
  the Solidity `adder pack` writes is compiled and run, and where the
  address `evmrun` computes is held to forge's proxy. Since 2026-12-08
  it is the last step of each of the three `check`s.
- No theorem is about any of this stage: the forge tests are runs.

`make check` before and after the three stages (`/usr/bin/time -l`,
2026-12-08). It runs the same Lean and the same runs in revm as before:
no file under `formal/`, an example's `formal/`, `artifacts/` or
`baseline/` changed, and it gained 22 unit tests, which `cargo test`
reports at 0.00 seconds for each crate. The machine ran other work at
times that day, so the commit before stage 1 was timed again after the
last:

| Tree | When | Seconds | User | Peak memory | Load average |
|---|---|---:|---:|---:|---:|
| before stage 1 (`dde05fe`) | before the work | 292.43 | 229.56 | 2.98 GB | not read |
| after stage 3 | after it | 483.86 | 368.91 | 2.86 GB | 8.72 midway |
| after stage 3, again | then | 475.17 | 362.64 | 2.86 GB | 5.70 at its end |
| before stage 1, again | then | 602.22 | 333.71 | 2.94 GB | 15.64 at its end |

The same tree took 292 and 602 seconds on one day, so these say nothing
of the stages beyond what the list of what runs says: the difference is
the machine's. A before and an after to compare want a quiet machine.

Timed again later that day with the machine quiet (a script waited
until the load average of the last minute was under 6 and no process
above one core, then ran `/usr/bin/time -l make check`; the two
commits turn about, the binaries of each built before its run). The
later tree is the branch at `6b3b66a`: the three stages, `pack` as the
last step of three examples' `check`, and the comparison of opcodes in
`make rules`.

| Tree | Run | Seconds | User | Peak memory | Load average before, after |
|---|---|---:|---:|---:|---|
| before stage 1 (`dde05fe`) | second of four | 283.83 | 224.37 | 2.98 GB | 4.10, 5.96 |
| before stage 1 | fourth | 277.52 | 221.52 | 2.90 GB | 4.64, 3.57 |
| after (`6b3b66a`) | first | 292.11 | 222.35 | 2.98 GB | 5.30, 3.85 |
| after | third | 279.35 | 221.38 | 2.89 GB | 5.65, 3.94 |

The means are 280.7 and 285.7 seconds: 5 more, where two runs of one
tree are 6 and 13 apart, and the user time is the same within a second
and a half. What the later tree runs that the earlier does not, timed
alone: `make pack` three times, 2.1 seconds, the two lines that compare
the opcodes, 2.0, and 22 unit tests. The peak of memory is a Lean
process's in both.

Decided on 2026-12-08: stage 4, one function as a contract of one for
its selector, is not built until someone needs it; `adder` takes no
dependency for Keccak-256; no library shape is written; the files
`adder pack` writes say `SPDX-License-Identifier: MIT`.

## Measured: `pack` on every other example's code (2026-12-08)

Measured only, at `c08b291`; nothing was changed for it and nothing of
it is kept (a script under `/tmp`). For each code under `artifacts/` of
`poseidon2`, `babyjubjub`, `math`, `algebra`, `calldata`, `merkle`,
`starknet` and `sphincs`: the signature is the baseline's, read from the
ABI of the contract `make diff` compares the code with, by the selector
of that line (for `starknet`, from the Solidity source beside the code
deployed); then `evmrun deploy`, `adder pack`, `evmrun deploy ... init:
at:`, and in a project of five lines of `foundry.toml`, `forge test` and
`forge script`. A code compared under two selectors is run with each:
35 codes, 37 runs.

| Example | Codes | Bytes | Packed, four tests and the script pass | Refused |
|---|---:|---|---:|---:|
| `poseidon2` | 1 | 6,544 | 1 | |
| `babyjubjub` | 4 | 308 to 685 | 4 | 1, of `contract` |
| `math` | 8 | 60 to 2,010 | 8 | |
| `algebra` | 8 | 59 to 240 | 8 | 1, of `mixed` |
| `calldata` | 6 | 25 to 321 | 6 | |
| `merkle` | 5 | 30 to 333 | 5 | |
| `starknet` | 2 | 19,077 and 19,122 | 2 | |
| `sphincs` | 1 | 3,850 | 1 | |

(The bytes as first recorded here were each one too few: the script
halved the file's length less one, and a `.hex` ends with no newline.
Corrected with the rerun below, against the `length` `evmrun deploy`
prints.)

The signatures were of one to ten words of head and none to seven
returned, with `uint256[]`, `bytes32[]`, `uint256[4]`, `uint256[5]`,
`bytes`, `bytes32`, `int256` and `bool`; none had a type `pack` does not
know, and none a tuple.

The two refusals, and whether they are right:

| Code, signature | Refused with | Right? |
|---|---|---|
| `algebra`'s `mixed`, `both(uint256 x, uint256 y)(uint256, uint256)` | `the signature's head is 2 words and no argument has data after it, and the kernel reads 1 more: at 68` | No. The signature is the function's. The code is a contract of two functions, and `pack` held it to the words both read together. |
| `babyjubjub`'s `contract`, `isValidPublicKey(uint256 x, uint256 y)(bool)` | `the signature returns 1 words and the kernel 0` | No. The signature is the function's: `pack` held it to what the contract's other function returns. |

Three of the 35 that were packed should not have been as they were:
`mixed` with `goldRound`'s signature, `contract` with
`requireValidPublicKey`'s, and `starknet`'s `column`. Each is a
contract behind a dispatcher: its `.ir` begins each function with `X
<selector>` (two, two and one). `pack` does not read those lines, so:

- the file it writes says "The code does not look at the selector",
  which is false of the three;
- for the two contracts of two functions the interface has one of them,
  and the head and the answer were held to a mixture: every `W` of the
  file, and the last `O`;
- nothing holds the name in the signature to the selector the code
  tests. For `column` the selector of `compute(uint256)` is the code's
  (`make diff` calls it so), but a signature named otherwise would
  have been packed, and every call through it would revert.

Near the limit: `starknet`'s two codes, 19,122 and 19,077 bytes, 78% of
24,576; the next is `poseidon2`'s 6,544. None is refused for size.
Forks: every code needs Shanghai for PUSH0 and none a later one, as
must be, since the model has no instruction later than Shanghai's. No
code has data after its instructions.

Gas of the deployment through the proxy (`evmrun deploy`): 37,131 for
25 bytes to 3,869,853 for 19,122; `forge script`'s figure for `run()`
is about 41,000 to 482,000 more, the reading of two files among it.

To fix, proposed and not done (lines estimated from `reads` and
`head_agrees`, 13 and 30 lines today, the tests at 12 to 15 each, and
the template's tests at 6 to 10 each):

| | What | Lines, estimated |
|---|---|---|
| 1 | Read `X <selector>` in the `.ir`: cut the file into its functions, and hold a signature to the reads and the answer of its own function | 25 to 35, and two tests |
| 2 | Several signatures for a contract of several functions, one for each `X`, into one interface; refuse a count that differs | 20 to 30, and a test |
| 3 | The head comment by what the `.ir` says: "does not look at the selector" only where there is no `X`; otherwise that a call whose selector is none of the functions' reverts | 10 |
| 4 | The selector: `adder` has no Keccak-256, so the generated forge test requires `I<Name>.f.selector` to be the `X` of the `.ir`, written into the test as a constant; solc computes it | 10 to 15 in the template, and a test |
| 5 | `make pack` in an example that has a contract behind a dispatcher (`babyjubjub` or `starknet`), so that 1 to 4 are run | a `pack/` of about 65 lines and 20 of Makefile, as the three have |

Until then `adder pack` is right only for a code that is one function
with no dispatcher, which the three examples with `make pack` are.

## Built: a contract behind a dispatcher (2026-12-08)

The five above, as proposed.

- `pack::functions` cuts the `.ir` at each `X <selector>` line: a
  kernel of words for each function, with its selector, or one with
  none for a code that has no such line. `head_agrees` is given one
  function's lines, so `W` and the last `O` are that function's own.
- `adder pack` takes `<signatures>`: one, or one for each function with
  `;` between, in the order of the selectors in the `.ir`, which is the
  order the dispatcher tests them. `pack::matched` holds the i-th to the
  i-th function and refuses a count that differs, naming the selectors.
  Two functions of one name are refused: the test below tells them
  apart by name, and no kernel here has an overload.
- One interface holds every function, each with `@notice The code
  answers this under the selector 0x...`. The head comment says "does
  not look at the selector" only of a code with no `X`; of one with, that
  it answers each function under its selector, the first four bytes of
  the data with zeros where the data ends sooner (`Gen.dispatchNodes`:
  the word at offset 0, shifted), and reverts with no data under any
  other (`dispatch` in `Build.lean`).
- The selector is the one thing `adder` cannot say of a signature,
  having no Keccak-256. Where the code has selectors the generated test
  has a fifth, `test_the_selectors_are_the_codes`: `I<Name>.f.selector
  == bytes4(0x...)` for each function, the constant from the `.ir`. solc
  computes the left side. So a signature of the right shape under the
  wrong name is packed by `adder pack` and refused by `forge test`; who
  does not run the generated test is not told.
- `examples/babyjubjub` has `make pack`, in its `check`: the contract
  of both functions (`contract.hex`, 685 bytes, `contract_bytecode`)
  as `BabyJubJub`, and `pack/`, where `Keys` checks the code in its
  constructor and calls each function. Its test takes a key the
  example's generator writes as usable and the point one above it,
  with what `Key` in `baseline/` says of each (`evmrun call`: true and
  passes; false and reverts), and a call under `0xdeadbeef`, which
  reverts with no data. Nine tests, and the script (gas 214,098).

Lines, counted from the diff: `pack.rs` 128 added and 21 removed outside
its tests (estimated 65 to 90 for the first four), 91 of tests added and
6 removed (seven new tests, 22 in all); `main.rs` 17 and 13;
`pack/` 86 lines with its `foundry.toml`, the Makefile 30.

Rerun, the 37 runs of the section above with the same script, then
seven more for what a contract now takes:

| Runs | Before | Now |
|---|---|---|
| 32, of a code with no `X` | packed, four tests and the script pass | the same; for `examples/mimc` the five files written are the bytes written before (`cmp`) |
| `starknet`'s `column`, `compute(uint256 x)(uint256)` | packed, the file saying the code does not look at the selector | packed, the file naming `0x5ed86d5c`; five tests pass, the selector's among them, and the script |
| `mixed` with `both`'s signature alone; `contract` with `isValidPublicKey`'s alone | refused, wrongly, for words another function reads or returns | refused, rightly: `the code answers 2 selectors (56d0b49d, 8f991d8f), and 1 signature is given: one for each, in that order, with ';' between` |
| `mixed` with `goldRound`'s alone; `contract` with `requireValidPublicKey`'s alone | packed, wrongly: an interface of one function of two | refused, rightly, with the same message |
| `mixed` with both signatures; `contract` with both | not run | packed; five tests and the script pass |
| The two again with the signatures in the other order | not run | refused: ``` `goldRound`, held to the function under the selector 56d0b49d: the signature's head is 3 words, at offsets 4, 36, 68, and of those the kernel reads 2: at 4, 36 ``` and ``` `requireValidPublicKey`, held to the function under the selector 3e99c395: the signature returns 0 words and the kernel 1 ``` |
| `contract` with `isValid` for `isValidPublicKey`; `column` with `calc` for `compute` | not run | packed; `forge test` fails: `the code answers isValid under another selector`, and `calc` likewise |
| `column` with `compute(uint256 x, uint256 y)(uint256)` | not run | refused: the head is 2 words and the kernel reads 1 |

Of the 37: 33 packed and 4 refused, each refusal right (a contract of
two functions given one signature) and no code packed as what it is
not. The message's quotes around `;` are backticks in the tool's text.

Not done: an overload; a contract of which a project wants some
functions and not others (every `X` needs its signature); a selector
checked where no one runs forge (the constructor's check could compare
them at the cost of code in the caller, and was not asked for).
