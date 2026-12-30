// Core semantic definitions and the 29 files that `tarn audit` pins by SHA-256 in every project.
// A stateful project has 68 more pins: `src/project/pins.rs` lists them all.

export type PinnedFile = {
  file: string
  role: string
  layer: 'core' | 'abi' | 'checker' | 'surface'
}

/** Semantic TCB files for Level 1 high-level contracts (1,160 core lines + optional 58 + 148 ABI). */
export const coreFiles: PinnedFile[] = [
  {
    file: 'Machine.lean',
    role: 'EVM instruction semantics, Runs and ended (487 lines)',
    layer: 'core',
  },
  {
    file: 'Tx/Tree.lean',
    role: 'The call, the account state and the tree a run follows (111 lines)',
    layer: 'core',
  },
  {
    file: 'Lang.lean',
    role: 'Call, Chain oracles, signed word ops, precompiles, byte helpers and Outcome (193 lines)',
    layer: 'core',
  },
  {
    file: 'Plain.lean',
    role: 'Pure Lean primitives, wrapping arithmetic and Kernel.preAt (256 lines)',
    layer: 'core',
  },
  {
    file: 'Core.lean',
    role: 'Imperative core combinators targeted by normalization (113 lines)',
    layer: 'core',
  },
  {
    file: 'DynamicReturnDef.lean',
    role: 'Returns of dynamic slices, pairs and raw bytes, only when used (58 lines)',
    layer: 'core',
  },
  {
    file: 'SolidityABI.lean',
    role: 'Standalone canonical Solidity ABI codec, zero imports (148 lines)',
    layer: 'abi',
  },
]

/** What `tarn audit` pins in a stateful project: `pinnedFiles` and 68 files more, most of them in `Tx/`. */
export const statefulPins = 97

/** The 29 files pinned by SHA-256 in every project for supply-chain integrity (pinning != TCB). */
export const pinnedFiles: PinnedFile[] = [
  ...coreFiles.slice(0, 6),
  {
    file: 'IR.lean',
    role: 'Graph IR; outside high-level TCB, used only by low-level Build kernels (552 lines)',
    layer: 'checker',
  },
  {
    file: 'Check.lean',
    role: 'Bytecode checker, proved sound once in Sound.lean; outside TCB, pinned for integrity (1,475 lines)',
    layer: 'checker',
  },
  {
    file: 'Proof/WordBounds.lean',
    role: 'Bounds of the words of a call, a lemma that typed reads carry (64 lines)',
    layer: 'checker',
  },
  coreFiles[6],
  {
    file: 'Surface/Dispatch.lean',
    role: 'Typed method tables, fixed ABI interpreter and Verified.encodedCall definitions',
    layer: 'surface',
  },
  { file: 'Prelude.lean', role: 'External wrappers and library macros', layer: 'surface' },
  { file: 'Precompiles.lean', role: 'Precompile calls and failure policy', layer: 'surface' },
  { file: 'Surface/Pure.lean', role: 'Pure call semantics', layer: 'surface' },
  { file: 'Surface/Types.lean', role: 'Word, address, intN, Fp and slice types', layer: 'surface' },
  { file: 'Surface/Checked.lean', role: 'Checked arithmetic and panic payloads', layer: 'surface' },
  { file: 'Surface/Do.lean', role: 'Low-level do notation', layer: 'surface' },
  { file: 'Surface/For.lean', role: 'Loop operations', layer: 'surface' },
  { file: 'Surface/PreludeSpec.lean', role: 'Calldata decoding and guards', layer: 'surface' },
  { file: 'Surface/PreludeABI.lean', role: 'Signatures, selectors and ABI layout', layer: 'surface' },
  { file: 'Surface/SurfaceAbi.lean', role: 'Surface ABI type inference', layer: 'surface' },
  { file: 'Surface/Cursor.lean', role: 'Calldata cursor', layer: 'surface' },
  { file: 'Surface/StdDo.lean', role: 'Checked arithmetic instances and indexing macros', layer: 'surface' },
  { file: 'Surface/Forward.lean', role: 'tarn_do and kernel_do elaboration', layer: 'surface' },
  { file: 'Surface/Packed.lean', role: 'Packed calldata layouts', layer: 'surface' },
  { file: 'Surface/Buffer.lean', role: 'buffer! syntax and expansion', layer: 'surface' },
  { file: 'Surface/Table.lean', role: 'table! elaboration', layer: 'surface' },
  { file: 'Surface/Helpers.lean', role: 'Surface helper registration', layer: 'surface' },
  { file: 'Surface/ByteSwap.lean', role: 'Little-endian reads and byte reversal', layer: 'surface' },
]

export type Outside = { name: string; where: string; why: string }

export const outside: Outside[] = [
  {
    name: 'Rust optimizer',
    where: 'src/',
    why: 'Searches for low-gas layouts and emits candidate bytecode plus a witness. Lean checks every build.',
  },
  {
    name: 'Bytecode checker & proof generator',
    where: 'Check.lean · Gen/',
    why: 'Check.lean is proved sound once in Sound.lean; every generated proof is replayed from scratch by the kernel.',
  },
  {
    name: 'Frontend normalizer',
    where: 'Read/StdDo.lean · Read/',
    why: 'Proves a kernel-checked equality (f.stdCore) from Lean standard do to Tarn.Core on every build.',
  },
  {
    name: 'Syntax-only linters',
    where: 'Forward.lean · StdDo.lean',
    why: 'Only reject unsupported constructs before elaboration. They cannot forge a proof.',
  },
  {
    name: 'solc',
    where: 'not involved',
    why: 'Runtime bytecode is emitted directly from Lean. Solidity is never in the build or verification path.',
  },
]
