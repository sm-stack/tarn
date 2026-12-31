// Base and transaction pins follow src/project/pins.rs.

export type PinnedFile = {
  file: string
  role: string
  layer: 'core' | 'abi' | 'checker' | 'surface'
}

/** Shared Tier 1 definitions. */
const sharedCore: PinnedFile[] = [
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
    role: 'Call, Chain oracles, signed word ops, precompiles, byte helpers and Outcome (179 lines)',
    layer: 'core',
  },
  {
    file: 'Plain.lean',
    role: 'Pure Lean primitives, wrapping arithmetic and Kernel.preAt (190 lines)',
    layer: 'core',
  },
  {
    file: 'Core.lean',
    role: 'Pure semantics, checked indexing and core combinators (170 lines)',
    layer: 'core',
  },
]

export const coreFiles: PinnedFile[] = [
  ...sharedCore,
  { file: 'Tx/Run.lean', role: 'Transaction execution', layer: 'core' },
  { file: 'Tx/Actions.lean', role: 'Storage, events and method grades', layer: 'core' },
  { file: 'Tx/Calls.lean', role: 'External calls and replies', layer: 'core' },
  { file: 'Tx/Query.lean', role: 'Read-only queries', layer: 'core' },
  { file: 'Tx/Precompiles.lean', role: 'Precompile calls including recovery', layer: 'core' },
  { file: 'Tx/ImageDef.lean', role: 'Deployment and immutables', layer: 'core' },
  { file: 'Tx/Bundle.lean', role: 'Execution across facets', layer: 'core' },
]

export const pinCount = 115
export const tiers =
  'Tier 1: core compiler semantics (12 files, 1,641 lines). Tier 2: typed surface, ABI, spec and library definitions (22 files, 2,065 lines).'

/** Integrity pins shared by all projects. */
export const pinnedFiles: PinnedFile[] = [
  ...sharedCore,
  { file: 'Bn254.lean', role: 'Optional scalar field operations', layer: 'surface' },
  { file: 'Surface/Return.lean', role: 'Optional slice, pair and raw return encoders', layer: 'abi' },
  {
    file: 'SolidityABI.lean',
    role: 'Standalone canonical Solidity ABI codec',
    layer: 'abi',
  },
  {
    file: 'Check.lean',
    role: 'Bytecode checker, proved sound once in Sound.lean. Outside TCB, pinned for integrity (986 lines)',
    layer: 'checker',
  },
  {
    file: 'Proof/WordBounds.lean',
    role: 'Bounds of the words of a call, a lemma that typed reads carry (64 lines)',
    layer: 'checker',
  },
  {
    file: 'Surface/Dispatch.lean',
    role: 'Typed method tables, fixed ABI interpreter and Verified.encodedCall definitions',
    layer: 'surface',
  },
  { file: 'Prelude.lean', role: 'External wrappers and library macros', layer: 'surface' },
  { file: 'Precompiles.lean', role: 'Precompile calls and failure policy', layer: 'surface' },
  { file: 'Surface/Pure.lean', role: 'Lemmas for Pure calls', layer: 'surface' },
  { file: 'Surface/Word.lean', role: 'Word, address, IntN, Fp and slice types', layer: 'surface' },
  { file: 'Proof/TypedBounds.lean', role: 'Bounds for typed operations', layer: 'checker' },
  { file: 'Surface/Types.lean', role: 'Typed word operations and instances', layer: 'surface' },
  { file: 'Surface/TypesProof.lean', role: 'Word comparisons and calldata fold proofs', layer: 'surface' },
  { file: 'Surface/AbiRead.lean', role: 'Calldata reads and guards', layer: 'abi' },
  { file: 'Surface/CheckedDef.lean', role: 'Checked arithmetic and panic payloads', layer: 'surface' },
  { file: 'Surface/Checked.lean', role: 'Arithmetic and error macros', layer: 'surface' },
  { file: 'Surface/Do.lean', role: 'Low-level do notation', layer: 'surface' },
  { file: 'Surface/For.lean', role: 'Loop operations', layer: 'surface' },
  { file: 'Surface/PreludeSpec.lean', role: 'Pure helpers and word operations', layer: 'surface' },
  { file: 'Surface/PreludeABI.lean', role: 'Signatures, selectors and ABI layout', layer: 'surface' },
  { file: 'Surface/SurfaceAbi.lean', role: 'Surface ABI type inference', layer: 'surface' },
  { file: 'Surface/Cursor.lean', role: 'Calldata cursor', layer: 'surface' },
  { file: 'Surface/StdDo.lean', role: 'Checked arithmetic instances and indexing macros', layer: 'surface' },
  { file: 'Surface/Forward.lean', role: 'tarn_do and kernel_do elaboration', layer: 'surface' },
  { file: 'Surface/Packed.lean', role: 'Packed calldata layouts', layer: 'surface' },
  { file: 'Surface/Buffer.lean', role: 'buffer! syntax and expansion', layer: 'surface' },
  { file: 'Surface/Table.lean', role: 'table! elaboration', layer: 'surface' },
  { file: 'Surface/Helpers.lean', role: 'Surface helper registration', layer: 'surface' },
  { file: 'Swar/Fields.lean', role: 'Word lane field constants', layer: 'surface' },
  { file: 'Swar/Library.lean', role: 'Packed word operations', layer: 'surface' },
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
    where: 'Check.lean · Tx/Generate.lean',
    why: 'Check.lean is proved sound once in Sound.lean. Every generated proof is replayed from scratch by the kernel.',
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
