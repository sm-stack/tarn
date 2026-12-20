// Core semantic definitions and the full 27-file SHA-256 pin list checked by `tarn audit`.

export type PinnedFile = {
  file: string
  role: string
  layer: 'core' | 'abi' | 'checker' | 'surface'
}

/** Visible summary table: core semantics (1,000 lines) + dynamic return def + shared ABI codec. */
export const coreFiles: PinnedFile[] = [
  {
    file: 'Evm.lean',
    role: 'EVM instruction semantics, Runs and Returns (457 lines)',
    layer: 'core',
  },
  {
    file: 'Lang.lean',
    role: 'Call, Chain oracles, signed word ops, precompiles and Outcome (174 lines)',
    layer: 'core',
  },
  {
    file: 'Plain.lean',
    role: 'Pure Lean primitives, wrapping arithmetic and Kernel.preAt (256 lines)',
    layer: 'core',
  },
  {
    file: 'Core.lean',
    role: 'Imperative core combinators targeted by normalization (113 lines; no IR imports)',
    layer: 'core',
  },
  {
    file: 'DynamicReturnDef.lean',
    role: 'Dynamic-slice return encoding result / Pair.result, only when used (49 lines)',
    layer: 'core',
  },
  {
    file: 'SolidityABI.lean',
    role: 'Standalone canonical Solidity ABI encoder and decoder, zero imports (148 lines)',
    layer: 'abi',
  },
]

/** Full 27-file list pinned by SHA-256 in `tarn audit` (7 Core/IR/Checker + 20 Surface/ABI). */
export const pinnedFiles: PinnedFile[] = [
  ...coreFiles.slice(0, 5),
  {
    file: 'IR.lean',
    role: 'Internal graph IR, only in TCB for low-level Build kernels (552 lines)',
    layer: 'checker',
  },
  {
    file: 'Check.lean',
    role: 'Symbolic bytecode checker, proved sound once in Sound.lean (1,475 lines)',
    layer: 'checker',
  },
  coreFiles[5],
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
    why: 'Searches for low-gas layouts and emits candidate bytecode plus a witness. The kernel accepts or rejects it.',
  },
  {
    name: 'Bytecode checker & proof generator',
    where: 'Check.lean · Gen/',
    why: 'Check.lean is proved sound once in Sound.lean; every generated proof is type-checked from scratch by Lean.',
  },
  {
    name: 'Frontend normalizer',
    where: 'Read/StdDo.lean · Read/',
    why: 'Proves a kernel-checked equality (f.stdCore) from Lean standard do to Tarn.Core on every build.',
  },
  {
    name: 'Syntax-only linters',
    where: 'Forward.lean · StdDo.lean',
    why: 'Only reject unsupported constructs before elaboration. They cannot alter a valid proof.',
  },
  {
    name: 'solc',
    where: 'not involved',
    why: 'Runtime bytecode is emitted directly from Lean. Solidity is never in the build or verification path.',
  },
]
