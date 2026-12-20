// The files `tarn audit` pins.

export type PinnedFile = {
  file: string
  role: string
  /** Core Semantic TCB, or the proved checker / low-level IR pinned beside it. */
  layer: 'core' | 'checker' | 'surface'
}

export const pinnedFiles: PinnedFile[] = [
  {
    file: 'Lang.lean',
    role: 'Calls, chain inputs, signed word ops, precompiles, and outcomes (174 lines)',
    layer: 'core',
  },
  {
    file: 'Plain.lean',
    role: 'Primitives of ordinary Lean functions and Kernel.preAt (256 lines)',
    layer: 'core',
  },
  {
    file: 'Evm.lean',
    role: 'Instruction behavior, Runs and Returns (457 lines)',
    layer: 'core',
  },
  {
    file: 'Core.lean',
    role: 'Operations used by proved normalization (113 lines; no IR imports)',
    layer: 'core',
  },
  {
    file: 'DynamicReturnDef.lean',
    role: 'Dynamic-slice return encoding result / Pair.result, only when used (49 lines)',
    layer: 'core',
  },
  {
    file: 'IR.lean',
    role: 'Internal graph IR, only in TCB for low-level Build kernels (552 lines)',
    layer: 'checker',
  },
  {
    file: 'Check.lean',
    role: 'The checker, proved sound once (1,475 lines)',
    layer: 'checker',
  },
  { file: 'Prelude.lean', role: 'External wrappers and library macros', layer: 'surface' },
  { file: 'Precompiles.lean', role: 'Precompile calls and failure policy', layer: 'surface' },
  { file: 'SolidityABI.lean', role: 'Canonical Solidity ABI codec', layer: 'surface' },
  { file: 'Surface/Dispatch.lean', role: 'Typed method tables and fixed ABI interpreter', layer: 'surface' },
  { file: 'Surface/Pure.lean', role: 'Pure call semantics', layer: 'surface' },
  { file: 'Surface/Types.lean', role: 'Word and slice types', layer: 'surface' },
  { file: 'Surface/Checked.lean', role: 'Checked arithmetic', layer: 'surface' },
  { file: 'Surface/Do.lean', role: 'Low-level do notation', layer: 'surface' },
  { file: 'Surface/For.lean', role: 'Loop operations', layer: 'surface' },
  { file: 'Surface/PreludeSpec.lean', role: 'Calldata decoding and guards', layer: 'surface' },
  { file: 'Surface/PreludeABI.lean', role: 'Signatures, selectors and layout', layer: 'surface' },
  { file: 'Surface/SurfaceAbi.lean', role: 'Surface ABI type inference', layer: 'surface' },
  { file: 'Surface/Cursor.lean', role: 'Calldata cursor', layer: 'surface' },
  { file: 'Surface/StdDo.lean', role: 'Checked instances and indexing macros', layer: 'surface' },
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
    why: 'Searches for layouts and emits a witness. The checker accepts or refuses it.',
  },
  {
    name: 'Proof generator',
    where: 'Gen.lean',
    why: 'Whatever it writes, the kernel checks.',
  },
  {
    name: 'Frontend normalizer',
    where: 'Read/StdDo.lean · Read/',
    why: 'Proves a kernel-checked equality (f.stdCore) from Lean standard do to Tarn.Core.',
  },
  {
    name: 'Syntax-only linter',
    where: 'Lint checks in Forward.lean and StdDo.lean',
    why: 'Rejects forbidden syntax before elaboration. For macro rewrites (PreludeABI route, Prelude wrappers, StdDo accesses/std_action%), inspect the expanded entry with tarn inspect --expanded.',
  },
  {
    name: 'solc',
    where: 'not involved',
    why: 'The runtime is emitted directly. Review Solidity callers and adapters separately.',
  },
]
