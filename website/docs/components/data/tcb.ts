// The seven files `tarn audit` pins.

export type PinnedFile = {
  file: string
  role: string
  /** Core Semantic TCB, or the proved checker / low-level IR pinned beside it. */
  layer: 'core' | 'checker'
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
    where: 'Forward.lean · StdDo.lean (lint)',
    why: 'Rejects forbidden syntax before elaboration. For macro rewrites (PreludeABI route, Prelude wrappers, StdDo accesses/std_action%), inspect the expanded entry with tarn inspect --expanded.',
  },
  {
    name: 'solc',
    where: 'not involved',
    why: 'The runtime is emitted directly. Review Solidity callers and adapters separately.',
  },
]
