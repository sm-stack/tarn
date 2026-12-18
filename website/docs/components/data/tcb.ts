// The five files `tarn audit` pins.

export type PinnedFile = {
  file: string
  role: string
  /** Core Semantic TCB, or the proved checker pinned beside it. */
  layer: 'core' | 'checker'
}

export const pinnedFiles: PinnedFile[] = [
  {
    file: 'Lang.lean',
    role: 'Calls, chain inputs, words and outcomes',
    layer: 'core',
  },
  {
    file: 'Plain.lean',
    role: 'Primitives of ordinary Lean functions',
    layer: 'core',
  },
  {
    file: 'Evm.lean',
    role: 'Instruction behavior, Runs and Returns',
    layer: 'core',
  },
  {
    file: 'Core.lean',
    role: 'Operations used by the proved normalization',
    layer: 'core',
  },
  {
    file: 'Check.lean',
    role: 'The checker, proved sound once',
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
    name: 'Macros and linter',
    where: 'Prelude.lean · Forward.lean · StdDo.lean',
    why: 'Lints forbidden syntax and delegates control flow to Lean standard do. Inspect with tarn inspect --expanded.',
  },
  {
    name: 'solc',
    where: 'not involved',
    why: 'The runtime is emitted directly. Review Solidity callers and adapters separately.',
  },
]
