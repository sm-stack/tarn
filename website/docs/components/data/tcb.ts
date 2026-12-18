// The five files `tarn audit` pins, with whole-file line counts (`wc -l`).

export type PinnedFile = {
  file: string
  lines: number
  role: string
  /** Core Semantic TCB, or the proved checker pinned beside it. */
  layer: 'core' | 'checker'
}

export const pinnedFiles: PinnedFile[] = [
  {
    file: 'Lang.lean',
    lines: 714,
    role: 'Calls, chain inputs, words and outcomes',
    layer: 'core',
  },
  {
    file: 'Plain.lean',
    lines: 245,
    role: 'Primitives of ordinary Lean functions',
    layer: 'core',
  },
  {
    file: 'Evm.lean',
    lines: 457,
    role: 'Instruction behavior, Runs and Returns',
    layer: 'core',
  },
  {
    file: 'Core.lean',
    lines: 113,
    role: 'Operations that tarn_do expands to',
    layer: 'core',
  },
  {
    file: 'Check.lean',
    lines: 1475,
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
    name: 'Macros and elaborators',
    where: 'Prelude.lean · Forward.lean',
    why: 'Their output is the expanded entry. Read it with tarn inspect --expanded.',
  },
  {
    name: 'solc',
    where: 'not involved',
    why: 'The runtime is emitted directly. Review Solidity callers and adapters separately.',
  },
]
