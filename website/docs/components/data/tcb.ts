// The five files `tarn audit` pins, with their sizes and digests.
//
// Line counts are `wc -l` and digests are `shasum -a 256` of the files
// under `formal/Tarn/` at the commit named below. They change whenever a
// pinned file changes: recompute them with the command in `verifyCommand`
// and update this file in the same change.

export const pinnedAt = '08287ae'

export type PinnedFile = {
  file: string
  lines: number
  sha256: string
  role: string
  /** Core Semantic TCB, or the proved checker pinned beside it. */
  layer: 'core' | 'checker'
}

export const pinnedFiles: PinnedFile[] = [
  {
    file: 'Lang.lean',
    lines: 714,
    sha256: 'cc48aebc1561d30274e63674942fce87774c0c8b1307a6474739c4b1fa72d075',
    role: 'Calls, chain inputs, words and outcomes',
    layer: 'core',
  },
  {
    file: 'Plain.lean',
    lines: 245,
    sha256: '1c694ae5f86abb853177c517d12cf27ce1cbabae52908541661e92f51e0f1a09',
    role: 'Primitives of ordinary Lean functions',
    layer: 'core',
  },
  {
    file: 'Evm.lean',
    lines: 457,
    sha256: '4f74e252f2e270bd8111d60d78a3c84af0fd0cdba358f954d6a095ceccbf766f',
    role: 'Instruction behavior, Runs and Returns',
    layer: 'core',
  },
  {
    file: 'Core.lean',
    lines: 113,
    sha256: '2eb6f8e38bc0f9c5c969ce563df9c9358839d43ae4da6aeda1885655fa175709',
    role: 'Operations that tarn_do expands to',
    layer: 'core',
  },
  {
    file: 'Check.lean',
    lines: 1475,
    sha256: '44af97142eb43edb1f25cd621c3b0496d695b012b0a0915c80e275952476dd3b',
    role: 'The checker, proved sound once',
    layer: 'checker',
  },
]

export const verifyCommand = 'shasum -a 256 formal/Tarn/{Lang,Plain,Evm,Core,Check}.lean'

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
