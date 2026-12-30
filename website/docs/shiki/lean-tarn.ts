// Lean 4 grammar for code blocks, extended with Tarn's surface syntax.
//
// Shiki bundles the upstream Lean 4 TextMate grammar. This registration
// keeps its name (`lean`, alias `lean4`) and puts a few Tarn patterns in
// front of it, so `tarn_do`, `require!` and the contract types read as
// language rather than as plain identifiers.
//
// It also restates the comment rules. Upstream's rules include a
// `source.lean4.markdown` grammar that Shiki does not bundle, and with
// that include unresolved a `--` line comment is not scoped as a comment
// at all: keywords inside it light up. The rules below are upstream's
// without the include.
import type { LanguageRegistration } from 'shiki'
import lean from 'shiki/langs/lean.mjs'

const [upstream] = lean
if (!upstream) throw new Error('shiki no longer bundles the Lean 4 grammar')

const blocks = ['contract', 'tarn_do', 'kernel_do', 'unchecked']

const macros = [
  'error!',
  'require!',
  'revert!',
  'checked!',
  'evmPanic!',
  'table!',
  'buffer!',
  'packedLayout!',
  'dispatch!',
  'dispatchMay!',
]

const types = [
  'U256',
  'I128',
  'I256',
  'IntN',
  'Word',
  'Bytes32',
  'BytesN',
  'Bytes8',
  'Address',
  'CallBytes',
  'CallArray',
  'Pure',
  'View',
  'Tx',
  'May',
  'Fp',
  'ChainCtx',
  'CallCtx',
  'Nat',
  'Bool',
  'Unit',
  'Array',
  'List',
  'Option',
]

const spec = ['OnSuccess', 'Succeeds', 'Refines', 'RefinesTotal', 'RevertsWhen', 'tarn_spec', 'vcgen']

const escape = (word: string) => word.replace(/[.*+?^${}()|[\]\\!]/g, '\\$&')
const anyOf = (words: string[]) => words.map(escape).join('|')

const comment = (begin: string, name: string, end = '-/') => ({
  begin,
  end,
  name,
  patterns: end === '-/' ? [{ include: '#blockComment' }] : [],
})

export const leanTarn: LanguageRegistration = {
  ...upstream,
  repository: {
    ...upstream.repository,
    dashComment: comment('--', 'comment.line.double-dash.lean4', '$'),
    docComment: comment('/--', 'comment.block.documentation.lean4'),
    modDocComment: comment('/-!', 'comment.block.documentation.lean4'),
    blockComment: comment('/-', 'comment.block.lean4'),
    // The upstream repository type carries a location field that an
    // object literal of rules cannot satisfy.
  } as LanguageRegistration['repository'],
  patterns: [
    { include: '#comments' },
    { match: `(?<![\\w.])(${anyOf(blocks)})\\b`, name: 'keyword.control.tarn.lean4' },
    { match: `(?<![\\w.])(${anyOf(macros)})`, name: 'support.function.macro.tarn.lean4' },
    { match: `(?<![\\w.])(${anyOf(spec)})\\b`, name: 'support.function.spec.tarn.lean4' },
    { match: `(?<![\\w.])(${anyOf(types)})\\b(?!\\.)`, name: 'support.type.tarn.lean4' },
    { match: '\\bTarn(?:\\.[A-Z][\\w]*)+', name: 'entity.name.namespace.tarn.lean4' },
    { match: '←|→|↦|:=|∀|∃|λ|⦃|⦄|∧|∨|¬|≤|≥|≠', name: 'keyword.operator.lean4' },
    ...upstream.patterns,
  ],
}
