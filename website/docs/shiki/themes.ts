// Two inks on paper or graphite. Keywords and macros carry the accent.
import type { ThemeRegistration } from 'shiki'

type Palette = {
  background: string
  foreground: string
  comment: string
  keyword: string
  attribute: string
  macro: string
  definition: string
  type: string
  namespace: string
  string: string
  number: string
  operator: string
  punctuation: string
  variable: string
  inserted: string
  deleted: string
  invalid: string
}

function theme(name: string, type: 'dark' | 'light', c: Palette): ThemeRegistration {
  return {
    name,
    type,
    colors: {
      'editor.background': c.background,
      'editor.foreground': c.foreground,
    },
    settings: [
      { settings: { background: c.background, foreground: c.foreground } },
      {
        scope: ['comment', 'punctuation.definition.comment', 'string.comment'],
        settings: { foreground: c.comment, fontStyle: 'italic' },
      },
      {
        scope: [
          'keyword',
          'storage',
          'storage.type',
          'keyword.control',
          'keyword.other',
          'variable.language',
        ],
        settings: { foreground: c.keyword },
      },
      {
        scope: [
          'storage.modifier',
          'entity.other.attribute-name',
          'meta.attribute',
          'punctuation.definition.annotation',
        ],
        settings: { foreground: c.attribute },
      },
      {
        scope: ['support.function.macro', 'support.function.spec', 'support.function.builtin'],
        settings: { foreground: c.macro },
      },
      {
        scope: [
          'entity.name.function',
          'entity.name.section',
          'meta.definitioncommand entity.name',
          'support.function',
        ],
        settings: { foreground: c.definition },
      },
      {
        scope: [
          'support.type',
          'support.class',
          'entity.name.type',
          'entity.name.class',
          'entity.other.inherited-class',
          'storage.type.lean4',
        ],
        settings: { foreground: c.type },
      },
      {
        scope: ['entity.name.namespace', 'entity.name.tag', 'support.type.property-name'],
        settings: { foreground: c.namespace },
      },
      {
        scope: ['string', 'string.quoted', 'punctuation.definition.string', 'string.regexp'],
        settings: { foreground: c.string },
      },
      {
        scope: [
          'constant.numeric',
          'constant.language',
          'constant.character',
          'constant.other',
          'support.constant',
        ],
        settings: { foreground: c.number },
      },
      {
        scope: ['keyword.operator', 'punctuation.separator.key-value', 'punctuation.accessor'],
        settings: { foreground: c.operator },
      },
      {
        scope: ['punctuation', 'meta.brace', 'punctuation.definition.tag'],
        settings: { foreground: c.punctuation },
      },
      {
        scope: ['variable', 'variable.other', 'variable.parameter', 'meta.embedded'],
        settings: { foreground: c.variable },
      },
      {
        scope: ['markup.inserted', 'meta.diff.header.to-file'],
        settings: { foreground: c.inserted },
      },
      {
        scope: ['markup.deleted', 'meta.diff.header.from-file'],
        settings: { foreground: c.deleted },
      },
      {
        scope: ['markup.heading', 'markup.bold'],
        settings: { foreground: c.definition, fontStyle: 'bold' },
      },
      { scope: ['markup.italic'], settings: { fontStyle: 'italic' } },
      { scope: ['markup.inline.raw', 'markup.fenced_code'], settings: { foreground: c.string } },
      { scope: ['invalid', 'invalid.illegal'], settings: { foreground: c.invalid } },
    ],
  }
}

export const tarnDark = theme('tarn-dark', 'dark', {
  background: '#1b1b19',
  foreground: '#e5e3dc',
  comment: '#a29f96',
  keyword: '#f08d69',
  attribute: '#e89d82',
  macro: '#ff9770',
  definition: '#faf9f6',
  type: '#d4c6b3',
  namespace: '#e4dfd4',
  string: '#e2b39c',
  number: '#f2ab88',
  operator: '#c2bfb6',
  punctuation: '#bdbab2',
  variable: '#e5e3dc',
  inserted: '#ecebe6',
  deleted: '#ef835e',
  invalid: '#ff9770',
})

export const tarnLight = theme('tarn-light', 'light', {
  background: '#f3f1ec',
  foreground: '#252522',
  comment: '#696760',
  keyword: '#a83214',
  attribute: '#944325',
  macro: '#a83214',
  definition: '#141413',
  type: '#554431',
  namespace: '#33322e',
  string: '#874128',
  number: '#903015',
  operator: '#595750',
  punctuation: '#65635e',
  variable: '#252522',
  inserted: '#141413',
  deleted: '#a83214',
  invalid: '#a83214',
})
