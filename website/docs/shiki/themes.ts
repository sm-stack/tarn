// Code themes that share the site's palette: basalt and ice in dark mode,
// mineral snow in light mode. One warm tone is kept for strings so that
// literals stand apart from the cool keyword and type colors.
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
      { scope: ['markup.inserted', 'meta.diff.header.to-file'], settings: { foreground: c.inserted } },
      { scope: ['markup.deleted', 'meta.diff.header.from-file'], settings: { foreground: c.deleted } },
      { scope: ['markup.heading', 'markup.bold'], settings: { foreground: c.definition, fontStyle: 'bold' } },
      { scope: ['markup.italic'], settings: { fontStyle: 'italic' } },
      { scope: ['markup.inline.raw', 'markup.fenced_code'], settings: { foreground: c.string } },
      { scope: ['invalid', 'invalid.illegal'], settings: { foreground: c.invalid } },
    ],
  }
}

export const tarnDark = theme('tarn-dark', 'dark', {
  background: '#0c1218',
  foreground: '#d5dee8',
  comment: '#5d6d7f',
  keyword: '#5cc8fa',
  attribute: '#5eead4',
  macro: '#22d3ee',
  definition: '#f1f5f9',
  type: '#9db9d6',
  namespace: '#b9c7d6',
  string: '#dcc48e',
  number: '#a5e3f0',
  operator: '#8496a9',
  punctuation: '#7b8a9b',
  variable: '#d5dee8',
  inserted: '#5eead4',
  deleted: '#f58a8a',
  invalid: '#f87171',
})

export const tarnLight = theme('tarn-light', 'light', {
  background: '#f4f7fa',
  foreground: '#1b2a38',
  comment: '#8494a5',
  keyword: '#0369a1',
  attribute: '#0f766e',
  macro: '#0e7490',
  definition: '#0c1620',
  type: '#3d5f84',
  namespace: '#44566a',
  string: '#8a5a12',
  number: '#0e7490',
  operator: '#5b6b7d',
  punctuation: '#66778a',
  variable: '#1b2a38',
  inserted: '#0f766e',
  deleted: '#b42318',
  invalid: '#b42318',
})
