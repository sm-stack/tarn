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
  background: '#161e21',
  foreground: '#dae5e8',
  comment: '#7f949b',
  keyword: '#6cb8ca',
  attribute: '#8cc9d6',
  macro: '#77c2b3',
  definition: '#f2f7f8',
  type: '#a7c4cf',
  namespace: '#c8d6da',
  string: '#9bc9b6',
  number: '#8ebfd4',
  operator: '#9db1b8',
  punctuation: '#8fa3aa',
  variable: '#dae5e8',
  inserted: '#8cc9b8',
  deleted: '#e07a66',
  invalid: '#e07a66',
})

export const tarnLight = theme('tarn-light', 'light', {
  background: '#eff2f1',
  foreground: '#1c272a',
  comment: '#5d6e73',
  keyword: '#125b6e',
  attribute: '#1d6c75',
  macro: '#14665c',
  definition: '#11181a',
  type: '#2c4c57',
  namespace: '#283438',
  string: '#1f5c4e',
  number: '#185069',
  operator: '#4c5f65',
  punctuation: '#5b6c72',
  variable: '#1c272a',
  inserted: '#14665c',
  deleted: '#a63a28',
  invalid: '#a63a28',
})
