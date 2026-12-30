import { defineConfig } from 'vocs/config'
import { markdownComponents } from './docs/markdown.ts'
import { leanTarn } from './docs/shiki/lean-tarn.ts'
import { tarnDark, tarnLight } from './docs/shiki/themes.ts'

const repo = 'https://github.com/sm-stack/tarn'

export default defineConfig({
  title: 'Tarn',
  titleTemplate: '%s · Tarn',
  description: 'Formally verified Lean 4 to EVM compiler. Easy to prove, and cheaper than Solidity, generated Yul, and hand-written asm.',

  // Pages, components and styles live under `docs/`. Vocs serves static
  // assets from `public/` beside this file.
  srcDir: 'docs',
  basePath: process.env.DOCS_BASE_PATH || undefined,
  // Plain HTML output for any static host. The social card is a file for
  // the same reason: this strategy has no `/api/og` endpoint.
  renderStrategy: 'full-static',
  ogImageUrl: '/og.png',

  logoUrl: {
    light: '/tarn-logo-light.svg',
    dark: '/tarn-logo-dark.svg',
  },
  iconUrl: '/favicon.svg',
  accentColor: 'light-dark(#125b6e, #6cb8ca)',
  colorScheme: 'light dark',

  socials: [{ icon: 'github', link: repo }],
  editLink: {
    link: `${repo}/edit/main/website/docs/pages/:path`,
    text: 'Edit this page on GitHub',
  },

  // Markdown twins of the React components, for `llms.txt` and the
  // `.md` form of each page. An unrendered component fails the build.
  markdown: {
    output: { validation: 'fail', components: markdownComponents },
  },

  codeHighlight: {
    themes: { light: tarnLight, dark: tarnDark } as never,
    // Listing languages replaces Vocs' scan of the pages, so every fence
    // language used in `docs/pages` appears here. `leanTarn` registers
    // as `lean` with the alias `lean4`.
    langs: [
      leanTarn,
      'bash',
      'console',
      'diff',
      'json',
      'solidity',
      'toml',
      'ts',
      'tsx',
      'plaintext',
    ] as never,
    langAlias: {
      sh: 'bash',
      shell: 'bash',
      text: 'plaintext',
    },
  },

  topNav: [
    {
      text: 'Docs',
      link: '/getting-started/overview',
      match: (path) =>
        Boolean(
          path?.startsWith('/getting-started') ||
            path?.startsWith('/guide') ||
            path === '/reference/manifest' ||
            path === '/reference/limits' ||
            path === '/reference/policies',
        ),
    },
    { text: 'Benchmarks', link: '/benchmarks/overview', match: '/benchmarks' },
    { text: 'Verification', link: '/verification/how-it-works', match: '/verification' },
    { text: 'CLI', link: '/reference/cli', match: '/reference/cli' },
  ],

  sidebar: [
    {
      text: 'Getting Started',
      items: [
        { text: 'Overview', link: '/getting-started/overview' },
        { text: 'Installation', link: '/getting-started/installation' },
        { text: 'Quickstart', link: '/getting-started/quickstart' },
        { text: 'Stateful Contracts', link: '/getting-started/stateful' },
      ],
    },
    {
      text: 'Benchmarks',
      items: [
        { text: 'Overview & Methodology', link: '/benchmarks/overview' },
        { text: 'Post-Quantum Verifiers', link: '/benchmarks/pqc-and-crypto' },
        { text: 'ZK Verifiers (Airbender & Ziren)', link: '/benchmarks/zk-verifiers' },
        { text: 'DeFi (Curve StableSwap-NG)', link: '/benchmarks/curve-stableswap' },
        { text: 'Storage Proof & ECDSA', link: '/benchmarks/storage-and-ecdsa' },
        { text: 'Contracts & Libraries', link: '/benchmarks/contracts' },
      ],
    },
    {
      text: 'Formal Verification',
      items: [
        { text: 'How Translation Validation Works', link: '/verification/how-it-works' },
        { text: 'TCB & Axiom Policy', link: '/verification/tcb-and-axioms' },
        { text: 'Proving Contract Specs with tarn_spec', link: '/verification/tarn-spec' },
        { text: 'Specs of Stateful Contracts', link: '/verification/stateful-specs' },
        { text: 'Verified Bridges', link: '/verification/bridges' },
        { text: 'Auditing Deployed Bytecode', link: '/verification/auditing' },
      ],
    },
    {
      text: 'Language Guide',
      items: [
        { text: 'Idiomatic Tarn', link: '/guide/idiomatic-tarn' },
        { text: 'tarn_do Imperative DSL', link: '/guide/tarn-do' },
        { text: 'Numeric Types & Checked Arithmetic', link: '/guide/types' },
        { text: 'Attributes & Strict ABI', link: '/guide/attributes-and-abi' },
        { text: 'Arrays, Tables & Buffers', link: '/guide/arrays-and-tables' },
        { text: 'Precompiles', link: '/guide/precompiles' },
        { text: 'Low-Level Binary Verifiers', link: '/guide/verifiers' },
      ],
    },
    {
      text: 'Reference',
      items: [
        { text: 'CLI Commands', link: '/reference/cli' },
        { text: 'Tarn.toml Manifest', link: '/reference/manifest' },
        { text: 'Current Limits & Roadmap', link: '/reference/limits' },
        { text: 'Guarantees & Versions', link: '/reference/policies' },
      ],
    },
  ],
})
