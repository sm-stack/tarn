# Tarn documentation site

The public documentation for Tarn, built with [Vocs](https://vocs.dev).
This directory is self-contained: nothing here is read by the compiler,
its tests or `make check`.

## Develop

Uses [Bun](https://bun.sh) (`bun.lock` is committed).

```sh
cd website
bun install
bun run dev       # local server with hot reload
bun run build     # static site in dist/public
bun run preview   # serve the build
bunx tsc --noEmit # type-check components and config
```

The build fails on a broken internal link, an MDX error or a component
that has no Markdown renderer. It does not fail on an unknown code-fence
language: that block renders without highlighting.

## Layout

| Path | Contents |
| --- | --- |
| `vocs.config.ts` | Title, navigation, sidebar and code highlighting |
| `docs/pages/` | One MDX file per route. `index.mdx` is the landing page. |
| `docs/pages/_root.css` | Design tokens (`--tarn-*`) and the Vocs theme mapping |
| `docs/pages/_slots.tsx` | The site footer |
| `docs/components/` | React components, each with its CSS module |
| `docs/components/data/` | Benchmark figures, pinned TCB file list, terminal transcripts |
| `docs/shiki/` | The Lean grammar with Tarn's vocabulary, and both code themes |
| `docs/markdown.ts` | Markdown forms of the components, for `llms.txt` and the `.md` pages |
| `public/` | Logos, favicon and the social card |

## Keeping figures current

The numbers on the site are copied from the repository, not computed.

- `docs/components/data/benchmarks.ts` mirrors the tables in `README.md`
  and `benchmarks/README.md`. Change them there first.
- `docs/components/data/tcb.ts` lists the pinned files
  (`Lang.lean`, `Plain.lean`, `Tx/Tree.lean`, `Machine.lean`, `Core.lean`,
  `Check.lean` and the rest) and their roles. Update it if the pinned set
  changes, and the count of a stateful project, `statefulPins`, with it.
  `src/project/pins.rs` has both sets.

- `docs/components/data/transcripts.ts` follows the CLI's own format
  strings. Lines whose values vary by run are elided, never invented.

## Fence languages

`codeHighlight.langs` in `vocs.config.ts` lists every language a page may
use: `lean`, `sh`/`bash`, `console`, `toml`, `solidity`, `json`, `diff`,
`ts`, `tsx` and `text`. Add a language there before using it in a page.

## Adding a component

A component used in a page needs a renderer in `docs/markdown.ts`, or the
build stops at the Markdown export. Size it with container queries: the
same component sits in the wide landing page and in a docs column.

## Assets

`public/og.png` is a 2x rasterization of `public/og.svg`. Regenerate it
after editing the SVG. The wordmark in the logos is outlined Inter, so the
SVGs do not depend on an installed font.
