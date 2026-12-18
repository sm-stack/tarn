'use client'

// The hero showcase: a Tarn contract on the left, and on the right what
// the CLI prints when it has proved the bytes for it. Two examples share
// the frame, the starter under `tarn ship` and the Curve benchmark under
// `tarn audit`. The text of both lives in `data/transcripts.ts`.
//
// The Lean pane is colored by a small tokenizer here rather than by
// Shiki, so the component renders on the client without a highlighter.

import { type ReactNode, useState } from 'react'
import { examples, type Line } from './data/transcripts'
import styles from './HeroTerminal.module.css'

export function HeroTerminal() {
  const [active, setActive] = useState(examples[0]!.id)
  const example = examples.find((e) => e.id === active) ?? examples[0]!

  return (
    <div className={styles.root} data-tarn>
      <div className={styles.tabs} role="tablist" aria-label="Example">
        {examples.map((e) => (
          <button
            key={e.id}
            type="button"
            role="tab"
            aria-selected={e.id === active}
            className={styles.tab}
            onClick={() => setActive(e.id)}
          >
            <span className={styles.tabTag}>{e.tag}</span>
            {e.tab}
          </button>
        ))}
        <span className={styles.proved} aria-hidden="true">
          <svg viewBox="0 0 16 16">
            <path d="m3.5 8.5 3 3 6-7" fill="none" stroke="currentColor" strokeWidth="1.6" />
          </svg>
          checked by Lean’s kernel
        </span>
      </div>

      <div className={styles.panes} key={example.id}>
        <section className={styles.pane} aria-label="Lean source">
          <header className={styles.paneHead}>
            <span className={styles.lang}>Lean 4</span>
            <span className={styles.path}>{example.file}</span>
          </header>
          <pre className={styles.code}>
            <code>
              {example.source.split('\n').map((line, i) => (
                // biome-ignore lint/suspicious/noArrayIndexKey: fixed text
                <span key={i} className={styles.codeLine}>
                  <span className={styles.gutter} aria-hidden="true">
                    {i + 1}
                  </span>
                  <span>{highlight(line)}</span>
                </span>
              ))}
            </code>
          </pre>
          <p className={styles.caption}>{example.note}</p>
        </section>

        <section className={styles.pane} data-kind="terminal" aria-label="Terminal output">
          <header className={styles.paneHead}>
            <span className={styles.lang}>Terminal</span>
            <span className={styles.path}>{example.cwd}</span>
          </header>
          <pre className={styles.term}>
            <code>
              <span className={styles.termLine} style={{ animationDelay: '0ms' }}>
                <span className={styles.prompt}>$ </span>
                <span className={styles.command}>{example.command}</span>
              </span>
              {example.lines.map((line, i) => (
                <TermLine
                  // biome-ignore lint/suspicious/noArrayIndexKey: fixed text
                  key={i}
                  line={line}
                  delay={120 + i * 55}
                />
              ))}
            </code>
          </pre>
          <p className={styles.caption}>{example.caption}</p>
        </section>
      </div>
    </div>
  )
}

function TermLine({ line, delay }: { line: Line; delay: number }) {
  const style = { animationDelay: `${delay}ms` }
  if (line === 'elide')
    return (
      <span className={styles.termLine} data-tone="elide" style={style} aria-hidden="true">
        {'  ⋮'}
      </span>
    )
  return (
    <span className={styles.termLine} data-tone={line.tone ?? 'plain'} style={style}>
      {line.parts.map((part, i) =>
        typeof part === 'string' ? (
          part
        ) : (
          // biome-ignore lint/suspicious/noArrayIndexKey: fixed text
          <span key={i} data-tone={part[1]}>
            {part[0]}
          </span>
        ),
      )}
    </span>
  )
}

// The same vocabulary as `docs/shiki/lean-tarn.ts`, for these two samples.
const token =
  /(--.*$)|("(?:[^"\\]|\\.)*")|(@\[[^\]]*\])|\b(import|open|def|let|mut|for|in|do|return|if|then|else)\b|\b(tarn_do|unchecked)\b|(require!|revert!|checked!)|\b(U256|I256|I128|View|May|Nat|Bool|Bytes32|Address)\b|(←|:=|!=|\*|\/|\+)|\b(\d+)\b/g

const kinds = [
  'comment',
  'string',
  'attribute',
  'keyword',
  'block',
  'macro',
  'type',
  'operator',
  'number',
] as const

function highlight(line: string): ReactNode[] {
  const out: ReactNode[] = []
  let last = 0
  for (const match of line.matchAll(token)) {
    const index = match.index
    if (index > last) out.push(line.slice(last, index))
    const kind = kinds[match.slice(1).findIndex((group) => group !== undefined)]
    out.push(
      <span key={index} data-token={kind}>
        {match[0]}
      </span>,
    )
    last = index + match[0].length
  }
  if (last < line.length) out.push(line.slice(last))
  return out
}
