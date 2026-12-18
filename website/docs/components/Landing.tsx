import type { ReactNode } from 'react'
import { createHighlighterCore } from 'shiki/core'
import { createJavaScriptRegexEngine } from 'shiki/engine/javascript'
import { Link } from 'vocs'
import { leanTarn } from '../shiki/lean-tarn'
import { tarnDark, tarnLight } from '../shiki/themes'
import { CopyButton } from './CopyButton'
import { proposition, transcripts } from './example'
import styles from './Landing.module.css'

export function LandingPage({ children }: { children: ReactNode }) {
  return (
    <div className={styles.page} data-tarn>
      {children}
    </div>
  )
}

export function Masthead() {
  const starter = transcripts[0]!
  return (
    <header className={styles.masthead}>
      <div className={styles.spread}>
        <div className={styles.intro}>
          <h1>Tarn</h1>
          <p className={styles.lead}>
            A formally verified optimizing compiler from Lean 4 to EVM bytecode.
          </p>
          <p className={styles.abstract}>
            Each build pairs the runtime with a Lean theorem proving that those exact bytes
            implement your function for every modeled call.
          </p>
          <nav aria-label="Getting started" className={styles.links}>
            <Link to="/getting-started/overview">
              Read the docs <span aria-hidden>→</span>
            </Link>
            <Link to="/getting-started/quickstart">Quickstart</Link>
          </nav>
        </div>
        <div className={styles.listing}>
          <Listing title={starter.file} kind="Lean 4" value={starter.source} />
          <Listing title="Verified.bytecode" kind="Theorem" value={proposition} />
        </div>
      </div>
      <div className={styles.landscape} aria-hidden="true">
        <svg viewBox="0 0 1440 205" preserveAspectRatio="none" fill="none">
          <path d="M0 102.5H1440" stroke="currentColor" strokeDasharray="2 4" opacity=".55" />
          {[
            [200, 46],
            [384, 102],
            [979, 21],
            [1124, 47],
          ].map(([x, y]) => (
            <g transform={`translate(${x} ${y})`} key={x}>
              <path d="M0 -18V0" stroke="currentColor" />
              <path d="M-4 -18H4" stroke="currentColor" />
              <path d="M-3 -3H3V3H-3Z" fill="currentColor" />
            </g>
          ))}
        </svg>
      </div>
    </header>
  )
}

// Render both listings at build time with the same grammar as the manual.
const highlighter = createHighlighterCore({
  themes: [tarnDark, tarnLight],
  langs: [leanTarn],
  engine: createJavaScriptRegexEngine(),
})

async function Listing({ title, kind, value }: { title: string; kind: string; value: string }) {
  const { tokens } = (await highlighter).codeToTokens(value, {
    lang: 'lean',
    themes: { light: 'tarn-light', dark: 'tarn-dark' },
    defaultColor: 'light-dark()',
  })
  return (
    <figure>
      <figcaption>
        <span className={styles.file}>{title}</span>
        <span className={styles.kind}>{kind}</span>
        <CopyButton label={`Copy ${title}`} value={value} />
      </figcaption>
      <pre>
        <code>
          {tokens.map((line, i) => (
            <span className={styles.line} key={i}>
              {line.map((token) => (
                <span key={token.offset} style={{ color: token.htmlStyle?.color }}>
                  {token.content}
                </span>
              ))}
              {'\n'}
            </span>
          ))}
        </code>
      </pre>
    </figure>
  )
}

export function Chapter(props: { title: string; href: string; link: string; children: ReactNode }) {
  return (
    <section className={styles.chapter}>
      <header>
        <h2 data-tarn-title>{props.title}</h2>
        <Link to={props.href}>{props.link}</Link>
      </header>
      {props.children}
    </section>
  )
}

export function Steps({ children }: { children: ReactNode }) {
  return <ol className={styles.steps}>{children}</ol>
}

export function Step(props: { title: string; note: string; children: ReactNode }) {
  const { title, note, children } = props
  return (
    <li>
      <div>
        <h3>{title}</h3>
        <p>{note.split('`').map((part, i) => (i % 2 ? <code key={i}>{part}</code> : part))}</p>
      </div>
      {children}
    </li>
  )
}

export function Transcripts() {
  return transcripts.map((example) => (
    <details className={styles.transcript} key={example.id}>
      <summary>
        <code>{example.command}</code> <span>{example.cwd}</span>
      </summary>
      <p>{example.note}</p>
      {example.id !== 'starter' && (
        <pre>
          <code>{example.source}</code>
        </pre>
      )}
      <pre>
        <code>{example.output}</code>
      </pre>
      <p>{example.caption}</p>
    </details>
  ))
}
