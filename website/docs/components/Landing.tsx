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
            Easy to prove. Over 2× cheaper than Solidity. Cheaper than Yul and hand-written asm.
          </p>
          <p className={styles.abstract}>
            An optimizing Lean 4 to EVM compiler. Write imperative <code>tarn_do</code>, get
            profile-guided bytecode and a kernel-checked theorem proving exact equivalence for every
            call.
          </p>
          <nav aria-label="Getting started" className={styles.links}>
            <Link to="/getting-started/overview">
              Read the docs <span aria-hidden>→</span>
            </Link>
            <Link to="/benchmarks/overview">Benchmarks</Link>
            <Link to="/getting-started/quickstart">Quickstart</Link>
          </nav>
        </div>
        <div className={styles.listing}>
          <Listing title={starter.file} kind="Lean 4" value={starter.source} />
          <Listing title="Verified.bytecode" kind="Theorem" value={proposition} />
        </div>
      </div>
      <div className={styles.landscape} aria-hidden="true">
        <div className={styles.ridge} />
        <div className={styles.reflection} />
        <svg viewBox="0 0 1440 220" preserveAspectRatio="none" fill="none">
          <path d="M0 154.5H1440" stroke="currentColor" opacity=".48" />
          <path d="M0 182.5H1440" stroke="currentColor" strokeDasharray="2 6" opacity=".24" />
          <path d="M0 202.5H1440" stroke="currentColor" strokeDasharray="1 8" opacity=".16" />
          {[
            [200, 74],
            [384, 118],
            [979, 48],
            [1124, 76],
          ].map(([x, y]) => (
            <g transform={`translate(${x} ${y})`} key={x}>
              <path d="M0 -18V0" stroke="currentColor" />
              <path d="M-4 -18H4" stroke="currentColor" />
              <path d="M-2.5 -2.5H2.5V2.5H-2.5Z" fill="currentColor" />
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
