'use client'

// The pinned trust boundary beside what sits outside it. The left column
// lists the five files whose SHA-256 `tarn audit` prints; the right
// column lists the parts that need no trust. The command at the foot
// reproduces the digests from a checkout, so a reader can compare them
// with an audit certificate instead of taking this page's word.

import { useEffect, useRef, useState } from 'react'
import { outside, pinnedAt, pinnedFiles, verifyCommand } from './data/tcb'
import styles from './TcbCard.module.css'

const coreLines = pinnedFiles
  .filter((f) => f.layer === 'core')
  .reduce((sum, f) => sum + f.lines, 0)

export function TcbCard() {
  return (
    <section className={styles.root} data-tarn aria-label="Trusted computing base">
      <div className={styles.columns}>
        <div className={styles.pinned}>
          <header className={styles.head}>
            <span className={styles.kicker} data-kind="pinned">
              Pinned trust boundary
            </span>
            <h3 className={styles.title}>Five files, pinned by SHA-256</h3>
            <p className={styles.lede}>
              The Core Semantic TCB is four files and {coreLines.toLocaleString('en-US')} lines.{' '}
              <code>Check.lean</code> is the checker, proved sound against them.
            </p>
          </header>
          <ul className={styles.files}>
            {pinnedFiles.map((f) => (
              <li key={f.file} className={styles.file} data-layer={f.layer}>
                <span className={styles.fileName}>{f.file}</span>
                <span className={styles.fileRole}>{f.role}</span>
                <span className={styles.fileLines}>{f.lines.toLocaleString('en-US')} lines</span>
                <Copy
                  className={styles.hash}
                  value={f.sha256}
                  label={`Copy SHA-256 of ${f.file}`}
                >
                  <span className={styles.hashText}>
                    {f.sha256.slice(0, 12)}…{f.sha256.slice(-8)}
                  </span>
                </Copy>
              </li>
            ))}
          </ul>
        </div>

        <div className={styles.outside}>
          <header className={styles.head}>
            <span className={styles.kicker} data-kind="untrusted">
              Untrusted
            </span>
            <h3 className={styles.title}>Outside the boundary</h3>
            <p className={styles.lede}>
              A bug in any of these can stop a proof from succeeding. It cannot make a wrong
              runtime pass.
            </p>
          </header>
          <ul className={styles.others}>
            {outside.map((o) => (
              <li key={o.name}>
                <span className={styles.otherName}>
                  {o.name}
                  <code>{o.where}</code>
                </span>
                <span className={styles.otherWhy}>{o.why}</span>
              </li>
            ))}
          </ul>
        </div>
      </div>

      <footer className={styles.verify}>
        <div className={styles.verifyText}>
          <strong>Check the digests yourself.</strong> Run this in a reviewed checkout and compare
          the output with the five lines <code>tarn audit</code> prints. The values above are from
          commit <code>{pinnedAt}</code>.
        </div>
        <Copy className={styles.command} value={verifyCommand} label="Copy command">
          <span className={styles.prompt} aria-hidden="true">
            $
          </span>
          <code>{verifyCommand}</code>
        </Copy>
      </footer>
    </section>
  )
}

function Copy(props: {
  value: string
  label: string
  className?: string
  children: React.ReactNode
}) {
  const { value, label, className, children } = props
  const [copied, setCopied] = useState(false)
  const timer = useRef<ReturnType<typeof setTimeout> | undefined>(undefined)

  useEffect(() => () => clearTimeout(timer.current), [])

  async function copy() {
    try {
      await navigator.clipboard.writeText(value)
      setCopied(true)
      clearTimeout(timer.current)
      timer.current = setTimeout(() => setCopied(false), 1600)
    } catch {
      // Clipboard access can be refused. The text stays selectable.
    }
  }

  return (
    <button
      type="button"
      className={`${styles.copy} ${className ?? ''}`}
      onClick={copy}
      aria-label={label}
      title={label}
      data-copied={copied}
    >
      {children}
      <span className={styles.copyState} aria-live="polite">
        {copied ? 'Copied' : 'Copy'}
      </span>
    </button>
  )
}
