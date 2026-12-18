import { CopyButton } from './CopyButton'
import { outside, pinnedAt, pinnedFiles, verifyCommand } from './data/tcb'
import styles from './TcbCard.module.css'

const coreLines = pinnedFiles.filter((f) => f.layer === 'core').reduce((sum, f) => sum + f.lines, 0)

export function TcbCard() {
  return (
    <section className={styles.root} data-tarn aria-label="Trusted computing base">
      <p>
        Four files define the Core Semantic TCB ({coreLines.toLocaleString('en-US')} lines). The
        fifth, <code>Check.lean</code>, contains the checker proved sound against those definitions.{' '}
        <code>tarn audit</code> pins all five by SHA-256.
      </p>
      <table aria-label={`File digests at commit ${pinnedAt}`}>
        <thead>
          <tr>
            <th scope="col">File</th>
            <th scope="col">Lines</th>
            <th scope="col">Role</th>
            <th scope="col">
              SHA-256 <span>at {pinnedAt}</span>
            </th>
          </tr>
        </thead>
        <tbody>
          {pinnedFiles.map((f) => (
            <tr key={f.file} data-layer={f.layer}>
              <th scope="row">{f.file}</th>
              <td>{f.lines.toLocaleString('en-US')}</td>
              <td>{f.role}</td>
              <td>
                <div className={styles.digest}>
                  <code>
                    {f.sha256.slice(0, 32)}
                    <wbr />
                    {f.sha256.slice(32)}
                  </code>
                  <CopyButton value={f.sha256} label={`Copy SHA-256 of ${f.file}`} />
                </div>
              </td>
            </tr>
          ))}
        </tbody>
      </table>

      <p>
        Run this in a reviewed checkout at <code>{pinnedAt}</code> and compare the output with the
        five digests in the audit report.
      </p>
      <div className={styles.command}>
        <code>{verifyCommand}</code>
        <CopyButton value={verifyCommand} label="Copy command" />
      </div>
      <details className={styles.outside}>
        <summary>Outside the trust boundary</summary>
        <p>
          A bug in these components can prevent a proof from succeeding. It cannot make an incorrect
          runtime pass.
        </p>
        <dl>
          {outside.map((o) => (
            <div key={o.name}>
              <dt>
                {o.name} <code>{o.where}</code>
              </dt>
              <dd>{o.why}</dd>
            </div>
          ))}
        </dl>
      </details>
    </section>
  )
}
