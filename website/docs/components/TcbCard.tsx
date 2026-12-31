import { coreFiles, outside, pinnedFiles, pinCount, tiers } from './data/tcb'
import styles from './TcbCard.module.css'

export function TcbCard() {
  return (
    <section className={styles.root} data-tarn aria-label="Trusted computing base">
      <p>
        {tiers} Use <code>tarn audit --claim</code> to identify the definitions your
        statement uses, including ABI helpers, frontend instances and your contract.
        The table lists Tier 1.
      </p>
      <table aria-label="Core semantic TCB files">
        <thead>
          <tr>
            <th scope="col">File</th>
            <th scope="col">Role</th>
          </tr>
        </thead>
        <tbody>
          {coreFiles.map((f) => (
            <tr key={f.file} data-layer={f.layer}>
              <th scope="row">{f.file}</th>
              <td>{f.role}</td>
            </tr>
          ))}
        </tbody>
      </table>

      <details className={styles.outside}>
        <summary>
          The {pinnedFiles.length} base SHA-256 integrity pins
        </summary>
        <p>
          Full audit verifies {pinCount} files including the {pinnedFiles.length} shared pins
          below: 13 Tier 1 core semantics files (1,863 lines), 12 Tier 2 optional spec and
          library files (908 lines), 2 proved integrity files (1,050 lines), and 78 hash-only
          frontend and proof-production files. Lean checks the compiler proof under{' '}
          <code>[propext, Quot.sound]</code>.
        </p>
        <table aria-label="Shared SHA-256 pinned files">
          <thead>
            <tr>
              <th scope="col">File</th>
              <th scope="col">Role</th>
            </tr>
          </thead>
          <tbody>
            {pinnedFiles.map((f) => (
              <tr key={f.file} data-layer={f.layer}>
                <th scope="row">{f.file}</th>
                <td>{f.role}</td>
              </tr>
            ))}
          </tbody>
        </table>
      </details>

      <details className={styles.outside}>
        <summary>Outside the trust boundary</summary>
        <p>
          A bug in any of these components can reject a build. It cannot certify wrong bytecode.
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
