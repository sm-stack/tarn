import { coreFiles, outside, pinnedFiles, statefulPins } from './data/tcb'
import styles from './TcbCard.module.css'

export function TcbCard() {
  return (
    <section className={styles.root} data-tarn aria-label="Trusted computing base">
      <p>
        Zero compiler, optimizer, or checker code sits in the TCB. At Level 1, five core semantic
        files (1,160 lines) define EVM execution and pure primitives, alongside 148-line{' '}
        <code>SolidityABI.lean</code> for canonical calls and optional 58-line{' '}
        <code>DynamicReturnDef.lean</code>. Prove a specification with <code>tarn_spec</code> (Level 2) to drop the
        frontend library and <code>Main.lean</code>, or compose with EthLib (Level 3) to drop{' '}
        <code>Machine.lean</code> too.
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
          For supply-chain tamper detection, <code>tarn audit</code> pins {pinnedFiles.length} files
          under <code>formal/Tarn/</code> and enforces exact axioms{' '}
          <code>[propext, Quot.sound]</code>. This list includes <code>Check.lean</code> and{' '}
          <code>IR.lean</code> for build integrity even though <code>Check.lean</code> sits outside
          the semantic TCB, plus the 20 Surface and ABI library files audited once per Tarn release. The full inventory covers {statefulPins} files. A claim report adds imported transaction
          modules to the reading list when the statement reaches their definitions.
        </p>
        <table aria-label="All SHA-256 pinned files">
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
