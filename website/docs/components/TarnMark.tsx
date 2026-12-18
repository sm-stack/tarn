// The Tarn mark, inline: a peak above the waterline and its reflection
// below, cut into ripples. The static files in `public/` carry fixed
// colors for each scheme. This one takes its fills from CSS, so it
// follows the theme toggle.

import styles from './TarnMark.module.css'

export function TarnMark(props: { className?: string; title?: string }) {
  const { className, title } = props
  return (
    <svg
      className={`${styles.mark} ${className ?? ''}`}
      viewBox="0 0 32 32"
      role={title ? 'img' : undefined}
      aria-label={title}
      aria-hidden={title ? undefined : true}
    >
      <path className={styles.lit} d="M16 2 4.39 14.5H16Z" />
      <path className={styles.shade} d="M16 2l11.61 12.5H16Z" />
      <path className={styles.ripple1} d="M4.39 17.5h23.22l-2.79 3H7.18Z" />
      <path className={styles.ripple2} d="M9.04 22.5h13.92l-2.32 2.5h-9.28Z" />
      <path className={styles.ripple3} d="M13.21 27h5.58L16 30Z" />
    </svg>
  )
}
