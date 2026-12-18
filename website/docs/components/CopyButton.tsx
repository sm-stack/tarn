'use client'

import { useEffect, useRef, useState } from 'react'

export function CopyButton({ label, value }: { label: string; value: string }) {
  const [status, setStatus] = useState('')
  const timer = useRef<ReturnType<typeof setTimeout>>(undefined)
  useEffect(() => () => clearTimeout(timer.current), [])

  async function copy() {
    try {
      await navigator.clipboard.writeText(value)
      setStatus('Copied')
    } catch {
      setStatus('Copy failed')
    }
    clearTimeout(timer.current)
    timer.current = setTimeout(() => setStatus(''), 1800)
  }

  return (
    <button type="button" data-tarn-copy onClick={copy} title={label} aria-label={label}>
      <svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" aria-hidden>
        <path d="M5.5 5.5h8v9h-8zM10.5 3.5v-2h-8v9h1" strokeWidth="1.3" />
      </svg>
      <span role="status">{status}</span>
    </button>
  )
}
