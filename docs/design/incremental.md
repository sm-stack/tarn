# Incremental development

Run `tarn test` during edits and `tarn build` before deploying. A current proved
export takes precedence. Otherwise the test loop reuses a matching test stamp
or does a full search and marks the Forge export UNPROVED. Manifest cases alone
need no Solidity files. Only a proved export can pass the deployment check.
Use `tarn test --verified` to require proof, or `--fast` for a first layout whose
gas and size can differ. A test stamp never authorizes deployment.

Optimizer data lives in `.tarn/cache` under an executable digest. A whole-code
entry records all optimizer inputs, ordered output changes, streams and status.
Only successes and layout refusals can be replayed. File replacement is atomic.
The collector runs under an exclusive lock, retains the current and previous
epochs and trims the current epoch from 512 to 384 MiB when needed.
`TARN_CACHE_MAX_MB` changes the threshold. Run `tarn doctor` to see usage.

Use `--no-cache` to bypass the store. Deleting `.tarn/` is safe. Discard it and
`src/.lake/` before using an untrusted tree. An audit bypasses the optimizer
store. Proof results are never stored there.

The stretch store uses sorted ranks for live values, lowered witnesses, call
targets and input sites. It preserves the lexical order of stack and memory
ties. A hit restores the emitted chunks, work charge and options observed by
the arm search. Limited trials and diagnostics containing raw missing value
numbers bypass persistence. Segment indexes and blobs have independent
checksums. Set `TARN_CACHE_VERIFY=1` to recompute hits and compare results.
`TARN_TIME=1` bypasses whole-code replay and includes stretch counters.
