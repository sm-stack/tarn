# Historical Ziren sources

The [current benchmark](../../benchmarks/ziren/README.md) owns the maintained
verifier. The earlier experiments used different programs. Their original
paths below are relative to revision `224c67e17712a8698eeef15d2fd486d2e7660aa4`.
Use a checkout with that history. To read an individual source, run
`git show 224c67e:docs/design/ziren-monolith/src/Main.lean` from the root,
substituting the path you need.

For archived replay commands, extract that tree into a separate directory
and follow the corresponding report there. The old harnesses also need
the external proof inputs described in those reports.

```sh
mkdir -p .context/tmp
snapshot=$(mktemp -d "$PWD/.context/tmp/ziren-history.XXXXXX")
git archive 224c67e | tar -x -C "$snapshot"
cd "$snapshot"
```

## Compact modules

The [modular verifier report](ziren-compact-verifier.md) names files under
`docs/design/ziren-compact/`. It includes one source per helper, the module
hash list, upstream patch, replay, profiling and comparison scripts.

```sh
git ls-tree --name-only 224c67e:docs/design/ziren-compact
git show 224c67e:docs/design/ziren-compact/Binding.lean
```

## Monolith

The [monolithic verifier report](ziren-monolith.md) refers to
`docs/design/ziren-monolith/`, including the `src/` modules, parity checks,
transport wrapper and measurement scripts. The comparison data remains
available directly in this checkout.

[Initial run](../../benchmarks/ziren/baselines/osaka.json) ·
[c-6](../../benchmarks/ziren/baselines/osaka-c6.json) ·
[c-7](../../benchmarks/ziren/baselines/osaka-c7.json) ·
[z-2](../../benchmarks/ziren/baselines/osaka-z2.json) ·
[c-8](../../benchmarks/ziren/baselines/osaka-c8.json)

## WHIR workload

For the [two-helper experiment](../design/auto-partitioning.md#whir-helper-workload),
run these commands in the extracted tree. The script reads `Powers.lean`
and `Folds.lean` from the compact modules.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make build lean
sh docs/design/whir-partition.sh
```
