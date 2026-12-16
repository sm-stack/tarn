#!/bin/sh
set -eu
cd "$(dirname "$0")"
pin=$(cat ethlib.pin)
[ "${#pin}" = 40 ] || exit 1
case "$pin" in *[!0-9a-f]*) exit 1;; esac
repo=.upstream
url=https://github.com/ethereum/EthLib
if [ ! -d "$repo/.git" ]; then
  git init -q "$repo"
  git -C "$repo" remote add origin "$url"
fi
cd "$repo"
test "$(git remote get-url origin)" = "$url"
if git rev-parse --verify HEAD >/dev/null 2>&1; then
  git diff --quiet HEAD -- || { echo 'Modified upstream files' >&2; exit 1; }
fi
git sparse-checkout set --no-cone --stdin <<'PATHS'
/lean-toolchain
/ARCHITECTURE.md
/LICENSE
/EthLib/Base/
/EthLib/Cryptography/
/EthLib/Serialization/
/EthLib/Execution/Evm/
/EthLib/Execution/State/
/EthLib/Execution/Trie/
/EthLib/Execution/Fees/
/EthLib/Execution/ErrorFormat.lean
/EthLib/Execution/ErrorFormat/
!**/Proofs/
!**/Exports/
!**/Tests/
PATHS
if ! git cat-file -e "$pin^{commit}" 2>/dev/null; then
  git fetch --depth=1 --filter=blob:none --no-tags origin "$pin"
fi
git checkout -q --detach "$pin"
test "$(git rev-parse HEAD)" = "$pin"
cmp lean-toolchain ../lean-toolchain
echo "EthLib $pin"
