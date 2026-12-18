#!/usr/bin/env bash
# Usage after make lean: tools/std-do-diff.sh [output-directory]
# A nonzero exit signals compilation or coverage failure. Inspect source.tsv
# for semantic differences and unsupported sites even after a successful run.
# Prod and MProd select backward.do.legacy false and true respectively.
# In stores, c and u mark checked and unchecked writes at line:column.
# Keep module names from different projects isolated.
set -euo pipefail
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cd "$(git rev-parse --show-toplevel)"
lean="$(cd formal && lean --print-prefix)/bin/lean"
out="${1:-.context/tmp/std-do-diff}"
mkdir -p "$out"
out=$(cd "$out" && pwd)
lib="$out/lib"
mkdir -p "$lib"
export LEAN_PATH="$lib:$PWD/formal/.lake/build/lib/lean"
printf 'file\tline\tcolumn\tdecl\tfrontend\tmode\tstatus\tmilliHB\tns\tnormDeps\teqDeps\tindicesChanged\tstores\tdetail\n' > "$out/sites.tsv"
: > "$out/errors"
: > "$out/seen"
run_file() {
  local file="$1" root="$2" dest="$3" dep rel log
  grep -Fqx "$file" "$out/seen" && return 0
  echo "$file" >> "$out/seen"
  while read -r dep; do
    case "$dep" in Tarn|Tarn.*|Test.*) continue ;; esac
    rel="${dep//.//}.lean"
    if [ -f "$root/$rel" ] && [ ! -L "$root/$rel" ]; then
      run_file "$root/$rel" "$root" "$dest"
    fi
  done < <(awk '$1 == "import" {print $2}' "$file")
  rel=${file#"$root"/}
  log="$out/${file//\//_}.log"
  mkdir -p "$dest/$(dirname "$rel")"
  echo "$file"
  local src="$file"
  # Two standalone CLI fixtures rely on an implicit import of the frontend.
  # Keep their original line and column numbers for the site ledger.
  if [[ "$file" == tests/fixtures/precompiles/*/src/Main.lean ]]; then
    root="$out/imports"
    mkdir -p "$root"
    src="$root/Main.lean"
    sed '1s/^/import Tarn.Prelude /' "$file" > "$src"
  fi
  if ! LEAN_PATH="$dest:$LEAN_PATH" "$lean" -R "$root" -o "$dest/${rel%.lean}.olean" \
    -Dweak.tarn.stdDoDiff=true -DElab.async=false -DmaxHeartbeats=64000000 -DmaxRecDepth=16384 \
    "$src" > "$log" 2>&1; then
    echo "$file" >> "$out/errors"
  fi
  sed -n $'s/^STD_DO\t//p' "$log" | awk -v file="$file" 'BEGIN{FS=OFS="\t"} {$1=file; print}' >> "$out/sites.tsv"
}
# Modules imported by the test fixtures, in dependency order.
for file in tests/fixtures/legacy/*/formal/*/*.lean tests/control/formal/Control/Rounds.lean; do
  run_file "$file" "${file%/*/*}" "$lib"
done
for file in examples/highlevel/{,*/}src/Main.lean; do
  run_file "$file" examples/highlevel "$lib"
done
run_file examples/swar/src/BabyScalar.lean examples/swar/src "$lib"
run_file tests/fixtures/ArraySpec.lean tests/fixtures "$lib"
run_file benchmarks/nitro-p384/Field384.lean benchmarks/nitro-p384 "$lib"
run_file benchmarks/lean-sphincs-160/src/Main.lean benchmarks/lean-sphincs-160/src "$lib/s160"
while IFS= read -r file; do
  case "$file" in
    formal/Test/*) root=formal ;;
    *) root=$(dirname "$file") ;;
  esac
  run_file "$file" "$root" "$lib/${root//\//_}"
done < <(git grep -lw -e tarn_do -e kernel_do -- '*.lean' | grep -v '^formal/Tarn/')
if [ -s "$out/errors" ]; then
  echo "Lean failures (see $out)" >&2
  cat "$out/errors" >&2
  exit 1
fi

# The frontend also sees generated kernel_do terms inside other macros.
# Cross-check the ledger against literal source sites and require both runs.
# A legacy diagnostic is expected only for the negative #guard_msgs fixtures.
git grep -nw -e tarn_do -e kernel_do -- '*.lean' |
  grep -vE '^formal/Tarn/|error:' |
  awk -F: 'BEGIN {OFS="\t"} {print $1, $2, ($0 ~ /tarn_do/ ? "view" : "kernel")}' > "$out/expected.tsv"
awk -F'\t' '
  function fail(msg) { print msg > "/dev/stderr"; failed=1 }
  NR==FNR {
    key=$1 ":" $2 ":" $3
    if (key in expected) fail("multiple source sites on " key)
    expected[key]=1
    next
  }
  FNR==1 { print; next }
  {
    key=$1 ":" $2 ":" $5
    if (!(key in expected)) next
    if (++seen[key,$6] > 1) fail("duplicate " key " " $6)
    if ($7=="legacy" && $1!="formal/Test/ForwardTest.lean") fail("unexpected rejection at " key)
    print
  }
  END {
    for (key in expected)
      if (seen[key,"-"] ? (seen[key,"Prod"] || seen[key,"MProd"]) : \
          (!seen[key,"Prod"] || !seen[key,"MProd"])) fail("incomplete replay at " key)
    exit failed
  }
' "$out/expected.tsv" "$out/sites.tsv" > "$out/source.tsv"
echo "Differential results in $out/source.tsv (including unsupported sites)"
awk -F'\t' 'NR>1 { counts[$5 " " $6 " " $7]++ }
    END { for (k in counts) print k, counts[k] }' "$out/source.tsv" | sort

# One source earns a pass only when both independently checked proofs exist.
# IO.getNumHeartbeats counts thousandths of Lean's displayed heartbeat.
awk -F'\t' '
  BEGIN {OFS="\t"; print "area", "frontend", "sites", "negative", "Prod", "MProd", "both", "indicesChanged", "proofRate"}
  NR==FNR {
    # Include benchmarks that were elaborated but have no literal sites.
    if ($1 ~ /^benchmarks\//) {
      split($1, part, "/")
      total[part[1] "/" part[2] OFS "view"]=0
    }
    next
  }
  FNR>1 {
    split($1, part, "/")
    area=part[1] ~ /^(benchmarks|formal|src)$/ ? part[1] "/" part[2] : part[1]
    group=area OFS $5
    id=$1 ":" $2
    if ($6!="MProd") {
      total[group]++
      negative[group]+=($7=="legacy")
      changed[group]+=($12=="true")
    }
    if ($7=="pass") {
      passes[group,$6]++
      if (++proofs[id]==2) both[group]++
    }
  }
  END {for (k in total) {
    valid=total[k]-negative[k]
    rate=valid ? sprintf("%.2f%%", 100*both[k]/valid) : "-"
    print k,total[k],negative[k]+0,passes[k,"Prod"]+0,passes[k,"MProd"]+0,both[k]+0,changed[k]+0,rate
  }}
' "$out/seen" "$out/source.tsv" > "$out/scores.tsv"
awk -F'\t' '
  BEGIN {OFS="\t"; print "benchmark","mode","samples","maxHB","totalHB","maxMs","totalMs"}
  $1 ~ /^benchmarks\// && $10!="-" {
    split($1, part, "/")
    k=part[2] OFS $6
    n[k]++
    hb[k]+=$8
    ns[k]+=$9
    if ($8>maxHB[k]) maxHB[k]=$8
    if ($9>maxNs[k]) maxNs[k]=$9
  }
  END {for (k in n)
    printf "%s\t%d\t%.3f\t%.3f\t%.3f\t%.3f\n", k,n[k],maxHB[k]/1000,hb[k]/1000,maxNs[k]/1e6,ns[k]/1e6}
' "$out/source.tsv" > "$out/costs.tsv"
