# M2 plan ledger

Read existing generated `.tarn/out/*.plan` files, counting the first field of
each line. Include the two Ziren satellites and the Airbender satellite.
Count operations once in each main lowered `.ir`, including function bodies.
For `static`, field four is the decimal address. Counts describe artifacts,
not execution frequency or proof results. The cached builds may predate this
branch. In particular the ML-DSA output carries an unverified marker.

| Benchmark | FN / CALL | LOOP / LEAVES | ONCE / SKIP | WAYS / CASE | hash / slice / prefix / keccak | load / store / rom | STATICCALL |
|---|---:|---:|---:|---:|---:|---:|---|
| airbender | 48/73 | 65/0 | 0/0 | 0/0 | 5/1/5/17 | 502/121/3 |  |
| broadcaster | 3/18 | 3/3 | 0/0 | 0/0 | 2/5/0/0 | 0/0/0 |  |
| curve-stableswap | 2/3 | 5/2 | 6/6 | 0/0 | 0/0/0/0 | 0/0/0 |  |
| falcon512 | 0/0 | 9/2 | 0/0 | 0/0 | 1/1/0/0 | 35/35/9 |  |
| lean-sphincs-160 | 5/7 | 0/0 | 0/0 | 40/640 | 5017/0/0/0 | 0/0/0 |  |
| lean-xmss-160 | 2/2 | 0/0 | 0/0 | 80/320 | 514/0/0/0 | 0/0/0 |  |
| mldsa | 0/0 | 18/2 | 0/0 | 0/0 | 0/0/0/0 | 34/52/8 |  |
| nitro-p384/hinted | 13/26 | 3/0 | 2/2 | 0/0 | 0/0/0/0 | 8/17/0 | 5 (3) |
| nitro-p384/jacobian | 15/47 | 2/0 | 0/0 | 0/0 | 0/0/0/0 | 4/25/0 | 5 (3) |
| ziren | 91/568 | 106/1 | 0/0 | 0/0 | 36/11/0/8 | 193/113/40 |  |
| zklighter | 0/0 | 0/0 | 0/0 | 0/0 | 0/0/0/0 | 0/249/0 | 2 (18), 5 (8), 12 (20), 15 (2) |

Plan totals by line kind

BODY 211, CALL 744, CASE 960, DONE 8, ELSE 401, END 11, FORK 401, HEAD 211, JOIN 521, LEAVE 10, LEAVES 10, LOOP 211, ONCE 8, OUT 10, REGIONS 9, REQUIRE 199, RET 179, REVERT 199, SEG 1734, SKIP 8, SLOTS 16, THEN 401, WAYS 120.

No saved plan for lean-sphincs-144. Source inspection only, never run.
`path` and `endpoint` use foldRange, `forest` and `wots` mapRange (16 and 36),
and `digest` takes packed parts including high18. The needed rules include
loop, branch, packed hashes and wide buffers. No plan counts inferred.

## Translation checklist

| Input line kinds | Target and remaining obligation |
|---|---|
| SEG | Stock spans between Flow steps. Check graph IDs and fuel. |
| REQUIRE, REVERT | Flow.require and Flow.revert with the original payload. |
| FORK, THEN, ELSE, JOIN | Flow.branch or choose, Exit.branch and goto for shared continuations. Bind live results with alias. |
| WAYS, CASE | Lower finite choices to checked binary branches with one shared join. Preserve the default arm. |
| LOOP, HEAD, BODY | Flow.loop and next. Prove the affine pointer bound and loop head tags, including lazy modulus. |
| LEAVES, LEAVE, OUT | Early loop exit and its live outputs. Preserve the break test and the common continuation. |
| ONCE, SKIP, SLOTS, DONE | Special first turn and zero turns. Check slot assignments with alias and next. Compare an unrolled candidate. |
| FN, CALL, RET | Exit.call and back for local regions. Satellite entry and pinned code assumptions need separate bundle support. |
| REGIONS | Memory layout boundary. Carry fixed region tags, disjointness and initialization through blocks and Grow. |
| END | Flow.finish or buffer followed by Exit.stop. |

## Operations inside spans

- U, W, WV, WL, read, value, size and word arithmetic use the stock graph
  and upper check. B, N, O, D, E, Q, S, T, Z, stop and wcall are graph
  structure, tests, projections and calls covered by the control rows.
- hash takes cuts of words. Use packed hash or Flow.built and Out.hash.
  slice, hashprefix and keccak need checked calldata or memory ranges.
- base, reserve, mstore, mload, after and forward need fixed regions and
  bounds on each access. rom needs checked constant tables (Read.data),
  including packed strides and table indices inside turns.
- static needs closed calls with checked output width and failure handling.
  Addresses observed include SHA-256 (2), modexp (5), BLS G1 MSM (12)
  and BLS pairing (15). A first-word primitive alone cannot cover all outputs.
