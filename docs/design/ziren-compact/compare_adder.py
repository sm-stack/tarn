"""Compare both complete entries on the same ABI calls on local Osaka."""

import hashlib
import json
import sys
import urllib.request
from pathlib import Path

from reference import P, kh
from transport import decode, encode_zero_runs

if not __debug__:
    raise ValueError("comparison requires assertions")
proof, T = map(Path, sys.argv[1:])


def word(x):
    return x.to_bytes(32, "big")


URL = "http://127.0.0.1:18947"
CAP = 16777216


def rpc(method, *params):
    req = urllib.request.Request(
        URL,
        json.dumps(
            {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
        ).encode(),
        {"Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=180) as r:
        reply = json.load(r)
    if "error" in reply:
        raise RuntimeError(reply["error"])
    return reply["result"]


def call(address, data, gas=CAP):
    try:
        v = rpc(
            "eth_call",
            {"to": address, "data": "0x" + data.hex(), "gas": hex(gas)},
            "latest",
        )
    except RuntimeError as ex:
        error = ex.args[0]
        if error["code"] == 3 and "revert" in error["message"].lower():
            return None
        raise
    return bytes.fromhex(v[2:])


m = json.loads((proof / "compiled/program.json").read_text())
meta = m["metadata"]
n = meta["field_count"]
h = meta["hash_count"]
raw = (proof / "raw.bin").read_bytes()
output = bytes.fromhex(
    json.loads((proof / "statement.json").read_text())["output_digest"][2:]
)


def abi(packet, digest):
    return (
        kh(b"verify(bytes,bytes32)")[:4]
        + word(64)
        + digest
        + word(len(packet))
        + packet
        + bytes(-len(packet) % 32)
    )


def slots(o):
    if isinstance(o, list):
        for i in o:
            yield from slots(i)
    elif isinstance(o, dict):
        if set(o) == {"f"}:
            yield 38 + 4 * o["f"]
        elif set(o) == {"h"}:
            yield 38 + 4 * n + 32 * o["h"]
        else:
            for v in o.values():
                yield from slots(v)


def change(x, i):
    return x[:i] + bytes([x[i] ^ 1]) + x[i + 1 :]


def cases():
    yield "valid", raw, output
    yield "expected digest", raw, change(output, 0)
    yield "expected last byte", raw, change(output, 31)
    for pos in [0, 4, 6, 37]:
        yield "header " + str(pos), change(raw, pos), output
    for i in [0, 1, 5, 7, 8, 31, 32, n // 2, n - 32, n - 1]:
        for value in [P, 2**32 - 1]:
            at = 38 + 4 * i
            yield (
                f"range {i}={value}",
                raw[:at] + value.to_bytes(4, "little") + raw[at + 4 :],
                output,
            )
    s = m["schema"]
    pv = s["proof"]["public_values"]
    b = s["bundle"]
    j = s["proof"]["jagged_shard_proof"]
    g = j["logup_gkr_proof"]
    w = b["whir_proof"]
    p = w["whir_proof"]
    targets = {}

    def add(label, part):
        offsets = sorted(set(slots(part)))
        if offsets:
            for i in [0, len(offsets) // 2, len(offsets) - 1]:
                targets.setdefault(offsets[i], label)

    for k in [
        "application",
        "root",
        "digest",
        "committed",
        "exit",
        "complete",
        "execution",
    ]:
        i = meta["public_binding"][k + "_offset"]
        add(
            k,
            pv[
                i : i
                + {"committed": 32, "digest": 8, "application": 8, "root": 8}.get(k, 1)
            ],
        )
    for k in ["witness", "circuit_output", "logup_evaluations"]:
        add("GKR " + k, g[k])
    for plane, xs in g["circuit_output"].items():
        for i in [0, 65, 66, 127, 128, 255]:
            add(f"fraction {plane} {i}", xs[i])
    for i, r in enumerate(g["round_proofs"]):
        a = r["sumcheck_proof"]
        add(
            f"GKR layer {i}",
            [r["denominator_1"], a["univariate_polys"], a["point_and_eval"]],
        )
    for k in [
        "zerocheck_proof",
        "chip_heights",
        "main_commitment",
        "jagged_original_commitment",
        "preprocessed_original_commitment",
    ]:
        add(k, j[k])
    for i, poly in enumerate(j["zerocheck_proof"]["univariate_polys"]):
        add(f"zerocheck polynomial {i}", poly)
    for i, poly in enumerate(b["reduction"]["rounds"]):
        add(f"reduction round {i}", poly)
    for i, o in enumerate(j["opened_values"]["chips"]):
        for key in ["main", "preprocessed", "quotient"]:
            add(f"AIR {i} {key}", o[key])
        # These duplicate chip metadata slots are absent from KVE2 operands.
        add(
            f"local sum control {i}",
            o["local_cumulative_sum"][-1:]
            if isinstance(o["local_cumulative_sum"], list)
            else o["local_cumulative_sum"]["value"][-1:],
        )
    for k in ["commit", "preceding_commits", "jagged_eval", "reduction"]:
        add(k, b[k])
    for k in ["batch_evaluations", "batch_grinding_witness"]:
        add(k, w[k])
    for k in [
        "round_ood_answers",
        "round_commitments",
        "round_sumcheck_polys",
        "folding_pow",
        "final_pow",
        "final_sumcheck_polys",
        "final_poly",
    ]:
        add(k, p[k])
    for i, group in enumerate(p["round_query_openings"]):
        for k in ["values", "proof"]:
            add(f"WHIR {i} " + k, [l[k] for l in group["leaves"]])
    for pos, label in targets.items():
        bad = change(raw, pos)
        if pos < 38 + 4 * n and int.from_bytes(bad[pos : pos + 4], "little") >= P:
            bad = raw[:pos] + bytes(4) + raw[pos + 4 :]
        yield label + " @" + str(pos), bad, output
    # Change the output and the corresponding byte together. The old root
    # digest must still be rejected even if the direct byte comparison passes.
    pos = next(slots(pv[meta["public_binding"]["committed_offset"]]))
    yield "paired output substitution", change(raw, pos), change(output, 0)


def expected(name):
    return name == "valid" or name.startswith(
        (
            "local sum control ",
            "jagged_original_commitment @",
            "preprocessed_original_commitment @",
        )
    )


def encoded(mode):
    def enc(v):
        return (
            v if mode == "raw" else v[:5] + encode_zero_runs(raw[:5] + v[5:], n, h)[5:]
        )

    for name, packet, digest in cases():
        yield name, enc(packet), digest
    v = enc(raw)
    for k in [0, 1, 5, 37, 38, 39, len(v) // 2, len(v) - 32, len(v) - 1]:
        yield "truncate " + str(k), v[:k], output
    for k in [1, 2, 32]:
        yield "append " + str(k), v + bytes(k), output
    yield "mode", v[:5] + b"\xff" + v[6:], output
    if mode == "zero":
        assert decode(v, n, h) == raw
        for cmd in [0, 32767, 32768, 65535]:
            yield (
                "field run " + str(cmd),
                v[:38] + cmd.to_bytes(2, "big") + v[40:],
                output,
            )


if __name__ == "__main__":
    for mode in ("raw", "zero"):
        reports = [
            json.loads((T / (prefix + mode + ".json")).read_text())
            for prefix in ["", "candidate-"]
        ]
        entries = [rep["entry_address"] for rep in reports]
        for rep in reports:
            assert (
                rep["complete_verification_succeeded"] and rep["capped_osaka_receipt"]
            )
            tx = rpc("eth_getTransactionByHash", rep["transaction_hash"])
            assert tx["to"] == rep["entry_address"] and int(tx["gas"], 16) == CAP
            assert bytes.fromhex(tx["input"][2:]) == abi(next(encoded(mode))[1], output)
        results = []
        for name, v, digest in encoded(mode):
            data = abi(v, digest)
            answers = [call(e, data) for e in entries]
            assert all(a in (word(0), word(1), None) for a in answers)
            decisions = [a == word(1) for a in answers]
            results.append([name, hashlib.sha256(data).hexdigest(), *decisions])
            if decisions != [expected(name)] * 2:
                print("unexpected", mode, name, decisions, flush=True)
        (T / f"cases-{mode}.json").write_text(json.dumps(results, indent=1))
        print(
            mode,
            len(results),
            sum(a == b for _, _, a, b in results),
            "agreed",
            sum(a for _, _, a, _ in results),
            "accepted",
            flush=True,
        )
        assert all(a == b == (expected(name)) for name, _, a, b in results)
