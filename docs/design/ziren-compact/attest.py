"""Check both local deployments and generate Foundry assertions for their code."""

import hashlib
import json
import os
import re
import sys
import urllib.request
from pathlib import Path

run = Path(sys.argv[1])
build = run / "build"
projects = Path(os.environ["ADDER_MODULES"])
approved = Path(os.environ["APPROVED"])


def rpc(method, *params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})
    request = urllib.request.Request(
        "http://127.0.0.1:18947", body.encode(), {"Content-Type": "application/json"}
    )
    with urllib.request.urlopen(request, timeout=60) as response:
        reply = json.load(response)
    if "error" in reply:
        raise RuntimeError(reply["error"])
    return reply["result"]


def load(path):
    return json.loads(path.read_text())


def word(n):
    return n.to_bytes(32, "big")


def constructor(modules, tail, closing):
    args = [96, int(tail, 16), int(closing, 16), len(modules)]
    args.extend(int(a, 16) for a in modules)
    data = creation + b"".join(map(word, args))
    try:
        result = rpc(
            "eth_call", {"data": "0x" + data.hex(), "gas": hex(16777216)}, "latest"
        )
    except RuntimeError as error:
        detail = error.args[0]
        if detail["code"] == 3 and "revert" in detail["message"].lower():
            return False
        raise
    assert len(bytes.fromhex(result[2:])) == reports["raw"]["entry_runtime_bytes"]
    return True


if not __debug__:
    raise ValueError("attestation requires assertions")
assert rpc("eth_chainId") == "0x7a69"
assert rpc("anvil_nodeInfo")["hardFork"].lower() == "osaka"
manifest = load(build / "native.json")
deployments = load(build / "deployments.json")
modules = [d["address"] for d in deployments]
assert len(modules) == manifest["kernel_count"]
slots = {k["name"]: i for i, k in enumerate(manifest["kernels"])}
creation = (build / "entry-creation.bin").read_bytes()
reports = {mode: load(run / f"candidate-{mode}.json") for mode in ("raw", "zero")}
tail = reports["raw"]["whir_address"]
closing = reports["raw"]["closing_module_address"]
assert constructor(modules, tail, closing)
assert not constructor(modules[:-1], tail, closing)
assert not constructor(modules, closing, tail)
assert not constructor(modules, tail, tail)
for i in range(len(modules)):
    bad = modules.copy()
    bad[i] = tail
    assert not constructor(bad, tail, closing)
print(len(modules) + 3, "incorrect constructor frames refused")

compiled = {}
extra = 0
for line in approved.read_text().splitlines():
    name, entry, digest = line.split()
    if name == "aggregate":
        address, gas = closing, reports["raw"]["closing_module_deployment_gas"]
    elif name in slots:
        record = deployments[slots[name]]
        address, gas = record["address"], record["gas"]
    else:
        receipt = load(run / f"{name}.json")
        address, gas = receipt["contractAddress"], int(receipt["gasUsed"], 16)
        extra += gas
    actual = bytes.fromhex(rpc("eth_getCode", address, "latest")[2:])
    assert 0 < len(actual) <= 24576
    assert hashlib.sha256(actual).hexdigest() == digest
    statement = (projects / name / ".adder/Statements.lean").read_text()
    length, literal = re.search(
        r"Adder.bytesOf (\d+) 0x([a-fA-F0-9]+)", statement
    ).groups()
    assert len(actual) == int(length) and bytes.fromhex(literal) == actual
    assert f"Adder.Outcome.of ({entry} cd)" in statement
    assert (run / f"{name}.deployed").read_text().strip() == actual.hex()
    compiled[name] = {
        "address": address,
        "gas": gas,
        "sha256": digest,
        "bytes": len(actual),
    }
(run / "certified.json").write_text(json.dumps(compiled, indent=2) + "\n")

source = """// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
contract RuntimeTest {
"""
for mode, report in reports.items():
    print(mode, "deployment with auxiliaries", report["total_deployment_gas"] + extra)
    source += f"""
    function test_{mode}() public view {{
        address verifier = address(uint160(0x00{report["entry_address"][2:]}));
"""
    source += f"""
        {{
            address tail = address(uint160(0x00{report["whir_address"][2:]}));
            require(tail.code.length <= 24576 && tail.codehash == {manifest["approved_whir_runtime_hash"]});
            (bool ok, bytes memory result) = verifier.staticcall(abi.encodeWithSignature("tailHash()"));
            require(ok && abi.decode(result, (bytes32)) == tail.codehash);
        }}
"""
    for name, row in compiled.items():
        target = (
            report["closing_module_address"] if name == "aggregate" else row["address"]
        )
        source += f"""        {{
            address target = address(uint160(0x00{target[2:]}));
            require(target.code.length == {row["bytes"]} && target.code.length <= 24576);
            require(sha256(target.code) == 0x{row["sha256"]});
            (bool ok, bytes memory result) = verifier.staticcall(abi.encodeWithSignature("{name}Hash()"));
            require(ok && abi.decode(result, (bytes32)) == target.codehash);
"""
        if name in slots:
            source += f"""            (ok, result) = verifier.staticcall(abi.encodeWithSignature("kernels(uint256)", {slots[name]}));
            require(ok && abi.decode(result, (address)) == target);
"""
        source += "        }\n"
    source += "    }\n"
(run / "test").mkdir(exist_ok=True)
(run / "test/Runtime.t.sol").write_text(source + "}\n")
(run / "foundry.toml").write_text('[profile.default]\nevm_version="osaka"\n')


def trace(report, *, check_routes=False):
    root = rpc(
        "debug_traceTransaction", report["transaction_hash"], {"tracer": "callTracer"}
    )

    def walk(call):
        assert not call.get("error")
        yield (
            call["to"].lower(),
            call["input"],
            bytes.fromhex(call.get("output", "0x")[2:]),
        )
        for child in call.get("calls", []):
            yield from walk(child)

    if check_routes:
        # Only the tail may dispatch again. Every other callee must be a
        # certified leaf. The closing predicate has a deployment per entry.
        tail_addr = report["whir_address"].lower()
        expected = {
            row["address"].lower()
            for name, row in compiled.items()
            if name != "aggregate"
        }
        expected.add(report["closing_module_address"].lower())
        assert root["to"].lower() == report["entry_address"].lower()
        prefix, dispatcher = root["calls"][:-1], root["calls"][-1]
        assert (
            dispatcher["to"].lower() == tail_addr and dispatcher["type"] == "STATICCALL"
        )
        leaves = prefix + dispatcher["calls"]
        assert {node["to"].lower() for node in leaves} == expected
        assert all(
            node["type"] == "STATICCALL" and not node.get("calls") for node in leaves
        )
        scheduled = {addr.lower() for addr in modules}
        repeats = {"mle": 2, "bus": 54, "endpoints": 2}
        order = [node["to"].lower() for node in prefix]
        assert [addr for addr in order if addr in scheduled] == [
            modules[i].lower()
            for name, i in slots.items()
            for _ in range(repeats.get(name, 1))
        ]
        assert all(node["to"].lower() not in scheduled for node in dispatcher["calls"])
        assert (
            dispatcher["calls"][-1]["to"].lower()
            == report["closing_module_address"].lower()
        )
        print(len(leaves), "certified calls, schedule and tail routes checked")

    assert int(root["output"], 16) == 1
    return list(walk(root))


def check_frames(calls):
    targets = {record["address"].lower() for record in compiled.values()}
    seen = set()
    frames = 0
    for address, data, value in calls:
        if address not in targets:
            continue
        seen.add(address)
        frame = {"to": address, "data": data, "gas": hex(16777216)}
        result = rpc("eth_call", frame, "latest")
        assert bytes.fromhex(result[2:]) == value
        for malformed in (data[:-2], data + "00"):
            try:
                rpc("eth_call", {**frame, "data": malformed}, "latest")
            except RuntimeError as error:
                detail = error.args[0]
                if detail["code"] == 3 and "revert" in detail["message"].lower():
                    continue
                raise
            raise AssertionError(f"incorrect length accepted by {address}")
        frames += 1
    assert seen == targets
    print(frames, "direct frames passed and", 2 * frames, "length changes refused")


def check_checkpoints(calls):
    # Replay the original (unspecialized) machine against the decoded
    # fixture, without the patched compiler or its liveness analysis.
    sys.path.insert(0, str(run / "upstream/contracts/ziren-shrink-verifier/native"))
    from reference import Reference

    fixture = run.parent / "proof"
    program = load(fixture / "compiled/program.json")
    digest = bytes.fromhex(load(fixture / "statement.json")["output_digest"][2:])
    ref = Reference(program, (fixture / "raw.bin").read_bytes(), digest)
    ops = program["ops"]
    pc = 0

    def advance(end):
        nonlocal pc
        ref.run(pc, end)
        pc = end

    def results(name):
        target = compiled[name]["address"].lower()
        return b"".join(out for addr, _, out in calls if addr == target)

    def registers(indices):
        return b"".join(word(ref.regs[i]) for i in indices)

    def checkpoint(name, indices):
        assert not ref.t.buffer
        assert results(name) == registers(indices) + ref.t.digest + word(ref.t.left), (
            name
        )

    advance(13540)
    assert results("link") == registers([11])
    advance(14763)
    bus = manifest["kernels"][slots["bus"]]["write_registers"]
    assert results("bus")[: 32 * len(bus)] == registers(bus)
    advance(15131)
    assert results("endpoints") == word(1) * 2
    advance(15714)
    checkpoint("chipset", [1, 2, 3])
    advance(16089)
    assert results("series") == registers(
        [2] + list(range(5, 11)) + list(range(33, 402))
    )
    advance(17233)
    assert results("combine") == word(1)
    advance(18607)
    assert results("gates") == registers([4, 11, 19, 12, 28, 424, 31])
    assert results("complements")[-672:] == registers(
        [
            416,
            414,
            412,
            410,
            408,
            406,
            425,
            403,
            32,
            420,
            29,
            22,
            26,
            24,
            421,
            20,
            418,
            17,
            16,
            15,
            14,
        ]
    )
    advance(20932)
    errors = [op[1] for op in ops[18607:20932] if op[0] == 5]
    target = compiled["constraints"]["address"].lower()
    (frame,) = [bytes.fromhex(data[2:]) for addr, data, _ in calls if addr == target]
    assert frame == registers([1] + errors)
    advance(22173)
    assert results("constraints") == registers([405, 428])
    advance(22956)
    assert results("residual") == registers([11])
    advance(23127)
    assert results("select") == registers([1])
    advance(23612)
    checkpoint("quartic", [])
    advance(24203)
    checkpoint("jagged", range(10))
    advance(26248)
    # In the last butterfly, differences precede products in tensor order.
    order = [op[1] for op in ops[25736:26248] + ops[25224:25736]]
    assert results("tensor") == registers(order[:568])
    advance(27380)
    assert results("inner") == registers([9])
    advance(28679)
    assert results("unpack")[-2304:-1536] == registers([9] + list(range(590, 613)))
    checkpoint("reduction", [613, 614])
    advance(33026)
    assert results("walk") == registers([0, 615])
    advance(35032)
    assert results("terminal") == registers([21])
    advance(35058)
    assert results("closing") == word(1)


def words(data):
    assert len(data) % 32 == 0
    return [int.from_bytes(data[i : i + 32], "big") for i in range(0, len(data), 32)]


def check_closing(baseline, report, stock, candidate):
    # Read the actual stock evaluate() arguments. Compute the requests
    # independently with scalar operations, without transposition or batching.
    from reference import P, add, mul, sub

    (request,) = [
        (bytes.fromhex(data[10:]), value)
        for addr, data, value in stock
        if addr == baseline["closing_module_address"].lower()
        and data[:10] == "0x786ee57e"
    ]
    args, expected = request

    def array(pos):
        size = int.from_bytes(args[pos : pos + 32], "big")
        return words(args[pos + 32 : pos + 32 + 32 * size])

    randomness, polynomial, requests = map(array, words(args[:96]))
    assert len(randomness) == 16 and len(polynomial) == 32
    cursor = iter(requests)

    def header(n, mono):
        h = next(cursor)
        assert (h >> 128) & 255 == n + 5 and (h >> 136) & 1 == mono
        return h & ((1 << 128) - 1), h >> 160

    def affine(k):
        coeff, x = header(k, 0)
        assert x == 0
        for r in randomness[-k:]:
            y = next(cursor)
            coeff = mul(coeff, add(mul(r, y), mul(sub(1, r), sub(1, y))))
        row = polynomial
        for _ in range(5):
            y = next(cursor)
            row = [add(a, mul(y, sub(b, a))) for a, b in zip(row[::2], row[1::2])]
        return mul(coeff, row[0])

    values = [affine(16)]
    totals = []
    for k, q in [(15, 45), (12, 29), (8, 21), (4, 17)]:
        values.extend([affine(k), affine(k)])
        total = 0
        for _ in range(q):
            coeff, x = header(k, 1)
            for r in randomness[-k:]:
                coeff = mul(coeff, add(sub(1, r), mul(r, x)))
                x = x * x % P
            value = 0
            for term in reversed(polynomial):
                value = add(term, mul(x, value))
            total = add(total, mul(value, coeff))
        totals.append(total)
    assert next(cursor, None) is None
    for name, results in [("affine", values), ("mono", totals)]:
        assert [
            words(out)[0]
            for addr, _, out in candidate
            if addr == compiled[name]["address"].lower()
        ] == results
    (data,) = [
        data
        for addr, data, out in candidate
        if addr == report["closing_module_address"].lower() and out == word(1)
    ]
    assert bytes.fromhex(data[2:]) == expected + b"".join(map(word, values + totals))
    # A wrong final claim is an ordinary false result at the predicate boundary.
    altered = word(int.from_bytes(expected, "big") ^ 1).hex()
    assert (
        int(
            rpc(
                "eth_call",
                {
                    "to": report["closing_module_address"],
                    "data": "0x" + altered + data[66:],
                },
                "latest",
            ),
            16,
        )
        == 0
    )


def check_draws():
    from reference import Transcript, kh

    def call(name, data):
        return bytes.fromhex(
            rpc(
                "eth_call",
                {"to": compiled[name]["address"], "data": "0x" + data.hex()},
                "latest",
            )[2:]
        )

    hits = misses = 0
    for n in range(9):
        for h in [bytes(32), bytes([255]) * 32, *(kh(word(i)) for i in range(10))]:
            t = Transcript()
            t.digest, t.left = h, n
            values = [t.extension() for _ in range(4)]
            expected = t.digest + word(t.left) + b"".join(map(word, values))
            data = h + word(n)
            result = call("fast", data)
            if result[192:] == word(1):
                assert result[:192] == expected
                hits += 1
            else:
                assert result[192:] == word(0)
                misses += 1
            assert call("sample", data) == expected
    assert hits and misses
    print(hits, "fast draws and", misses, "fallbacks match scalar transcript")


def check_rows(baseline, stock, candidate, name, selectors, batch):
    native = [
        value
        for address, selector, value in stock
        if address == baseline["closing_module_address"].lower()
        and selector[:10] in selectors
    ]
    packed = [
        value
        for address, selector, value in candidate
        if address == compiled[name]["address"].lower()
    ]
    assert len(native) == 5
    at = 0
    for count, encoded in zip([45, 29, 21, 17, 14], native):
        assert len(encoded) == 64 + 32 * count and encoded[:64] == word(32) + word(
            count
        )
        for i in range(0, count, batch):
            start = 64 + 32 * min(i, count - batch)
            assert packed[at] == encoded[start : start + 32 * batch]
            at += 1
    assert at == len(packed)


for mode, report in reports.items():
    baseline = load(run / f"{mode}.json")
    for entry in (report, baseline):
        receipt = rpc("eth_getTransactionReceipt", entry["transaction_hash"])
        assert receipt["status"] == "0x1"
        total = int(receipt["gasUsed"], 16)
        assert total == entry["full_verification_transaction_gas"] <= 16777216
        assert (
            total
            == 21000
            + entry["ordinary_calldata_gas"]
            + entry["full_verification_execution_gas"]
        )
    assert (
        report["full_verification_transaction_gas"]
        <= baseline["full_verification_transaction_gas"]
    )
    assert (
        report["full_verification_execution_gas"]
        <= baseline["full_verification_execution_gas"]
    )
    assert report["total_deployment_gas"] + extra < baseline["total_deployment_gas"]
    stock, candidate = trace(baseline), trace(report, check_routes=True)
    split = next(
        i
        for i, call in enumerate(candidate)
        if call[0] == report["whir_address"].lower()
    )
    check_checkpoints(candidate[:split])
    print(mode, "chip, AIR and PCS checkpoints match KVE2")
    if mode == "raw":
        check_frames(candidate)
        check_draws()
    check_closing(baseline, report, stock, candidate)
    print(mode, "121 closing requests match stock evaluation")
    # Selectors of domainPowers, foldInitialCanonical and foldRowsCanonical
    # in the pinned native query evaluator. Compare even the overlapping rows.
    check_rows(baseline, stock, candidate, "powers", {"0x5da2da62"}, 7)
    check_rows(baseline, stock, candidate, "folds", {"0xcfebe989", "0x8a0ceac9"}, 5)
    print(mode, "126 domain powers and 126 folds match the stock trace")
