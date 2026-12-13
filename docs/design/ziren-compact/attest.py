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
    if name in slots:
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
    length, literal = re.search(r"Adder.bytesOf (\d+) 0x([a-fA-F0-9]+)", statement).groups()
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
    for name, row in compiled.items():
        source += f"""        {{
            address target = address(uint160(0x00{row["address"][2:]}));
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


def trace(report):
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
        assert len(encoded) == 64 + 32 * count and encoded[:64] == word(32) + word(count)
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
    stock, candidate = trace(baseline), trace(report)
    if mode == "raw":
        check_frames(candidate)
    # Selectors of domainPowers, foldInitialCanonical and foldRowsCanonical
    # in the pinned native query evaluator. Compare even the overlapping rows.
    check_rows(baseline, stock, candidate, "powers", {"0x5da2da62"}, 7)
    check_rows(baseline, stock, candidate, "folds", {"0xcfebe989", "0x8a0ceac9"}, 5)
    print(mode, "126 domain powers and 126 folds match the stock trace")
