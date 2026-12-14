"""Deploy the auto bundle and optional transport on a fresh local Osaka node."""

import argparse
from collections import Counter
from contextlib import contextmanager
import hashlib
import json
import re
import socket
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

from project import HERE, PROOF, calldata

UPSTREAM = PROOF.parent / "upstream/contracts/ziren-shrink-verifier"
PROXY = "0x4e59b44847b379578588920ca78fbf26c0b4956c"
CAP = hex(1 << 24)


def zero_calldata(raw):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(UPSTREAM / "native"))
    from transport import decode, encode_zero_runs

    packet = raw[100:100+206726]
    encoded = encode_zero_runs(packet, 20992, 3835, 8)
    assert decode(encoded, 20992, 3835) == packet
    data = raw[:68] + len(encoded).to_bytes(32, "big") + encoded + bytes(-len(encoded) % 32)
    assert hashlib.sha256(data).hexdigest() == (
        "f953e380eb33c96d1150cf29bda5145f3765d16a1a002eee77d7958f95ff02af"
    )
    return data


def adapter(solc, entry):
    sources = {"ZeroRuns.sol": HERE / "ZeroRuns.sol",
               "HashDictionaryWire.sol": UPSTREAM / "src/HashDictionaryWire.sol"}
    settings = {"optimizer": {"enabled": True, "runs": 200}, "viaIR": True,
                "evmVersion": "osaka", "outputSelection": {"*": {"*": ["evm.bytecode.object"]}}}
    request = {"language": "Solidity", "settings": settings,
               "sources": {k: {"content": path.read_text()} for k, path in sources.items()}}
    output = json.loads(subprocess.check_output([solc, "--standard-json"],
                                               input=json.dumps(request).encode()))
    if "contracts" not in output:
        raise ValueError(output["errors"])
    obj = output["contracts"]["ZeroRuns.sol"]["ZeroRuns"]["evm"]["bytecode"]["object"]
    return obj + entry[2:].zfill(64)


def frames(frame):
    yield frame
    for child in frame.get("calls", []):
        yield from frames(child)


def staticcalls(frame):
    return (f for f in frames(frame) if f["type"] == "STATICCALL")


def category(op):
    if op in ("SHA3", "KECCAK256"):
        return "Hash"
    if op in ("CALL", "CALLCODE", "STATICCALL", "DELEGATECALL"):
        return "Calls"
    if op in ("MLOAD", "MSTORE", "MSTORE8", "MSIZE"):
        return "Memory"
    if op in ("JUMP", "JUMPI", "JUMPDEST", "STOP", "RETURN", "REVERT"):
        return "Control"
    if op == "POP" or op.startswith(("DUP", "SWAP", "PUSH")) or op.endswith("COPY"):
        return "Copies"
    return "Compute"


def cost_of(rpc, data, gas, trace, contracts=()):
    cost = 16*len(data) - 12*data.count(0)
    assert gas > 21000 + 10*(cost//4)  # EIP-7623 floor
    execution = gas - cost - 21000
    # Re-run Anvil's exact deployed runtimes with the Osaka opcode tracer.
    # The top-level target is relocated. All embedded callees stay in place.
    with tempfile.TemporaryDirectory() as d:
        def runtime(addr):
            path = Path(d) / addr
            path.write_text(rpc("eth_getCode", addr, "latest")[2:])
            return str(path)
        cd = Path(d) / "input"
        cd.write_text(data.hex())
        others = {f["to"].lower() for f in staticcalls(trace)}
        others.update(d["address"].lower() for c in contracts for d in [c, *c.get("children", [])])
        command = [HERE.parents[2] / "target/release/evmrun", "prof",
                   runtime(trace["to"]), f"file:{cd}"]
        command += [f"{a}={runtime(a)}" for a in sorted(others)]
        # The reference closing evaluator keeps its driver in slot zero.
        for c in contracts:
            if c["name"] == "closing":
                addr = c["address"]
                value = rpc("eth_getStorageAt", addr, "0x0", "latest")
                command.append(f"slot:{addr}:0:{value}")
        log = subprocess.check_output(command, text=True)
    assert f" gas={execution} ret=32B" in log and "err=" not in log, log[:300]
    groups = Counter()
    for op, amount in re.findall(r"^    (\w+) +n=\d+ +gas=(\d+)", log, re.M):
        groups[category(op)] += int(amount)
    assert sum(groups.values()) == execution, (groups, execution)
    return dict(abi=len(data), calldata=cost, execution=execution, categories=dict(groups),
                transaction=gas, staticcalls=sum(1 for _ in staticcalls(trace)))


def client(url):
    def rpc(method, *params, reject=False):
        body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params))
        req = urllib.request.Request(url, body.encode(), {"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=60) as reply:
            response = json.load(reply)
        if reject:
            assert "revert" in response.get("error", {}).get("message", "").lower(), response
            return
        if "error" in response:
            raise RuntimeError(response["error"])
        return response["result"]

    account = rpc("eth_accounts")[0]
    node = rpc("anvil_nodeInfo")
    assert node["hardFork"].lower() == "osaka", node
    assert rpc("eth_getCode", PROXY, "latest") != "0x"

    def send(data, to=None):
        tx = {"from": account, "gas": CAP, "data": "0x" + data}
        if to:
            tx["to"] = to
        h = rpc("eth_sendTransaction", tx)
        for _ in range(500):
            receipt = rpc("eth_getTransactionReceipt", h)
            if receipt:
                break
            time.sleep(0.02)
        if not receipt:
            raise TimeoutError(h)
        assert receipt["status"] == "0x1", receipt
        assert rpc("eth_getTransactionByHash", h)["input"] == tx["data"]
        return tx, receipt, int(receipt["gasUsed"], 16)

    return rpc, send


def measure(out, solc, url):
    rpc, send = client(url)
    bundle = json.loads((out / "bundle.json").read_text())
    report = {"node": rpc("web3_clientVersion"), "hardfork": rpc("anvil_nodeInfo")["hardFork"], "contracts": {}}
    for i, module in [*reversed(list(enumerate(bundle["satellites"]))), (None, bundle["main"])]:
        name = "ziren" if module is bundle["main"] else f"sat_{i}"
        addr = "0x" + module["address"]
        assert rpc("eth_getCode", addr, "latest") == "0x"
        _, _, gas = send("00"*32 + (out / f"{name}.creation.hex").read_text().strip(), PROXY)
        code = rpc("eth_getCode", addr, "latest")[2:]
        assert code == (out / f"{name}.hex").read_text().strip()
        assert len(code)//2 == module["bytes"] <= 24576
        report["contracts"][name] = dict(address=addr, size=len(code)//2, deploy=gas)
    main = addr
    routes = {
        "0x" + sat["address"]: {route["id"] for route in sat["routes"]}
        for sat in bundle["satellites"]
    }
    report["bundle_deploy"] = sum(m["deploy"] for m in report["contracts"].values())
    _, receipt, gas = send(adapter(solc, main))
    wrapper = receipt["contractAddress"]
    size = len(rpc("eth_getCode", wrapper, "latest")[2:])//2
    assert 0 < size <= 24576
    report["contracts"]["ZeroRuns"] = dict(address=wrapper, size=size, deploy=gas)
    raw = calldata(PROOF)
    for mode, data, to in [("raw", raw, main), ("zero", zero_calldata(raw), wrapper)]:
        tx, receipt, gas = send(data.hex(), to)
        assert rpc("eth_call", tx, "latest") == "0x" + "1".zfill(64)
        trace = rpc("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        entry = trace
        if mode == "zero":
            child, = trace["calls"]
            assert child["type"] == "STATICCALL" and child["to"].lower() == main
            assert child["input"] == "0x" + raw.hex()
            entry = child
        result = cost_of(rpc, data, gas, trace)
        # The first ABI word in an Adder stub selects the graph function.
        hits = Counter()
        for call in staticcalls(entry):
            if call is entry:
                continue
            target = call["to"].lower()
            fn = int(call["input"][2:66], 16)
            assert fn in routes[target] and not call.get("error")
            hits[fn] += 1
        result["satellite_calls_by_function"] = dict(sorted(hits.items()))
        result["rejected"] = []
        changes = {"selector": 0, "digest": 36, "header": 100, "mode": 105,
                   "profile": 106, "last_root": 99+int.from_bytes(data[68:100], "big")}
        if mode == "raw":
            changes.update(public_output=138, fraction=1062, gkr=9302, opening=46298,
                           reduction=60298, whir=80786, path=100000, last_path=206730)
            bad = bytearray(data)
            bad[1062:1066] = (0x7f000001).to_bytes(4, "little")
            rpc("eth_call", dict(tx, data="0x"+bad.hex()), "latest", reject=True)
            result["rejected"].append("noncanonical_field")
        else:
            changes.update(run=138)
        for label, idx in changes.items():
            bad = bytearray(data)
            bad[idx] ^= 1
            rpc("eth_call", dict(tx, data="0x"+bad.hex()), "latest", reject=True)
            result["rejected"].append(label)
        rpc("eth_call", dict(tx, data="0x"+data[:-32].hex()), "latest", reject=True)
        result["rejected"].append("truncated")
        assert len(result["rejected"]) == (16 if mode == "raw" else 8)
        deployed = [c for name, c in report["contracts"].items()
                    if mode == "zero" or name != "ZeroRuns"]
        result.update(contract_count=len(deployed), runtime_bytes=sum(c["size"] for c in deployed),
                      deploy=sum(c["deploy"] for c in deployed), reverts=len(result["rejected"]))
        report[mode] = result
    return report


def reference(build, url, selected=None):
    """Redeploy previously built artifacts, including any address-bound auxiliaries."""
    rpc, send = client(url)
    contracts = []

    def deploy(label, init, expected=None):
        _, receipt, gas = send(init)
        address = receipt["contractAddress"]
        code = bytes.fromhex(rpc("eth_getCode", address, "latest")[2:])
        assert 0 < len(code) <= 24576
        if expected is not None:
            assert hashlib.sha256(code).hexdigest() == expected
        record = dict(name=label, address=address, size=len(code), deploy=gas)
        contracts.append(record)
        trace = rpc("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        # Internal creations are paid for by the enclosing receipt.
        for child in list(frames(trace))[1:]:
            if child["type"] in ("CREATE", "CREATE2"):
                addr = child["to"]
                size = len(rpc("eth_getCode", addr, "latest")[2:])//2
                assert 0 < size <= 24576
                record.setdefault("children", []).append(dict(address=addr, size=size))
        return address

    if selected:
        replay = PROOF.parents[2] / "ziren-compact-replay"
        for row in (selected / "modules.txt").read_text().splitlines():
            name, _, digest = row.split()
            receipt = selected / f"{name}.json"
            if receipt.exists():
                init = replay / name / ".adder/out" / f"{name}.creation.hex"
                addr = deploy(name, init.read_text().strip(), digest)
                assert addr == json.loads(receipt.read_text())["contractAddress"].lower()
        assert len(contracts) == 34

    kernels = json.loads((build / "native.json").read_text())["kernels"]
    addresses = [deploy(f"kernel{i}", k["bytecode"],
                        hashlib.sha256(bytes.fromhex(k["runtime"])).hexdigest())
                 for i, k in enumerate(kernels)]
    whir = deploy("whir", (build / "whir-creation.bin").read_bytes().hex())
    closing = deploy("closing", (build / "closing-creation.bin").read_bytes().hex())
    args = [96, int(whir, 16), int(closing, 16), len(addresses)] + [int(a, 16) for a in addresses]
    init = (build / "entry-creation.bin").read_bytes().hex() + "".join(f"{x:064x}" for x in args)
    entry = deploy("entry", init)
    result = dict(deploy=sum(c["deploy"] for c in contracts), deployments=contracts)
    raw = calldata(PROOF)
    for mode, data in [("raw", raw), ("zero", zero_calldata(raw))]:
        tx, receipt, gas = send(data.hex(), entry)
        assert rpc("eth_call", tx, "latest") == "0x" + "1".zfill(64)
        trace = rpc("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        result[mode] = cost_of(rpc, data, gas, trace, contracts)
        deployed = [c for parent in contracts for c in [parent, *parent.get("children", [])]]
        result[mode].update(contract_count=len(deployed), runtime_bytes=sum(c["size"] for c in deployed),
                            deploy=result["deploy"])
        counts = Counter(call["to"].lower() for call in staticcalls(trace))
        for contract in contracts:
            for deployed in [contract, *contract.get("children", [])]:
                deployed.setdefault("staticcalls", {})[mode] = counts.pop(deployed["address"].lower(), 0)
        assert not counts, counts
        if selected:
            # Exclude the enclosing dispatcher and the constructor's address table.
            result[mode]["adder_leaf_calls"] = sum(
                c["staticcalls"][mode] for c in contracts if c["name"] not in ("entry", "whir")
            )
    return result


@contextmanager
def osaka():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = str(sock.getsockname()[1])
    node = subprocess.Popen(["anvil", "--hardfork", "osaka", "--port", port, "--enable-tx-gas-limit", "--silent"],
                            stdout=subprocess.DEVNULL)
    try:
        for _ in range(100):
            try:
                with socket.create_connection(("127.0.0.1", int(port))):
                    break
            except OSError:
                time.sleep(0.05)
        if node.poll() is not None:
            raise RuntimeError("Anvil failed to start")
        yield "http://127.0.0.1:" + port
    finally:
        node.terminate()
        node.wait()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--solc", default="solc")
    parser.add_argument("--proof", type=Path, default=PROOF, help="Pinned fixture beside upstream/")
    parser.add_argument("--z1", type=Path, help="Archived z-1 output directory")
    parser.add_argument("--c6", type=Path, help="Archived c-6 output directory")
    parser.add_argument("--c7", type=Path, help="Archived c-7 output directory")
    parser.add_argument("--stock", type=Path, help="Cached OPSuccinct build directory")
    parser.add_argument("--manual", type=Path, help="Selected f-2c run with modules.txt and build/")
    args = parser.parse_args()
    PROOF = args.proof.resolve()
    UPSTREAM = PROOF.parent / "upstream/contracts/ziren-shrink-verifier"
    with osaka() as url:
        report = measure(args.project / ".adder/out", args.solc, url)
    for name, out in [("z-1", args.z1), ("c-6", args.c6), ("c-7", args.c7)]:
        if out:
            with osaka() as url:
                report[name] = measure(out, args.solc, url)
    if args.stock:
        with osaka() as url:
            report["stock"] = reference(args.stock, url)
    if args.manual:
        with osaka() as url:
            report["manual"] = reference(args.manual / "build", url, args.manual)
    print(json.dumps(report, indent=2))
