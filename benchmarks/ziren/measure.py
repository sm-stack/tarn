"""Deploy the auto bundle and Mode 3 transport on a fresh local Osaka node."""

import argparse
from collections import Counter
from contextlib import contextmanager
import hashlib
import json
import re
import socket
import subprocess
import tempfile
import time
import tomllib
import urllib.request
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROXY = "0x4e59b44847b379578588920ca78fbf26c0b4956c"
CAP = hex(1 << 24)


def fixtures():
    case = tomllib.loads((HERE / "Adder.toml").read_text())["test"][0]
    raw = bytes.fromhex(case["selector"] + "".join(x[2:] for x in case["args"]))
    compressed = (HERE / "test/mode3.abi").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "b751006a076add2f541de6e265cf2f7e845e11641c385bbc927dba2c53623361"
    assert hashlib.sha256(compressed).hexdigest() == "f953e380eb33c96d1150cf29bda5145f3765d16a1a002eee77d7958f95ff02af"
    return raw, compressed


def adapter(entry):
    artifact = HERE / ".adder/forge-out/ZeroRuns.sol/ZeroRuns.json"
    obj = json.loads(artifact.read_text())["bytecode"]["object"]
    return obj.removeprefix("0x") + entry[2:].zfill(64)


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


def cost_of(rpc, data, gas, trace):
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
        command = [HERE.parents[1] / "target/release/evmrun", "prof",
                   runtime(trace["to"]), f"file:{cd}"]
        command += [f"{a}={runtime(a)}" for a in sorted(others)]
        log = subprocess.check_output(command, text=True)
    assert f" gas={execution} ret=32B" in log and "err=" not in log, log[:300]
    groups = Counter()
    opcodes = {}
    for op, count, amount in re.findall(r"^    (\w+) +n=(\d+) +gas=(\d+)", log, re.M):
        opcodes[op] = dict(count=int(count), gas=int(amount))
        groups[category(op)] += int(amount)
    assert sum(groups.values()) == execution, (groups, execution)
    return dict(abi=len(data), calldata=cost, execution=execution, categories=dict(groups), opcodes=opcodes,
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


def measure(out, raw, compressed, url):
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
        report["contracts"][name] = dict(address=addr, size=len(code)//2, deploy=gas,
                                         sha256=hashlib.sha256(bytes.fromhex(code)).hexdigest())
    main = addr
    routes = {
        "0x" + sat["address"]: {route["id"] for route in sat["routes"]}
        for sat in bundle["satellites"]
    }
    report["bundle_deploy"] = sum(m["deploy"] for m in report["contracts"].values())
    _, receipt, gas = send(adapter(main))
    wrapper = receipt["contractAddress"]
    wrapper_code = bytes.fromhex(rpc("eth_getCode", wrapper, "latest")[2:])
    size = len(wrapper_code)
    assert 0 < size <= 24576
    report["contracts"]["ZeroRuns"] = dict(address=wrapper, size=size, deploy=gas,
                                          sha256=hashlib.sha256(wrapper_code).hexdigest())
    for mode, data, to in [("raw", raw, main), ("zero", compressed, wrapper)]:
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
    if not __debug__:
        raise SystemExit("measurement requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixtures", action="store_true", help="only prepare native replay")
    args = parser.parse_args()
    raw, compressed = fixtures()
    out = HERE / ".adder/out"
    out.parent.mkdir(exist_ok=True)
    (out.parent / "raw.abi").write_bytes(raw)
    if not args.fixtures:
        with osaka() as url:
            print(json.dumps(measure(out, raw, compressed, url), indent=2))
