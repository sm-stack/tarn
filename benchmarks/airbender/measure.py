"""Deploy and measure on a disposable local Osaka chain, then replay in evmrun."""
import hashlib
import json
from pathlib import Path
import socket
import subprocess
import sys
import time
import tomllib
import urllib.request

OUT = Path(".adder/out")
TMP = Path(".adder/measure")
PROXY = "0x4e59b44847b379578588920ca78fbf26c0b4956c"
ZERO = "00" * 32
proof = Path("fixtures/proof.bin").read_bytes()
mark = Path("fixtures/mark.bin").read_bytes()
assert hashlib.sha256(mark).hexdigest() == "8813ea09e266746367cc25778790c152c0d093e9a1711944112c0c186843931f"
assert hashlib.sha256(proof).hexdigest() == "bb57e38a5f282cbb64fba1c035b4a7aef73e98110f1b5a07a9903a41ebb53ce1"
assert hashlib.sha256(Path("fixtures/verifier.json").read_bytes()).hexdigest() == "e8771d7f132fc940e14ea691f94b43d96043a31fcf3bf0cfe031f6eda8575fa3"


def rpc(method, *args):
    payload = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=args)).encode()
    req = urllib.request.Request(url, payload, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as response:
        result = json.load(response)
    if "error" in result:
        raise ValueError(result["error"])
    return result["result"]


def transact(data, to=None):
    tx = {"from": sender, "gas": hex(16_777_216), "data": "0x" + data}
    if to:
        tx["to"] = to
    txid = rpc("eth_sendTransaction", tx)
    for _ in range(300):
        receipt = rpc("eth_getTransactionReceipt", txid)
        if receipt:
            break
        time.sleep(0.02)
    assert receipt["status"] == "0x1", txid
    return receipt["contractAddress"], int(receipt["gasUsed"], 16)


def code(at):
    return rpc("eth_getCode", at, "latest")[2:]


def word(addr):
    return addr[2:].zfill(64)


def creation(name):
    artifact = Path(f".adder/forge-out/{name}.sol/{name}.json")
    return json.loads(artifact.read_text())["bytecode"]["object"][2:]


def measure(name, entry, modules, cost, registry=None):
    assert rpc("eth_call", {"to": entry, "data": "0x"+proof.hex()}, "latest") == "0x"+mark.hex()
    deploys = []
    sizes = []
    for addr in [entry, *modules, *([registry] if registry else [])]:
        raw = code(addr)
        file = TMP / (addr+".hex")
        file.write_text(raw)
        if addr == entry:
            main = str(file)
        else:
            deploys.append(f"{addr}={file}")
        if addr != registry:
            sizes.append(len(raw)//2)
            assert sizes[-1] <= 24576
    _, gas = transact(proof.hex(), entry)
    intrinsic = 21000 + 16*len(proof) - 12*proof.count(0)
    report = subprocess.check_output(["../../target/release/evmrun", "prof", main,
                                      f"file:{TMP}/proof.hex", *deploys], text=True)
    (TMP / f"{name}.txt").write_text(report)
    print(name, "runtime bytes", sizes, "deploy", cost, "receipt", gas,
          "receipt less intrinsic", gas-intrinsic, "revm", report.splitlines()[0], flush=True)
    assert f"gas={gas-intrinsic} ret=64B" in report.splitlines()[0]
    if registry:
        for method, expected in [("count()", word("0x1")), ("reporter()", word(entry)),
                                 ("publicInput()", mark[:32].hex()), ("auxInput()", mark[32:].hex())]:
            selector = rpc("web3_sha3", "0x"+method.encode().hex())[:10]
            assert rpc("eth_call", {"to": registry, "data": selector}, "latest") == "0x"+expected


def check_rom(setup_addr, modules):
    """Compare deployed literals to the published data contract, including unused nodes."""
    data = bytes.fromhex(code(setup_addr))
    assert len(data) == 16_666 and data[0] == 0
    regions = {
        "frontier": b"".join(bytes(7) + data[i:i+25] for i in range(1, 12801, 25)),
        "cap": data[12801:13313],
        "terms": data[13313:] + bytes(39),
    }
    runtimes = {addr: bytes.fromhex(code(addr)) for addr in modules}
    for name, image in regions.items():
        matches = [(a, b.index(image)) for a, b in runtimes.items() if image in b]
        assert matches, f"{name} differs from the published setup"
        print(name, "ROM bytes", len(image), "address and offset", *matches[0])


def run():
    tests = tomllib.loads(Path("Adder.toml").read_text())["test"]
    tail_case = next(case for case in tests if case["name"] == "nonempty tail")
    assert b"".join(bytes.fromhex(arg[2:]) for arg in tail_case["args"]) == proof + bytes(12)
    TMP.mkdir(exist_ok=True, parents=True)
    (TMP / "proof.hex").write_text(proof.hex())
    registry, _ = transact(creation("Registry"))
    manifest = Path("fixtures/setup.json").read_bytes()
    assert hashlib.sha256(manifest).hexdigest() == "31bf6996a3fcda5cb7e56bc6450a092d0eaab6b95c8c0bde263dd49f89b04a7b"
    setup = json.loads(manifest)
    setup_addr, setup_cost = transact(setup["contract"]["initcode"][2:])
    artifact = json.loads(Path("fixtures/verifier.json").read_text())
    args = word(registry)+word(setup_addr)+setup["contract"]["runtime_hash"][2:]+f'{setup["final_pc"]:064x}'
    upstream, cost = transact(artifact["creation_code"][2:]+args)
    print("Setup deployment", setup_cost, "published verifier deployment", cost)
    measure("published", upstream, [setup_addr], cost+setup_cost, registry)
    if "--baseline" in sys.argv:
        return
    bundle = json.loads((OUT / "bundle.json").read_text())
    modules = []
    cost = 0
    entries = [(f"sat_{i}", sat) for i, sat in enumerate(bundle["satellites"])]
    for name, part in [*reversed(entries), ("airbender", bundle["main"])]:
        addr = "0x"+part["address"]
        _, gas = transact(ZERO+(OUT / (name+".creation.hex")).read_text().strip(), PROXY)
        assert code(addr) == (OUT / (name+".hex")).read_text().strip()
        print(name, 'deployment', gas)
        cost += gas
        modules.append(addr)
    check_rom(setup_addr, modules)
    main = modules.pop()
    measure("raw", main, modules, cost)
    registry, _ = transact(creation("Registry"))
    adapter, adapter_cost = transact(creation("AirbenderAdapter")+word(registry))
    print("Adapter deployment", adapter_cost)
    measure("wrapped", adapter, [main, *modules], cost+adapter_cost, registry)


if __name__ == "__main__":
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = str(sock.getsockname()[1])
    url = "http://127.0.0.1:"+port
    node = subprocess.Popen(["anvil", "--hardfork", "osaka", "--port", port, "--silent"])
    try:
        for _ in range(100):
            try:
                sender = rpc("eth_accounts")[0]
                break
            except OSError:
                time.sleep(0.05)
        else:
            raise RuntimeError("Anvil did not start")
        run()
    finally:
        node.terminate()
        node.wait()
