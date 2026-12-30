"""Check the merged runtime on the same seven calls as both baselines."""
from pathlib import Path
from subprocess import check_output
import tomllib

root = Path(__file__).resolve().parents[3]
project = root / "benchmarks/solady/hash"
cases = tomllib.loads((project / "Tarn.toml").read_text())["test"]
# Standalone Tarn and the cheapest of the four solc builds of Sha.sol.
# Key by vector so reordering the manifest cannot swap the limits.
baselines = {
    "a word of zeros": (372, 369),
    "abc": (687, 592),
    "no bytes": (669, 577),
    "56 bytes, two blocks": (705, 610),
    "abc from 1 on": (771, 678),
    "abc from 1 to 2": (794, 672),
    "a part that ends before it starts is empty": (783, 657),
}
for case in cases:
    old, solc = baselines.pop(case["name"])
    data = case["selector"] + "".join(f"{int(str(a), 0):064x}" for a in case["args"])
    out = check_output([root / "target/release/evmrun", "call", project / "out/Witness.hex", data], text=True)
    result = dict(item.split("=", 1) for item in out.split())
    gas = int(result["gas"])
    print(f"{case['name']}  {gas} gas  Tarn {gas-old:+}  solc {gas-solc:+}")
    if result["err"] != "none" or "0x" + result["ret"] != case["returns"][0] or gas >= min(old, solc):
        raise SystemExit(f"SHA-256 failure for {case['name']} {result}")
if baselines:
    raise SystemExit(f"Missing SHA-256 vectors {list(baselines)}")
