"""Check the Tx bytecode against the original seven SHA-256 vectors."""
from pathlib import Path
from subprocess import check_output
import tomllib

fixture = Path(__file__).resolve().parent
root = fixture.parents[2]
cases = tomllib.loads((root / "benchmarks/solady/sha2/Tarn.toml").read_text())["test"]
limits = [372, 669, 687, 813, 825, 848, 783]
failed = []
for case, limit in zip(cases, limits, strict=True):
    data = case["selector"] + "".join(f"{int(str(a), 0):064x}" for a in case["args"])
    out = check_output([root / "target/release/evmrun", "call", fixture / "out/Witness.hex", data], text=True)
    result = dict(item.split("=", 1) for item in out.split())
    gas = int(result["gas"])
    print(f"{case['name']}: {gas} ({gas-limit:+})")
    if result["err"] != "none" or "0x" + result["ret"] != case["returns"][0] or gas > limit:
        failed.append((case["name"], result))
if failed:
    raise SystemExit(f"SHA-256 failures: {failed}")
