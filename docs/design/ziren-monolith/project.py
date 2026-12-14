"""Stage the monolithic Lean source and pinned raw ABI workload outside git."""

import argparse
import hashlib
import json
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROOF = ROOT / ".context/heldout/ziren-compact/proof"
RAW = "3c1956176355f969d4be61c99d43448a4e3b957f7b3677d545c88c99f2c264aa"
ABI = "b751006a076add2f541de6e265cf2f7e845e11641c385bbc927dba2c53623361"


def calldata(proof):
    packet = (proof / "raw.bin").read_bytes()
    statement = json.loads((proof / "statement.json").read_text())
    if hashlib.sha256(packet).hexdigest() != RAW:
        raise ValueError("unexpected raw packet")
    output = bytes.fromhex(statement["output_digest"].removeprefix("0x"))
    data = (bytes.fromhex("6b406341") + (64).to_bytes(32, "big") + output
            + len(packet).to_bytes(32, "big") + packet + bytes(-len(packet) % 32))
    if hashlib.sha256(data).hexdigest() != ABI:
        raise ValueError("unexpected ABI encoding")
    return data


def stage(project, proof):
    data = calldata(proof)
    args = [f'"0x{data[i:i+32].hex()}",\n' for i in range(4, len(data), 32)]
    config = (HERE / "adder.toml.in").read_text().replace("@ROOT@", json.dumps(str(ROOT)))
    shutil.copytree(HERE / "src", project / "src", dirs_exist_ok=True)
    (project / "adder.toml").write_text(config + "args = [\n" + "".join(args) + "]\n")
    (project / "raw.abi").write_bytes(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--proof", type=Path, default=PROOF)
    opts = parser.parse_args()
    stage(opts.project, opts.proof)
