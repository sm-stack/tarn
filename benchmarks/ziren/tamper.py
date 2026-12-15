"""Check release artifact integrity in a disposable copy after adder verify."""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def check(tmp):
    config = (HERE / "Adder.toml").read_text().replace('"../.."', json.dumps(str(ROOT)), 1)
    (tmp / "Adder.toml").write_text(config)
    shutil.copytree(HERE / "src", tmp / "src")
    out = tmp / ".adder/out"
    shutil.copytree(HERE / ".adder/out", out)
    shutil.copy(HERE / ".adder/Statements.lean", out.parent)
    manifest = out / "bundle.json"
    original = manifest.read_bytes()

    def expect(error=None, *args):
        result = subprocess.run(["adder", *(args or ["profile"])], cwd=tmp, capture_output=True, text=True)
        if error is None:
            result.check_returncode()
        elif not result.returncode or error not in result.stderr:
            raise AssertionError(f"expected {error}, got {result.stderr}")

    expect()
    count = len(json.loads(original)["satellites"])
    for index in [*range(count), None]:
        name = "ziren" if index is None else f"sat_{index}"
        for field in ["bytes", "keccak256", "address"]:
            obj = json.loads(original)
            module = obj["main"] if index is None else obj["satellites"][index]
            value = module[field]
            module[field] = value + 1 if field == "bytes" else "0" * len(value)
            manifest.write_text(json.dumps(obj))
            expect("bundle runtime mismatch")
            print("rejected", name, field)
        manifest.write_bytes(original)
        path = out / f"{name}.hex"
        code = path.read_text()
        path.write_text(("ff" if code[:2] != "ff" else "00") + code[2:])
        expect("source or runtime changed" if index is None else "bundle runtime mismatch")
        print("rejected mutated runtime", name)
        path.write_text(code)

    obj = json.loads(original)
    obj["satellites"] = []
    manifest.write_text(json.dumps(obj))
    expect("empty satellite manifest")
    print("rejected empty satellite list")
    manifest.unlink()
    expect("missing bundle.json")
    print("rejected missing manifest")
    manifest.write_bytes(original)
    expect()
    expect("runtime mismatch at byte", "audit", "-j", "2", out / "sat_0.hex")
    print("rejected satellite supplied as Main")


if __name__ == "__main__":
    scratch = ROOT / ".context/tmp"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as folder:
        check(Path(folder))
