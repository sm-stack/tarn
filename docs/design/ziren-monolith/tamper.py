"""Check manifest integrity in an isolated copy, leaving the proof tree alone."""
import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path


def check(project, adder):
    with tempfile.TemporaryDirectory(dir=project.parent) as folder:
        tmp = Path(folder)
        shutil.copy(project / "adder.toml", tmp)
        shutil.copytree(project / "src", tmp / "src")
        out = tmp / ".adder/out"
        shutil.copytree(project / ".adder/out", out)
        manifest = out / "bundle.json"
        original = manifest.read_bytes()

        def check_command(expected=None, command="profile", *args):
            result = subprocess.run([adder, command, *args], cwd=tmp, capture_output=True, text=True)
            if expected is None:
                result.check_returncode()
            elif not result.returncode or expected not in result.stderr:
                raise AssertionError(result.stderr)

        check_command()
        for name, key in [("satellite", "satellites"), ("main", "main")]:
            for field in ["bytes", "keccak256", "address"]:
                obj = json.loads(original)
                module = obj[key][0] if name == "satellite" else obj[key]
                value = module[field]
                module[field] = value + 1 if field == "bytes" else "0" * len(value)
                manifest.write_text(json.dumps(obj))
                check_command("bundle runtime mismatch")
                print("rejected", name, field)

        obj = json.loads(original)
        obj["satellites"] = []
        manifest.write_text(json.dumps(obj))
        check_command("empty satellite manifest")
        print("rejected empty satellite list")
        manifest.unlink()
        check_command("missing bundle.json")
        print("rejected missing manifest")
        manifest.write_bytes(original)
        for name in [*(f"sat_{i}" for i in range(len(json.loads(original)["satellites"]))), "ziren"]:
            path = out / f"{name}.hex"
            code = path.read_text()
            path.write_text(("ff" if code[:2] != "ff" else "00") + code[2:])
            check_command("bundle runtime mismatch" if name != "ziren" else "source or runtime changed")
            print("rejected mutated runtime", name)
            path.write_text(code)
        check_command()

        statement = project / ".adder/Statements.lean"
        if statement.exists():
            shutil.copy(statement, tmp / ".adder")
            check_command("runtime mismatch at byte", "audit", out / "sat_0.hex")
            print("rejected satellite supplied as Main")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--adder", default="adder")
    args = parser.parse_args()
    check(args.project.resolve(), args.adder)
