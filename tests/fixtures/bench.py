"""Reproduce the same-policy byte comparisons and Osaka execution measurements."""

import re
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXAMPLES = ROOT / "examples"
SHOWCASE = EXAMPLES / "highlevel"
ADDER = ROOT / "target/release/adder"
EVM = ROOT / "target/release/evmrun"


def words(*values):
    return "".join(f"{x:064x}" for x in values)


def measure(code, data):
    result = check_output([EVM, "call", code, data], text=True)
    ret, gas, err = result.split()
    assert err == "err=none", result
    return ret, int(gas.split("=")[1])


def compare(old, new, inputs, delta=lambda n: 0):
    sizes = [len(bytes.fromhex(path.read_text())) for path in (old, new)]
    print(f"{old.stem} → {new.stem} ({sizes[0]} → {sizes[1]} B)")
    for n, data in inputs:
        a, b = measure(old, data), measure(new, data)
        assert a[0] == b[0], (old, new, n)
        print(f"  {n:2}  {a[1]:5} → {b[1]:5}  {b[1] - a[1]:+}")
        assert b[1] - a[1] == delta(n), (old, new, n)


def compare_nominal(sums, paths):
    for before, after, name, inputs in [
        (SHOWCASE, "sum", "sum", sums),
        (SHOWCASE / "merklePath", "merkle", "verify", paths),
    ]:
        old, new = before / ".adder", HERE / "f5" / after / ".adder"
        for file in ["Export.graph", f"out/{name}.hex"]:
            assert (old / file).read_bytes() == (new / file).read_bytes(), file
        compare(old / f"out/{name}.hex", new / f"out/{name}.hex", inputs)


def benchmark(out):
    run(["lake", "env", "lean", "--run", "Bench.lean", out], cwd=HERE, check=True)
    for name in ["sum", "sum-checked", "pair", "verify", "verify-checked"]:
        base = "calldata" if name.startswith("sum") else "merkle"
        original = EXAMPLES / base / "artifacts" / f"{name}.hex"
        run([ADDER, "lean", out / f"{name}.graph", out, name, "--turns", "16"], check=True)
        assert original.read_bytes() == (out / f"{name}.hex").read_bytes(), name

    for name in ["min", "manual", "inputs"]:
        run([ADDER, "lean", out / f"{name}.graph", out, name, "--turns", "16"], check=True)
    assert (out / "pair.hex").read_bytes() == (out / "inputs.hex").read_bytes()
    assert (out / "manual.hex").read_bytes() == (out / "min.hex").read_bytes()

    lengths = range(33)
    sums = [(n, "0194db8e" + words(32, n, *range(n))) for n in lengths]
    paths = [(n, "5a9a49c7" + words(96, 7, 9, n, *range(n))) for n in lengths]
    pairs = [(i, "00000000" + words(a, b)) for i, (a, b) in enumerate([(9, 3), (3, 9), (3, 3)])]
    compare(out / "manual.hex", out / "min.hex", pairs)
    for name, inputs in [("sum", sums), ("verify", paths), ("pair", pairs)]:
        base = "calldata" if name == "sum" else "merkle"
        compare(EXAMPLES / base / "artifacts" / f"{name}.hex", out / f"{name}.hex", inputs)
    # Both project decoders reuse CALLDATASIZE for one gas less than DUP.
    compare(out / "sum-checked.hex", SHOWCASE / ".adder/out/sum.hex", sums, lambda n: 62)
    # The project layout saves one more swap per complete group of four.
    compare(out / "verify-checked.hex", SHOWCASE / "merklePath/.adder/out/verify.hex", paths,
            lambda n: 92 + 3 * (n % 4) - 3 * (n // 4))

    compare_nominal(sums, paths)

    # Use the same project search and workload for each imperative baseline.
    seeds = [(n, "00000000" + words(n)) for n in (1, 100)]
    packed = [(0, "00000000"), (1, words(11, *range(128))), (2, words(*([2**256 - 1] * 129)))]
    for subdir, entry, baseline, source, name, inputs in [
        ("combinators", "imperative", "imperative", HERE / "Imperative.lean", "combine", seeds),
        ("baby", "compute", "scalar", ROOT / "benchmarks/swar/BabyScalar.lean", "baby", packed),
    ]:
        project = out / baseline
        (project / "src").mkdir(parents=True)
        manifest = (SHOWCASE / subdir / "Adder.toml").read_text()
        manifest = manifest.replace('adder_path = "../../.."', f'adder_path = "{ROOT}"')
        manifest = re.sub(r'(?m)^entry = ".*"$', f'entry = "{entry}"', manifest)
        (project / "Adder.toml").write_text(manifest)
        (project / "src/Main.lean").write_bytes(source.read_bytes())
        run([ADDER, "build"], cwd=project, check=True)
        assert (project / ".adder/Export.graph").read_bytes() == (out / f"{baseline}.graph").read_bytes()
        code = Path(".adder/out") / f"{name}.hex"
        old, new = project / code, SHOWCASE / subdir / code
        assert old.read_bytes() == new.read_bytes(), name
        compare(old, new, inputs)


if __name__ == "__main__":
    scratch = ROOT / ".context/tmp"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch) as directory:
        benchmark(Path(directory))
