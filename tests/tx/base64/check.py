"""Compare the ordered Base64 runtime with the guarded build at 3c56eedc."""
from base64 import b64encode, urlsafe_b64encode
from pathlib import Path
from subprocess import check_output

root = Path(__file__).resolve().parents[3]
code = root / "benchmarks/solady/base64/out/Witness.hex"
lengths = (3, 30, 1024, 3000)


def word(n):
    return n.to_bytes(32, "big")


def dynamic(data):
    return word(len(data)) + data + bytes(-len(data) % 32)


def check(selector, flags, limits, decode=False):
    head = word(32 * (1 + len(flags))) + b"".join(map(word, flags))
    for n, limit in zip(lengths, limits, strict=True):
        data = bytes(i % 256 for i in range(n))
        answer = urlsafe_b64encode(data) if flags else b64encode(data)
        if len(flags) == 2:
            answer = answer.rstrip(b"=")
        if decode:
            data, answer = answer, data
        calldata = selector + (head + dynamic(data)).hex()
        out = check_output([root / "target/release/evmrun", "call", code, calldata], text=True)
        result = dict(item.split("=", 1) for item in out.split())
        gas = int(result["gas"])
        print(f"{selector} {n:4} bytes {gas:6} gas ({gas - limit:+})")
        if result["err"] != "none" or result["ret"] != (word(32) + dynamic(answer)).hex():
            raise SystemExit(f"Incorrect result for {selector} at {n} bytes")
        if gas > limit:
            raise SystemExit(f"Gas exceeded {limit} for {selector} at {n} bytes")


if len(bytes.fromhex(code.read_text())) > 2418:
    raise SystemExit("Base64 exceeds the guarded runtime size")
check("12496a1b", (), (933, 4891, 151003, 440611))
check("9979e52e", (1,), (1000, 5201, 160277, 467651))
check("fc4c4555", (1, 1), (1092, 5548, 170043, 496091))
check("49145c91", (), (1136, 5600, 171937, 501587), decode=True)
