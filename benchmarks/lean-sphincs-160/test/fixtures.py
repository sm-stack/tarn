"""Recreate the ABI calls in upstream test order from a pinned checkout."""
import re
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
evm = Path(sys.argv[1]) / "evm"
assert (evm / "src/LeanSphincs.sol").read_bytes() == (here / "LeanSphincs.sol").read_bytes()
source = (evm / "test/LeanSphincs.t.sol").read_text()
calls = []
for name, body in re.findall(r"function test_python_(\w+)\(.*?\{([^}]+)", source, re.S):
    words = re.findall(r"0x([a-f0-9]{64})", body)
    sig = bytes.fromhex(re.search(r'hex"([a-f0-9]+)"', body)[1])
    assert len(words) == 4 and len(sig) == 6772, name
    assert ("check(" in body) == (len(calls) < 10), name
    head = bytes.fromhex("f2fd7e98" + "".join(words)) + (160).to_bytes(32, "big")
    calls.append(head + len(sig).to_bytes(32, "big") + sig + bytes(12))
assert len(calls) == 37
(here / "vectors.bin").write_bytes(b"".join(calls))

# The first valid signature and the first invalid digit sum in the pinned corpus.
fixtures = here.parent / "fixtures"
fixtures.mkdir(exist_ok=True)
(fixtures / "key0_0.bin").write_bytes(calls[0])
(fixtures / "sum_below_layer0.bin").write_bytes(calls[10])
