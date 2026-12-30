"""Exercise the nine requested closed calls against the generated runtime."""
from hashlib import sha256
from pathlib import Path
from subprocess import check_output

fixture = Path(__file__).resolve().parent
runner = fixture.parents[2] / "target/release/evmrun"


def words(*args):
    return "".join(f"{n:064x}" for n in args)


def check(selector, args, expected):
    result = check_output(
        [runner, "call", fixture / "out/Witness.hex", selector + words(*args)], text=True
    )
    error = "none" if expected is not None else "execution reverted"
    assert f"err={error}" in result and result.startswith(f"ret={expected or ''} "), result


check("07283091", [0], sha256(bytes(32)).hexdigest())
check("8753367f", [0], words(0))
check("3bb2bcd0", [42, 2**256 - 1], words(42, 2**256 - 1))
check("cde62483", [1, 2, 0, 0], words(1, 2))
check("a804c77d", [1, 2, 1], words(1, 2))
check("9f4b9fa0", [32, 0], words(1))
# 2^5 modulo 257 with a 64-byte modulus. Keep the leading zero word.
check("ce53b77e", [32, 224, 32, 32, 64, 2, 5, 0, 257], words(0, 32))
check("f4d7bc0b", [0], "00" * 12 + "d1a70126ff7a149ca6f9b638db084480440ff842")
check("2aa6d351", [0, 0, 0, 0], words(0))
# A malformed point makes STATICCALL fail, so the method must revert.
check("cde62483", [1, 1, 0, 0], None)
