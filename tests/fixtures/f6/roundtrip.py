"""Round-trip the built runtime through Foundry's ABI codec and Osaka revm."""

from pathlib import Path
from subprocess import check_output

HERE = Path(__file__).resolve().parent
EVM = HERE.parents[2] / "target/release/evmrun"
CODE = HERE / ".adder/out/mixed.hex"


def call(signature, *args):
    data = check_output(["cast", "calldata", signature, *args], text=True).strip()
    result = check_output([EVM, "call", CODE, data[2:]], text=True)
    ret, _, error = result.split()
    assert error == "err=none", result
    raw = ret.removeprefix("ret=")
    if signature.endswith("()"):
        assert raw == ""
        return
    return check_output(["cast", "abi-decode", signature, "0x" + raw], text=True).strip()


if __name__ == "__main__":
    assert call("next(uint256)(uint256)", "41") == "42"
    assert call("pair(uint256,uint256)(uint256,uint256)", "7", "8") == "15\n56"
    call("ping()()")
    digest = "0x" + "ff" * 32
    assert call("equal(bytes32,bytes32)(bool)", digest, digest) == "true"
    for n in [*range(9), 64]:
        words = str(list(range(n)))
        assert call("words(uint256[])(uint256[])", words) == words
    for n in [0, 5, 31, 32, 33, 64]:
        data = "0x" + bytes(range(n)).hex()
        assert call("echo(bytes)(bytes)", data) == data
    print("20 cast → revm → cast cases passed")
