"""Run after tarn build. Check zero fill, bounds failure, and fixed turns."""
from pathlib import Path
from subprocess import check_output

fixture = Path(__file__).resolve().parent
runner = fixture.parents[2] / "target/release/evmrun"


def words(*args):
    return "".join(f"{n:064x}" for n in args)


def call(selector, *args):
    return check_output([runner, "call", fixture / "out/Witness.hex", selector + words(*args)], text=True)


for index in range(4):
    cells = [0] * 4
    cells[index] = 9
    answer = call("7d0e1750", index, 9)
    assert answer.startswith("ret=" + words(32, 4, *cells) + " ") and "err=none" in answer, answer
failed = call("7d0e1750", 4, 9)
assert "err=execution reverted" in failed and failed.startswith("ret=4e487b71" + words(50)), failed
for x in (0, 9, 2**256 - 1):
    answer = call("83d1f1aa", x)
    assert answer.startswith("ret=" + words((8*x + 4) % 2**256) + " ") and "err=none" in answer, answer
for x, y in [(0, 3), (7, 4), (2**256 - 1, 0)]:
    answer = call("e81cf24c", x, y)
    assert answer.startswith("ret=" + words(y, x) + " ") and "err=none" in answer, answer
for data in [(7,), tuple(range(1, 10)), (2**256 - 1,) * 9]:
    for selector, total in [("188b85b4", data[0] + sum(data[:8])), ("621c5062", sum(data))]:
        answer = call(selector, *data)
        assert answer.startswith("ret=" + words(total % 2**256) + " ") and "err=none" in answer, answer

graph = (fixture / "out/Witness.graph").read_text()
assert graph.count("effect ZeroWords ") == 1, "only setCell needs an allocation"
assert "effect Peek " not in graph, "replaceCells still reads memory"
_, *turns = graph.split("effect Head ")
assert len(turns) == 2, "only the two strided loops should remain"
for turn in turns:
    body, _ = turn.split("effect Next ", 1)
    assert "read " in body and "wmul " not in body, body
