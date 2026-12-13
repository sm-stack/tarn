"""Stage or compare the Lean import closure of one certified entry."""

import re
import sys
from pathlib import Path

sources = Path(__file__).resolve().parent


def project(name, entry):
    files = {}

    def visit(module):
        if module in files:
            return
        text = (sources / f"{module}.lean").read_text()
        files[module] = text
        for dep in re.findall(r"^import (\S+)$", text, re.MULTILINE):
            if dep != "Adder.Prelude":
                visit(dep)

    main = entry.removeprefix("verify")
    visit(main)
    files["Main"] = files.pop(main)
    # Preserve arithmetic while choosing shared code boundaries per project.
    if "Extension" in files and "Transcript" not in files:
        ext = files["Extension"].replace("def minus ", "@[plain_fn] def minus ")
        if name == "fractions":
            ext = ext.replace("@[plain_fn] def mul ", "def mul ")
        else:
            ext = ext.replace("def plus ", "@[plain_fn] def plus ")
        files["Extension"] = ext
    if name == "challenge":
        files["Transcript"] = files["Transcript"].replace(
            "@[plain_fn] def squeeze ", "def squeeze "
        )
    return files


def main():
    action, root, *selected = sys.argv[1:]
    if action not in ("stage", "check"):
        raise ValueError("expected stage or check")
    rows = (sources / "modules.txt").read_text().splitlines()
    for row in rows:
        name, entry, _ = row.split()
        if selected and name not in selected:
            continue
        src = Path(root) / name / "src"
        for module, text in project(name, entry).items():
            target = src / f"{module}.lean"
            if action == "stage":
                src.mkdir(parents=True, exist_ok=True)
                target.write_text(text)
            elif not target.exists() or target.read_text() != text:
                raise ValueError(f"stale source {target}, run replay.sh {name}")


if __name__ == "__main__":
    main()
