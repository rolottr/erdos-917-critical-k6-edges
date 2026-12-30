"""Audit every explicit named theorem or lemma in the two pinned source files."""
from pathlib import Path
import re
import subprocess
import tempfile


def names(path):
    stack = []
    for line in path.read_text().splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            if stack.pop() != line.split()[1]:
                raise ValueError(f"unmatched namespace in {path}")
        match = re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) (\S+)", line)
        if match:
            yield ".".join([*stack, match[1]])
    if stack:
        raise ValueError(f"unclosed namespace in {path}")


def main():
    declarations = []
    for path in (Path("Shore.lean"), Path("Reduction.lean")):
        found = list(names(path))
        if len(found) != {"Shore.lean": 68, "Reduction.lean": 49}[path.name]:
            raise ValueError(f"unexpected declaration count in {path}")
        print(path, len(found), "explicit theorems and lemmas", flush=True)
        declarations.extend(found)
    if len(set(declarations)) != len(declarations) or not {
        "Shore.restricted_bound", "Shore.anchored_bound", "Shore.matched_bound",
        "Shore.pivot_cost", "Erdos917.lower_all", "Erdos917.construction_matches",
        "Erdos917.upper_iff", "Erdos917.reduced_iff",
    }.issubset(declarations):
        raise ValueError("unexpected theorem list")
    with tempfile.TemporaryDirectory() as work:
        audit = Path(work) / "Audit.lean"
        audit.write_text("import Reduction\n" + "".join(
            f"#print axioms {name}\n" for name in declarations))
        result = subprocess.run(["lake", "env", "lean", str(audit)], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="")
        result.check_returncode()
    rows = result.stdout.splitlines()
    if len(rows) != len(declarations):
        raise ValueError("missing or unexpected audit lines")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, row in zip(declarations, rows):
        if row == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", row)
        if not match or match[1] != name or not set(match[2].split(", ")) <= allowed:
            raise ValueError(row)
    print(f"Audited {len(rows)} declarations")


if __name__ == "__main__":
    main()
