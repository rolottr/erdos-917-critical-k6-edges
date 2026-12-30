"""Generate Reduction.lean from immutable upstream blobs and the local proof."""
import hashlib
from pathlib import Path
from urllib.request import urlopen

here = Path(__file__).resolve().parent
fc = "google-deepmind/formal-conjectures/76f286544b817c59272a68fb4486470e08c4ffa2"
con = "Conrules/Erdos-917/5589c73e26ea3f53514afbcf3999c21dc71a0ed1"
sources = {}


def read(path, expected):
    with urlopen("https://raw.githubusercontent.com/" + path, timeout=60) as response:
        raw = response.read()
    blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if blob != expected:
        raise ValueError(f"{path} expected blob {expected}, got {blob}")
    return raw.decode().splitlines()


def lines(ls, a, b):
    return "\n".join(ls[a - 1:b]) + "\n"


up = read(fc + "/FormalConjectures/ErdosProblems/917.lean", "2cf3154a49bf4de3313d3ed87ee91093f3350264")
color = read(fc + "/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean",
             "3ce8c26055b12317734e39ff355b81156cddf553")
for row in (here/"conrules.tsv").read_text().splitlines():
    name, blob = row.split()
    sources[name] = read(con + f"/Erdos917/{name}.lean", blob)

def body(name):
    text = "\n".join(line for line in sources[name] if not line.startswith("import ")) + "\n"
    if name == "OddCycle":
        text = text.replace("cycleGraph.tricoloring _ (by omega)", "cycleGraph.tricoloring _")
    return text


parts = ["""import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Order.Minimal
import Mathlib.Combinatorics.SimpleGraph.Subgraph""", "import Shore",
         body("Critical"), lines(sources["Core"], 5, 85), "end Erdos917",
         lines(sources["NarrowTrim"], 12, 16), lines(sources["NarrowTrim"], 27, 33), "end Erdos917",
         lines(sources["ArcCount"], 10, 20), lines(sources["ArcCount"], 26, 33), "end Erdos917"]
parts += [body(name) for name in ("JoinColors", "OddCycle", "JoinCritical", "OreAttach",
                                  "ConstructionCount", "SixMaximum")]
target, sep, _ = up[120].partition(" := by")
if not sep or "erdos_917.parts.ii :" not in up[119]:
    raise ValueError("unexpected upstream declaration")
parts += [lines(color, 1, 15), "section", lines(color, 28, 30), lines(color, 57, 83),
          "end SimpleGraph\nend", lines(up, 1, 15), lines(up, 46, 65),
          "def Target917 : Prop :=\n" + target, (here/"proof.lean.in").read_text()]

module = "\n\n".join(parts)
if hashlib.sha256(module.encode()).hexdigest() != "dc8a7fde41c86f534becf6e0a6d83c70e9476c25901b72f605876f0d899573a0":
    raise ValueError("generated Reduction.lean differs from the release digest")
dest = here.parent / "Reduction.lean"
dest.write_text(module)
print("Pinned declarations and part (ii) extracted from", fc)
