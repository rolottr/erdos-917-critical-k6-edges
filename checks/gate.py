"""Recompute the finite packets in isolation and reject planted faults."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent


def run(*args, expected=0):
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode != expected:
        raise RuntimeError(f"{args} returned {proc.returncode}, expected {expected}\n{proc.stdout}")
    return proc.stdout.strip()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def packet_tests(tmp):
    for name, marker in [
        ("component", "block inequality"),
        ("matched", "cross budget"),
        ("overlap", "('witness cost'"),
        ("fibers", "('unforced root'"),
    ]:
        packet = root / name
        verifier = tmp / "verify.py"
        shutil.copyfile(packet / "verify.py", verifier)
        negative = run(sys.executable, verifier, "--self-test", expected=10)
        require(negative.startswith("VIOLATION: " + marker), negative)
        require(run(sys.executable, verifier, "--control") == "CONTROL_OK", name)
        print(name, "rejected", negative, "and passed control")
        output = tmp / "constants.json"
        output.unlink(missing_ok=True)
        print(run(sys.executable, verifier))
        require(output.read_bytes() == (packet / "constants.json").read_bytes(), name)

    packet = root / "compute"
    verifier = packet / "verify_917_compute.py"
    tests = run(sys.executable, verifier, "--self-test")
    tags = ["block_induction", "c_confinement_planted", "k1st_identity", "t5_2k2", "lmy_t4_thresh"]
    require(tests.count("VIOLATION:") == len(tags) and tests.endswith("CONTROL_OK"), tests)
    for tag in tags:
        require(f"VIOLATION: [{tag}]" in tests, tests)
    print(tests)
    output = tmp / "compute.json"
    print(run(sys.executable, verifier, "--write-constants", output))
    require(output.read_bytes() == (packet / "constants.json").read_bytes(), "compute drift")


def independent_tests(tmp):
    packet = root / "r1"
    verifier = packet / "verify_917_r1.py"
    print(run(sys.executable, verifier, "--self-test"))
    print(run(sys.executable, verifier))
    reference = json.loads(run(sys.executable, verifier, "--canonical"))
    cpp = packet / "917_r1_independent.cpp"
    binary = tmp / "independent"
    run("g++", "-std=c++20", "-O2", cpp, "-o", binary)
    require(json.loads(run(binary)) == reference, "C++ and Python disagree")
    print("C++ and Python agree on the complete canonical output")

    changed = tmp / "fault.cpp"
    original = cpp.read_text()
    condition = "52*difference >= 144*t*t"
    require(original.count(condition) == 1, "missing scalar comparison")
    changed.write_text(original.replace(condition, "51*difference >= 144*t*t"))
    run("g++", "-std=c++20", "-O2", changed, "-o", tmp / "fault")
    negative = run(tmp / "fault", expected=1)
    require(negative.endswith("comparison invariant failed"), negative)
    print("C++ rejected the tightened scalar bound")

    dag = packet / "917_r1_dag.py"
    print(run(sys.executable, dag).splitlines()[-1])
    shutil.copyfile(dag, tmp / dag.name)
    graph = packet / "dependencies.tsv"
    (tmp / graph.name).write_text(graph.read_text().replace("\tL,U\n", "\tL,U,Y\n"))
    negative = run(sys.executable, tmp / dag.name, expected=1)
    require("ValueError: failed or finite premise" in negative, negative)
    print("DAG checker rejected a failed premise")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        packet_tests(Path(work))
        independent_tests(Path(work))
    print("Gate-0 passed")
