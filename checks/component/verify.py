import hashlib
import itertools
import json
from pathlib import Path
import sys

SCALE = 4


def need(ok, msg):
    if not ok:
        print(f"VIOLATION: {msg}", file=sys.stderr)
        raise SystemExit(10)


def connected(adj, skip=None):
    todo = set(range(len(adj)))
    todo.discard(skip)
    if not todo:
        return True
    stack = [todo.pop()]
    while stack:
        neighbors = adj[stack.pop()] & todo
        todo -= neighbors
        stack.extend(neighbors)
    return not todo


def verify_component(p, q, mask, penalty=4):
    n = p + q
    adj = [set() for _ in range(n)]
    for i, j in itertools.product(range(p), range(q)):
        if mask & (1 << (i*q+j)):
            adj[i].add(j+p)
            adj[j+p].add(i)
    if not connected(adj):
        return 0
    terminals = [x for x in range(n) if connected(adj, x)]
    a = sum(x < p for x in terminals)
    k = len(terminals)
    b = k-a
    edges = sum(len(s) for s in adj[:p])
    need(k >= 2, f"terminal count at {p},{q},{mask}")
    need(SCALE*edges <= k*k+penalty*(n-k), f"block inequality at {p},{q},{mask}")
    holes = a*(a-1)+b*(b-1)
    need(2*edges <= holes+2*n, f"missing edges at {p},{q},{mask}")
    return 1


def main():
    if "--self-test" in sys.argv:
        verify_component(1, 2, 3, 3)
        return
    if "--control" in sys.argv:
        need(verify_component(1, 2, 3) == 1, "control path")
        print("CONTROL_OK")
        return
    checked = 0
    for n in range(2, 9):
        for p in range(1, n//2+1):
            q = n-p
            for mask in range(1 << (p*q)):
                checked += verify_component(p, q, mask)
    for n in [11, 12, 13, 14, 99, 100, 10001, 10**9, 10**9+1]:
        t = n-5*(n%2)
        a = 2*((t-6)//4)+3
        b = t-a
        m = a*b+t+14*(n%2)
        need(a%2 == b%2 == 1 and min(a,b) >= 3, f"cycles at {n}")
        need(SCALE*m + 6*n >= n*n+57, f"lower transfer at {n}")
        for r in [0, 1, n//2, (n+1)//2, n]:
            for gap in [0, 1, n-r]:
                need(4*r*(n-r)+2*gap*(n-r)+4*r <= n*n+2*gap*n+4*n,
                     f"upper transfer at {n},{r},{gap}")
    script = Path(__file__)
    coeff = 1
    print(f"coefficient = {coeff}/{SCALE} = {coeff/SCALE:.6f}")
    print(json.dumps({"connected":checked, "largest_order":8}, sort_keys=True))
    constants = {"script":script.name, "script_sha256":hashlib.sha256(script.read_bytes()).hexdigest(),
                 "constants":{"scale":SCALE,"checked":checked}}
    script.with_name("constants.json").write_text(json.dumps(constants, indent=2)+"\n")


if __name__ == "__main__":
    main()
