import hashlib
import itertools
import json
from pathlib import Path
import sys

SCALE = 4


def require(ok, context):
    if not ok:
        print(f"VIOLATION: {context}", file=sys.stderr)
        raise SystemExit(10)


def reach(adj, root, skip=-1):
    seen = {root}
    todo = [root]
    while todo:
        for x in adj[todo.pop()]:
            if x not in seen and x != skip:
                seen.add(x)
                todo.append(x)
    return seen


def check_graph(m, k, mask):
    n = 2*m+k
    adj = [set() for _ in range(n)]
    for i, j in itertools.product(range(m+k), range(m)):
        u = 2*i if i < m else i+m
        v = 2*j+1
        if i == j or (mask & 1):
            adj[u].add(v)
            adj[v].add(u)
        if i != j:
            mask >>= 1
    if any(len(adj[i]) < 2 for i in range(2*m,n)):
        return 0
    for p in range(2*m,n):
        C = reach(adj,p)
        tips = {r for r in C if r < 2*m and r%2 == 0 and reach(adj,p,r) == C-{r}}
        used = set()
        for x in adj[p]:
            branch = C - reach(adj,p,x-1)
            require(len((branch & tips) - used) > 0, (m,k,p,x))
            require(not (branch & used), (m,k,p,x,"collision"))
            used.update(branch)
    return 1


def mixed():
    adj = [set() for _ in range(11)]
    for arm in [1,6]:
        path = [0,*range(arm,arm+5)]
        for u,v in zip(path,path[1:]):
            adj[u].add(v)
            adj[v].add(u)
    extra = {0,3,8}
    left = {0,2,4,7,9}
    matched = set(range(11))-extra
    require(all(len(adj[z] & matched) == 2 for z in extra), "mixed degree")
    tips = {z for z in matched if len(reach(adj,0,z)) == 10}
    require(tips == {5,10} and not (tips & left), "parity counterexample")
    regions = [set(range(11)) - reach(adj,0,r) for r in [2,7]]
    require(not (regions[0] & regions[1]), "mixed overlap")
    for D in regions:
        require(len(D & extra) == 1 and len(D & matched) >= 2, "mixed size")
        require(adj[next(iter(D & extra))] <= D, "mixed separator")
    print("mixed parity counterexample and size check passed")


def budget(a, b, c, penalty=0):
    def peak(i):
        t = min(i,(i+c)//2)
        return t*(i+c-t)
    gap = (a+b+c)**2 - penalty - SCALE*(peak(a)+peak(b))
    require(gap >= 0, f"cross budget {a},{b},{c} gap={gap}")
    return gap


def main():
    if "--self-test" in sys.argv:
        budget(1,1,2,1)
        return
    if "--control" in sys.argv:
        budget(1,1,2)
        print("CONTROL_OK")
        return
    mixed()
    count = 0
    for m,k in [(2,1),(2,2),(3,1),(3,2),(3,3),(4,1)]:
        for mask in range(1 << (m*(m-1)+m*k)):
            count += check_graph(m,k,mask)
    nums = list(range(32)) + [100, 101, 1000001, 10**12]
    for a,b,c in itertools.product(nums, repeat=3):
        budget(a,b,c)
    print(f"peak scale {1}/{SCALE} = {1/SCALE:.6f}")
    print(json.dumps({"connected_or_disconnected":count,"budget_count":len(nums)**3},sort_keys=True))
    script = Path(__file__)
    table = {"script":script.name,"script_sha256":hashlib.sha256(script.read_bytes()).hexdigest(),
             "constants":{"graphs":count,"triples":len(nums)**3}}
    script.with_name("constants.json").write_text(json.dumps(table,indent=2)+"\n")


if __name__ == "__main__":
    main()
