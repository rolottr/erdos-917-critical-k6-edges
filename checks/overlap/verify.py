from itertools import product
import hashlib
import json
from pathlib import Path
import sys


def require(ok, case):
    if not ok:
        print("VIOLATION:", case, file=sys.stderr)
        raise SystemExit(10)


def charge(w, s, mask, penalty=0):
    tips = set()
    for c in range(s):
        for side in range(2):
            neighbors = [i for i in range(side, w, 2) if mask & (1 << (w*c+i))]
            if len(neighbors) == 1:
                tips.add(neighbors[0])
    lhs = w*len(tips) + 2*bin(mask).count("1")
    require(lhs <= 2*w*(s+1)-penalty, ("witness cost", w, s, mask, penalty))


def pairs():
    count = 0
    for u in range(2, 9, 2):
        for p,q in product(range(1,1<<u,2),repeat=2):
            if 2*(bin(p).count("1")+bin(q).count("1")) <= 3*u+2:
                continue
            common = p & q & ~1
            require(any((common >> i) & 3 == 3 for i in range(0,u,2)), (u,p,q))
            count += 1
    return count


def colors():
    count = 0
    for x,a,b,i,j,q in product(range(5), repeat=6):
        if len({x,a,b,i,j}) != 5 or q in {x,i,j}:
            continue
        require(q in {a,b}, (x,a,b,i,j,q))
        count += 1
    return count


def main():
    if "--self-test" in sys.argv:
        charge(2,1,3,1)
        return
    if "--control" in sys.argv:
        charge(2,1,3)
        print("CONTROL_OK")
        return
    count = 0
    for w in range(2,9,2):
        for s in range(1, min(5,16//w)+1):
            for mask in range(1 << (s*w)):
                charge(w,s,mask)
                count += 1
    script = Path(__file__)
    table = {"script":script.name,"script_sha256":hashlib.sha256(script.read_bytes()).hexdigest(),
             "constants":{"masks":count,"pairs":pairs(),"labels":colors()}}
    print(json.dumps(table["constants"],sort_keys=True))
    script.with_name("constants.json").write_text(json.dumps(table,indent=2)+"\n")


if __name__ == "__main__":
    main()
