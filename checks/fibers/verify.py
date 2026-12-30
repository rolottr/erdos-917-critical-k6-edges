from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import sys


CONTROL = {"n":5,"D":[[0,1],[0,2],[1,2]],"F":[[1,4],[2,4]],"states":[[[0,1,4,4,4,4],[2,2,2,0,2,2],[3,3,3,3,3,3],[4,4,4,4,4,4],[4,4,4,2,4,1]],[[0,1,4,4,4,4],[3,3,3,3,3,3],[2,2,2,0,2,2],[4,4,4,4,4,4],[4,4,4,2,4,1]],[[3,4,4,4,4,4],[0,1,1,1,1,1],[2,2,2,0,2,2],[4,4,4,4,4,4],[1,4,3,2,4,3]]]}


def require(ok, case):
    if not ok:
        print("VIOLATION:", case, file=sys.stderr)
        raise SystemExit(10)


def proper(edges, state):
    return all(state[i] != state[j] for i, j in edges)


def path(edges, root, marked, row, column):
    seen = {root}
    todo = [root]
    while todo:
        i = todo.pop()
        if row[i] != column[i]:
            return True
        for u, v in edges:
            if v == i:
                u, v = v, u
            if u == i and v not in seen and marked[v] == row[i]:
                seen.add(v)
                todo.append(v)
    return False


def forced(edges, root, marked, row, column):
    lists = [{m, r} & {m, c} for m, r, c in zip(marked, row, column)]
    lists[root].discard(0)
    return not any(proper(edges, z) for z in product(*lists))


def sample(broken):
    d = CONTROL["D"]
    f = [] if broken else CONTROL["F"]
    for (a, b), matrix in zip(d, CONTROL["states"]):
        states = list(zip(*matrix))
        for state in states:
            require(proper(f, state), ("fiber conflict", a, b, state))
        for i, j in d:
            for r, s in product(range(6), repeat=2):
                equal = matrix[i][r] == matrix[j][s]
                require(equal == ((i, j, r, s) == (a, b, 0, 3)), ("join", i, j, r, s))
        for root, k in [(a, 0), (b, 3)]:
            triple = states[k:k+3]
            require(triple[0][root] == 0, ("mark", root))
            require(forced(f, root, *triple), ("unforced root", a, b, root))
            require(path(f, root, *triple), ("no path", a, b, root))


def enumerate_cases():
    count = 0
    for n in range(1, 4):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            f = [e for k, e in enumerate(pairs) if mask & (1 << k)]
            states = [s for s in product(range(3), repeat=n) if proper(f, s)]
            for root in range(n):
                base = [s for s in states if s[root] != 0]
                for mark in states:
                    if mark[root] != 0:
                        continue
                    for row, col in product(base, repeat=2):
                        check = forced(f, root, mark, row, col)
                        require(check == path(f, root, mark, row, col),
                                (f, root, mark, row, col))
                        count += 1
    return count


def main():
    sample("--self-test" in sys.argv)
    if "--control" in sys.argv:
        print("CONTROL_OK")
        return
    total = enumerate_cases()
    script = Path(__file__)
    table = {"script": script.name, "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
             "constants": {"cases": total}}
    print("path cases", total)
    script.with_name("constants.json").write_text(json.dumps(table, indent=2) + "\n")


if __name__ == "__main__":
    main()
