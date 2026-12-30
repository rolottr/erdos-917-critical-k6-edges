#!/usr/bin/env python3
"""Finite tests of the 917(ii) reduction, using exact arithmetic throughout."""
import argparse
import hashlib
import itertools
import json
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path


class Violation(ValueError):
    pass


def require(test, message):
    if not test:
        raise Violation(message)


def orders():
    return [6, 8, 10] + list(range(11, 18))


def build(n):
    m = n if n % 2 == 0 else n - 5
    p = m // 2 - (m // 2 + 1) % 2
    edges = {(i, j) for i in range(p) for j in range(p, m)}
    for cycle in [list(range(p)), list(range(p, m))]:
        for x, y in zip(cycle, cycle[1:] + cycle[:1]):
            edges.add(tuple(sorted((x, y))))
    if m != n:
        edges.remove((0, 1))
        edges.update(itertools.combinations([0] + list(range(m, n)), 2))
        edges.remove((0, m))
        edges.add((1, m))
    return edges


def can_color(n, edges, colors):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    order = sorted(range(n), key=lambda x: -len(adj[x]))
    assigned = [-1] * n

    def go(i, used):
        if i == n:
            return True
        x = order[i]
        banned = {assigned[z] for z in adj[x]}
        for k in range(min(colors, used + 1)):
            if k not in banned:
                assigned[x] = k
                if go(i + 1, max(used, k + 1)):
                    return True
        assigned[x] = -1
        return False

    return go(0, 0)


def critical(n, edges):
    require(not can_color(n, edges, 5), "five-colorable graph")
    require(can_color(n, edges, 6), "no six-coloring")
    require(all(can_color(n, edges - {e}, 5) for e in edges), "edge deletion")
    require(all(can_color(n, {e for e in edges if v not in e}, 5)
                for v in range(n)), "vertex deletion")
    return [n, sorted(edges), len(edges), n, True]


def arithmetic(n):
    m = n - 5 * (n % 2)
    a = m // 2 - int(m % 4 == 0)
    b = m - a
    require(a >= 3 and a % 2 and b % 2 and abs(a - b) <= 2, "odd factors")
    edges = a*b + m + 14*(n % 2)
    require(n*n - 6*n <= 4*edges <= n*n + 4*n, "linear error")
    return edges


def connected(vertices, edges):
    seen = {min(vertices)}
    while True:
        new = seen | {x for e in edges if seen.intersection(e) for x in e if x in vertices}
        if new == seen:
            return seen == vertices
        seen = new


def local_rule(allow_cut=False):
    vertices = set(range(6))
    pairs = list(itertools.product(range(3), range(3, 6)))
    connected_count = noncut = cut_faults = 0
    for mask in range(512):
        edges = [e for k, e in enumerate(pairs) if mask >> k & 1]
        if not connected(vertices, edges):
            continue
        connected_count += 1
        for c in vertices:
            rest = vertices - {c}
            intact = connected(rest, edges)
            noncut += int(intact)
            shore = {x for x in rest if (x < 3) == (c < 3)}
            for bits in itertools.product(range(2), repeat=5):
                paint = dict(zip(sorted(rest), bits))
                if any(c not in e and paint[e[0]] == paint[e[1]] for e in edges):
                    continue
                split = len({paint[x] for x in shore}) > 1
                cut_faults += int(split)
                if intact or allow_cut:
                    require(not split, "split shore after deletion")
                    color = paint[min(shore)]
                    require(all(paint[x] == color for x in shore), "witness exclusion")
                    require(all(paint[x] != color for x in rest - shore), "inside blocker")
    require(cut_faults > 0, "cut-vertex test did not discriminate")
    return [connected_count, noncut, cut_faults]


def path_test():
    vertices = set(range(4))
    traces = [{x for x in vertices if mask >> x & 1} for mask in range(16)]
    total = doubled = 0
    for g in range(16):
        edges = [(i, j+2) for i in range(2) for j in range(2) if g >> (2*i+j) & 1]
        reach = {}
        for banned in (None, 0, 1, 2, 3):
            reach[banned] = {(i, i) for i in vertices if i != banned}
            for i, j in edges:
                if banned not in (i, j):
                    reach[banned].update([(i, j), (j, i)])
            for k in vertices:
                reach[banned].update([(i, j) for i in vertices for j in vertices
                                      if (i, k) in reach[banned] and (k, j) in reach[banned]])
        for a, b in itertools.product(traces, repeat=2):
            def good(t):
                return all(i//2 == j//2 or (i, j) not in reach[None] for i in t for j in t)

            if not good(a):
                continue
            for sign in (0, 1):
                pairs = {(i, j) for i in a for j in b if i//2 ^ j//2 == sign}
                if not pairs.intersection(reach[None]):
                    continue
                def targets(t):
                    return [c for c in sorted(t) if not pairs.intersection(reach[c])]

                first = targets(a)
                require(len(first) <= 1, "two first contacts")
                if not first:
                    continue
                total += 1
                if not good(b):
                    continue
                last = targets(b)
                if not last:
                    continue
                doubled += 1
                c, d = first[0], last[0]
                comp = {x for x in vertices if (c, x) in reach[None]}
                require(d in comp, "distinct path components")
                for root in comp:
                    dist = {root: 0}
                    for step in range(1, 4):
                        for i, j in edges:
                            if i in dist:
                                dist[j] = min(dist.get(j, 5), dist[i]+1)
                            if j in dist:
                                dist[i] = min(dist.get(i, 5), dist[j]+1)
                    for t, x in [(a, c), (b, d)]:
                        if all(dist[x] < dist[z] for z in comp & t - {x}):
                            break
                    else:
                        raise Violation("no unique closest contact")
    return [total, doubled]


def gap(t, u, v, b, claim):
    # All four arguments are unnormalized counts. Work in units of 48*t^2.
    s_edges = 16*t*t if 3*b <= t else 48*b*(t-b) + 12*(t-b)**2
    rest = min(3*u*u, 12*(u-v)**2)
    slack = 24*t*t - s_edges - 24*b*b - rest + 12*(u-t)**2
    require(slack * claim.denominator >= 48*t*t * claim.numerator,
            "overstated reserve")
    return slack


def check_bounds():
    floor = F(1, 52)
    case_count = 0
    low = None
    t = 26
    for b in range(t + 1):
        for u in range(max(t, 2*b), 3*t+1):
            for v in range(2*b, u+1):
                value = gap(t, u, v, b, floor)
                low = value if low is None else min(low, value)
                case_count += 1
    reserve = F(low, 48*t*t)
    require(reserve == floor, "equality case absent")
    for t in (3, 17, 1000, 10**6, 10**12):
        for b in {0, t//3, t//3+1, 5*t//13, t//2, (t+1)//2, t}:
            for u in {max(2*b, t), max(2*b, 4*t//3), max(t, 4*b), 100*t}:
                for v in {2*b, max(2*b, u//2), u}:
                    gap(t, u, v, b, floor)
                    case_count += 1
    amount = F(1, 128)
    net = reserve - 2*amount - amount**2/2
    require(net > 0, "lost strict gap")
    return case_count, reserve, net


def calibration(name):
    if name == 'edge':
        critical(6, build(6) - {(0, 1)})
    elif name == 'cut':
        local_rule(True)
    elif name == 'margin':
        gap(13, 20, 10, 5, F(1, 51))
    else:
        critical(6, build(6))
        local_rule()
        gap(13, 20, 10, 5, F(1, 52))
        print("CONTROL_OK")


def self_test():
    for name in ('edge', 'cut', 'margin', 'control'):
        child = subprocess.run([sys.executable, __file__, '--case', name],
                               capture_output=True, text=True, timeout=5)
        ok = name == 'control'
        require(child.returncode == (0 if ok else 10), name + " exit")
        require(child.stdout.startswith("CONTROL_OK" if ok else "VIOLATION: " + name),
                name + " marker")
        print(name, "exit", child.returncode, child.stdout.strip())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--case', choices=['edge', 'cut', 'margin', 'control'])
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--write-constants', action='store_true')
    parser.add_argument('--canonical', action='store_true')
    args = parser.parse_args()
    if args.case:
        try:
            calibration(args.case)
        except Violation as exc:
            print("VIOLATION:", args.case, exc)
            return 10
        return 0
    if args.self_test:
        self_test()
        return 0
    graphs = [critical(n, build(n)) for n in orders()]
    for n, edges, *_ in graphs:
        require(arithmetic(n) == len(edges), "construction size")
    probes = [arithmetic(10**k+i) for k in (2, 4, 8, 12) for i in range(4)]
    local = local_rule()
    paths = path_test()
    count, reserve, net = check_bounds()
    if args.canonical:
        print(json.dumps([graphs, probes, local, paths, count, str(reserve), str(net)]))
        return 0
    constants = dict(orders=', '.join(map(str, orders())), connected=local[0],
                     noncut=local[1], splits=local[2], directed=paths[0], mutual=paths[1], probes=count,
                     reserve=str(reserve), net=str(net), budget='1/128')
    path = Path(__file__)
    manifest = dict(script=path.name, script_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                    constants=constants)
    dest = path.with_name('constants.json')
    if args.write_constants:
        dest.write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')
    else:
        require(json.loads(dest.read_text()) == manifest, "manifest drift")
    print("order and size", [(g[0], g[2]) for g in graphs])
    print("local tests", local, "path tests", paths, "scalar tests", count)
    print("reserve %s (~%.9f), net %s (~%.9f)" % (reserve, float(reserve), net, float(net)))
    print("PASS finite checks only")
    return 0


if __name__ == '__main__':
    sys.exit(main())
