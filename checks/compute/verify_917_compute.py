#!/usr/bin/env python3
"""Deterministic exact verifier for Erdős #917 (Part ii) compute results.

Pure Python 3 stdlib, exact integer/rational arithmetic (fractions.Fraction),
no bare asserts, no broad exception swallowing, direction-aware --self-test.

Five groups of finite tests and exact calculations:
  1. Seeded bipartite block and matched-branch samples.
  2. A 46-vertex obstruction to a restriction on witness locations.
     Only the 13 specified edge deletions are tested.
  3. An exact polynomial identity for the triangle-core inequality.
  4. A five-type filter and selected six-type colorings.
  5. A six-vertex graph census and rational tests of proposed parameters.
"""

import argparse
import hashlib
import itertools
import json
import os
import random
import sys
from fractions import Fraction

VIOLATION_EXIT_CODE = 10


def _fail(tag, detail):
    print("VIOLATION: [%s] %s" % (tag, detail))
    raise SystemExit(VIOLATION_EXIT_CODE)


# ---------------------------------------------------------------------------
# Claim 1: Leaf-block induction + Pure-U Parity-Preservation + A'_y counterex
# ---------------------------------------------------------------------------

def tarjan_articulation_points(n, adj):
    """Exact iterative/recursive Tarjan articulation points on 0..n-1."""
    disc = [-1] * n
    low = [0] * n
    parent = [-1] * n
    ap = [False] * n
    timer = [0]

    for start in range(n):
        if disc[start] != -1:
            continue
        # Iterative DFS to avoid recursion limits
        stack = [(start, iter(adj[start]), True)]
        root_children = 0
        while stack:
            u, it, entering = stack[-1]
            if entering:
                disc[u] = low[u] = timer[0]
                timer[0] += 1
                stack[-1] = (u, it, False)
            v = next(it, None)
            if v is not None:
                if disc[v] == -1:
                    parent[v] = u
                    if u == start:
                        root_children += 1
                    stack.append((v, iter(adj[v]), True))
                elif v != parent[u]:
                    if disc[v] < low[u]:
                        low[u] = disc[v]
            else:
                stack.pop()
                p = parent[u]
                if p != -1:
                    if low[u] < low[p]:
                        low[p] = low[u]
                    if p != start and low[u] >= disc[p]:
                        ap[p] = True
        if root_children > 1:
            ap[start] = True
    return {v for v in range(n) if ap[v]}


def verify_block_induction_and_pure_u(block_trials=200, pure_u_trials=200, tight_margin=0):
    """Verify 4*e(C) <= k(C)^2 + 4*|C| - 4 - tight_margin on deterministic bipartite
    block-cut trees, Pure-U Parity-Preservation on deterministic matched bipartite
    graphs, and exact quadratic counterexample 4h^2+2h > 3h^2 for h=1..10.
    """
    rng = random.Random(9172601)
    max_excess = -10**9
    checked_blocks = 0

    for _ in range(block_trials):
        # Build a connected bipartite block-cut tree from 1..7 blocks (bridges or K_{a,b})
        num_blocks = rng.randint(1, 7)
        side = [0]  # vertex 0 on side 0
        edges = set()
        for _b in range(num_blocks):
            attach = rng.randrange(len(side))
            s_att = side[attach]
            if rng.random() < 0.35:
                # Bridge
                nv = len(side)
                side.append(1 - s_att)
                edges.add((min(attach, nv), max(attach, nv)))
            else:
                # Bipartite block K_{a, b} (optionally sparse) attached at `attach`
                a_extra = rng.randint(1, 4)
                b_extra = rng.randint(1, 4)
                part_same = [attach]
                part_opp = []
                for _i in range(a_extra):
                    nv = len(side)
                    side.append(s_att)
                    part_same.append(nv)
                for _j in range(b_extra):
                    nv = len(side)
                    side.append(1 - s_att)
                    part_opp.append(nv)
                # Ensure 2-connected block via spanning cycle/complete bipartite
                for u in part_same:
                    for v in part_opp:
                        edges.add((min(u, v), max(u, v)))
        n = len(side)
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        aps = tarjan_articulation_points(n, adj)
        k_noncut = n - len(aps)
        e_cnt = len(edges)
        lhs = 4 * e_cnt
        rhs = k_noncut * k_noncut + 4 * n - 4 - tight_margin
        excess = lhs - rhs
        if excess > max_excess:
            max_excess = excess
        if lhs > rhs:
            _fail(
                "block_induction",
                "4*e(C)=%d > k(C)^2+4|C|-4-%d=%d (n=%d, k=%d, e=%d)"
                % (lhs, tight_margin, rhs, n, k_noncut, e_cnt),
            )
        checked_blocks += 1

    # Pure-U Parity-Preservation Lemma:
    # Given a connected bipartite graph H on even n=2m vertices with perfect matching
    # (2i, 2i+1) (2i on side 0, 2i+1 on side 1), for EVERY cut vertex x* on side 0
    # and EVERY distal connected component D of H - x* containing at least one matched
    # pair (all components not containing x*'s mate have whole matched pairs),
    # D MUST contain a side-0 vertex that is NOT an articulation point of H!
    checked_branches = 0
    for _ in range(pure_u_trials):
        m = rng.randint(4, 14)
        n = 2 * m
        # Build connected matched bipartite graph by gluing matched-pair blocks at side-0/1 cut verts
        edges = set((2 * i, 2 * i + 1) for i in range(m))
        # Build a spanning tree over the m matched pairs, then add extra cross-edges
        for i in range(1, m):
            p = rng.randrange(i)
            # Connect pair i to pair p across opposite sides
            if rng.random() < 0.5:
                edges.add((min(2 * p, 2 * i + 1), max(2 * p, 2 * i + 1)))
            else:
                edges.add((min(2 * p + 1, 2 * i), max(2 * p + 1, 2 * i)))
        # Add sparse random bipartite edges (still preserving cut vertices frequently)
        extra = rng.randint(0, m)
        for _e in range(extra):
            i = rng.randrange(m)
            j = rng.randrange(m)
            if i != j:
                u, v = 2 * i, 2 * j + 1
                edges.add((min(u, v), max(u, v)))
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        aps = tarjan_articulation_points(n, adj)
        for x_star in range(0, n, 2):
            if x_star not in aps:
                continue
            # Find connected components of H - x_star
            seen = {x_star}
            for v in range(n):
                if v in seen:
                    continue
                comp = []
                q = [v]
                seen.add(v)
                while q:
                    cur = q.pop()
                    comp.append(cur)
                    for nb in adj[cur]:
                        if nb not in seen:
                            seen.add(nb)
                            q.append(nb)
                # Distal branch = component NOT containing mate (x_star + 1)
                if (x_star + 1) in comp:
                    continue
                checked_branches += 1
                has_side0_noncut = any((u % 2 == 0) and (u not in aps) for u in comp)
                if not has_side0_noncut:
                    _fail(
                        "pure_u_parity",
                        "distal branch %s from x*=%d lacks side-0 non-cut vertex" % (comp, x_star),
                    )

    # Exact quadratic counterexample to unpruned A'_y parity flip (Bug 2):
    # At r = 2h, e(U, A'_y) = 4h^2 + 2h > 3h^2 = t*(s - b - t) while 4*e <= (s-b)^2 + 4*t!
    for h in range(1, 11):
        r = 2 * h
        t = r + h          # |A'_y| = 3h
        s_minus_b = r + 2 * h  # 4h
        e_actual = r * (2 * h) + 2 * h  # 4h^2 + 2h
        claimed_bound = t * (s_minus_b - t)  # 3h^2
        if not (e_actual > claimed_bound):
            _fail("parity_flip_ce", "expected 4h^2+2h > 3h^2 at h=%d" % h)
        # Global bound check: 4*e_actual <= (s-b)^2 + 4*t?
        # Wait: (4h)^2 = 16h^2, 4*(4h^2 + 2h) = 16h^2 + 8h <= 16h^2 + 12h = (s-b)^2 + 4*t!
        if 4 * e_actual > s_minus_b * s_minus_b + 4 * t:
            _fail("parity_flip_global", "global bound failed at h=%d" % h)

    return {
        "block_trials": checked_blocks,
        "block_max_excess_int": max_excess,
        "pure_u_branches": checked_branches,
    }


# ---------------------------------------------------------------------------
# Claim 2: Explicit 46-vertex OR-gate counterexample to C-only confinement
# ---------------------------------------------------------------------------

def build_46v_orgate_graph():
    """Construct the exact 46-vertex graph for the restricted witness test."""
    u, v = 12, 4
    U = list(range(u))
    W = list(range(12, 16))
    P0 = list(range(16, 20))
    P1 = list(range(20, 24))
    side0 = [12, 14] + P0
    side1 = [13, 15] + P1

    edges = set()
    for a in U:
        for b in U:
            if a < b and (a % 2) != (b % 2):
                edges.add((a, b))
    edges.add((12, 13))
    edges.add((14, 15))
    for a in U:
        for b in W:
            edges.add((a, b))
    for p in P0 + P1:
        for a in U:
            edges.add((a, p))
    for a in side0:
        for b in side1:
            if a in W and b in W and (min(a, b), max(a, b)) not in ((12, 13), (14, 15)):
                continue
            edges.add((min(a, b), max(a, b)))

    nxt = 24
    z_list = []
    M0 = []
    for i in range(6):
        z = nxt
        nxt += 1
        z_list.append(z)
        M0.append(z)
        edges.add((side0[i], z))
        edges.add((side1[i], z))

    cur_layer = list(z_list)
    gates = []
    while len(cur_layer) > 1:
        next_layer = []
        for i in range(0, len(cur_layer), 2):
            if i + 1 < len(cur_layer):
                a, b = cur_layer[i], cur_layer[i + 1]
                ug, vg, outg = nxt, nxt + 1, nxt + 2
                nxt += 3
                M0.extend([ug, vg, outg])
                gates.append((a, b, ug, vg, outg))
                edges.add((a, ug))
                edges.add((b, vg))
                edges.add((ug, vg))
                edges.add((ug, outg))
                edges.add((vg, outg))
                next_layer.append(outg)
            else:
                next_layer.append(cur_layer[i])
        cur_layer = next_layer
    out_final = cur_layer[0]

    for m in M0:
        if m != out_final:
            for a in U:
                if a != 0:
                    edges.add((a, m))
    for a in U:
        edges.add((a, out_final))

    c0 = nxt
    nxt += 1
    edges.add((0, c0))
    for a in U:
        if a % 2 == 1:
            edges.add((a, c0))
    for h in side0 + side1:
        edges.add((h, c0))
    for m in M0:
        edges.add((m, c0))

    n = nxt
    return {
        "n": n, "u": u, "v": v, "U": U, "W": W, "P0": P0, "P1": P1,
        "side0": side0, "side1": side1, "z_list": z_list, "gates": gates,
        "out_final": out_final, "M0": M0, "c0": c0, "edges": edges,
    }


POP5 = [bin(i).count("1") for i in range(32)]


def _popcount(x):
    return bin(x).count("1")


def is_5_colorable_exact(n, edges, forced_order=None):
    """Exact DSATUR backtracking 5-colorability solver in pure Python stdlib."""
    adj = [0] * n
    for a, b in edges:
        adj[a] |= (1 << b)
        adj[b] |= (1 << a)
    # Use bitmasks of available colors (bits 0..4 = 0x1F)
    avail = [0x1F] * n
    col = [-1] * n

    # Symmetry breaking: pick a largest clique (or vertex 0 + neighbor 1 + neighbor 12 + neighbor 13)
    # Only fix vertex 0 = color 0, and if (0, 1) in edges fix 1 = color 1 (valid WLOG!)
    def assign(v, c):
        col[v] = c
        bit = 1 << c
        changed = []
        nb = adj[v]
        while nb:
            lsb = nb & -nb
            u = lsb.bit_length() - 1
            nb ^= lsb
            if col[u] == -1 and (avail[u] & bit):
                avail[u] ^= bit
                changed.append(u)
                if avail[u] == 0:
                    return changed, False
        return changed, True

    def undo(v, c, changed):
        bit = 1 << c
        for u in changed:
            avail[u] |= bit
        col[v] = -1

    # Find a K_4 (or K_3) to break color symmetry up to S_5 cleanly!
    # In our 46v graph, {0, 1, 12, 13} is ALWAYS a K_4 (and {0, 1, 12, 13, c0} is K_5!).
    clique = []
    deg_vals = [_popcount(adj[x]) for x in range(n)]
    deg_order = sorted(range(n), key=lambda x: -deg_vals[x])
    for v in deg_order:
        if all((adj[v] >> w) & 1 for w in clique):
            clique.append(v)
            if len(clique) == 5:
                break

    for c_idx, v in enumerate(clique):
        _, ok = assign(v, c_idx)
        if not ok:
            return None

    unassigned = [v for v in range(n) if col[v] == -1]

    def dfs(rem_count):
        if rem_count == 0:
            return True
        # Pick unassigned vertex with fewest available colors (MRV), tie-break by highest degree
        best_v = -1
        best_k = 6
        best_deg = -1
        for v in unassigned:
            if col[v] != -1:
                continue
            k = POP5[avail[v]]
            if k == 1:
                best_v = v
                best_k = 1
                break
            if k < best_k or (k == best_k and deg_vals[v] > best_deg):
                best_v = v
                best_k = k
                best_deg = deg_vals[v]
        mask = avail[best_v]
        while mask:
            lsb = mask & -mask
            c = lsb.bit_length() - 1
            mask ^= lsb
            changed, ok = assign(best_v, c)
            if ok and dfs(rem_count - 1):
                return True
            undo(best_v, c, changed)
        return False

    if dfs(len(unassigned)):
        return list(col)
    return None


def verify_46v_counterexample(require_c_bound=False):
    """Verify the 46-vertex OR-gate counterexample to C-only witness confinement.
    If require_c_bound is True (planted fault for --self-test), asserts the false
    inequality 2*e(H) <= |H|*|C| - e(H, C), which must trigger VIOLATION exit 10.
    """
    g = build_46v_orgate_graph()
    n, u, v = g["n"], g["u"], g["v"]
    U, W, side0, side1 = g["U"], g["W"], g["side0"], g["side1"]
    edges = g["edges"]

    # 1. Prove G is NOT 5-colorable via exact solver
    colG = is_5_colorable_exact(n, edges)
    if colG is not None:
        _fail("orgate_chi6", "46-vertex OR-gate graph unexpectedly 5-colorable")

    # 2. Compute exact sets P_x, C, H, e(H), e(H, C) at x = 0
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    S = list(range(16, n))
    dU = {s: len(adj[s] & set(U)) for s in S}
    # Exact threshold 4*d_U(s) > 3*u + 4 (equivalent to d_U(s) > 3u/4 + 1)
    Px = [s for s in S if 0 in adj[s] and 4 * dU[s] > 3 * u + 4]
    C = [s for s in S if 4 * dU[s] <= 3 * u + 4]
    H_set = set(W) | set(Px)
    eH = sum(1 for a, b in edges if a in H_set and b in H_set)
    eHC = sum(1 for a, b in edges if (a in H_set and b in C) or (b in H_set and a in C))
    lhs_2eH = 2 * eH
    rhs_C = len(H_set) * len(C) - eHC

    if require_c_bound:
        if lhs_2eH > rhs_C:
            _fail(
                "c_confinement_planted",
                "2*e(H)=%d > |H|*|C|-e(H,C)=%d (refutes C-only confinement)" % (lhs_2eH, rhs_C),
            )
    else:
        if not (lhs_2eH > rhs_C and len(C) == 1 and n == 46):
            _fail("orgate_params", "unexpected parameters n=%d |C|=%d lhs=%d rhs=%d" % (n, len(C), lhs_2eH, rhs_C))

    # 3. Verify EVERY deletion G - (0, q) for q in H is 5-colorable with binary H - q
    #    and ALL witnesses for the 12 non-isolated vertices lie outside C (d_U = 11 > 10)!
    verified_deletions = 0
    for q in sorted(H_set):
        sub_edges = [e for e in edges if e != (0, q)]
        col = is_5_colorable_exact(n, sub_edges)
        if col is None:
            _fail("orgate_crit", "G - (0, %d) not 5-colorable" % q)
        # Verify proper 5-coloring explicitly
        for a, b in sub_edges:
            if col[a] == col[b]:
                _fail("orgate_proper", "improper edge (%d,%d) in G-(0,%d)" % (a, b, q))
        H_cols = {col[w] for w in H_set if w != q}
        if len(H_cols) > 2:
            _fail("orgate_binary", "H - %d used %d > 2 colors" % (q, len(H_cols)))
        if q in side0 or q in side1:
            q_side = side0 if q in side0 else side1
            same_cols = {col[w] for w in q_side if w != q}
            wits = [z for z in adj[q] if z in S and z not in H_set and col[z] in same_cols]
            if not wits:
                _fail("orgate_wit", "no witness found for q=%d" % q)
            if any(z in C for z in wits):
                _fail("orgate_wit_in_C", "witness for q=%d fell in C" % q)
        verified_deletions += 1

    return {
        "n": n,
        "edges": len(edges),
        "Px_size": len(Px),
        "C_size": len(C),
        "H_size": len(H_set),
        "eH": eH,
        "two_eH": lhs_2eH,
        "rhs_C": rhs_C,
        "verified_deletions": verified_deletions,
    }


# ---------------------------------------------------------------------------
# Claim 3: Exact rational SoS identity for K_{1,s,t} degree-3 lower bound
# ---------------------------------------------------------------------------

def verify_k1st_rational_identity(a_num=4, a_den=7):
    """Verify exact polynomial identity for s^2*t + s*t^2 - (a_num/a_den)*(s^3 + t^3) <= s*t*min(s, t).
    For a = 4/7, checks the exact symbolic identity:
      4x^3 - 7x + 4 == 4*(x - 3/4)^2*(x + 3/2) + (1/4)*(1 - x) + 3/8
    at 5 distinct rationals (uniquely determining a cubic!) plus grid check on [0, 1].
    If a_num/a_den is mutated below the true threshold (e.g., 1/2), must fail with VIOLATION!
    """
    a = Fraction(a_num, a_den)
    # Test on exact rational grid x = k/100 for k = 0..100 (and exact critical point region)
    min_val = None
    for k in range(101):
        x = Fraction(k, 100)
        # h(x) = x^2 - (x^2 + x - a*(x^3 + 1)) = a*x^3 - x + a
        hx = a * x**3 - x + a
        if min_val is None or hx < min_val:
            min_val = hx
        if hx < 0:
            _fail("k1st_identity", "a=%s violates h(%s) = %s < 0" % (a, x, hx))
    # For canonical a = 4/7, also verify the exact algebraic certificate at 5 points
    if a == Fraction(4, 7):
        for x in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
            lhs = 4 * x**3 - 7 * x + 4
            rhs = 4 * (x - Fraction(3, 4))**2 * (x + Fraction(3, 2)) + Fraction(1, 4) * (1 - x) + Fraction(3, 8)
            if lhs != rhs:
                _fail("k1st_cert", "polynomial certificate mismatch at x=%s" % x)
    # Exact value of Q(1/3, 1/3) on T_3
    q_t3 = Fraction(2, 27) - a * Fraction(2, 27)
    if q_t3 <= 0:
        _fail("k1st_t3", "Q(1/3, 1/3) = %s <= 0" % q_t3)
    return {
        "a_coeff": str(a),
        "q_t3_exact": str(q_t3),
        "q_t3_float": float(q_t3),
        "min_grid_h_float": float(min_val),
    }


# ---------------------------------------------------------------------------
# Claim 4: Exact t=5 4-set-coloring filter + K_{2,2,2} + t=6 tree dichotomy
# ---------------------------------------------------------------------------

def has_4_set_coloring(t, dense_adj, sparse_edges, S_verts):
    """Exact 4-set-coloring check on S_verts <= [t]:
    Assign each v in S_verts a non-empty color subset C_v <= {0,1,2,3} (bitmask 1..15) such that:
      - For every dense edge (u, v) inside S_verts: C_u cap C_v == 0 (disjoint color sets).
      - For every sparse-edge pair (u, v) in sparse_edges inside S_verts: |C_u U C_v| >= 2
        (cannot both be the same singleton color, since V_u x V_v contains at least one edge).
    Note: keeping dense edge (a, b) reflects that deleting ONE edge uv in V_a x V_b leaves
    V_a \\ {u} and V_b \\ {v} still completely joined in the blowup.
    """
    S_list = sorted(S_verts)
    m = len(S_list)
    idx_of = {v: i for i, v in enumerate(S_list)}
    sub_dense = [[] for _ in range(m)]
    sub_sparse = [[] for _ in range(m)]
    sparse_set = {(min(u, v), max(u, v)) for u, v in sparse_edges}
    for i in range(m):
        u = S_list[i]
        for j in range(i + 1, m):
            v = S_list[j]
            if v in dense_adj[u]:
                sub_dense[i].append(j)
                sub_dense[j].append(i)
            elif (min(u, v), max(u, v)) in sparse_set:
                sub_sparse[i].append(j)
                sub_sparse[j].append(i)

    # Notice: shrinking C_v to size 1 or 2 is sufficient (in fact checking all 15 non-empty masks is tiny for m<=6!)
    masks = list(range(1, 16))
    col = [0] * m

    def bt(i):
        if i == m:
            return True
        forb = 0
        for j in sub_dense[i]:
            if j < i:
                forb |= col[j]
        for mask in masks:
            if mask & forb:
                continue
            ok = True
            for j in sub_sparse[i]:
                if j < i and POP5[mask | col[j]] < 2:
                    ok = False
                    break
            if ok:
                col[i] = mask
                if bt(i + 1):
                    return True
        col[i] = 0
        return False

    return bt(0)


def exact_motzkin_straus_max_density(t, edges):
    """Exact maximum of (1/2) w^T A w over the simplex equals (1 - 1/omega(G))/2 by Motzkin-Straus."""
    adj = [set() for _ in range(t)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    omega = 1
    for r in range(2, t + 1):
        for comb in itertools.combinations(range(t), r):
            if all(comb[j] in adj[comb[i]] for i in range(r) for j in range(i + 1, r)):
                omega = r
                break
    return Fraction(omega - 1, 2 * omega), omega


def verify_t5_and_t6_obstructions(include_endpoints=True):
    """Verify exact 4-set-coloring filter on all 34 unlabeled 5-vertex graphs
    (plus K_{2,2,2} at t=6, and edge omissions for P_6 and S_{2,2}).
    Setting include_endpoints=False plants the earlier bug (which falsely allows 2/7 & K_{2,2,2}).
    """
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    pidx5 = {pairs5[k]: k for k in range(10)}
    pidx5.update({(j, i): k for (i, j), k in list(pidx5.items())})
    perms5 = list(itertools.permutations(range(5)))
    seen = set()
    graphs5 = []
    for mask in range(1 << 10):
        if mask in seen:
            continue
        edges = [pairs5[k] for k in range(10) if (mask >> k) & 1]
        graphs5.append(edges)
        for p in perms5:
            nm = 0
            for k, (i, j) in enumerate(pairs5):
                if (mask >> pidx5[(p[i], p[j])]) & 1:
                    nm |= (1 << k)
            seen.add(nm)
    if len(graphs5) != 34:
        _fail("t5_enum", "expected 34 unlabeled 5-vertex graphs, got %d" % len(graphs5))

    def passes_4set(t, dense_edges, sparse_edges):
        adj = [set() for _ in range(t)]
        for u, v in dense_edges:
            adj[u].add(v)
            adj[v].add(u)
        for a, b in dense_edges:
            S_v = adj[a] | adj[b]
            if not include_endpoints:
                S_v = S_v - {a, b}
            if not has_4_set_coloring(t, adj, sparse_edges, S_v):
                return False
        return True

    # 1. Verify K_5 - 2K_2 (sparse E_m = 2K_2, density 2/7) FAILS exact 4-set-coloring
    sparse_2k2 = [(0, 1), (2, 3)]
    edges_2k2 = [e for e in pairs5 if e not in sparse_2k2]
    if passes_4set(5, edges_2k2, sparse_2k2):
        _fail("t5_2k2", "comp=2K_2 unexpectedly passed 4-set-coloring (missing endpoints bug?)")

    # 2. Verify K_5 - (K_{1,2} + K_2) (sparse E_m = {(0,1),(0,2),(3,4)}, density 9/32, complete join) PASSES
    sparse_9_32 = [(0, 1), (0, 2), (3, 4)]
    edges_9_32 = [e for e in pairs5 if e not in sparse_9_32]
    if not passes_4set(5, edges_9_32, sparse_9_32):
        _fail("t5_9_32", "comp=K_{1,2}+K_2 unexpectedly failed 4-set-coloring")

    # 3. Verify across ALL 34 graphs on t=5 with E_m = complement(E_dense):
    #    ZERO non-join graphs with |E_dense| >= 8 pass 4-set-coloring
    #    (K_5, K_5 - e, and K_5 - 2K_2 all fail; only the complete join K_5 - K_{1,2} passes at |E|=8)!
    passing_t5 = []
    passing_nonjoin_max_e = 0
    for edges in graphs5:
        edge_set = set(edges)
        sparse = [e for e in pairs5 if e not in edge_set]
        if passes_4set(5, edges, sparse):
            # Check if complement is disconnected (complete join)
            comp_adj = [set() for _ in range(5)]
            for u, v in sparse:
                comp_adj[u].add(v)
                comp_adj[v].add(u)
            vis = {0}
            q = [0]
            while q:
                cur = q.pop()
                for nb in comp_adj[cur]:
                    if nb not in vis:
                        vis.add(nb)
                        q.append(nb)
            is_join = (len(vis) < 5)
            passing_t5.append((len(edges), is_join))
            if not is_join:
                if len(edges) > passing_nonjoin_max_e:
                    passing_nonjoin_max_e = len(edges)
                if len(edges) >= 8:
                    _fail("t5_nonjoin8", "non-join t=5 graph with %d dense edges passed 4-set-coloring" % len(edges))

    # 4. Verify K_{2,2,2} at t=6 (sparse E_m = 3K_2, density 1/3) FAILS exact 4-set-coloring!
    sparse_k222 = [(0, 1), (2, 3), (4, 5)]
    edges_k222 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in sparse_k222]
    if passes_4set(6, edges_k222, sparse_k222):
        _fail("t6_k222", "K_{2,2,2} unexpectedly passed 4-set-coloring")

    # Color the six parts when a particular tree edge is absent.
    trees_6 = {
        "P6": [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)],
        "S22": [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)],
    }
    for tname, t_edges in trees_6.items():
        # The endpoints of the omitted edge may share a color.
        for omit_idx in range(5):
            kept = [t_edges[k] for k in range(5) if k != omit_idx]
            u_om, v_om = t_edges[omit_idx]
            # Verify (u_om, v_om) is NOT in kept and NOT in complement(T) => {u_om, v_om} is an independent set
            # so merging u_om and v_om gives a proper 5-coloring of all 6 parts!
            part_col = {}
            nxt_c = 0
            for p in range(6):
                if p == v_om:
                    part_col[p] = part_col[u_om]
                else:
                    part_col[p] = nxt_c
                    nxt_c += 1
            if nxt_c != 5:
                _fail("t6_tree", "expected 5 colors for %s omit %d" % (tname, omit_idx))
            # Check all dense edges (complement of T) and all kept sparse edges are properly colored!
            t_set = set(t_edges)
            for i in range(6):
                for j in range(i + 1, 6):
                    if (i, j) not in t_set or (i, j) in kept:
                        if part_col[i] == part_col[j]:
                            _fail("t6_tree_col", "color clash on (%d,%d) for %s" % (i, j, tname))

    return {
        "t5_total_graphs": len(graphs5),
        "t5_passing_count": len(passing_t5),
        "t5_nonjoin_max_edges_passing": passing_nonjoin_max_e,
    }


# ---------------------------------------------------------------------------
# Claim 5: Exact m=6 enumeration (156) + exact rational LMY23 on T_2..T_5
#          + exact rational elimination of 6/23 and 12/47 unequal-(U,W,S) QPs
# ---------------------------------------------------------------------------

def verify_m6_lmy_and_rational_qp(t4_lmy_threshold=Fraction(0)):
    """Enumerate all 156 unlabeled 6-vertex graphs, compute exact Fraction LMY23 Lemma 2.1
    hole functional on T_2, T_3, T_4, T_5, and verify exact rational 6/23 & 12/47 elimination.
    """
    # 1. Fast exact enumeration of all 156 unlabeled 6-vertex graphs
    pidx6 = {}
    idx = 0
    for i in range(6):
        for j in range(i + 1, 6):
            pidx6[(i, j)] = idx
            pidx6[(j, i)] = idx
            idx += 1
    perms6 = list(itertools.permutations(range(6)))
    perm_tbls = [[pidx6[(p[i], p[j])] for i in range(6) for j in range(i + 1, 6)] for p in perms6]

    seen = bytearray(1 << 15)
    graphs6 = []
    for mask in range(1 << 15):
        if seen[mask]:
            continue
        graphs6.append(mask)
        for tbl in perm_tbls:
            nm = 0
            for dst, src in enumerate(tbl):
                if (mask >> src) & 1:
                    nm |= (1 << dst)
            seen[nm] = 1
    if len(graphs6) != 156:
        _fail("m6_enum", "expected 156 unlabeled 6-vertex graphs, got %d" % len(graphs6))

    # 2. Exact rational LMY23 Lemma 2.1 hole evaluation on balanced Turan graphs T_r (r=2,3,4,5):
    #    For ordered 6-tuple (x0, x1, x2, u, v1, v2) drawn uniformly from r parts (r^6 tuples):
    #    T = {x0, x1, x2} is K_3 iff col(x0), col(x1), col(x2) are pairwise distinct.
    #    du = |{i in {0,1,2} : col(u) != col(x_i)}|.
    #    v1 in W iff col(v1) not in {col(x0), col(x1), col(x2), col(u)}.
    #    hole(du) = (count[v1 in W and col(v1)==col(v2)] - 2 * count[v1 in W and v2 in W]) / r^6.
    lmy_turan = {}
    for r in (2, 3, 4, 5):
        num = [0, 0, 0, 0]
        # Exact closed-form summation over colorings of (x0,x1,x2,u) (only r^4 <= 625 cases!)
        for c0 in range(r):
            for c1 in range(r):
                if c1 == c0:
                    continue
                for c2 in range(r):
                    if c2 == c0 or c2 == c1:
                        continue
                    t_set = (c0, c1, c2)
                    for cu in range(r):
                        du = (cu != c0) + (cu != c1) + (cu != c2)
                        w_size = r - len({c0, c1, c2, cu})
                        # For each v1 in W (w_size choices):
                        #   non-neighbors v2 of v1: exactly 1 color (col(v2) == col(v1))!
                        #   v2 in W: w_size choices!
                        num[du] += w_size * (1 - 2 * w_size)
        lmy_turan[r] = [Fraction(num[du], r**6) for du in range(4)]

    # Verify T_4 at du=2 is strictly negative (-9/512) and below t4_lmy_threshold
    t4_du2 = lmy_turan[4][2]
    if t4_du2 != Fraction(-9, 512):
        _fail("lmy_t4_exact", "expected T_4 LMY hole(du=2) = -9/512, got %s" % t4_du2)
    if not (t4_du2 < t4_lmy_threshold):
        _fail("lmy_t4_thresh", "T_4 LMY hole(du=2)=%s not < %s" % (t4_du2, t4_lmy_threshold))
    if lmy_turan[3] != [Fraction(0)] * 4:
        _fail("lmy_t3_zero", "expected T_3 LMY holes all 0, got %s" % lmy_turan[3])
    if lmy_turan[5][2] != Fraction(-216, 3125) or lmy_turan[5][3] != Fraction(-24, 3125):
        _fail("lmy_t5_exact", "unexpected T_5 LMY holes: %s" % lmy_turan[5])

    # 3. Exact rational verification of 6/23 and 12/47 unequal-(U, W, S) QP benchmarks & elimination:
    #    (a) 6/23: u=10/23, v=4/23, s_B=7/23 (a=1, b=1/2), s_C=2/23 (a=1/2, b=1/2)
    u1, v1, sb1, sc1 = Fraction(10, 23), Fraction(4, 23), Fraction(7, 23), Fraction(2, 23)
    e_6_23 = u1 * v1 + sb1 * (u1 + v1 / 2) + sc1 * (u1 / 2 + v1 / 2)
    if e_6_23 != Fraction(6, 23):
        _fail("qp_6_23", "expected 6/23, got %s" % e_6_23)
    # Eliminated by 2*e(W, P_x) <= (v + |P_x|)|D_x| - e(W, D_x): 28/529 > 22/529!
    lhs_6_23 = 2 * (sb1 * v1 / 2)
    rhs_6_23 = (v1 + sb1) * sc1 - (sc1 * v1 / 2)
    if not (lhs_6_23 == Fraction(28, 529) and rhs_6_23 == Fraction(18, 529) and lhs_6_23 > rhs_6_23):
        _fail("qp_6_23_kill", "unexpected 6/23 Shore check: lhs=%s rhs=%s" % (lhs_6_23, rhs_6_23))

    #    (b) 12/47: u=20/47, v=14/47, s_B=7/47 (a=1, b=3/7), s_C=6/47 (a=1/2, b=1/2)
    u2, v2, sb2, sc2 = Fraction(20, 47), Fraction(14, 47), Fraction(7, 47), Fraction(6, 47)
    e_12_47 = u2 * v2 + sb2 * (u2 + Fraction(3, 7) * v2) + sc2 * (u2 / 2 + v2 / 2)
    if e_12_47 != Fraction(12, 47):
        _fail("qp_12_47", "expected 12/47, got %s" % e_12_47)
    # Tight on 2*e(W, P_x) == (v + |P_x|)|D_x| - e(W, D_x) == 84/2209,
    # KILLED by witness-degree bound e(H) <= (|D_x| - e(W, D_x)/v)^2: 42/2209 > 9/2209!
    eH_12_47 = sb2 * Fraction(3, 7) * v2
    eWD_12_47 = sc2 * v2 / 2
    shore_rhs_12_47 = (v2 + sb2) * sc2 - eWD_12_47
    wit_deg_rhs_12_47 = (sc2 - eWD_12_47 / v2) ** 2
    if not (2 * eH_12_47 == shore_rhs_12_47 == Fraction(84, 2209)):
        _fail("qp_12_47_tight", "expected exact 84/2209 tightness at 12/47")
    if not (eH_12_47 == Fraction(42, 2209) and wit_deg_rhs_12_47 == Fraction(9, 2209) and eH_12_47 > wit_deg_rhs_12_47):
        _fail("qp_12_47_kill", "unexpected 12/47 witness-degree kill: eH=%s vs %s" % (eH_12_47, wit_deg_rhs_12_47))

    return {
        "m6_unlabeled_graphs": len(graphs6),
        "lmy_t4_du2_exact": str(t4_du2),
        "lmy_t4_du2_float": float(t4_du2),
        "lmy_t5_du2_exact": str(lmy_turan[5][2]),
        "qp_6_23_exact": str(e_6_23),
        "qp_12_47_exact": str(e_12_47),
        "qp_12_47_eH": str(eH_12_47),
        "qp_12_47_wit_cap": str(wit_deg_rhs_12_47),
    }


def run_all_checks(write_constants_path=None):
    r1 = verify_block_induction_and_pure_u(block_trials=200, pure_u_trials=200, tight_margin=0)
    r2 = verify_46v_counterexample(require_c_bound=False)
    r3 = verify_k1st_rational_identity(a_num=4, a_den=7)
    r4 = verify_t5_and_t6_obstructions(include_endpoints=True)
    r5 = verify_m6_lmy_and_rational_qp(t4_lmy_threshold=Fraction(0))

    print("=== Erdős #917 (Part ii) Exact Compute Verifier ===")
    print("[Claim 1] Block induction (%d trees, max_excess=%d) & Pure-U parity (%d distal branches): PASS"
          % (r1["block_trials"], r1["block_max_excess_int"], r1["pure_u_branches"]))
    print("[Claim 2] 46v OR-gate counterexample (|C|=%d, 2e(H)=%d > |H||C|-e(H,C)=%d, %d/%d specified deletions binary): PASS"
          % (r2["C_size"], r2["two_eH"], r2["rhs_C"], r2["verified_deletions"], r2["H_size"]))
    print("[Claim 3] K_{1,s,t} rational SoS identity (a=%s, Q(T_3)=%s=%.6f, min_grid_h=%.6f): PASS"
          % (r3["a_coeff"], r3["q_t3_exact"], r3["q_t3_float"], r3["min_grid_h_float"]))
    print("[Claim 4] t=5 4-set-coloring (%d graphs, %d passing, nonjoin_max_edges=%d, P_6/S_{2,2} edge omissions): PASS"
          % (r4["t5_total_graphs"], r4["t5_passing_count"], r4["t5_nonjoin_max_edges_passing"]))
    print("[Claim 5] m=6 graphs=%d, LMY T_4(du=2)=%s (%.6f), LMY T_5(du=2)=%s; 6/23 & 12/47 substitutions (%s > %s): PASS"
          % (r5["m6_unlabeled_graphs"], r5["lmy_t4_du2_exact"], r5["lmy_t4_du2_float"],
             r5["lmy_t5_du2_exact"], r5["qp_12_47_eH"], r5["qp_12_47_wit_cap"]))

    constants = {
        "BLOCK_INDUCTION_TRIALS": r1["block_trials"],
        "PURE_U_BRANCHES_VERIFIED": r1["pure_u_branches"],
        "ORGATE_VERTICES": r2["n"],
        "ORGATE_EDGES": r2["edges"],
        "ORGATE_TWO_EH": r2["two_eH"],
        "ORGATE_RHS_C": r2["rhs_C"],
        "ORGATE_VERIFIED_DELETIONS": r2["verified_deletions"],
        "K1ST_COEFF": r3["a_coeff"],
        "K1ST_Q_T3": r3["q_t3_exact"],
        "T5_GRAPHS_ENUMERATED": r4["t5_total_graphs"],
        "T5_NONJOIN_MAX_EDGES_PASSING": r4["t5_nonjoin_max_edges_passing"],
        "M6_GRAPHS_ENUMERATED": r5["m6_unlabeled_graphs"],
        "LMY_T4_DU2": r5["lmy_t4_du2_exact"],
        "LMY_T5_DU2": r5["lmy_t5_du2_exact"],
        "QP_6_23": r5["qp_6_23_exact"],
        "QP_12_47": r5["qp_12_47_exact"],
        "QP_12_47_EH": r5["qp_12_47_eH"],
        "QP_12_47_WIT_CAP": r5["qp_12_47_wit_cap"],
    }

    if write_constants_path is not None:
        script_path = os.path.abspath(__file__)
        with open(script_path, "rb") as fh:
            digest = hashlib.sha256(fh.read()).hexdigest()
        payload = {
            "script": os.path.basename(script_path),
            "script_sha256": digest,
            "constants": constants,
        }
        with open(write_constants_path, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")
        print("Wrote constants manifest to %s (script_sha256=%s)" % (write_constants_path, digest[:12]))
    print("ALL_CHECKS_PASSED")
    return constants


def run_self_test():
    """Direction-aware planted-fault + restored-control self-test on REAL verifiers."""
    planted_cases = [
        ("block_induction_tightened", lambda: verify_block_induction_and_pure_u(20, 10, tight_margin=5)),
        ("orgate_false_c_confinement", lambda: verify_46v_counterexample(require_c_bound=True)),
        ("k1st_false_coeff_half", lambda: verify_k1st_rational_identity(a_num=1, a_den=2)),
        ("t5_missing_endpoints_bug", lambda: verify_t5_and_t6_obstructions(include_endpoints=False)),
        ("lmy_t4_impossible_thresh", lambda: verify_m6_lmy_and_rational_qp(t4_lmy_threshold=Fraction(-1, 10))),
    ]
    for name, fn in planted_cases:
        triggered = False
        try:
            fn()
        except SystemExit as exc:
            if exc.code == VIOLATION_EXIT_CODE:
                triggered = True
            else:
                raise
        if not triggered:
            _fail("self_test_miss", "planted fault %s did not trigger exit %d" % (name, VIOLATION_EXIT_CODE))

    # Positive control: run the real verifiers with restored valid parameters
    verify_block_induction_and_pure_u(20, 10, tight_margin=0)
    verify_46v_counterexample(require_c_bound=False)
    verify_k1st_rational_identity(a_num=4, a_den=7)
    verify_t5_and_t6_obstructions(include_endpoints=True)
    verify_m6_lmy_and_rational_qp(t4_lmy_threshold=Fraction(0))
    print("CONTROL_OK")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description="Exact verifier for Erdős #917 (Part ii) computations.")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted-fault + control self-test.")
    parser.add_argument("--write-constants", default=None, help="Emit constants.json manifest with script_sha256.")
    args = parser.parse_args(argv)
    if args.self_test:
        raise SystemExit(run_self_test())
    run_all_checks(write_constants_path=args.write_constants)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
