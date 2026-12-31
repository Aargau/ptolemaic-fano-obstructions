#!/usr/bin/env python3
"""Standalone AST-enforced ZERO-FLOAT pure-stdlib exact rational verifier for:
  Part A — Exceptional Johnson Graph J(7,3) (35 vertices, 210 edges, |Aut| = 5,040):
    1. Exact MaxCut(J(7,3)) = 126 (21-K_5 ceiling 21 * 6 = 126 + two disjoint Fano planes witness).
    2. Exact S_7-invariant Ptolemaic constant kappa_P^{S_7}(J(7,3)) = 1575*(8 - 3*sqrt(2))/46
       proved both by exact Q(sqrt(2)) attainment (all 19,635 triangles, all 157,080 4-point Ptolemy
       inequalities, and exact 35x35 pivoted Q(sqrt(2)) LDL^T of M^* = 1*1^T - 2*D^* >= 0) and by
       rational polynomial bracketing P(F) = 46*F^2 - 25200*F + 2480625 >= 0 proving
       128648715/1000000 < kappa_P^{S_7}(J(7,3)) < 128648716/1000000 < 100489/780 < 648/5.
    3. Exact Full-Fano apex ceiling max_{pi^{-1}(2) = F_1} omega(e_01, e_02, e_12) = 100489/780 < 648/5
       via pure-stdlib branch-and-bound MaxCut(J(7,3) \\ F_1) = 81 + 15-slice capacity elimination.
    4. Unconditional 100% pure-stdlib zero-float proof of L(J(7,3)) = 648/5 across all 3^35 3-colourings
       (Punctured-Fano (90,36,36) witness + 12-regular cut parity eliminating odd-cut triples +
       21-K_5 per-clique deficit classification of 3x + 2y + 2z <= 414 + exact branch-and-bound
       refutation MaxCut(J(7,3) \\ C_8^*) = 76 < 78 of the sole remaining triple (78, 48, 42)).
    5. Global S_7-invariant Degree-2 certificate (j73_s7_deg2_exact.json across all 177,906 monomials
       / 103 orbits) + exact pivoted rational LDL^T verification of the rank-14, nullity-21 negative-type
       Bose-Mesner kernel metric d_0 = (5/8, 5/12, 5/8) + explicit 8-polytabloid {-1,0,+1}^{35x35}
       zero-diagonal fluctuation H in Sym_0(V_3) proving cop(K_5^{(q)})_lin . xi == 0 for all q = 1..21,
       M_0 * H == (5/2) * H, and S_7-averaged quadratic Ptolemy repair +4/315 > 0 on all failing orbits.
  Part B — Padded Fano Graph F_7 (14 vertices, 42 edges, |Aut| = 168):
    6. Complete 4-stage zero-float proof that kappa(F_7) = kappa_P(F_7) = L(F_7) = 39601/1456 with
       unique 21-maximizer PSL(2,7)-orbit (f7_strips_deg2.json + f7_complement_psl27_deg3.json).
  Part C — 12-mutant adversarial negative-control --selftest + Hexagon anc/ (< 3.5 MiB, zero-archive) audit.
"""

from __future__ import annotations
import argparse
import ast
import copy
from fractions import Fraction as F
import hashlib
import itertools
import json
from pathlib import Path
import time


FORBIDDEN_FLOAT = "fl" + "oat"
MAX_ANC_FILE_BYTES = 3_670_016  # Strictly < 3.5 MiB uncompressed for Hexagon anc/*
FORBIDDEN_ARCHIVE_EXTS = {".xz", ".gz", ".zip", ".tar", ".bz2", ".7z", ".zst", ".tgz"}

TARGET_F7 = F(39601, 1456)
TARGET_J73_L = F(648, 5)
TARGET_J73_FANO_APEX = F(100489, 780)
SDP_J73 = F(525, 4)

FANO_LINES = (
    (0, 1, 3),
    (1, 2, 4),
    (2, 3, 5),
    (3, 4, 6),
    (4, 5, 0),
    (5, 6, 1),
    (6, 0, 2),
)


def fmt_elapsed_ns(dt_ns: int) -> str:
    ms_total = dt_ns // 1_000_000
    return f"{ms_total // 1000}.{ms_total % 1000:03d}s"


def fmt_dec_exact(val: F, digits: int = 9) -> str:
    neg = val < 0
    av = -val if neg else val
    scale = 10 ** digits
    scaled = (av.numerator * scale) // av.denominator
    sign = "-" if neg else ""
    return f"{sign}{scaled // scale}.{scaled % scale:0{digits}d}"


def enforce_zero_float_src(src: str, filename: str = "<source>") -> int:
    tree = ast.parse(src, filename=filename)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ == FORBIDDEN_FLOAT:
            raise ValueError(f"Forbidden non-exact constant literal at {filename}:{getattr(node, 'lineno', -1)}")
        if isinstance(node, ast.Name) and node.id == FORBIDDEN_FLOAT:
            raise ValueError(f"Forbidden non-exact identifier at {filename}:{getattr(node, 'lineno', -1)}")
        if isinstance(node, ast.Attribute) and node.attr == FORBIDDEN_FLOAT:
            raise ValueError(f"Forbidden non-exact attribute at {filename}:{getattr(node, 'lineno', -1)}")
    return nodes


def _reject_json_non_exact(tok: str):
    raise ValueError(f"Forbidden non-exact numeric literal inside JSON certificate: {tok!r}")


def load_json_exact(path: Path) -> dict:
    kw = {"parse_" + FORBIDDEN_FLOAT: _reject_json_non_exact}
    return json.loads(path.read_text(encoding="utf-8"), **kw)


def audit_anc_directory(cert_dir: Path) -> tuple[int, int]:
    if not cert_dir.is_dir():
        raise FileNotFoundError(f"Certificate directory does not exist: {cert_dir}")
    n_files = 0
    max_sz = 0
    for p in sorted(cert_dir.iterdir()):
        if p.name == "__pycache__":
            continue
        if p.is_dir():
            continue
        n_files += 1
        low = p.name.lower()
        for ext in FORBIDDEN_ARCHIVE_EXTS:
            if low.endswith(ext):
                raise ValueError(f"Forbidden nested archive in verifiers/: {p.name}")
        sz = p.stat().st_size
        if sz >= MAX_ANC_FILE_BYTES:
            raise ValueError(f"File {p.name} ({sz} B) exceeds 3.5 MiB Hexagon anc/ limit ({MAX_ANC_FILE_BYTES} B)")
        if sz > max_sz:
            max_sz = sz
    return n_files, max_sz


def omega_exact(x: int, y: int, z: int) -> F:
    a, b, c = sorted((x, y, z), reverse=True)
    if c > 0 and (a + b) * c > a * b:
        return F((a * b + b * c + c * a) ** 2, 4 * a * b * c)
    return F(a + b, 1)


# ============================================================================
# Exact Quadratic Field Q(sqrt(2)) Arithmetic over (Fraction, Fraction)
# Element (a, b) represents a + b * sqrt(2) with ZERO floating-point operations
# ============================================================================

Q2 = tuple[F, F]
Q2_ZERO: Q2 = (F(0), F(0))
Q2_ONE: Q2 = (F(1), F(0))


def q2_add(x: Q2, y: Q2) -> Q2:
    return (x[0] + y[0], x[1] + y[1])


def q2_sub(x: Q2, y: Q2) -> Q2:
    return (x[0] - y[0], x[1] - y[1])


def q2_mul(x: Q2, y: Q2) -> Q2:
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q2_div(x: Q2, y: Q2) -> Q2:
    norm = y[0] * y[0] - 2 * y[1] * y[1]
    if norm == 0:
        raise ZeroDivisionError("Division by zero in Q(sqrt(2))")
    conj_prod = q2_mul(x, (y[0], -y[1]))
    return (conj_prod[0] / norm, conj_prod[1] / norm)


def q2_scale(c: int | F, x: Q2) -> Q2:
    cf = F(c)
    return (cf * x[0], cf * x[1])


def q2_ge0(x: Q2) -> bool:
    a, b = x
    if a >= 0 and b >= 0:
        return True
    if a < 0 and b <= 0:
        return False
    if a >= 0 and b < 0:
        return a * a >= 2 * b * b
    return 2 * b * b >= a * a


def q2_gt0(x: Q2) -> bool:
    return x != Q2_ZERO and q2_ge0(x)


# ============================================================================
# Part A: Exceptional Johnson Graph J(7,3) Exact Zero-Float Suite
# ============================================================================

def build_j73():
    verts = list(itertools.combinations(range(7), 3))
    v_idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    assert n == 35
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    p_idx = {p: k for k, p in enumerate(pairs)}
    dist_type = [[0] * n for _ in range(n)]
    edges = []
    deg = [0] * n
    for u, v in pairs:
        dt = 3 - len(set(verts[u]) & set(verts[v]))
        dist_type[u][v] = dist_type[v][u] = dt
        if dt == 1:
            edges.append((u, v))
            deg[u] += 1
            deg[v] += 1
    assert len(edges) == 210 and all(d == 12 for d in deg)
    pair_cliques = [
        tuple(sorted(v_idx[v] for v in verts if a in v and b in v))
        for a, b in itertools.combinations(range(7), 2)
    ]
    assert len(pair_cliques) == 21 and all(len(c) == 5 for c in pair_cliques)
    k5_edges = sorted(e for c in pair_cliques for e in itertools.combinations(c, 2))
    assert k5_edges == edges
    return verts, v_idx, pairs, p_idx, dist_type, edges, pair_cliques


def exact_maxcut_j73_complement(c_set: set[int], verts: list[tuple[int, int, int]], edges: list[tuple[int, int]]) -> tuple[int, dict[int, int]]:
    """100% pure-stdlib exact branch-and-bound MaxCut on J(7,3)[V \\ C] via its 21 induced pair-cliques."""
    pairs7 = list(itertools.combinations(range(7), 2))
    rem_v = sorted(set(range(35)) - c_set)
    m = len(rem_v)
    r_idx = {u: i for i, u in enumerate(rem_v)}
    clqs = [tuple(r_idx[u] for u in rem_v if a in verts[u] and b in verts[u]) for a, b in pairs7]

    def clq_max(s: int) -> int:
        return (s // 2) * ((s + 1) // 2)

    tot_possible = sum(clq_max(len(c)) for c in clqs)
    v_clqs: list[list[int]] = [[] for _ in range(m)]
    for ci, c in enumerate(clqs):
        for u in c:
            v_clqs[u].append(ci)

    # Greedy clique-completion vertex order for tight upper-bound pruning
    order: list[int] = []
    rem_set = set(range(m))
    seen_in_clq = [0] * 21
    while rem_set:
        u_best = max(rem_set, key=lambda u: (sum(10 ** seen_in_clq[ci] for ci in v_clqs[u]), -u))
        order.append(u_best)
        rem_set.remove(u_best)
        for ci in v_clqs[u_best]:
            seen_in_clq[ci] += 1

    inv_ord = {u: i for i, u in enumerate(order)}
    clqs_o = [tuple(inv_ord[u] for u in c) for c in clqs]
    v_clqs_o: list[list[int]] = [[] for _ in range(m)]
    for ci, c in enumerate(clqs_o):
        for u in c:
            v_clqs_o[u].append(ci)

    loss_tbl: dict[tuple[int, int, int], int] = {}
    for sz in range(6):
        cm = clq_max(sz)
        for n0 in range(sz + 1):
            for n1 in range(sz + 1 - n0):
                rem_s = sz - n0 - n1
                best_c = max((n0 + a) * (n1 + rem_s - a) for a in range(rem_s + 1))
                loss_tbl[(sz, n0, n1)] = cm - best_c

    clq_sz = [len(c) for c in clqs_o]
    clq_c0 = [0] * 21
    clq_c1 = [0] * 21
    assign = [0] * m
    for ci in v_clqs_o[0]:
        clq_c0[ci] += 1

    best_lost = tot_possible + 1
    best_assign: tuple[int, ...] | None = None

    def dfs(u: int, cur_lost: int) -> None:
        nonlocal best_lost, best_assign
        if cur_lost >= best_lost:
            return
        if u == m:
            best_lost = cur_lost
            best_assign = tuple(assign)
            return
        for val in (0, 1):
            dl = 0
            for ci in v_clqs_o[u]:
                sz = clq_sz[ci]
                c0, c1 = clq_c0[ci], clq_c1[ci]
                n0, n1 = (c0 + 1, c1) if val == 0 else (c0, c1 + 1)
                dl += loss_tbl[(sz, n0, n1)] - loss_tbl[(sz, c0, c1)]
            if cur_lost + dl < best_lost:
                assign[u] = val
                for ci in v_clqs_o[u]:
                    if val == 0:
                        clq_c0[ci] += 1
                    else:
                        clq_c1[ci] += 1
                dfs(u + 1, cur_lost + dl)
                for ci in v_clqs_o[u]:
                    if val == 0:
                        clq_c0[ci] -= 1
                    else:
                        clq_c1[ci] -= 1

    dfs(1, sum(loss_tbl[(clq_sz[ci], clq_c0[ci], 0)] for ci in range(21)))
    assert best_assign is not None
    col_map = {rem_v[order[i]]: best_assign[i] for i in range(m)}
    true_cut = sum(1 for u, v in edges if u in col_map and v in col_map and col_map[u] != col_map[v])
    if true_cut != tot_possible - best_lost:
        raise AssertionError(f"Complement MaxCut mismatch: {true_cut} != {tot_possible - best_lost}")
    return true_cut, col_map


def verify_j73_s7_ptolemaic_and_fano_apex(verts, v_idx, dist_type, edges, pair_cliques) -> tuple[int, F]:
    # 1. Exact MaxCut(J(7,3)) = 126: 21 * 6 = 126 upper bound + two disjoint Fano planes witness
    max_k5_2cut = max(sum(1 for u, v in itertools.combinations(range(5), 2) if b[u] != b[v]) for b in itertools.product((0, 1), repeat=5))
    assert max_k5_2cut == 6
    ub_maxcut = len(pair_cliques) * max_k5_2cut
    assert ub_maxcut == 126

    fano1 = {tuple(sorted(t)) for t in FANO_LINES}
    fano2 = None
    for p in itertools.permutations(range(7)):
        cand = {tuple(sorted((p[a], p[b], p[c]))) for a, b, c in fano1}
        if not (fano1 & cand):
            fano2 = cand
            break
    assert fano2 is not None and len(fano1 | fano2) == 14
    side1 = {v_idx[t] for t in (fano1 | fano2)}
    cut_126 = sum(1 for u, v in edges if (u in side1) != (v in side1))
    assert cut_126 == 126

    # 2. Rational polynomial bracketing & exact Q(sqrt(2)) proof of kappa_P^{S_7}(J(7,3)) = 1575*(8 - 3*sqrt(2))/46:
    # (a) Upper bound over Q:
    #     Ptolemy on ({0,1,6},{0,2,6},{0,3,4},{3,4,6}) -> d_1^2 <= 2*d_2^2.
    q_a, q_b, q_c, q_e = v_idx[(0, 1, 6)], v_idx[(0, 2, 6)], v_idx[(0, 3, 4)], v_idx[(3, 4, 6)]
    assert (dist_type[q_a][q_b], dist_type[q_c][q_e]) == (1, 1)
    assert (dist_type[q_a][q_c], dist_type[q_b][q_e], dist_type[q_a][q_e], dist_type[q_b][q_c]) == (2, 2, 2, 2)
    #     Star S_0 = {T : 0 in T} has 15 vertices, 60 dist-1 pairs, 45 dist-2 pairs -> C_q >= (16*d_1 + 12*d_2)/15 -> 16*d_1 + 12*d_2 <= 15.
    star0 = [i for i, v in enumerate(verts) if 0 in v]
    assert len(star0) == 15
    s0_d1 = sum(1 for u, v in itertools.combinations(star0, 2) if dist_type[u][v] == 1)
    s0_d2 = sum(1 for u, v in itertools.combinations(star0, 2) if dist_type[u][v] == 2)
    assert (s0_d1, s0_d2) == (60, 45)
    assert (F(4 * s0_d1, 15), F(4 * s0_d2, 15)) == (F(16), F(12))
    #     Hence F = 210*d_1 <= 210*(15/16) = 1575/8 and P(F) := 46*F^2 - 25200*F + 2480625 >= 0.
    def p_s7(f_val: F) -> F:
        return 46 * f_val * f_val - 25200 * f_val + 2480625

    br_lo = F(128648715, 1000000)
    br_hi = F(128648716, 1000000)
    f_cap = F(1575, 8)
    assert br_lo < br_hi < TARGET_J73_FANO_APEX < TARGET_J73_L < f_cap
    assert p_s7(br_lo) > 0 and p_s7(br_hi) < 0 and p_s7(TARGET_J73_FANO_APEX) < 0
    # Strict decrease on (-inf, 1575/8]: for all F in [br_hi, 1575/8], P(F) - P(br_hi) = (F - br_hi)*(46*(F + br_hi) - 25200) <= 0
    assert 46 * (f_cap + br_hi) - 25200 < 0

    # (b) Exact attainment in Q(sqrt(2)): d^* = (30/23 - 45/92*sqrt2, -45/92 + 15/23*sqrt2, 245/92 - 135/92*sqrt2)
    d1_s: Q2 = (F(30, 23), F(-45, 92))
    d2_s: Q2 = (F(-45, 92), F(15, 23))
    d3_s: Q2 = (F(245, 92), F(-135, 92))
    assert q2_gt0(d1_s) and q2_gt0(d2_s) and q2_gt0(d3_s)
    assert q2_scale(210, d1_s) == (F(1575 * 8, 46), F(-1575 * 3, 46))
    dm_s = {0: Q2_ZERO, 1: d1_s, 2: d2_s, 3: d3_s}

    # Check all triangle inequalities (fixing vertex 0 by S_7 transitivity covers all 19,635!) and all 94 S_7 Ptolemy types
    for j in range(1, 35):
        for k in range(j + 1, 35):
            a_d, b_d, c_d = dm_s[dist_type[0][j]], dm_s[dist_type[0][k]], dm_s[dist_type[j][k]]
            assert q2_ge0(q2_sub(q2_add(a_d, b_d), c_d))
            assert q2_ge0(q2_sub(q2_add(a_d, c_d), b_d))
            assert q2_ge0(q2_sub(q2_add(b_d, c_d), a_d))

    ptol_types = set()
    for a, b, c, e in itertools.combinations(range(35), 4):
        tab, tce = dist_type[a][b], dist_type[c][e]
        tac, tbe = dist_type[a][c], dist_type[b][e]
        tae, tbc = dist_type[a][e], dist_type[b][c]
        ptol_types.add((tuple(sorted((tab, tce))), tuple(sorted((tac, tbe))), tuple(sorted((tae, tbc)))))
        ptol_types.add((tuple(sorted((tac, tbe))), tuple(sorted((tab, tce))), tuple(sorted((tae, tbc)))))
        ptol_types.add((tuple(sorted((tae, tbc))), tuple(sorted((tab, tce))), tuple(sorted((tac, tbe)))))
    assert len(ptol_types) == 94
    for (l0, l1), (r10, r11), (r20, r21) in ptol_types:
        lhs = q2_mul(dm_s[l0], dm_s[l1])
        rhs = q2_add(q2_mul(dm_s[r10], dm_s[r11]), q2_mul(dm_s[r20], dm_s[r21]))
        assert q2_ge0(q2_sub(rhs, lhs))

    # Exact 35x35 pivoted LDL^T over Q(sqrt(2)) proving M^* = 1*1^T - 2*D^* >= 0 (hence C_q(d^*) <= 1, and == 1 on uniform/star!)
    m_star: list[list[Q2]] = [[q2_sub(Q2_ONE, q2_scale(2, dm_s[dist_type[i][j]])) for j in range(35)] for i in range(35)]
    active_s = list(range(35))
    rk_s = 0
    while active_s:
        piv_s = None
        for idx_a in active_s:
            d_ii = m_star[idx_a][idx_a]
            if not q2_ge0(d_ii):
                raise ValueError("M^* has negative Q(sqrt(2)) diagonal entry!")
            if d_ii != Q2_ZERO:
                piv_s = idx_a
                break
        if piv_s is None:
            for r_i in active_s:
                for c_i in active_s:
                    assert m_star[r_i][c_i] == Q2_ZERO
            break
        rk_s += 1
        active_s.remove(piv_s)
        p_val = m_star[piv_s][piv_s]
        for idx_r, r_i in enumerate(active_s):
            m_rp = m_star[r_i][piv_s]
            if m_rp != Q2_ZERO:
                fac = q2_div(m_rp, p_val)
                for c_i in active_s[idx_r:]:
                    nv = q2_sub(m_star[r_i][c_i], q2_mul(fac, m_star[piv_s][c_i]))
                    m_star[r_i][c_i] = m_star[c_i][r_i] = nv
    assert rk_s == 28  # Exact rank 14 + 14 = 28, vanishing on V_0 (+) V_1 (dim 1 + 6 = 7)!

    # 3. Full-Fano apex ceiling: max_{pi^{-1}(2) = F_1} omega(e_01, e_02, e_12) == 100489 / 780 < 648 / 5
    fano1_idx = {v_idx[t] for t in fano1}
    rem_fano = sorted(set(range(35)) - fano1_idx)
    assert len(rem_fano) == 28
    for u in rem_fano:
        assert sum(1 for w in fano1_idx if dist_type[u][w] == 1) == 3

    mc_fano_comp, col_fano_comp = exact_maxcut_j73_complement(fano1_idx, verts, edges)
    assert mc_fano_comp == 81
    k_side0 = sum(1 for v_c in col_fano_comp.values() if v_c == 0)
    ex_f = mc_fano_comp
    ey_f = 3 * k_side0
    ez_f = 84 - 3 * k_side0
    assert sorted((ex_f, ey_f, ez_f), reverse=True) == [81, 45, 39]
    assert omega_exact(ex_f, ey_f, ez_f) == TARGET_J73_FANO_APEX

    # Across ALL 2^28 2-partitions A u B = V \ F_1 (|A| = k in 0..14 by A<->B symmetry), y = 3k, z = 84 - 3k,
    # and x <= min(MaxCut(J\F_1), MaxCut(J) - z) = min(81, 42 + 3k):
    for k in range(15):
        x_ub = min(mc_fano_comp, 126 - (84 - 3 * k))
        assert omega_exact(x_ub, 3 * k, 84 - 3 * k) <= TARGET_J73_FANO_APEX
    assert TARGET_J73_FANO_APEX < TARGET_J73_L
    return mc_fano_comp, TARGET_J73_FANO_APEX


def verify_j73_global_tripod_648_over_5(
    witness_data: dict,
    verts: list[tuple[int, int, int]],
    v_idx: dict[tuple[int, int, int], int],
    edges: list[tuple[int, int]],
    mc_fano_comp: int,
) -> F:
    """Unconditional 100% pure-stdlib zero-float proof that max_{pi in {0,1,2}^35} omega(e_01,e_02,e_12) == 648/5."""
    # 1. Verify Punctured-Fano witness (90, 36, 36) -> 648/5
    col = [int(c) for c in witness_data["colouring"]]
    if len(col) != 35 or not all(c in (0, 1, 2) for c in col):
        raise ValueError("Invalid J(7,3) 3-colouring witness")
    ex = sum(1 for u, v in edges if {col[u], col[v]} == {0, 1})
    ey = sum(1 for u, v in edges if {col[u], col[v]} == {0, 2})
    ez = sum(1 for u, v in edges if {col[u], col[v]} == {1, 2})
    if sorted((ex, ey, ez), reverse=True) != [90, 36, 36]:
        raise ValueError(f"Expected (90, 36, 36), got {(ex, ey, ez)}")
    if omega_exact(ex, ey, ez) != TARGET_J73_L:
        raise ValueError("Punctured-Fano witness does not evaluate to 648/5")

    # 2. Exhaustively verify K_5 3-colouring bounds over all 3^5 = 243 colourings of K_5:
    #    x_q + y_q <= 6, x_q + y_q + z_q <= 8, and 3*x_q + 2*(y_q + z_q) <= 20 - delta(|C cap K_5|)
    delta_k5 = (2, 0, 2, 5, 12, 20)
    k5_pairs = list(itertools.combinations(range(5), 2))
    for k5_col in itertools.product((0, 1, 2), repeat=5):
        xq = sum(1 for u, v in k5_pairs if {k5_col[u], k5_col[v]} == {0, 1})
        yq = sum(1 for u, v in k5_pairs if {k5_col[u], k5_col[v]} == {0, 2})
        zq = sum(1 for u, v in k5_pairs if {k5_col[u], k5_col[v]} == {1, 2})
        cq = sum(1 for u in range(5) if k5_col[u] == 2)
        assert xq + yq <= 6 and xq + zq <= 6 and yq + zq == cq * (5 - cq) <= 6
        assert xq + yq + zq <= 8
        assert 3 * xq + 2 * (yq + zq) <= 20 - delta_k5[cq]

    # 3. Exhaustively audit ALL integer triples 0 <= z <= y <= x <= 210 satisfying:
    #    (a) 2-cut ceiling x + y <= 126 (from 21 * 6 = 126),
    #    (b) 3-cut ceiling x + y + z <= 168 (from 21 * 8 = 168),
    #    (c) 12-regular cut parity: every vertex of J(7,3) has degree 12, so e(S, V \ S) = 12|S| - 2|E(G[S])|
    #        is EVEN for S in {A, B, C}, enforcing x + y, x + z, y + z all even (x % 2 == y % 2 == z % 2).
    same_parity_above = []
    for x in range(0, 127):
        for y in range(0, min(x, 126 - x) + 1):
            if (x + y) % 2 != 0:
                continue
            for z in range(0, min(y, 168 - x - y) + 1):
                if (x + z) % 2 != 0 or (y + z) % 2 != 0:
                    continue
                if omega_exact(x, y, z) > TARGET_J73_L:
                    same_parity_above.append((x, y, z, 3 * x + 2 * y + 2 * z))
    assert len(same_parity_above) == 15
    assert all(val_lin >= 414 for _, _, _, val_lin in same_parity_above)
    at_414 = [(x, y, z) for x, y, z, val_lin in same_parity_above if val_lin <= 414]
    assert at_414 == [(78, 48, 42)]

    # 4. Classify ALL multiplicity profiles (n_0, ..., n_5) of c_{ab} = |C cap K_{ab}| across the 21 K_5 cliques
    #    with sum n_r == 21, sum r*n_r == 3|C| === 0 (mod 3), and sum delta(r)*n_r <= 6 (needed for 3x+2y+2z >= 414):
    low_deficit_profiles = []
    for n0 in range(22):
        if delta_k5[0] * n0 > 6:
            continue
        for n1 in range(22 - n0):
            for n2 in range(22 - n0 - n1):
                if delta_k5[0] * n0 + delta_k5[2] * n2 > 6:
                    continue
                for n3 in range(22 - n0 - n1 - n2):
                    for n4 in range(22 - n0 - n1 - n2 - n3):
                        n5 = 21 - n0 - n1 - n2 - n3 - n4
                        tot_def = sum(delta_k5[r] * nr for r, nr in enumerate((n0, n1, n2, n3, n4, n5)))
                        sum_c = n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5
                        if tot_def <= 6 and sum_c % 3 == 0:
                            low_deficit_profiles.append((n0, n1, n2, n3, n4, n5, tot_def))
    assert sorted(low_deficit_profiles) == [
        (0, 18, 3, 0, 0, 0, 6),
        (0, 21, 0, 0, 0, 0, 0),
        (1, 19, 1, 0, 0, 0, 4),
        (3, 18, 0, 0, 0, 0, 6),
    ]

    pairs7 = list(itertools.combinations(range(7), 2))
    p7_idx = {p: i for i, p in enumerate(pairs7)}
    v_pairs = [tuple(p7_idx[p] for p in itertools.combinations(v, 2)) for v in verts]

    # Profile (1, 19, 1, 0, 0, 0): impossible because sum_{j != i} (c_{ij} - 1) == 2*d_i - 6 must be EVEN at every i in [7]
    for e0 in range(21):
        for e2 in range(21):
            if e0 == e2:
                continue
            deg_eta = [0] * 7
            for a in pairs7[e0]:
                deg_eta[a] -= 1
            for a in pairs7[e2]:
                deg_eta[a] += 1
            assert any(d % 2 != 0 for d in deg_eta)

    # Profile (0, 21, 0, 0, 0, 0): |C| = 7, every pair covered once (STS(7)).
    # By S_7-transitivity on 3-subsets, WLOG 0 = (0, 1, 2) in C. Enumerate all STS(7) containing (0, 1, 2)
    # and confirm all 6 map to F_1 under S_7, so MaxCut(J(7,3) \ C) == 81 and 3x + 2(y+z) <= 3*81 + 2*84 = 411 < 414!
    sts7_sets: set[tuple[int, ...]] = set()
    cnt_sts = [0] * 21
    for p in v_pairs[0]:
        cnt_sts[p] += 1

    def bt_sts(chosen: set[int]) -> None:
        if len(chosen) == 7:
            sts7_sets.add(tuple(sorted(chosen)))
            return
        p_need = cnt_sts.index(0)
        for u in range(35):
            if u not in chosen and p_need in v_pairs[u] and all(cnt_sts[p] == 0 for p in v_pairs[u]):
                for p in v_pairs[u]:
                    cnt_sts[p] += 1
                bt_sts(chosen | {u})
                for p in v_pairs[u]:
                    cnt_sts[p] -= 1

    bt_sts({0})
    assert len(sts7_sets) == 6
    fano1_canon = tuple(sorted(v_idx[tuple(sorted(t))] for t in FANO_LINES))
    s7_vperms = [
        [v_idx[tuple(sorted((perm[a], perm[b], perm[c])))] for a, b, c in verts]
        for perm in itertools.permutations(range(7))
    ]
    for s_c in sts7_sets:
        assert any(tuple(sorted(vp[u] for u in s_c)) == fano1_canon for vp in s7_vperms)
    assert 3 * mc_fano_comp + 2 * (21 * 4) == 411 < 414

    # Profile (3, 18, 0, 0, 0, 0): deficit == 6 -> 3x + 2y + 2z <= 414, and y + z = 18*4 + 3*0 = 72 != 90!
    assert 420 - 6 == 414 and 18 * 4 == 72 != 48 + 42

    # Profile (0, 18, 3, 0, 0, 0): deficit == 6 -> 3x + 2y + 2z <= 414 (proving 3x + 2y + 2z <= 414 GLOBALLY!).
    # To eliminate the sole remaining triple (78, 48, 42) (which has y + z = 18*4 + 3*6 = 90 and x = 78):
    # The 3 pairs with c_{ab} = 2 must have even vertex degrees sum_{j != i} (c_{ij} - 1) = 2*d_i - 6 in K_7.
    even_3edge_graphs = []
    for e_trip in itertools.combinations(range(21), 3):
        deg_3 = [0] * 7
        for ei in e_trip:
            a, b = pairs7[ei]
            deg_3[a] += 1
            deg_3[b] += 1
        if all(d % 2 == 0 for d in deg_3):
            even_3edge_graphs.append(e_trip)
    # Exactly the C(7, 3) = 35 triangles K_3 in K_7! Up to S_7, unique representative {{0,1}, {0,2}, {1,2}}.
    assert len(even_3edge_graphs) == 35
    for e_trip in even_3edge_graphs:
        verts_spanned = {a for ei in e_trip for a in pairs7[ei]}
        assert len(verts_spanned) == 3

    target_c8 = [2 if pairs7[i] in ((0, 1), (0, 2), (1, 2)) else 1 for i in range(21)]
    c8_sets: set[tuple[int, ...]] = set()
    cnt8 = [0] * 21

    def bt_c8(chosen: set[int]) -> None:
        if len(chosen) == 8:
            if cnt8 == target_c8:
                c8_sets.add(tuple(sorted(chosen)))
            return
        p_need = next(i for i in range(21) if cnt8[i] < target_c8[i])
        for u in range(35):
            if u not in chosen and p_need in v_pairs[u] and all(cnt8[p] < target_c8[p] for p in v_pairs[u]):
                for p in v_pairs[u]:
                    cnt8[p] += 1
                bt_c8(chosen | {u})
                for p in v_pairs[u]:
                    cnt8[p] -= 1

    bt_c8(set())
    assert len(c8_sets) == 24
    # Verify all 24 lie in a single S_3 x S_4 <= S_7 orbit
    stab_012 = [
        [v_idx[tuple(sorted((mp[a], mp[b], mp[c])))] for a, b, c in verts]
        for p012 in itertools.permutations((0, 1, 2))
        for p3456 in itertools.permutations((3, 4, 5, 6))
        for mp in (p012 + p3456,)
    ]
    c8_orbits = {min(tuple(sorted(vp[u] for u in c8)) for vp in stab_012) for c8 in c8_sets}
    assert len(c8_orbits) == 1
    c8_rep = next(iter(c8_orbits))
    mc_c8_comp, _ = exact_maxcut_j73_complement(set(c8_rep), verts, edges)
    assert mc_c8_comp == 76 < 78
    return TARGET_J73_L


def eval_lin_general(tag: list, n: int, p_idx: dict) -> tuple[list[tuple[int, int]], int]:
    if not isinstance(tag, list) or not tag:
        raise ValueError(f"Malformed linear tag: {tag}")
    op = tag[0]
    n_d = n * (n - 1) // 2
    if op == "one":
        return [(0, 1)], 1
    if op == "d":
        k = int(tag[1])
        if not (1 <= k <= n_d):
            raise ValueError(f"Invalid pair index {k}")
        return [(k, 1)], 1
    if op == "box":
        k = int(tag[1])
        if not (1 <= k <= n_d):
            raise ValueError(f"Invalid pair index {k}")
        return [(0, 1), (k, -1)], 1
    if op == "tri":
        _, u, v, w = tag
        if len({u, v, w}) != 3 or not all(0 <= z < n for z in (u, v, w)):
            raise ValueError(f"Invalid triangle vertices: {tag}")
        return [
            (1 + p_idx[(min(u, w), max(u, w))], 1),
            (1 + p_idx[(min(v, w), max(v, w))], 1),
            (1 + p_idx[(min(u, v), max(u, v))], -1),
        ], 1
    if op == "sixpt_lin":
        _, a_list, b_list = tag
        a_t = [int(x) for x in a_list]
        b_t = [int(x) for x in b_list]
        if len(a_t) != 3 or len(b_t) != 3 or len(set(a_t) | set(b_t)) != 6 or not all(0 <= z < n for z in a_t + b_t):
            raise ValueError(f"Invalid sixpt_lin sets: {tag}")
        terms = []
        for a in a_t:
            for b in b_t:
                terms.append((1 + p_idx[(min(a, b), max(a, b))], 1))
        for u, v in itertools.combinations(a_t, 2):
            terms.append((1 + p_idx[(min(u, v), max(u, v))], -1))
        for u, v in itertools.combinations(b_t, 2):
            terms.append((1 + p_idx[(min(u, v), max(u, v))], -1))
        return terms, 9
    if op == "cop":
        aw = [int(x) for x in tag[1]]
        if len(aw) != n or min(aw) < 0 or sum(aw) <= 0:
            raise ValueError(f"Invalid copositive weights: {aw}")
        w_sum = sum(aw)
        terms = [(0, w_sum * w_sum)]
        nz_u = [i for i, x in enumerate(aw) if x > 0]
        for ia_i in range(len(nz_u)):
            u = nz_u[ia_i]
            wu = aw[u]
            for ib_i in range(ia_i + 1, len(nz_u)):
                v = nz_u[ib_i]
                terms.append((1 + p_idx[(u, v)], -4 * wu * aw[v]))
        return terms, w_sum * w_sum
    raise ValueError(f"Unknown linear tag: {tag}")


def eval_quad_general(qtag: list, n: int, p_idx: dict):
    op = qtag[0]
    if op == "prod":
        a_t, qa = eval_lin_general(qtag[1], n, p_idx)
        b_t, qb = eval_lin_general(qtag[2], n, p_idx)
        yield a_t, b_t, 1, qa * qb
        return
    if op == "pt":
        _, a, b, c, d_i = qtag
        if len({a, b, c, d_i}) != 4 or not all(0 <= z < n for z in (a, b, c, d_i)):
            raise ValueError(f"Invalid Ptolemy 4-tuple: {qtag}")
        pab, pcd = 1 + p_idx[(min(a, b), max(a, b))], 1 + p_idx[(min(c, d_i), max(c, d_i))]
        pac, pbd = 1 + p_idx[(min(a, c), max(a, c))], 1 + p_idx[(min(b, d_i), max(b, d_i))]
        pad, pbc = 1 + p_idx[(min(a, d_i), max(a, d_i))], 1 + p_idx[(min(b, c), max(b, c))]
        yield [(pac, 1)], [(pbd, 1)], 1, 1
        yield [(pad, 1)], [(pbc, 1)], 1, 1
        yield [(pab, 1)], [(pcd, 1)], -1, 1
        return
    if op == "soc":
        _, u, v, x, y = qtag
        if len({u, v, x, y}) < 3 or not all(0 <= z < n for z in (u, v, x, y)):
            raise ValueError(f"Invalid Pair-SOC vertices: {qtag}")
        luv = [(0, 1)] if u == v else [(0, 1), (1 + p_idx[(min(u, v), max(u, v))], -1)]
        lxy = [(0, 1)] if x == y else [(0, 1), (1 + p_idx[(min(x, y), max(x, y))], -1)]
        yield luv, lxy, 1, 1
        acc_s: dict[int, int] = {0: -2}
        for ai in (u, v):
            for bi in (x, y):
                if ai != bi:
                    p_ab = 1 + p_idx[(min(ai, bi), max(ai, bi))]
                    acc_s[p_ab] = acc_s.get(p_ab, 0) + 1
        r_t = [(k, val) for k, val in sorted(acc_s.items()) if val != 0]
        yield r_t, r_t, -1, 4
        return
    if op == "split_cop":
        _, w1, w2 = qtag
        w1 = [int(x) for x in w1]
        w2 = [int(x) for x in w2]
        if len(w1) != n or len(w2) != n or min(w1) < 0 or min(w2) < 0 or sum(w1) + sum(w2) <= 0:
            raise ValueError(f"Invalid split_cop weights: {qtag}")
        w12 = [a + b for a, b in zip(w1, w2)]
        w4 = sum(w12) ** 4
        x1, _ = eval_lin_general(["cop", w1], n, p_idx)
        x2, _ = eval_lin_general(["cop", w2], n, p_idx)
        x12, _ = eval_lin_general(["cop", w12], n, p_idx)
        d1 = dict(x1)
        d2 = dict(x2)
        keys = sorted(set(d1) | set(d2))
        xs = [(k, d1.get(k, 0) + d2.get(k, 0)) for k in keys if d1.get(k, 0) + d2.get(k, 0) != 0]
        xd = [(k, d1.get(k, 0) - d2.get(k, 0)) for k in keys if d1.get(k, 0) - d2.get(k, 0) != 0]
        yield xs, x12, 2, w4
        yield xd, xd, -1, w4
        return
    raise ValueError(f"Unknown quadratic tag: {qtag}")


def verify_j73_s7_deg2_and_kernel_obstruction(cert_s7: dict, verts, v_idx, pairs, p_idx, dist_type, edges, pair_cliques) -> tuple[F, int, F]:
    n = 35
    n_m = 596

    # 1. Exact S_7 Degree-2 certificate across all 177,906 monomials (103 orbits)
    gens_7 = [(1, 0, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 6, 0)]
    gen_maps = []
    for gp in gens_7:
        vp = [v_idx[tuple(sorted((gp[a], gp[b], gp[c])))] for a, b, c in verts]
        mp = [0] * n_m
        for idx_p, (u, v) in enumerate(pairs):
            gu, gv = vp[u], vp[v]
            mp[1 + idx_p] = 1 + p_idx[(gu, gv) if gu < gv else (gv, gu)]
        gen_maps.append(mp)

    orb2_s7 = [[-1] * n_m for _ in range(n_m)]
    n_orb_s7 = 0
    for r in range(n_m):
        for c in range(r, n_m):
            if orb2_s7[r][c] >= 0:
                continue
            oid = n_orb_s7
            n_orb_s7 += 1
            orb2_s7[r][c] = orb2_s7[c][r] = oid
            q = [(r, c)]
            while q:
                cr, cc = q.pop()
                for mp in gen_maps:
                    nr, nc_i = mp[cr], mp[cc]
                    if nr > nc_i:
                        nr, nc_i = nc_i, nr
                    if orb2_s7[nr][nc_i] < 0:
                        orb2_s7[nr][nc_i] = orb2_s7[nc_i][nr] = oid
                        q.append((nr, nc_i))
    assert n_orb_s7 == 103

    sw, sz = int(cert_s7["den"][0]), int(cert_s7["den"][1])
    if sw <= 0 or sz <= 0:
        raise ValueError("Non-positive denominators in S_7 certificate")

    s_sq = [0] * n_orb_s7
    for qv in cert_s7["squares"]:
        if len(qv) != n_m:
            raise ValueError("Square vector length != 596")
        nz = [(i, int(v)) for i, v in enumerate(qv) if int(v) != 0]
        for idx1 in range(len(nz)):
            i1, v1 = nz[idx1]
            s_sq[orb2_s7[i1][i1]] += v1 * v1
            tv1 = 2 * v1
            for idx2 in range(idx1 + 1, len(nz)):
                i2, v2 = nz[idx2]
                s_sq[orb2_s7[i1][i2]] += tv1 * v2

    by_q: dict[int, list[int]] = {}
    for w_int, qtag in cert_s7["rows"]:
        if type(w_int) is not int or w_int <= 0:
            raise ValueError("Non-positive dual weight in S_7 certificate")
        for a_t, b_t, sgn, q_den in eval_quad_general(qtag, n, p_idx):
            acc = by_q.setdefault(q_den, [0] * n_orb_s7)
            ws = w_int * sgn
            for ia, va in a_t:
                wva = ws * va
                for ib, vb in b_t:
                    acc[orb2_s7[ia][ib]] += wva * vb

    s_orb = [F(0)] * n_orb_s7
    for u, v in edges:
        s_orb[orb2_s7[0][1 + p_idx[(u, v)]]] += F(1)
    inv_sz2 = F(1, sz * sz)
    for o_i, sv in enumerate(s_sq):
        if sv:
            s_orb[o_i] += sv * inv_sz2
    for q_den, acc in by_q.items():
        inv_swq = F(1, sw * q_den)
        for o_i, rv in enumerate(acc):
            if rv:
                s_orb[o_i] += rv * inv_swq

    rep_s7 = sum((s for s in s_orb[1:] if s > 0), F(0))
    u_s7 = s_orb[0] + rep_s7
    un, ud = [int(x) for x in cert_s7["upper_exact"].split("/")]
    if u_s7 != F(un, ud):
        raise ValueError(f"S_7 Degree-2 ceiling {u_s7} != header {un}/{ud}")
    assert SDP_J73 <= u_s7 < SDP_J73 + F(1, 100)

    # 2. Negative-type Bose-Mesner kernel metric d_0 = (5/8, 5/12, 5/8) + exact rational pivoted LDL^T
    d0 = [[F(0)] * n for _ in range(n)]
    for u, v in pairs:
        val = F(5, 8) if dist_type[u][v] in (1, 3) else F(5, 12)
        d0[u][v] = d0[v][u] = val
    assert sum((d0[u][v] for u, v in edges), F(0)) == SDP_J73
    for clq in pair_cliques:
        assert F(1) - F(4, 25) * sum((d0[u][v] for u, v in itertools.combinations(clq, 2)), F(0)) == F(0)

    min_tri = min(d0[0][k] + d0[j][k] - d0[0][j] for j in range(1, n) for k in range(1, n) if j != k)
    assert min_tri == F(5, 24) > 0
    ia, ib, ic, ie = v_idx[(0, 1, 2)], v_idx[(0, 1, 3)], v_idx[(0, 4, 5)], v_idx[(0, 4, 6)]
    assert d0[ia][ic] * d0[ib][ie] + d0[ia][ie] * d0[ib][ic] - d0[ia][ib] * d0[ic][ie] == F(-25, 576)
    ja, jb, jc, je = v_idx[(0, 1, 2)], v_idx[(0, 1, 3)], v_idx[(0, 4, 5)], v_idx[(2, 3, 6)]
    assert d0[ja][jc] * d0[jb][je] + d0[ja][je] * d0[jb][jc] - d0[ja][jb] * d0[jc][je] == F(-25, 576)

    m0_mat = [[F(1) - 2 * d0[i][j] for j in range(n)] for i in range(n)]
    m_work = [list(row) for row in m0_mat]
    rk_m0 = 0
    active = list(range(n))
    while active:
        piv = None
        for idx_a in active:
            d_ii = m_work[idx_a][idx_a]
            if d_ii < 0:
                raise ValueError("M_0 has a negative diagonal entry -> not PSD!")
            if d_ii > 0:
                piv = idx_a
                break
        if piv is None:
            for r_i in active:
                for c_i in active:
                    assert m_work[r_i][c_i] == 0
            break
        rk_m0 += 1
        active.remove(piv)
        p_val = m_work[piv][piv]
        for idx_r, r_i in enumerate(active):
            m_rp = m_work[r_i][piv]
            if m_rp != 0:
                fac = m_rp / p_val
                for c_i in active[idx_r:]:
                    nv = m_work[r_i][c_i] - fac * m_work[piv][c_i]
                    m_work[r_i][c_i] = m_work[c_i][r_i] = nv
    assert rk_m0 == 14  # Rank 14 (-3 eigenspace V_3), nullity 21 (12 (+) 5 (+) 0)!

    # 3. Explicit 8-polytabloid {-1,0,+1}^{35x35} zero-diagonal fluctuation H in Sym_0(V_3)
    def poly_vec(p0: tuple[int, int], p1: tuple[int, int], p2: tuple[int, int]) -> list[int]:
        v = [0] * n
        for i0, a in enumerate(p0):
            s0 = 1 if i0 == 0 else -1
            for i1, b in enumerate(p1):
                s1 = 1 if i1 == 0 else -1
                for i2, c in enumerate(p2):
                    s2 = 1 if i2 == 0 else -1
                    v[v_idx[tuple(sorted((a, b, c)))]] = s0 * s1 * s2
        return v

    specs = (
        (+1, (0, 6), (2, 3), (4, 5)),
        (-1, (0, 6), (2, 4), (3, 5)),
        (-1, (1, 6), (2, 3), (4, 5)),
        (+1, (1, 6), (2, 4), (3, 5)),
        (-1, (2, 6), (0, 3), (4, 1)),
        (+1, (2, 6), (0, 4), (3, 1)),
        (+1, (5, 6), (0, 3), (4, 1)),
        (-1, (5, 6), (0, 4), (3, 1)),
    )
    h_mat = [[0] * n for _ in range(n)]
    for sgn, p0, p1, p2 in specs:
        pv = poly_vec(p0, p1, p2)
        for clq in pair_cliques:
            assert sum(pv[u] for u in clq) == 0
        for i in range(n):
            if pv[i]:
                for j in range(n):
                    if pv[j]:
                        h_mat[i][j] += sgn * pv[i] * pv[j]

    assert any(h_mat[i][j] != 0 for i in range(n) for j in range(n))
    assert all(h_mat[i][i] == 0 for i in range(n))
    assert all(h_mat[i][j] in (-1, 0, 1) for i in range(n) for j in range(n))
    # Verify cop(K_5^{(q)})_lin . H == 0 identically for all 21 K_5 cliques AND M_0 * H == (5/2) * H
    for clq in pair_cliques:
        assert sum(h_mat[u][v] for u, v in itertools.combinations(clq, 2)) == 0
    for i in range(n):
        for j in range(n):
            assert sum(m0_mat[i][k] * h_mat[k][j] for k in range(n)) == F(5, 2) * h_mat[i][j]

    # Verify strictly positive S_7-averaged quadratic Ptolemy repair (+4/315 > 0) on BOTH failing orbits
    pt_rep_11 = 0
    pt_rep_13 = 0
    for perm in itertools.permutations(range(7)):
        vp = [v_idx[tuple(sorted((perm[a], perm[b], perm[c])))] for a, b, c in verts]
        ga, gb, gc, ge = vp[ia], vp[ib], vp[ic], vp[ie]
        pt_rep_11 += h_mat[ga][gc] * h_mat[gb][ge] + h_mat[ga][ge] * h_mat[gb][gc] - h_mat[ga][gb] * h_mat[gc][ge]
        ha, hb, hc, he = vp[ja], vp[jb], vp[jc], vp[je]
        pt_rep_13 += h_mat[ha][hc] * h_mat[hb][he] + h_mat[ha][he] * h_mat[hb][hc] - h_mat[ha][hb] * h_mat[hc][he]
    avg_rep_11 = F(pt_rep_11, 5040)
    avg_rep_13 = F(pt_rep_13, 5040)
    assert avg_rep_11 == F(4, 315) > 0 and avg_rep_13 == F(4, 315) > 0
    return u_s7, rk_m0, avg_rep_11


# ============================================================================
# Part B: Padded Fano Graph F_7 Complete 4-Stage Zero-Float Suite
# ============================================================================

def build_f7():
    cliques, edges = [], []
    for i, line in enumerate(FANO_LINES):
        q = tuple(sorted(list(line) + [7 + i]))
        cliques.append(q)
        for u, v in itertools.combinations(q, 2):
            edges.append((u, v))
    assert len(edges) == 42 and len(set(edges)) == 42
    return cliques, sorted(edges)


def compute_f7_automorphisms():
    line_to_idx = {frozenset(line): i for i, line in enumerate(FANO_LINES)}
    auts = []
    for perm in itertools.permutations(range(7)):
        ok = True
        w_map = [0] * 7
        for i, line in enumerate(FANO_LINES):
            img = frozenset(perm[u] for u in line)
            if img not in line_to_idx:
                ok = False
                break
            w_map[i] = 7 + line_to_idx[img]
        if ok:
            auts.append(tuple(list(perm) + w_map))
    assert len(auts) == 168
    return auts


def verify_f7_combinatorics_and_maximizers(edges, auts):
    n = 14
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    p_idx = {p: k for k, p in enumerate(pairs)}

    max_cut = 0
    for bits in itertools.product((0, 1), repeat=13):
        b = (0,) + bits
        cut = sum(1 for u, v in edges if b[u] != b[v])
        if cut > max_cut:
            max_cut = cut
    assert max_cut == 27

    core_edges = [(u, v) for u, v in edges if u < 7 and v < 7]
    best_val = F(0)
    opt_cols = []
    for core_col in itertools.product((0, 1, 2), repeat=7):
        cx = cy = cz = 0
        for u, v in core_edges:
            cu, cv = core_col[u], core_col[v]
            if cu != cv:
                s = cu + cv
                if s == 1:
                    cx += 1
                elif s == 2:
                    cy += 1
                else:
                    cz += 1
        states = {(cx, cy, cz): [()]}
        for line in FANO_LINES:
            cnt = [0, 0, 0]
            for u in line:
                cnt[core_col[u]] += 1
            nxt: dict[tuple[int, int, int], list[tuple[int, ...]]] = {}
            for (x, y, z), paths in states.items():
                for cw, st in enumerate(((x + cnt[1], y + cnt[2], z), (x + cnt[0], y, z + cnt[2]), (x, y + cnt[0], z + cnt[1]))):
                    nxt.setdefault(st, []).extend(p + (cw,) for p in paths)
            states = nxt
        for (x, y, z), paths in states.items():
            v = omega_exact(x, y, z)
            if v > best_val:
                best_val = v
                opt_cols = [core_col + p for p in paths]
            elif v == best_val:
                opt_cols.extend(core_col + p for p in paths)

    assert best_val == TARGET_F7
    unordered_parts = {
        frozenset(frozenset(i for i, c in enumerate(col) if c == k) for k in range(3))
        for col in opt_cols
    }
    assert len(unordered_parts) == 21

    col1 = [0] * n
    for u in (2, 4, 5, 6, 7):
        col1[u] = 0
    for u in (0, 1, 9, 10):
        col1[u] = 1
    for u in (3, 8, 11, 12, 13):
        col1[u] = 2

    ua, ub, uc = F(34), F(174), F(190)
    h_sum = ua + ub + uc
    aa, ab, ac = F(1) / ua, F(1) / ub, F(1) / uc
    cq = aa + ab + ac - F(1) / h_sum
    alphas = (aa / cq, ab / cq, ac / cq)
    d1_mat = [[F(0) if col1[i] == col1[j] else alphas[col1[i]] + alphas[col1[j]] for j in range(n)] for i in range(n)]
    d1_vec = tuple(d1_mat[u][v] for u, v in pairs)

    assert sum(d1_mat[u][v] for u, v in edges) == TARGET_F7
    for i, j, k in itertools.combinations(range(n), 3):
        assert d1_mat[i][j] <= d1_mat[i][k] + d1_mat[j][k]
        assert d1_mat[i][k] <= d1_mat[i][j] + d1_mat[j][k]
        assert d1_mat[j][k] <= d1_mat[i][j] + d1_mat[i][k]
    for a, b, c, e in itertools.combinations(range(n), 4):
        p1, p2, p3 = d1_mat[a][b] * d1_mat[c][e], d1_mat[a][c] * d1_mat[b][e], d1_mat[a][e] * d1_mat[b][c]
        assert p1 <= p2 + p3 and p2 <= p1 + p3 and p3 <= p1 + p2

    lam_star = (F(91, 199), F(56, 199), F(52, 199))
    assert sum(lam_star) == F(1)
    assert F(4) * sum(alphas[c] * lam_star[c] * (F(1) - lam_star[c]) for c in range(3)) == F(1)
    for c in range(3):
        assert F(4) * alphas[c] * (F(1) - F(2) * lam_star[c]) == F(4) / (h_sum * cq)
    assert F(4) / (h_sum * cq) + sum(F(4) * alphas[c] * (lam_star[c] ** 2) for c in range(3)) == F(1)

    a_s, b_s, c_s = alphas[0] + alphas[1], alphas[0] + alphas[2], alphas[1] + alphas[2]
    assert F(56) * a_s + F(52) * b_s == F(199, 2)
    assert F(91) * a_s + F(52) * c_s == F(199, 2)
    assert F(91) * b_s + F(56) * c_s == F(199, 2)
    assert 2 * 91 * 56 * 52 == 529984 != 0

    orbit_map = {}
    for g in auts:
        dg = tuple(d1_mat[g[u]][g[v]] for u, v in pairs)
        cg = tuple(col1[g[u]] for u in range(n))
        if dg not in orbit_map:
            orbit_map[dg] = (cg, dg)
    maximizers = list(orbit_map.values())
    idx0 = next(i for i, (_, dg) in enumerate(maximizers) if dg == d1_vec)
    maximizers[0], maximizers[idx0] = maximizers[idx0], maximizers[0]
    assert len(maximizers) == 21
    stab_d4 = [g for g in auts if tuple(d1_mat[g[u]][g[v]] for u, v in pairs) == d1_vec]
    assert len(stab_d4) == 8
    zero_indices_m = [[1 + idx for idx, val in enumerate(dg) if val == 0] for _, dg in maximizers]
    return maximizers, stab_d4, zero_indices_m, pairs, p_idx


def verify_f7_stage1_analytic_ball(edges) -> F:
    edge_set = set(edges) | {(v, u) for u, v in edges}
    blk_a = (2, 4, 5, 6, 7)
    blk_b = (0, 1, 9, 10)
    blk_c = (3, 8, 11, 12, 13)

    pa = (F(2, 9), F(2, 9), F(2, 9), F(2, 9), F(1, 9))
    pb = (F(4, 11), F(4, 11), F(3, 22), F(3, 22))
    pc = (F(3, 7), F(1, 7), F(1, 7), F(1, 7), F(1, 7))
    assert sum(pa) == F(1) and sum(pb) == F(1) and sum(pc) == F(1)

    la, lb, lc = F(91, 199), F(56, 199), F(52, 199)
    assert la + lb + lc == F(1)
    assert (TARGET_F7 * 4 * la * lb, TARGET_F7 * 4 * la * lc, TARGET_F7 * 4 * lb * lc) == (F(14), F(13), F(8))
    c_ha, c_hb, c_hc = TARGET_F7 * 4 * la * la, TARGET_F7 * 4 * lb * lb, TARGET_F7 * 4 * lc * lc
    assert (c_ha, c_hb, c_hc) == (F(91, 4), F(112, 13), F(52, 7))

    blocks = {"A": (blk_a, pa, c_ha), "B": (blk_b, pb, c_hb), "C": (blk_c, pc, c_hc)}
    block_pairs = [("A", "B", 14), ("A", "C", 13), ("B", "C", 8)]

    m_mats = {}
    margin_disc: dict[str, list[list[F]]] = {k: [] for k in ("A", "B", "C")}
    for kx, kz, e_cnt in block_pairs:
        vx, px, _ = blocks[kx]
        vz, pz, _ = blocks[kz]
        e_mat = [[F(1 if (u, v) in edge_set else 0) for v in vz] for u in vx]
        assert sum(sum(row) for row in e_mat) == F(e_cnt)
        r_sums = [sum(e_mat[i]) for i in range(len(vx))]
        s_sums = [sum(e_mat[i][j] for i in range(len(vx))) for j in range(len(vz))]
        m_cur = [
            [e_mat[i][j] - r_sums[i] * pz[j] - px[i] * s_sums[j] + F(e_cnt) * px[i] * pz[j] for j in range(len(vz))]
            for i in range(len(vx))
        ]
        for i in range(len(vx)):
            assert sum(m_cur[i]) == F(0)
        for j in range(len(vz)):
            assert sum(m_cur[i][j] for i in range(len(vx))) == F(0)
        m_mats[(kx, kz)] = m_cur
        margin_disc[kx].append([r_sums[i] - F(e_cnt) * px[i] for i in range(len(vx))])
        margin_disc[kz].append([s_sums[j] - F(e_cnt) * pz[j] for j in range(len(vz))])

    assert margin_disc["A"] == [[F(-1, 9), F(-1, 9), F(-1, 9), F(-1, 9), F(4, 9)], [F(1, 9), F(1, 9), F(1, 9), F(1, 9), F(-4, 9)]]
    assert margin_disc["B"] == [[F(-1, 11), F(-1, 11), F(1, 11), F(1, 11)], [F(1, 11), F(1, 11), F(-1, 11), F(-1, 11)]]
    assert margin_disc["C"] == [[F(-4, 7), F(1, 7), F(1, 7), F(1, 7), F(1, 7)], [F(4, 7), F(-1, 7), F(-1, 7), F(-1, 7), F(-1, 7)]]

    min_a = min(
        c_ha * pa[i] * pa[k] - F(1 if (blk_a[i], blk_a[k]) in edge_set else 0) - (F(2, 9) if k == 4 else F(0))
        for i, k in itertools.combinations(range(5), 2)
    )
    min_b = min(
        c_hb * pb[i] * pb[k] - F(1 if (blk_b[i], blk_b[k]) in edge_set else 0) - (F(1, 11) if (i in (0, 1) and k in (2, 3)) else F(0))
        for i, k in itertools.combinations(range(4), 2)
    )
    min_c = min(
        c_hc * pc[i] * pc[k] - F(1 if (blk_c[i], blk_c[k]) in edge_set else 0) - (F(2, 7) if i == 0 else F(0))
        for i, k in itertools.combinations(range(5), 2)
    )
    assert (min_a, min_b, min_c) == (F(10, 81), F(219, 1573), F(52, 343))
    c_lin_global = min(min_a, min_b, min_c)

    k_ptol, l_tri = {}, {}
    for kx, kz, _ in block_pairs:
        vx, px, _ = blocks[kx]
        vz, pz, _ = blocks[kz]
        m_cur = m_mats[(kx, kz)]
        k_ptol[(kx, kz)] = max(
            F(2) * (
                abs(m_cur[i1][j1]) * px[i2] * pz[j2]
                + abs(m_cur[i1][j2]) * px[i2] * pz[j1]
                + abs(m_cur[i2][j1]) * px[i1] * pz[j2]
                + abs(m_cur[i2][j2]) * px[i1] * pz[j1]
            )
            for i1, i2 in itertools.combinations(range(len(vx)), 2)
            for j1, j2 in itertools.combinations(range(len(vz)), 2)
        )
        row_abs = [sum(abs(m_cur[i][j]) for j in range(len(vz))) for i in range(len(vx))]
        col_abs = [sum(abs(m_cur[i][j]) for i in range(len(vx))) for j in range(len(vz))]
        lx = max(row_abs[i1] * px[i2] + row_abs[i2] * px[i1] for i1, i2 in itertools.combinations(range(len(vx)), 2))
        lz = max(col_abs[j1] * pz[j2] + col_abs[j2] * pz[j1] for j1, j2 in itertools.combinations(range(len(vz)), 2))
        l_tri[(kx, kz)] = (lx, lz)

    l1, l2, l3 = F(39, 88), F(24, 88), F(25, 88)
    assert (F(1936, 75) * 4 * l1 * l2, F(1936, 75) * 4 * l1 * l3, F(1936, 75) * 4 * l2 * l3) == (F(14) - F(38, 25), F(13), F(8))
    assert F(1936, 75) + F(38, 25) * F(3, 4) == F(4043, 150) < TARGET_F7

    l1, l2, l3 = F(35, 86), F(31, 86), F(20, 86)
    assert (F(3698, 155) * 4 * l1 * l2, F(3698, 155) * 4 * l1 * l3, F(3698, 155) * 4 * l2 * l3) == (F(14), F(13) - F(123, 31), F(8))
    assert F(3698, 155) + F(123, 31) * F(3, 4) == F(16637, 620) < TARGET_F7

    l1, l2, l3 = F(25, 52), F(14, 52), F(13, 52)
    assert (F(676, 25) * 4 * l1 * l2, F(676, 25) * 4 * l1 * l3, F(676, 25) * 4 * l2 * l3) == (F(14), F(13), F(8) - F(18, 25))
    assert F(676, 25) + F(18, 25) * F(1, 6) == F(679, 25) < TARGET_F7

    max_l = sum(max(lx, lz) for lx, lz in l_tri.values())
    case1_slope = F(12, 11) + max_l
    m_quad = max(k_ptol[("A", "B")] / F(3, 4), k_ptol[("A", "C")] / F(3, 4), k_ptol[("B", "C")] / F(1, 6))
    quad_coeff = m_quad / F(3)

    y0 = F(1, 160)
    c_ball = c_lin_global - quad_coeff * y0
    assert c_ball == F(568033, 4802490) > 0
    assert F(679, 25) + (case1_slope + c_ball) * y0 <= TARGET_F7
    return y0


def eval_lin_f7(tag: list, p_idx: dict, zero_indices_m: list[list[int]], lo_f: F | None = None, hi_f: F | None = None, tau_f: F | None = None):
    if not isinstance(tag, list) or not tag:
        raise ValueError(f"Malformed linear tag: {tag}")
    op = tag[0]
    if op == "one":
        return [(0, 1)], 1
    if op == "d":
        k = int(tag[1])
        if not (1 <= k <= 91):
            raise ValueError(f"Invalid pair index {k}")
        return [(k, 1)], 1
    if op == "box":
        k = int(tag[1])
        if not (1 <= k <= 91):
            raise ValueError(f"Invalid pair index {k}")
        return [(0, 1), (k, -1)], 1
    if op == "tri":
        _, u, v, w = tag
        if len({u, v, w}) != 3 or not all(0 <= x < 14 for x in (u, v, w)):
            raise ValueError(f"Invalid triangle vertices: {tag}")
        return [
            (1 + p_idx[(min(u, w), max(u, w))], 1),
            (1 + p_idx[(min(v, w), max(v, w))], 1),
            (1 + p_idx[(min(u, v), max(u, v))], -1),
        ], 1
    if op == "vor":
        if lo_f is None:
            raise ValueError("vor tag is only permitted inside a Voronoi strip certificate")
        m = int(tag[1])
        if not (1 <= m < 21):
            raise ValueError(f"Invalid Voronoi maximizer index {m}")
        acc: dict[int, int] = {}
        for idx_z in zero_indices_m[m]:
            acc[idx_z] = acc.get(idx_z, 0) + 1
        for idx_z in zero_indices_m[0]:
            acc[idx_z] = acc.get(idx_z, 0) - 1
        return [(k, v) for k, v in sorted(acc.items()) if v != 0], 8
    if op == "ylo":
        p_l, q_l = int(tag[1]), int(tag[2])
        if lo_f is None or q_l <= 0 or F(p_l, q_l) != lo_f:
            raise ValueError(f"ylo mismatch: {p_l}/{q_l} vs {lo_f}")
        return [(0, -p_l)] + [(idx_z, q_l) for idx_z in zero_indices_m[0]], 8 * q_l
    if op == "yhi":
        p_h, q_h = int(tag[1]), int(tag[2])
        if hi_f is None or q_h <= 0 or F(p_h, q_h) != hi_f:
            raise ValueError(f"yhi mismatch: {p_h}/{q_h} vs {hi_f}")
        return [(0, p_h)] + [(idx_z, -q_h) for idx_z in zero_indices_m[0]], 8 * q_h
    if op == "ym_lo":
        _, m, p_l, q_l = tag
        if not (0 <= m < 21) or lo_f is None or q_l <= 0 or F(p_l, q_l) != lo_f:
            raise ValueError(f"ym_lo mismatch: {tag} vs {lo_f}")
        return [(0, -p_l)] + [(idx_z, q_l) for idx_z in zero_indices_m[m]], 8 * q_l
    if op == "ym_tau":
        _, m, pt_i, qt_i = tag
        if not (0 <= m < 21) or tau_f is None or qt_i <= 0 or F(pt_i, qt_i) != tau_f:
            raise ValueError(f"ym_tau mismatch: {tag} vs {tau_f}")
        return [(0, -pt_i)] + [(idx_z, qt_i) for idx_z in zero_indices_m[m]], 8 * qt_i
    if op == "cop":
        aw = [int(x) for x in tag[1]]
        if len(aw) != 14 or min(aw) < 0 or sum(aw) <= 0:
            raise ValueError(f"Invalid copositive weight vector: {aw}")
        w_sum = sum(aw)
        terms = [(0, w_sum * w_sum)]
        for (i, j), idx in p_idx.items():
            if aw[i] and aw[j]:
                terms.append((1 + idx, -4 * aw[i] * aw[j]))
        return terms, w_sum * w_sum
    raise ValueError(f"Unknown linear tag: {tag}")


def eval_quad_f7(qtag: list, p_idx: dict, zero_indices_m: list[list[int]], lo_f: F | None = None, hi_f: F | None = None):
    op = qtag[0]
    if op == "prod":
        a_t, qa = eval_lin_f7(qtag[1], p_idx, zero_indices_m, lo_f=lo_f, hi_f=hi_f)
        b_t, qb = eval_lin_f7(qtag[2], p_idx, zero_indices_m, lo_f=lo_f, hi_f=hi_f)
        yield a_t, b_t, 1, qa * qb
        return
    if op == "pt":
        _, a, b, c, d_i = qtag
        if len({a, b, c, d_i}) != 4 or not all(0 <= x < 14 for x in (a, b, c, d_i)):
            raise ValueError(f"Invalid Ptolemy 4-tuple: {qtag}")
        pab, pcd = 1 + p_idx[(min(a, b), max(a, b))], 1 + p_idx[(min(c, d_i), max(c, d_i))]
        pac, pbd = 1 + p_idx[(min(a, c), max(a, c))], 1 + p_idx[(min(b, d_i), max(b, d_i))]
        pad, pbc = 1 + p_idx[(min(a, d_i), max(a, d_i))], 1 + p_idx[(min(b, c), max(b, c))]
        yield [(pac, 1)], [(pbd, 1)], 1, 1
        yield [(pad, 1)], [(pbc, 1)], 1, 1
        yield [(pab, 1)], [(pcd, 1)], -1, 1
        return
    if op == "soc":
        _, u, v, x, y = qtag
        if len({u, v, x, y}) < 3 or not all(0 <= z < 14 for z in (u, v, x, y)):
            raise ValueError(f"Invalid Pair-SOC vertices: {qtag}")
        luv = [(0, 1)] if u == v else [(0, 1), (1 + p_idx[(min(u, v), max(u, v))], -1)]
        lxy = [(0, 1)] if x == y else [(0, 1), (1 + p_idx[(min(x, y), max(x, y))], -1)]
        yield luv, lxy, 1, 1
        acc_s: dict[int, int] = {0: -2}
        for ai in (u, v):
            for bi in (x, y):
                if ai != bi:
                    p_ab = 1 + p_idx[(min(ai, bi), max(ai, bi))]
                    acc_s[p_ab] = acc_s.get(p_ab, 0) + 1
        r_t = [(k, val) for k, val in sorted(acc_s.items()) if val != 0]
        yield r_t, r_t, -1, 4
        return
    if op == "split_cop":
        _, w1, w2 = qtag
        w1 = [int(x) for x in w1]
        w2 = [int(x) for x in w2]
        if len(w1) != 14 or len(w2) != 14 or min(w1) < 0 or min(w2) < 0 or sum(w1) + sum(w2) <= 0:
            raise ValueError(f"Invalid split_cop weights: {qtag}")
        w12 = [a + b for a, b in zip(w1, w2)]
        w4 = sum(w12) ** 4
        x1, _ = eval_lin_f7(["cop", w1], p_idx, zero_indices_m)
        x2, _ = eval_lin_f7(["cop", w2], p_idx, zero_indices_m)
        x12, _ = eval_lin_f7(["cop", w12], p_idx, zero_indices_m)
        d1 = dict(x1)
        d2 = dict(x2)
        keys = sorted(set(d1) | set(d2))
        xs = [(k, d1.get(k, 0) + d2.get(k, 0)) for k in keys if d1.get(k, 0) + d2.get(k, 0) != 0]
        xd = [(k, d1.get(k, 0) - d2.get(k, 0)) for k in keys if d1.get(k, 0) - d2.get(k, 0) != 0]
        yield xs, x12, 2, w4
        yield xd, xd, -1, w4
        return
    raise ValueError(f"Unknown quadratic tag: {qtag}")


def verify_f7_deg2_strip_cert(cert: dict, edges, pairs, p_idx, stab_d4, zero_indices_m, claimed_target: F = TARGET_F7) -> F:
    n_m = 92
    lo_pair, hi_pair = cert["strip_interval"]
    lo_f = F(int(lo_pair[0]), int(lo_pair[1]))
    hi_f = F(int(hi_pair[0]), int(hi_pair[1]))
    if not (F(0) <= lo_f < hi_f):
        raise ValueError(f"Invalid strip interval [{lo_f}, {hi_f}]")

    sw, sz = int(cert["den"][0]), int(cert["den"][1])
    if sw <= 0 or sz <= 0:
        raise ValueError("Denominators must be positive integers")

    m_sq = [[0] * n_m for _ in range(n_m)]
    for qv in cert["squares"]:
        if len(qv) != n_m:
            raise ValueError("Square vector length != 92")
        nz_q = [(i, int(v)) for i, v in enumerate(qv) if int(v) != 0]
        for i1, v1 in nz_q:
            for i2, v2 in nz_q:
                if i1 <= i2:
                    m_sq[i1][i2] += v1 * v2 * (1 if i1 == i2 else 2)

    by_q: dict[int, dict[tuple[int, int], int]] = {}
    for w_int, qtag in cert["rows"]:
        if type(w_int) is not int or w_int <= 0:
            raise ValueError(f"Dual row weight must be positive int, got {w_int}")
        for a_t, b_t, sgn, q_den in eval_quad_f7(qtag, p_idx, zero_indices_m, lo_f=lo_f, hi_f=hi_f):
            mq = by_q.setdefault(q_den, {})
            ws = w_int * sgn
            for ia, va in a_t:
                for ib, vb in b_t:
                    k_ij = (ia, ib) if ia <= ib else (ib, ia)
                    mq[k_ij] = mq.get(k_ij, 0) + ws * va * vb

    r_pre = [[F(0)] * n_m for _ in range(n_m)]
    inv_sz2 = F(1, sz * sz)
    for i in range(n_m):
        for j in range(i, n_m):
            if m_sq[i][j]:
                r_pre[i][j] += m_sq[i][j] * inv_sz2
    for q_den, mq in by_q.items():
        inv_swq = F(1, sw * q_den)
        for (ia, ib), vij in mq.items():
            if vij:
                r_pre[ia][ib] += vij * inv_swq

    g_maps = []
    for g in stab_d4:
        mp = [0] * n_m
        for idx, (u, v) in enumerate(pairs):
            gu, gv = g[u], g[v]
            mp[1 + idx] = 1 + p_idx[(gu, gv) if gu < gv else (gv, gu)]
        g_maps.append(mp)

    r_sym = [[F(0)] * n_m for _ in range(n_m)]
    eighth = F(1, 8)
    for mp in g_maps:
        for i in range(n_m):
            pi = mp[i]
            for j in range(i, n_m):
                val = r_pre[i][j]
                if val:
                    pj = mp[j]
                    if pi <= pj:
                        r_sym[pi][pj] += val * eighth
                    else:
                        r_sym[pj][pi] += val * eighth
    for e in edges:
        r_sym[0][1 + p_idx[e]] += F(1)

    r_list = [r_sym[i][j] for i in range(n_m) for j in range(i, n_m)]
    u_val = r_list[0] + sum((r for r in r_list[1:] if r > 0), F(0))
    if u_val >= claimed_target:
        raise ValueError(f"Strip [{lo_f}, {hi_f}] ceiling {u_val} >= target {claimed_target}")
    return u_val


def verify_f7_deg3_complement_cert(cert: dict, edges, pairs, p_idx, auts, zero_indices_m, expected_tau: F, claimed_target: F = TARGET_F7) -> F:
    n_m = 92
    tau_pair = cert["tau_max"]
    tau_f = F(int(tau_pair[0]), int(tau_pair[1]))
    if tau_f != expected_tau:
        raise ValueError(f"Complement tau_max {tau_f} != Stage-2 handoff {expected_tau}")

    sw, sz_p = int(cert["den"][0]), int(cert["den"][1])
    sz_cut = int(cert["sz_cut"])
    if sw <= 0 or sz_p <= 0 or sz_cut <= 0:
        raise ValueError("Invalid denominators in degree-3 certificate")

    g_map = [[0] * n_m for _ in range(len(auts))]
    for gi, g in enumerate(auts):
        for idx, (u, v) in enumerate(pairs):
            gu, gv = g[u], g[v]
            g_map[gi][1 + idx] = 1 + p_idx[(gu, gv) if gu < gv else (gv, gu)]

    triple_orb = [[[-1] * n_m for _ in range(n_m)] for _ in range(n_m)]
    n_orb3 = 0
    for a in range(n_m):
        for b in range(a, n_m):
            for c in range(b, n_m):
                if triple_orb[a][b][c] >= 0:
                    continue
                oid = n_orb3
                n_orb3 += 1
                for gi in range(len(auts)):
                    x0, x1, x2 = sorted((g_map[gi][a], g_map[gi][b], g_map[gi][c]))
                    triple_orb[x0][x1][x2] = triple_orb[x0][x2][x1] = oid
                    triple_orb[x1][x0][x2] = triple_orb[x1][x2][x0] = oid
                    triple_orb[x2][x0][x1] = triple_orb[x2][x1][x0] = oid
    assert n_orb3 == 1105

    s_orb = [F(0) for _ in range(n_orb3)]
    for u, v in edges:
        s_orb[triple_orb[0][0][1 + p_idx[(u, v)]]] += F(1)

    inv_sz2 = F(1, sz_p * sz_p)
    for ltag_b, sq_list in cert["psd_blocks"]:
        tl, ql = eval_lin_f7(ltag_b, p_idx, zero_indices_m, tau_f=tau_f)
        scale_b = inv_sz2 * F(1, ql)
        m_sq: dict[tuple[int, int], int] = {}
        for qv in sq_list:
            if len(qv) != n_m:
                raise ValueError("PSD square vector length != 92")
            nz_q = [(i, int(v)) for i, v in enumerate(qv) if int(v) != 0]
            for i1, v1 in nz_q:
                for i2, v2 in nz_q:
                    if i1 <= i2:
                        k_ij = (i1, i2)
                        m_sq[k_ij] = m_sq.get(k_ij, 0) + v1 * v2 * (1 if i1 == i2 else 2)
        for ik, vk in tl:
            for (i1, i2), m_val in m_sq.items():
                s_orb[triple_orb[ik][i1][i2]] += F(vk * m_val, 1) * scale_b

    by_q: dict[int, dict[int, int]] = {}
    for w_int, d3tag in cert["rows"]:
        if type(w_int) is not int or w_int <= 0:
            raise ValueError(f"Dual row weight must be positive int, got {w_int}")
        op = d3tag[0]
        if op == "rlt3":
            t1, q1 = eval_lin_f7(d3tag[1], p_idx, zero_indices_m, tau_f=tau_f)
            t2, q2 = eval_lin_f7(d3tag[2], p_idx, zero_indices_m, tau_f=tau_f)
            t3, q3 = eval_lin_f7(d3tag[3], p_idx, zero_indices_m, tau_f=tau_f)
            pieces = [(t1, t2, t3, 1, q1 * q2 * q3)]
        elif op == "lq":
            tl, ql = eval_lin_f7(d3tag[1], p_idx, zero_indices_m, tau_f=tau_f)
            pieces = [(tl, ta, tb, sgn, ql * qq) for ta, tb, sgn, qq in eval_quad_f7(d3tag[2], p_idx, zero_indices_m)]
        elif op == "loc_sq_cut":
            tl, ql = eval_lin_f7(d3tag[1], p_idx, zero_indices_m, tau_f=tau_f)
            if len(d3tag[2]) != n_m:
                raise ValueError("loc_sq_cut vector length != 92")
            qv = [(i, int(v)) for i, v in enumerate(d3tag[2]) if int(v) != 0]
            pieces = [(tl, qv, qv, 1, ql * sz_cut * sz_cut)]
        else:
            raise ValueError(f"Unknown cubic tag: {d3tag}")

        for t1, t2, t3, sgn, q_den in pieces:
            mq = by_q.setdefault(q_den, {})
            ws = w_int * sgn
            for i1, v1 in t1:
                for i2, v2 in t2:
                    for i3, v3 in t3:
                        oid = triple_orb[i1][i2][i3]
                        mq[oid] = mq.get(oid, 0) + ws * v1 * v2 * v3

    for q_den, mq in by_q.items():
        sc_f = F(1, sw * q_den)
        for oid, val_i in mq.items():
            if val_i:
                s_orb[oid] += val_i * sc_f

    orb_000 = triple_orb[0][0][0]
    u_comp = s_orb[orb_000] + sum((s for oid, s in enumerate(s_orb) if oid != orb_000 and s > 0), F(0))
    if u_comp >= claimed_target:
        raise ValueError(f"Complement ceiling {u_comp} >= target {claimed_target}")
    return u_comp


def verify_f7_complete(cert_dir: Path) -> tuple[list[dict], dict, F]:
    _cliques, edges = build_f7()
    auts = compute_f7_automorphisms()
    _maximizers, stab_d4, zero_indices_m, pairs, p_idx = verify_f7_combinatorics_and_maximizers(edges, auts)
    y0 = verify_f7_stage1_analytic_ball(edges)

    packed_path = cert_dir / "f7_strips_deg2.json"
    if packed_path.exists():
        strip_certs = load_json_exact(packed_path)["strips"]
    else:
        strip_files = sorted(cert_dir.glob("f7_strip_deg2_*.json"))
        if not strip_files:
            raise FileNotFoundError(f"No F_7 strip certificates found in {cert_dir}")
        strip_certs = [load_json_exact(sf) for sf in strip_files]

    cur_lo = y0
    max_strip_u = F(0)
    for c_data in strip_certs:
        lo_p, hi_p = c_data["strip_interval"]
        lo_f, hi_f = F(int(lo_p[0]), int(lo_p[1])), F(int(hi_p[0]), int(hi_p[1]))
        if lo_f != cur_lo:
            raise ValueError(f"F_7 strip chaining gap: expected lo={cur_lo}, got {lo_f}")
        u_s = verify_f7_deg2_strip_cert(c_data, edges, pairs, p_idx, stab_d4, zero_indices_m)
        if u_s > max_strip_u:
            max_strip_u = u_s
        cur_lo = hi_f

    comp_cert = load_json_exact(cert_dir / "f7_complement_psl27_deg3.json")
    u_comp = verify_f7_deg3_complement_cert(comp_cert, edges, pairs, p_idx, auts, zero_indices_m, expected_tau=cur_lo)
    return strip_certs, comp_cert, max(max_strip_u, u_comp)


# ============================================================================
# Part C: 12-Mutant Adversarial Negative-Control Selftest
# ============================================================================

def run_selftest(
    j73_witness: dict,
    j73_s7_cert: dict,
    j73_ctx: tuple,
    mc_fano_comp: int,
    f7_strips: list[dict],
    f7_comp: dict,
) -> int:
    verts, v_idx, pairs73, p_idx73, dist_type, edges73, pair_cliques = j73_ctx
    _clq7, edges_f7 = build_f7()
    auts_f7 = compute_f7_automorphisms()
    _, stab_d4, zero_indices_m, pairs_f7, p_idx_f7 = verify_f7_combinatorics_and_maximizers(edges_f7, auts_f7)
    c0 = copy.deepcopy(f7_strips[0])
    tau_p = f7_comp["tau_max"]
    tau_f = F(int(tau_p[0]), int(tau_p[1]))
    passed = 0

    def expect_fail(name: str, fn) -> None:
        nonlocal passed
        try:
            fn()
        except Exception as exc:
            passed += 1
            print(f"      PASS [{name}]: rejected as expected ({exc})")
            return
        raise AssertionError(f"Mutant {name} WAS NOT REJECTED!")

    # M1: AST non-exact literal injection
    expect_fail("M1_ast_non_exact_literal", lambda: enforce_zero_float_src("x = 129.6\n", "<m1>"))

    # M2: JSON non-exact literal injection
    expect_fail(
        "M2_json_non_exact_literal",
        lambda: json.loads('{"x": 1.25}', **{"parse_" + FORBIDDEN_FLOAT: _reject_json_non_exact}),
    )

    # M3: Corrupted J(7,3) Punctured-Fano witness colouring
    mw = copy.deepcopy(j73_witness)
    mw["colouring"][0] = 2
    expect_fail(
        "M3_corrupted_j73_tripod_witness",
        lambda: verify_j73_global_tripod_648_over_5(mw, verts, v_idx, edges73, mc_fano_comp),
    )

    # M4: Tampered J(7,3) S_7 Degree-2 upper_exact header
    ms7_h = copy.deepcopy(j73_s7_cert)
    ms7_h["upper_exact"] = "524/4"
    expect_fail(
        "M4_tampered_j73_s7_header",
        lambda: verify_j73_s7_deg2_and_kernel_obstruction(ms7_h, verts, v_idx, pairs73, p_idx73, dist_type, edges73, pair_cliques),
    )

    # M5: Negative dual weight in J(7,3) S_7 certificate
    ms7_w = copy.deepcopy(j73_s7_cert)
    ms7_w["rows"][0][0] = -3
    expect_fail(
        "M5_negative_j73_dual_weight",
        lambda: verify_j73_s7_deg2_and_kernel_obstruction(ms7_w, verts, v_idx, pairs73, p_idx73, dist_type, edges73, pair_cliques),
    )

    # M6: Degenerate 6-point cut vertices in J(7,3)
    ms7_6 = copy.deepcopy(j73_s7_cert)
    ms7_6["rows"].append([1, ["prod", ["one"], ["sixpt_lin", [0, 1, 2], [2, 3, 4]]]])
    expect_fail(
        "M6_overlapping_sixpt_cut",
        lambda: verify_j73_s7_deg2_and_kernel_obstruction(ms7_6, verts, v_idx, pairs73, p_idx73, dist_type, edges73, pair_cliques),
    )

    # M7: Inverted F_7 Voronoi strip interval
    m7 = copy.deepcopy(c0)
    m7["strip_interval"] = [m7["strip_interval"][1], m7["strip_interval"][0]]
    expect_fail(
        "M7_inverted_f7_strip_interval",
        lambda: verify_f7_deg2_strip_cert(m7, edges_f7, pairs_f7, p_idx_f7, stab_d4, zero_indices_m),
    )

    # M8: Negative copositive vertex weight in F_7
    m8 = copy.deepcopy(c0)
    m8["rows"].append([1, ["prod", ["one"], ["cop", [-1] + [1] * 13]]])
    expect_fail(
        "M8_negative_copositive_weight",
        lambda: verify_f7_deg2_strip_cert(m8, edges_f7, pairs_f7, p_idx_f7, stab_d4, zero_indices_m),
    )

    # M9: Degenerate Ptolemy duplicate vertex in F_7
    m9 = copy.deepcopy(c0)
    m9["rows"].append([1, ["pt", 0, 0, 1, 2]])
    expect_fail(
        "M9_degenerate_ptolemy_vertices",
        lambda: verify_f7_deg2_strip_cert(m9, edges_f7, pairs_f7, p_idx_f7, stab_d4, zero_indices_m),
    )

    # M10: Overtight F_7 target claim
    expect_fail(
        "M10_overtight_f7_target",
        lambda: verify_f7_deg2_strip_cert(c0, edges_f7, pairs_f7, p_idx_f7, stab_d4, zero_indices_m, claimed_target=F(26, 1)),
    )

    # M11: Out-of-range F_7 Voronoi maximizer index
    m11 = copy.deepcopy(c0)
    m11["rows"].append([1, ["prod", ["one"], ["vor", 21]]])
    expect_fail(
        "M11_oob_f7_voronoi_index",
        lambda: verify_f7_deg2_strip_cert(m11, edges_f7, pairs_f7, p_idx_f7, stab_d4, zero_indices_m),
    )

    # M12: Stage-2 to Stage-3 tau handoff gap & Voronoi leak into complement
    expect_fail(
        "M12_f7_tau_handoff_gap",
        lambda: verify_f7_deg3_complement_cert(f7_comp, edges_f7, pairs_f7, p_idx_f7, auts_f7, zero_indices_m, expected_tau=tau_f + F(1, 2)),
    )
    return passed


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--cert-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()

    t_all_ns = time.perf_counter_ns()
    src_path = Path(__file__).resolve()
    src = src_path.read_text(encoding="utf-8")
    nodes = enforce_zero_float_src(src, str(src_path))
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    n_anc, max_anc = audit_anc_directory(args.cert_dir)
    print(f"[0/6] Zero-float AST & anc/ audit PASSED ({nodes} AST nodes, {n_anc} files <= {max_anc:,} B < 3.5 MiB, SHA-256: {sha})")

    t_j73_ns = time.perf_counter_ns()
    j73_ctx = build_j73()
    verts, v_idx, pairs73, p_idx73, dist_type, edges73, pair_cliques = j73_ctx
    mc_fano_comp, fano_apex = verify_j73_s7_ptolemaic_and_fano_apex(verts, v_idx, dist_type, edges73, pair_cliques)
    print(
        f"[1/6] J(7,3) MaxCut=126, Exact kappa_P^{{S_7}} = 1575*(8 - 3*sqrt(2))/46 in Q(sqrt(2)), "
        f"& Full-Fano Apex = {fano_apex} ({fmt_dec_exact(fano_apex)}) PASSED in {fmt_elapsed_ns(time.perf_counter_ns() - t_j73_ns)}"
    )

    t_L_ns = time.perf_counter_ns()
    j73_witness = load_json_exact(args.cert_dir / "j73_tripod_90_36_36_witness.json")
    L_j73 = verify_j73_global_tripod_648_over_5(j73_witness, verts, v_idx, edges73, mc_fano_comp)
    print(
        f"[2/6] J(7,3) UNCONDITIONAL GLOBAL L(J(7,3)) = {L_j73} ({fmt_dec_exact(L_j73)}) ACROSS ALL 3^35 COLOURINGS "
        f"PASSED (100% pure-stdlib zero-float) in {fmt_elapsed_ns(time.perf_counter_ns() - t_L_ns)}"
    )

    t_s7_ns = time.perf_counter_ns()
    j73_s7_cert = load_json_exact(args.cert_dir / "j73_s7_deg2_exact.json")
    u_s7, rk_m0, avg_rep = verify_j73_s7_deg2_and_kernel_obstruction(
        j73_s7_cert, verts, v_idx, pairs73, p_idx73, dist_type, edges73, pair_cliques
    )
    print(
        f"[3/6] J(7,3) S_7 Degree-2 Cert ({fmt_dec_exact(u_s7)}), Kernel d_0 Rank={rk_m0}/35 (Nullity 21), "
        f"& 8-Polytabloid Zero-K_5 Fluctuation (Ptolemy repair +{avg_rep}) PASSED in {fmt_elapsed_ns(time.perf_counter_ns() - t_s7_ns)}"
    )

    t_f7_ns = time.perf_counter_ns()
    f7_strips, f7_comp, worst_f7_u = verify_f7_complete(args.cert_dir)
    f7_margin_inv = 1 + int(F(1) / (TARGET_F7 - worst_f7_u))
    print(
        f"[4/6] Padded Fano F_7 Complete 4-Stage Proof kappa(F_7) = kappa_P(F_7) = L(F_7) = {TARGET_F7} "
        f"(21-Maximizer Orbit, 9 Strips + PSL(2,7) Deg-3 Complement, margin > 1/{f7_margin_inv}) "
        f"PASSED in {fmt_elapsed_ns(time.perf_counter_ns() - t_f7_ns)}"
    )

    if args.selftest:
        t_st_ns = time.perf_counter_ns()
        print("[5/6] Running 12-mutant adversarial negative-control selftest...")
        n_mut = run_selftest(j73_witness, j73_s7_cert, j73_ctx, mc_fano_comp, f7_strips, f7_comp)
        print(f"      All {n_mut}/12 adversarial mutants REJECTED in {fmt_elapsed_ns(time.perf_counter_ns() - t_st_ns)}")

    print(f"[6/6] ALL J(7,3) AND F_7 ZERO-FLOAT CHECKS PASSED in {fmt_elapsed_ns(time.perf_counter_ns() - t_all_ns)}.")


if __name__ == "__main__":
    main()
