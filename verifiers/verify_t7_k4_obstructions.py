#!/usr/bin/env python3
"""Standalone AST-enforced ZERO-FLOAT pure-stdlib exact rational verifier for:
  1. Complete dual-packing classification of non-(2,2)-bipartitionable K_4-decomposed simple graphs
     for t in {4, 5, 6} (0 obstructions across 20 + 195 + 5,514 dual packings) and t = 7 (exactly 7
     canonical non-isomorphic simple graphs across all 235,199 dual packings), verifying minimality
     (core degree in {3, 4}), unique K_4-edge-partition (#K_4 == 7, |Aut(G)| == |Aut(G, K)|), exact
     MaxCut(G), and exact tripod L(G) across all 3^|V| colourings.
  2. Exact zero-float elimination of Class #04 (t7_graph04_deg2_exact.json: kappa_P(G_#04) < 39601/1456).
  3. Universal Stage 1 Analytic Local Conical Rigidity (t7_all5_stage1_analytic_balls.json) across ALL
     13 Aut(G)-orbits of all 5 remaining classes (#07, #05, #06, #01, #03) via cross-block 4-point
     Ptolemy margin transport + two-shell Delta_3 simplex bounding.
  4. Complete 4-stage zero-float verification of every packed closed class in verifiers/ (#02 = F_7,
     #03, #07, #05, #06, plus #01 automatically as soon as packed via --pack-from), proving
     kappa(G) = kappa_P(G) = L(G) = 39601/1456 on each closed class, together with Class #01's
     global Aut(G_#01)-invariant Degree-2 ceiling (t7_g01_global_deg2_aut.json: kappa_P(G_#01) < 2201/80,
     proving g_4(7) = 28 - kappa_P(G_#01) > 39/80 across all 7 classes) and outer Degree-3 complement
     (t7_g01_outer_complement_deg3.json: Omega_{53/4}).
  5. Built-in < 2.8 MiB certificate packer (--pack-from <dir> --pack-classes <ids...>) ensuring every
     JSON file in verifiers/ is strictly < 3.5 MiB with zero nested archives for Hexagon anc/*.
  6. Exact combinatorial tripod ceiling g_4^{tripod}(t) = 1 - (5t-1)^2 / (8t(t+1)(2t-1)) for t = 7..13
     and affine Latin obstruction MaxCut(G_10) = L(G_10) = 39.
  7. 14-mutant adversarial negative-control --selftest.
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
import shutil
import time


FORBIDDEN_FLOAT = "fl" + "oat"
MAX_ANC_FILE_BYTES = 3_670_016  # Strictly < 3.5 MiB uncompressed for Hexagon anc/*
PACK_CHUNK_TARGET_BYTES = 2_800_000  # < 2.67 MiB per packed JSON chunk
FORBIDDEN_ARCHIVE_EXTS = {".xz", ".gz", ".zip", ".tar", ".bz2", ".7z", ".zst", ".tgz"}

TARGET_F7 = F(39601, 1456)
G01_GLOBAL_CAP = F(2201, 80)  # 28 - 2201/80 = 39/80 > 12/25
G01_UNIVERSAL_G4_FLOOR = F(39, 80)
G01_OUTER_TAU = F(53, 4)

FANO_LINES = (
    (0, 1, 3),
    (1, 2, 4),
    (2, 3, 5),
    (3, 4, 6),
    (4, 5, 0),
    (5, 6, 1),
    (6, 0, 2),
)

T7_CATALOG = (
    (1, ((0, 1, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)), 14, 36, 27, F(39601, 1456)),
    (2, ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)), 14, 168, 27, F(39601, 1456)),
    (3, ((0, 1, 2, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5)), 14, 12, 27, F(39601, 1456)),
    (4, ((0, 1, 2, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)), 13, 144, 26, F(961, 36)),
    (5, ((0, 1, 2, 3), (0, 4, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)), 13, 12, 27, F(39601, 1456)),
    (6, ((0, 1, 2, 3), (0, 4, 5), (1, 4, 6), (2, 5, 6), (0, 6), (1, 5), (2, 4), (3, 4), (3, 5), (3, 6)), 13, 6, 27, F(39601, 1456)),
    (7, ((0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 6), (1, 3, 5), (2, 3, 4), (4, 5), (4, 6), (5, 6)), 13, 24, 27, F(39601, 1456)),
)

T7_REMAINING = (
    (7, ((0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 6), (1, 3, 5), (2, 3, 4), (4, 5), (4, 6), (5, 6)), 13, 24),
    (5, ((0, 1, 2, 3), (0, 4, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)), 13, 12),
    (6, ((0, 1, 2, 3), (0, 4, 5), (1, 4, 6), (2, 5, 6), (0, 6), (1, 5), (2, 4), (3, 4), (3, 5), (3, 6)), 13, 6),
    (1, ((0, 1, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)), 14, 36),
    (3, ((0, 1, 2, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5)), 14, 12),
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
        if p.name == "__pycache__" or p.is_dir():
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


def pack_t7_classes_from_scratch(src_dir: Path, dst_dir: Path, gids: list[int]) -> None:
    """Packs t7_gXX_orb*_strip_*.json + t7_gXX_complement_deg3.json into < 2.8 MiB JSON files in dst_dir."""
    dst_dir.mkdir(parents=True, exist_ok=True)
    for gid in gids:
        comp_p = src_dir / f"t7_g{gid:02d}_complement_deg3.json"
        if not comp_p.exists():
            raise FileNotFoundError(f"Missing complement certificate: {comp_p}")
        load_json_exact(comp_p)
        shutil.copy2(comp_p, dst_dir / comp_p.name)

        for old_p in dst_dir.glob(f"t7_g{gid:02d}_strips*.json"):
            old_p.unlink()

        strip_paths = sorted(src_dir.glob(f"t7_g{gid:02d}_orb*_strip_*.json"))
        if not strip_paths:
            raise FileNotFoundError(f"Missing strip certificates for Class #{gid:02d} in {src_dir}")

        items = []
        for sp in strip_paths:
            parts = sp.stem.split("_")
            orb_i = int(parts[2].replace("orb", ""))
            c_obj = load_json_exact(sp)
            c_obj["orbit_index"] = orb_i
            c_obj["strip_name"] = sp.name
            raw_b = len(json.dumps(c_obj, separators=(",", ":")).encode("utf-8"))
            items.append((c_obj, raw_b))

        chunks: list[list[dict]] = []
        cur_chunk: list[dict] = []
        cur_bytes = 200
        for c_obj, b_len in items:
            if cur_chunk and cur_bytes + b_len + 2 > PACK_CHUNK_TARGET_BYTES:
                chunks.append(cur_chunk)
                cur_chunk = []
                cur_bytes = 200
            cur_chunk.append(c_obj)
            cur_bytes += b_len + 2
        if cur_chunk:
            chunks.append(cur_chunk)

        if len(chunks) == 1:
            out_p = dst_dir / f"t7_g{gid:02d}_strips.json"
            out_p.write_text(
                json.dumps({"graph_id": gid, "chunk": 1, "total_chunks": 1, "strips": chunks[0]}, separators=(",", ":")),
                encoding="utf-8",
            )
            print(f"  [PACKED G#{gid:02d}] {len(items)} strips -> {out_p.name} ({out_p.stat().st_size:,} B)")
        else:
            for idx_c, ch in enumerate(chunks, 1):
                out_p = dst_dir / f"t7_g{gid:02d}_strips_{idx_c}.json"
                out_p.write_text(
                    json.dumps({"graph_id": gid, "chunk": idx_c, "total_chunks": len(chunks), "strips": ch}, separators=(",", ":")),
                    encoding="utf-8",
                )
                print(f"  [PACKED G#{gid:02d}] chunk {idx_c}/{len(chunks)} ({len(ch)} strips) -> {out_p.name} ({out_p.stat().st_size:,} B)")


def omega_exact(x: int, y: int, z: int) -> F:
    a, b, c = sorted((x, y, z), reverse=True)
    if c > 0 and (a + b) * c > a * b:
        return F((a * b + b * c + c * a) ** 2, 4 * a * b * c)
    return F(a + b, 1)


# ============================================================================
# Stage 1: Zero-Float Dual Packing Enumeration (t = 4..7, 235,199 at t = 7)
# ============================================================================

_MAX_VARS = 15
_N_BITS = 1 << (_MAX_VARS - 1)
_ALL_ONES = (1 << _N_BITS) - 1
_VAR_MASKS = [0]
for _vi in range(1, _MAX_VARS):
    _step = 1 << (_vi - 1)
    _cur = ((1 << _step) - 1) << _step
    _w = 2 * _step
    while _w < _N_BITS:
        _cur |= (_cur << _w)
        _w *= 2
    _VAR_MASKS.append(_cur & _ALL_ONES)


def is_22_bipartitionable_bitparallel(t: int, dual_cliques: tuple[tuple[int, ...], ...]) -> bool:
    n_core = len(dual_cliques)
    if n_core == 0:
        return True
    core_in_clq: list[list[int]] = [[] for _ in range(t)]
    for v_i, ev in enumerate(dual_cliques):
        for a in ev:
            core_in_clq[a].append(v_i)
    c4 = [tuple(c) for c in core_in_clq if len(c) == 4]
    c3 = [tuple(c) for c in core_in_clq if len(c) == 3]
    if not c4 and not c3:
        return True
    assert n_core <= _MAX_VARS
    valid = (1 << (1 << (n_core - 1))) - 1
    mask_n = valid
    for a, b, c in c3:
        ma, mb, mc = _VAR_MASKS[a] & mask_n, _VAR_MASKS[b] & mask_n, _VAR_MASKS[c] & mask_n
        valid &= ~(((~ma) & (~mb) & (~mc) & mask_n) | (ma & mb & mc))
        if not valid:
            return False
    for a, b, c, d in c4:
        ma, mb, mc, md = _VAR_MASKS[a] & mask_n, _VAR_MASKS[b] & mask_n, _VAR_MASKS[c] & mask_n, _VAR_MASKS[d] & mask_n
        s1_ab = ma ^ mb
        s1_cd = mc ^ md
        ab0 = (~ma) & (~mb) & mask_n
        ab2 = ma & mb
        cd0 = (~mc) & (~md) & mask_n
        cd2 = mc & md
        valid &= ((s1_ab & s1_cd) | (ab0 & cd2) | (ab2 & cd0))
        if not valid:
            return False
    return valid != 0


def canonicalize_dual(t: int, cliques: tuple[tuple[int, ...], ...]) -> tuple[tuple[int, ...], ...]:
    if not cliques:
        return ()
    v_sigs = [tuple(sorted((len(c) for c in cliques if u in c), reverse=True)) for u in range(t)]
    sig_groups: dict[tuple[int, ...], list[int]] = {}
    for u, s in enumerate(v_sigs):
        sig_groups.setdefault(s, []).append(u)
    blocks = [sig_groups[s] for s in sorted(sig_groups.keys(), reverse=True)]
    best = None
    for blk_perms in itertools.product(*(itertools.permutations(b) for b in blocks)):
        p = [0] * t
        pos = 0
        for bp in blk_perms:
            for u in bp:
                p[u] = pos
                pos += 1
        mapped = tuple(sorted((tuple(sorted(p[u] for u in c)) for c in cliques), key=lambda x: (-len(x), x)))
        if best is None or mapped < best:
            best = mapped
    assert best is not None
    return best


def enumerate_dual_obstructions_exact(t: int) -> tuple[int, list[tuple[tuple[int, ...], ...]], bool]:
    all_pairs = list(itertools.combinations(range(t), 2))
    p2b = {p: i for i, p in enumerate(all_pairs)}
    big_clqs = []
    for sz in range(t, 2, -1):
        for sub in itertools.combinations(range(t), sz):
            em = 0
            for u, v in itertools.combinations(sub, 2):
                em |= (1 << p2b[(u, v)])
            big_clqs.append((sub, em))

    all_canon = {()}
    frontier = {()}
    while frontier:
        nxt = set()
        for pk in frontier:
            ue = 0
            deg = [0] * t
            for c in pk:
                for u in c:
                    deg[u] += 1
                for u, v in itertools.combinations(c, 2):
                    ue |= (1 << p2b[(u, v)])
            for sub, em in big_clqs:
                if (ue & em) or any(deg[u] >= 4 for u in sub):
                    continue
                cr = canonicalize_dual(t, pk + (sub,))
                if cr not in all_canon:
                    all_canon.add(cr)
                    nxt.add(cr)
        frontier = nxt

    obs: dict[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]] = {}
    total_checked = 0
    outside_deg34 = False

    for pk in sorted(all_canon):
        if not pk:
            ag2 = {()}
            fg2 = {()}
            while fg2:
                ng2 = set()
                for ge in fg2:
                    es = set(ge)
                    d0 = [0] * t
                    for u, v in ge:
                        d0[u] += 1
                        d0[v] += 1
                    for u, v in all_pairs:
                        if (u, v) not in es and d0[u] < 4 and d0[v] < 4:
                            cr = canonicalize_dual(t, ge + ((u, v),))
                            if cr not in ag2:
                                ag2.add(cr)
                                ng2.add(cr)
                fg2 = ng2
            for cr in ag2:
                total_checked += 1
                if not is_22_bipartitionable_bitparallel(t, cr):
                    d0 = [0] * t
                    for u, v in cr:
                        d0[u] += 1
                        d0[v] += 1
                    if not all(d in (3, 4) for d in d0):
                        outside_deg34 = True
                    obs[cr] = cr
            continue

        um = 0
        bdeg = [0] * t
        for c in pk:
            for u in c:
                bdeg[u] += 1
            for u, v in itertools.combinations(c, 2):
                um |= (1 << p2b[(u, v)])
        rem = [p for p in all_pairs if not (um & (1 << p2b[p]))]
        deg = list(bdeg)
        chosen: list[tuple[int, int]] = []

        def bt(ei: int) -> None:
            nonlocal total_checked, outside_deg34
            if ei == len(rem):
                total_checked += 1
                fd = pk + tuple(chosen)
                if not is_22_bipartitionable_bitparallel(t, fd):
                    if not all(d in (3, 4) for d in deg):
                        outside_deg34 = True
                    best = canonicalize_dual(t, fd)
                    if best not in obs:
                        obs[best] = fd
                return
            u, v = rem[ei]
            bt(ei + 1)
            if deg[u] < 4 and deg[v] < 4:
                deg[u] += 1
                deg[v] += 1
                chosen.append((u, v))
                bt(ei + 1)
                chosen.pop()
                deg[u] -= 1
                deg[v] -= 1

        bt(0)

    return total_checked, sorted(obs.keys()), outside_deg34


def build_k4_graph_from_dual(dual_cliques: tuple[tuple[int, ...], ...], t: int = 7):
    dual_edges = []
    for dc in dual_cliques:
        if len(dc) < 2 or len(set(dc)) != len(dc):
            raise ValueError(f"Invalid dual clique: {dc}")
        for a, b in itertools.combinations(sorted(dc), 2):
            dual_edges.append((a, b))
    if len(set(dual_edges)) != len(dual_edges):
        raise ValueError("Dual cliques share an edge -> primal cliques would share >= 2 vertices!")

    clique_verts: list[list[int]] = [[] for _ in range(t)]
    v_i = 0
    for ev in dual_cliques:
        for a in ev:
            clique_verts[a].append(v_i)
        v_i += 1
    n_core = v_i
    for a in range(t):
        if len(clique_verts[a]) > 4:
            raise ValueError(f"Clique {a} has > 4 core vertices")
        while len(clique_verts[a]) < 4:
            clique_verts[a].append(v_i)
            v_i += 1
    n = v_i
    cliques = [tuple(sorted(c)) for c in clique_verts]
    edges = sorted({(u, v) for c in cliques for u, v in itertools.combinations(c, 2)})
    if len(edges) != 6 * t:
        raise ValueError(f"Expected {6 * t} edge-disjoint edges, got {len(edges)}")
    return n, n_core, cliques, edges


def build_k4_graph_and_auts_exact(dual_cliques: tuple[tuple[int, ...], ...], t: int = 7, check_unique_k4: bool = False):
    n, n_core, cliques, edges = build_k4_graph_from_dual(dual_cliques, t=t)
    eset = set(edges)
    if check_unique_k4:
        all_k4s = sorted(q for q in itertools.combinations(range(n), 4) if all((u, v) in eset for u, v in itertools.combinations(q, 2)))
        k4_partitions = [
            sub for sub in itertools.combinations(all_k4s, t)
            if len({e for q in sub for e in itertools.combinations(q, 2)}) == 6 * t
        ]
        if k4_partitions != [tuple(sorted(cliques))]:
            raise ValueError(f"Non-unique K_4 edge-partition: found {len(k4_partitions)} partitions among {len(all_k4s)} K_4 subgraphs")

    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    sigs = [(len(adj[u]), tuple(sorted(len(adj[w]) for w in adj[u]))) for u in range(n)]
    buckets: dict[tuple, list[int]] = {}
    for u, s in enumerate(sigs):
        buckets.setdefault(s, []).append(u)
    order = sorted(range(n), key=lambda u: (len(buckets[sigs[u]]), -len(adj[u]), u))
    prev_nb = [[order[j] for j in range(i) if order[j] in adj[order[i]]] for i in range(n)]
    cset = set(cliques)
    auts_g = []
    auts_gk = []
    mp_cur = [-1] * n
    used = [False] * n

    def bt(step: int) -> None:
        if step == n:
            g_tup = tuple(mp_cur)
            auts_g.append(g_tup)
            if all(tuple(sorted(mp_cur[u] for u in c)) in cset for c in cliques):
                auts_gk.append(g_tup)
            return
        u = order[step]
        for cand in buckets[sigs[u]]:
            if not used[cand] and all(cand in adj[mp_cur[w]] for w in prev_nb[step]):
                mp_cur[u] = cand
                used[cand] = True
                bt(step + 1)
                used[cand] = False
                mp_cur[u] = -1

    bt(0)
    if check_unique_k4 and len(auts_g) != len(auts_gk):
        raise ValueError(f"|Aut(G)|={len(auts_g)} != |Aut(G,K)|={len(auts_gk)}")
    return n, n_core, cliques, edges, auts_gk


def are_simple_graphs_isomorphic(n1: int, edges1: list[tuple[int, int]], n2: int, edges2: list[tuple[int, int]]) -> bool:
    if n1 != n2 or len(edges1) != len(edges2):
        return False
    adj1 = [set() for _ in range(n1)]
    adj2 = [set() for _ in range(n2)]
    for u, v in edges1:
        adj1[u].add(v)
        adj1[v].add(u)
    for u, v in edges2:
        adj2[u].add(v)
        adj2[v].add(u)
    sigs1 = [(len(adj1[u]), tuple(sorted(len(adj1[w]) for w in adj1[u]))) for u in range(n1)]
    sigs2 = [(len(adj2[u]), tuple(sorted(len(adj2[w]) for w in adj2[u]))) for u in range(n2)]
    if sorted(sigs1) != sorted(sigs2):
        return False
    buckets2: dict[tuple, list[int]] = {}
    for u, s in enumerate(sigs2):
        buckets2.setdefault(s, []).append(u)
    order1 = sorted(range(n1), key=lambda u: (len(buckets2[sigs1[u]]), -len(adj1[u]), u))
    prev1 = [[order1[j] for j in range(i) if order1[j] in adj1[order1[i]]] for i in range(n1)]
    mp = [-1] * n1
    used = [False] * n1

    def bt(step: int) -> bool:
        if step == n1:
            return True
        u = order1[step]
        for cand in buckets2[sigs1[u]]:
            if not used[cand] and all(cand in adj2[mp[w]] for w in prev1[step]):
                mp[u] = cand
                used[cand] = True
                if bt(step + 1):
                    return True
                used[cand] = False
                mp[u] = -1
        return False

    return bt(0)


def exact_maxcut_and_tripod_L(n: int, n_core: int, cliques: list[tuple[int, ...]], edges: list[tuple[int, int]]) -> tuple[int, F]:
    core_edges = [(u, v) for u, v in edges if u < n_core and v < n_core]
    clique_core_priv = [([u for u in c if u < n_core], [u for u in c if u >= n_core]) for c in cliques]

    max_cut = 0
    for bits in itertools.product((0, 1), repeat=n_core - 1):
        b = (0,) + bits
        cut = sum(1 for u, v in core_edges if b[u] != b[v])
        ok_22 = True
        for c_core, c_priv in clique_core_priv:
            s1 = sum(b[u] for u in c_core)
            c_cut_core = sum(1 for u, v in itertools.combinations(c_core, 2) if b[u] != b[v])
            best_priv = 0
            can_split_22 = False
            for p_bits in itertools.product((0, 1), repeat=len(c_priv)):
                t1 = s1 + sum(p_bits)
                t0 = 4 - t1
                if t1 == 2:
                    can_split_22 = True
                best_priv = max(best_priv, t0 * t1 - c_cut_core)
            if not can_split_22:
                ok_22 = False
            cut += best_priv
        if ok_22:
            raise ValueError("Graph admits a (2,2)-bipartition!")
        if cut > max_cut:
            max_cut = cut

    all_xyz: set[tuple[int, int, int]] = set()
    for c_tail in [(0,) + p for p in itertools.product((0, 1, 2), repeat=n_core - 1)]:
        first_12 = next((x for x in c_tail if x != 0), 1)
        if first_12 == 2:
            continue
        cx = cy = cz = 0
        for u, v in core_edges:
            cu, cv = c_tail[u], c_tail[v]
            if cu != cv:
                s = cu + cv
                if s == 1:
                    cx += 1
                elif s == 2:
                    cy += 1
                else:
                    cz += 1
        states = {(cx, cy, cz)}
        for c_core, c_priv in clique_core_priv:
            if not c_priv:
                continue
            cnt = [0, 0, 0]
            for u in c_core:
                cnt[c_tail[u]] += 1
            assert len(c_priv) == 1
            nxt = set()
            for x, y, z in states:
                nxt.add((x + cnt[1], y + cnt[2], z))
                nxt.add((x + cnt[0], y, z + cnt[2]))
                nxt.add((x, y + cnt[0], z + cnt[1]))
            states = nxt
        all_xyz |= states
    best_l = max((omega_exact(x, y, z) for x, y, z in all_xyz), default=F(0))
    return max_cut, best_l


def verify_t7_classification_and_catalog(run_full_enum: bool = True) -> int:
    checked_t7 = 0
    if run_full_enum:
        for t_small, exp_cnt in ((4, 20), (5, 195), (6, 5514)):
            cnt_s, obs_s, _ = enumerate_dual_obstructions_exact(t_small)
            assert cnt_s == exp_cnt and len(obs_s) == 0
        checked_t7, obs_7, outside_34 = enumerate_dual_obstructions_exact(7)
        assert checked_t7 == 235199 and len(obs_7) == 7 and not outside_34

        enum_graphs = [build_k4_graph_from_dual(dc, t=7) for dc in obs_7]
        for i in range(7):
            for j in range(i + 1, 7):
                assert not are_simple_graphs_isomorphic(enum_graphs[i][0], enum_graphs[i][3], enum_graphs[j][0], enum_graphs[j][3])

    cat_graphs = []
    for idx, dc, exp_n, exp_aut, exp_mc, exp_l in T7_CATALOG:
        n, n_core, cliques, edges, auts = build_k4_graph_and_auts_exact(dc, t=7, check_unique_k4=True)
        assert n == exp_n and len(auts) == exp_aut
        mc, l_val = exact_maxcut_and_tripod_L(n, n_core, cliques, edges)
        assert mc == exp_mc, f"Class #{idx}: MaxCut {mc} != {exp_mc}"
        assert l_val == exp_l, f"Class #{idx}: L {l_val} != {exp_l}"
        cat_graphs.append((n, edges))

    if run_full_enum:
        for n_e, ed_e in [(g[0], g[3]) for g in enum_graphs]:
            matches = [idx for idx, (n_c, ed_c) in enumerate(cat_graphs) if are_simple_graphs_isomorphic(n_e, ed_e, n_c, ed_c)]
            assert len(matches) == 1
    return checked_t7


# ============================================================================
# Stage 2, 3 & 4: Class #04 Elimination, Universal Stage-1, & Closed Classes
# ============================================================================

def find_maximizers_and_orbits_exact(n: int, n_core: int, cliques, edges, auts):
    core_edges = [(u, v) for u, v in edges if u < n_core and v < n_core]
    clique_priv = [([u for u in c if u < n_core], [u for u in c if u >= n_core]) for c in cliques]
    opt_cols = []
    for c_tail in [(0,) + p for p in itertools.product((0, 1, 2), repeat=n_core - 1)]:
        cx = cy = cz = 0
        for u, v in core_edges:
            cu, cv = c_tail[u], c_tail[v]
            if cu != cv:
                s = cu + cv
                if s == 1:
                    cx += 1
                elif s == 2:
                    cy += 1
                else:
                    cz += 1
        states = {(cx, cy, cz): [()]}
        priv_verts = []
        for c_core, c_p in clique_priv:
            if not c_p:
                continue
            priv_verts.append(c_p[0])
            cnt = [0, 0, 0]
            for u in c_core:
                cnt[c_tail[u]] += 1
            nxt: dict[tuple[int, int, int], list[tuple[int, ...]]] = {}
            for (x, y, z), paths in states.items():
                for cw, st in enumerate(((x + cnt[1], y + cnt[2], z), (x + cnt[0], y, z + cnt[2]), (x, y + cnt[0], z + cnt[1]))):
                    nxt.setdefault(st, []).extend(p + (cw,) for p in paths)
            states = nxt
        for (x, y, z), paths in states.items():
            if sorted((x, y, z), reverse=True) == [14, 13, 8]:
                for p in paths:
                    arr = [0] * n
                    for u in range(n_core):
                        arr[u] = c_tail[u]
                    for u, cw in zip(priv_verts, p):
                        arr[u] = cw
                    for perm in itertools.permutations((0, 1, 2)):
                        pc = tuple(perm[arr[u]] for u in range(n))
                        ex = sum(1 for u, v in edges if {pc[u], pc[v]} == {0, 1})
                        ey = sum(1 for u, v in edges if {pc[u], pc[v]} == {0, 2})
                        ez = sum(1 for u, v in edges if {pc[u], pc[v]} == {1, 2})
                        if (ex, ey, ez) == (14, 13, 8):
                            opt_cols.append(pc)
                            break
    unique_cols = sorted(set(opt_cols))
    seen = set()
    orbits = []
    for col in unique_cols:
        if col in seen:
            continue
        orb_set = set()
        stab = []
        for g in auts:
            cg = tuple(col[g[u]] for u in range(n))
            orb_set.add(cg)
            if cg == col:
                stab.append(g)
        assert orb_set <= set(unique_cols)
        seen |= orb_set
        orbits.append((col, sorted(orb_set), stab))
    return unique_cols, orbits


def verify_stage1_all5_zero_float(stage1_data: dict) -> dict[int, list[F]]:
    l1, l2, l3 = F(39, 88), F(24, 88), F(25, 88)
    assert (F(1936, 75) * 4 * l1 * l2, F(1936, 75) * 4 * l1 * l3, F(1936, 75) * 4 * l2 * l3) == (F(14) - F(38, 25), F(13), F(8))
    assert F(1936, 75) + F(38, 25) * F(3, 4) == F(4043, 150) < TARGET_F7

    l1, l2, l3 = F(35, 86), F(31, 86), F(20, 86)
    assert (F(3698, 155) * 4 * l1 * l2, F(3698, 155) * 4 * l1 * l3, F(3698, 155) * 4 * l2 * l3) == (F(14), F(13) - F(123, 31), F(8))
    assert F(3698, 155) + F(123, 31) * F(3, 4) == F(16637, 620) < TARGET_F7

    l1, l2, l3 = F(25, 52), F(14, 52), F(13, 52)
    assert (F(676, 25) * 4 * l1 * l2, F(676, 25) * 4 * l1 * l3, F(676, 25) * 4 * l2 * l3) == (F(14), F(13), F(8) - F(18, 25))
    assert F(676, 25) + F(18, 25) * F(1, 6) == F(679, 25) < TARGET_F7
    worst_1a = F(679, 25)

    b6 = stage1_data["box_6"]
    a_min, a_max = F(*b6["A"][0]), F(*b6["A"][1])
    b_min, b_max = F(*b6["B"][0]), F(*b6["B"][1])
    c_min, c_max = F(*b6["C"][0]), F(*b6["C"][1])
    assert F(3, 4) < a_min < a_max < F(1) and F(3, 4) < b_min < b_max < F(1) and F(1, 6) < c_min < c_max < F(1)

    w_list = b6["witnesses"]
    assert len(w_list) == 6
    targets_e = (F(14), F(13), F(8))
    expected_faces = {(0, "<=", a_min), (0, ">=", a_max), (1, "<=", b_min), (1, ">=", b_max), (2, "<=", c_min), (2, ">=", c_max)}
    seen_faces = set()
    for w in w_list:
        w1, w2, w3 = int(w["weights"][0]), int(w["weights"][1]), int(w["weights"][2])
        assert w1 > 0 and w2 > 0 and w3 > 0
        w_tot = w1 + w2 + w3
        lv = (F(w1, w_tot), F(w2, w_tot), F(w3, w_tot))
        cur = (4 * lv[0] * lv[1], 4 * lv[0] * lv[2], 4 * lv[1] * lv[2])
        vi = int(w["var_idx"])
        cmp_op = w["cmp"]
        th = F(int(w["thresh"][0]), int(w["thresh"][1]))
        seen_faces.add((vi, cmp_op, th))
        mult = F(int(w["mult"][0]), int(w["mult"][1]))
        for oi in range(3):
            if oi != vi:
                assert mult * cur[oi] == targets_e[oi]
        dc_f = targets_e[vi] - mult * cur[vi]
        assert dc_f == F(int(w["diff_coeff"][0]), int(w["diff_coeff"][1]))
        if cmp_op == "<=":
            assert dc_f > 0
        else:
            assert dc_f < 0
        cap_w = mult + dc_f * th
        assert cap_w == F(int(w["cap"][0]), int(w["cap"][1])) < TARGET_F7
    assert seen_faces == expected_faces

    y0_by_graph: dict[int, list[F]] = {}
    c_h_exact = (F(91, 4), F(112, 13), F(52, 7))
    for g_id, dc, exp_n, exp_aut in T7_REMAINING:
        n, n_core, cliques, edges, auts = build_k4_graph_and_auts_exact(dc)
        assert n == exp_n and len(auts) == exp_aut
        eset = set(edges) | {(v, u) for u, v in edges}
        u_cols, orbits = find_maximizers_and_orbits_exact(n, n_core, cliques, edges, auts)
        g_json = stage1_data["graphs"][str(g_id)]
        assert int(g_json["num_maximizers"]) == len(u_cols) and len(g_json["orbits"]) == len(orbits)

        y0_list = []
        for (rep_col, _orb_list, _stab), orb_j in zip(orbits, g_json["orbits"]):
            assert tuple(int(x) for x in orb_j["rep_colouring"]) == rep_col
            blocks = [[i for i in range(n) if rep_col[i] == k] for k in range(3)]
            p_ex_list = []
            c_lins = []
            quad_g2_list = []
            lip_1a_list = []
            block_slope_data = []

            for bi in range(3):
                vx = blocks[bi]
                bj_cert = orb_j["blocks"][bi]
                assert [int(x) for x in bj_cert["vertices"]] == vx
                m = len(vx)
                p_ex = [F(int(pn), int(pd)) for pn, pd in zip(bj_cert["p_num"], bj_cert["p_den"])]
                assert len(p_ex) == m and sum(p_ex) == F(1) and all(x > 0 for x in p_ex)
                p_ex_list.append(p_ex)

                if bi == 0:
                    z1, e1, d1_min, d1_max = blocks[1], 14, a_min, a_max
                    z2, e2, d2_min, d2_max = blocks[2], 13, b_min, b_max
                    dopp_max = c_max
                elif bi == 1:
                    z1, e1, d1_min, d1_max = blocks[0], 14, a_min, a_max
                    z2, e2, d2_min, d2_max = blocks[2], 8, c_min, c_max
                    dopp_max = b_max
                else:
                    z1, e1, d1_min, d1_max = blocks[0], 13, b_min, b_max
                    z2, e2, d2_min, d2_max = blocks[1], 8, c_min, c_max
                    dopp_max = a_max

                r_min_f, r_max_f, c_rat_f = d2_min / d1_max, d2_max / d1_min, dopp_max / d1_min
                r1_int = [sum(1 for v in z1 if (u, v) in eset) for u in vx]
                r2_int = [sum(1 for v in z2 if (u, v) in eset) for u in vx]
                delta1 = [F(r1_int[i]) - F(e1) * p_ex[i] for i in range(m)]
                delta2 = [F(r2_int[i]) - F(e2) * p_ex[i] for i in range(m)]

                pairs_x = list(itertools.combinations(range(m), 2))
                px_idx = {p: idx for idx, p in enumerate(pairs_x)}
                g1_ex = [F(int(gn), int(gd)) for gn, gd in zip(bj_cert["g1_num"], bj_cert["g1_den"])]
                g2_ex = [F(int(gn), int(gd)) for gn, gd in zip(bj_cert["g2_num"], bj_cert["g2_den"])]
                assert len(g1_ex) == len(pairs_x) and len(g2_ex) == len(pairs_x)

                for i in range(m):
                    f1 = sum((g1_ex[px_idx[(i, k)]] for k in range(i + 1, m)), F(0)) - sum((g1_ex[px_idx[(k, i)]] for k in range(0, i)), F(0))
                    f2 = sum((g2_ex[px_idx[(i, k)]] for k in range(i + 1, m)), F(0)) - sum((g2_ex[px_idx[(k, i)]] for k in range(0, i)), F(0))
                    assert f1 == delta1[i] and f2 == delta2[i]

                tri_shift = [F(0)] * len(pairs_x)
                for _ti, u_l, v_l, w_l, tn, td in bj_cert["active_tris"]:
                    tau_v = F(int(tn), int(td))
                    assert tau_v > 0 and len({int(u_l), int(v_l), int(w_l)}) == 3
                    c_neg = px_idx[(min(int(u_l), int(v_l)), max(int(u_l), int(v_l)))]
                    a_pos = px_idx[(min(int(u_l), int(w_l)), max(int(u_l), int(w_l)))]
                    b_pos = px_idx[(min(int(v_l), int(w_l)), max(int(v_l), int(w_l)))]
                    tri_shift[c_neg] += tau_v
                    tri_shift[a_pos] -= tau_v
                    tri_shift[b_pos] -= tau_v

                e_int = [1 if (vx[i], vx[k]) in eset else 0 for i, k in pairs_x]
                slacks = []
                for idx_p, (i, k) in enumerate(pairs_x):
                    uc = max(abs(g1_ex[idx_p] + r_min_f * g2_ex[idx_p]), abs(g1_ex[idx_p] + r_max_f * g2_ex[idx_p]))
                    lip_p = uc + c_rat_f * abs(g2_ex[idx_p])
                    slacks.append(c_h_exact[bi] * p_ex[i] * p_ex[k] - F(e_int[idx_p]) - lip_p + tri_shift[idx_p])
                c_lins.append(min(slacks))
                quad_g2_list.append(sum((F(2) * abs(g2) / d1_min for g2 in g2_ex), F(0)))
                lip_1a_list.append(max((F(e_int[idx_p]) + abs(g1_ex[idx_p]) + abs(g2_ex[idx_p]) for idx_p in range(len(pairs_x))), default=F(0)))
                block_slope_data.append((pairs_x, e_int, g1_ex, g2_ex, p_ex, tri_shift))

            c_lin_g = min(c_lins)
            if c_lin_g <= 0:
                raise ValueError(f"Non-positive c_lin {c_lin_g} on Graph #{g_id}")

            bp_specs = [(0, 1, 14, a_min, F(3, 4)), (0, 2, 13, b_min, F(3, 4)), (1, 2, 8, c_min, F(1, 6))]
            k_in, k_out = [], []
            l_tri_sum = F(0)
            for bx, bz, e_cnt, d_in, d_out in bp_specs:
                vx, px = blocks[bx], p_ex_list[bx]
                vz, pz = blocks[bz], p_ex_list[bz]
                e_mat = [[F(1 if (u, v) in eset else 0) for v in vz] for u in vx]
                r_s = [sum(e_mat[i]) for i in range(len(vx))]
                s_s = [sum(e_mat[i][j] for i in range(len(vx))) for j in range(len(vz))]
                m_cur = [[e_mat[i][j] - r_s[i] * pz[j] - px[i] * s_s[j] + F(e_cnt) * px[i] * pz[j] for j in range(len(vz))] for i in range(len(vx))]
                k_xz = max(
                    F(2) * (
                        abs(m_cur[i1][j1]) * px[i2] * pz[j2] + abs(m_cur[i1][j2]) * px[i2] * pz[j1]
                        + abs(m_cur[i2][j1]) * px[i1] * pz[j2] + abs(m_cur[i2][j2]) * px[i1] * pz[j1]
                    )
                    for i1, i2 in itertools.combinations(range(len(vx)), 2)
                    for j1, j2 in itertools.combinations(range(len(vz)), 2)
                )
                k_in.append(k_xz / d_in)
                k_out.append(k_xz / d_out)
                row_abs = [sum(abs(m_cur[i][j]) for j in range(len(vz))) for i in range(len(vx))]
                col_abs = [sum(abs(m_cur[i][j]) for i in range(len(vx))) for j in range(len(vz))]
                lx = max(row_abs[i1] * px[i2] + row_abs[i2] * px[i1] for i1, i2 in itertools.combinations(range(len(vx)), 2))
                lz = max(col_abs[j1] * pz[j2] + col_abs[j2] * pz[j1] for j1, j2 in itertools.combinations(range(len(vz)), 2))
                l_tri_sum += max(lx, lz)

            quad_tot = max(k_in) / F(3) + max(quad_g2_list)
            quad_1b = max(k_out) / F(3)
            slope_1a = max(lip_1a_list) + l_tri_sum

            y0 = F(int(orb_j["y0"][0]), int(orb_j["y0"][1]))
            c_ball = c_lin_g - quad_tot * y0
            if c_ball != F(int(orb_j["c_ball"][0]), int(orb_j["c_ball"][1])) or c_ball <= 0:
                raise ValueError(f"Invalid Stage-1 ball slope {c_ball} at y0={y0}")
            if worst_1a + (slope_1a + c_ball) * y0 > TARGET_F7:
                raise ValueError("Outer shell Case 1A violated at y0")

            for w in w_list:
                w_s = sum(int(x) for x in w["weights"])
                mult_s = F(int(w["mult"][0]), int(w["mult"][1]))
                cap_s = F(int(w["cap"][0]), int(w["cap"][1]))
                sl_blocks = []
                for bi in range(3):
                    ch_s = F(4) * mult_s * (F(int(w["weights"][bi]), w_s) ** 2)
                    pairs_x, e_int, g1_ex, g2_ex, p_ex, tri_shift = block_slope_data[bi]
                    mx_b = F(0)
                    for idx_p, (i, k) in enumerate(pairs_x):
                        c_ik = F(e_int[idx_p]) + abs(g1_ex[idx_p]) + abs(g2_ex[idx_p]) - ch_s * p_ex[i] * p_ex[k] - tri_shift[idx_p]
                        if c_ik > mx_b:
                            mx_b = c_ik
                    sl_blocks.append(mx_b)
                if cap_s + (max(sl_blocks) + c_ball) * y0 + quad_1b * (y0 ** 2) > TARGET_F7:
                    raise ValueError("Middle shell Case 1B violated at y0")
            y0_list.append(y0)
        y0_by_graph[g_id] = y0_list
    return y0_by_graph


def build_tripod_zero_indices_exact(u_cols, pairs):
    ua, ub, uc = F(34), F(174), F(190)
    h_sum = ua + ub + uc
    aa, ab, ac = F(1) / ua, F(1) / ub, F(1) / uc
    cq = aa + ab + ac - F(1) / h_sum
    alphas = (aa / cq, ab / cq, ac / cq)
    out = []
    for col in u_cols:
        dv = [F(0) if col[u] == col[v] else alphas[col[u]] + alphas[col[v]] for u, v in pairs]
        out.append([1 + idx for idx, val in enumerate(dv) if val == 0])
    return out


def eval_lin_t7(
    tag: list,
    n: int,
    p_idx: dict,
    zero_indices_m: list[list[int]] | None = None,
    rep_idx: int | None = None,
    lo_f: F | None = None,
    hi_f: F | None = None,
    tau_f: F | None = None,
) -> tuple[list[tuple[int, int]], int]:
    if not isinstance(tag, list) or not tag:
        raise ValueError(f"Malformed linear tag: {tag}")
    n_d = n * (n - 1) // 2
    m_max = len(zero_indices_m) if zero_indices_m is not None else 0
    op = tag[0]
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
    if op == "vor":
        if zero_indices_m is None or lo_f is None or rep_idx is None:
            raise ValueError("vor tag only permitted inside a Voronoi strip certificate")
        m = int(tag[1])
        if not (0 <= m < m_max and m != rep_idx):
            raise ValueError(f"Invalid Voronoi maximizer index {m}")
        acc: dict[int, int] = {}
        for idx_z in zero_indices_m[m]:
            acc[idx_z] = acc.get(idx_z, 0) + 1
        for idx_z in zero_indices_m[rep_idx]:
            acc[idx_z] = acc.get(idx_z, 0) - 1
        return [(k, v) for k, v in sorted(acc.items()) if v != 0], 8
    if op == "ylo":
        p_l, q_l = int(tag[1]), int(tag[2])
        if zero_indices_m is None or lo_f is None or rep_idx is None or q_l <= 0 or F(p_l, q_l) != lo_f:
            raise ValueError("Strip lower bound mismatch")
        return [(0, -p_l)] + [(idx_z, q_l) for idx_z in zero_indices_m[rep_idx]], 8 * q_l
    if op == "yhi":
        p_h, q_h = int(tag[1]), int(tag[2])
        if zero_indices_m is None or hi_f is None or rep_idx is None or q_h <= 0 or F(p_h, q_h) != hi_f:
            raise ValueError("Strip upper bound mismatch")
        return [(0, p_h)] + [(idx_z, -q_h) for idx_z in zero_indices_m[rep_idx]], 8 * q_h
    if op == "ym_lo":
        _, m, p_l, q_l = tag
        if zero_indices_m is None or lo_f is None or int(q_l) <= 0 or not (0 <= int(m) < m_max) or F(int(p_l), int(q_l)) != lo_f:
            raise ValueError("Invalid ym_lo tag")
        return [(0, -int(p_l))] + [(idx_z, int(q_l)) for idx_z in zero_indices_m[int(m)]], 8 * int(q_l)
    if op == "ym_tau":
        _, m, pt_i, qt_i = tag
        if zero_indices_m is None or tau_f is None or int(qt_i) <= 0 or not (0 <= int(m) < m_max) or F(int(pt_i), int(qt_i)) != tau_f:
            raise ValueError("Invalid ym_tau tag")
        return [(0, -int(pt_i))] + [(idx_z, int(qt_i)) for idx_z in zero_indices_m[int(m)]], 8 * int(qt_i)
    if op == "cop":
        aw = [int(x) for x in tag[1]]
        if len(aw) != n or min(aw) < 0 or sum(aw) <= 0:
            raise ValueError(f"Invalid copositive weights: {aw}")
        w_sum = sum(aw)
        terms = [(0, w_sum * w_sum)]
        for (i, j), idx in p_idx.items():
            if aw[i] and aw[j]:
                terms.append((1 + idx, -4 * aw[i] * aw[j]))
        return terms, w_sum * w_sum
    raise ValueError(f"Unknown linear tag: {tag}")


def eval_quad_t7(
    qtag: list,
    n: int,
    p_idx: dict,
    zero_indices_m: list[list[int]] | None = None,
    rep_idx: int | None = None,
    lo_f: F | None = None,
    hi_f: F | None = None,
):
    op = qtag[0]
    if op == "prod":
        a_t, qa = eval_lin_t7(qtag[1], n, p_idx, zero_indices_m, rep_idx=rep_idx, lo_f=lo_f, hi_f=hi_f)
        b_t, qb = eval_lin_t7(qtag[2], n, p_idx, zero_indices_m, rep_idx=rep_idx, lo_f=lo_f, hi_f=hi_f)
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
        x1, _ = eval_lin_t7(["cop", w1], n, p_idx, zero_indices_m)
        x2, _ = eval_lin_t7(["cop", w2], n, p_idx, zero_indices_m)
        x12, _ = eval_lin_t7(["cop", w12], n, p_idx, zero_indices_m)
        d1 = dict(x1)
        d2 = dict(x2)
        keys = sorted(set(d1) | set(d2))
        xs = [(k, d1.get(k, 0) + d2.get(k, 0)) for k in keys if d1.get(k, 0) + d2.get(k, 0) != 0]
        xd = [(k, d1.get(k, 0) - d2.get(k, 0)) for k in keys if d1.get(k, 0) - d2.get(k, 0) != 0]
        yield xs, x12, 2, w4
        yield xd, xd, -1, w4
        return
    raise ValueError(f"Unknown quadratic tag: {qtag}")


def build_pair_orbit_table(n_m: int, group_perms, pairs, p_idx: dict) -> tuple[list[list[int]], int]:
    g_maps = []
    for g in group_perms:
        mp = [0] * n_m
        for idx_p, (u, v) in enumerate(pairs):
            gu, gv = g[u], g[v]
            mp[1 + idx_p] = 1 + p_idx[(gu, gv) if gu < gv else (gv, gu)]
        g_maps.append(mp)

    orb2 = [[-1] * n_m for _ in range(n_m)]
    n_orb = 0
    for r in range(n_m):
        for c in range(r, n_m):
            if orb2[r][c] >= 0:
                continue
            oid = n_orb
            n_orb += 1
            for mp in g_maps:
                nr, nc = mp[r], mp[c]
                if nr > nc:
                    nr, nc = nc, nr
                orb2[nr][nc] = orb2[nc][nr] = oid
    return orb2, n_orb


def verify_global_deg2_cert_dict(cert: dict, claimed_cap: F | None = None, expected_dc: tuple | None = None) -> F:
    dc = tuple(tuple(c) for c in cert["dual_cliques"])
    if expected_dc is not None and dc != expected_dc:
        raise ValueError("Graph dual_cliques mismatch against expected catalog class")
    n, _n_core, _cliques, edges, auts = build_k4_graph_and_auts_exact(dc, t=7)
    if n != int(cert["n_vertices"]) or len(auts) != int(cert["aut_order"]):
        raise ValueError("Graph metadata mismatch in Degree-2 certificate")

    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    p_idx = {p: k for k, p in enumerate(pairs)}
    n_m = 1 + len(pairs)
    orb2, n_orb = build_pair_orbit_table(n_m, auts, pairs, p_idx)

    sw, sz = int(cert["den"][0]), int(cert["den"][1])
    if sw <= 0 or sz <= 0:
        raise ValueError("Denominators must be positive")

    s_sq = [0] * n_orb
    for qv in cert["squares"]:
        if len(qv) != n_m:
            raise ValueError("Square vector length mismatch")
        nz = [(i, int(v)) for i, v in enumerate(qv) if int(v) != 0]
        for idx1 in range(len(nz)):
            i1, v1 = nz[idx1]
            s_sq[orb2[i1][i1]] += v1 * v1
            tv1 = 2 * v1
            for idx2 in range(idx1 + 1, len(nz)):
                i2, v2 = nz[idx2]
                s_sq[orb2[i1][i2]] += tv1 * v2

    by_q: dict[int, list[int]] = {}
    for w_int, qtag in cert["rows"]:
        if type(w_int) is not int or w_int <= 0:
            raise ValueError(f"Dual weight must be positive int, got {w_int}")
        for a_t, b_t, sgn, q_den in eval_quad_t7(qtag, n, p_idx):
            acc = by_q.setdefault(q_den, [0] * n_orb)
            ws = w_int * sgn
            for ia, va in a_t:
                wva = ws * va
                for ib, vb in b_t:
                    acc[orb2[ia][ib]] += wva * vb

    s_orb = [F(0)] * n_orb
    for u, v in edges:
        s_orb[orb2[0][1 + p_idx[(u, v)]]] += F(1)
    inv_sz2 = F(1, sz * sz)
    for o_i, sv in enumerate(s_sq):
        if sv:
            s_orb[o_i] += sv * inv_sz2
    for q_den, acc in by_q.items():
        inv_swq = F(1, sw * q_den)
        for o_i, rv in enumerate(acc):
            if rv:
                s_orb[o_i] += rv * inv_swq

    orb_00 = orb2[0][0]
    u_ex = s_orb[orb_00] + sum((s for oid, s in enumerate(s_orb) if oid != orb_00 and s > 0), F(0))
    u_num, u_den = [int(x) for x in cert["upper_exact"].split("/")]
    if u_ex != F(u_num, u_den):
        raise ValueError(f"Recomputed U_ex {u_ex} != header {u_num}/{u_den}")
    if claimed_cap is not None and u_ex >= claimed_cap:
        raise ValueError(f"Ceiling {u_ex} >= cap {claimed_cap}")
    return u_ex


def verify_one_voronoi_strip_exact(
    cert: dict,
    n: int,
    edges,
    p_idx: dict,
    orb2_stab: list[list[int]],
    n_orb_stab: int,
    rep_idx: int,
    stab_len: int,
    zero_indices_m: list[list[int]],
    expected_lo: F | None = None,
    claimed_target: F = TARGET_F7,
) -> tuple[F, F, F]:
    n_m = 1 + n * (n - 1) // 2
    if "rep_maximizer_index" in cert:
        if int(cert["rep_maximizer_index"]) != rep_idx or int(cert["stab_order"]) != stab_len:
            raise ValueError("Strip stabilizer/representative metadata mismatch")
    lo_f = F(int(cert["strip_interval"][0][0]), int(cert["strip_interval"][0][1]))
    hi_f = F(int(cert["strip_interval"][1][0]), int(cert["strip_interval"][1][1]))
    if not (F(0) <= lo_f < hi_f):
        raise ValueError(f"Invalid strip interval [{lo_f}, {hi_f}]")
    if expected_lo is not None and lo_f != expected_lo:
        raise ValueError(f"Strip chaining gap: expected lo={expected_lo}, got {lo_f}")

    sw, sz = int(cert["den"][0]), int(cert["den"][1])
    if sw <= 0 or sz <= 0:
        raise ValueError("Non-positive strip denominator")

    s_sq = [0] * n_orb_stab
    for qv in cert["squares"]:
        if len(qv) != n_m:
            raise ValueError("Strip square length mismatch")
        nz = [(i, int(v)) for i, v in enumerate(qv) if int(v) != 0]
        for idx1 in range(len(nz)):
            i1, v1 = nz[idx1]
            s_sq[orb2_stab[i1][i1]] += v1 * v1
            tv1 = 2 * v1
            for idx2 in range(idx1 + 1, len(nz)):
                i2, v2 = nz[idx2]
                s_sq[orb2_stab[i1][i2]] += tv1 * v2

    by_q: dict[int, list[int]] = {}
    for w_int, qtag in cert["rows"]:
        if type(w_int) is not int or w_int <= 0:
            raise ValueError("Non-positive strip row weight")
        for a_t, b_t, sgn, q_den in eval_quad_t7(qtag, n, p_idx, zero_indices_m, rep_idx=rep_idx, lo_f=lo_f, hi_f=hi_f):
            acc = by_q.setdefault(q_den, [0] * n_orb_stab)
            ws = w_int * sgn
            for ia, va in a_t:
                wva = ws * va
                for ib, vb in b_t:
                    acc[orb2_stab[ia][ib]] += wva * vb

    s_orb = [F(0)] * n_orb_stab
    for u, v in edges:
        s_orb[orb2_stab[0][1 + p_idx[(u, v)]]] += F(1)
    inv_sz2 = F(1, sz * sz)
    for o_i, sv in enumerate(s_sq):
        if sv:
            s_orb[o_i] += sv * inv_sz2
    for q_den, acc in by_q.items():
        inv_swq = F(1, sw * q_den)
        for o_i, rv in enumerate(acc):
            if rv:
                s_orb[o_i] += rv * inv_swq

    orb_00 = orb2_stab[0][0]
    u_val = s_orb[orb_00] + sum((s for oid, s in enumerate(s_orb) if oid != orb_00 and s > 0), F(0))
    if u_val >= claimed_target:
        raise ValueError(f"Strip [{lo_f}, {hi_f}] ceiling {u_val} >= {claimed_target}")
    if "upper" in cert:
        un, ud = [int(x) for x in cert["upper"].split("/")]
        if u_val != F(un, ud):
            raise ValueError(f"Strip ceiling {u_val} != header {un}/{ud}")
    return lo_f, hi_f, u_val


def verify_deg3_complement_t7_exact(
    comp_cert: dict,
    n: int,
    edges,
    pairs,
    p_idx: dict,
    auts,
    zero_indices_m: list[list[int]],
    expected_tau: F,
    claimed_target: F = TARGET_F7,
) -> F:
    n_m = 1 + len(pairs)
    tau_f = F(int(comp_cert["tau_max"][0]), int(comp_cert["tau_max"][1]))
    if tau_f != expected_tau:
        raise ValueError(f"Complement tau_max {tau_f} != Stage-2 handoff {expected_tau}")

    sw, sz_p = int(comp_cert["den"][0]), int(comp_cert["den"][1])
    sz_cut = int(comp_cert["sz_cut"])
    if sw <= 0 or sz_p <= 0 or sz_cut <= 0:
        raise ValueError("Invalid denominators in degree-3 complement")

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
    if "n_orb3" in comp_cert and int(comp_cert["n_orb3"]) != n_orb3:
        raise ValueError("Complement n_orb3 mismatch")

    s_orb = [F(0) for _ in range(n_orb3)]
    for u, v in edges:
        s_orb[triple_orb[0][0][1 + p_idx[(u, v)]]] += F(1)

    inv_sz2 = F(1, sz_p * sz_p)
    for ltag_b, sq_list in comp_cert["psd_blocks"]:
        tl, ql = eval_lin_t7(ltag_b, n, p_idx, zero_indices_m, tau_f=tau_f)
        scale_b = inv_sz2 * F(1, ql)
        m_sq_d: dict[tuple[int, int], int] = {}
        for qv in sq_list:
            if len(qv) != n_m:
                raise ValueError("PSD square vector length mismatch")
            nz_q = [(i, int(v)) for i, v in enumerate(qv) if int(v) != 0]
            for i1, v1 in nz_q:
                for i2, v2 in nz_q:
                    if i1 <= i2:
                        m_sq_d[(i1, i2)] = m_sq_d.get((i1, i2), 0) + v1 * v2 * (1 if i1 == i2 else 2)
        for ik, vk in tl:
            for (i1, i2), m_val in m_sq_d.items():
                s_orb[triple_orb[ik][i1][i2]] += F(vk * m_val, 1) * scale_b

    by_q3: dict[int, list[int]] = {}
    for w_int, d3tag in comp_cert["rows"]:
        if type(w_int) is not int or w_int <= 0:
            raise ValueError("Non-positive degree-3 dual weight")
        op = d3tag[0]
        if op == "rlt3":
            t1, q1 = eval_lin_t7(d3tag[1], n, p_idx, zero_indices_m, tau_f=tau_f)
            t2, q2 = eval_lin_t7(d3tag[2], n, p_idx, zero_indices_m, tau_f=tau_f)
            t3, q3 = eval_lin_t7(d3tag[3], n, p_idx, zero_indices_m, tau_f=tau_f)
            pieces = [(t1, t2, t3, 1, q1 * q2 * q3)]
        elif op == "lq":
            tl, ql = eval_lin_t7(d3tag[1], n, p_idx, zero_indices_m, tau_f=tau_f)
            pieces = [(tl, ta, tb, sgn, ql * qq) for ta, tb, sgn, qq in eval_quad_t7(d3tag[2], n, p_idx, zero_indices_m)]
        elif op == "loc_sq_cut":
            tl, ql = eval_lin_t7(d3tag[1], n, p_idx, zero_indices_m, tau_f=tau_f)
            if len(d3tag[2]) != n_m:
                raise ValueError("loc_sq_cut vector length mismatch")
            qv = [(i, int(v)) for i, v in enumerate(d3tag[2]) if int(v) != 0]
            pieces = [(tl, qv, qv, 1, ql * sz_cut * sz_cut)]
        else:
            raise ValueError(f"Unknown cubic tag: {d3tag}")

        for t1, t2, t3, sgn, q_den in pieces:
            mq = by_q3.get(q_den)
            if mq is None:
                mq = [0] * n_orb3
                by_q3[q_den] = mq
            ws = w_int * sgn
            for i1, v1 in t1:
                to1 = triple_orb[i1]
                wv1 = ws * v1
                for i2, v2 in t2:
                    to12 = to1[i2]
                    wv12 = wv1 * v2
                    for i3, v3 in t3:
                        mq[to12[i3]] += wv12 * v3

    for q_den, mq in by_q3.items():
        sc_f = F(1, sw * q_den)
        for oid, val_i in enumerate(mq):
            if val_i:
                s_orb[oid] += val_i * sc_f

    orb_000 = triple_orb[0][0][0]
    u_comp = s_orb[orb_000] + sum((s for oid, s in enumerate(s_orb) if oid != orb_000 and s > 0), F(0))
    if u_comp >= claimed_target:
        raise ValueError(f"Complement ceiling {u_comp} >= {claimed_target}")
    if "upper" in comp_cert:
        un, ud = [int(x) for x in comp_cert["upper"].split("/")]
        if u_comp != F(un, ud):
            raise ValueError(f"Complement ceiling {u_comp} != header {un}/{ud}")
    return u_comp


def load_packed_strips_for_graph(cert_dir: Path, g_id: int) -> dict[int, list[dict]]:
    single = cert_dir / f"t7_g{g_id:02d}_strips.json"
    if single.exists():
        chunk_paths = [single]
    else:
        chunk_paths = sorted(
            cert_dir.glob(f"t7_g{g_id:02d}_strips_*.json"),
            key=lambda p: int(p.stem.split("_")[-1]),
        )
    by_orb: dict[int, list[dict]] = {}
    if chunk_paths:
        for idx_c, cp in enumerate(chunk_paths, 1):
            payload = load_json_exact(cp)
            assert int(payload["graph_id"]) == g_id and int(payload["chunk"]) == idx_c and int(payload["total_chunks"]) == len(chunk_paths)
            for s_obj in payload["strips"]:
                by_orb.setdefault(int(s_obj["orbit_index"]), []).append(s_obj)
    else:
        # Fallback for unpacked per-strip files
        for sp in sorted(cert_dir.glob(f"t7_g{g_id:02d}_orb*_strip_*.json")):
            orb_i = int(sp.stem.split("_")[2].replace("orb", ""))
            by_orb.setdefault(orb_i, []).append(load_json_exact(sp))
    return by_orb


def verify_closed_remaining_class(cert_dir: Path, g_id: int, dc: tuple, y0_list: list[F]) -> tuple[int, F, F]:
    n, n_core, cliques, edges, auts = build_k4_graph_and_auts_exact(dc)
    u_cols, orbits = find_maximizers_and_orbits_exact(n, n_core, cliques, edges, auts)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    p_idx = {p: k for k, p in enumerate(pairs)}
    n_m = 1 + len(pairs)
    zero_indices_m = build_tripod_zero_indices_exact(u_cols, pairs)

    comp_cert = load_json_exact(cert_dir / f"t7_g{g_id:02d}_complement_deg3.json")
    tau_f = F(int(comp_cert["tau_max"][0]), int(comp_cert["tau_max"][1]))
    strips_by_orb = load_packed_strips_for_graph(cert_dir, g_id)

    total_strips = 0
    worst_u = F(0)
    for oi, (rep_col, _, stab) in enumerate(orbits):
        if oi not in strips_by_orb or not strips_by_orb[oi]:
            raise FileNotFoundError(f"Missing strips for Class #{g_id:02d} Orbit {oi}")
        rep_idx = u_cols.index(rep_col)
        orb2_stab, n_orb_stab = build_pair_orbit_table(n_m, stab, pairs, p_idx)
        cur_lo = y0_list[oi]
        for cert in strips_by_orb[oi]:
            _, hi_f, u_s = verify_one_voronoi_strip_exact(
                cert, n, edges, p_idx, orb2_stab, n_orb_stab, rep_idx, len(stab), zero_indices_m, expected_lo=cur_lo
            )
            if u_s > worst_u:
                worst_u = u_s
            cur_lo = hi_f
            total_strips += 1
        if cur_lo != tau_f:
            raise ValueError(f"Class #{g_id:02d} Orbit {oi} ended at {cur_lo} != tau_max {tau_f}")

    u_comp = verify_deg3_complement_t7_exact(comp_cert, n, edges, pairs, p_idx, auts, zero_indices_m, expected_tau=tau_f)
    if u_comp > worst_u:
        worst_u = u_comp
    return total_strips, tau_f, worst_u


def verify_class01_bounds_exact(cert_dir: Path) -> tuple[F, F, F]:
    """Verifies Class #01 global Aut-invariant Degree-2 ceiling (< 2201/80, giving g_4(7) > 39/80)
    and outer Aut-invariant Degree-3 complement on Omega_{53/4} (< 39601/1456)."""
    dc1 = T7_CATALOG[0][1]
    cert1_aut = load_json_exact(cert_dir / "t7_g01_global_deg2_aut.json")
    u1_aut = verify_global_deg2_cert_dict(cert1_aut, claimed_cap=G01_GLOBAL_CAP, expected_dc=dc1)
    g4_lb = F(28, 1) - u1_aut
    if g4_lb <= G01_UNIVERSAL_G4_FLOOR:
        raise ValueError(f"Universal g_4(7) lower bound {g4_lb} <= {G01_UNIVERSAL_G4_FLOOR}")

    n1, nc1, clq1, ed1, auts1 = build_k4_graph_and_auts_exact(dc1)
    u_cols1, _ = find_maximizers_and_orbits_exact(n1, nc1, clq1, ed1, auts1)
    pairs1 = [(i, j) for i in range(n1) for j in range(i + 1, n1)]
    p_idx1 = {p: k for k, p in enumerate(pairs1)}
    zero_m1 = build_tripod_zero_indices_exact(u_cols1, pairs1)
    comp1_cert = load_json_exact(cert_dir / "t7_g01_outer_complement_deg3.json")
    if int(comp1_cert.get("graph_id", 1)) != 1 or int(comp1_cert.get("aut_order", len(auts1))) != len(auts1):
        raise ValueError("Class #01 outer complement metadata mismatch")
    u1_outer = verify_deg3_complement_t7_exact(
        comp1_cert, n1, ed1, pairs1, p_idx1, auts1, zero_m1, expected_tau=G01_OUTER_TAU
    )
    return u1_aut, g4_lb, u1_outer


def verify_f7_class02_packed(cert_dir: Path) -> tuple[int, F, F]:
    """Verifies Class #02 (F_7) from f7_strips_deg2.json + f7_complement_psl27_deg3.json."""
    edges = []
    for i, line in enumerate(FANO_LINES):
        q = tuple(sorted(list(line) + [7 + i]))
        for u, v in itertools.combinations(q, 2):
            edges.append((u, v))
    edges.sort()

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

    n = 14
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    p_idx = {p: k for k, p in enumerate(pairs)}
    n_m = 92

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

    orbit_map = {}
    for g in auts:
        dg = tuple(d1_mat[g[u]][g[v]] for u, v in pairs)
        if dg not in orbit_map:
            orbit_map[dg] = dg
    maximizers = list(orbit_map.values())
    idx0 = maximizers.index(d1_vec)
    maximizers[0], maximizers[idx0] = maximizers[idx0], maximizers[0]
    assert len(maximizers) == 21
    stab_d4 = [g for g in auts if tuple(d1_mat[g[u]][g[v]] for u, v in pairs) == d1_vec]
    assert len(stab_d4) == 8
    zero_indices_m = [[1 + idx for idx, val in enumerate(dg) if val == 0] for dg in maximizers]

    orb2_d4, n_orb_d4 = build_pair_orbit_table(n_m, stab_d4, pairs, p_idx)
    strips = load_json_exact(cert_dir / "f7_strips_deg2.json")["strips"]
    cur_lo = F(1, 160)
    worst_u = F(0)
    for cert in strips:
        _, hi_f, u_s = verify_one_voronoi_strip_exact(
            cert, n, edges, p_idx, orb2_d4, n_orb_d4, 0, 8, zero_indices_m, expected_lo=cur_lo
        )
        if u_s > worst_u:
            worst_u = u_s
        cur_lo = hi_f

    comp_cert = load_json_exact(cert_dir / "f7_complement_psl27_deg3.json")
    u_comp = verify_deg3_complement_t7_exact(comp_cert, n, edges, pairs, p_idx, auts, zero_indices_m, expected_tau=cur_lo)
    if u_comp > worst_u:
        worst_u = u_comp
    return len(strips), cur_lo, worst_u


# ============================================================================
# Stage 5: Combinatorial Profile Ceiling g_4^{tripod}(t) (t = 7..13) & G_10
# ============================================================================

def verify_g06_exact_gw_sdp_28_witness() -> tuple[F, int, F]:
    """Verifies the exact 1D S_3-invariant optimal affine pencil X(t) (t = X_{10,11}) of diag(X) = 1,
    X 1_{Q_a} = 0 (a = 1..7) on Class #06 (25 symmetric entry orbits, rank 24), proving that
    D_{0,3} + D_{3,7} - D_{0,7} == -2/9 identically across the entire optimal face (independent of t),
    and verifies the explicit rank-6 PSD witness X(1/3) in (1/18)*Z^{13x13} achieving SDP_GW(G_#06) == 28."""
    dc6 = T7_CATALOG[5][1]
    n, _nc, cliques, edges, auts = build_k4_graph_and_auts_exact(dc6, t=7)
    assert n == 13 and len(edges) == 42 and len(auts) == 6

    # 1. Exact zero-float RREF of the 25-variable S_3-invariant linear system diag(X)=1, X 1_{Q_a}=0
    orb_map: dict[tuple[int, int], int] = {}
    for i in range(n):
        for j in range(i, n):
            rep = min((min(g[i], g[j]), max(g[i], g[j])) for g in auts)
            if rep not in orb_map:
                orb_map[rep] = len(orb_map)
    n_orbs = len(orb_map)
    assert n_orbs == 25
    entry_orb = [
        [orb_map[min((min(g[i], g[j]), max(g[i], g[j])) for g in auts)] for j in range(n)]
        for i in range(n)
    ]
    t_col = entry_orb[10][11]
    rows: list[list[F]] = []
    for i in range(n):
        row = [F(0)] * (n_orbs + 1)
        row[entry_orb[i][i]] = F(1)
        row[n_orbs] = F(1)
        rows.append(row)
    for q_clq in cliques:
        for i in range(n):
            row = [F(0)] * (n_orbs + 1)
            for j in q_clq:
                row[entry_orb[i][j]] += F(1)
            rows.append(row)

    pivs: list[tuple[int, int]] = []
    r_idx = 0
    for col in range(n_orbs):
        if col == t_col:
            continue
        piv_r = next((ri for ri in range(r_idx, len(rows)) if rows[ri][col] != 0), None)
        if piv_r is None:
            continue
        rows[r_idx], rows[piv_r] = rows[piv_r], rows[r_idx]
        pv = rows[r_idx][col]
        rows[r_idx] = [val / pv for val in rows[r_idx]]
        for ri in range(len(rows)):
            if ri != r_idx and rows[ri][col] != 0:
                fac = rows[ri][col]
                rows[ri] = [rows[ri][k] - fac * rows[r_idx][k] for k in range(n_orbs + 1)]
        pivs.append((r_idx, col))
        r_idx += 1
    assert len(pivs) == 24
    for ri in range(r_idx, len(rows)):
        assert all(val == 0 for val in rows[ri])

    # Express every orbit entry as c0 + c1 * t (t = X_{10,11})
    pencil: dict[int, tuple[F, F]] = {t_col: (F(0), F(1))}
    for ri, col in pivs:
        pencil[col] = (rows[ri][n_orbs], -rows[ri][t_col])
    assert pencil[entry_orb[0][7]] == (F(-1, 3), F(0))
    assert pencil[entry_orb[0][3]] == (F(25, 36), F(-1, 4))
    assert pencil[entry_orb[3][7]] == (F(5, 12), F(1, 4))
    tri_c0 = ((F(1) - pencil[entry_orb[0][3]][0]) + (F(1) - pencil[entry_orb[3][7]][0]) - (F(1) - pencil[entry_orb[0][7]][0])) / 2
    tri_c1 = (-pencil[entry_orb[0][3]][1] - pencil[entry_orb[3][7]][1] + pencil[entry_orb[0][7]][1]) / 2
    assert (tri_c0, tri_c1) == (F(-2, 9), F(0))

    # 2. Explicit t = 1/3 witness X_#06 in (1/18)*Z^{13x13}

    x18 = (
        (18, 11, 11, 11, -16, -16, -16, -6, -6, -6, -13, -13, -13),
        (11, 18, 2, 2, -13, -10, -10, -10, -10, 9, -16, -3, -3),
        (11, 2, 18, 2, -10, -13, -10, -10, 9, -10, -3, -16, -3),
        (11, 2, 2, 18, -10, -10, -13, 9, -10, -10, -3, -3, -16),
        (-16, -13, -10, -10, 18, 16, 16, 7, 7, 2, 11, 10, 10),
        (-16, -10, -13, -10, 16, 18, 16, 7, 2, 7, 10, 11, 10),
        (-16, -10, -10, -13, 16, 16, 18, 2, 7, 7, 10, 10, 11),
        (-6, -10, -10, 9, 7, 7, 2, 18, -6, -6, 9, 9, -5),
        (-6, -10, 9, -10, 7, 2, 7, -6, 18, -6, 9, -5, 9),
        (-6, 9, -10, -10, 2, 7, 7, -6, -6, 18, -5, 9, 9),
        (-13, -16, -3, -3, 11, 10, 10, 9, 9, -5, 18, 6, 6),
        (-13, -3, -16, -3, 10, 11, 10, 9, -5, 9, 6, 18, 6),
        (-13, -3, -3, -16, 10, 10, 11, -5, 9, 9, 6, 6, 18),
    )
    x_mat = [[F(x18[i][j], 18) for j in range(13)] for i in range(13)]
    for i in range(13):
        assert x_mat[i][i] == F(1)
        for j in range(13):
            assert x_mat[i][j] == x_mat[j][i]
    for q_clq in cliques:
        assert sum(x_mat[u][v] for u in q_clq for v in q_clq) == F(0)

    # Exact rational pivoted LDL^T proving X >= 0 of exact rank 6
    m_work = [list(row) for row in x_mat]
    active = list(range(13))
    rk = 0
    while active:
        piv = None
        for a in active:
            if m_work[a][a] < 0:
                raise ValueError("X_#06 is not PSD")
            if m_work[a][a] > 0:
                piv = a
                break
        if piv is None:
            for r_i in active:
                for c_i in active:
                    assert m_work[r_i][c_i] == F(0)
            break
        rk += 1
        active.remove(piv)
        pv = m_work[piv][piv]
        for idx_r, r_i in enumerate(active):
            if m_work[r_i][piv] != 0:
                fac = m_work[r_i][piv] / pv
                for c_i in active[idx_r:]:
                    nv = m_work[r_i][c_i] - fac * m_work[piv][c_i]
                    m_work[r_i][c_i] = m_work[c_i][r_i] = nv
    assert rk == 6

    d_gw = [[F(0) if i == j else (F(1) - x_mat[i][j]) / 2 for j in range(13)] for i in range(13)]
    gw_obj = sum((d_gw[u][v] for u, v in edges), F(0))
    assert gw_obj == F(28)
    min_tri = min(
        d_gw[i][k] + d_gw[j][k] - d_gw[i][j]
        for i in range(13) for j in range(13) if i != j
        for k in range(13) if k != i and k != j
    )
    assert min_tri == F(-2, 9)
    return gw_obj, rk, min_tri


def verify_profile_ceiling_and_g10() -> None:
    for t in range(7, 14):
        best_v = F(0)
        for a2 in range(t):
            for a1 in range(t - a2 + 1):
                if a1 + a2 > t - 1:
                    continue
                for a0 in range(min(t - a2 - a1, t - 1 - a2, t - 1 - a1) + 1):
                    r1 = t - a0 - a1 - a2
                    for b0 in range(min(r1, t - 1 - a1 - a2) + 1):
                        for b1 in range(min(r1 - b0, t - 1 - a0 - a2) + 1):
                            for b2 in range(min(r1 - b0 - b1, t - 1 - a0 - a1) + 1):
                                r2 = r1 - b0 - b1 - b2
                                for c2 in range(r2 + 1):
                                    for c1 in range(r2 - c2 + 1):
                                        for c0 in range(r2 - c2 - c1 + 1):
                                            x = 4 * a2 + 2 * b0 + 2 * b1 + b2 + 3 * c2
                                            y = 4 * a1 + 2 * b0 + b1 + 2 * b2 + 3 * c1
                                            z = 4 * a0 + b0 + 2 * b1 + 2 * b2 + 3 * c0
                                            v = omega_exact(x, y, z)
                                            if v > best_v:
                                                best_v = v
        exact_formula = F(1, 1) - F((5 * t - 1) ** 2, 8 * t * (t + 1) * (2 * t - 1))
        assert F(4 * t, 1) - best_v == exact_formula

    cliques_10 = [(a, 3 + b, 6 + ((a + b) % 3), 9 + ((a + 2 * b) % 3)) for a in range(3) for b in range(3)]
    cliques_10.append((0, 1, 2, 12))
    edges_10 = sorted({(min(u, v), max(u, v)) for c in cliques_10 for u, v in itertools.combinations(c, 2)})
    assert len(edges_10) == 60
    mc10, l10 = exact_maxcut_and_tripod_L(13, 12, cliques_10, edges_10)
    assert mc10 == 39 and l10 == F(39, 1)


# ============================================================================
# Stage 6: 12-Mutant Adversarial Negative-Control Selftest
# ============================================================================

def run_selftest(cert_dir: Path, cert4: dict, s1_data: dict, y0_by_g: dict[int, list[F]]) -> int:
    dc7 = T7_REMAINING[0][1]
    n7, nc7, clq7, ed7, auts7 = build_k4_graph_and_auts_exact(dc7)
    u_cols7, orbs7 = find_maximizers_and_orbits_exact(n7, nc7, clq7, ed7, auts7)
    pairs7 = [(i, j) for i in range(n7) for j in range(i + 1, n7)]
    p_idx7 = {p: k for k, p in enumerate(pairs7)}
    zero_m7 = build_tripod_zero_indices_exact(u_cols7, pairs7)
    rep_col7, _, stab7 = orbs7[0]
    rep_idx7 = u_cols7.index(rep_col7)
    orb2_s7, n_orb_s7 = build_pair_orbit_table(1 + len(pairs7), stab7, pairs7, p_idx7)
    g07_strips = load_packed_strips_for_graph(cert_dir, 7)[0]
    g07_comp = load_json_exact(cert_dir / "t7_g07_complement_deg3.json")
    tau7 = F(int(g07_comp["tau_max"][0]), int(g07_comp["tau_max"][1]))
    c0 = copy.deepcopy(g07_strips[0])
    y0_7 = y0_by_g[7][0]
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
    expect_fail("M1_ast_non_exact_literal", lambda: enforce_zero_float_src("z = 27.198\n", "<m1>"))

    # M2: JSON non-exact literal injection
    expect_fail(
        "M2_json_non_exact_literal",
        lambda: json.loads('{"v": 0.5}', **{"parse_" + FORBIDDEN_FLOAT: _reject_json_non_exact}),
    )

    # M3: Overlapping dual edge -> 2 shared vertices between K_4 cliques
    expect_fail("M3_overlapping_dual_edge", lambda: build_k4_graph_from_dual(((0, 1, 2), (0, 1, 3)), t=4))

    # M4: (2,2)-bipartitionable graph rejected by obstruction audit
    n_b, nc_b, cl_b, ed_b = build_k4_graph_from_dual(((0, 1),), t=2)
    expect_fail("M4_bipartitionable_graph_rejected", lambda: exact_maxcut_and_tripod_L(n_b, nc_b, cl_b, ed_b))

    # M5: Negative dual row weight in Class #04 certificate
    m5 = copy.deepcopy(cert4)
    m5["rows"][0][0] = -1
    expect_fail("M5_negative_dual_weight_g04", lambda: verify_global_deg2_cert_dict(m5))

    # M6: Tampered upper_exact header in Class #04 certificate
    m6 = copy.deepcopy(cert4)
    m6["upper_exact"] = "26/1"
    expect_fail("M6_tampered_upper_header_g04", lambda: verify_global_deg2_cert_dict(m6))

    # M7: Inflated Stage-1 analytic ball radius y0 on Class #07
    m7 = copy.deepcopy(s1_data)
    m7["graphs"]["7"]["orbits"][0]["y0"] = [1, 2]
    expect_fail("M7_inflated_stage1_ball_radius", lambda: verify_stage1_all5_zero_float(m7))

    # M8: Broken contiguity on Class #07 Stage-2 Voronoi strip
    expect_fail(
        "M8_strip_chaining_gap",
        lambda: verify_one_voronoi_strip_exact(c0, n7, ed7, p_idx7, orb2_s7, n_orb_s7, rep_idx7, len(stab7), zero_m7, expected_lo=y0_7 + F(1, 500)),
    )

    # M9: Negative copositive weight in Class #07 strip
    m9 = copy.deepcopy(c0)
    m9["rows"].append([1, ["prod", ["one"], ["cop", [-1] + [1] * (n7 - 1)]]])
    expect_fail(
        "M9_negative_copositive_weight",
        lambda: verify_one_voronoi_strip_exact(m9, n7, ed7, p_idx7, orb2_s7, n_orb_s7, rep_idx7, len(stab7), zero_m7, expected_lo=y0_7),
    )

    # M10: Degenerate Ptolemy 4-tuple in Class #07 strip
    m10 = copy.deepcopy(c0)
    m10["rows"].append([1, ["pt", 0, 1, 1, 2]])
    expect_fail(
        "M10_degenerate_ptolemy_tuple",
        lambda: verify_one_voronoi_strip_exact(m10, n7, ed7, p_idx7, orb2_s7, n_orb_s7, rep_idx7, len(stab7), zero_m7, expected_lo=y0_7),
    )

    # M11: Self Voronoi maximizer index in Class #07 strip
    m11 = copy.deepcopy(c0)
    m11["rows"].append([1, ["prod", ["one"], ["vor", rep_idx7]]])
    expect_fail(
        "M11_self_voronoi_index",
        lambda: verify_one_voronoi_strip_exact(m11, n7, ed7, p_idx7, orb2_s7, n_orb_s7, rep_idx7, len(stab7), zero_m7, expected_lo=y0_7),
    )

    # M12: Voronoi tag injected into global Degree-3 complement
    m12 = dict(g07_comp)
    m12["rows"] = [[1, ["rlt3", ["one"], ["one"], ["vor", 0]]]] + g07_comp["rows"]
    expect_fail(
        "M12_voronoi_tag_in_complement",
        lambda: verify_deg3_complement_t7_exact(m12, n7, ed7, pairs7, p_idx7, auts7, zero_m7, expected_tau=tau7),
    )

    # M13: Cross-graph certificate swap (Class #04 certificate presented as Class #01 global ceiling)
    expect_fail(
        "M13_cross_graph_cert_swap_g01",
        lambda: verify_global_deg2_cert_dict(cert4, claimed_cap=G01_GLOBAL_CAP, expected_dc=T7_CATALOG[0][1]),
    )

    # M14: Tampered tau_max handoff on Class #01 outer Degree-3 complement
    dc1 = T7_CATALOG[0][1]
    n1, nc1, clq1, ed1, auts1 = build_k4_graph_and_auts_exact(dc1)
    u_cols1, _ = find_maximizers_and_orbits_exact(n1, nc1, clq1, ed1, auts1)
    pairs1 = [(i, j) for i in range(n1) for j in range(i + 1, n1)]
    p_idx1 = {p: k for k, p in enumerate(pairs1)}
    zero_m1 = build_tripod_zero_indices_exact(u_cols1, pairs1)
    g01_outer = load_json_exact(cert_dir / "t7_g01_outer_complement_deg3.json")
    expect_fail(
        "M14_g01_outer_complement_tau_mismatch",
        lambda: verify_deg3_complement_t7_exact(g01_outer, n1, ed1, pairs1, p_idx1, auts1, zero_m1, expected_tau=F(51, 4)),
    )
    return passed


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--cert-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--pack-from", type=Path, default=None, help="Pack t7_gXX strip/complement certs from scratch dir into --cert-dir")
    parser.add_argument("--pack-classes", type=int, nargs="+", default=[1, 3], help="Class IDs to pack when --pack-from is set")
    parser.add_argument("--skip-enum", action="store_true", help="Skip 235,199 dual-packing enumeration (fast cert-only mode)")
    parser.add_argument("--require-all-7", action="store_true", help="Require all 7 t=7 classes (#01..#07) to have full certificates present")
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()

    t_all_ns = time.perf_counter_ns()
    src_path = Path(__file__).resolve()
    src = src_path.read_text(encoding="utf-8")
    nodes = enforce_zero_float_src(src, str(src_path))
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()

    if args.pack_from is not None:
        print(f"[PACK] Packing classes {args.pack_classes} from {args.pack_from} into {args.cert_dir}...")
        pack_t7_classes_from_scratch(args.pack_from, args.cert_dir, args.pack_classes)

    n_anc, max_anc = audit_anc_directory(args.cert_dir)
    print(f"[0/6] Zero-float AST & anc/ audit PASSED ({nodes} AST nodes, {n_anc} files <= {max_anc:,} B < 3.5 MiB, SHA-256: {sha})")

    t_cls_ns = time.perf_counter_ns()
    checked_t7 = verify_t7_classification_and_catalog(run_full_enum=not args.skip_enum)
    enum_msg = f"{checked_t7:,} t=7 dual packings -> " if not args.skip_enum else ""
    print(f"[1/6] Classification ({enum_msg}7 canonical classes, unique K_4-partition, exact MaxCut & L) PASSED in {fmt_elapsed_ns(time.perf_counter_ns() - t_cls_ns)}")

    t_g04_ns = time.perf_counter_ns()
    cert4 = load_json_exact(args.cert_dir / "t7_graph04_deg2_exact.json")
    u4 = verify_global_deg2_cert_dict(cert4, claimed_cap=TARGET_F7, expected_dc=T7_CATALOG[3][1])
    s1_data = load_json_exact(args.cert_dir / "t7_all5_stage1_analytic_balls.json")
    y0_by_g = verify_stage1_all5_zero_float(s1_data)
    print(
        f"[2/6] Class #04 Elimination (U_4 = {fmt_dec_exact(u4)} < {fmt_dec_exact(TARGET_F7)}, margin > 1/{1 + int(F(1)/(TARGET_F7 - u4))}) "
        f"& Universal Stage 1 Across All 13 Orbits (#07,#05,#06,#01,#03) PASSED in {fmt_elapsed_ns(time.perf_counter_ns() - t_g04_ns)}"
    )

    t_s23_ns = time.perf_counter_ns()
    closed_classes = [4]
    if (args.cert_dir / "f7_strips_deg2.json").exists() and (args.cert_dir / "f7_complement_psl27_deg3.json").exists():
        t_f7_c = time.perf_counter_ns()
        ns_f7, tau_f7, wu_f7 = verify_f7_class02_packed(args.cert_dir)
        closed_classes.append(2)
        print(
            f"      [Class #02 = F_7] {ns_f7:2d} strips + Deg-3 Omega_{{{tau_f7}}} | worst U = {fmt_dec_exact(wu_f7)} "
            f"(margin > 1/{1 + int(F(1)/(TARGET_F7 - wu_f7))}) in {fmt_elapsed_ns(time.perf_counter_ns() - t_f7_c)}"
        )

    for g_id, dc, _, _ in T7_REMAINING:
        comp_path = args.cert_dir / f"t7_g{g_id:02d}_complement_deg3.json"
        if comp_path.exists():
            t_gc = time.perf_counter_ns()
            n_st, tau_g, wu_g = verify_closed_remaining_class(args.cert_dir, g_id, dc, y0_by_g[g_id])
            closed_classes.append(g_id)
            print(
                f"      [Class #{g_id:02d}]       {n_st:3d} strips + Deg-3 Omega_{{{tau_g}}} | worst U = {fmt_dec_exact(wu_g)} "
                f"(margin > 1/{1 + int(F(1)/(TARGET_F7 - wu_g))}) in {fmt_elapsed_ns(time.perf_counter_ns() - t_gc)}"
            )

    closed_sorted = sorted(closed_classes)
    if args.require_all_7 and closed_sorted != [1, 2, 3, 4, 5, 6, 7]:
        raise RuntimeError(f"--require-all-7 failed: verified closed classes = {closed_sorted}")
    print(f"[3/6] Complete Stage 1+2+3 Zero-Float Closure Verified on {len(closed_sorted)}/7 t=7 Classes {closed_sorted} in {fmt_elapsed_ns(time.perf_counter_ns() - t_s23_ns)}")

    g01_global_p = args.cert_dir / "t7_g01_global_deg2_aut.json"
    g01_outer_p = args.cert_dir / "t7_g01_outer_complement_deg3.json"
    u1_aut = None
    g4_lb = None
    if g01_global_p.exists() and g01_outer_p.exists():
        t_g1_ns = time.perf_counter_ns()
        u1_aut, g4_lb, u1_outer = verify_class01_bounds_exact(args.cert_dir)
        print(
            f"      [Class #01 Global & Outer] U_#01^Aut = {fmt_dec_exact(u1_aut)} < 2201/80 -> g_4(7) >= {fmt_dec_exact(g4_lb)} > 39/80; "
            f"Deg-3 Omega_{{53/4}} U = {fmt_dec_exact(u1_outer)} (margin > 1/{1 + int(F(1)/(TARGET_F7 - u1_outer))}) "
            f"in {fmt_elapsed_ns(time.perf_counter_ns() - t_g1_ns)}"
        )

    t_pr_ns = time.perf_counter_ns()
    gw6, rk6, tri6 = verify_g06_exact_gw_sdp_28_witness()
    verify_profile_ceiling_and_g10()
    print(
        f"[4/6] Class #06 Exact GW-SDP={gw6} (rank={rk6}, tri={tri6}), "
        f"Combinatorial Tripod Gap g_4^{{tripod}}(t) (t=7..13), & L(G_10)=39 PASSED in {fmt_elapsed_ns(time.perf_counter_ns() - t_pr_ns)}"
    )

    if args.selftest:
        t_st_ns = time.perf_counter_ns()
        print("[5/6] Running 14-mutant adversarial negative-control selftest...")
        n_mut = run_selftest(args.cert_dir, cert4, s1_data, y0_by_g)
        assert n_mut == 14
        print(f"      All {n_mut}/14 adversarial mutants REJECTED in {fmt_elapsed_ns(time.perf_counter_ns() - t_st_ns)}")

    if closed_sorted == [1, 2, 3, 4, 5, 6, 7]:
        print(f"[6/6] ALL 7/7 t=7 K_4-OBSTRUCTIONS CLOSED: g_4(7) = g_4^P(7) = 1167/1456 PROVED ({fmt_elapsed_ns(time.perf_counter_ns() - t_all_ns)}).")
    elif closed_sorted == [2, 3, 4, 5, 6, 7] and g4_lb is not None:
        print(
            f"[6/6] ALL CHECKS PASSED: 6/7 classes {closed_sorted} closed at <= 39601/1456 + Class #01 universal bound "
            f"g_4(7) = 28 - kappa_P(G_#01) in [{fmt_dec_exact(g4_lb)}, {fmt_dec_exact(F(1167, 1456))}] (> 39/80) "
            f"in {fmt_elapsed_ns(time.perf_counter_ns() - t_all_ns)}."
        )
    else:
        pending = [g for g in range(1, 8) if g not in closed_sorted]
        print(f"[6/6] ALL CHECKS PASSED for {len(closed_sorted)}/7 closed classes {closed_sorted} (pending pack: {pending}) in {fmt_elapsed_ns(time.perf_counter_ns() - t_all_ns)}.")


if __name__ == "__main__":
    main()
