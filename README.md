# Symmetry Breaking, Negative-Type Kernel Obstructions, and Minimal Four-Clique Decompositions in Ptolemaic Graph Relaxations

Companion zero-floating-point Python standard-library verifiers (`verifiers/*.py`, `0` floating-point literals or references enforced via `ast.parse`, uncompressed zero-float JSON certificates `< 3.0 MiB` each with zero nested archives), zero-import Lean 4 (`leanprover/lean4:v4.37.1` over `Init`, `0 sorry`, `0 native_decide`) formalization, and manuscript source (`paper/ptolemaic_fano_obstructions.tex` and `.pdf`).

---

## Main Results

1. **Exceptional Johnson Graph $J(7,3)$ (`35` vertices, `210` edges, $|\mathrm{Aut}(J(7,3))| = 5{,}040$):**
   - **Exact Maximum Cut and Two-Step Fano Symmetry-Breaking Chain:** $\mathrm{MaxCut}(J(7,3)) = 126$ (two disjoint Fano planes), and
     $$\kappa^{S_7}(J(7,3)) = \kappa_P^{S_7}(J(7,3)) = \frac{1575(8 - 3\sqrt{2})}{46} < \frac{100489}{780} = \max_{\pi^{-1}(2) = F_1} \omega < \frac{648}{5} = L(J(7,3)) < \frac{525}{4}.$$
   - **Unconditional Pure-Stdlib Proof of $L(J(7,3)) = \frac{648}{5}$ (`0.16s`, zero external solvers):** Proved globally across all $3^{35}$ three-colorings via degree-$12$ cut parity ($x \equiv y \equiv z \pmod{2}$), $21$-clique per-$K_5$ deficit classification ($3x + 2y + 2z \le 414$), and branch-and-bound refutation ($\mathrm{MaxCut}(J(7,3) \setminus C_8^*) = 76 < 78$) of the unique remaining same-parity triple $(78, 48, 42)$.
   - **Negative-Type Bose–Mesner Kernel Obstruction at $\frac{525}{4}$:** Global $S_7$-invariant Degree-2 certificate (`103` orbits across `177,906` monomials), exact pivoted rational $L D L^\top$ verification of the rank-`14`, nullity-`21` negative-type kernel metric $d_0 = (\frac{5}{8}, \frac{5}{12}, \frac{5}{8})$ ($\mathbf{1}\mathbf{1}^\top - 2D_0 = \frac{5}{2} E_3 \succeq 0$, all $21$ $\mathrm{cop}(K_5^{(q)})(d_0) = 0$, triangle slack $\ge \frac{5}{24}$, two-orbit Ptolemy defect $-\frac{25}{576}$ across $2{,}520$ unordered four-subsets), and explicit signed $8$-polytabloid $\{-1, 0, +1\}^{35 \times 35}$ zero-diagonal fluctuation $\Xi \in \mathrm{Sym}_0(V_3)$ annihilating all $21$ linearized $K_5$ copositive forms while achieving $+\frac{4}{315} > 0$ $S_7$-averaged quadratic Ptolemy repair.

2. **Padded Fano Graph $F_7$ (`14` vertices, `42` edges, $|\mathrm{Aut}(F_7)| = 168$):**
   - Resolves Tomar's padded-Fano question (`hexagon:2612.05119v3`, Table 1 and Section 7.1):
     $$\kappa(F_7) = \kappa_P(F_7) = L(F_7) = \frac{39601}{1456} = 28 - \frac{1167}{1456},$$
     with equality attained among all admissible Ptolemaic pseudometrics if and only if $d$ belongs to the single transitive $\mathrm{PSL}(2,7)$-orbit $\{d^{(1)}, \dots, d^{(21)}\}$ of $21$ $5 \mid 4 \mid 5$ tripod pseudometrics.

3. **Minimal ($t = 7$) Non-$(2,2)$-Bipartitionable $K_4$-Decomposed Simple Graphs (`235,199` dual packings $\to$ `7` canonical classes):**
   - Complete zero-float dual-packing census for $t \le 6$ (`0` obstructions) and $t = 7$ (`7` non-isomorphic simple graphs, each admitting a **unique** edge partition into seven $K_4$ cliques with $|\mathrm{Aut}(G)| = |\mathrm{Aut}(G, \mathcal{K})|$).
   - Exact $1$-dimensional $S_3$-invariant optimal affine pencil $X(t)$ and rank-$6$ rational correlation matrix $X(1/3) \in \frac{1}{18}\mathbb{Z}^{13 \times 13}$ proving $\mathrm{SDP}_{\mathrm{GW}}(G_{\#06}) = 28 = 4 \times 7$ while $D = \frac{\mathbf{1}\mathbf{1}^\top - X}{2}$ satisfies $D_{0,3} + D_{3,7} - D_{0,7} = -\frac{2}{9}$ across the entire $S_3$-invariant optimal face (and $\min_{i,j,k}(D_{ik}+D_{jk}-D_{ij}) \le -\frac{2}{9}$ for every optimal $X \succeq 0$), contrasting with $\kappa(G_{\#06}) = \kappa_P(G_{\#06}) = \frac{39601}{1456}$.
   - Universal Stage-1 local conical tripod isolation across all `13` `Aut(G)`-orbits of `#07, #05, #06, #01, #03` via cross-block $4$-point Ptolemy margin transport, global Degree-2 elimination of `#04` ($\kappa_P(G_{\#04}) < \frac{39601}{1456}$), and complete $4$-stage zero-float closure of **six of the seven** $t = 7$ classes (`#02 = F_7`, `#03`, `#04`, `#05`, `#06`, `#07`) at $\le \frac{39601}{1456}$.
   - Exact reduction $g_4(7) = 28 - \kappa_P(G_{\#01})$ to the single $14$-vertex graph $G_{\#01}$, paired with a zero-float global $\mathrm{Aut}(G_{\#01})$-invariant Degree-2 certificate (`t7_g01_global_deg2_aut.json`: $\kappa_P(G_{\#01}) < \frac{2201}{80} = 27.5125$) and outer Degree-3 complement (`t7_g01_outer_complement_deg3.json`: $\Omega_{53/4}$), proving unconditionally across all $235{,}199$ dual packings that
     $$\frac{39}{80} < g_4(7) = 28 - \kappa_P(G_{\#01}) \le \frac{1167}{1456}$$
     ($> 14.6\times$ Tomar's universal lower bound $\frac{1}{30}$), plus discrete verification of $g_4^L(t)$ ($t = 7..13$) and $\mathrm{MaxCut}(G_{10}) = L(G_{10}) = 39$.

4. **Open Problems (Section 7):**
   - **Open Problem 7.1:** Whether $\kappa(G_{\#01}) = \kappa_P(G_{\#01}) = \frac{39601}{1456}$ (equivalently $g_4(7) = \frac{1167}{1456}$) on the localized Voronoi defect annulus $\min_{m=1,\dots,9} Y_m(d) \in (\frac{1}{368}, \frac{53}{4})$ (numerically $[\frac{31}{4}, \frac{53}{4}]$).
   - **Open Problem 7.2:** Whether $\kappa(J(7,3)) = \kappa_P(J(7,3)) = \frac{648}{5}$ once $S_7$-symmetry is broken, and the exact values of $\kappa_P^{S_8}(J(8,4))$, $L(J(8,4))$, $\kappa(J(8,4))$, and $\kappa_P(J(8,4))$.
   - **Open Problem 7.3:** Whether the $S_7$-invariant degree-$4$ sum-of-squares relaxation on $J(7,3)$ breaks the $\frac{525}{4}$ zero-diagonal $V_3$ kernel barrier of Theorem 4.1 and reaches $\kappa_P^{S_7}(J(7,3)) = \frac{1575(8 - 3\sqrt{2})}{46}$.

---

## Repository Layout

- `paper/ptolemaic_fano_obstructions.tex` & `paper/ptolemaic_fano_obstructions.pdf` — Manuscript source and compiled PDF.
- `verifiers/verify_j73_and_f7.py` — Pure-stdlib zero-float verifier for $J(7,3)$ and $F_7$ (`12`-mutant `--selftest`).
- `verifiers/verify_t7_k4_obstructions.py` — Pure-stdlib zero-float verifier and `< 3.0 MiB` certificate packer for $t = 7$ $K_4$-obstructions (`14`-mutant `--selftest`).
- `verifiers/*.json` & `verifiers/README.txt` — Uncompressed zero-float rational certificates (`< 3.0 MiB` per file, zero nested archives) and `anc/` guide.
- `lean/` — Zero-import Lean 4 (`v4.37.1` over `Init`) formalization of `19` theorems and `#print axioms` audit (`lean/Verify.lean`).

---

## Verification Commands

```powershell
python -I -B verifiers/verify_j73_and_f7.py --selftest
python -I -B verifiers/verify_t7_k4_obstructions.py --selftest

cd lean
lake build PtolemaicFanoObstructions Verify
```

---

## License

All verification code, certificate JSON files, and Lean 4 formalizations are licensed under the Apache License, Version 2.0 (`LICENSE`); the manuscript in `paper/` is distributed under CC BY 4.0.
