Ancillary Zero-Float Python Verifiers and Rational Certificates
===============================================================

Manuscript:
  Symmetry Breaking, Negative-Type Kernel Obstructions, and Minimal
  Four-Clique Decompositions in Ptolemaic Graph Relaxations
  Author: Justin Bronder (Corabo Inc., bronder@corabo.com)
  Date:   December 30, 2026

Requirements:
  - Python 3.10+ standard library ONLY (zero third-party packages, zero
    floating-point literals or references enforced at startup via ast.parse,
    and zero floating-point tokens in JSON certificates enforced via parse_float).
  - Every file in this directory is uncompressed plain text (< 3.0 MiB each;
    zero nested archives).

Quick Verification Commands (run from repository root or anc/ parent):
  python -I -B verifiers/verify_j73_and_f7.py --selftest
  python -I -B verifiers/verify_t7_k4_obstructions.py --selftest

  (Fast certificate-only check skipping the 235,199 dual-packing census:)
  python -I -B verifiers/verify_t7_k4_obstructions.py --skip-enum --selftest

Companion Zero-Import Lean 4 Formalization (lean/, toolchain leanprover/lean4:v4.37.1):
  cd lean
  lake build PtolemaicFanoObstructions Verify

File Inventory:
  1. verify_j73_and_f7.py
     Pure-stdlib zero-float verifier for J(7,3) (MaxCut = 126; exact Q(sqrt(2))
     and rational polynomial proof of kappa_P^{S_7}(J(7,3)) = 1575*(8-3*sqrt(2))/46;
     full-Fano apex ceiling 100489/780; unconditional global proof of
     L(J(7,3)) = 648/5 across all 3^35 colourings; 103-orbit S_7 Degree-2
     certificate; rank-14 negative-type kernel metric d_0 = (5/8, 5/12, 5/8)
     and 8-polytabloid zero-diagonal fluctuation Xi in Sym_0(V_3)) and the
     complete 4-stage proof of kappa(F_7) = kappa_P(F_7) = L(F_7) = 39601/1456
     with 12-mutant adversarial --selftest.

  2. verify_t7_k4_obstructions.py
     Pure-stdlib zero-float verifier for t = 4..7 dual-packing classification
     (235,199 dual packings at t = 7 -> 7 canonical classes, unique K_4
     edge-partition, |Aut(G)| = |Aut(G,K)|, exact MaxCut and tripod L),
     Class #04 Degree-2 elimination, universal 13-orbit Stage-1 local conical
     isolation, complete Stage 1+2+3 zero-float closure of 6/7 t = 7 classes
     (#02 = F_7, #03, #04, #05, #06, #07), Class #01 global Aut-invariant
     Degree-2 ceiling (< 2201/80 -> g_4(7) > 39/80) and outer Degree-3
     complement (Omega_{53/4}), Class #06 exact 1D S_3-invariant GW-SDP = 28
     pencil and rank-6 witness, g_4^{tripod}(t) for t = 7..13,
     MaxCut(G_10) = L(G_10) = 39, and 14-mutant adversarial --selftest.

  3. j73_tripod_90_36_36_witness.json
     Punctured-Fano 3-colouring witness on J(7,3) realizing cross-edges (90, 36, 36)
     and omega(90, 36, 36) = 648/5.

  4. j73_s7_deg2_exact.json
     Global S_7-invariant Degree-2 rational Positivstellensatz certificate on J(7,3)
     across all 177,906 degree-<=2 monomials (103 orbits).

  5. f7_strips_deg2.json & f7_complement_psl27_deg3.json
     Nine contiguous D_4-invariant Degree-2 Voronoi strip certificates covering
     [1/160, 17/2] and PSL(2,7)-invariant Degree-3 complement certificate on
     Omega_{17/2} for the 14-vertex padded Fano graph F_7 (Class #02).

  6. t7_graph04_deg2_exact.json
     Global Aut(G_#04)-invariant Degree-2 certificate proving kappa_P(G_#04) < 39601/1456.

  7. t7_all5_stage1_analytic_balls.json
     Universal Stage-1 rational block-probability and flow certificates proving
     strict local conical tripod isolation across all 13 Aut(G)-orbits of t = 7
     Classes #07, #05, #06, #01, and #03.

  8. t7_g03_strips_1..17.json, t7_g03_complement_deg3.json,
     t7_g05_strips_1..3.json, t7_g05_complement_deg3.json,
     t7_g06_strips_1..4.json, t7_g06_complement_deg3.json,
     t7_g07_strips.json, t7_g07_complement_deg3.json
     Packed (< 3.0 MiB per file) Stage-2 Voronoi strip and Stage-3 Aut(G)-invariant
     Degree-3 complement certificates closing Classes #03, #05, #06, and #07 at <= 39601/1456.

  9. t7_g01_global_deg2_aut.json & t7_g01_outer_complement_deg3.json
     Global Aut(G_#01)-invariant Degree-2 rational certificate proving
     kappa_P(G_#01) < 2201/80 (establishing g_4(7) = 28 - kappa_P(G_#01) > 39/80
     unconditionally across all 235,199 t = 7 dual packings) and Aut(G_#01)-invariant
     Degree-3 outer complement certificate on Omega_{53/4} (< 39601/1456).
