import PtolemaicFanoObstructions.Basic

/-!
# Exceptional Johnson Graph `J(7,3)` — Tripod Symmetry-Breaking Chain, 21-`K_5` Identity,
and Negative-Type Bose–Mesner Kernel Metric `d_0` (Zero-Import Lean 4 v4.37.1)

Formalizes:
1. **Tripod functional & two-step Punctured-Fano symmetry-breaking chain:**
   - `j73_tripod_symmetry_breaking_chain`:
     `tripodOmega 81 45 39 = 100489 / 780 < 648 / 5 = tripodOmega 90 36 36 < 525 / 4`.
   - `j73_s7_proxy_below_fano_apex`: for every rational proxy `r > 0` with `r^2 ≥ 18` (`r ≥ 3√2`),
     `(1575 * (8 - r)) / 46 < 100489 / 780 < 648 / 5`.
   - `j73_s7_star_ptolemy_upper_bound`: directly from 4-point Ptolemy `d_1^2 ≤ 2 d_2^2` and the
     15-vertex star capacity inequality `16 d_1 + 12 d_2 ≤ 15` (`d_1, d_2 ≥ 0`), proves over `Rat`
     both endpoint polynomial signs `P(128648715 / 1000000) > 0 > P(128648716 / 1000000)` and
     `210 d_1 < 128648716 / 1000000 < 100489 / 780 < 648 / 5`.
   - `j73_fano_apex_15_slice_ceiling`: for every `k ∈ {0, ..., 14}`,
     `tripodOmega (min 81 (42 + 3k)) (3k) (84 - 3k) ≤ 100489 / 780`.
2. **Exact 35-vertex `J(7,3)` 12-regularity, 21-`K_5` partition & negative-type kernel metric `d_0`:**
   - `j73_pair_cliques_partition_210_edges`: machine-checks on the explicit 35 triples `C([7], 3)`
     that every vertex has degree 12 (`210` edges) and that the 21 pair-cliques `K_{ab} ≅ K_5`
     have size 5 and partition all 210 edges of `J(7,3)`.
   - `j73_degree1_k5_cop_identity`: exact symbolic degree-1 identity
     `∑_{q < 21} ∑_{e ∈ K_5^{(q)}} d(e) = 525 / 4 - (25 / 4) ∑_{q < 21} cop(K_5^{(q)})(d)`.
   - `j73_kernel_metric_properties`: machine-checks `F(d_0) = 525 / 4`, `cop(K_5^{(q)})(d_0) = 0`
     for all `q : Fin 21`, `IsPseudometric 35 d_0`, strict non-degenerate triangle slack `≥ 5 / 24`
     (with equality at `((0,1,2),(0,1,3),(0,4,5))`), and exact 4-point Ptolemy defect `-25 / 576`
     on `((0,1,2),(0,1,3),(0,4,5),(0,4,6))`.
-/

namespace PtolemaicFanoObstructions

/-! ## 1. Tripod Functional and Two-Step Punctured-Fano Symmetry Breaking on `J(7,3)` -/

/-- Sort three natural numbers `(x, y, z)` in non-increasing order `(a, b, c)` (`a ≥ b ≥ c`). -/
def sort3Desc (x y z : Nat) : Nat × Nat × Nat :=
  let (x1, y1) := if x ≥ y then (x, y) else (y, x)
  if z ≥ x1 then (z, x1, y1)
  else if z ≥ y1 then (x1, z, y1)
  else (x1, y1, z)

/-- Exact 3-site tripod objective `ω(x, y, z)` over `Rat`:
for sorted cross-edge counts `a ≥ b ≥ c`, equals `(ab + bc + ca)^2 / (4 a b c)` in the strict
interior tripod regime `c > 0 ∧ (a + b) c > a b`, and collapses to the 2-cut `a + b` otherwise. -/
def tripodOmega (x y z : Nat) : Rat :=
  let (a, b, c) := sort3Desc x y z
  if c > 0 ∧ (a + b) * c > a * b then
    let num : Rat := (a * b + b * c + c * a : Nat)
    let den : Rat := (4 * a * b * c : Nat)
    (num * num) / den
  else
    (a + b : Nat)

/-- **Theorem (`j73_tripod_symmetry_breaking_chain`):**
Exact evaluation and strict ordering of the Full-Fano apex ceiling `(81, 45, 39) ↦ 100489 / 780`,
the Punctured-Fano global tripod optimum `(90, 36, 36) ↦ 648 / 5`, and the `S_7` SDP ceiling `525 / 4`. -/
theorem j73_tripod_symmetry_breaking_chain :
    tripodOmega 81 45 39 = (100489 / 780 : Rat) ∧
    (100489 / 780 : Rat) < (648 / 5 : Rat) ∧
    tripodOmega 90 36 36 = (648 / 5 : Rat) ∧
    (648 / 5 : Rat) < (525 / 4 : Rat) := by
  dsimp [tripodOmega, sort3Desc]
  grind

/-- **Theorem (`j73_s7_proxy_below_fano_apex`):**
Every positive rational proxy `r` with `r^2 ≥ 18` (i.e. `r ≥ 3√2`) satisfies the cleared
polynomial inequality `1575 * (8 - r) < 46 * (100489 / 780)` and hence
`(1575 * (8 - r)) / 46 < 100489 / 780 < 648 / 5`. -/
theorem j73_s7_proxy_below_fano_apex (r : Rat) (hr0 : 0 < r) (hr2 : (18 : Rat) ≤ r * r) :
    1575 * (8 - r) < 46 * (100489 / 780 : Rat) ∧
    (1575 * (8 - r)) / 46 < (100489 / 780 : Rat) ∧
    (100489 / 780 : Rat) < (648 / 5 : Rat) := by
  -- Note that `r > 339 / 80` because `(339 / 80)^2 = 114921 / 6400 < 115200 / 6400 = 18 ≤ r^2`,
  -- and at `r = 339 / 80`, `(1575 * (8 - 339 / 80)) / 46 = 4729725 / 36800 < 100489 / 780`.
  have hr_gt : (339 / 80 : Rat) < r := by
    apply Classical.byContradiction
    intro hnot
    have hle : r ≤ 339 / 80 := by grind
    have hdiff : 0 ≤ (339 / 80 : Rat) - r := by grind
    have hsum : 0 < (339 / 80 : Rat) + r := by grind
    have hprod : 0 ≤ ((339 / 80 : Rat) - r) * ((339 / 80 : Rat) + r) :=
      Rat.mul_nonneg hdiff (by grind)
    grind
  grind

/-- **Theorem (`j73_s7_star_ptolemy_upper_bound`):**
Directly over `Rat` (with zero square roots): for any `S_7`-invariant Ptolemaic pseudometric
distances `d1, d2 ≥ 0` on `J(7,3)` satisfying 4-point Ptolemy `d1^2 ≤ 2 d2^2` on
`({0,1,6},{0,2,6},{0,3,4},{3,4,6})` and the 15-vertex star capacity bound `16 d1 + 12 d2 ≤ 15`,
the quadratic `P(F) = 46 F^2 - 25200 F + 2480625` satisfies
`P(128648715 / 1000000) > 0 > P(128648716 / 1000000)` and the edge objective `F = 210 d1` satisfies
`210 * d1 < 128648716 / 1000000 < 100489 / 780 < 648 / 5`. -/
theorem j73_s7_star_ptolemy_upper_bound
    (d1 d2 : Rat)
    (_hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hPtol : d1 * d1 ≤ 2 * (d2 * d2))
    (hStar : 16 * d1 + 12 * d2 ≤ 15) :
    0 < 46 * ((128648715 / 1000000 : Rat) * (128648715 / 1000000))
          - 25200 * (128648715 / 1000000 : Rat) + 2480625 ∧
    46 * ((128648716 / 1000000 : Rat) * (128648716 / 1000000))
          - 25200 * (128648716 / 1000000 : Rat) + 2480625 < 0 ∧
    210 * d1 < (128648716 / 1000000 : Rat) ∧
    (128648716 / 1000000 : Rat) < (100489 / 780 : Rat) ∧
    (100489 / 780 : Rat) < (648 / 5 : Rat) := by
  have h12d2_nonneg : 0 ≤ 12 * d2 := by grind
  have h12d2_ub : 12 * d2 ≤ 15 - 16 * d1 := by grind
  have hSq : (12 * d2) * (12 * d2) ≤ (15 - 16 * d1) * (15 - 16 * d1) := by
    have hdiff : 0 ≤ (15 - 16 * d1) - 12 * d2 := by grind
    have hsum : 0 ≤ (15 - 16 * d1) + 12 * d2 := by grind
    have hp := Rat.mul_nonneg hdiff hsum
    grind
  have hPoly : 0 ≤ (15 - 16 * d1) * (15 - 16 * d1) - 72 * (d1 * d1) := by grind
  let Fval : Rat := 210 * d1
  let A : Rat := 128648715 / 1000000
  let B : Rat := 128648716 / 1000000
  have hF_ub : Fval ≤ 1575 / 8 := by grind
  have hFPoly : 0 ≤ 46 * (Fval * Fval) - 25200 * Fval + 2480625 := by grind
  have hAPoly : 0 < 46 * (A * A) - 25200 * A + 2480625 := by
    dsimp [A]; grind
  have hBPoly : 46 * (B * B) - 25200 * B + 2480625 < 0 := by
    dsimp [B]; grind
  have hLtB : Fval < B := by
    apply Classical.byContradiction
    intro hnot
    have hge : Fval - B ≥ 0 := by grind
    have hsl : 46 * (Fval + B) - 25200 ≤ 0 := by
      dsimp [B] at *; grind
    have hprod : (Fval - B) * (25200 - 46 * (Fval + B)) ≥ 0 :=
      Rat.mul_nonneg hge (by grind)
    grind
  refine ⟨hAPoly, hBPoly, hLtB, by grind, by grind⟩

/-- **Theorem (`j73_fano_apex_15_slice_ceiling`):**
Across all 15 possible cardinality slices `|A| = k ∈ {0, ..., 14}` of a Full-Fano apex 3-colouring
(`π⁻¹(2) = F_1`, where `y = 3k`, `z = 84 - 3k`, and `x ≤ min(81, 42 + 3k)`),
`tripodOmega (min 81 (42 + 3k)) (3k) (84 - 3k) ≤ 100489 / 780`. -/
theorem j73_fano_apex_15_slice_ceiling (k : Fin 15) :
    tripodOmega (Nat.min 81 (42 + 3 * k.val)) (3 * k.val) (84 - 3 * k.val)
      ≤ (100489 / 780 : Rat) := by
  rcases k with ⟨kv, hkv⟩
  rcases (by omega :
    kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨
    kv = 5 ∨ kv = 6 ∨ kv = 7 ∨ kv = 8 ∨ kv = 9 ∨
    kv = 10 ∨ kv = 11 ∨ kv = 12 ∨ kv = 13 ∨ kv = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp [tripodOmega, sort3Desc, Nat.min]; try grind)

/-! ## 2. Explicit 35-Vertex `J(7,3)` 21-`K_5` Partition & Negative-Type Kernel Metric `d_0` -/

/-- The 35 3-element subsets of `{0, ..., 6}` in lexicographic order. -/
def j73TriplesArray : Array (Nat × Nat × Nat) := #[
  (0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6),
  (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,4),
  (0,3,5), (0,3,6), (0,4,5), (0,4,6), (0,5,6),
  (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,3,4),
  (1,3,5), (1,3,6), (1,4,5), (1,4,6), (1,5,6),
  (2,3,4), (2,3,5), (2,3,6), (2,4,5), (2,4,6),
  (2,5,6), (3,4,5), (3,4,6), (3,5,6), (4,5,6)
]

/-- Vertex `u : Fin 35` as an explicit 3-tuple `(a, b, c)`. -/
def j73Vert (u : Fin 35) : Nat × Nat × Nat :=
  j73TriplesArray.getD u.val (0, 0, 0)

/-- Intersection cardinality `|T_1 ∩ T_2| ∈ {0, 1, 2, 3}` of two sorted 3-subsets. -/
def tripleInter (t1 t2 : Nat × Nat × Nat) : Nat :=
  let (a1, b1, c1) := t1
  let (a2, b2, c2) := t2
  (if a1 == a2 || a1 == b2 || a1 == c2 then 1 else 0) +
  (if b1 == a2 || b1 == b2 || b1 == c2 then 1 else 0) +
  (if c1 == a2 || c1 == b2 || c1 == c2 then 1 else 0)

/-- Adjacency predicate on `J(7,3)`: two 3-subsets share an edge iff `|T_1 ∩ T_2| = 2`. -/
def isJ73Edge (u v : Fin 35) : Bool :=
  tripleInter (j73Vert u) (j73Vert v) == 2

/-- The 21 2-element subsets `{a, b} ⊂ {0, ..., 6}` indexing the 21 `K_5` pair-cliques. -/
def j73Pairs7Array : Array (Nat × Nat) := #[
  (0,1), (0,2), (0,3), (0,4), (0,5), (0,6),
  (1,2), (1,3), (1,4), (1,5), (1,6),
  (2,3), (2,4), (2,5), (2,6),
  (3,4), (3,5), (3,6),
  (4,5), (4,6),
  (5,6)
]

/-- Whether triple `(a, b, c)` contains both elements of pair `(p0, p1)`. -/
def tripleHasPair (t : Nat × Nat × Nat) (p : Nat × Nat) : Bool :=
  let (a, b, c) := t
  let (p0, p1) := p
  (a == p0 || b == p0 || c == p0) && (a == p1 || b == p1 || c == p1)

/-- Explicit 5-vertex `K_5` pair-cliques `K_{ab}` (`q : Fin 21`, `i : Fin 5`). -/
def j73PairCliquesArray : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4],     -- {0,1}
  #[0, 5, 6, 7, 8],     -- {0,2}
  #[1, 5, 9, 10, 11],   -- {0,3}
  #[2, 6, 9, 12, 13],   -- {0,4}
  #[3, 7, 10, 12, 14],  -- {0,5}
  #[4, 8, 11, 13, 14],  -- {0,6}
  #[0, 15, 16, 17, 18], -- {1,2}
  #[1, 15, 19, 20, 21], -- {1,3}
  #[2, 16, 19, 22, 23], -- {1,4}
  #[3, 17, 20, 22, 24], -- {1,5}
  #[4, 18, 21, 23, 24], -- {1,6}
  #[5, 15, 25, 26, 27], -- {2,3}
  #[6, 16, 25, 28, 29], -- {2,4}
  #[7, 17, 26, 28, 30], -- {2,5}
  #[8, 18, 27, 29, 30], -- {2,6}
  #[9, 19, 25, 31, 32], -- {3,4}
  #[10, 20, 26, 31, 33],-- {3,5}
  #[11, 21, 27, 32, 33],-- {3,6}
  #[12, 22, 28, 31, 34],-- {4,5}
  #[13, 23, 29, 32, 34],-- {4,6}
  #[14, 24, 30, 33, 34] -- {5,6}
]

/-- The `i`-th vertex (`i : Fin 5`) of the `q`-th `K_5` pair-clique (`q : Fin 21`). -/
def j73CliqueVert (q : Fin 21) (i : Fin 5) : Fin 35 :=
  let raw := (j73PairCliquesArray.getD q.val #[]).getD i.val 0
  if h : raw < 35 then ⟨raw, h⟩ else ⟨0, by omega⟩

/-- Decidable check that all 35 triples are valid, distinct, 12-regular (`210` edges),
and partitioned into the 21 edge-disjoint `K_5` pair-cliques. -/
def checkJ73PairCliquePartition : Bool :=
  let validTriples := (List.range 35).all fun i =>
    if h : i < 35 then
      let (a, b, c) := j73Vert ⟨i, h⟩
      decide (a < b ∧ b < c ∧ c < 7)
    else false
  let distinctTriples := (List.range 35).all fun i =>
    (List.range 35).all fun j =>
      if hi : i < 35 then
        if hj : j < 35 then
          if i < j then j73Vert ⟨i, hi⟩ != j73Vert ⟨j, hj⟩ else true
        else false
      else false
  let validCliques := (List.range 21).all fun q =>
    if hq : q < 21 then
      let p := j73Pairs7Array.getD q (0, 0)
      (List.range 5).all fun i =>
        if hi : i < 5 then
          let u := j73CliqueVert ⟨q, hq⟩ ⟨i, hi⟩
          tripleHasPair (j73Vert u) p &&
          ((List.range 5).all fun j =>
            if hj : j < 5 then
              if i < j then
                let v := j73CliqueVert ⟨q, hq⟩ ⟨j, hj⟩
                decide (u.val < v.val) && isJ73Edge u v
              else true
            else false)
        else false
    else false
  let exactEdgeCover := (List.range 35).all fun u =>
    (List.range 35).all fun v =>
      if hu : u < 35 then
        if hv : v < 35 then
          if u < v then
            let fu : Fin 35 := ⟨u, hu⟩
            let fv : Fin 35 := ⟨v, hv⟩
            let coverCnt := (List.range 21).foldl (fun acc q =>
              if hq : q < 21 then
                let inQ := (List.range 5).any (fun i =>
                  if hi : i < 5 then (j73CliqueVert ⟨q, hq⟩ ⟨i, hi⟩).val == u else false) &&
                  (List.range 5).any (fun j =>
                  if hj : j < 5 then (j73CliqueVert ⟨q, hq⟩ ⟨j, hj⟩).val == v else false)
                if inQ then acc + 1 else acc
              else acc) 0
            if isJ73Edge fu fv then coverCnt == 1 else coverCnt == 0
          else true
        else false
      else false
  let allDeg12 := (List.range 35).all fun u =>
    if hu : u < 35 then
      let deg := (List.range 35).foldl (fun acc v =>
        if hv : v < 35 then
          if u != v && isJ73Edge ⟨u, hu⟩ ⟨v, hv⟩ then acc + 1 else acc
        else acc) 0
      deg == 12
    else false
  let edgeCount210 :=
    ((List.range 35).foldl (fun acc u =>
      if hu : u < 35 then
        acc + (List.range 35).foldl (fun acc2 v =>
          if hv : v < 35 then
            if u < v && isJ73Edge ⟨u, hu⟩ ⟨v, hv⟩ then acc2 + 1 else acc2
          else acc2) 0
      else acc) 0) == 210
  validTriples && distinctTriples && validCliques && exactEdgeCover && allDeg12 && edgeCount210

/-- **Theorem (`j73_pair_cliques_partition_210_edges`):**
Kernel-verified proof (`decide`, zero `native_decide`) that the 35 explicit 3-subsets of `[7]`
form a 12-regular graph whose 210 edges are partitioned uniquely into the 21 `K_5` pair-cliques `K_{ab}`. -/
theorem j73_pair_cliques_partition_210_edges :
    checkJ73PairCliquePartition = true := by
  decide

/-- Sum of `d(u, v)` over the 10 edges of the `q`-th `K_5` pair-clique `K_5^{(q)}`. -/
def j73CliqueEdgeSum (q : Fin 21) (d : Fin 35 → Fin 35 → Rat) : Rat :=
  let v0 := j73CliqueVert q 0
  let v1 := j73CliqueVert q 1
  let v2 := j73CliqueVert q 2
  let v3 := j73CliqueVert q 3
  let v4 := j73CliqueVert q 4
  d v0 v1 + d v0 v2 + d v0 v3 + d v0 v4 +
  d v1 v2 + d v1 v3 + d v1 v4 +
  d v2 v3 + d v2 v4 +
  d v3 v4

/-- Uniform 5-clique copositive slack `cop(K_5^{(q)})(d) = 1 - (4 / 25) ∑_{e ∈ K_5^{(q)}} d(e)`. -/
def j73CliqueCop (q : Fin 21) (d : Fin 35 → Fin 35 → Rat) : Rat :=
  1 - (4 / 25 : Rat) * j73CliqueEdgeSum q d

/-- Total edge sum `F(d) = ∑_{q < 21} ∑_{e ∈ K_5^{(q)}} d(e)` across the 21 edge-disjoint `K_5` cliques. -/
def j73EdgeSum (d : Fin 35 → Fin 35 → Rat) : Rat :=
  sumFin 21 (fun q => j73CliqueEdgeSum q d)

theorem sumFin21_const_one : sumFin 21 (fun _ => (1 : Rat)) = 21 := by
  dsimp [sumFin]; grind

/-- **Theorem (`j73_degree1_k5_cop_identity`):**
For every distance assignment `d : Fin 35 → Fin 35 → Rat`,
`F(d) = 525 / 4 - (25 / 4) ∑_{q=0}^{20} cop(K_5^{(q)})(d)`. -/
theorem j73_degree1_k5_cop_identity (d : Fin 35 → Fin 35 → Rat) :
    j73EdgeSum d = (525 / 4 : Rat) - (25 / 4 : Rat) * sumFin 21 (fun q => j73CliqueCop q d) := by
  have hSub :
      sumFin 21 (fun q => j73CliqueCop q d)
      = sumFin 21 (fun _ => (1 : Rat)) - (4 / 25 : Rat) * sumFin 21 (fun q => j73CliqueEdgeSum q d) := by
    dsimp [j73CliqueCop]
    rw [sumFin_sub, sumFin_const_mul]
  rw [hSub, sumFin21_const_one]
  dsimp [j73EdgeSum]
  grind

/-! ### The Negative-Type Bose–Mesner Kernel Metric `d_0 = (5/8, 5/12, 5/8)` -/

/-- Integer numerator `24 * d_0(u, v) ∈ {0, 10, 15}` of the `-3`-eigenspace metric `d_0`:
- `|T_u ∩ T_v| = 3` (`u = v`): `0`
- `|T_u ∩ T_v| ∈ {2, 0}` (Johnson distance `1` or `3`): `15` (`15 / 24 = 5 / 8`)
- `|T_u ∩ T_v| = 1` (Johnson distance `2`): `10` (`10 / 24 = 5 / 12`). -/
def j73KernelNum24 (u v : Fin 35) : Nat :=
  match tripleInter (j73Vert u) (j73Vert v) with
  | 3 => 0
  | 2 => 15
  | 1 => 10
  | _ => 15

/-- The `-3`-eigenspace negative-type metric `d_0` on `Fin 35` over `Rat`. -/
def j73KernelMetric (u v : Fin 35) : Rat :=
  (j73KernelNum24 u v : Rat) / 24

/-- Kernel-verified check (`decide`, zero `native_decide`) over all `35 × 35 = 1,225` pairs that:
1. `j73KernelNum24 u v = 0 ↔ u = v`,
2. `j73KernelNum24 u v = j73KernelNum24 v u`,
3. Whenever `u ≠ v`, `10 ≤ j73KernelNum24 u v ∧ j73KernelNum24 u v ≤ 15`,
4. Every edge inside every `q : Fin 21` pair-clique has `j73KernelNum24 = 15`. -/
def checkJ73KernelPairsAndCliques : Bool :=
  let pairProps := (List.range 35).all fun u =>
    (List.range 35).all fun v =>
      if hu : u < 35 then
        if hv : v < 35 then
          let fu : Fin 35 := ⟨u, hu⟩
          let fv : Fin 35 := ⟨v, hv⟩
          let nuv := j73KernelNum24 fu fv
          let nvu := j73KernelNum24 fv fu
          (nuv == nvu) &&
          (if u == v then nuv == 0 else decide (10 ≤ nuv ∧ nuv ≤ 15))
        else false
      else false
  let cliqueProps := (List.range 21).all fun q =>
    if hq : q < 21 then
      (List.range 5).all fun i =>
        (List.range 5).all fun j =>
          if hi : i < 5 then
            if hj : j < 5 then
              if i < j then
                j73KernelNum24 (j73CliqueVert ⟨q, hq⟩ ⟨i, hi⟩) (j73CliqueVert ⟨q, hq⟩ ⟨j, hj⟩) == 15
              else true
            else false
          else false
    else false
  pairProps && cliqueProps

theorem j73_kernel_pairs_and_cliques_checked :
    checkJ73KernelPairsAndCliques = true := by
  decide

/-- Direct boolean check for a single pair `(u, v : Fin 35)`. -/
def j73PairSpecBool (u v : Fin 35) : Bool :=
  let nuv := j73KernelNum24 u v
  let nvu := j73KernelNum24 v u
  (nuv == nvu) && (if u.val == v.val then nuv == 0 else decide (10 ≤ nuv ∧ nuv ≤ 15))

/-- All `35 × 35` pairs satisfy `j73PairSpecBool`. -/
theorem j73_pair_spec_all (u v : Fin 35) : j73PairSpecBool u v = true := by
  revert u v
  decide

/-- Bounds on `j73KernelMetric u v`: `0` on the diagonal and in `[5/12, 5/8]` off the diagonal. -/
theorem j73_kernel_offdiag_bounds (u v : Fin 35) :
    j73KernelMetric u v = j73KernelMetric v u ∧
    (u = v → j73KernelMetric u v = 0) ∧
    (u ≠ v → (5 / 12 : Rat) ≤ j73KernelMetric u v ∧ j73KernelMetric u v ≤ (5 / 8 : Rat)) := by
  have hSpec := j73_pair_spec_all u v
  dsimp [j73PairSpecBool] at hSpec
  by_cases huv : u = v
  · subst huv
    have h0 : j73KernelNum24 u u = 0 := by
      revert u; decide
    refine ⟨rfl, fun _ => ?_, fun hne => False.elim (hne rfl)⟩
    dsimp [j73KernelMetric]
    rw [h0]; grind
  · have hval : u.val ≠ v.val := fun he => huv (Fin.ext he)
    rw [Bool.and_eq_true] at hSpec
    rcases hSpec with ⟨hEqB, hIf⟩
    have hSymNat : j73KernelNum24 u v = j73KernelNum24 v u := beq_iff_eq.mp hEqB
    have hBnd : 10 ≤ j73KernelNum24 u v ∧ j73KernelNum24 u v ≤ 15 := by
      have hbeq : (u.val == v.val) = false := beq_false_of_ne hval
      rw [hbeq] at hIf
      simpa using hIf
    refine ⟨?_, fun he => False.elim (huv he), ?_⟩
    · dsimp [j73KernelMetric]; rw [hSymNat]
    · intro _
      dsimp [j73KernelMetric]
      rcases hBnd with ⟨h10, h15⟩
      have h10r : (10 : Rat) ≤ (j73KernelNum24 u v : Rat) := by exact_mod_cast h10
      have h15r : (j73KernelNum24 u v : Rat) ≤ (15 : Rat) := by exact_mod_cast h15
      grind

/-- **Theorem (`j73_kernel_triangle_slack`):**
Every non-degenerate triangle `(u, v, w)` (`u ≠ v`, `u ≠ w`, `v ≠ w`) on `d_0` has strict
triangle slack `d_0(u, w) + d_0(v, w) - d_0(u, v) ≥ 5 / 24`, and `d_0` is a valid pseudometric
on `Fin 35`. -/
theorem j73_kernel_triangle_slack :
    (∀ u v w : Fin 35, u ≠ v → u ≠ w → v ≠ w →
      (5 / 24 : Rat) ≤ j73KernelMetric u w + j73KernelMetric v w - j73KernelMetric u v) ∧
    IsPseudometric 35 j73KernelMetric := by
  refine ⟨?_, ?_⟩
  · intro u v w huv huw hvw
    have buw := (j73_kernel_offdiag_bounds u w).2.2 huw
    have bvw := (j73_kernel_offdiag_bounds v w).2.2 hvw
    have buv := (j73_kernel_offdiag_bounds u v).2.2 huv
    grind
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (j73_kernel_offdiag_bounds i i).2.1 rfl
    · intro i j
      by_cases hij : i = j
      · have h0 := (j73_kernel_offdiag_bounds i j).2.1 hij
        grind
      · have hb := (j73_kernel_offdiag_bounds i j).2.2 hij
        grind
    · intro i j
      exact (j73_kernel_offdiag_bounds i j).1
    · intro i j m
      by_cases him : i = m
      · have h0 := (j73_kernel_offdiag_bounds i m).2.1 him
        by_cases hij : i = j
        · subst hij; subst him
          have h00 := (j73_kernel_offdiag_bounds i i).2.1 rfl
          grind
        · have h1 := (j73_kernel_offdiag_bounds i j).2.2 hij
          by_cases hjm : j = m
          · have h2 := (j73_kernel_offdiag_bounds j m).2.1 hjm
            grind
          · have h2 := (j73_kernel_offdiag_bounds j m).2.2 hjm
            grind
      · by_cases hij : i = j
        · subst hij
          have h0 := (j73_kernel_offdiag_bounds i i).2.1 rfl
          grind
        · by_cases hjm : j = m
          · subst hjm
            have h0 := (j73_kernel_offdiag_bounds j j).2.1 rfl
            grind
          · have b1 := (j73_kernel_offdiag_bounds i j).2.2 hij
            have b2 := (j73_kernel_offdiag_bounds j m).2.2 hjm
            have b3 := (j73_kernel_offdiag_bounds i m).2.2 him
            grind

/-- Each of the 21 `K_5` pair-cliques has sum `10 * (15 / 24) = 25 / 4` and zero copositive slack on `d_0`. -/
theorem j73_kernel_all_k5_cop_zero (q : Fin 21) :
    j73CliqueCop q j73KernelMetric = 0 := by
  have h15 :
      j73KernelNum24 (j73CliqueVert q 0) (j73CliqueVert q 1) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 0) (j73CliqueVert q 2) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 0) (j73CliqueVert q 3) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 0) (j73CliqueVert q 4) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 1) (j73CliqueVert q 2) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 1) (j73CliqueVert q 3) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 1) (j73CliqueVert q 4) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 2) (j73CliqueVert q 3) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 2) (j73CliqueVert q 4) = 15 ∧
      j73KernelNum24 (j73CliqueVert q 3) (j73CliqueVert q 4) = 15 := by
    revert q
    decide
  rcases h15 with ⟨e01, e02, e03, e04, e12, e13, e14, e23, e24, e34⟩
  dsimp [j73CliqueCop, j73CliqueEdgeSum, j73KernelMetric]
  rw [e01, e02, e03, e04, e12, e13, e14, e23, e24, e34]
  grind

/-- **Theorem (`j73_kernel_metric_properties`):**
On the negative-type Bose–Mesner kernel metric `d_0 = (5/8, 5/12, 5/8)`:
1. `F(d_0) = 525 / 4`,
2. `cop(K_5^{(q)})(d_0) = 0` for all `21` pair-cliques `q : Fin 21`,
3. Triangle slack equals `5 / 24` sharply on `((0,1,2), (0,1,3), (0,4,5))` (indices `0, 1, 12`),
4. The 4-tuple `((0,1,2), (0,1,3), (0,4,5), (0,4,6))` (indices `0, 1, 12, 13`) has exact
   4-point Ptolemy defect `-25 / 576`. -/
theorem j73_kernel_metric_properties :
    j73EdgeSum j73KernelMetric = (525 / 4 : Rat) ∧
    (∀ q : Fin 21, j73CliqueCop q j73KernelMetric = 0) ∧
    (let u0 : Fin 35 := 0
     let u1 : Fin 35 := 1
     let u12 : Fin 35 := 12
     let u13 : Fin 35 := 13
     j73Vert u0 = (0, 1, 2) ∧
     j73Vert u1 = (0, 1, 3) ∧
     j73Vert u12 = (0, 4, 5) ∧
     j73Vert u13 = (0, 4, 6) ∧
     j73KernelMetric u0 u12 + j73KernelMetric u1 u12 - j73KernelMetric u0 u1 = (5 / 24 : Rat) ∧
     j73KernelMetric u0 u12 * j73KernelMetric u1 u13
       + j73KernelMetric u0 u13 * j73KernelMetric u1 u12
       - j73KernelMetric u0 u1 * j73KernelMetric u12 u13 = (-25 / 576 : Rat)) := by
  have hId := j73_degree1_k5_cop_identity j73KernelMetric
  have hZeroSum : sumFin 21 (fun q => j73CliqueCop q j73KernelMetric) = 0 := by
    have hfn : (fun q => j73CliqueCop q j73KernelMetric) = (fun _ => (0 : Rat)) := by
      funext q
      exact j73_kernel_all_k5_cop_zero q
    rw [hfn]
    dsimp [sumFin]; grind
  refine ⟨by grind, j73_kernel_all_k5_cop_zero, ?_⟩
  dsimp only
  have hv :
      j73Vert (0 : Fin 35) = (0, 1, 2) ∧
      j73Vert (1 : Fin 35) = (0, 1, 3) ∧
      j73Vert (12 : Fin 35) = (0, 4, 5) ∧
      j73Vert (13 : Fin 35) = (0, 4, 6) ∧
      j73KernelNum24 (0 : Fin 35) (1 : Fin 35) = 15 ∧
      j73KernelNum24 (12 : Fin 35) (13 : Fin 35) = 15 ∧
      j73KernelNum24 (0 : Fin 35) (12 : Fin 35) = 10 ∧
      j73KernelNum24 (1 : Fin 35) (13 : Fin 35) = 10 ∧
      j73KernelNum24 (0 : Fin 35) (13 : Fin 35) = 10 ∧
      j73KernelNum24 (1 : Fin 35) (12 : Fin 35) = 10 := by
    decide
  rcases hv with ⟨h0, h1, h12, h13, n01, n23, n02, n13, n03, n12⟩
  refine ⟨h0, h1, h12, h13, ?_, ?_⟩
  · dsimp [j73KernelMetric]; rw [n02, n12, n01]; grind
  · dsimp [j73KernelMetric]; rw [n02, n13, n03, n12, n01, n23]; grind

end PtolemaicFanoObstructions
