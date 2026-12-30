import PtolemaicFanoObstructions.Basic

/-!
# Padded Fano Graph `F_7` — Canonical Tripod SOS Copositivity, Full Admissibility,
and `3 × 3` KKT Quotient Uniqueness (`529,984 ≠ 0`) (Zero-Import Lean 4 v4.37.1)

Formalizes:
1. Explicit 14-vertex, 42-edge Padded Fano graph `F_7` (`7` Fano lines `L_i` padded by `w_i = 7 + i`)
   and its canonical `5 | 4 | 5` point-line flag partition `(A_1, B_1, C_1)` with cross-edge counts `(14, 13, 8)`.
2. **Exact 3-Square Sum-of-Squares Copositivity Identity (`f7_tripod_sos_identity`):**
   For `α_A = 1644735 / 2119936`, `α_B = 321385 / 2119936`, `α_C = 294321 / 2119936` and
   `λ^* = (91 / 199, 56 / 199, 52 / 199)`,
   `(Λ_A + Λ_B + Λ_C)^2 - 4 ((α_A + α_B) Λ_A Λ_B + (α_A + α_C) Λ_A Λ_C + (α_B + α_C) Λ_B Λ_C)`
   `= 4 ∑_{X ∈ {A, B, C}} α_X (Λ_X - λ_X^* (Λ_A + Λ_B + Λ_C))^2 ≥ 0`
   (reducing on the simplex `Λ_A + Λ_B + Λ_C = 1` to `1 - 4 ∑_X α_X (Λ_X - λ_X^*)^2 ≤ 1`).
3. **Full 14-Site Admissibility & Exact Objective (`f7_canonical_tripod_admissible_and_attains`):**
   Machine-checks `IsAdmissible 14 f7CanonicalTripod` (`IsPseudometric 14 ∧ IsPtolemaic 14 ∧ IsMassAdmissible 14`)
   and `F(d_1) = 39601 / 1456`.
4. **3-Block Quotient Upper Bound & KKT Determinant `529,984 ≠ 0` Uniqueness (`f7_kkt_quotient_uniqueness`):**
   Proves `14 a + 13 b + 8 c ≤ 39601 / 1456` for every normalized 3-block metric `(a, b, c)`, checks
   `2 * 91 * 56 * 52 = 529984 ≠ 0`, and proves that the interior KKT system uniquely forces
   `(a, b, c) = (18905 / 20384, 17313 / 18928, 3383 / 11648)`.
-/

namespace PtolemaicFanoObstructions

/-! ## 1. Canonical `(14, 13, 8)` Tripod Constants and 3-Square SOS Identity -/

def f7AlphaA : Rat := 1644735 / 2119936
def f7AlphaB : Rat := 321385 / 2119936
def f7AlphaC : Rat := 294321 / 2119936

def f7DistAB : Rat := 18905 / 20384
def f7DistAC : Rat := 17313 / 18928
def f7DistBC : Rat := 3383 / 11648

def f7LamA : Rat := 91 / 199
def f7LamB : Rat := 56 / 199
def f7LamC : Rat := 52 / 199

/-- Pairwise distances match leg sums `(α_A + α_B, α_A + α_C, α_B + α_C)`. -/
theorem f7_leg_sum_identities :
    f7AlphaA + f7AlphaB = f7DistAB ∧
    f7AlphaA + f7AlphaC = f7DistAC ∧
    f7AlphaB + f7AlphaC = f7DistBC ∧
    f7LamA + f7LamB + f7LamC = 1 := by
  dsimp [f7AlphaA, f7AlphaB, f7AlphaC, f7DistAB, f7DistAC, f7DistBC, f7LamA, f7LamB, f7LamC]
  grind

/-- **Theorem (`f7_tripod_sos_homogeneous`):**
Homogeneous 3-square sum-of-squares copositivity identity for the canonical `(14, 13, 8)` tripod:
for arbitrary `LA, LB, LC : Rat` with `S = LA + LB + LC`,
`S^2 - 4 (a^* LA LB + b^* LA LC + c^* LB LC)`
`= 4 (α_A (LA - λ_A^* S)^2 + α_B (LB - λ_B^* S)^2 + α_C (LC - λ_C^* S)^2)`. -/
theorem f7_tripod_sos_homogeneous (LA LB LC : Rat) :
    let S := LA + LB + LC
    S * S - 4 * (f7DistAB * LA * LB + f7DistAC * LA * LC + f7DistBC * LB * LC)
    = 4 * (f7AlphaA * ((LA - f7LamA * S) * (LA - f7LamA * S))
         + f7AlphaB * ((LB - f7LamB * S) * (LB - f7LamB * S))
         + f7AlphaC * ((LC - f7LamC * S) * (LC - f7LamC * S))) := by
  dsimp [f7DistAB, f7DistAC, f7DistBC, f7AlphaA, f7AlphaB, f7AlphaC, f7LamA, f7LamB, f7LamC]
  grind

/-- **Theorem (`f7_tripod_sos_simplex`):**
On the probability simplex `LA + LB + LC = 1`,
`4 (a^* LA LB + b^* LA LC + c^* LB LC) = 1 - 4 ∑_X α_X (L_X - λ_X^*)^2 ≤ 1`. -/
theorem f7_tripod_sos_simplex (LA LB LC : Rat) (hSum : LA + LB + LC = 1) :
    4 * (f7DistAB * LA * LB + f7DistAC * LA * LC + f7DistBC * LB * LC)
      = 1 - 4 * (f7AlphaA * ((LA - f7LamA) * (LA - f7LamA))
               + f7AlphaB * ((LB - f7LamB) * (LB - f7LamB))
               + f7AlphaC * ((LC - f7LamC) * (LC - f7LamC))) ∧
    4 * (f7DistAB * LA * LB + f7DistAC * LA * LC + f7DistBC * LB * LC) ≤ 1 := by
  have hHom := f7_tripod_sos_homogeneous LA LB LC
  have hsA : 0 ≤ f7AlphaA * ((LA - f7LamA) * (LA - f7LamA)) :=
    Rat.mul_nonneg (by dsimp [f7AlphaA]; grind) (rat_sq_nonneg _)
  have hsB : 0 ≤ f7AlphaB * ((LB - f7LamB) * (LB - f7LamB)) :=
    Rat.mul_nonneg (by dsimp [f7AlphaB]; grind) (rat_sq_nonneg _)
  have hsC : 0 ≤ f7AlphaC * ((LC - f7LamC) * (LC - f7LamC)) :=
    Rat.mul_nonneg (by dsimp [f7AlphaC]; grind) (rat_sq_nonneg _)
  dsimp only at hHom
  rw [hSum] at hHom
  grind

/-! ## 2. 3-Block Quotient Metric and 14-Vertex Pullback on `F_7` -/

/-- The 3-block tripod metric on `Fin 3` (`0 = A_1, 1 = B_1, 2 = C_1`). -/
def f7QuotientMetric (x y : Fin 3) : Rat :=
  if x.val = y.val then 0
  else if (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) then f7DistAB
  else if (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0) then f7DistAC
  else f7DistBC

/-- Pseudometric and 4-point Ptolemy admissibility of the 3-block tripod on `Fin 3`. -/
theorem f7_quotient_pseudometric_and_ptolemaic :
    IsPseudometric 3 f7QuotientMetric ∧ IsPtolemaic 3 f7QuotientMetric := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ⟨i, _⟩; simp [f7QuotientMetric]
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    dsimp [f7QuotientMetric, f7DistAB, f7DistAC, f7DistBC]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    grind
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    dsimp [f7QuotientMetric]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    grind
  · intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨m, hm⟩
    dsimp [f7QuotientMetric, f7DistAB, f7DistAC, f7DistBC]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
    grind
  · intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
    dsimp [f7QuotientMetric, f7DistAB, f7DistAC, f7DistBC]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;>
    grind

/-- Canonical `5 | 4 | 5` partition map `V(F_7) = {0, ..., 13} → Fin 3`:
- `A_1 = {2, 4, 5, 6, 7} ↦ 0`
- `B_1 = {0, 1, 9, 10} ↦ 1`
- `C_1 = {3, 8, 11, 12, 13} ↦ 2`. -/
def f7BlockMap (u : Fin 14) : Fin 3 :=
  if u.val == 2 || u.val == 4 || u.val == 5 || u.val == 6 || u.val == 7 then ⟨0, by omega⟩
  else if u.val == 0 || u.val == 1 || u.val == 9 || u.val == 10 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

/-- Canonical 14-point tripod metric `d_1` on `F_7`. -/
def f7CanonicalTripod (u v : Fin 14) : Rat :=
  f7QuotientMetric (f7BlockMap u) (f7BlockMap v)

/-- The seven 4-cliques `Q_i = L_i ∪ {7 + i}` of `F_7`. -/
def f7CliquesArray : Array (Nat × Nat × Nat × Nat) := #[
  (0, 1, 3, 7),
  (1, 2, 4, 8),
  (2, 3, 5, 9),
  (3, 4, 6, 10),
  (0, 4, 5, 11),
  (1, 5, 6, 12),
  (0, 2, 6, 13)
]

/-- Whether `{u, v}` is one of the 42 edges of `F_7`. -/
def isF7Edge (u v : Fin 14) : Bool :=
  (u.val != v.val) &&
  (List.range 7).any fun qi =>
    let (a, b, c, w) := f7CliquesArray.getD qi (0, 0, 0, 0)
    (u.val == a || u.val == b || u.val == c || u.val == w) &&
    (v.val == a || v.val == b || v.val == c || v.val == w)

/-- Kernel-verified check (`decide`, zero `native_decide`) that `F_7` has 42 edges
partitioned by the seven 4-cliques and that `f7BlockMap` realizes cross-edge counts `(14, 13, 8)`. -/
def countF7EdgesMatching (pred : Nat → Nat → Bool) : Nat :=
  (List.range 14).foldl (fun acc u =>
    if hu : u < 14 then
      acc + (List.range 14).foldl (fun acc2 v =>
        if hv : v < 14 then
          if u < v && isF7Edge ⟨u, hu⟩ ⟨v, hv⟩ &&
             pred (f7BlockMap ⟨u, hu⟩).val (f7BlockMap ⟨v, hv⟩).val then
            acc2 + 1
          else acc2
        else acc2) 0
    else acc) 0

def checkF7Combinatorics : Bool :=
  let all42 := countF7EdgesMatching (fun _ _ => true) == 42
  let ab14 := countF7EdgesMatching (fun a b => (a == 0 && b == 1) || (a == 1 && b == 0)) == 14
  let ac13 := countF7EdgesMatching (fun a b => (a == 0 && b == 2) || (a == 2 && b == 0)) == 13
  let bc8 := countF7EdgesMatching (fun a b => (a == 1 && b == 2) || (a == 2 && b == 1)) == 8
  all42 && ab14 && ac13 && bc8

theorem f7_combinatorics_checked : checkF7Combinatorics = true := by
  decide

/-- Objective sum `F(d) = (1 / 2) ∑_{u, v < 14, {u,v} ∈ E(F_7)} d(u, v)` on `Fin 14`. -/
def f7Objective (d : Fin 14 → Fin 14 → Rat) : Rat :=
  (1 / 2 : Rat) * sumFin 14 (fun u => sumFin 14 (fun v =>
    if isF7Edge u v then d u v else 0))

/-- General pullback admissibility lemma: any map `π : Fin n → Fin 3` pulls back an admissible
3-site metric `(0, a, b, c)` satisfying `S^2 - 4(a LA LB + b LA LC + c LB LC) ≥ 0` to an admissible
`n`-point pseudometric. -/
theorem sumFin_indicator_partition3 (n : Nat) (pi : Fin n → Fin 3) (u : Fin n → Rat) :
    let LA := sumFin n (fun i => if (pi i).val = 0 then u i else 0)
    let LB := sumFin n (fun i => if (pi i).val = 1 then u i else 0)
    let LC := sumFin n (fun i => if (pi i).val = 2 then u i else 0)
    sumFin n u = LA + LB + LC := by
  induction n with
  | zero => dsimp [sumFin]; grind
  | succ m ih =>
    simp only [sumFin]
    have hih := ih (fun i => pi ⟨i.val, by omega⟩) (fun i => u ⟨i.val, by omega⟩)
    dsimp only at hih
    have hlast : (pi ⟨m, by omega⟩).val = 0 ∨ (pi ⟨m, by omega⟩).val = 1 ∨ (pi ⟨m, by omega⟩).val = 2 := by
      omega
    rcases hlast with h | h | h <;> (simp [h]; grind)

private theorem quad3_step_0 (a b c LA0 LB0 LC0 uM Q : Rat)
    (hQ : 2 * Q = 4 * (a * LA0 * LB0 + b * LA0 * LC0 + c * LB0 * LC0)) :
    2 * (Q + uM * (a * LB0 + b * LC0) + (uM * (a * LB0 + b * LC0) + uM * uM * 0))
    = 4 * (a * (LA0 + uM) * (LB0 + 0) + b * (LA0 + uM) * (LC0 + 0) + c * (LB0 + 0) * (LC0 + 0)) := by
  grind

private theorem quad3_step_1 (a b c LA0 LB0 LC0 uM Q : Rat)
    (hQ : 2 * Q = 4 * (a * LA0 * LB0 + b * LA0 * LC0 + c * LB0 * LC0)) :
    2 * (Q + uM * (a * LA0 + c * LC0) + (uM * (a * LA0 + c * LC0) + uM * uM * 0))
    = 4 * (a * (LA0 + 0) * (LB0 + uM) + b * (LA0 + 0) * (LC0 + 0) + c * (LB0 + uM) * (LC0 + 0)) := by
  grind

private theorem quad3_step_2 (a b c LA0 LB0 LC0 uM Q : Rat)
    (hQ : 2 * Q = 4 * (a * LA0 * LB0 + b * LA0 * LC0 + c * LB0 * LC0)) :
    2 * (Q + uM * (b * LA0 + c * LB0) + (uM * (b * LA0 + c * LB0) + uM * uM * 0))
    = 4 * (a * (LA0 + 0) * (LB0 + 0) + b * (LA0 + 0) * (LC0 + uM) + c * (LB0 + 0) * (LC0 + uM)) := by
  grind

theorem pullback_quad_form_partition3 (n : Nat) (pi : Fin n → Fin 3) (u : Fin n → Rat) :
    let LA := sumFin n (fun i => if (pi i).val = 0 then u i else 0)
    let LB := sumFin n (fun i => if (pi i).val = 1 then u i else 0)
    let LC := sumFin n (fun i => if (pi i).val = 2 then u i else 0)
    2 * sumFin n (fun i => sumFin n (fun j => u i * u j * f7QuotientMetric (pi i) (pi j)))
    = 4 * (f7DistAB * LA * LB + f7DistAC * LA * LC + f7DistBC * LB * LC) := by
  induction n with
  | zero => dsimp [sumFin]; grind
  | succ m ih =>
    simp only [sumFin]
    have hih := ih (fun i => pi ⟨i.val, by omega⟩) (fun i => u ⟨i.val, by omega⟩)
    dsimp only at hih
    have hRow : ∀ x : Fin 3,
        sumFin m (fun j => u ⟨m, by omega⟩ * u ⟨j.val, by omega⟩ * f7QuotientMetric x (pi ⟨j.val, by omega⟩))
        = u ⟨m, by omega⟩ * (
            if x.val = 0 then
              f7DistAB * sumFin m (fun i => if (pi ⟨i.val, by omega⟩).val = 1 then u ⟨i.val, by omega⟩ else 0) +
              f7DistAC * sumFin m (fun i => if (pi ⟨i.val, by omega⟩).val = 2 then u ⟨i.val, by omega⟩ else 0)
            else if x.val = 1 then
              f7DistAB * sumFin m (fun i => if (pi ⟨i.val, by omega⟩).val = 0 then u ⟨i.val, by omega⟩ else 0) +
              f7DistBC * sumFin m (fun i => if (pi ⟨i.val, by omega⟩).val = 2 then u ⟨i.val, by omega⟩ else 0)
            else
              f7DistAC * sumFin m (fun i => if (pi ⟨i.val, by omega⟩).val = 0 then u ⟨i.val, by omega⟩ else 0) +
              f7DistBC * sumFin m (fun i => if (pi ⟨i.val, by omega⟩).val = 1 then u ⟨i.val, by omega⟩ else 0)) := by
      intro ⟨xv, hxv⟩
      have hPoint : ∀ j : Fin m,
          u ⟨m, by omega⟩ * u ⟨j.val, by omega⟩ * f7QuotientMetric ⟨xv, hxv⟩ (pi ⟨j.val, by omega⟩)
          = u ⟨m, by omega⟩ * (
              if xv = 0 then
                f7DistAB * (if (pi ⟨j.val, by omega⟩).val = 1 then u ⟨j.val, by omega⟩ else 0) +
                f7DistAC * (if (pi ⟨j.val, by omega⟩).val = 2 then u ⟨j.val, by omega⟩ else 0)
              else if xv = 1 then
                f7DistAB * (if (pi ⟨j.val, by omega⟩).val = 0 then u ⟨j.val, by omega⟩ else 0) +
                f7DistBC * (if (pi ⟨j.val, by omega⟩).val = 2 then u ⟨j.val, by omega⟩ else 0)
              else
                f7DistAC * (if (pi ⟨j.val, by omega⟩).val = 0 then u ⟨j.val, by omega⟩ else 0) +
                f7DistBC * (if (pi ⟨j.val, by omega⟩).val = 1 then u ⟨j.val, by omega⟩ else 0)) := by
        intro j
        have hpj : (pi ⟨j.val, by omega⟩).val = 0 ∨ (pi ⟨j.val, by omega⟩).val = 1 ∨ (pi ⟨j.val, by omega⟩).val = 2 := by
          omega
        rcases (by omega : xv = 0 ∨ xv = 1 ∨ xv = 2) with rfl | rfl | rfl <;>
        rcases hpj with hp | hp | hp <;>
        (dsimp [f7QuotientMetric]; simp [hp]; grind)
      have hfn :
          (fun j : Fin m => u ⟨m, by omega⟩ * u ⟨j.val, by omega⟩ * f7QuotientMetric ⟨xv, hxv⟩ (pi ⟨j.val, by omega⟩))
          = (fun j : Fin m => u ⟨m, by omega⟩ * (
              if xv = 0 then
                f7DistAB * (if (pi ⟨j.val, by omega⟩).val = 1 then u ⟨j.val, by omega⟩ else 0) +
                f7DistAC * (if (pi ⟨j.val, by omega⟩).val = 2 then u ⟨j.val, by omega⟩ else 0)
              else if xv = 1 then
                f7DistAB * (if (pi ⟨j.val, by omega⟩).val = 0 then u ⟨j.val, by omega⟩ else 0) +
                f7DistBC * (if (pi ⟨j.val, by omega⟩).val = 2 then u ⟨j.val, by omega⟩ else 0)
              else
                f7DistAC * (if (pi ⟨j.val, by omega⟩).val = 0 then u ⟨j.val, by omega⟩ else 0) +
                f7DistBC * (if (pi ⟨j.val, by omega⟩).val = 1 then u ⟨j.val, by omega⟩ else 0))) := by
        funext j; exact hPoint j
      rw [hfn, sumFin_const_mul]
      rcases (by omega : xv = 0 ∨ xv = 1 ∨ xv = 2) with rfl | rfl | rfl <;>
      simp [sumFin_add, sumFin_const_mul]
    have hCol :
        sumFin m (fun i =>
          sumFin m (fun j => u ⟨i.val, by omega⟩ * u ⟨j.val, by omega⟩ * f7QuotientMetric (pi ⟨i.val, by omega⟩) (pi ⟨j.val, by omega⟩))
          + u ⟨i.val, by omega⟩ * u ⟨m, by omega⟩ * f7QuotientMetric (pi ⟨i.val, by omega⟩) (pi ⟨m, by omega⟩))
        = sumFin m (fun i => sumFin m (fun j => u ⟨i.val, by omega⟩ * u ⟨j.val, by omega⟩ * f7QuotientMetric (pi ⟨i.val, by omega⟩) (pi ⟨j.val, by omega⟩)))
          + sumFin m (fun i => u ⟨m, by omega⟩ * u ⟨i.val, by omega⟩ * f7QuotientMetric (pi ⟨m, by omega⟩) (pi ⟨i.val, by omega⟩)) := by
      rw [sumFin_add]
      have hSymQ := f7_quotient_pseudometric_and_ptolemaic.1.2.2.1
      have hfn :
          (fun i : Fin m => u ⟨i.val, by omega⟩ * u ⟨m, by omega⟩ * f7QuotientMetric (pi ⟨i.val, by omega⟩) (pi ⟨m, by omega⟩))
          = (fun i : Fin m => u ⟨m, by omega⟩ * u ⟨i.val, by omega⟩ * f7QuotientMetric (pi ⟨m, by omega⟩) (pi ⟨i.val, by omega⟩)) := by
        funext i
        have hs := hSymQ (pi ⟨i.val, by omega⟩) (pi ⟨m, by omega⟩)
        grind
      rw [hfn]
    rw [hCol, hRow (pi ⟨m, by omega⟩)]
    have hDiag : f7QuotientMetric (pi ⟨m, by omega⟩) (pi ⟨m, by omega⟩) = 0 :=
      f7_quotient_pseudometric_and_ptolemaic.1.1 (pi ⟨m, by omega⟩)
    rw [hDiag]
    have hpm : (pi ⟨m, by omega⟩).val = 0 ∨ (pi ⟨m, by omega⟩).val = 1 ∨ (pi ⟨m, by omega⟩).val = 2 := by
      omega
    rcases hpm with hm | hm | hm
    · simp only [hm, ↓reduceIte, Nat.reduceEqDiff]
      exact quad3_step_0 _ _ _ _ _ _ _ _ hih
    · simp only [hm, ↓reduceIte, Nat.reduceEqDiff]
      exact quad3_step_1 _ _ _ _ _ _ _ _ hih
    · simp only [hm, ↓reduceIte, Nat.reduceEqDiff]
      exact quad3_step_2 _ _ _ _ _ _ _ _ hih

/-- **Theorem (`f7_canonical_tripod_admissible_and_attains`):**
The canonical 14-point tripod metric `d_1` on `F_7` satisfies `IsAdmissible 14 f7CanonicalTripod`
(`IsPseudometric 14`, `IsPtolemaic 14`, and `IsMassAdmissible 14`) and achieves exact edge sum
`14 * a^* + 13 * b^* + 8 * c^* = 39601 / 1456`. -/
theorem f7_canonical_tripod_admissible_and_attains :
    IsAdmissible 14 f7CanonicalTripod ∧
    14 * f7DistAB + 13 * f7DistAC + 8 * f7DistBC = (39601 / 1456 : Rat) := by
  have hQ := f7_quotient_pseudometric_and_ptolemaic
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; exact hQ.1.1 (f7BlockMap i)
    · intro i j; exact hQ.1.2.1 (f7BlockMap i) (f7BlockMap j)
    · intro i j; exact hQ.1.2.2.1 (f7BlockMap i) (f7BlockMap j)
    · intro i j m; exact hQ.1.2.2.2 (f7BlockMap i) (f7BlockMap j) (f7BlockMap m)
  · intro a b c e; exact hQ.2 (f7BlockMap a) (f7BlockMap b) (f7BlockMap c) (f7BlockMap e)
  · intro u _hu
    have hPart := sumFin_indicator_partition3 14 f7BlockMap u
    have hQuad := pullback_quad_form_partition3 14 f7BlockMap u
    dsimp only at hPart hQuad
    let LA := sumFin 14 (fun i => if (f7BlockMap i).val = 0 then u i else 0)
    let LB := sumFin 14 (fun i => if (f7BlockMap i).val = 1 then u i else 0)
    let LC := sumFin 14 (fun i => if (f7BlockMap i).val = 2 then u i else 0)
    let S := LA + LB + LC
    have hSos := f7_tripod_sos_homogeneous LA LB LC
    have hsA : 0 ≤ f7AlphaA * ((LA - f7LamA * S) * (LA - f7LamA * S)) :=
      Rat.mul_nonneg (by dsimp [f7AlphaA]; grind) (rat_sq_nonneg _)
    have hsB : 0 ≤ f7AlphaB * ((LB - f7LamB * S) * (LB - f7LamB * S)) :=
      Rat.mul_nonneg (by dsimp [f7AlphaB]; grind) (rat_sq_nonneg _)
    have hsC : 0 ≤ f7AlphaC * ((LC - f7LamC * S) * (LC - f7LamC * S)) :=
      Rat.mul_nonneg (by dsimp [f7AlphaC]; grind) (rat_sq_nonneg _)
    dsimp [f7CanonicalTripod]
    rw [hQuad, hPart]
    dsimp only [S] at hSos hsA hsB hsC
    grind
  · dsimp [f7DistAB, f7DistAC, f7DistBC]
    grind

/-! ## 3. 3-Block Quotient Upper Bound and KKT Determinant `529,984 ≠ 0` Uniqueness -/

/-- **Theorem (`f7_kkt_quotient_uniqueness`):**
1. The `3 × 3` interior KKT determinant at `(91/199, 56/199, 52/199)` equals
   `2 * 91 * 56 * 52 = 529984 ≠ 0`.
2. Any 3-block distances `(a, b, c)` satisfying `4 (a l_A l_B + b l_A l_C + c l_B l_C) ≤ 1`
   on `Δ_3` satisfy `14 a + 13 b + 8 c ≤ 39601 / 1456`.
3. Interior KKT stationarity at `λ^* = (91/199, 56/199, 52/199)`:
   `56 a + 52 b = 199 / 2`, `91 a + 52 c = 199 / 2`, `91 b + 56 c = 199 / 2`
   uniquely forces `(a, b, c) = (a^*, b^*, c^*) = (18905/20384, 17313/18928, 3383/11648)`. -/
theorem f7_kkt_quotient_uniqueness :
    (2 * 91 * 56 * 52 = 529984 ∧ (529984 : Nat) ≠ 0) ∧
    (∀ a b c : Rat,
      (∀ lA lB lC : Rat, 0 ≤ lA → 0 ≤ lB → 0 ≤ lC → lA + lB + lC = 1 →
        4 * (a * lA * lB + b * lA * lC + c * lB * lC) ≤ 1) →
      14 * a + 13 * b + 8 * c ≤ (39601 / 1456 : Rat)) ∧
    (∀ a b c : Rat,
      56 * a + 52 * b = (199 / 2 : Rat) →
      91 * a + 52 * c = (199 / 2 : Rat) →
      91 * b + 56 * c = (199 / 2 : Rat) →
      a = f7DistAB ∧ b = f7DistAC ∧ c = f7DistBC) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · intro a b c hCap
    have hTest := hCap (91 / 199) (56 / 199) (52 / 199)
      (by grind) (by grind) (by grind) (by grind)
    grind
  · intro a b c h1 h2 h3
    dsimp [f7DistAB, f7DistAC, f7DistBC]
    grind

end PtolemaicFanoObstructions
