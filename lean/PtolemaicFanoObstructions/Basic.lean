/-!
# Ptolemaic & Copositive Foundations and Cross-Block Ptolemy Margin Transport
(Zero-Import Lean 4 v4.37.1 over `Init`)

Formalizes:
1. Exact rational pseudometric, 4-point Ptolemaic, and continuous copositive capacity (`C_q(d) ≤ 1`)
   admissibility predicates (`IsPseudometric`, `IsPtolemaic`, `IsMassAdmissible`, `IsAdmissible`).
2. General finite summation (`sumFin`) and rational absolute-value (`absRat`) lemmas over `Init`.
3. **Theorem (`cross_block_ptolemy_margin_transport`):** Universal cross-block 4-point Ptolemy
   margin transport identity and inequality (Stage 1 of `g_4(7)` across all 13 `Aut(G)`-orbits):
   if `|d(i,j) d(k,ℓ) - d(k,j) d(i,ℓ)| ≤ d(i,k) d(j,ℓ)` holds for all `(j, ℓ) ∈ B × C` and
   `p_B, p_C ≥ 0` are nonnegative block weights, then the block-averaged distances
   `d_{A,i}^{(B)} = ∑_j p_{B,j} d(i,j)`, `d_{A,i}^{(C)} = ∑_ℓ p_{C,ℓ} d(i,ℓ)`, and
   `d̄_{BC} = ∑_{j,ℓ} p_{B,j} p_{C,ℓ} d(j,ℓ)` satisfy
   `|d_{A,i}^{(B)} d_{A,k}^{(C)} - d_{A,k}^{(B)} d_{A,i}^{(C)}| ≤ d̄_{BC} d(i,k)`.
-/

namespace PtolemaicFanoObstructions

/-- Finite sum `∑_{i < k} f(i)` over `Fin k → Rat`. -/
def sumFin : (k : Nat) → (Fin k → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩

/-- Rational absolute value `|x|` over `Init`. -/
def absRat (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

/-- A finite symmetric pseudometric on `Fin k` over `Rat`. -/
def IsPseudometric (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  (∀ i, d i i = 0) ∧
  (∀ i j, 0 ≤ d i j) ∧
  (∀ i j, d i j = d j i) ∧
  (∀ i j m, d i m ≤ d i j + d j m)

/-- Four-point Ptolemy inequality across all quadruples of sites in `Fin k`. -/
def IsPtolemaic (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  ∀ a b c e : Fin k, d a c * d b e ≤ d a b * d c e + d a e * d b c

/-- Quadratic capacity normalization `C_q(d) ≤ 1`, written homogeneously for all `u ≥ 0` as
`2 ∑_{i, j} u_i u_j d(i, j) ≤ (∑_i u_i)^2` (equivalently `1 1ᵀ - 2 D ∈ COP_k`). -/
def IsMassAdmissible (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  ∀ u : Fin k → Rat, (∀ i, 0 ≤ u i) →
    2 * sumFin k (fun i => sumFin k (fun j => u i * u j * d i j)) ≤
      (sumFin k u) * (sumFin k u)

/-- Full Ptolemaic + quadratic-capacity admissibility on `Fin k`. -/
def IsAdmissible (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  IsPseudometric k d ∧ IsPtolemaic k d ∧ IsMassAdmissible k d

/-- Squares over `Rat` are nonnegative. -/
theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hn hn
    grind

/-- Product of two nonnegative rationals is nonnegative. -/
theorem rat_mul_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Rat.mul_nonneg hx hy

/-- Quotient `a / b ≥ 0` for `a ≥ 0` and `b > 0`. -/
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  apply Classical.byContradiction
  intro hnot
  have hneg : 0 < -(a / b) := by grind
  have hmul : 0 < (-(a / b)) * b := Rat.mul_pos hneg hb
  have hid : (-(a / b)) * b = -a := by
    have hbne : b ≠ 0 := by grind
    grind
  grind

/-- Quotient `a / b > 0` for `a > 0` and `b > 0`. -/
theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  apply Classical.byContradiction
  intro hnot
  have hnonpos : 0 ≤ -(a / b) := by grind
  have hmul : 0 ≤ (-(a / b)) * b := Rat.mul_nonneg hnonpos (by grind)
  have hid : (-(a / b)) * b = -a := by
    have hbne : b ≠ 0 := by grind
    grind
  grind

/-! ## Basic Properties of `absRat` and `sumFin` -/

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  dsimp [absRat]
  split <;> grind

theorem absRat_le_iff (x y : Rat) : absRat x ≤ y ↔ (-y ≤ x ∧ x ≤ y) := by
  dsimp [absRat]
  split <;> grind

theorem absRat_add (x y : Rat) : absRat (x + y) ≤ absRat x + absRat y := by
  dsimp [absRat]
  split <;> split <;> split <;> grind

theorem absRat_mul_of_nonneg {c : Rat} (hc : 0 ≤ c) (x : Rat) :
    absRat (c * x) = c * absRat x := by
  by_cases hx : 0 ≤ x
  · have hcx : 0 ≤ c * x := Rat.mul_nonneg hc hx
    simp [absRat, hx, hcx]
  · have hnx : 0 ≤ -x := by grind
    have hcnx : 0 ≤ c * (-x) := Rat.mul_nonneg hc hnx
    dsimp [absRat]
    simp [hx]
    split <;> grind

theorem sumFin_add (k : Nat) (f g : Fin k → Rat) :
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g := by
  induction k with
  | zero => dsimp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h := ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
    grind

theorem sumFin_sub (k : Nat) (f g : Fin k → Rat) :
    sumFin k (fun i => f i - g i) = sumFin k f - sumFin k g := by
  induction k with
  | zero => dsimp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h := ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
    grind

theorem sumFin_const_mul (k : Nat) (c : Rat) (f : Fin k → Rat) :
    sumFin k (fun i => c * f i) = c * sumFin k f := by
  induction k with
  | zero =>
    dsimp [sumFin]
    grind
  | succ k ih =>
    simp only [sumFin]
    have h := ih (fun i => f ⟨i.val, by omega⟩)
    grind

theorem sumFin_mul_const (k : Nat) (f : Fin k → Rat) (c : Rat) :
    sumFin k (fun i => f i * c) = sumFin k f * c := by
  induction k with
  | zero =>
    dsimp [sumFin]
    grind
  | succ k ih =>
    simp only [sumFin]
    have h := ih (fun i => f ⟨i.val, by omega⟩)
    grind

theorem sumFin_le_sumFin (k : Nat) (f g : Fin k → Rat) (hfg : ∀ i, f i ≤ g i) :
    sumFin k f ≤ sumFin k g := by
  induction k with
  | zero =>
    dsimp [sumFin]
    grind
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
      (fun i => hfg ⟨i.val, by omega⟩)
    have h2 := hfg ⟨k, by omega⟩
    grind

theorem absRat_sumFin_le (k : Nat) (f : Fin k → Rat) :
    absRat (sumFin k f) ≤ sumFin k (fun i => absRat (f i)) := by
  induction k with
  | zero =>
    dsimp [sumFin, absRat]
    grind
  | succ k ih =>
    simp only [sumFin]
    have htri := absRat_add (sumFin k (fun i => f ⟨i.val, by omega⟩)) (f ⟨k, by omega⟩)
    have hih := ih (fun i => f ⟨i.val, by omega⟩)
    grind

/-! ## Universal Cross-Block 4-Point Ptolemy Margin Transport (Stage 1 of `g_4(7)`) -/

/-- Exact bilinear factorization of the cross-block margin determinant:
`(∑_j p_{B,j} u_j)(∑_ℓ p_{C,ℓ} z_ℓ) - (∑_j p_{B,j} v_j)(∑_ℓ p_{C,ℓ} w_ℓ)`
`= ∑_j ∑_ℓ p_{B,j} p_{C,ℓ} (u_j z_ℓ - v_j w_ℓ)`. -/
theorem cross_block_margin_det_identity
    (mB mC : Nat)
    (pB uB vB : Fin mB → Rat)
    (pC wC zC : Fin mC → Rat) :
    (sumFin mB (fun j => pB j * uB j)) * (sumFin mC (fun l => pC l * zC l))
      - (sumFin mB (fun j => pB j * vB j)) * (sumFin mC (fun l => pC l * wC l))
    = sumFin mB (fun j => sumFin mC (fun l =>
        pB j * pC l * (uB j * zC l - vB j * wC l))) := by
  have h1 :
      (sumFin mB (fun j => pB j * uB j)) * (sumFin mC (fun l => pC l * zC l))
      = sumFin mB (fun j => sumFin mC (fun l => pB j * pC l * (uB j * zC l))) := by
    rw [← sumFin_mul_const]
    have hcongr :
        (fun j : Fin mB => (pB j * uB j) * sumFin mC (fun l => pC l * zC l))
        = (fun j : Fin mB => sumFin mC (fun l => pB j * pC l * (uB j * zC l))) := by
      funext j
      rw [← sumFin_const_mul]
      have hinner :
          (fun l : Fin mC => (pB j * uB j) * (pC l * zC l))
          = (fun l : Fin mC => pB j * pC l * (uB j * zC l)) := by
        funext l; grind
      rw [hinner]
    rw [hcongr]
  have h2 :
      (sumFin mB (fun j => pB j * vB j)) * (sumFin mC (fun l => pC l * wC l))
      = sumFin mB (fun j => sumFin mC (fun l => pB j * pC l * (vB j * wC l))) := by
    rw [← sumFin_mul_const]
    have hcongr :
        (fun j : Fin mB => (pB j * vB j) * sumFin mC (fun l => pC l * wC l))
        = (fun j : Fin mB => sumFin mC (fun l => pB j * pC l * (vB j * wC l))) := by
      funext j
      rw [← sumFin_const_mul]
      have hinner :
          (fun l : Fin mC => (pB j * vB j) * (pC l * wC l))
          = (fun l : Fin mC => pB j * pC l * (vB j * wC l)) := by
        funext l; grind
      rw [hinner]
    rw [hcongr]
  rw [h1, h2, ← sumFin_sub]
  have hdiff :
      (fun j : Fin mB =>
        sumFin mC (fun l => pB j * pC l * (uB j * zC l))
        - sumFin mC (fun l => pB j * pC l * (vB j * wC l)))
      = (fun j : Fin mB =>
        sumFin mC (fun l => pB j * pC l * (uB j * zC l - vB j * wC l))) := by
    funext j
    rw [← sumFin_sub]
    have hinner :
        (fun l : Fin mC => pB j * pC l * (uB j * zC l) - pB j * pC l * (vB j * wC l))
        = (fun l : Fin mC => pB j * pC l * (uB j * zC l - vB j * wC l)) := by
      funext l; grind
    rw [hinner]
  rw [hdiff]

/-- **Theorem (`cross_block_ptolemy_margin_transport`):**
For any finite vertex set `Fin n`, any two block distributions `pB : Fin mB → Rat` (`pB ≥ 0`)
and `pC : Fin mC → Rat` (`pC ≥ 0`) embedded at `idxB : Fin mB → Fin n` and `idxC : Fin mC → Fin n`,
and any two vertices `i, k : Fin n`, if 4-point Ptolemy holds in the symmetric difference form
`|d(i, b_j) d(k, c_ℓ) - d(k, b_j) d(i, c_ℓ)| ≤ d(i, k) d(b_j, c_ℓ)` for all `(j, ℓ) ∈ Fin mB × Fin mC`,
then the block-averaged margin distances satisfy
`|d_{A,i}^{(B)} d_{A,k}^{(C)} - d_{A,k}^{(B)} d_{A,i}^{(C)}| ≤ d̄_{BC} d(i, k)`. -/
theorem cross_block_ptolemy_margin_transport
    (n mB mC : Nat)
    (d : Fin n → Fin n → Rat)
    (idxB : Fin mB → Fin n)
    (idxC : Fin mC → Fin n)
    (pB : Fin mB → Rat) (hpB : ∀ j, 0 ≤ pB j)
    (pC : Fin mC → Rat) (hpC : ∀ l, 0 ≤ pC l)
    (i k : Fin n)
    (hPtol : ∀ j : Fin mB, ∀ l : Fin mC,
      absRat (d i (idxB j) * d k (idxC l) - d k (idxB j) * d i (idxC l))
        ≤ d i k * d (idxB j) (idxC l)) :
    let dAiB := sumFin mB (fun j => pB j * d i (idxB j))
    let dAkB := sumFin mB (fun j => pB j * d k (idxB j))
    let dAiC := sumFin mC (fun l => pC l * d i (idxC l))
    let dAkC := sumFin mC (fun l => pC l * d k (idxC l))
    let dBarBC := sumFin mB (fun j => sumFin mC (fun l => pB j * pC l * d (idxB j) (idxC l)))
    absRat (dAiB * dAkC - dAkB * dAiC) ≤ dBarBC * d i k := by
  dsimp only
  rw [cross_block_margin_det_identity]
  have hOuter := absRat_sumFin_le mB (fun j => sumFin mC (fun l =>
    pB j * pC l * (d i (idxB j) * d k (idxC l) - d k (idxB j) * d i (idxC l))))
  have hInnerLe :
      sumFin mB (fun j => absRat (sumFin mC (fun l =>
        pB j * pC l * (d i (idxB j) * d k (idxC l) - d k (idxB j) * d i (idxC l)))))
      ≤ sumFin mB (fun j => sumFin mC (fun l =>
        (pB j * pC l * d (idxB j) (idxC l)) * d i k)) := by
    apply sumFin_le_sumFin
    intro j
    have h1 := absRat_sumFin_le mC (fun l =>
      pB j * pC l * (d i (idxB j) * d k (idxC l) - d k (idxB j) * d i (idxC l)))
    have h2 :
        sumFin mC (fun l => absRat (pB j * pC l *
          (d i (idxB j) * d k (idxC l) - d k (idxB j) * d i (idxC l))))
        ≤ sumFin mC (fun l => (pB j * pC l * d (idxB j) (idxC l)) * d i k) := by
      apply sumFin_le_sumFin
      intro l
      have hpjl : 0 ≤ pB j * pC l := Rat.mul_nonneg (hpB j) (hpC l)
      rw [absRat_mul_of_nonneg hpjl]
      have hpt := hPtol j l
      have hsub : 0 ≤ d i k * d (idxB j) (idxC l) -
          absRat (d i (idxB j) * d k (idxC l) - d k (idxB j) * d i (idxC l)) := by grind
      have hmul := Rat.mul_nonneg hpjl hsub
      grind
    grind
  have hPull :
      sumFin mB (fun j => sumFin mC (fun l => (pB j * pC l * d (idxB j) (idxC l)) * d i k))
      = (sumFin mB (fun j => sumFin mC (fun l => pB j * pC l * d (idxB j) (idxC l)))) * d i k := by
    rw [← sumFin_mul_const]
    have hcongr :
        (fun j : Fin mB => sumFin mC (fun l => (pB j * pC l * d (idxB j) (idxC l)) * d i k))
        = (fun j : Fin mB => (sumFin mC (fun l => pB j * pC l * d (idxB j) (idxC l))) * d i k) := by
      funext j
      rw [← sumFin_mul_const]
    rw [hcongr]
  rw [hPull] at hInnerLe
  exact Rat.le_trans hOuter hInnerLe

/-- Two-sided Ptolemy consequence: if `IsPtolemaic n d` holds (`d(a,c) d(b,e) ≤ d(a,b) d(c,e) + d(a,e) d(b,c)`
for all 4-tuples) and `d` is symmetric (`∀ u v, d u v = d v u`), then every pair of cross-pairs `(j, ℓ)`
automatically satisfies `|d(i, b_j) d(k, c_ℓ) - d(k, b_j) d(i, c_ℓ)| ≤ d(i, k) d(b_j, c_ℓ)`. -/
theorem ptolemaic_abs_cross_diff_le
    (n : Nat) (d : Fin n → Fin n → Rat)
    (hSym : ∀ u v, d u v = d v u)
    (hPtol : IsPtolemaic n d)
    (i k bj cl : Fin n) :
    absRat (d i bj * d k cl - d k bj * d i cl) ≤ d i k * d bj cl := by
  rw [absRat_le_iff]
  have h1 := hPtol i k bj cl
  have h2 := hPtol k i bj cl
  rw [hSym k i] at h2
  grind

end PtolemaicFanoObstructions
