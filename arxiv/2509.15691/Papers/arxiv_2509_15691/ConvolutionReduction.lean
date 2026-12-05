module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import Papers.arxiv_2509_15691.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Convolution Reduction for Bézier Curve Subdivision

Formalization under standard Lean axioms of the unscaled and scaled polynomial-convolution
reductions for left Bézier curve subdivision from Sections 3 and 4 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):

1. **Scalar coordinate reduction**:
   `scalarLeftControlPoint`, `scalarLeftControlPoint_def`, `scalarLeftControlPoint_apply`,
   `leftSubdivisionControlPoints_coord_eq`.
2. **Unscaled polynomial reduction (Section 3)**:
   `unscaledAlpha`, `unscaledAlpha_def`, `unscaledAlpha_of_le`, `unscaledAlpha_of_gt`,
   `unscaledBeta`, `unscaledBeta_def`, `unscaledBeta_of_le`, `unscaledBeta_of_gt`,
   `unscaledPolyA`, `unscaledPolyA_def`, `unscaledPolyB`, `unscaledPolyB_def`,
   `unscaledPolyG`, `unscaledPolyG_def`, `unscaledGamma`, `unscaledGamma_def`,
   `unscaledGamma_apply`, `unscaledPolyG_coeff`, `unscaledPolyG_eq_sum`,
   `scalarLeftControlPoint_eq_factorial_mul_gamma`.
3. **Scaled polynomial reduction (Section 4)**:
   `scaledAlpha`, `scaledAlpha_def`, `scaledAlpha_apply`,
   `scaledBeta`, `scaledBeta_def`, `scaledBeta_apply`,
   `scaledPolyA`, `scaledPolyA_def`, `scaledPolyB`, `scaledPolyB_def`,
   `scaledPolyG`, `scaledPolyG_def`, `scaledGamma`, `scaledGamma_def`,
   `scaledGamma_apply`, `scaledPolyG_coeff`, `scaledGamma_eq_pow_mul_unscaledGamma`,
   `scaledGamma_eq_zero_of_two_mul_lt`, `scaledPolyG_eq_sum`, `scaledGamma_one`,
   `scalarLeftControlPoint_eq_inv_pow_mul_factorial_mul_scaledGamma`.

## Main declarations

- `Papers.arxiv_2509_15691.scalarLeftControlPoint`,
  `Papers.arxiv_2509_15691.leftSubdivisionControlPoints_coord_eq`
- `Papers.arxiv_2509_15691.unscaledAlpha`, `Papers.arxiv_2509_15691.unscaledBeta`,
  `Papers.arxiv_2509_15691.unscaledPolyA`, `Papers.arxiv_2509_15691.unscaledPolyB`,
  `Papers.arxiv_2509_15691.unscaledPolyG`, `Papers.arxiv_2509_15691.unscaledGamma`,
  `Papers.arxiv_2509_15691.unscaledPolyG_coeff`, `Papers.arxiv_2509_15691.unscaledPolyG_eq_sum`,
  `Papers.arxiv_2509_15691.scalarLeftControlPoint_eq_factorial_mul_gamma`
- `Papers.arxiv_2509_15691.scaledAlpha`, `Papers.arxiv_2509_15691.scaledBeta`,
  `Papers.arxiv_2509_15691.scaledPolyA`, `Papers.arxiv_2509_15691.scaledPolyB`,
  `Papers.arxiv_2509_15691.scaledPolyG`, `Papers.arxiv_2509_15691.scaledGamma`,
  `Papers.arxiv_2509_15691.scaledPolyG_coeff`,
  `Papers.arxiv_2509_15691.scaledGamma_eq_pow_mul_unscaledGamma`,
  `Papers.arxiv_2509_15691.scaledGamma_eq_zero_of_two_mul_lt`,
  `Papers.arxiv_2509_15691.scaledPolyG_eq_sum`, `Papers.arxiv_2509_15691.scaledGamma_one`,
  `Papers.arxiv_2509_15691.scalarLeftControlPoint_eq_inv_pow_mul_factorial_mul_scaledGamma`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 3, Theorem 3.1, Eqs. (3.1)–(3.6):
  unscaled polynomial-convolution reduction (`unscaledAlpha`, `unscaledBeta`, `unscaledPolyA`,
  `unscaledPolyB`, `unscaledPolyG`, `unscaledGamma`, `unscaledPolyG_coeff`,
  `unscaledPolyG_eq_sum`, `scalarLeftControlPoint_eq_factorial_mul_gamma`).
- Section 4, Eqs. (4.1)–(4.3):
  scaled polynomial-convolution reduction (`scaledAlpha`, `scaledBeta`, `scaledPolyA`,
  `scaledPolyB`, `scaledPolyG`, `scaledGamma`, `scaledPolyG_coeff`,
  `scaledGamma_eq_pow_mul_unscaledGamma`, `scaledGamma_eq_zero_of_two_mul_lt`,
  `scaledPolyG_eq_sum`, `scaledGamma_one`,
  `scalarLeftControlPoint_eq_inv_pow_mul_factorial_mul_scaledGamma`).
-/

@[expose] public section

namespace Papers.arxiv_2509_15691

/-! ### Section 3: Unscaled Polynomial Reduction -/

/-- Scalar left subdivision control point $v_k(c) = \sum_{i = 0}^{k} B_i^k(c)\, w_i$. -/
noncomputable def scalarLeftControlPoint (k : ℕ) (c : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), bernsteinBasis k i c * w i

/-- Definitional unfolding of `scalarLeftControlPoint`. -/
theorem scalarLeftControlPoint_def (k : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    scalarLeftControlPoint k c w = ∑ i ∈ Finset.range (k + 1), bernsteinBasis k i c * w i := rfl

/-- Pointwise expansion of `scalarLeftControlPoint k c w`. -/
@[simp, grind =]
theorem scalarLeftControlPoint_apply (k : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    scalarLeftControlPoint k c w = ∑ i ∈ Finset.range (k + 1), bernsteinBasis k i c * w i := rfl

/-- Coordinatewise bridge expressing `leftSubdivisionControlPoints n c W k j` via
`scalarLeftControlPoint`. -/
theorem leftSubdivisionControlPoints_coord_eq {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (leftSubdivisionControlPoints n c W k) j =
      scalarLeftControlPoint k.val c (fun i ↦ if hi : i < n + 1 then W ⟨i, hi⟩ j else 0) := by
  rw [leftSubdivisionControlPoints_apply, scalarLeftControlPoint_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  have hcongr :
      (∑ i : Fin (k.val + 1),
        bernsteinBasis k.val i.val c * W ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩ j) =
      ∑ i : Fin (k.val + 1),
        bernsteinBasis k.val i.val c *
          (if hi : i.val < n + 1 then W ⟨i.val, hi⟩ j else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left (lt_of_lt_of_le i.isLt k.isLt)]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦
    bernsteinBasis k.val i c * (if hi : i < n + 1 then W ⟨i, hi⟩ j else 0))]

/-- Unscaled input polynomial coefficient $\alpha_i = w_i c^i / i!$ (`0` when `n < i`). -/
noncomputable def unscaledAlpha (n : ℕ) (c : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ n then w i * c ^ i / (i.factorial : ℝ) else 0

/-- Definitional unfolding of `unscaledAlpha`. -/
theorem unscaledAlpha_def (n : ℕ) (c : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    unscaledAlpha n c w i = if i ≤ n then w i * c ^ i / (i.factorial : ℝ) else 0 := rfl

/-- Evaluation of `unscaledAlpha n c w i` for `i ≤ n`. -/
@[simp, grind =]
theorem unscaledAlpha_of_le {n i : ℕ} (hi : i ≤ n) (c : ℝ) (w : ℕ → ℝ) :
    unscaledAlpha n c w i = w i * c ^ i / (i.factorial : ℝ) := ite_eq_left hi

/-- Vanishing of `unscaledAlpha n c w i` for `n < i`. -/
@[simp, grind =]
theorem unscaledAlpha_of_gt {n i : ℕ} (hi : n < i) (c : ℝ) (w : ℕ → ℝ) :
    unscaledAlpha n c w i = 0 := ite_eq_right (Nat.not_le.mpr hi)

/-- Unscaled kernel polynomial coefficient $\beta_j = (1 - c)^j / j!$ (`0` when `n < j`). -/
noncomputable def unscaledBeta (n : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  if j ≤ n then (1 - c) ^ j / (j.factorial : ℝ) else 0

/-- Definitional unfolding of `unscaledBeta`. -/
theorem unscaledBeta_def (n : ℕ) (c : ℝ) (j : ℕ) :
    unscaledBeta n c j = if j ≤ n then (1 - c) ^ j / (j.factorial : ℝ) else 0 := rfl

/-- Evaluation of `unscaledBeta n c j` for `j ≤ n`. -/
@[simp, grind =]
theorem unscaledBeta_of_le {n j : ℕ} (hj : j ≤ n) (c : ℝ) :
    unscaledBeta n c j = (1 - c) ^ j / (j.factorial : ℝ) := ite_eq_left hj

/-- Vanishing of `unscaledBeta n c j` for `n < j`. -/
@[simp, grind =]
theorem unscaledBeta_of_gt {n j : ℕ} (hj : n < j) (c : ℝ) :
    unscaledBeta n c j = 0 := ite_eq_right (Nat.not_le.mpr hj)

/-- Unscaled degree-`n` polynomial $a_n(x) = \sum_{i = 0}^{n} \alpha_i x^i$. -/
noncomputable def unscaledPolyA (n : ℕ) (c : ℝ) (w : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.C (unscaledAlpha n c w i) * Polynomial.X ^ i

/-- Definitional unfolding of `unscaledPolyA`. -/
theorem unscaledPolyA_def (n : ℕ) (c : ℝ) (w : ℕ → ℝ) : unscaledPolyA n c w =
    ∑ i ∈ Finset.range (n + 1), Polynomial.C (unscaledAlpha n c w i) * Polynomial.X ^ i := rfl

/-- Unscaled degree-`n` polynomial $b_n(x) = \sum_{j = 0}^{n} \beta_j x^j$. -/
noncomputable def unscaledPolyB (n : ℕ) (c : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (unscaledBeta n c j) * Polynomial.X ^ j

/-- Definitional unfolding of `unscaledPolyB`. -/
theorem unscaledPolyB_def (n : ℕ) (c : ℝ) : unscaledPolyB n c =
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (unscaledBeta n c j) * Polynomial.X ^ j := rfl

/-- Unscaled product polynomial $g_n(x) = a_n(x) \cdot b_n(x)$. -/
noncomputable def unscaledPolyG (n : ℕ) (c : ℝ) (w : ℕ → ℝ) : Polynomial ℝ :=
  unscaledPolyA n c w * unscaledPolyB n c

/-- Definitional unfolding of `unscaledPolyG`. -/
theorem unscaledPolyG_def (n : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    unscaledPolyG n c w = unscaledPolyA n c w * unscaledPolyB n c := rfl

/-- Unscaled convolution coefficient $\gamma_k = \sum_{i = 0}^{k} \alpha_i \beta_{k - i}$. -/
noncomputable def unscaledGamma (n : ℕ) (c : ℝ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), unscaledAlpha n c w i * unscaledBeta n c (k - i)

/-- Definitional unfolding of `unscaledGamma`. -/
theorem unscaledGamma_def (n : ℕ) (c : ℝ) (w : ℕ → ℝ) (k : ℕ) : unscaledGamma n c w k =
    ∑ i ∈ Finset.range (k + 1), unscaledAlpha n c w i * unscaledBeta n c (k - i) := rfl

/-- Pointwise expansion of `unscaledGamma n c w k`. -/
@[simp, grind =]
theorem unscaledGamma_apply (n : ℕ) (c : ℝ) (w : ℕ → ℝ) (k : ℕ) : unscaledGamma n c w k =
    ∑ i ∈ Finset.range (k + 1), unscaledAlpha n c w i * unscaledBeta n c (k - i) := rfl

private theorem poly_range_coeff_eq {K : Type*} [CommRing K] (n : ℕ) (f : ℕ → K)
    (hf : ∀ i, n < i → f i = 0) (k : ℕ) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i).coeff k = f k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k (fun _ _ hik ↦ ite_eq_right hik.symm)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))), ite_eq_left rfl]
  · rw [hf k (Nat.lt_of_not_ge hk)]
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)

private theorem poly_range_mul_coeff {K : Type*} [CommRing K] (n : ℕ) (f g : ℕ → K)
    (hf : ∀ i, n < i → f i = 0) (hg : ∀ j, n < j → g j = 0) (k : ℕ) :
    ((∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i) *
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (g j) * Polynomial.X ^ j)).coeff k =
      ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
  let P : Polynomial K := ∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i
  let Q : Polynomial K := ∑ j ∈ Finset.range (n + 1), Polynomial.C (g j) * Polynomial.X ^ j
  change (P * Q).coeff k = _
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * Q.coeff j) k]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [poly_range_coeff_eq n f hf i, poly_range_coeff_eq n g hg (k - i)]

/-- Coefficient extraction for `unscaledPolyA n c w * unscaledPolyB n c`. -/
theorem unscaledPolyG_coeff (n : ℕ) (c : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    (unscaledPolyA n c w * unscaledPolyB n c).coeff k = unscaledGamma n c w k := by
  rw [unscaledPolyA_def, unscaledPolyB_def, unscaledGamma_apply]
  exact poly_range_mul_coeff n (unscaledAlpha n c w) (unscaledBeta n c)
    (fun i hi ↦ unscaledAlpha_of_gt hi c w) (fun j hj ↦ unscaledBeta_of_gt hj c) k

/-- Power-form expansion $g_n(x) = \sum_{k = 0}^{2n} \gamma_k x^k$ of `unscaledPolyG n c w`. -/
theorem unscaledPolyG_eq_sum (n : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    unscaledPolyG n c w =
      ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (unscaledGamma n c w k) * Polynomial.X ^ k := by
  ext k
  rw [unscaledPolyG_def, unscaledPolyG_coeff, poly_range_coeff_eq (2 * n) (unscaledGamma n c w)]
  intro m hm; rw [unscaledGamma_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hin : i ≤ n
  · rw [unscaledBeta_of_gt (by omega) c, mul_zero]
  · rw [unscaledAlpha_of_gt (Nat.lt_of_not_ge hin) c w, zero_mul]

private theorem bernstein_eq_factorial_mul_unscaled {k i : ℕ} (hik : i ≤ k) (c w : ℝ) :
    bernsteinBasis k i c * w =
      (k.factorial : ℝ) * ((w * c ^ i / (i.factorial : ℝ)) *
        ((1 - c) ^ (k - i) / ((k - i).factorial : ℝ))) := by
  rw [bernsteinBasis_apply]
  have hfac : (k.factorial : ℝ) =
      (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) := by
    exact_mod_cast (by
      have hmul : k.choose i * (i.factorial * (k - i).factorial) = k.factorial := by
        rw [Nat.choose_eq_factorial_div_factorial hik,
          Nat.div_mul_cancel (Nat.factorial_mul_factorial_dvd_factorial hik)]
      linarith [mul_assoc (k.choose i) i.factorial (k - i).factorial])
  have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki_ne : ((k - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  rw [hfac]; field_simp

/-- Fundamental identity: for all `k ≤ n`,
`scalarLeftControlPoint k c w = (k.factorial : ℝ) * unscaledGamma n c w k`. -/
theorem scalarLeftControlPoint_eq_factorial_mul_gamma {n k : ℕ} (hk : k ≤ n) (c : ℝ)
    (w : ℕ → ℝ) :
    scalarLeftControlPoint k c w = (k.factorial : ℝ) * unscaledGamma n c w k := by
  rw [scalarLeftControlPoint_apply, unscaledGamma_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [unscaledAlpha_of_le (le_trans hik hk) c w,
    unscaledBeta_of_le (le_trans (Nat.sub_le k i) hk) c]
  exact bernstein_eq_factorial_mul_unscaled hik c (w i)

/-! ### Section 4: Scaled Polynomial Reduction -/

/-- Scaled input polynomial coefficient $\alpha_i^s = s^i \alpha_i$. -/
noncomputable def scaledAlpha (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  s ^ i * unscaledAlpha n c w i

/-- Definitional unfolding of `scaledAlpha`. -/
theorem scaledAlpha_def (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    scaledAlpha n s c w i = s ^ i * unscaledAlpha n c w i := rfl

/-- Pointwise expansion of `scaledAlpha n s c w i`. -/
@[simp, grind =]
theorem scaledAlpha_apply (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    scaledAlpha n s c w i = s ^ i * unscaledAlpha n c w i := rfl

/-- Scaled kernel polynomial coefficient $\beta_j^s = s^j \beta_j$. -/
noncomputable def scaledBeta (n : ℕ) (s c : ℝ) (j : ℕ) : ℝ := s ^ j * unscaledBeta n c j

/-- Definitional unfolding of `scaledBeta`. -/
theorem scaledBeta_def (n : ℕ) (s c : ℝ) (j : ℕ) :
    scaledBeta n s c j = s ^ j * unscaledBeta n c j := rfl

/-- Pointwise expansion of `scaledBeta n s c j`. -/
@[simp, grind =]
theorem scaledBeta_apply (n : ℕ) (s c : ℝ) (j : ℕ) :
    scaledBeta n s c j = s ^ j * unscaledBeta n c j := rfl

/-- Scaled degree-`n` polynomial $a_n^s(x) = \sum_{i = 0}^{n} \alpha_i^s x^i$. -/
noncomputable def scaledPolyA (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.C (scaledAlpha n s c w i) * Polynomial.X ^ i

/-- Definitional unfolding of `scaledPolyA`. -/
theorem scaledPolyA_def (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) : scaledPolyA n s c w =
    ∑ i ∈ Finset.range (n + 1), Polynomial.C (scaledAlpha n s c w i) * Polynomial.X ^ i := rfl

/-- Scaled degree-`n` polynomial $b_n^s(x) = \sum_{j = 0}^{n} \beta_j^s x^j$. -/
noncomputable def scaledPolyB (n : ℕ) (s c : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (scaledBeta n s c j) * Polynomial.X ^ j

/-- Definitional unfolding of `scaledPolyB`. -/
theorem scaledPolyB_def (n : ℕ) (s c : ℝ) : scaledPolyB n s c =
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (scaledBeta n s c j) * Polynomial.X ^ j := rfl

/-- Scaled product polynomial $g_n^s(x) = a_n^s(x) \cdot b_n^s(x)$. -/
noncomputable def scaledPolyG (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) : Polynomial ℝ :=
  scaledPolyA n s c w * scaledPolyB n s c

/-- Definitional unfolding of `scaledPolyG`. -/
theorem scaledPolyG_def (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) :
    scaledPolyG n s c w = scaledPolyA n s c w * scaledPolyB n s c := rfl

/-- Scaled convolution coefficient $\gamma_k^s = \sum_{i = 0}^{k} \alpha_i^s \beta_{k - i}^s$. -/
noncomputable def scaledGamma (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), scaledAlpha n s c w i * scaledBeta n s c (k - i)

/-- Definitional unfolding of `scaledGamma`. -/
theorem scaledGamma_def (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) (k : ℕ) : scaledGamma n s c w k =
    ∑ i ∈ Finset.range (k + 1), scaledAlpha n s c w i * scaledBeta n s c (k - i) := rfl

/-- Pointwise expansion of `scaledGamma n s c w k`. -/
@[simp, grind =]
theorem scaledGamma_apply (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) (k : ℕ) : scaledGamma n s c w k =
    ∑ i ∈ Finset.range (k + 1), scaledAlpha n s c w i * scaledBeta n s c (k - i) := rfl

/-- Coefficient extraction for `scaledPolyA n s c w * scaledPolyB n s c`. -/
theorem scaledPolyG_coeff (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    (scaledPolyA n s c w * scaledPolyB n s c).coeff k = scaledGamma n s c w k := by
  rw [scaledPolyA_def, scaledPolyB_def, scaledGamma_apply]
  exact poly_range_mul_coeff n (scaledAlpha n s c w) (scaledBeta n s c)
    (fun i hi ↦ by rw [scaledAlpha_apply, unscaledAlpha_of_gt hi c w, mul_zero])
    (fun j hj ↦ by rw [scaledBeta_apply, unscaledBeta_of_gt hj c, mul_zero]) k

/-- Homogeneous scaling relation `scaledGamma n s c w k = s ^ k * unscaledGamma n c w k`. -/
theorem scaledGamma_eq_pow_mul_unscaledGamma (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    scaledGamma n s c w k = s ^ k * unscaledGamma n c w k := by
  rw [scaledGamma_apply, unscaledGamma_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpow : s ^ i * s ^ (k - i) = s ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [scaledAlpha_apply, scaledBeta_apply, ← hpow]; ring

/-- Vanishing of `scaledGamma n s c w k` for `2 * n < k` (since `scaledPolyG` has degree at most
`2 * n`). -/
theorem scaledGamma_eq_zero_of_two_mul_lt {n k : ℕ} (hk : 2 * n < k) (s c : ℝ) (w : ℕ → ℝ) :
    scaledGamma n s c w k = 0 := by
  rw [scaledGamma_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hin : i ≤ n
  · rw [scaledBeta_apply, unscaledBeta_of_gt (by omega), mul_zero, mul_zero]
  · rw [scaledAlpha_apply, unscaledAlpha_of_gt (Nat.lt_of_not_ge hin), mul_zero, zero_mul]

/-- Power-form expansion $g_n^s(x) = \sum_{k = 0}^{2n} \gamma_k^s x^k$ of `scaledPolyG n s c w`. -/
theorem scaledPolyG_eq_sum (n : ℕ) (s c : ℝ) (w : ℕ → ℝ) :
    scaledPolyG n s c w =
      ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (scaledGamma n s c w k) * Polynomial.X ^ k := by
  ext k
  rw [scaledPolyG_def, scaledPolyG_coeff,
    poly_range_coeff_eq (2 * n) (scaledGamma n s c w)
      (fun m hm ↦ scaledGamma_eq_zero_of_two_mul_lt hm s c w)]

/-- At `s = 1`, `scaledGamma` reduces to `unscaledGamma`. -/
theorem scaledGamma_one (n : ℕ) (c : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    scaledGamma n 1 c w k = unscaledGamma n c w k := by
  rw [scaledGamma_eq_pow_mul_unscaledGamma, one_pow, one_mul]

/-- Fundamental scaled identity: for all `s ≠ 0` and `k ≤ n`,
`scalarLeftControlPoint k c w = s⁻¹ ^ k * (k.factorial : ℝ) * scaledGamma n s c w k`. -/
theorem scalarLeftControlPoint_eq_inv_pow_mul_factorial_mul_scaledGamma
    {n k : ℕ} {s : ℝ} (hs : s ≠ 0) (hk : k ≤ n) (c : ℝ) (w : ℕ → ℝ) :
    scalarLeftControlPoint k c w = s⁻¹ ^ k * (k.factorial : ℝ) * scaledGamma n s c w k := by
  rw [scaledGamma_eq_pow_mul_unscaledGamma, scalarLeftControlPoint_eq_factorial_mul_gamma hk c w]
  have hsk : s⁻¹ ^ k * s ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
  calc
    (k.factorial : ℝ) * unscaledGamma n c w k
      = (s⁻¹ ^ k * s ^ k) * ((k.factorial : ℝ) * unscaledGamma n c w k) := by rw [hsk, one_mul]
    _ = s⁻¹ ^ k * (k.factorial : ℝ) * (s ^ k * unscaledGamma n c w k) := by ring

end Papers.arxiv_2509_15691
