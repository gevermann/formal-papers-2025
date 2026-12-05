module

/-
Source paper attribution (adapted work):
Title: Generalized rational Prony and Bernoulli methods
Creators: Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, Péter Kovács
Source: arXiv:2510.03510 (2025-10-03 staged source; metadata offline),
  https://arxiv.org/abs/2510.03510
Copyright: Copyright © 2025 Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor,
  and Péter Kovács (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
Modifications: Adapted into an AI-generated Lean 4 formalization with module documentation.
Non-endorsement: The original authors do not endorse this formalization or its modifications.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2510_03510.AllPassConditioning
public import Papers.arxiv_2510_03510.GeneralizedBernoulli
public import Papers.arxiv_2510_03510.LegendreRKHS
public import Papers.arxiv_2510_03510.RationalProny

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Infinite-Dimensional Weighted Legendre RKHS on `[-1, 1]`

Formalizes the infinite-dimensional Legendre RKHS example Eq. `\eqref{eq:kergood}` and the
end-to-end RKHS Prony/Bernoulli recovery scheme from Section 5.3 ("Recovering the parameters of
reproducing kernels", lines 886–935) of Dózsa, Voigt, Szabó, Bokor, and Kovács, *Generalized
rational
Prony and Bernoulli methods* (`arXiv:2510.03510`):

1. **Endpoint divergence of Eq. `\eqref{eq:kergood}`**: the series
   `∑_{k=0}^∞ ((2k + 1) / (1 + k^2)) P_k(x) P_k(y)` diverges at `(1, 1)` and `(-1, -1)` in
   `[-1, 1] × [-1, 1]`, because `P_k(1) = 1`, `P_k(-1) = (-1)^k`, and `(2k + 1) / (1 + k^2) ≥ 1 / k`
   for `k ≥ 1`.
2. **Repaired weighted Legendre RKHS**: for any positive weight sequence `w : ℕ → ℝ` with
   `Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))`, the feature map
   `x ↦ (k ↦ √(w k * (2k + 1)) P_k(x))` lies in `ℓ²(ℕ, ℂ)` on `[-1, 1]`, the kernel
   `weightedLegendreKernel w x y` converges absolutely and is positive semidefinite on `[-1, 1]²`
   via Aronszajn's theorem (`posSemidef_weightedLegendreKernel`), and `WeightedLegendreRKHS` is a
   complete infinite-dimensional complex Hilbert space with a genuine `RKHS` structure, containing
   all complex polynomials and evaluating `rkhsPronySignal` against scaled monomials for every
   `m : ℕ` (`rkhsEvalScheme_expDual_eq`).
3. **End-to-end Section 5.3 Prony/Bernoulli recovery**: for `C > 1` and pairwise distinct nodes in
   `[-1, 1]`, the scaled monomial scheme is admissible, the `zTransform` of the moment sequence
   matches the `HardySpace` rational transfer function `G`, generalized Bernoulli schemes recover
   any dominant node at sharp geometric rate `bernRate`, and the upper triangular Takenaka–Malmquist
   system `tmTriangular` uniquely recovers the linear coefficients `c`.
4. **Cubic-denominator repair and benchmark witness**: instantiates the construction at
   `cubicLegendreWeight k = 1 / (1 + k^3)` (replacing `1 + k^2` by `1 + k^3` in
   Eq. `\eqref{eq:kergood}`) and proves positive-semidefiniteness and full Prony/Bernoulli recovery
   on `benchmarkNodes` (`M = 30`, `C = 2`).

## Main declarations

* `Papers.arxiv_2510_03510.kergoodTerm`, `Papers.arxiv_2510_03510.kergoodTerm_def`,
  `Papers.arxiv_2510_03510.kergoodTerm_apply`, `Papers.arxiv_2510_03510.kergoodTerm_one`,
  `Papers.arxiv_2510_03510.kergoodTerm_neg_one`,
  `Papers.arxiv_2510_03510.not_summable_kergoodTerm_one`,
  `Papers.arxiv_2510_03510.not_summable_kergoodTerm_neg_one`,
  `Papers.arxiv_2510_03510.exists_mem_Icc_not_summable_kergoodTerm`.
* `Papers.arxiv_2510_03510.weightedLegendreFeature`,
  `Papers.arxiv_2510_03510.weightedLegendreFeature_def`,
  `Papers.arxiv_2510_03510.weightedLegendreFeature_apply`,
  `Papers.arxiv_2510_03510.memℓp_weightedLegendreFeature`,
  `Papers.arxiv_2510_03510.weightedLegendreFeatureVec`,
  `Papers.arxiv_2510_03510.weightedLegendreFeatureVec_apply`,
  `Papers.arxiv_2510_03510.weightedLegendreKernel`,
  `Papers.arxiv_2510_03510.weightedLegendreKernel_def`,
  `Papers.arxiv_2510_03510.summable_norm_weightedLegendreKernelTerm`,
  `Papers.arxiv_2510_03510.summable_weightedLegendreKernelTerm`.
* `Papers.arxiv_2510_03510.WeightedLegendreRKHS`,
  `Papers.arxiv_2510_03510.weightedLegendreCoordsLinearEquiv`,
  `Papers.arxiv_2510_03510.weightedLegendreCoordsEquiv`,
  `Papers.arxiv_2510_03510.weightedLegendreCoordsEquiv_apply`,
  `Papers.arxiv_2510_03510.weightedLegendreCoordsEquiv_symm_apply`,
  `Papers.arxiv_2510_03510.weightedLegendreRKHS_inner_def`,
  `Papers.arxiv_2510_03510.instRKHSWeightedLegendreRKHS`,
  `Papers.arxiv_2510_03510.weightedLegendreRKHS_apply`,
  `Papers.arxiv_2510_03510.weightedLegendreRKHS_apply_inner`,
  `Papers.arxiv_2510_03510.integral_weightedLegendreRKHS_mul_legendreOrthonormal`,
  `Papers.arxiv_2510_03510.kerFun_weightedLegendreRKHS_one`,
  `Papers.arxiv_2510_03510.kernel_weightedLegendreRKHS_eq`,
  `Papers.arxiv_2510_03510.posSemidef_weightedLegendreKernel`,
  `Papers.arxiv_2510_03510.exists_linearIsometryEquiv_ofKernel_weightedLegendreRKHS`,
  `Papers.arxiv_2510_03510.weightedLegendreBasisVec`,
  `Papers.arxiv_2510_03510.weightedLegendreBasisVec_apply`,
  `Papers.arxiv_2510_03510.orthonormal_weightedLegendreBasisVec`,
  `Papers.arxiv_2510_03510.not_finiteDimensional_weightedLegendreRKHS`,
  `Papers.arxiv_2510_03510.exists_weightedLegendreRKHS_eq_poly`,
  `Papers.arxiv_2510_03510.weightedMonomialVec`,
  `Papers.arxiv_2510_03510.weightedMonomialVec_apply`,
  `Papers.arxiv_2510_03510.weightedLegendreRKHS_monomialVec`,
  `Papers.arxiv_2510_03510.weightedLegendreRKHS_monomialVec_apply`,
  `Papers.arxiv_2510_03510.eval_weightedLegendreRKHS_signal`,
  `Papers.arxiv_2510_03510.rkhsEvalFunctional_weightedLegendreRKHS_signal`,
  `Papers.arxiv_2510_03510.linearIndependent_kerFun_weightedLegendreRKHS`,
  `Papers.arxiv_2510_03510.rkhsEvalScheme_expDual_eq`.
* `Papers.arxiv_2510_03510.weightedLegendre_scaledNode_mem_ball`,
  `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_weightedLegendreRKHS`,
  `Papers.arxiv_2510_03510.zTransform_weightedLegendreRKHS_signal`,
  `Papers.arxiv_2510_03510.weightedLegendreRKHS_gbern_recover`,
  `Papers.arxiv_2510_03510.weightedLegendreRKHS_full_recovery`.
* `Papers.arxiv_2510_03510.cubicLegendreWeight`,
  `Papers.arxiv_2510_03510.cubicLegendreWeight_def`,
  `Papers.arxiv_2510_03510.cubicLegendreWeight_apply`,
  `Papers.arxiv_2510_03510.cubicLegendreWeight_pos`,
  `Papers.arxiv_2510_03510.summable_cubicLegendreWeight_mul`,
  `Papers.arxiv_2510_03510.posSemidef_cubicLegendreKernel`,
  `Papers.arxiv_2510_03510.not_finiteDimensional_cubicLegendreRKHS`,
  `Papers.arxiv_2510_03510.cubicLegendre_benchmark_eval`,
  `Papers.arxiv_2510_03510.cubicLegendre_benchmark_full_recovery`.

## Source correspondence

* `arxiv_version.tex` (Section 5.3, lines 886–935):
  - Eq. `\eqref{eq:kergood}` endpoint divergence: `Papers.arxiv_2510_03510.kergoodTerm`,
    `Papers.arxiv_2510_03510.not_summable_kergoodTerm_one`,
    `Papers.arxiv_2510_03510.not_summable_kergoodTerm_neg_one`.
  - Weighted Legendre RKHS, positive-semidefiniteness, and polynomial inclusion:
    `Papers.arxiv_2510_03510.WeightedLegendreRKHS`,
    `Papers.arxiv_2510_03510.kernel_weightedLegendreRKHS_eq`,
    `Papers.arxiv_2510_03510.posSemidef_weightedLegendreKernel`,
    `Papers.arxiv_2510_03510.exists_linearIsometryEquiv_ofKernel_weightedLegendreRKHS`,
    `Papers.arxiv_2510_03510.not_finiteDimensional_weightedLegendreRKHS`,
    `Papers.arxiv_2510_03510.exists_weightedLegendreRKHS_eq_poly`,
    `Papers.arxiv_2510_03510.weightedMonomialVec`,
    `Papers.arxiv_2510_03510.weightedLegendreRKHS_monomialVec`,
    `Papers.arxiv_2510_03510.eval_weightedLegendreRKHS_signal`,
    `Papers.arxiv_2510_03510.rkhsEvalFunctional_weightedLegendreRKHS_signal`,
    `Papers.arxiv_2510_03510.linearIndependent_kerFun_weightedLegendreRKHS`,
    `Papers.arxiv_2510_03510.rkhsEvalScheme_expDual_eq`.
  - Section 5.3 Prony/Bernoulli recovery on `WeightedLegendreRKHS` (lines 903–935):
    `Papers.arxiv_2510_03510.weightedLegendre_scaledNode_mem_ball`,
    `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_weightedLegendreRKHS`,
    `Papers.arxiv_2510_03510.zTransform_weightedLegendreRKHS_signal`,
    `Papers.arxiv_2510_03510.weightedLegendreRKHS_gbern_recover`,
    `Papers.arxiv_2510_03510.weightedLegendreRKHS_full_recovery`.
  - Cubic-denominator repair and benchmark: `Papers.arxiv_2510_03510.cubicLegendreWeight`,
    `Papers.arxiv_2510_03510.summable_cubicLegendreWeight_mul`,
    `Papers.arxiv_2510_03510.posSemidef_cubicLegendreKernel`,
    `Papers.arxiv_2510_03510.cubicLegendre_benchmark_eval`,
    `Papers.arxiv_2510_03510.cubicLegendre_benchmark_full_recovery`.

## Formalization Notes

* In `arXiv:2510.03510` (Section 5.3, lines 908–913, Eq. `\eqref{eq:kergood}`), the series
  `K(x, y) := ∑_{k=0}^∞ ((2k + 1) / (1 + k^2)) P_k(x) P_k(y)` is stated to define an RKHS on
  `[-1, 1]` containing all polynomials. Because `P_k(1) = 1` and `P_k(-1) = (-1)^k`, at both
  endpoints `(1, 1)` and `(-1, -1)` the summand equals `(2k + 1) / (1 + k^2) ≥ 1 / k` (`k ≥ 1`),
  so the series diverges (`not_summable_kergoodTerm_one`, `not_summable_kergoodTerm_neg_one`).
  Replacing `1 / (1 + k^2)` by any strictly positive sequence `w k` with
  `Summable (fun k ↦ w k * (2k + 1))`—in particular `1 / (1 + k^3)` (`cubicLegendreWeight`)—
  yields a pointwise convergent reproducing kernel and a genuine infinite-dimensional RKHS on
  `[-1, 1]` containing all polynomials.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_03510

open ComplexConjugate Filter MeasureTheory Metric Topology
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Endpoint Divergence of Eq. `\eqref{eq:kergood}` on `[-1, 1]` -/

section KergoodDivergence

/-- The `k`-th term `((2k + 1) / (1 + k^2)) * P_k(x) * P_k(y)` of the unweighted inverse-quadratic
Legendre kernel series. -/
def kergoodTerm (x y : ℝ) (k : ℕ) : ℝ :=
  ((2 * (k : ℝ) + 1) / (1 + (k : ℝ) ^ 2)) *
    (Polynomial.legendre k).eval x * (Polynomial.legendre k).eval y

/-- Definitional formula for `Papers.arxiv_2510_03510.kergoodTerm`. -/
theorem kergoodTerm_def (x y : ℝ) :
    kergoodTerm x y = fun k : ℕ ↦
      ((2 * (k : ℝ) + 1) / (1 + (k : ℝ) ^ 2)) *
        (Polynomial.legendre k).eval x * (Polynomial.legendre k).eval y :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2510_03510.kergoodTerm`. -/
@[simp]
theorem kergoodTerm_apply (x y : ℝ) (k : ℕ) :
    kergoodTerm x y k =
      ((2 * (k : ℝ) + 1) / (1 + (k : ℝ) ^ 2)) *
        (Polynomial.legendre k).eval x * (Polynomial.legendre k).eval y :=
  rfl

/-- At `x = y = 1`, `kergoodTerm 1 1 k` reduces to `(2k + 1) / (1 + k^2)`. -/
theorem kergoodTerm_one (k : ℕ) :
    kergoodTerm 1 1 k = (2 * (k : ℝ) + 1) / (1 + (k : ℝ) ^ 2) := by
  rw [kergoodTerm_apply, Polynomial.legendre_eval_one, mul_one, mul_one]

/-- At `x = y = -1`, `kergoodTerm (-1) (-1) k` reduces to `(2k + 1) / (1 + k^2)`. -/
theorem kergoodTerm_neg_one (k : ℕ) :
    kergoodTerm (-1) (-1) k = (2 * (k : ℝ) + 1) / (1 + (k : ℝ) ^ 2) := by
  rw [kergoodTerm_apply, Polynomial.legendre_eval_neg_one, mul_assoc, ← mul_pow]
  norm_num

private lemma one_div_le_kergood_diag (k : ℕ) :
    1 / (k : ℝ) ≤ (2 * (k : ℝ) + 1) / (1 + (k : ℝ) ^ 2) := by
  rcases k with _ | k
  · norm_num
  · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]

/-- The unweighted inverse-quadratic Legendre kernel series diverges at `(1, 1) ∈ [-1, 1]²`. -/
theorem not_summable_kergoodTerm_one : ¬ Summable (kergoodTerm 1 1) := by
  intro hsum
  have hharm : Summable (fun k : ℕ ↦ 1 / (k : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
    rw [kergoodTerm_one]
    exact one_div_le_kergood_diag k
  exact Real.not_summable_one_div_natCast hharm

/-- The unweighted inverse-quadratic Legendre kernel series diverges at `(-1, -1) ∈ [-1, 1]²`. -/
theorem not_summable_kergoodTerm_neg_one : ¬ Summable (kergoodTerm (-1) (-1)) := by
  intro hsum
  have hharm : Summable (fun k : ℕ ↦ 1 / (k : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
    rw [kergoodTerm_neg_one]
    exact one_div_le_kergood_diag k
  exact Real.not_summable_one_div_natCast hharm

/-- There exists a diagonal point in `[-1, 1]` where the unweighted inverse-quadratic Legendre
kernel series fails to converge. -/
theorem exists_mem_Icc_not_summable_kergoodTerm :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, ¬ Summable (kergoodTerm x x) :=
  ⟨1, by norm_num, not_summable_kergoodTerm_one⟩

end KergoodDivergence

/-! ### 2. Repaired Weighted Legendre Kernel and Infinite-Dimensional RKHS -/

section WeightedFeatureAndKernel

/-- Complex `ℓ²`-feature coordinate `√(w_k (2k + 1)) P_k(x)` at `x ∈ [-1, 1]`. -/
def weightedLegendreFeature (w : ℕ → ℝ) (x : Set.Icc (-1 : ℝ) 1) (k : ℕ) : ℂ :=
  ((Real.sqrt (w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval x.1 : ℝ) : ℂ)

/-- Definitional formula for `Papers.arxiv_2510_03510.weightedLegendreFeature`. -/
theorem weightedLegendreFeature_def (w : ℕ → ℝ) (x : Set.Icc (-1 : ℝ) 1) :
    weightedLegendreFeature w x = fun k ↦
      ((Real.sqrt (w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval x.1 : ℝ) : ℂ) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2510_03510.weightedLegendreFeature`. -/
@[simp]
theorem weightedLegendreFeature_apply (w : ℕ → ℝ) (x : Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    weightedLegendreFeature w x k =
      ((Real.sqrt (w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval x.1 : ℝ) : ℂ) :=
  rfl

/-- For every `x ∈ [-1, 1]`, `weightedLegendreFeature w x` belongs to `ℓ²(ℕ, ℂ)`. -/
theorem memℓp_weightedLegendreFeature {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (x : Set.Icc (-1 : ℝ) 1) :
    Memℓp (weightedLegendreFeature w x) 2 := by
  refine memℓp_gen ?_
  have hle (k : ℕ) :
      ‖weightedLegendreFeature w x k‖ ^ (2 : ENNReal).toReal ≤ w k * (2 * (k : ℝ) + 1) := by
    have hw_nn : 0 ≤ w k * (2 * (k : ℝ) + 1) := mul_nonneg (hw_pos k).le (by positivity)
    have hP : |(Polynomial.legendre k).eval x.1| ^ 2 ≤ 1 := by
      have h1 := Polynomial.abs_legendre_eval_le_one k x.2
      nlinarith [abs_nonneg ((Polynomial.legendre k).eval x.1)]
    rw [ENNReal.toReal_ofNat, Real.rpow_two, weightedLegendreFeature_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw_nn]
    exact (mul_le_mul_of_nonneg_left hP hw_nn).trans_eq (mul_one _)
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity) hle hw_sum

/-- The `ℓ²(ℕ, ℂ)` feature vector `weightedLegendreFeatureVec hw_pos hw_sum x` for
`x ∈ [-1, 1]`. -/
def weightedLegendreFeatureVec {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (x : Set.Icc (-1 : ℝ) 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨weightedLegendreFeature w x, memℓp_weightedLegendreFeature hw_pos hw_sum x⟩

/-- Coordinate formula for `Papers.arxiv_2510_03510.weightedLegendreFeatureVec`. -/
@[simp]
theorem weightedLegendreFeatureVec_apply {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (x : Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    weightedLegendreFeatureVec hw_pos hw_sum x k = weightedLegendreFeature w x k :=
  rfl

/-- Weighted Legendre reproducing kernel
`K_w(x, y) = ∑_{k=0}^∞ w_k (2k + 1) P_k(x) P_k(y)` on `[-1, 1] × [-1, 1]`. -/
def weightedLegendreKernel (w : ℕ → ℝ) (x y : Set.Icc (-1 : ℝ) 1) : ℂ :=
  ∑' k : ℕ,
    (((w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval x.1 *
      (Polynomial.legendre k).eval y.1 : ℝ) : ℂ)

/-- Definitional formula for `Papers.arxiv_2510_03510.weightedLegendreKernel`. -/
theorem weightedLegendreKernel_def (w : ℕ → ℝ) (x y : Set.Icc (-1 : ℝ) 1) :
    weightedLegendreKernel w x y =
      ∑' k : ℕ,
        (((w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval x.1 *
          (Polynomial.legendre k).eval y.1 : ℝ) : ℂ) :=
  rfl

/-- Absolute summability of the weighted Legendre kernel series on `[-1, 1] × [-1, 1]`. -/
theorem summable_norm_weightedLegendreKernelTerm {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (x y : Set.Icc (-1 : ℝ) 1) :
    Summable fun k : ℕ ↦
      ‖(((w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval x.1 *
        (Polynomial.legendre k).eval y.1 : ℝ) : ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hw_sum
  have hw_nn : 0 ≤ w k * (2 * (k : ℝ) + 1) := mul_nonneg (hw_pos k).le (by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw_nn]
  have hxy : |(Polynomial.legendre k).eval x.1| * |(Polynomial.legendre k).eval y.1| ≤ 1 := by
    calc
      |(Polynomial.legendre k).eval x.1| * |(Polynomial.legendre k).eval y.1|
          ≤ 1 * 1 := mul_le_mul (Polynomial.abs_legendre_eval_le_one k x.2)
            (Polynomial.abs_legendre_eval_le_one k y.2) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hxy hw_nn).trans_eq (mul_one _)

/-- Pointwise summability of the weighted Legendre kernel series on `[-1, 1] × [-1, 1]`. -/
theorem summable_weightedLegendreKernelTerm {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (x y : Set.Icc (-1 : ℝ) 1) :
    Summable fun k : ℕ ↦
      (((w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval x.1 *
        (Polynomial.legendre k).eval y.1 : ℝ) : ℂ) :=
  (summable_norm_weightedLegendreKernelTerm hw_pos hw_sum x y).of_norm

end WeightedFeatureAndKernel

section WeightedRKHS

/-- Infinite-dimensional weighted Legendre reproducing kernel Hilbert space on `[-1, 1]`
associated with weights `w : ℕ → ℝ` satisfying `w k > 0` and
`Summable (fun k ↦ w k * (2k + 1))`. -/
@[ext]
structure WeightedLegendreRKHS (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) where
  /-- Square-summable Legendre modal coordinate sequence in `ℓ²(ℕ, ℂ)`. -/
  coords : lp (fun _ : ℕ ↦ ℂ) 2
  /-- Weight-positivity witness coupling `w` and `hw_pos` into the structure type. -/
  pos_witness : ∀ k, 0 < w k := hw_pos
  /-- Weight-summability witness coupling `w` and `hw_sum` into the structure type. -/
  sum_witness : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1)) := hw_sum

variable {w : ℕ → ℝ} {hw_pos : ∀ k, 0 < w k}
  {hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))}

/-- Zero element of `WeightedLegendreRKHS`. -/
instance : Zero (WeightedLegendreRKHS w hw_pos hw_sum) := ⟨{ coords := 0 }⟩
/-- Addition in `WeightedLegendreRKHS`. -/
instance : Add (WeightedLegendreRKHS w hw_pos hw_sum) :=
  ⟨fun u v ↦ { coords := u.coords + v.coords }⟩
/-- Negation in `WeightedLegendreRKHS`. -/
instance : Neg (WeightedLegendreRKHS w hw_pos hw_sum) := ⟨fun u ↦ { coords := -u.coords }⟩
/-- Subtraction in `WeightedLegendreRKHS`. -/
instance : Sub (WeightedLegendreRKHS w hw_pos hw_sum) :=
  ⟨fun u v ↦ { coords := u.coords - v.coords }⟩
/-- Natural-number scalar multiplication in `WeightedLegendreRKHS`. -/
instance : SMul ℕ (WeightedLegendreRKHS w hw_pos hw_sum) :=
  ⟨fun n u ↦ { coords := n • u.coords }⟩
/-- Integer scalar multiplication in `WeightedLegendreRKHS`. -/
instance : SMul ℤ (WeightedLegendreRKHS w hw_pos hw_sum) :=
  ⟨fun n u ↦ { coords := n • u.coords }⟩
/-- Complex scalar multiplication in `WeightedLegendreRKHS`. -/
instance : SMul ℂ (WeightedLegendreRKHS w hw_pos hw_sum) :=
  ⟨fun a u ↦ { coords := a • u.coords }⟩

/-- Additive commutative group structure on `WeightedLegendreRKHS`. -/
instance : AddCommGroup (WeightedLegendreRKHS w hw_pos hw_sum) where
  add_assoc u v z := by ext1; exact add_assoc u.coords v.coords z.coords
  zero_add u := by ext1; exact zero_add u.coords
  add_zero u := by ext1; exact add_zero u.coords
  nsmul := (· • ·)
  nsmul_zero u := by ext1; exact zero_nsmul u.coords
  nsmul_succ n u := by ext1; exact succ_nsmul u.coords n
  zsmul := (· • ·)
  zsmul_zero' u := by ext1; exact zero_zsmul u.coords
  zsmul_succ' n u := by
    ext1
    exact (inferInstance : AddCommGroup (lp (fun _ : ℕ ↦ ℂ) 2)).zsmul_succ' n u.coords
  zsmul_neg' n u := by
    ext1
    exact (inferInstance : AddCommGroup (lp (fun _ : ℕ ↦ ℂ) 2)).zsmul_neg' n u.coords
  neg_add_cancel u := by ext1; exact neg_add_cancel u.coords
  add_comm u v := by ext1; exact add_comm u.coords v.coords
  sub_eq_add_neg u v := by ext1; exact sub_eq_add_neg u.coords v.coords

/-- Complex vector space structure on `WeightedLegendreRKHS`. -/
instance : Module ℂ (WeightedLegendreRKHS w hw_pos hw_sum) where
  one_smul u := by ext1; exact one_smul ℂ u.coords
  mul_smul a b u := by ext1; exact mul_smul a b u.coords
  smul_zero a := by ext1; exact smul_zero a
  smul_add a u v := by ext1; exact smul_add a u.coords v.coords
  add_smul a b u := by ext1; exact add_smul a b u.coords
  zero_smul u := by ext1; exact zero_smul ℂ u.coords

/-- Linear equivalence between `WeightedLegendreRKHS w hw_pos hw_sum` and `ℓ²(ℕ, ℂ)`. -/
def weightedLegendreCoordsLinearEquiv (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) :
    WeightedLegendreRKHS w hw_pos hw_sum ≃ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun := WeightedLegendreRKHS.coords
  invFun c := { coords := c }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Complex inner product on `WeightedLegendreRKHS`, induced from `ℓ²(ℕ, ℂ)`. -/
instance : Inner ℂ (WeightedLegendreRKHS w hw_pos hw_sum) where
  inner u v := ⟪u.coords, v.coords⟫_ℂ

/-- Definitional formula for the inner product on `WeightedLegendreRKHS`. -/
theorem weightedLegendreRKHS_inner_def (u v : WeightedLegendreRKHS w hw_pos hw_sum) :
    ⟪u, v⟫_ℂ = ⟪u.coords, v.coords⟫_ℂ :=
  rfl

/-- Normed additive commutative group structure on `WeightedLegendreRKHS`, induced from
`ℓ²(ℕ, ℂ)`. -/
instance : NormedAddCommGroup (WeightedLegendreRKHS w hw_pos hw_sum) :=
  NormedAddCommGroup.induced (WeightedLegendreRKHS w hw_pos hw_sum) (lp (fun _ : ℕ ↦ ℂ) 2)
    (weightedLegendreCoordsLinearEquiv w hw_pos hw_sum) (LinearEquiv.injective _)

/-- Normed space structure on `WeightedLegendreRKHS`, induced from `ℓ²(ℕ, ℂ)`. -/
instance : NormedSpace ℂ (WeightedLegendreRKHS w hw_pos hw_sum) where
  norm_smul_le a u := norm_smul_le a u.coords

/-- Complex inner product space structure on `WeightedLegendreRKHS`. -/
instance : InnerProductSpace ℂ (WeightedLegendreRKHS w hw_pos hw_sum) where
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.coords
  conj_inner_symm u v := inner_conj_symm u.coords v.coords
  add_left u v z := inner_add_left u.coords v.coords z.coords
  smul_left u v r := inner_smul_left u.coords v.coords r

/-- Linear isometric equivalence between `WeightedLegendreRKHS w hw_pos hw_sum` and `ℓ²(ℕ, ℂ)`. -/
def weightedLegendreCoordsEquiv (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) :
    WeightedLegendreRKHS w hw_pos hw_sum ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toLinearEquiv := weightedLegendreCoordsLinearEquiv w hw_pos hw_sum
  norm_map' _ := rfl

/-- Forward application of `Papers.arxiv_2510_03510.weightedLegendreCoordsEquiv`. -/
@[simp]
theorem weightedLegendreCoordsEquiv_apply (u : WeightedLegendreRKHS w hw_pos hw_sum) :
    weightedLegendreCoordsEquiv w hw_pos hw_sum u = u.coords :=
  rfl

/-- Inverse application of `Papers.arxiv_2510_03510.weightedLegendreCoordsEquiv`. -/
@[simp]
theorem weightedLegendreCoordsEquiv_symm_apply (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    (weightedLegendreCoordsEquiv w hw_pos hw_sum).symm c = { coords := c } :=
  rfl

/-- Completeness of `WeightedLegendreRKHS`, transferred via `weightedLegendreCoordsEquiv`. -/
instance : CompleteSpace (WeightedLegendreRKHS w hw_pos hw_sum) := by
  rw [completeSpace_iff_isComplete_range
      (weightedLegendreCoordsEquiv w hw_pos hw_sum).isometry.isUniformInducing,
    Set.range_eq_univ.mpr (weightedLegendreCoordsEquiv w hw_pos hw_sum).surjective]
  exact isComplete_univ

private lemma integral_weightedLegendreInner_mul_legendreOrthonormal
    (u : WeightedLegendreRKHS w hw_pos hw_sum) (m : ℕ) :
    ∫ t in (-1 : ℝ)..1,
        (if ht : t ∈ Set.Icc (-1 : ℝ) 1 then
          ⟪weightedLegendreFeatureVec hw_pos hw_sum ⟨t, ht⟩, u.coords⟫_ℂ
        else 0) * (legendreOrthonormal m t : ℂ) =
      u.coords m * (Real.sqrt (2 * w m) : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun k t ↦
    u.coords k *
      ((Real.sqrt (w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval t : ℝ) : ℂ) *
      (legendreOrthonormal m t : ℂ)
  let f : ℝ → ℂ := fun t ↦
    (if ht : t ∈ Set.Icc (-1 : ℝ) 1 then
      ⟪weightedLegendreFeatureVec hw_pos hw_sum ⟨t, ht⟩, u.coords⟫_ℂ
    else 0) * (legendreOrthonormal m t : ℂ)
  let b : ℕ → ℝ := fun k ↦
    ‖u.coords k‖ * Real.sqrt (w k * (2 * (k : ℝ) + 1)) * Real.sqrt ((2 * (m : ℝ) + 1) / 2)
  have hb_sum : Summable b := by
    have hmem : Memℓp (fun k ↦ (Real.sqrt (w k * (2 * (k : ℝ) + 1)) : ℂ)) 2 := by
      refine memℓp_gen ?_
      refine hw_sum.congr fun k ↦ ?_
      have hw_nn : 0 ≤ w k * (2 * (k : ℝ) + 1) := mul_nonneg (hw_pos k).le (by positivity)
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw_nn]
    let g : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨_, hmem⟩
    have hmul := (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) u.coords g).mul_right
      (Real.sqrt ((2 * (m : ℝ) + 1) / 2))
    refine hmul.congr fun k ↦ ?_
    change ‖u.coords k‖ * ‖(Real.sqrt (w k * (2 * (k : ℝ) + 1)) : ℂ)‖ *
        Real.sqrt ((2 * (m : ℝ) + 1) / 2) = b k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Set.uIoc (-1) 1)) :=
    (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hF_bound (k : ℕ) : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-1 : ℝ) 1 → ‖F k t‖ ≤ b k := by
    refine ae_of_all _ fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have hPk := Polynomial.abs_legendre_eval_le_one k ht_Icc
    have hPm := Polynomial.abs_legendre_eval_le_one m ht_Icc
    have hnorm : ‖F k t‖ =
        ‖u.coords k‖ *
          (Real.sqrt (w k * (2 * (k : ℝ) + 1)) * |(Polynomial.legendre k).eval t|) *
          (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * |(Polynomial.legendre m).eval t|) := by
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), legendreOrthonormal_apply]
    rw [hnorm]
    have h1 : Real.sqrt (w k * (2 * (k : ℝ) + 1)) * |(Polynomial.legendre k).eval t| ≤
        Real.sqrt (w k * (2 * (k : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left hPk (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    have h2 : Real.sqrt ((2 * (m : ℝ) + 1) / 2) * |(Polynomial.legendre m).eval t| ≤
        Real.sqrt ((2 * (m : ℝ) + 1) / 2) :=
      (mul_le_mul_of_nonneg_left hPm (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
      (by positivity) (by positivity)
  have h_lim : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-1 : ℝ) 1 → HasSum (fun k ↦ F k t) (f t) := by
    refine ae_of_all _ fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    simp only [f, ht_Icc, ↓reduceDIte]
    have hinner := (lp.hasSum_inner (weightedLegendreFeatureVec hw_pos hw_sum ⟨t, ht_Icc⟩)
      u.coords).mul_right (legendreOrthonormal m t : ℂ)
    refine hinner.congr_fun fun k ↦ ?_
    simp only [F, weightedLegendreFeatureVec_apply, weightedLegendreFeature_apply,
      RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ b k) hF_meas hF_bound (ae_of_all _ fun _ _ ↦ hb_sum)
    intervalIntegrable_const h_lim
  have hterm (k : ℕ) :
      ∫ t in (-1 : ℝ)..1, F k t =
        if k = m then u.coords m * (Real.sqrt (2 * w m) : ℂ) else 0 := by
    have hsqrt : Real.sqrt (w k * (2 * (k : ℝ) + 1)) =
        Real.sqrt (2 * w k) * Real.sqrt ((2 * (k : ℝ) + 1) / 2) := by
      rw [← Real.sqrt_mul (by linarith [hw_pos k])]
      congr 1
      ring
    have heq : F k = fun t ↦ (u.coords k * (Real.sqrt (2 * w k) : ℂ)) *
        ((legendreOrthonormal k t * legendreOrthonormal m t : ℝ) : ℂ) := by
      ext t
      simp only [F, legendreOrthonormal_apply, hsqrt, Complex.ofReal_mul]
      ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_legendreOrthonormal_mul k m]
    split_ifs with hkm
    · subst hkm; simp
    · simp
  simp_rw [hterm] at hsum_int
  exact hsum_int.unique (hasSum_ite_eq m (u.coords m * (Real.sqrt (2 * w m) : ℂ)))

/-- Genuine reproducing kernel Hilbert space structure on `WeightedLegendreRKHS w hw_pos hw_sum`
over `Set.Icc (-1 : ℝ) 1`, with continuous point evaluation
`u ↦ fun x ↦ ⟪weightedLegendreFeatureVec hw_pos hw_sum x, u.coords⟫_ℂ`. -/
instance instRKHSWeightedLegendreRKHS :
    RKHS ℂ (WeightedLegendreRKHS w hw_pos hw_sum) (Set.Icc (-1 : ℝ) 1) ℂ where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    innerSL ℂ ({ coords := weightedLegendreFeatureVec hw_pos hw_sum x } :
      WeightedLegendreRKHS w hw_pos hw_sum)
  coeCLM_injective u v huv := by
    have hsub : ∀ x : Set.Icc (-1 : ℝ) 1,
        ⟪weightedLegendreFeatureVec hw_pos hw_sum x, (u - v).coords⟫_ℂ = 0 := fun x ↦ by
      have hx := congrFun huv x
      change ⟪weightedLegendreFeatureVec hw_pos hw_sum x, u.coords⟫_ℂ =
          ⟪weightedLegendreFeatureVec hw_pos hw_sum x, v.coords⟫_ℂ at hx
      change ⟪weightedLegendreFeatureVec hw_pos hw_sum x, u.coords - v.coords⟫_ℂ = 0
      rw [inner_sub_right, hx, sub_self]
    have hcoords : (u - v).coords = 0 := by
      ext m
      have hint := integral_weightedLegendreInner_mul_legendreOrthonormal (u - v) m
      have hzero : (fun t : ℝ ↦
          (if ht : t ∈ Set.Icc (-1 : ℝ) 1 then
            ⟪weightedLegendreFeatureVec hw_pos hw_sum ⟨t, ht⟩, (u - v).coords⟫_ℂ
          else 0) * (legendreOrthonormal m t : ℂ)) = fun _ ↦ 0 := by
        ext t
        split_ifs with ht
        · rw [hsub ⟨t, ht⟩, zero_mul]
        · simp
      rw [hzero] at hint
      simp only [intervalIntegral.integral_zero] at hint
      have hsq_ne : (Real.sqrt (2 * w m) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by linarith [hw_pos m])).ne'
      exact (mul_eq_zero.mp hint.symm).resolve_right hsq_ne
    have huv0 : u - v = 0 := WeightedLegendreRKHS.ext hcoords
    exact sub_eq_zero.mp huv0

/-- Inner-product formula for pointwise evaluation in `WeightedLegendreRKHS`. -/
theorem weightedLegendreRKHS_apply_inner (u : WeightedLegendreRKHS w hw_pos hw_sum)
    (x : Set.Icc (-1 : ℝ) 1) :
    u x = ⟪weightedLegendreFeatureVec hw_pos hw_sum x, u.coords⟫_ℂ := by
  rfl

/-- Series evaluation formula for an element of `WeightedLegendreRKHS` at `x ∈ [-1, 1]`. -/
theorem weightedLegendreRKHS_apply (u : WeightedLegendreRKHS w hw_pos hw_sum)
    (x : Set.Icc (-1 : ℝ) 1) :
    u x = ∑' k : ℕ, u.coords k * weightedLegendreFeature w x k := by
  rw [weightedLegendreRKHS_apply_inner, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [weightedLegendreFeatureVec_apply, weightedLegendreFeature_apply,
    RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-- Modal $L^2([-1, 1])$ inner product of `u : WeightedLegendreRKHS w hw_pos hw_sum` with
`legendreOrthonormal m` equals `u.coords m * √(2 * w m)`. -/
theorem integral_weightedLegendreRKHS_mul_legendreOrthonormal
    (u : WeightedLegendreRKHS w hw_pos hw_sum) (m : ℕ) :
    ∫ t in (-1 : ℝ)..1,
        (if ht : t ∈ Set.Icc (-1 : ℝ) 1 then u ⟨t, ht⟩ else 0) *
          (legendreOrthonormal m t : ℂ) =
      u.coords m * (Real.sqrt (2 * w m) : ℂ) := by
  simpa only [weightedLegendreRKHS_apply_inner] using
    integral_weightedLegendreInner_mul_legendreOrthonormal u m

/-- The scalar reproducing kernel section `RKHS.kerFun` at `x ∈ [-1, 1]` is represented by
`weightedLegendreFeatureVec hw_pos hw_sum x`. -/
@[simp]
theorem kerFun_weightedLegendreRKHS_one (x : Set.Icc (-1 : ℝ) 1) :
    RKHS.kerFun (WeightedLegendreRKHS w hw_pos hw_sum) x 1 =
      { coords := weightedLegendreFeatureVec hw_pos hw_sum x } := by
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, weightedLegendreRKHS_apply_inner]
  rfl

/-- Reproducing kernel formula: `RKHS.kernel (WeightedLegendreRKHS w hw_pos hw_sum) x y 1`
equals `weightedLegendreKernel w x y`. -/
theorem kernel_weightedLegendreRKHS_eq (x y : Set.Icc (-1 : ℝ) 1) :
    RKHS.kernel (WeightedLegendreRKHS w hw_pos hw_sum) x y 1 = weightedLegendreKernel w x y := by
  rw [← RKHS.kerFun_apply, kerFun_weightedLegendreRKHS_one, weightedLegendreRKHS_apply_inner,
    lp.inner_eq_tsum, weightedLegendreKernel_def]
  refine tsum_congr fun k ↦ ?_
  have hw_nn : 0 ≤ w k * (2 * (k : ℝ) + 1) := mul_nonneg (hw_pos k).le (by positivity)
  simp only [weightedLegendreFeatureVec_apply, weightedLegendreFeature_apply, RCLike.inner_apply,
    Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  calc
    Real.sqrt (w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval y.1 *
        (Real.sqrt (w k * (2 * (k : ℝ) + 1)) * (Polynomial.legendre k).eval x.1) =
      (Real.sqrt (w k * (2 * (k : ℝ) + 1)) * Real.sqrt (w k * (2 * (k : ℝ) + 1))) *
        (Polynomial.legendre k).eval x.1 * (Polynomial.legendre k).eval y.1 := by ring
    _ = w k * (2 * (k : ℝ) + 1) * (Polynomial.legendre k).eval x.1 *
        (Polynomial.legendre k).eval y.1 := by rw [Real.mul_self_sqrt hw_nn]

/-- By Aronszajn's theorem (`TauCeti.posSemidef_of_scalar_rkhs_kernel_eq`), the weighted Legendre
kernel `weightedLegendreKernel w` is positive semidefinite on `Set.Icc (-1 : ℝ) 1`. -/
theorem posSemidef_weightedLegendreKernel (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) :
    Matrix.PosSemidef (fun x y : Set.Icc (-1 : ℝ) 1 ↦ weightedLegendreKernel w x y) :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq
    (kernel_weightedLegendreRKHS_eq (w := w) (hw_pos := hw_pos) (hw_sum := hw_sum))).1

/-- Aronszajn uniqueness / canonical realization equivalence: `WeightedLegendreRKHS w hw_pos hw_sum`
is linearly isometrically equivalent (preserving functions on `[-1, 1]`) to Mathlib's canonical
RKHS `RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (weightedLegendreKernel w))`. -/
theorem exists_linearIsometryEquiv_ofKernel_weightedLegendreRKHS (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) :
    let _ : Fact
        (TauCeti.positiveDefiniteKernelOperator (weightedLegendreKernel w)).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
        (posSemidef_weightedLegendreKernel w hw_pos hw_sum)⟩
    ∃ U : WeightedLegendreRKHS w hw_pos hw_sum ≃ₗᵢ[ℂ]
        RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (weightedLegendreKernel w)),
      ∀ f x, U f x = f x := by
  let _ : Fact
      (TauCeti.positiveDefiniteKernelOperator (weightedLegendreKernel w)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
      (posSemidef_weightedLegendreKernel w hw_pos hw_sum)⟩
  have hinner :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq
      (kernel_weightedLegendreRKHS_eq (w := w) (hw_pos := hw_pos) (hw_sum := hw_sum))).2
  have hker :
      RKHS.kernel (WeightedLegendreRKHS w hw_pos hw_sum) =
        RKHS.kernel
          (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (weightedLegendreKernel w))) := by
    refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext_ring ?_
    rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one,
      ← hinner x y, ← inner_conj_symm, ← RKHS.kernel_inner, RCLike.inner_apply, one_mul,
      starRingEnd_self_apply]
  exact RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq.mpr hker

/-- The `k`-th orthonormal basis vector `e_k` in `WeightedLegendreRKHS w hw_pos hw_sum`. -/
def weightedLegendreBasisVec (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (k : ℕ) :
    WeightedLegendreRKHS w hw_pos hw_sum :=
  { coords := lp.single 2 k (1 : ℂ) }

/-- Pointwise evaluation of `weightedLegendreBasisVec` gives
`√(w k * (2k + 1)) * P_k(x)`. -/
@[simp]
theorem weightedLegendreBasisVec_apply (k : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    weightedLegendreBasisVec w hw_pos hw_sum k x = weightedLegendreFeature w x k := by
  rw [weightedLegendreRKHS_apply_inner]
  change ⟪weightedLegendreFeatureVec hw_pos hw_sum x, lp.single 2 k (1 : ℂ)⟫_ℂ =
    weightedLegendreFeature w x k
  rw [lp.inner_single_right, weightedLegendreFeatureVec_apply, weightedLegendreFeature_apply,
    RCLike.inner_apply, Complex.conj_ofReal, one_mul]

/-- The family `weightedLegendreBasisVec w hw_pos hw_sum : ℕ → WeightedLegendreRKHS ...` is
orthonormal over `ℂ`. -/
theorem orthonormal_weightedLegendreBasisVec :
    Orthonormal ℂ (weightedLegendreBasisVec w hw_pos hw_sum) := by
  rw [orthonormal_iff_ite]
  intro m k
  rw [weightedLegendreRKHS_inner_def]
  change ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ),
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)⟫_ℂ = if m = k then 1 else 0
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply, RCLike.inner_apply, map_one, mul_one]

/-- `WeightedLegendreRKHS w hw_pos hw_sum` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_weightedLegendreRKHS (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) :
    ¬ FiniteDimensional ℂ (WeightedLegendreRKHS w hw_pos hw_sum) := by
  intro hfin
  let n := Module.finrank ℂ (WeightedLegendreRKHS w hw_pos hw_sum)
  have hlin : LinearIndependent ℂ
      (fun i : Fin (n + 1) ↦ weightedLegendreBasisVec w hw_pos hw_sum i.1) :=
    (orthonormal_weightedLegendreBasisVec (w := w) (hw_pos := hw_pos) (hw_sum := hw_sum)).comp
      Fin.val Fin.val_injective |>.linearIndependent
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Every complex polynomial `p : Polynomial ℂ` belongs to `WeightedLegendreRKHS w hw_pos hw_sum`
as a function on `[-1, 1]`. -/
theorem exists_weightedLegendreRKHS_eq_poly (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (p : Polynomial ℂ) :
    ∃ u : WeightedLegendreRKHS w hw_pos hw_sum,
      ∀ x : Set.Icc (-1 : ℝ) 1, u x = p.eval (x.1 : ℂ) := by
  let n : ℕ := p.natDegree + 1
  let pRe : Polynomial ℝ :=
    ∑ i ∈ Finset.range n, Polynomial.C (p.coeff i).re * Polynomial.X ^ i
  let pIm : Polynomial ℝ :=
    ∑ i ∈ Finset.range n, Polynomial.C (p.coeff i).im * Polynomial.X ^ i
  have hdeg_le (f : ℕ → ℝ) :
      (∑ i ∈ Finset.range n, Polynomial.C (f i) * Polynomial.X ^ i).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < n)).mpr fun i hi ↦ ?_
    have h1 : (Polynomial.C (f i) * Polynomial.X ^ i).degree ≤ (i : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans (by
        simpa using add_le_add (Polynomial.degree_C_le (a := f i))
          (Polynomial.degree_X_pow_le (R := ℝ) i))
    exact h1.trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  obtain ⟨cRe, hcRe⟩ := Polynomial.exists_eq_sum_legendre (hdeg_le fun i ↦ (p.coeff i).re)
  obtain ⟨cIm, hcIm⟩ := Polynomial.exists_eq_sum_legendre (hdeg_le fun i ↦ (p.coeff i).im)
  let c : ℕ → ℂ := fun k ↦ ((cRe k : ℝ) : ℂ) + Complex.I * ((cIm k : ℝ) : ℂ)
  let u : WeightedLegendreRKHS w hw_pos hw_sum :=
    ∑ k ∈ Finset.range n,
      (c k / (Real.sqrt (w k * (2 * (k : ℝ) + 1)) : ℂ)) •
        weightedLegendreBasisVec w hw_pos hw_sum k
  refine ⟨u, fun x ↦ ?_⟩
  have heval_u :
      u x = ∑ k ∈ Finset.range n, c k * Complex.ofReal ((Polynomial.legendre k).eval x.1) := by
    have heval : u x = ∑ k ∈ Finset.range n,
        (c k / (Real.sqrt (w k * (2 * (k : ℝ) + 1)) : ℂ)) *
          weightedLegendreBasisVec w hw_pos hw_sum k x := by
      rw [← RKHS.eval_apply]
      dsimp only [u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, RKHS.eval_apply, smul_eq_mul]
    rw [heval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedLegendreBasisVec_apply, weightedLegendreFeature_apply, Complex.ofReal_mul]
    have hsqrt_ne : (Real.sqrt (w k * (2 * (k : ℝ) + 1)) : ℂ) ≠ 0 := by
      have hw2 : 0 < w k * (2 * (k : ℝ) + 1) := mul_pos (hw_pos k) (by positivity)
      exact_mod_cast (Real.sqrt_pos.mpr hw2).ne'
    field_simp [hsqrt_ne]
  have heval_sum (q : Polynomial ℝ) (d : ℕ → ℝ)
      (hq : q = ∑ k ∈ Finset.range n, Polynomial.C (d k) * Polynomial.legendre k) :
      q.eval x.1 = ∑ k ∈ Finset.range n, d k * (Polynomial.legendre k).eval x.1 := by
    rw [hq, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  have hp_split :
      p.eval (x.1 : ℂ) =
        Complex.ofReal (pRe.eval x.1) + Complex.I * Complex.ofReal (pIm.eval x.1) := by
    rw [p.eval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
    have hre_ev : pRe.eval x.1 = ∑ i ∈ Finset.range n, (p.coeff i).re * x.1 ^ i := by
      dsimp only [pRe]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    have him_ev : pIm.eval x.1 = ∑ i ∈ Finset.range n, (p.coeff i).im * x.1 ^ i := by
      dsimp only [pIm]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    rw [hre_ev, him_ev]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : p.coeff i = ((p.coeff i).re : ℂ) + Complex.I * ((p.coeff i).im : ℂ) := by
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im (p.coeff i)).symm
    calc
      p.coeff i * (x.1 : ℂ) ^ i =
          (((p.coeff i).re : ℂ) + Complex.I * ((p.coeff i).im : ℂ)) * (x.1 : ℂ) ^ i := by
        rw [← hsplit]
      _ = ((p.coeff i).re : ℂ) * (x.1 : ℂ) ^ i +
          Complex.I * (((p.coeff i).im : ℂ) * (x.1 : ℂ) ^ i) := by ring
  rw [heval_u, hp_split, heval_sum pRe cRe hcRe, heval_sum pIm cIm hcIm]
  simp only [c, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The scaled monomial `x ↦ ((x.1 : ℂ) / (C : ℂ)) ^ m` as a vector in
`WeightedLegendreRKHS w hw_pos hw_sum` for any `m : ℕ` and `C : ℝ`. -/
def weightedMonomialVec (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (C : ℝ) (m : ℕ) :
    WeightedLegendreRKHS w hw_pos hw_sum :=
  Classical.choose (exists_weightedLegendreRKHS_eq_poly w hw_pos hw_sum
    ((Polynomial.C ((C : ℂ)⁻¹) * Polynomial.X) ^ m))

/-- Pointwise evaluation of `weightedMonomialVec w hw_pos hw_sum C m` at `x ∈ [-1, 1]` equals
`((x.1 : ℂ) / (C : ℂ)) ^ m` for every `m : ℕ`. -/
@[simp]
theorem weightedMonomialVec_apply (C : ℝ) (m : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    weightedMonomialVec w hw_pos hw_sum C m x = ((x.1 : ℂ) / (C : ℂ)) ^ m := by
  have hspec := Classical.choose_spec (exists_weightedLegendreRKHS_eq_poly w hw_pos hw_sum
    ((Polynomial.C ((C : ℂ)⁻¹) * Polynomial.X) ^ m)) x
  simpa only [weightedMonomialVec, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, div_eq_inv_mul] using hspec

/-- Exact inner-product evaluation of `rkhsPronySignal c nodes` against
`weightedMonomialVec w hw_pos hw_sum C m` in `WeightedLegendreRKHS` for every `m : ℕ`. -/
theorem eval_weightedLegendreRKHS_signal {M : ℕ} (c : Fin M → ℂ)
    (nodes : Fin M → Set.Icc (-1 : ℝ) 1) (C : ℝ) (m : ℕ) :
    ⟪weightedMonomialVec w hw_pos hw_sum C m,
        rkhsPronySignal (H := WeightedLegendreRKHS w hw_pos hw_sum) c nodes⟫_ℂ =
      ∑ k : Fin M, c k * ((nodes k).1 / C : ℂ) ^ m := by
  rw [rkhsPronySignal_def, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply, one_mul,
    weightedMonomialVec_apply, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.conj_ofReal]

/-- Alias of `weightedMonomialVec` representing `x ↦ ((x.1 : ℂ) / (C : ℂ)) ^ m` as a vector in
`WeightedLegendreRKHS w hw_pos hw_sum` for any `m : ℕ` and `C : ℝ`. -/
abbrev weightedLegendreRKHS_monomialVec (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) (C : ℝ) (m : ℕ) :
    WeightedLegendreRKHS w hw_pos hw_sum :=
  weightedMonomialVec w hw_pos hw_sum C m

/-- Pointwise evaluation of `weightedLegendreRKHS_monomialVec w hw_pos hw_sum C m` at
`x ∈ [-1, 1]` equals `((x.1 : ℂ) / (C : ℂ)) ^ m`. -/
theorem weightedLegendreRKHS_monomialVec_apply (C : ℝ) (m : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    weightedLegendreRKHS_monomialVec w hw_pos hw_sum C m x = ((x.1 : ℂ) / (C : ℂ)) ^ m :=
  weightedMonomialVec_apply C m x

/-- Applying `rkhsEvalFunctional (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) m` to
`rkhsPronySignal c nodes` in `WeightedLegendreRKHS` recovers
`∑ k, c k * ((nodes k).1 / C : ℂ) ^ m`. -/
theorem rkhsEvalFunctional_weightedLegendreRKHS_signal {M : ℕ} (c : Fin M → ℂ)
    (nodes : Fin M → Set.Icc (-1 : ℝ) 1) (C : ℝ) (m : ℕ) :
    rkhsEvalFunctional (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) m
        (rkhsPronySignal (H := WeightedLegendreRKHS w hw_pos hw_sum) c nodes) =
      ∑ k : Fin M, c k * ((nodes k).1 / C : ℂ) ^ m :=
  eval_weightedLegendreRKHS_signal c nodes C m

/-- Any finite injective tuple of nodes in `[-1, 1]` yields `ℂ`-linearly independent reproducing
kernel sections in `WeightedLegendreRKHS w hw_pos hw_sum`. -/
theorem linearIndependent_kerFun_weightedLegendreRKHS (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1)))
    {M : ℕ} {nodes : Fin M → Set.Icc (-1 : ℝ) 1} (hinj : Function.Injective nodes) :
    LinearIndependent ℂ
      (fun k : Fin M ↦ RKHS.kerFun (WeightedLegendreRKHS w hw_pos hw_sum) (nodes k) 1) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let qPoly : Polynomial ℂ :=
    ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C ((nodes i).1 : ℂ))
  obtain ⟨u, hu⟩ := exists_weightedLegendreRKHS_eq_poly w hw_pos hw_sum qPoly
  have hzero :
      ⟪∑ k : Fin M, a k • RKHS.kerFun (WeightedLegendreRKHS w hw_pos hw_sum) (nodes k) 1,
        u⟫_ℂ = 0 := by
    rw [ha, inner_zero_left]
  rw [sum_inner] at hzero
  have hterm_eq (k : Fin M) :
      ⟪a k • RKHS.kerFun (WeightedLegendreRKHS w hw_pos hw_sum) (nodes k) 1, u⟫_ℂ =
        starRingEnd ℂ (a k) * qPoly.eval ((nodes k).1 : ℂ) := by
    rw [inner_smul_left, RKHS.kerFun_inner, RCLike.inner_apply, RingHom.map_one, mul_one,
      hu (nodes k)]
  simp_rw [hterm_eq] at hzero
  have hcollapse :
      ∑ k : Fin M, starRingEnd ℂ (a k) * qPoly.eval ((nodes k).1 : ℂ) =
        starRingEnd ℂ (a j) * qPoly.eval ((nodes j).1 : ℂ) := by
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
    have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    have hq0 : qPoly.eval ((nodes k).1 : ℂ) = 0 := by
      simp only [qPoly, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hq0, mul_zero]
  rw [hcollapse] at hzero
  have hqne : qPoly.eval ((nodes j).1 : ℂ) ≠ 0 := by
    simp only [qPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_ne_zero_iff]
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    exact sub_ne_zero.mpr fun heq ↦
      hij (hinj (Subtype.ext (Complex.ofReal_injective heq.symm)))
  exact (starRingEnd ℂ).injective
    (by simpa using (mul_eq_zero.mp hzero).resolve_right hqne)

/-- Exponential-dual moment identity on the kernel-section subspace of `WeightedLegendreRKHS`:
evaluating `ℱ m := (rkhsEvalFunctional (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) m)`
restricted to `Submodule.span ℂ (Set.range v)` (`v k := RKHS.kerFun ... (nodes k) 1`) on
`∑ k, c k • ⟨v k, _⟩` gives `∑ k, c k * (((nodes k).1 : ℂ) / (C : ℂ)) ^ m`, matching
`isAdmissibleEvalScheme_of_expDual` and `pronbern_and_tmTriangular_full_recovery`. -/
theorem rkhsEvalScheme_expDual_eq (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) {M : ℕ}
    (nodes : Fin M → Set.Icc (-1 : ℝ) 1) (C : ℝ) :
    let v : Fin M → WeightedLegendreRKHS w hw_pos hw_sum :=
      fun k ↦ RKHS.kerFun (WeightedLegendreRKHS w hw_pos hw_sum) (nodes k) 1
    let ℱ : ℕ → Submodule.span ℂ (Set.range v) →ₗ[ℂ] ℂ := fun m ↦
      (rkhsEvalFunctional
        (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) m).toLinearMap.comp
          (Submodule.span ℂ (Set.range v)).subtype
    ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • (⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩ :
          Submodule.span ℂ (Set.range v))) =
        ∑ k : Fin M, c k * (((nodes k).1 : ℂ) / (C : ℂ)) ^ m := by
  intro v ℱ m c
  have hsig :
      ((∑ k : Fin M, c k • (⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩ :
          Submodule.span ℂ (Set.range v)) : Submodule.span ℂ (Set.range v)) :
        WeightedLegendreRKHS w hw_pos hw_sum) =
        rkhsPronySignal (H := WeightedLegendreRKHS w hw_pos hw_sum) c nodes := by
    simp [v, rkhsPronySignal_def]
  change rkhsEvalFunctional (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) m
      ((∑ k : Fin M, c k • (⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩ :
          Submodule.span ℂ (Set.range v)) : Submodule.span ℂ (Set.range v)) :
        WeightedLegendreRKHS w hw_pos hw_sum) =
    ∑ k : Fin M, c k * (((nodes k).1 : ℂ) / (C : ℂ)) ^ m
  rw [hsig, rkhsEvalFunctional_weightedLegendreRKHS_signal]

end WeightedRKHS

/-! ### 3. End-to-End Section 5.3 Prony and Bernoulli Recovery on `WeightedLegendreRKHS` -/

section PronyBernoulliRecovery

/-- For `x ∈ [-1, 1]` and `1 < C`, the scaled real node `(x.1 : ℂ) / (C : ℂ)` lies strictly inside
the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem weightedLegendre_scaledNode_mem_ball (x : Set.Icc (-1 : ℝ) 1) {C : ℝ} (hC : 1 < C) :
    ((x.1 : ℂ) / (C : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ C), div_lt_one (by linarith)]
  exact (abs_le.mpr x.2).trans_lt hC

/-- Admissibility of the scaled-monomial evaluation scheme on `WeightedLegendreRKHS` for any
injective finite tuple of nodes in `[-1, 1]` and nonzero scale `C : ℝ`. -/
theorem isAdmissibleEvalScheme_weightedLegendreRKHS (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) {M : ℕ}
    {nodes : Fin M → Set.Icc (-1 : ℝ) 1} (hinj : Function.Injective nodes)
    {C : ℝ} (hC : C ≠ 0) :
    let v : Fin M → WeightedLegendreRKHS w hw_pos hw_sum :=
      fun k ↦ RKHS.kerFun (WeightedLegendreRKHS w hw_pos hw_sum) (nodes k) 1
    let ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ := fun m ↦
      (rkhsEvalFunctional
        (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) m).toLinearMap.comp
          (signalSpace v).subtype
    IsAdmissibleEvalScheme v ℱ := by
  intro v ℱ N hMN
  let E := evalMatrix v ℱ N
  let ETop := E.submatrix (Fin.castLE hMN) id
  let ρ : Fin M → ℂ := fun k ↦ ((nodes k).1 : ℂ) / (C : ℂ)
  have hℱ_atom : ∀ (m : ℕ) (k : Fin M), ℱ m (atom v k) = (ρ k) ^ m := by
    intro m k
    classical
    have h1 := rkhsEvalScheme_expDual_eq w hw_pos hw_sum nodes C m (Pi.single k (1 : ℂ))
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
          (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)] at h1
    rw [show atom v k = ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩ from atom_def v k]
    simpa [v, ℱ, ρ] using h1
  have hETop : ETop = (Matrix.vandermonde ρ)ᵀ := by
    ext i k
    simp [ETop, E, evalMatrix_apply, hℱ_atom i.1 k, Matrix.vandermonde_apply]
  have hρ_inj : Function.Injective ρ := by
    intro i j hij
    have hC0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC
    exact hinj (Subtype.ext (Complex.ofReal_injective ((div_left_inj₀ hC0).mp hij)))
  have hdet : ETop.det ≠ 0 := by
    rw [hETop, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hρ_inj
  have hrankTop : ETop.rank = M := by simpa using Matrix.rank_of_det_ne_zero hdet
  refine le_antisymm E.rank_le_width ?_
  conv_lhs => rw [← hrankTop]
  exact Matrix.rank_submatrix_le E (Fin.castLE hMN) id

/-- Identification of the `zTransform` of the scaled-monomial moment sequence in
`WeightedLegendreRKHS` with the `HardySpace` rational transfer function
`G := rationalTransfer c ρ hρ` (`ρ k := (nodes k).1 / C`) on `Metric.closedBall 0 1`. -/
theorem zTransform_weightedLegendreRKHS_signal (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) {M : ℕ}
    (c : Fin M → ℂ) (nodes : Fin M → Set.Icc (-1 : ℝ) 1) {C : ℝ} (hC : 1 < C) :
    let ρ : Fin M → ℂ := fun k ↦ ((nodes k).1 : ℂ) / (C : ℂ)
    let hρ : ∀ k : Fin M, ρ k ∈ Metric.ball (0 : ℂ) 1 :=
      fun k ↦ weightedLegendre_scaledNode_mem_ball (nodes k) hC
    let G : TauCeti.HardySpace := rationalTransfer c ρ hρ
    G ∈ TauCeti.modelSpace ρ hρ ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        G.diskFunction z =
          zTransform (fun m : ℕ ↦
            rkhsEvalFunctional (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) m
              (rkhsPronySignal (H := WeightedLegendreRKHS w hw_pos hw_sum) c nodes)) z := by
  intro ρ hρ G
  refine ⟨rationalTransfer_mem_modelSpace c ρ hρ, fun z hz ↦ ?_⟩
  rw [diskFunction_rationalTransfer c ρ hρ hz, ← zTransform_exponentialImpulse_eq c ρ hρ hz]
  congr 1
  ext m
  rw [rkhsEvalFunctional_weightedLegendreRKHS_signal, exponentialImpulse_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconj : starRingEnd ℂ (ρ k) = ρ k := by
    simp only [ρ, map_div₀, Complex.conj_ofReal]
  rw [hconj]

private lemma det_tmTriangular_ne_zero_of_injective {M : ℕ} {lam : Fin M → ℂ}
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective lam) :
    (tmTriangular lam hlam).det ≠ 0 := by
  rw [det_tmTriangular, Finset.prod_ne_zero_iff]
  intro n _
  have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hlam n))
  have hsq : (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
  refine mul_ne_zero ?_ hsq
  rw [ne_eq, map_eq_zero, Complex.finiteBlaschkeProd_apply, Finset.prod_eq_zero_iff]
  rintro ⟨j, -, hj⟩
  rw [Complex.blaschkeFactor_def, div_eq_zero_iff, sub_eq_zero] at hj
  rcases hj with heq | hden
  · have hidx : (⟨j.1, j.2.trans n.2⟩ : Fin M) = n := hinj heq.symm
    have hval : j.1 = n.1 := congrArg Fin.val hidx
    omega
  · exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hlam n) (hlam _) hden

/-- Generalized Bernoulli convergence rate and nonlinear parameter recovery for `2 ≤ M` on
`WeightedLegendreRKHS`: whenever `ρ i₀ = (nodes i₀).1 / C` is `B_a`-dominant with `c i₀ ≠ 0`,
`G := rationalTransfer c ρ hρ` matches the `zTransform` of the monomial evaluation scheme on
`rkhsPronySignal c nodes` and `C * bernMobiusInv` applied to the generalized Bernoulli ratios of `G`
converges at rate `O((bernRate a ρ i₀)^k)` to `((nodes i₀).1 : ℂ)`, uniquely identifying
`nodes i₀` and `i₀`. -/
theorem weightedLegendreRKHS_gbern_recover (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) {M : ℕ} (hM : 2 ≤ M)
    (c : Fin M → ℂ) (nodes : Fin M → Set.Icc (-1 : ℝ) 1) (hinj : Function.Injective nodes)
    {C : ℝ} (hC : 1 < C) {i₀ : Fin M} (hc0 : c i₀ ≠ 0) {p : ℕ} (hp : 0 < p)
    (a : Fin p → ℂ) (ha : ∀ j : Fin p, a j ∈ Metric.ball (0 : ℂ) 1)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k : Fin M ↦ ((nodes k).1 : ℂ) / (C : ℂ)) i₀)
    (n : ℕ) :
    let ρ : Fin M → ℂ := fun k ↦ ((nodes k).1 : ℂ) / (C : ℂ)
    let hρ : ∀ k : Fin M, ρ k ∈ Metric.ball (0 : ℂ) 1 :=
      fun k ↦ weightedLegendre_scaledNode_mem_ball (nodes k) hC
    let G : TauCeti.HardySpace := rationalTransfer c ρ hρ
    let aPer := TauCeti.periodicSeq hp a
    let haPer := TauCeti.periodicSeq_mem_ball hp ha
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      G.diskFunction z =
        zTransform (fun m : ℕ ↦
          rkhsEvalFunctional (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) m
            (rkhsPronySignal (H := WeightedLegendreRKHS w hw_pos hw_sum) c nodes)) z) ∧
      (0 ≤ bernRate a ρ i₀ ∧ bernRate a ρ i₀ < 1) ∧
      (∃ K_err : ℝ, 0 ≤ K_err ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
        tmCoeff aPer haPer G (n + k * p) ≠ 0 ∧
        ‖bernRatio aPer haPer G n p k -
          starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer (n + 1)).diskFunction (ρ i₀)) /
          starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer n).diskFunction (ρ i₀))‖ ≤
          K_err * (bernRate a ρ i₀) ^ k) ∧
      Tendsto (fun k ↦ (C : ℂ) * bernMobiusInv aPer n (bernRatio aPer haPer G n p k))
        atTop (𝓝 ((nodes i₀).1 : ℂ)) ∧
      (∀ j : Fin M, ((nodes j).1 : ℂ) = ((nodes i₀).1 : ℂ) → nodes j = nodes i₀ ∧ j = i₀) ∧
      (∀ j : Fin M,
        Tendsto (fun k ↦ (C : ℂ) * bernMobiusInv aPer n (bernRatio aPer haPer G n p k))
          atTop (𝓝 ((nodes j).1 : ℂ)) → nodes j = nodes i₀ ∧ j = i₀) := by
  intro ρ hρ G aPer haPer
  have hdisk := (zTransform_weightedLegendreRKHS_signal w hw_pos hw_sum c nodes hC).2
  have hG : G = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨ρ k, hρ k⟩ :=
    rationalTransfer_eq_sum_reproducingKernel c ρ hρ
  have hrate := gbern_rate hp a ha hM ρ hρ c i₀ hc0 hG hdom n
  have hγ0 : Complex.finiteBlaschkeProd a (ρ i₀) ≠ 0 :=
    gamma_apply_ne_zero_of_two_le hM hdom
  have hlim_ρ := gbern_recover_dominant_pole hp a ha ρ hρ c i₀ hc0 hG hdom hγ0 n
  have hC0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have htarget : (C : ℂ) * ρ i₀ = ((nodes i₀).1 : ℂ) := mul_div_cancel₀ _ hC0
  have hlim : Tendsto (fun k ↦ (C : ℂ) * bernMobiusInv aPer n (bernRatio aPer haPer G n p k))
      atTop (𝓝 ((nodes i₀).1 : ℂ)) := by
    have hcont : Continuous (fun z : ℂ ↦ (C : ℂ) * z) := continuous_const.mul continuous_id
    simpa only [htarget, Function.comp_def] using (hcont.tendsto (ρ i₀)).comp hlim_ρ
  have huniq : ∀ j : Fin M, ((nodes j).1 : ℂ) = ((nodes i₀).1 : ℂ) →
      nodes j = nodes i₀ ∧ j = i₀ := fun j hj ↦ by
    have hnd : nodes j = nodes i₀ := Subtype.ext (Complex.ofReal_injective hj)
    exact ⟨hnd, hinj hnd⟩
  refine ⟨hdisk, hrate.1, hrate.2, hlim, huniq, fun j hj_lim ↦ ?_⟩
  exact huniq j (tendsto_nhds_unique hj_lim hlim)

/-- **End-to-end Section 5.3 Prony/Bernoulli recovery on `WeightedLegendreRKHS`**: for `M = m + 2`
pairwise distinct nodes in `[-1, 1]`, scale `C > 1`, and any target component `i₀` with `c i₀ ≠ 0`:
1. the scaled-monomial evaluation scheme `ℱ` is admissible;
2. `G := rationalTransfer c ρ hρ` lies in `TauCeti.modelSpace ρ hρ` and its `diskFunction` equals
   `zTransform (fun k ↦ ℱ k (∑ j, c j • atom v j))` on `Metric.closedBall 0 1`;
3. there exists an explicit `(m + 1)`-periodic Takenaka–Malmquist parameter tuple `a` making
   `ρ i₀` strictly `B_a`-dominant with `0 ≤ bernRate a ρ i₀ < 1` and recovering `((nodes i₀).1 : ℂ)`
   in the generalized Bernoulli limit;
4. the upper triangular Takenaka–Malmquist system `tmTriangular ρ hρ` is invertible and uniquely
   recovers the linear coefficients `c`. -/
theorem weightedLegendreRKHS_full_recovery (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (2 * (k : ℝ) + 1))) {m : ℕ} (c : Fin (m + 2) → ℂ)
    (nodes : Fin (m + 2) → Set.Icc (-1 : ℝ) 1) (hinj : Function.Injective nodes)
    {C : ℝ} (hC : 1 < C) (i₀ : Fin (m + 2)) (hc0 : c i₀ ≠ 0) (n : ℕ) :
    let v : Fin (m + 2) → WeightedLegendreRKHS w hw_pos hw_sum :=
      fun k ↦ RKHS.kerFun (WeightedLegendreRKHS w hw_pos hw_sum) (nodes k) 1
    let ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ := fun k ↦
      (rkhsEvalFunctional
        (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) k).toLinearMap.comp
          (signalSpace v).subtype
    let ρ : Fin (m + 2) → ℂ := fun k ↦ ((nodes k).1 : ℂ) / (C : ℂ)
    let hρ : ∀ k : Fin (m + 2), ρ k ∈ Metric.ball (0 : ℂ) 1 :=
      fun k ↦ weightedLegendre_scaledNode_mem_ball (nodes k) hC
    let G : TauCeti.HardySpace := rationalTransfer c ρ hρ
    IsAdmissibleEvalScheme v ℱ ∧
      G ∈ TauCeti.modelSpace ρ hρ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        G.diskFunction z = zTransform (fun k : ℕ ↦ ℱ k (∑ j : Fin (m + 2), c j • atom v j)) z) ∧
      (∃ (a : Fin (m + 1) → ℂ) (ha : ∀ j : Fin (m + 1), a j ∈ Metric.ball (0 : ℂ) 1),
        let aPer := TauCeti.periodicSeq (Nat.succ_pos m) a
        let haPer := TauCeti.periodicSeq_mem_ball (Nat.succ_pos m) ha
        IsGammaDominant (Complex.finiteBlaschkeProd a) ρ i₀ ∧
        (0 ≤ bernRate a ρ i₀ ∧ bernRate a ρ i₀ < 1) ∧
        Tendsto (fun k ↦ (C : ℂ) * bernMobiusInv aPer n (bernRatio aPer haPer G n (m + 1) k))
          atTop (𝓝 ((nodes i₀).1 : ℂ))) ∧
      (tmTriangular ρ hρ).det ≠ 0 ∧
      ∀ c' : Fin (m + 2) → ℂ,
        (tmTriangular ρ hρ *ᵥ c' =
          fun i : Fin (m + 2) ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ i, G⟫_ℂ) ↔ c' = c := by
  intro v ℱ ρ hρ G
  have hC_ne : C ≠ 0 := by linarith
  have hadm := isAdmissibleEvalScheme_weightedLegendreRKHS w hw_pos hw_sum hinj hC_ne
  obtain ⟨hmem, hdisk⟩ := zTransform_weightedLegendreRKHS_signal w hw_pos hw_sum c nodes hC
  have hdisk' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      G.diskFunction z =
        zTransform (fun k : ℕ ↦ ℱ k (∑ j : Fin (m + 2), c j • atom v j)) z := by
    intro z hz
    rw [hdisk z hz]
    congr 1
    ext k
    have hsig : ((∑ j : Fin (m + 2), c j • atom v j : signalSpace v) :
        WeightedLegendreRKHS w hw_pos hw_sum) =
        rkhsPronySignal (H := WeightedLegendreRKHS w hw_pos hw_sum) c nodes := by
      rw [rkhsPronySignal_def]
      simp [v]
    change rkhsEvalFunctional (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) k
        (rkhsPronySignal (H := WeightedLegendreRKHS w hw_pos hw_sum) c nodes) =
      rkhsEvalFunctional (weightedLegendreRKHS_monomialVec w hw_pos hw_sum C) k
        ((∑ j : Fin (m + 2), c j • atom v j : signalSpace v) :
          WeightedLegendreRKHS w hw_pos hw_sum)
    rw [hsig]
  have hρ_inj : Function.Injective ρ := by
    intro i j hij
    have hC0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_ne
    exact hinj (Subtype.ext (Complex.ofReal_injective ((div_left_inj₀ hC0).mp hij)))
  obtain ⟨ha, hdom⟩ := exists_blaschke_dominant_of_injective ρ hρ hρ_inj i₀
  obtain ⟨_, hβ, _, hlim, _, _⟩ := weightedLegendreRKHS_gbern_recover w hw_pos hw_sum
    (by omega : 2 ≤ m + 2) c nodes hinj hC hc0 (Nat.succ_pos m) _ ha hdom n
  have hdet : (tmTriangular ρ hρ).det ≠ 0 := det_tmTriangular_ne_zero_of_injective hρ hρ_inj
  have hsys : tmTriangular ρ hρ *ᵥ c =
      fun i : Fin (m + 2) ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ i, G⟫_ℂ := by
    ext i
    rw [tmTriangular_mulVec_eq, ← rationalTransfer_eq_sum_reproducingKernel c ρ hρ]
  refine ⟨hadm, hmem, hdisk', ⟨_, ha, hdom, hβ, hlim⟩, hdet, fun c' ↦ ⟨fun hc' ↦ ?_, fun heq ↦ ?_⟩⟩
  · rw [← hsys] at hc'
    exact Matrix.mulVec_injective_of_det_ne_zero hdet hc'
  · rw [heq, hsys]

end PronyBernoulliRecovery

/-! ### 4. Concrete Cubic-Denominator Repair and Section 5.3 Benchmark Witness -/

section CubicRepair

/-- Repaired Legendre kernel weight sequence `w_k = 1 / (1 + k^3)` replacing `1 / (1 + k^2)`. -/
def cubicLegendreWeight (k : ℕ) : ℝ :=
  1 / (1 + (k : ℝ) ^ 3)

/-- Definitional formula for `Papers.arxiv_2510_03510.cubicLegendreWeight`. -/
theorem cubicLegendreWeight_def :
    cubicLegendreWeight = fun k : ℕ ↦ 1 / (1 + (k : ℝ) ^ 3) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2510_03510.cubicLegendreWeight`. -/
@[simp]
theorem cubicLegendreWeight_apply (k : ℕ) :
    cubicLegendreWeight k = 1 / (1 + (k : ℝ) ^ 3) :=
  rfl

/-- Strict positivity `0 < cubicLegendreWeight k` for every `k : ℕ`. -/
theorem cubicLegendreWeight_pos (k : ℕ) : 0 < cubicLegendreWeight k := by
  simp only [cubicLegendreWeight_apply]
  positivity

/-- Summability of `k ↦ cubicLegendreWeight k * (2 * (k : ℝ) + 1)` by comparison with
`3 / k^2`. -/
theorem summable_cubicLegendreWeight_mul :
    Summable (fun k : ℕ ↦ cubicLegendreWeight k * (2 * (k : ℝ) + 1)) := by
  rw [← summable_nat_add_iff 1]
  have hp2 : Summable fun k : ℕ ↦ 3 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (((Real.summable_one_div_nat_pow.mpr (by norm_num)).comp_injective Nat.succ_injective).mul_left
      3)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hp2
  · simp only [cubicLegendreWeight_apply]
    positivity
  · simp only [cubicLegendreWeight_apply, one_div]
    set r : ℝ := ((k + 1 : ℕ) : ℝ)
    have hr1 : (1 : ℝ) ≤ r := by simp [r]
    have hmul : (2 * r + 1) * r ^ 2 ≤ 3 * (1 + r ^ 3) := by
      nlinarith [sq_nonneg r]
    rw [inv_mul_eq_div, ← div_eq_mul_inv (3 : ℝ) (r ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- The repaired cubic-denominator Legendre kernel `weightedLegendreKernel cubicLegendreWeight` is
positive semidefinite on `Set.Icc (-1 : ℝ) 1`. -/
theorem posSemidef_cubicLegendreKernel :
    Matrix.PosSemidef
      (fun x y : Set.Icc (-1 : ℝ) 1 ↦ weightedLegendreKernel cubicLegendreWeight x y) :=
  posSemidef_weightedLegendreKernel cubicLegendreWeight cubicLegendreWeight_pos
    summable_cubicLegendreWeight_mul

/-- The repaired cubic-weighted Legendre RKHS is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_cubicLegendreRKHS :
    ¬ FiniteDimensional ℂ (WeightedLegendreRKHS cubicLegendreWeight cubicLegendreWeight_pos
      summable_cubicLegendreWeight_mul) :=
  not_finiteDimensional_weightedLegendreRKHS cubicLegendreWeight cubicLegendreWeight_pos
    summable_cubicLegendreWeight_mul

/-- Concrete 30-node benchmark evaluation (`M = 30`, `C = 2`) in the cubic-weighted
infinite-dimensional Legendre RKHS, valid for every `m : ℕ`. -/
theorem cubicLegendre_benchmark_eval (c : Fin 30 → ℂ) (m : ℕ) :
    ⟪weightedMonomialVec cubicLegendreWeight cubicLegendreWeight_pos
          summable_cubicLegendreWeight_mul 2 m,
        rkhsPronySignal
          (H := WeightedLegendreRKHS cubicLegendreWeight cubicLegendreWeight_pos
            summable_cubicLegendreWeight_mul)
          c benchmarkNodes⟫_ℂ =
      ∑ k : Fin 30, c k * ((benchmarkNodes k).1 / 2 : ℂ) ^ m := by
  simpa only [Complex.ofReal_ofNat, Complex.ofReal_div] using
    eval_weightedLegendreRKHS_signal (w := cubicLegendreWeight)
      (hw_pos := cubicLegendreWeight_pos) (hw_sum := summable_cubicLegendreWeight_mul)
      c benchmarkNodes (2 : ℝ) m

/-- End-to-end 30-node Section 5.3 Prony/Bernoulli recovery (`M = 30`, `C = 2`) in the
cubic-weighted infinite-dimensional Legendre RKHS: for any coefficient vector `c : Fin 30 → ℂ`
and any target index `i₀ : Fin 30` with `c i₀ ≠ 0`, the moment scheme is admissible, the
`zTransform` matches `G := rationalTransfer c ρ hρ`, a `29`-periodic generalized Bernoulli scheme
recovers `(benchmarkNodes i₀).1` at geometric rate `< 1`, and `tmTriangular ρ hρ` uniquely
recovers `c`. -/
theorem cubicLegendre_benchmark_full_recovery (c : Fin 30 → ℂ) (i₀ : Fin 30) (hc0 : c i₀ ≠ 0)
    (n : ℕ) :
    let v : Fin 30 → WeightedLegendreRKHS cubicLegendreWeight cubicLegendreWeight_pos
        summable_cubicLegendreWeight_mul :=
      fun k ↦ RKHS.kerFun (WeightedLegendreRKHS cubicLegendreWeight cubicLegendreWeight_pos
        summable_cubicLegendreWeight_mul) (benchmarkNodes k) 1
    let ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ := fun k ↦
      (rkhsEvalFunctional (weightedLegendreRKHS_monomialVec cubicLegendreWeight
        cubicLegendreWeight_pos summable_cubicLegendreWeight_mul 2) k).toLinearMap.comp
          (signalSpace v).subtype
    let ρ : Fin 30 → ℂ := fun k ↦ ((benchmarkNodes k).1 : ℂ) / (2 : ℂ)
    let hρ : ∀ k : Fin 30, ρ k ∈ Metric.ball (0 : ℂ) 1 :=
      fun k ↦ weightedLegendre_scaledNode_mem_ball (benchmarkNodes k) (by norm_num : (1 : ℝ) < 2)
    let G : TauCeti.HardySpace := rationalTransfer c ρ hρ
    IsAdmissibleEvalScheme v ℱ ∧
      G ∈ TauCeti.modelSpace ρ hρ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        G.diskFunction z = zTransform (fun k : ℕ ↦ ℱ k (∑ j : Fin 30, c j • atom v j)) z) ∧
      (∃ (a : Fin 29 → ℂ) (ha : ∀ j : Fin 29, a j ∈ Metric.ball (0 : ℂ) 1),
        let aPer := TauCeti.periodicSeq (by decide : 0 < 29) a
        let haPer := TauCeti.periodicSeq_mem_ball (by decide : 0 < 29) ha
        IsGammaDominant (Complex.finiteBlaschkeProd a) ρ i₀ ∧
        (0 ≤ bernRate a ρ i₀ ∧ bernRate a ρ i₀ < 1) ∧
        Tendsto (fun k ↦ (2 : ℂ) * bernMobiusInv aPer n (bernRatio aPer haPer G n 29 k))
          atTop (𝓝 ((benchmarkNodes i₀).1 : ℂ))) ∧
      (tmTriangular ρ hρ).det ≠ 0 ∧
      ∀ c' : Fin 30 → ℂ,
        (tmTriangular ρ hρ *ᵥ c' =
          fun i : Fin 30 ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ i, G⟫_ℂ) ↔ c' = c :=
  weightedLegendreRKHS_full_recovery cubicLegendreWeight cubicLegendreWeight_pos
    summable_cubicLegendreWeight_mul c benchmarkNodes benchmarkNodes_injective
    (by norm_num : (1 : ℝ) < 2) i₀ hc0 n

/-- Concrete non-degenerate joint witness on `M = 30`, `C = 2` in the cubic-weighted
infinite-dimensional Legendre RKHS (`c k = k + 1 ≠ 0`, `i₀ = 0`, `n = 0`). -/
theorem cubicLegendre_benchmark_witness :
    let c : Fin 30 → ℂ := fun k ↦ ((k.1 + 1 : ℕ) : ℂ)
    let v : Fin 30 → WeightedLegendreRKHS cubicLegendreWeight cubicLegendreWeight_pos
        summable_cubicLegendreWeight_mul :=
      fun k ↦ RKHS.kerFun (WeightedLegendreRKHS cubicLegendreWeight cubicLegendreWeight_pos
        summable_cubicLegendreWeight_mul) (benchmarkNodes k) 1
    let ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ := fun k ↦
      (rkhsEvalFunctional (weightedLegendreRKHS_monomialVec cubicLegendreWeight
        cubicLegendreWeight_pos summable_cubicLegendreWeight_mul 2) k).toLinearMap.comp
          (signalSpace v).subtype
    let ρ : Fin 30 → ℂ := fun k ↦ ((benchmarkNodes k).1 : ℂ) / (2 : ℂ)
    let hρ : ∀ k : Fin 30, ρ k ∈ Metric.ball (0 : ℂ) 1 :=
      fun k ↦ weightedLegendre_scaledNode_mem_ball (benchmarkNodes k) (by norm_num : (1 : ℝ) < 2)
    let G : TauCeti.HardySpace := rationalTransfer c ρ hρ
    ¬ FiniteDimensional ℂ (WeightedLegendreRKHS cubicLegendreWeight cubicLegendreWeight_pos
        summable_cubicLegendreWeight_mul) ∧
      Matrix.PosSemidef
        (fun x y : Set.Icc (-1 : ℝ) 1 ↦ weightedLegendreKernel cubicLegendreWeight x y) ∧
      IsAdmissibleEvalScheme v ℱ ∧
      G ∈ TauCeti.modelSpace ρ hρ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        G.diskFunction z = zTransform (fun k : ℕ ↦ ℱ k (∑ j : Fin 30, c j • atom v j)) z) ∧
      (∃ (a : Fin 29 → ℂ) (ha : ∀ j : Fin 29, a j ∈ Metric.ball (0 : ℂ) 1),
        let aPer := TauCeti.periodicSeq (by decide : 0 < 29) a
        let haPer := TauCeti.periodicSeq_mem_ball (by decide : 0 < 29) ha
        IsGammaDominant (Complex.finiteBlaschkeProd a) ρ 0 ∧
        (0 ≤ bernRate a ρ 0 ∧ bernRate a ρ 0 < 1) ∧
        Tendsto (fun k ↦ (2 : ℂ) * bernMobiusInv aPer 0 (bernRatio aPer haPer G 0 29 k))
          atTop (𝓝 ((benchmarkNodes 0).1 : ℂ))) ∧
      (tmTriangular ρ hρ).det ≠ 0 ∧
      ∀ c' : Fin 30 → ℂ,
        (tmTriangular ρ hρ *ᵥ c' =
          fun i : Fin 30 ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ i, G⟫_ℂ) ↔ c' = c := by
  let c : Fin 30 → ℂ := fun k ↦ ((k.1 + 1 : ℕ) : ℂ)
  have hc0 : c 0 ≠ 0 := by simp [c]
  obtain ⟨hadm, hmem, hdisk, hbern, hdet, htri⟩ :=
    cubicLegendre_benchmark_full_recovery c 0 hc0 0
  exact ⟨not_finiteDimensional_cubicLegendreRKHS, posSemidef_cubicLegendreKernel,
    hadm, hmem, hdisk, hbern, hdet, htri⟩

end CubicRepair

end Papers.arxiv_2510_03510
