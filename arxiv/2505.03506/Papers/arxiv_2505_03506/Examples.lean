module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Chen, C. T. Kelley, Lei Wang, "A
   New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-H{\"o}lder
   Continuous Gradients", arXiv:2505.03506, https://arxiv.org/abs/2505.03506. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2505_03506.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Univariate Example and Multivariate Analytical Test Problem

Formalization of the Section 1 univariate illustration (`Complexity.tex`, lines 189–211) and the
Section 6 analytical test problem `\label{opt:test}` (`Complexity.tex`, lines 805–815) from
Chen–Kelley–Wang (`arXiv:2505.03506`) under standard Lean axioms.

## Main declarations

- Section 1 univariate example:
  - `univariateExampleObj`, `univariateExampleDeriv`, `hasDerivAt_univariateExampleObj`,
    `deriv_univariateExampleObj_eq`, `contDiff_one_univariateExampleObj`.
  - `strongConvexOn_univariateExampleObj`, `isLocallyHolderUniform_deriv_univariateExampleObj`,
    `strongConvexGradientAssumptions_univariateExampleObj`.
  - `not_globallyHolder_deriv_univariateExampleObj` (verifying that `f'` is not globally
    `1 / 2`-Hölder continuous).
- Section 6 analytical test problem:
  - `testProblemLinearTerm`, `testProblemObj`, `testProblemGrad`, `hasGradientAt_testProblemObj`,
    `gradient_testProblemObj_eq`, `contDiff_one_testProblemObj`.
  - `strongConvexOn_testProblemObj`, `strongConvexOn_testProblemObj_of_posDef`.
  - `isLocallyHolderUniform_gradient_testProblemObj`,
    `isLocallyHolderUniform_gradient_testProblemObj_fin_one`, `isMinOn_testProblemObj`.
  - `strongConvexGradientAssumptions_testProblemObj`,
    `strongConvexGradientAssumptions_testProblemObj_of_posDef`.
  - Non-degenerate 2D concrete witness: `testMatrix2`, `testMinimizer2`,
    `strongConvexGradientAssumptions_testProblemObj_two`, `isMinOn_testProblemObj_two`,
    `not_isLocallyHolderUniform_one_add_maxEigenvalue_testProblemObj`.

## Source correspondence

- `Complexity.tex`, Section 1 (lines 189–211):
  - `univariateExampleObj`, `univariateExampleDeriv`, `hasDerivAt_univariateExampleObj`,
    `strongConvexOn_univariateExampleObj`, `isLocallyHolderUniform_deriv_univariateExampleObj`,
    `strongConvexGradientAssumptions_univariateExampleObj`,
    `not_globallyHolder_deriv_univariateExampleObj`.
- `Complexity.tex`, Section 6 (`\label{opt:test}`, lines 805–815):
  - `testProblemLinearTerm`, `testProblemObj`, `testProblemGrad`, `hasGradientAt_testProblemObj`,
    `strongConvexOn_testProblemObj_of_posDef`, `isLocallyHolderUniform_gradient_testProblemObj`,
    `isMinOn_testProblemObj`, `strongConvexGradientAssumptions_testProblemObj_of_posDef`.

## Formalization Notes

- In `Complexity.tex`, Section 6 (line 813), the paper states that
  the gradient `∇ f` of problem `\eqref{opt:test}` on `ℝ ^ n` belongs to
  `ℋ(α, 1 + λ_max(A), 1)`. While this holds for `n = 1`
  (`isLocallyHolderUniform_gradient_testProblemObj_fin_one`), for `n ≥ 2` and `α ∈ (0, 1)` the
  coordinatewise map `u ↦ u_+ ^ α` has Euclidean `α`-Hölder modulus `(n : ℝ) ^ ((1 - α) / 2) > 1`
  (attained along `(1, …, 1)`). Thus the sharp local `α`-Hölder modulus on `‖u - v‖ ≤ 1` is
  `β = (n : ℝ) ^ ((1 - α) / 2) + λ_max(A)` (`isLocallyHolderUniform_gradient_testProblemObj`),
  and `not_isLocallyHolderUniform_one_add_maxEigenvalue_testProblemObj` gives an explicit 2D
  counterexample for `A₂ = !![3, 1; 1, 3]` (`λ_max(A₂) = 4`, `α = 1 / 2`, `β = 1 + 4 = 5`).
-/

@[expose] public section

open Filter Matrix Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2505_03506

/-! ### 1. Scalar Power and Positive-Part Helpers -/

section ScalarHelpers

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)), neg_sub]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

private lemma abs_rpow_sub_le_rpow_abs_sub {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : |a ^ α - b ^ α| ≤ |a - b| ^ α := by
  rcases le_total a b with hab | hba
  · have hpow : a ^ α ≤ b ^ α := Real.rpow_le_rpow ha hab hα0
    rw [abs_of_nonpos (sub_nonpos.mpr hpow), neg_sub, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    have hsplit : b = a + (b - a) := by ring
    have hsubadd := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hα0 hα1
    rw [← hsplit] at hsubadd
    linarith
  · have hpow : b ^ α ≤ a ^ α := Real.rpow_le_rpow hb hba hα0
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr hba)]
    have hsplit : a = b + (a - b) := by ring
    have hsubadd := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hba) hα0 hα1
    rw [← hsplit] at hsubadd
    linarith

private lemma abs_max_zero_rpow_sub_le {u v α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |(max u 0) ^ α - (max v 0) ^ α| ≤ |u - v| ^ α :=
  (abs_rpow_sub_le_rpow_abs_sub (le_max_right u 0) (le_max_right v 0) hα0 hα1).trans
    (Real.rpow_le_rpow (abs_nonneg _) (abs_max_zero_sub_le u v) hα0)

private lemma hasDerivAt_inv_add_mul_max_zero_rpow {α : ℝ} (hα : 0 < α) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / (1 + α)) * (max t 0) ^ (1 + α)) ((max u 0) ^ α) u := by
  have h1α_pos : 0 < 1 + α := by linarith
  have h1α_ne : 1 + α ≠ 0 := h1α_pos.ne'
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun t : ℝ ↦ (1 / (1 + α)) * (max t 0) ^ (1 + α)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      rw [max_eq_right (le_of_lt ht), Real.zero_rpow h1α_ne, mul_zero]
    rw [max_eq_right hu.le, Real.zero_rpow hα.ne']
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hα.ne', hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun t : ℝ ↦ (1 / (1 + α)) * (max t 0) ^ α) :=
      continuous_const.mul ((continuous_id.max continuous_const).rpow_const
        fun _ ↦ Or.inr hα.le)
    have htend : Tendsto (fun t : ℝ ↦ (1 / (1 + α)) * (max t 0) ^ α) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : (1 / (1 + α)) * (max (0 : ℝ) 0) ^ α = 0 := by
        rw [max_self, Real.zero_rpow hα.ne', mul_zero]
      simpa [h0, Real.zero_rpow hα.ne'] using
        (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds htend (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, max_self, Real.zero_rpow h1α_ne, mul_zero, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv]
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · rw [max_eq_right hneg.le, Real.zero_rpow h1α_ne, Real.zero_rpow hα.ne']
      simp
    · rw [max_eq_left hpos.le, Real.rpow_add hpos, Real.rpow_one, abs_of_pos hpos,
        abs_of_pos (by positivity), abs_of_pos (mul_pos hpos (Real.rpow_pos_of_pos hpos α))]
      field_simp [hpos.ne']
      exact le_rfl
  · have hev : (fun t : ℝ ↦ (1 / (1 + α)) * (max t 0) ^ (1 + α)) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (1 / (1 + α)) * t ^ (1 + α) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      rw [max_eq_left (le_of_lt ht)]
    have hbase := (Real.hasDerivAt_rpow_const (p := 1 + α) (Or.inl hu.ne')).const_mul
      (1 / (1 + α))
    have hval : (1 / (1 + α)) * ((1 + α) * u ^ (1 + α - 1)) = (max u 0) ^ α := by
      rw [max_eq_left hu.le, add_sub_cancel_left, ← mul_assoc, one_div_mul_cancel h1α_ne,
        one_mul]
    rw [hval] at hbase
    exact hbase.congr_of_eventuallyEq hev

end ScalarHelpers

/-! ### 2. Section 1 Univariate Example -/

section UnivariateExample

/-- Univariate objective `f(u) = (λ / 2) u ^ 2 + (2 / 3) u_+ ^ (3 / 2)` from Section 1
(`Complexity.tex`, lines 191–194). -/
noncomputable def univariateExampleObj (lam u : ℝ) : ℝ :=
  (lam / 2) * u ^ 2 + (2 / 3) * (max u 0) ^ ((3 : ℝ) / 2)

/-- Definitional formula for `univariateExampleObj`. -/
theorem univariateExampleObj_def (lam u : ℝ) :
    univariateExampleObj lam u = (lam / 2) * u ^ 2 + (2 / 3) * (max u 0) ^ ((3 : ℝ) / 2) :=
  rfl

/-- Derivative `f'(u) = λ u + √(u_+)` of `univariateExampleObj` (`Complexity.tex`, line 197). -/
noncomputable def univariateExampleDeriv (lam u : ℝ) : ℝ :=
  lam * u + Real.sqrt (max u 0)

/-- Definitional formula for `univariateExampleDeriv`. -/
theorem univariateExampleDeriv_def (lam u : ℝ) :
    univariateExampleDeriv lam u = lam * u + Real.sqrt (max u 0) :=
  rfl

/-- Everywhere differentiability of `univariateExampleObj` with derivative
`univariateExampleDeriv`. -/
theorem hasDerivAt_univariateExampleObj (lam u : ℝ) :
    HasDerivAt (univariateExampleObj lam) (univariateExampleDeriv lam u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (lam / 2) * t ^ 2) (lam * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul (lam / 2)) using 1
    ring
  have h2_raw := hasDerivAt_inv_add_mul_max_zero_rpow (α := (1 : ℝ) / 2) (by norm_num) u
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * (max t 0) ^ ((3 : ℝ) / 2))
      (Real.sqrt (max u 0)) u := by
    have hcoeff : (1 : ℝ) / (1 + (1 : ℝ) / 2) = 2 / 3 := by norm_num
    have hexp : (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 := by norm_num
    rw [hcoeff, hexp, ← Real.sqrt_eq_rpow] at h2_raw
    exact h2_raw
  exact (h1.add h2).congr_deriv (by simp [univariateExampleDeriv_def])

/-- Global derivative equality `deriv (univariateExampleObj lam) = univariateExampleDeriv lam`. -/
theorem deriv_univariateExampleObj_eq (lam : ℝ) :
    deriv (univariateExampleObj lam) = univariateExampleDeriv lam := by
  ext u
  exact (hasDerivAt_univariateExampleObj lam u).deriv

/-- Continuous differentiability `ContDiff ℝ 1 (univariateExampleObj lam)`. -/
theorem contDiff_one_univariateExampleObj (lam : ℝ) :
    ContDiff ℝ 1 (univariateExampleObj lam) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_univariateExampleObj lam u).differentiableAt, ?_⟩
  rw [deriv_univariateExampleObj_eq]
  unfold univariateExampleDeriv
  fun_prop

/-- Strong convexity `StrongConvexOn Set.univ lam (univariateExampleObj lam)`. -/
theorem strongConvexOn_univariateExampleObj (lam : ℝ) :
    StrongConvexOn Set.univ lam (univariateExampleObj lam) := by
  rw [strongConvexOn_iff_monotoneOn_deriv_sub convex_univ
    (fun u _ ↦ hasDerivAt_univariateExampleObj lam u)]
  intro u _ v _ huv
  dsimp only [univariateExampleDeriv]
  have hsub : ∀ x : ℝ, lam * x + Real.sqrt (max x 0) - lam * x = Real.sqrt (max x 0) := fun x ↦ by
    ring
  rw [hsub u, hsub v]
  exact Real.sqrt_le_sqrt (max_le_max_right 0 huv)

/-- Uniform local `1 / 2`-Hölder continuity of `deriv (univariateExampleObj lam)` with parameters
`β = 1 + lam` and `δ = 1` (`Complexity.tex`, lines 200–210). -/
theorem isLocallyHolderUniform_deriv_univariateExampleObj {lam : ℝ} (hlam : 0 < lam) :
    IsLocallyHolderUniform (1 / 2) (1 + lam) 1 (deriv (univariateExampleObj lam)) := by
  rw [deriv_univariateExampleObj_eq]
  intro u v huv
  rw [Real.norm_eq_abs] at huv ⊢
  have hlin : |u - v| ≤ |u - v| ^ ((1 : ℝ) / 2) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (u - v)) huv
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hsqrt : |Real.sqrt (max u 0) - Real.sqrt (max v 0)| ≤ |u - v| ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact abs_max_zero_rpow_sub_le (by norm_num) (by norm_num)
  have hdiff : univariateExampleDeriv lam u - univariateExampleDeriv lam v =
      lam * (u - v) + (Real.sqrt (max u 0) - Real.sqrt (max v 0)) := by
    dsimp [univariateExampleDeriv]
    ring
  calc |univariateExampleDeriv lam u - univariateExampleDeriv lam v|
      ≤ |lam * (u - v)| + |Real.sqrt (max u 0) - Real.sqrt (max v 0)| := by
        rw [hdiff]
        exact abs_add_le _ _
    _ = lam * |u - v| + |Real.sqrt (max u 0) - Real.sqrt (max v 0)| := by
        rw [abs_mul, abs_of_pos hlam]
    _ ≤ lam * |u - v| ^ ((1 : ℝ) / 2) + |u - v| ^ ((1 : ℝ) / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hlin hlam.le) hsqrt
    _ = (1 + lam) * |u - v| ^ ((1 : ℝ) / 2) := by ring

/-- Standing assumptions `StrongConvexGradientAssumptions` for the univariate example with
`μ = lam`, `α = 1 / 2`, `β = 1 + lam`, `δ = 1`. -/
theorem strongConvexGradientAssumptions_univariateExampleObj {lam : ℝ} (hlam : 0 < lam) :
    StrongConvexGradientAssumptions (univariateExampleObj lam) lam (1 / 2) (1 + lam) 1 := by
  have hgrad : gradient (univariateExampleObj lam) = deriv (univariateExampleObj lam) := by
    ext u
    rw [(hasDerivAt_univariateExampleObj lam u).hasGradientAt'.gradient,
      deriv_univariateExampleObj_eq]
  refine ⟨hlam, strongConvexOn_univariateExampleObj lam, contDiff_one_univariateExampleObj lam,
    by norm_num, by norm_num, by linarith, zero_lt_one, ?_⟩
  rw [hgrad]
  exact isLocallyHolderUniform_deriv_univariateExampleObj hlam

/-- Failure of global `1 / 2`-Hölder continuity for `deriv (univariateExampleObj lam)`
(`Complexity.tex`, line 199). -/
theorem not_globallyHolder_deriv_univariateExampleObj {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∃ C : ℝ, ∀ u v : ℝ,
      |deriv (univariateExampleObj lam) u - deriv (univariateExampleObj lam) v| ≤
        C * |u - v| ^ ((1 : ℝ) / 2) := by
  rintro ⟨C, hC⟩
  rw [deriv_univariateExampleObj_eq] at hC
  let R : ℝ := max 1 ((C + 1) / lam)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hspec := hC (R ^ 2) 0
  have hsq_nonneg : 0 ≤ R ^ 2 := sq_nonneg R
  have habs : |R ^ 2 - 0| = R ^ 2 := by rw [sub_zero, abs_of_nonneg hsq_nonneg]
  have hrpow : (R ^ 2) ^ ((1 : ℝ) / 2) = R := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]
    norm_num
  have hval : univariateExampleDeriv lam (R ^ 2) - univariateExampleDeriv lam 0 =
      lam * R ^ 2 + R := by
    dsimp [univariateExampleDeriv]
    rw [max_eq_left hsq_nonneg, max_self, Real.sqrt_zero, Real.sqrt_sq hR_pos.le]
    ring
  rw [hval, habs, hrpow, abs_of_pos (by positivity)] at hspec
  have hdiv : lam * R ≤ C := by
    nlinarith [mul_pos hlam hR_pos]
  have hR_ge : (C + 1) / lam ≤ R := le_max_right _ _
  have hcontra : C + 1 ≤ lam * R := by
    linarith [(div_le_iff₀ hlam).mp hR_ge, mul_comm R lam]
  linarith

end UnivariateExample

/-! ### 3. Section 6 Analytical Test Problem -/

section TestProblem

/-- Linear coefficient vector `c = A u^* + (u^*)_+ ^ α` in the Section 6 analytical test problem
`\label{opt:test}` (`Complexity.tex`, line 809). -/
noncomputable def testProblemLinearTerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin u_star + WithLp.toLp 2 fun i ↦ (max (u_star i) 0) ^ α

/-- Definitional formula for `testProblemLinearTerm`. -/
theorem testProblemLinearTerm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star : EuclideanSpace ℝ (Fin n)) :
    testProblemLinearTerm A α u_star =
      A.toEuclideanLin u_star + WithLp.toLp 2 fun i ↦ (max (u_star i) 0) ^ α :=
  rfl

/-- Coordinate evaluation of `testProblemLinearTerm`. -/
@[simp]
theorem testProblemLinearTerm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    testProblemLinearTerm A α u_star i =
      (A.toEuclideanLin u_star) i + (max (u_star i) 0) ^ α :=
  rfl

/-- Objective function `f(u) = (1 / 2) u^T A u + (1 / (1 + α)) e^T u_+^(1 + α) - c^T u` of the
Section 6 analytical test problem `\label{opt:test}` (`Complexity.tex`, line 807). -/
noncomputable def testProblemObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ +
    (1 / (1 + α)) * ∑ i : Fin n, (max (u i) 0) ^ (1 + α) -
    ⟪testProblemLinearTerm A α u_star, u⟫_ℝ

/-- Definitional formula for `testProblemObj`. -/
theorem testProblemObj_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star u : EuclideanSpace ℝ (Fin n)) :
    testProblemObj A α u_star u =
      (1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ +
        (1 / (1 + α)) * ∑ i : Fin n, (max (u i) 0) ^ (1 + α) -
        ⟪testProblemLinearTerm A α u_star, u⟫_ℝ :=
  rfl

/-- Analytical gradient `∇ f(u) = A u + u_+ ^ α - c` of `testProblemObj`. -/
noncomputable def testProblemGrad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin u + (WithLp.toLp 2 fun i ↦ (max (u i) 0) ^ α) -
    testProblemLinearTerm A α u_star

/-- Definitional formula for `testProblemGrad`. -/
theorem testProblemGrad_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star u : EuclideanSpace ℝ (Fin n)) :
    testProblemGrad A α u_star u =
      A.toEuclideanLin u + (WithLp.toLp 2 fun i ↦ (max (u i) 0) ^ α) -
        testProblemLinearTerm A α u_star :=
  rfl

/-- Coordinate evaluation of `testProblemGrad`. -/
@[simp]
theorem testProblemGrad_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    testProblemGrad A α u_star u i =
      (A.toEuclideanLin u) i + (max (u i) 0) ^ α - testProblemLinearTerm A α u_star i :=
  rfl

/-- The analytical gradient `testProblemGrad A α u_star` vanishes at `u_star`. -/
@[simp]
theorem testProblemGrad_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u_star : EuclideanSpace ℝ (Fin n)) :
    testProblemGrad A α u_star u_star = 0 := by
  simp [testProblemGrad_def, testProblemLinearTerm_def]

/-- Everywhere gradient characterization `HasGradientAt` for `testProblemObj` when `A` is
symmetric and `0 < α`. -/
theorem hasGradientAt_testProblemObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {α : ℝ} (hα : 0 < α) (u_star u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (testProblemObj A α u_star) (testProblemGrad A α u_star u) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hL_symm : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, L y⟫_ℝ = ⟪L x, y⟫_ℝ := by
    intro x y
    have hconj : Aᴴ = A := hA
    have hadj := LinearMap.adjoint_inner_right A.toEuclideanLin x y
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj] at hadj
    exact hadj
  have hquad : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ⟪x, L x⟫_ℝ)
      (innerSL ℝ (L u)) u := by
    have hinner := ((hasFDerivAt_id (𝕜 := ℝ) u).inner ℝ L.hasFDerivAt).const_mul (1 / 2 : ℝ)
    exact hinner.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul,
        innerSL_apply_apply, hL_symm u h, real_inner_comm (L u) h]
      ring)
  let proj : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 fun _ : Fin n ↦ ℝ
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / (1 + α)) * (max (x i) 0) ^ (1 + α))
        (((max (u i) 0) ^ α) • proj i) u :=
    fun i ↦ by
      have h1 := (hasDerivAt_inv_add_mul_max_zero_rpow hα (u i)).hasFDerivAt.comp u
        (proj i).hasFDerivAt
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp [proj, mul_comm])
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / (1 + α)) * ∑ i : Fin n, (max (x i) 0) ^ (1 + α))
      (innerSL ℝ (WithLp.toLp 2 fun i ↦ (max (u i) 0) ^ α)) u := by
    have hraw := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hcoord i
    have heq_fn : (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin n, (1 / (1 + α)) * (max (x i) 0) ^ (1 + α)) =
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (1 / (1 + α)) * ∑ i : Fin n, (max (x i) 0) ^ (1 + α)) := by
      ext x
      rw [Finset.mul_sum]
    rw [heq_fn] at hraw
    exact hraw.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
      simp only [sum_apply, smul_apply, proj, PiLp.proj_apply, smul_eq_mul, innerSL_apply_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)
  have hlin :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪testProblemLinearTerm A α u_star, x⟫_ℝ)
        (innerSL ℝ (testProblemLinearTerm A α u_star)) u :=
    (innerSL ℝ (testProblemLinearTerm A α u_star)).hasFDerivAt
  have htot := (hquad.add hsum).sub hlin
  convert htot using 1
  · ext x
    simp [testProblemObj_def, L]
  · exact ContinuousLinearMap.ext fun h ↦ by simp [testProblemGrad_def, L]

/-- Global gradient equality `gradient (testProblemObj A α u_star) = testProblemGrad A α u_star`. -/
theorem gradient_testProblemObj_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {α : ℝ} (hα : 0 < α) (u_star : EuclideanSpace ℝ (Fin n)) :
    gradient (testProblemObj A α u_star) = testProblemGrad A α u_star :=
  funext fun u ↦ (hasGradientAt_testProblemObj hA hα u_star u).gradient

/-- Continuous differentiability `ContDiff ℝ 1 (testProblemObj A α u_star)`. -/
theorem contDiff_one_testProblemObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {α : ℝ} (hα : 0 < α) (u_star : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (testProblemObj A α u_star) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasGradientAt_testProblemObj hA hα u_star u).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (testProblemObj A α u_star) =
      fun u ↦ innerSL ℝ (testProblemGrad A α u_star u) :=
    funext fun u ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_testProblemObj hA hα u_star u)).fderiv
  rw [hfderiv]
  refine (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).continuous.comp ?_
  unfold testProblemGrad
  refine (A.toEuclideanLin.toContinuousLinearMap.continuous.add ?_).sub continuous_const
  let proj : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 fun _ : Fin n ↦ ℝ
  have hcoord : Continuous fun (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) ↦
      (max (u i) 0) ^ α :=
    continuous_pi fun i ↦
      ((proj i).continuous.max continuous_const).rpow_const fun _ ↦ Or.inr hα.le
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.comp hcoord

/-- Strong convexity of `testProblemObj` on `Set.univ` given a quadratic lower bound `μ` for
`A`. -/
theorem strongConvexOn_testProblemObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {α : ℝ} (hα : 0 < α) {μ : ℝ}
    (hμ : ∀ x : EuclideanSpace ℝ (Fin n), μ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ)
    (u_star : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ μ (testProblemObj A α u_star) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_testProblemObj hA hα u_star z)]
  intro x _ y _
  have hgrad_sub : testProblemGrad A α u_star y - testProblemGrad A α u_star x =
      A.toEuclideanLin (y - x) +
        WithLp.toLp 2 fun i ↦ (max (y i) 0) ^ α - (max (x i) 0) ^ α := by
    refine PiLp.ext fun i ↦ ?_
    simp only [PiLp.sub_apply, PiLp.add_apply, testProblemGrad_apply, map_sub]
    ring
  have hconj : Aᴴ = A := hA
  have hsymm : ⟪A.toEuclideanLin (y - x), y - x⟫_ℝ = ⟪y - x, A.toEuclideanLin (y - x)⟫_ℝ := by
    have hadj := LinearMap.adjoint_inner_right A.toEuclideanLin (y - x) (y - x)
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj] at hadj
    exact hadj.symm
  have hmono_sum : 0 ≤ ∑ i : Fin n, ((max (y i) 0) ^ α - (max (x i) 0) ^ α) * (y i - x i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases le_total (x i) (y i) with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (le_max_right _ _)
        (max_le_max_right 0 hxy) hα.le)) (sub_nonneg.mpr hxy)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (le_max_right _ _)
        (max_le_max_right 0 hyx) hα.le)) (sub_nonpos.mpr hyx)
  rw [hgrad_sub, inner_add_left, hsymm]
  have hnonlin : ⟪WithLp.toLp 2 fun i ↦ (max (y i) 0) ^ α - (max (x i) 0) ^ α, y - x⟫_ℝ =
      ∑ i : Fin n, ((max (y i) 0) ^ α - (max (x i) 0) ^ α) * (y i - x i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnonlin]
  linarith [hμ (y - x)]

/-- Strong convexity of `testProblemObj` with modulus `μ = hA.isHermitian.minEigenvalue` when
`A : Matrix (Fin n) (Fin n) ℝ` is positive definite (`n ≥ 1`). -/
theorem strongConvexOn_testProblemObj_of_posDef {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 < α)
    (u_star : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ hA.isHermitian.minEigenvalue (testProblemObj A α u_star) :=
  strongConvexOn_testProblemObj hA.isHermitian hα
    (fun x ↦ by simpa using hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x) u_star

private lemma nonneg_of_op_bound {n : ℕ} [NeZero n]
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hL : ∀ x : EuclideanSpace ℝ (Fin n), ‖T x‖ ≤ L * ‖x‖) : 0 ≤ L := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
  have h0 := hL e
  have hnorm_pos : 0 < ‖e‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hi := congr_arg
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) hzero
    simp [e] at hi
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) hnorm_pos

private lemma norm_toLp_rpow_sub_le {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 fun i : Fin n ↦ (max (u i) 0) ^ α) -
      (WithLp.toLp 2 fun i : Fin n ↦ (max (v i) 0) ^ α)‖ ≤
      (n : ℝ) ^ ((1 - α) / 2) * ‖u - v‖ ^ α := by
  by_cases hn : n = 0
  · subst hn
    have hzero : (WithLp.toLp 2 fun i : Fin 0 ↦ (max (u i) 0) ^ α) -
        (WithLp.toLp 2 fun i : Fin 0 ↦ (max (v i) 0) ^ α) = 0 :=
      PiLp.ext fun i ↦ Fin.elim0 i
    rw [hzero, norm_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsq_bound :
        ‖(WithLp.toLp 2 fun i : Fin n ↦ (max (u i) 0) ^ α) -
          (WithLp.toLp 2 fun i : Fin n ↦ (max (v i) 0) ^ α)‖ ^ 2 ≤
          ((n : ℝ) ^ ((1 - α) / 2) * ‖u - v‖ ^ α) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcoord : ∑ i : Fin n,
          ‖(max (u i) 0) ^ α - (max (v i) 0) ^ α‖ ^ 2 ≤
          ∑ i : Fin n, (|u i - v i| ^ 2) ^ α := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        calc |(max (u i) 0) ^ α - (max (v i) 0) ^ α| ^ 2
            ≤ (|u i - v i| ^ α) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_max_zero_rpow_sub_le hα0.le hα1) 2
          _ = (|u i - v i| ^ 2) ^ α := by
              rw [← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
                ← Real.rpow_mul (abs_nonneg _), mul_comm α (2 : ℝ)]
      have hjensen := Real.arith_mean_le_rpow_mean (s := Finset.univ)
        (fun _ : Fin n ↦ (1 : ℝ) / n) (fun i : Fin n ↦ (|u i - v i| ^ 2) ^ α)
        (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, hn_pos.ne'])
        (fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
        (p := 1 / α) (one_le_one_div hα0 hα1)
      have hsum_simplify : ∑ i : Fin n, ((1 : ℝ) / n) * ((|u i - v i| ^ 2) ^ α) ^ (1 / α) =
          ((1 : ℝ) / n) * ‖u - v‖ ^ 2 := by
        rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel hα0.ne', Real.rpow_one,
          PiLp.sub_apply, Real.norm_eq_abs]
      rw [← Finset.mul_sum, hsum_simplify, one_div_one_div] at hjensen
      have hmul_n := mul_le_mul_of_nonneg_left hjensen hn_pos.le
      rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul_n
      have hn_pow : (n : ℝ) / (n : ℝ) ^ α = (n : ℝ) ^ (1 - α) := by
        rw [Real.rpow_sub hn_pos 1 α, Real.rpow_one]
      have hrhs : (n : ℝ) * (((1 : ℝ) / n) * ‖u - v‖ ^ 2) ^ α =
          ((n : ℝ) ^ ((1 - α) / 2) * ‖u - v‖ ^ α) ^ 2 := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), one_div,
          Real.inv_rpow hn_pos.le, ← mul_assoc, ← div_eq_mul_inv, hn_pow,
          mul_pow, ← Real.rpow_two ((n : ℝ) ^ ((1 - α) / 2)),
          ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
          ← Real.rpow_two (‖u - v‖ ^ α), ← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_two ‖u - v‖, ← Real.rpow_mul (norm_nonneg _), mul_comm (2 : ℝ) α]
      exact hcoord.trans (hmul_n.trans_eq hrhs)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_bound

/-- Uniform local `α`-Hölder continuity of `gradient (testProblemObj A α u_star)` with sharp
modulus `β = (n : ℝ) ^ ((1 - α) / 2) + L_max` and radius `δ = 1`. -/
theorem isLocallyHolderUniform_gradient_testProblemObj {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {L_max : ℝ} (hL : ∀ x : EuclideanSpace ℝ (Fin n), ‖A.toEuclideanLin x‖ ≤ L_max * ‖x‖)
    (u_star : EuclideanSpace ℝ (Fin n)) :
    IsLocallyHolderUniform α ((n : ℝ) ^ ((1 - α) / 2) + L_max) 1
      (gradient (testProblemObj A α u_star)) := by
  rw [gradient_testProblemObj_eq hA hα0]
  intro u v huv
  by_cases hn : n = 0
  · subst hn
    have huv0 : u - v = 0 := PiLp.ext fun i ↦ Fin.elim0 i
    rw [huv0, sub_eq_zero.mp huv0, sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero]
  · have : NeZero n := ⟨hn⟩
    have hdiff : testProblemGrad A α u_star u - testProblemGrad A α u_star v =
        A.toEuclideanLin (u - v) +
          ((WithLp.toLp 2 fun i : Fin n ↦ (max (u i) 0) ^ α) -
            (WithLp.toLp 2 fun i : Fin n ↦ (max (v i) 0) ^ α)) := by
      refine PiLp.ext fun i ↦ ?_
      simp only [PiLp.sub_apply, PiLp.add_apply, testProblemGrad_apply, map_sub]
      ring
    have hlin_pow : ‖u - v‖ ≤ ‖u - v‖ ^ α := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (u - v)) huv
        hα0.le hα1
    have hL_nonneg : 0 ≤ L_max := nonneg_of_op_bound hL
    calc ‖testProblemGrad A α u_star u - testProblemGrad A α u_star v‖
        ≤ ‖A.toEuclideanLin (u - v)‖ +
            ‖(WithLp.toLp 2 fun i : Fin n ↦ (max (u i) 0) ^ α) -
              (WithLp.toLp 2 fun i : Fin n ↦ (max (v i) 0) ^ α)‖ := by
          rw [hdiff]
          exact norm_add_le _ _
      _ ≤ L_max * ‖u - v‖ + (n : ℝ) ^ ((1 - α) / 2) * ‖u - v‖ ^ α :=
          add_le_add (hL (u - v)) (norm_toLp_rpow_sub_le hα0 hα1 u v)
      _ ≤ L_max * ‖u - v‖ ^ α + (n : ℝ) ^ ((1 - α) / 2) * ‖u - v‖ ^ α := by
          gcongr
      _ = ((n : ℝ) ^ ((1 - α) / 2) + L_max) * ‖u - v‖ ^ α := by ring

/-- In dimension `n = 1`, `gradient (testProblemObj A α u_star)` has `β = 1 + L_max` on
`‖u - v‖ ≤ 1`. -/
theorem isLocallyHolderUniform_gradient_testProblemObj_fin_one
    {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.IsSymm) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {L_max : ℝ} (hL : ∀ x : EuclideanSpace ℝ (Fin 1), ‖A.toEuclideanLin x‖ ≤ L_max * ‖x‖)
    (u_star : EuclideanSpace ℝ (Fin 1)) :
    IsLocallyHolderUniform α (1 + L_max) 1 (gradient (testProblemObj A α u_star)) := by
  simpa using isLocallyHolderUniform_gradient_testProblemObj hA hα0 hα1 hL u_star

/-- Global optimality of `u_star` for `testProblemObj A α u_star` (`Complexity.tex`, line 814). -/
theorem isMinOn_testProblemObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {α : ℝ} (hα : 0 < α) {μ : ℝ} (hμ_nonneg : 0 ≤ μ)
    (hμ : ∀ x : EuclideanSpace ℝ (Fin n), μ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ)
    (u_star : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (testProblemObj A α u_star) Set.univ u_star := by
  have hconv : ConvexOn ℝ Set.univ (testProblemObj A α u_star) :=
    (strongConvexOn_testProblemObj hA hα hμ u_star).convexOn
      (fun r ↦ mul_nonneg (div_nonneg hμ_nonneg zero_le_two) (sq_nonneg r))
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn hconv
    (hasGradientAt_testProblemObj hA hα u_star) u_star]
  exact testProblemGrad_self A α u_star

/-- Full standing assumptions `StrongConvexGradientAssumptions` for the Section 6 analytical test
problem `\label{opt:test}` (`n ≥ 1`) with sharp local Hölder modulus
`β = (n : ℝ) ^ ((1 - α) / 2) + L_max` and `δ = 1`. -/
theorem strongConvexGradientAssumptions_testProblemObj {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ x : EuclideanSpace ℝ (Fin n), μ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ)
    {L_max : ℝ} (hL : ∀ x : EuclideanSpace ℝ (Fin n), ‖A.toEuclideanLin x‖ ≤ L_max * ‖x‖)
    (u_star : EuclideanSpace ℝ (Fin n)) :
    StrongConvexGradientAssumptions (testProblemObj A α u_star) μ α
      ((n : ℝ) ^ ((1 - α) / 2) + L_max) 1 := by
  have hL_nonneg : 0 ≤ L_max := nonneg_of_op_bound hL
  have hn_pos : 0 < (n : ℝ) ^ ((1 - α) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) _
  exact ⟨hμ_pos, strongConvexOn_testProblemObj hA hα0 hμ u_star,
    contDiff_one_testProblemObj hA hα0 u_star, hα0, hα1, by linarith, zero_lt_one,
    isLocallyHolderUniform_gradient_testProblemObj hA hα0 hα1 hL u_star⟩

/-- Specialization of `strongConvexGradientAssumptions_testProblemObj` to a positive-definite
matrix `A : Matrix (Fin n) (Fin n) ℝ` (`n ≥ 1`), with `μ = hA.isHermitian.minEigenvalue` and
`β = (n : ℝ) ^ ((1 - α) / 2) + hA.isHermitian.maxEigenvalue`. -/
theorem strongConvexGradientAssumptions_testProblemObj_of_posDef {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (u_star : EuclideanSpace ℝ (Fin n)) :
    StrongConvexGradientAssumptions (testProblemObj A α u_star)
      hA.isHermitian.minEigenvalue α
      ((n : ℝ) ^ ((1 - α) / 2) + hA.isHermitian.maxEigenvalue) 1 := by
  refine strongConvexGradientAssumptions_testProblemObj hA.isHermitian hα0 hα1
    hA.minEigenvalue_pos
    (fun x ↦ by simpa using hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x)
    (fun x ↦ ?_) u_star
  have hop : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.le_opNorm _ x
  rwa [hA.posSemidef.l2_opNorm_eq_maxEigenvalue] at hop

/-! ### 4. Non-Degenerate Two-Dimensional Witness and Counterexample -/

/-- Non-diagonal symmetric positive-definite `2 × 2` test matrix `A₂ = !![3, 1; 1, 3]` with
eigenvalues `2` and `4`. -/
def testMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3, 1; 1, 3]

/-- Concrete target minimizer `u^* = (1, -1)ᵀ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def testMinimizer2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

/-- Symmetry of `testMatrix2`. -/
theorem isSymm_testMatrix2 : testMatrix2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [testMatrix2]

/-- Hermitian property of `testMatrix2`. -/
theorem isHermitian_testMatrix2 : testMatrix2.IsHermitian :=
  isSymm_testMatrix2

/-- Positive definiteness of `testMatrix2` (`trace = 6 > 0`, `det = 8 > 0`). -/
theorem posDef_testMatrix2 : testMatrix2.PosDef := by
  rw [isHermitian_testMatrix2.posDef_fin_two_iff_trace_pos_and_det_pos]
  constructor
  · simp [testMatrix2, Matrix.trace_fin_two]
  · simp [testMatrix2, Matrix.det_fin_two]
    norm_num

/-- Minimal eigenvalue `λ_min(testMatrix2) = 2`. -/
theorem minEigenvalue_testMatrix2 : isHermitian_testMatrix2.minEigenvalue = 2 := by
  rw [isHermitian_testMatrix2.minEigenvalue_fin_two]
  have htr : RCLike.re testMatrix2.trace = 6 := by
    simp [testMatrix2, Matrix.trace_fin_two]
    norm_num
  have hdet : RCLike.re testMatrix2.det = 8 := by
    simp [testMatrix2, Matrix.det_fin_two]
    norm_num
  rw [htr, hdet]
  have hsq : Real.sqrt ((6 : ℝ) ^ 2 - 4 * 8) = 2 := by
    rw [show (6 : ℝ) ^ 2 - 4 * 8 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- Maximal eigenvalue `λ_max(testMatrix2) = 4`. -/
theorem maxEigenvalue_testMatrix2 : isHermitian_testMatrix2.maxEigenvalue = 4 := by
  rw [isHermitian_testMatrix2.maxEigenvalue_fin_two]
  have htr : RCLike.re testMatrix2.trace = 6 := by
    simp [testMatrix2, Matrix.trace_fin_two]
    norm_num
  have hdet : RCLike.re testMatrix2.det = 8 := by
    simp [testMatrix2, Matrix.det_fin_two]
    norm_num
  rw [htr, hdet]
  have hsq : Real.sqrt ((6 : ℝ) ^ 2 - 4 * 8) = 2 := by
    rw [show (6 : ℝ) ^ 2 - 4 * 8 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- Concrete 2D instantiation of `StrongConvexGradientAssumptions` on `testMatrix2`, `α = 1 / 2`,
and `testMinimizer2`, with `μ = 2`, `β = 2 ^ (1 / 4) + 4`, and `δ = 1`. -/
theorem strongConvexGradientAssumptions_testProblemObj_two :
    StrongConvexGradientAssumptions
      (testProblemObj testMatrix2 (1 / 2) testMinimizer2)
      2 (1 / 2) ((2 : ℝ) ^ ((1 : ℝ) / 4) + 4) 1 := by
  have h := strongConvexGradientAssumptions_testProblemObj_of_posDef posDef_testMatrix2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1) testMinimizer2
  have hmin : posDef_testMatrix2.isHermitian.minEigenvalue = 2 := minEigenvalue_testMatrix2
  have hmax : posDef_testMatrix2.isHermitian.maxEigenvalue = 4 := maxEigenvalue_testMatrix2
  have hexp : (1 - (1 : ℝ) / 2) / 2 = (1 : ℝ) / 4 := by norm_num
  rw [hmin, hmax, hexp] at h
  simpa using h

/-- Concrete global optimality of `testMinimizer2` for the 2D test problem. -/
theorem isMinOn_testProblemObj_two :
    IsMinOn (testProblemObj testMatrix2 (1 / 2) testMinimizer2) Set.univ testMinimizer2 :=
  isMinOn_testProblemObj (μ := 2) isSymm_testMatrix2 (by norm_num) (by norm_num)
    (fun x ↦ by
      have hmin : posDef_testMatrix2.isHermitian.minEigenvalue = 2 := minEigenvalue_testMatrix2
      have h := posDef_testMatrix2.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
      rw [hmin] at h
      simpa using h)
    testMinimizer2

/-- Counterexample to the dimension-independent constant `β = 1 + λ_max(A)` stated in
`Complexity.tex` line 813 for `n = 2`: on `testMatrix2` (`λ_max = 4`) and `α = 1 / 2`, taking
`u = (1 / √2, 1 / √2)ᵀ` and `v = (0, 0)ᵀ` gives `‖u - v‖ = 1 ≤ 1` while
`‖∇ f(u) - ∇ f(v)‖ > 5 = (1 + 4) * ‖u - v‖ ^ (1 / 2)`. -/
theorem not_isLocallyHolderUniform_one_add_maxEigenvalue_testProblemObj :
    ¬ IsLocallyHolderUniform (1 / 2) (1 + 4) 1
      (gradient (testProblemObj testMatrix2 (1 / 2) testMinimizer2)) := by
  rw [gradient_testProblemObj_eq isSymm_testMatrix2 (by norm_num)]
  intro hholder
  let s : ℝ := 1 / Real.sqrt 2
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, s]
  let v : EuclideanSpace ℝ (Fin 2) := 0
  have huv_norm : ‖u - v‖ = 1 := by
    have hsq : ‖u - v‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [u, v, sub_zero, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hbound := hholder u v (by linarith)
  rw [huv_norm, Real.one_rpow, mul_one] at hbound
  have hdiff0 : (testProblemGrad testMatrix2 (1 / 2) testMinimizer2 u -
      testProblemGrad testMatrix2 (1 / 2) testMinimizer2 v) 0 = 4 * s + s ^ ((1 : ℝ) / 2) := by
    rw [PiLp.sub_apply, testProblemGrad_apply, testProblemGrad_apply]
    simp [u, v, testMatrix2, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two,
      max_eq_left hs_pos.le]
    ring
  have hdiff1 : (testProblemGrad testMatrix2 (1 / 2) testMinimizer2 u -
      testProblemGrad testMatrix2 (1 / 2) testMinimizer2 v) 1 = 4 * s + s ^ ((1 : ℝ) / 2) := by
    rw [PiLp.sub_apply, testProblemGrad_apply, testProblemGrad_apply]
    simp [u, v, testMatrix2, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two,
      max_eq_left hs_pos.le]
    ring
  have hnorm_sq : ‖testProblemGrad testMatrix2 (1 / 2) testMinimizer2 u -
      testProblemGrad testMatrix2 (1 / 2) testMinimizer2 v‖ ^ 2 =
      2 * (4 * s + s ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hdiff0, hdiff1, Real.norm_eq_abs, sq_abs]
    ring
  have hbound_sq : ‖testProblemGrad testMatrix2 (1 / 2) testMinimizer2 u -
      testProblemGrad testMatrix2 (1 / 2) testMinimizer2 v‖ ^ 2 ≤ (1 + 4) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [hnorm_sq] at hbound_sq
  have hsr_pos : 0 < s ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
  have hsr_sq : (s ^ ((1 : ℝ) / 2)) ^ 2 = s := by
    rw [← Real.rpow_natCast (s ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hs_pos.le]
    norm_num
  have hprod_gt : 1 < s * s ^ ((1 : ℝ) / 2) * 2 := by
    have h4 : (s * s ^ ((1 : ℝ) / 2) * 2) ^ 4 = 2 := by
      calc (s * s ^ ((1 : ℝ) / 2) * 2) ^ 4
          = 16 * (s ^ 2) ^ 2 * ((s ^ ((1 : ℝ) / 2)) ^ 2) ^ 2 := by ring
        _ = 16 * (s ^ 2) ^ 3 := by rw [hsr_sq]; ring
        _ = 2 := by rw [hs_sq]; norm_num
    nlinarith [sq_nonneg (s * s ^ ((1 : ℝ) / 2) * 2),
      sq_nonneg ((s * s ^ ((1 : ℝ) / 2) * 2) ^ 2 - 1)]
  have hexpand : 2 * (4 * s + s ^ ((1 : ℝ) / 2)) ^ 2 =
      16 + 8 * (s * s ^ ((1 : ℝ) / 2) * 2) + 2 * s := by
    calc 2 * (4 * s + s ^ ((1 : ℝ) / 2)) ^ 2
        = 32 * s ^ 2 + 8 * (s * s ^ ((1 : ℝ) / 2) * 2) + 2 * (s ^ ((1 : ℝ) / 2)) ^ 2 := by ring
      _ = 16 + 8 * (s * s ^ ((1 : ℝ) / 2) * 2) + 2 * s := by rw [hs_sq, hsr_sq]; ring
  have hs_gt_half : 1 / 2 < s := by
    nlinarith [sq_nonneg (s - 1 / 2)]
  nlinarith [mul_pos hs_pos hsr_pos]

end TestProblem

end Papers.arxiv_2505_03506
