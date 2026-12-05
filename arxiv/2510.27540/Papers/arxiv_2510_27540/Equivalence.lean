module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27540.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.QuasiFejer.Averaged
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Error Bounds and Linear Convergence Equivalence for Averaged Operators

Formalization of Sections 1 and 2 of *Linear Convergence and Error Bounds for Optimization
Without Strong Convexity* (`arXiv:2510.27540v1`):

- Fixed-point invariance under averaging (`fixSet_eq_of_isAveragedOp`) and the basic Fejér-type
  averaged descent inequality (`norm_sub_sq_add_norm_sub_fixedPoint_sq_le`).
- Gradient descent examples (`fixSet_gdOp_eq_gradient_zero`, `fixSet_gdOp_eq_isMinOn`,
  `isNonexpansive_gdOp_iff`, `isAveragedOp_gdOp_iff`) and general sublinear convergence of
  averaged fixed-point iterations (`tendsto_iterate_of_isAveragedOp`,
  `norm_sub_iterate_le_of_isAveragedOp`).
- Equivalence between local error bounds and local linear convergence for averaged operators
  (`infDist_apply_le_of_hasLocalErrorBound`, `linear_convergence_of_hasLocalErrorBound`,
  `hasLocalErrorBound_of_hasLinearConvergenceOn`), together with the two-sided sharp rate bounds
  (`tightErrorBoundConst_and_tightLinearRate_bounds`) and tight quadratic/rotation witnesses
  (`ex_gradTight`, `ex_rotTight`).

## Main declarations

- `fixSet_eq_of_isAveragedOp`, `norm_sub_sq_add_norm_sub_fixedPoint_sq_le`.
- `fixSet_gdOp_eq_gradient_zero`, `fixSet_gdOp_eq_isMinOn`, `gdAuxOp`, `isNonexpansive_gdOp_iff`,
  `isNonexpansive_gdOp_iff_lipschitzWith`, `gdOp_eq_convexComb_gdAuxOp`,
  `isAveragedOp_gdOp_iff_isNonexpansive_gdAuxOp`, `isAveragedOp_gdOp_iff`,
  `isAveragedOp_gdOp_iff_lipschitzWith`.
- `tendsto_iterate_of_isAveragedOp`, `norm_sub_iterate_le_of_isAveragedOp`.
- `infDist_apply_le_of_hasLocalErrorBound`, `hasLinearConvergenceOn_of_hasLocalErrorBound`,
  `linear_convergence_of_hasLocalErrorBound`, `hasLocalErrorBound_of_hasLinearConvergenceOn`,
  `tightErrorBoundConst_and_tightLinearRate_bounds`.
- `ex_gradTight`, `rotOp`, `rotAvgOp`, `ex_rotTight`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`):
  - Section 1 (`\label{ex:gradient}`, L213):
    `fixSet_gdOp_eq_gradient_zero`, `fixSet_gdOp_eq_isMinOn`, `fixSet_eq_of_isAveragedOp`,
    `gdAuxOp`, `isNonexpansive_gdOp_iff`, `isAveragedOp_gdOp_iff`,
    `tendsto_iterate_of_isAveragedOp`, `norm_sub_iterate_le_of_isAveragedOp`.
  - Section 2:
    `norm_sub_sq_add_norm_sub_fixedPoint_sq_le`, `infDist_apply_le_of_hasLocalErrorBound`,
    `linear_convergence_of_hasLocalErrorBound`, `hasLocalErrorBound_of_hasLinearConvergenceOn`,
    `tightErrorBoundConst_and_tightLinearRate_bounds`, `ex_gradTight`, `rotOp`, `rotAvgOp`,
    `ex_rotTight`.

## Formalization Notes

- In Example 2, the paper states smoothness moduli $\lambda/2$ and
  $\lambda/(2\alpha)$ instead of the reciprocals $2/\lambda$ and $2\alpha/\lambda$; the exact
  Lipschitz equivalences are proved in `isNonexpansive_gdOp_iff_lipschitzWith` and
  `isAveragedOp_gdOp_iff_lipschitzWith`, and a counterexample is formalized in
  `Papers/arxiv_2510_27540/ErrataExamples.lean`.
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### Averaged Operator Basic Properties -/

/-- Averaging $F(x) = (1 - \alpha) x + \alpha N(x)$ with $\alpha \in (0, 1)$ preserves the set
of fixed points: $\mathcal{F}_F = \mathcal{F}_N$. -/
theorem fixSet_eq_of_isAveragedOp {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {F N : Euc n → Euc n} (hFN : ∀ x : Euc n, F x = (1 - α) • x + α • N x) :
    fixSet F = fixSet N := by
  ext x
  simp only [mem_fixSet_iff, hFN x]
  have hsub : (1 - α) • x + α • N x = x ↔ α • (N x - x) = 0 := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := α • (N x - x))]
    constructor <;> intro h <;> convert h using 1 <;> module
  rw [hsub, smul_eq_zero, or_iff_right hα.1.ne', sub_eq_zero]

/-- Averaged-operator Fejér descent inequality: for an $\alpha$-averaged
operator $F$ with $\alpha \in (0, 1)$ and any fixed point $\hat{x} \in \mathcal{F}_F$,
$\frac{1 - \alpha}{\alpha} \|F(x) - x\|^2 + \|F(x) - \hat{x}\|^2 \le \|x - \hat{x}\|^2$. -/
theorem norm_sub_sq_add_norm_sub_fixedPoint_sq_le {n : ℕ} {α : ℝ} {F : Euc n → Euc n}
    (hF : IsAveragedOp α F) {xHat : Euc n} (hxHat : xHat ∈ fixSet F) (x : Euc n) :
    (1 - α) / α * ‖F x - x‖ ^ 2 + ‖F x - xHat‖ ^ 2 ≤ ‖x - xHat‖ ^ 2 := by
  have hα0 : 0 < α := hF.1.1
  have h1 := hF.isAveragedOn.norm_krasnoselskiiAvg_sub_sq_le (μ := 1) zero_le_one x hxHat
  simp only [krasnoselskiiAvg_apply, sub_self, zero_smul, zero_add, one_smul] at h1
  rw [norm_sub_rev x (F x)] at h1
  have hcoef : 1 * (1 / α - 1) = (1 - α) / α := by field_simp [hα0.ne']
  rw [hcoef] at h1
  linarith

/-! ### Gradient Descent and Sublinear Convergence -/

/-- Gradient-descent fixed points, critical-point form: for
$\lambda > 0$, the fixed points of $F_{GD}(x) = x - \lambda \nabla f(x)$ are the critical
points $\nabla f(x) = 0$. -/
theorem fixSet_gdOp_eq_gradient_zero {n : ℕ} (f : Euc n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    fixSet (gdOp f lam) = {x : Euc n | gradient f x = 0} := by
  ext x
  simp [gdOp_apply, sub_eq_self, hlam.ne']

/-- Gradient-descent fixed points, optimality form: for a convex
differentiable function $f : \mathbb{R}^n \to \mathbb{R}$ and $\lambda > 0$,
$\mathcal{F}_{F_{GD}} = \arg\min f$. -/
theorem fixSet_gdOp_eq_isMinOn {n : ℕ} {f : Euc n → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {lam : ℝ} (hlam : 0 < lam) :
    fixSet (gdOp f lam) = {x : Euc n | IsMinOn f Set.univ x} := by
  rw [fixSet_gdOp_eq_gradient_zero f hlam]
  ext x
  simp only [mem_ofPred_eq]
  exact (isMinOn_iff_gradient_eq_zero_of_convexOn hf_conv
    (fun y ↦ (hf_diff y).hasGradientAt) x).symm

/-- Auxiliary gradient operator $F_{GD}^\alpha(x) := x - \frac{\lambda}{\alpha} \nabla f(x)$. -/
noncomputable def gdAuxOp {n : ℕ} (f : Euc n → ℝ) (lam α : ℝ) (x : Euc n) : Euc n :=
  x - (lam / α) • gradient f x

/-- Definitional unfolding for `gdAuxOp`. -/
theorem gdAuxOp_def {n : ℕ} (f : Euc n → ℝ) (lam α : ℝ) :
    gdAuxOp f lam α = fun x ↦ x - (lam / α) • gradient f x :=
  rfl

/-- Evaluation lemma for `gdAuxOp`. -/
@[simp]
theorem gdAuxOp_apply {n : ℕ} (f : Euc n → ℝ) (lam α : ℝ) (x : Euc n) :
    gdAuxOp f lam α x = x - (lam / α) • gradient f x :=
  rfl

/-- Nonexpansiveness of gradient descent: for $\lambda > 0$,
$F_{GD}$ is nonexpansive if and only if $\nabla f$ is $(\lambda / 2)$-cocoercive. -/
theorem isNonexpansive_gdOp_iff {n : ℕ} (f : Euc n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsNonexpansive (gdOp f lam) ↔
      ∀ x y : Euc n,
        (lam / 2) * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪x - y, gradient f x - gradient f y⟫_ℝ := by
  rw [isNonexpansive_def]
  refine forall₂_congr fun x y ↦ ?_
  have hsq : ‖gdOp f lam x - gdOp f lam y‖ ≤ ‖x - y‖ ↔
      ‖gdOp f lam x - gdOp f lam y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  have hsub : gdOp f lam x - gdOp f lam y = (x - y) - lam • (gradient f x - gradient f y) := by
    simp only [gdOp_apply, smul_sub]
    abel
  have hexp : ‖(x - y) - lam • (gradient f x - gradient f y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * lam * ⟪x - y, gradient f x - gradient f y⟫_ℝ +
        lam ^ 2 * ‖gradient f x - gradient f y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    ring
  rw [hsq, hsub, hexp]
  constructor
  · intro h
    have hmul : lam * ((lam / 2) * ‖gradient f x - gradient f y‖ ^ 2) ≤
        lam * ⟪x - y, gradient f x - gradient f y⟫_ℝ := by linarith
    exact le_of_mul_le_mul_left hmul hlam
  · intro h
    have hmul : lam * ((lam / 2) * ‖gradient f x - gradient f y‖ ^ 2) ≤
        lam * ⟪x - y, gradient f x - gradient f y⟫_ℝ :=
      mul_le_mul_of_nonneg_left h hlam.le
    linarith

/-- Baillon--Haddad nonexpansiveness of gradient descent: for a
convex differentiable function $f : \mathbb{R}^n \to \mathbb{R}$ and $\lambda > 0$, $F_{GD}$
is nonexpansive if and only if $\nabla f$ is $(2 / \lambda)$-Lipschitz. -/
theorem isNonexpansive_gdOp_iff_lipschitzWith {n : ℕ} {f : Euc n → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {lam : ℝ} (hlam : 0 < lam) :
    IsNonexpansive (gdOp f lam) ↔ LipschitzWith (Real.toNNReal (2 / lam)) (gradient f) := by
  have hM : 0 < 2 / lam := div_pos two_pos hlam
  have hbh := baillon_haddad_isCocoercive_iff_of_hasGradientAt hM
    (fun x ↦ (hf_diff x).hasGradientAt)
  rw [isNonexpansive_gdOp_iff f hlam, lipschitzWith_iff_norm_sub_le,
    Real.coe_toNNReal _ hM.le]
  have hdiv : 1 / (2 / lam) = lam / 2 := one_div_div (2 : ℝ) lam
  rw [hdiv, isCocoercive_iff] at hbh
  constructor
  · intro hcoco
    exact (hbh.mpr fun x y ↦ by rw [real_inner_comm]; exact hcoco x y).2
  · intro hlip x y
    rw [real_inner_comm]
    exact (hbh.mp ⟨hf_conv, hlip⟩) x y

/-- Convex combination decomposition $F_{GD}(x) = (1 - \alpha) x + \alpha F_{GD}^\alpha(x)$
for $\alpha \ne 0$. -/
theorem gdOp_eq_convexComb_gdAuxOp {n : ℕ} (f : Euc n → ℝ) (lam : ℝ) {α : ℝ} (hα : α ≠ 0)
    (x : Euc n) :
    gdOp f lam x = (1 - α) • x + α • gdAuxOp f lam α x := by
  simp only [gdOp_apply, gdAuxOp_apply, sub_smul, one_smul, smul_sub, smul_smul,
    mul_div_cancel₀ _ hα]
  abel

/-- Averagedness of gradient descent via $F_{GD}^\alpha$: for
$\alpha \in (0, 1)$, $F_{GD}$ is $\alpha$-averaged if and only if $F_{GD}^\alpha$ is
nonexpansive. -/
theorem isAveragedOp_gdOp_iff_isNonexpansive_gdAuxOp {n : ℕ} (f : Euc n → ℝ) (lam : ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsAveragedOp α (gdOp f lam) ↔ IsNonexpansive (gdAuxOp f lam α) := by
  rw [isAveragedOp_iff]
  constructor
  · rintro ⟨-, N, hN, hFN⟩
    have hNeq : N = gdAuxOp f lam α := by
      funext x
      have h1 : (1 - α) • x + α • N x = (1 - α) • x + α • gdAuxOp f lam α x :=
        (hFN x).symm.trans (gdOp_eq_convexComb_gdAuxOp f lam hα.1.ne' x)
      exact smul_right_injective (Euc n) hα.1.ne' (add_left_cancel h1)
    rwa [← hNeq]
  · intro hN
    exact ⟨hα, gdAuxOp f lam α, hN, gdOp_eq_convexComb_gdAuxOp f lam hα.1.ne'⟩

/-- Cocoercivity characterization of averaged gradient descent: for
$\lambda > 0$ and $\alpha \in (0, 1)$, $F_{GD}$ is $\alpha$-averaged if and only if $\nabla f$ is
$\frac{\lambda}{2\alpha}$-cocoercive. -/
theorem isAveragedOp_gdOp_iff {n : ℕ} (f : Euc n → ℝ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsAveragedOp α (gdOp f lam) ↔
      ∀ x y : Euc n,
        (lam / (2 * α)) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ⟪x - y, gradient f x - gradient f y⟫_ℝ := by
  have haux : gdAuxOp f lam α = gdOp f (lam / α) := rfl
  rw [isAveragedOp_gdOp_iff_isNonexpansive_gdAuxOp f lam hα, haux,
    isNonexpansive_gdOp_iff f (div_pos hlam hα.1)]
  simp only [div_div, mul_comm α 2]

/-- Lipschitz characterization of averaged gradient descent: for a
convex differentiable function $f : \mathbb{R}^n \to \mathbb{R}$, $\lambda > 0$, and
$\alpha \in (0, 1)$, $F_{GD}$ is $\alpha$-averaged if and only if $\nabla f$ is
$(2\alpha / \lambda)$-Lipschitz. -/
theorem isAveragedOp_gdOp_iff_lipschitzWith {n : ℕ} {f : Euc n → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {lam α : ℝ} (hlam : 0 < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsAveragedOp α (gdOp f lam) ↔
      LipschitzWith (Real.toNNReal (2 * α / lam)) (gradient f) := by
  have haux : gdAuxOp f lam α = gdOp f (lam / α) := rfl
  rw [isAveragedOp_gdOp_iff_isNonexpansive_gdAuxOp f lam hα, haux,
    isNonexpansive_gdOp_iff_lipschitzWith hf_conv hf_diff (div_pos hlam hα.1)]
  have hdiv : 2 / (lam / α) = 2 * α / lam := by field_simp [hlam.ne', hα.1.ne']
  rw [hdiv]

/-- Convergence of averaged fixed-point iterations: any fixed-point
iteration $x_{k+1} = F(x_k)$ of an $\alpha$-averaged operator $F$ on $\mathbb{R}^n$ with
$\mathcal{F}_F \ne \emptyset$ converges to some fixed point $x^* \in \mathcal{F}_F$. -/
theorem tendsto_iterate_of_isAveragedOp {n : ℕ} {α : ℝ} {F : Euc n → Euc n}
    (hF : IsAveragedOp α F) (hfix : (fixSet F).Nonempty)
    {x : ℕ → Euc n} (hx : ∀ k : ℕ, x (k + 1) = F (x k)) :
    ∃ xStar ∈ fixSet F, Tendsto x atTop (𝓝 xStar) := by
  have hkm : x = krasnoselskiiMann F (fun _ ↦ (1 : ℝ)) (x 0) := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hx k, krasnoselskiiMann_succ, ih]
      simp
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) * (1 - α * 1)) := by
    rw [summable_const_iff]
    linarith [hF.1.2]
  obtain ⟨xStar, ⟨hxStar, hweak⟩, _⟩ :=
    hF.isAveragedOn.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann hfix
      (lam := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun _ ↦ one_le_one_div hF.1.1 hF.1.2.le) hdiv (x 0)
  rw [← hkm] at hweak
  have hmem : ∀ k : ℕ, x k ∈ Metric.closedBall xStar ‖x 0 - xStar‖ := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      calc ‖x (k + 1) - xStar‖ = ‖F (x k) - F xStar‖ := by rw [hx k, hxStar]
        _ ≤ ‖x k - xStar‖ := hF.isNonexpansive (x k) xStar
        _ ≤ ‖x 0 - xStar‖ := ih
  exact ⟨xStar, hxStar, TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact
    (isCompact_closedBall xStar ‖x 0 - xStar‖) (Eventually.of_forall hmem) hweak⟩

/-- Sublinear residual rate for averaged fixed-point iterations: for an
$\alpha$-averaged operator $F$, any fixed point $\hat{x} \in \mathcal{F}_F$, and $k \ge 1$, the
residual satisfies
$\|x_{k+1} - x_k\| \le \sqrt{\frac{\alpha}{1 - \alpha}} \|x_0 - \hat{x}\| / \sqrt{k}$. -/
theorem norm_sub_iterate_le_of_isAveragedOp {n : ℕ} {α : ℝ} {F : Euc n → Euc n}
    (hF : IsAveragedOp α F) {xHat : Euc n} (hxHat : xHat ∈ fixSet F)
    {x : ℕ → Euc n} (hx : ∀ k : ℕ, x (k + 1) = F (x k)) {k : ℕ} (hk : 1 ≤ k) :
    ‖x (k + 1) - x k‖ ≤ Real.sqrt (α / (1 - α)) * ‖x 0 - xHat‖ / Real.sqrt k := by
  have hα0 : 0 < α := hF.1.1
  have h1α : 0 < 1 - α := sub_pos.mpr hF.1.2
  have hratio : 0 < (1 - α) / α := div_pos h1α hα0
  have hstep_sq : ∀ j : ℕ,
      (1 - α) / α * ‖x (j + 1) - x j‖ ^ 2 ≤ ‖x j - xHat‖ ^ 2 - ‖x (j + 1) - xHat‖ ^ 2 := by
    intro j
    have h1 := norm_sub_sq_add_norm_sub_fixedPoint_sq_le hF hxHat (x j)
    rw [← hx j] at h1
    linarith
  have hsum_le :
      (1 - α) / α * ∑ j ∈ Finset.range k, ‖x (j + 1) - x j‖ ^ 2 ≤ ‖x 0 - xHat‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range k, (1 - α) / α * ‖x (j + 1) - x j‖ ^ 2
        ≤ ∑ j ∈ Finset.range k, (‖x j - xHat‖ ^ 2 - ‖x (j + 1) - xHat‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hstep_sq j
      _ = ‖x 0 - xHat‖ ^ 2 - ‖x k - xHat‖ ^ 2 :=
          Finset.sum_range_sub' (fun j ↦ ‖x j - xHat‖ ^ 2) k
      _ ≤ ‖x 0 - xHat‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  have hsum_bound :
      ∑ j ∈ Finset.range k, ‖x (j + 1) - x j‖ ^ 2 ≤ (α / (1 - α)) * ‖x 0 - xHat‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (div_pos hα0 h1α).le
    have hinv : (α / (1 - α)) * ((1 - α) / α) = 1 := by field_simp [hα0.ne', h1α.ne']
    rwa [← mul_assoc, hinv, one_mul] at hmul
  have hmono_step : ∀ j : ℕ, ‖x (j + 2) - x (j + 1)‖ ≤ ‖x (j + 1) - x j‖ := by
    intro j
    have h1 := hF.isAveragedOn.norm_sub_krasnoselskiiAvg_le (μ := 1) zero_le_one
      (one_le_one_div hα0 hF.1.2.le) (x j)
    simp only [krasnoselskiiAvg_apply, sub_self, zero_smul, zero_add, one_smul] at h1
    rwa [← hx j, ← hx (j + 1)] at h1
  have hmono : ∀ j m : ℕ, j ≤ m → ‖x (m + 1) - x m‖ ≤ ‖x (j + 1) - x j‖ := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hmono_step m).trans ih
  have hk_mul : (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2 ≤ (α / (1 - α)) * ‖x 0 - xHat‖ ^ 2 := by
    have hterm : ∑ _j ∈ Finset.range k, ‖x (k + 1) - x k‖ ^ 2 ≤
        ∑ j ∈ Finset.range k, ‖x (j + 1) - x j‖ ^ 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j ≤ k := (Finset.mem_range.mp hj).le
      exact pow_le_pow_left₀ (norm_nonneg _) (hmono j k hjk) 2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hterm
    exact hterm.trans hsum_bound
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hdiv_sq : ‖x (k + 1) - x k‖ ^ 2 ≤ ((α / (1 - α)) * ‖x 0 - xHat‖ ^ 2) / k :=
    (le_div_iff₀' hk_pos).mpr hk_mul
  calc ‖x (k + 1) - x k‖
      = Real.sqrt (‖x (k + 1) - x k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((α / (1 - α)) * ‖x 0 - xHat‖ ^ 2) / k) := Real.sqrt_le_sqrt hdiv_sq
    _ = Real.sqrt (α / (1 - α)) * ‖x 0 - xHat‖ / Real.sqrt k := by
        rw [Real.sqrt_div (mul_nonneg (div_pos hα0 h1α).le (sq_nonneg _)),
          Real.sqrt_mul (div_pos hα0 h1α).le, Real.sqrt_sq (norm_nonneg _)]

/-! ### Local Error Bound Implies Local Linear Convergence -/

private lemma exists_closest_mem_fixSet {n : ℕ} {F : Euc n → Euc n} (hF_cont : Continuous F)
    (hfix : (fixSet F).Nonempty) (x : Euc n) :
    ∃ xBar ∈ fixSet F, Metric.infDist x (fixSet F) = ‖x - xBar‖ := by
  obtain ⟨xBar, hxBar, hdist⟩ :=
    (isClosed_fixedPoints hF_cont).exists_infDist_eq_dist hfix x
  exact ⟨xBar, hxBar, by simpa [fixSet_def, dist_eq_norm] using hdist⟩

/-- In $\mathbb{R}^n$, if $\mathcal{F}_F$ is nonempty, closed, and proper ($\mathcal{F}_F \ne
\mathbb{R}^n$), then for every $R > 0$ there exists $y \notin \mathcal{F}_F$ with
$\mathrm{dist}(y, \mathcal{F}_F) \le R$. -/
theorem exists_not_mem_fixSet_infDist_le {n : ℕ} {F : Euc n → Euc n} (hF_cont : Continuous F)
    (hfix : (fixSet F).Nonempty) (hne_univ : fixSet F ≠ Set.univ) {R : ℝ} (hR : 0 < R) :
    ∃ y : Euc n, y ∉ fixSet F ∧ Metric.infDist y (fixSet F) ≤ R := by
  have hcl : IsClosed (fixSet F) := isClosed_fixedPoints hF_cont
  have hnot_open : ¬ IsOpen (fixSet F) := by
    intro hopen
    rcases isClopen_iff.mp ⟨hcl, hopen⟩ with h | h
    · exact hfix.ne_empty h
    · exact hne_univ h
  rw [Metric.isOpen_iff] at hnot_open
  push Not at hnot_open
  obtain ⟨x₀, hx₀, hball⟩ := hnot_open
  obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.mp (hball R hR)
  refine ⟨y, hy_not, ?_⟩
  exact (Metric.infDist_le_dist_of_mem hx₀).trans (Metric.mem_ball.mp hy_ball).le

/-- Whenever $x \notin \mathcal{F}_F$ lies in the error-bound region
$\mathrm{dist}(x, \mathcal{F}_F) \le R$, the radicand $1 - \frac{1 - \alpha}{\alpha K^2}$ is
nonnegative. -/
theorem one_sub_div_nonneg_of_not_mem_fixSet {n : ℕ} {α R K : ℝ} {F : Euc n → Euc n}
    (hF : IsAveragedOp α F) (hfix : (fixSet F).Nonempty) (heb : HasLocalErrorBound F R K)
    {x : Euc n} (hx_not : x ∉ fixSet F) (hxR : Metric.infDist x (fixSet F) ≤ R) :
    0 ≤ 1 - (1 - α) / (α * K ^ 2) := by
  obtain ⟨_, hK, hbound⟩ := heb
  obtain ⟨xBar, hxBar, hdist⟩ := exists_closest_mem_fixSet hF.continuous hfix x
  have hx_ne : x ≠ xBar := fun h ↦ hx_not (h ▸ hxBar)
  have hd_pos : 0 < Metric.infDist x (fixSet F) := by
    rw [hdist]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  have heb_sq : (Metric.infDist x (fixSet F)) ^ 2 ≤ K ^ 2 * ‖F x - x‖ ^ 2 := by
    calc (Metric.infDist x (fixSet F)) ^ 2
        ≤ (K * ‖F x - x‖) ^ 2 := pow_le_pow_left₀ hd_pos.le (hbound x hxR) 2
      _ = K ^ 2 * ‖F x - x‖ ^ 2 := by ring
  have havg := norm_sub_sq_add_norm_sub_fixedPoint_sq_le hF hxBar x
  rw [← hdist] at havg
  have hratio : 0 < (1 - α) / α := div_pos (sub_pos.mpr hF.1.2) hF.1.1
  have h1 : (1 - α) / (α * K ^ 2) * (Metric.infDist x (fixSet F)) ^ 2 ≤
      (1 - α) / α * ‖F x - x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left heb_sq (div_nonneg hratio.le (sq_nonneg K))
    rw [div_div] at hmul
    have hcoef2 : (1 - α) / (α * K ^ 2) * (K ^ 2 * ‖F x - x‖ ^ 2) =
        (1 - α) / α * ‖F x - x‖ ^ 2 := by field_simp [hF.1.1.ne', hK.ne']
    rwa [hcoef2] at hmul
  have h2 : (1 - α) / (α * K ^ 2) * (Metric.infDist x (fixSet F)) ^ 2 ≤
      1 * (Metric.infDist x (fixSet F)) ^ 2 := by
    linarith [sq_nonneg ‖F x - xBar‖]
  have hle : (1 - α) / (α * K ^ 2) ≤ 1 := le_of_mul_le_mul_right h2 (sq_pos_of_pos hd_pos)
  linarith

/-- Whenever $\mathcal{F}_F \ne \mathbb{R}^n$ and `HasLocalErrorBound F R K` holds,
$0 \le 1 - \frac{1 - \alpha}{\alpha K^2}$. -/
theorem one_sub_div_nonneg_of_fixSet_ne_univ {n : ℕ} {α R K : ℝ} {F : Euc n → Euc n}
    (hF : IsAveragedOp α F) (hfix : (fixSet F).Nonempty) (hne_univ : fixSet F ≠ Set.univ)
    (heb : HasLocalErrorBound F R K) :
    0 ≤ 1 - (1 - α) / (α * K ^ 2) := by
  obtain ⟨y, hy_not, hyR⟩ := exists_not_mem_fixSet_infDist_le hF.continuous hfix hne_univ heb.1
  exact one_sub_div_nonneg_of_not_mem_fixSet hF hfix heb hy_not hyR

private lemma sqrt_one_sub_le_one_sub_half {u : ℝ} (hu1 : u ≤ 1) :
    Real.sqrt (1 - u) ≤ 1 - u / 2 := by
  have hnonneg : 0 ≤ 1 - u / 2 := by linarith
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg u]

/-- One-step distance contraction from a local error bound: let
$\alpha \in (0, 1)$, $F$ be $\alpha$-averaged with $\mathcal{F}_F \ne \emptyset$ and
$\mathcal{F}_F \ne \mathbb{R}^n$, and `HasLocalErrorBound F R K`. With
$\rho := \sqrt{1 - \frac{1 - \alpha}{\alpha K^2}}$, we have $0 \le \rho < 1$,
$\rho \le 1 - \frac{1 - \alpha}{2 \alpha K^2}$, and
$\mathrm{dist}(F(x), \mathcal{F}_F) \le \rho \, \mathrm{dist}(x, \mathcal{F}_F)$ whenever
$\mathrm{dist}(x, \mathcal{F}_F) \le R$. -/
theorem infDist_apply_le_of_hasLocalErrorBound {n : ℕ} {α R K : ℝ} {F : Euc n → Euc n}
    (hF : IsAveragedOp α F) (hfix : (fixSet F).Nonempty) (hne_univ : fixSet F ≠ Set.univ)
    (heb : HasLocalErrorBound F R K) :
    let ρ := Real.sqrt (1 - (1 - α) / (α * K ^ 2))
    0 ≤ ρ ∧ ρ < 1 ∧ ρ ≤ 1 - (1 - α) / (2 * α * K ^ 2) ∧
      ∀ x : Euc n, Metric.infDist x (fixSet F) ≤ R →
        Metric.infDist (F x) (fixSet F) ≤ ρ * Metric.infDist x (fixSet F) := by
  dsimp only
  set u := (1 - α) / (α * K ^ 2)
  set ρ := Real.sqrt (1 - u)
  have hα0 : 0 < α := hF.1.1
  have h1α : 0 < 1 - α := sub_pos.mpr hF.1.2
  have hK : 0 < K := heb.2.1
  have hu_pos : 0 < u := div_pos h1α (mul_pos hα0 (sq_pos_of_pos hK))
  have hu_le1 : u ≤ 1 := by
    have hnonneg := one_sub_div_nonneg_of_fixSet_ne_univ hF hfix hne_univ heb
    dsimp only [u]
    linarith
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hρ_upper : ρ ≤ 1 - (1 - α) / (2 * α * K ^ 2) := by
    have hhalf : u / 2 = (1 - α) / (2 * α * K ^ 2) := by
      dsimp only [u]
      field_simp [hα0.ne', hK.ne']
    rw [← hhalf]
    exact sqrt_one_sub_le_one_sub_half hu_le1
  refine ⟨hρ0, hρ1, hρ_upper, fun x hxR ↦ ?_⟩
  obtain ⟨xBar, hxBar, hdist⟩ := exists_closest_mem_fixSet hF.continuous hfix x
  have havg := norm_sub_sq_add_norm_sub_fixedPoint_sq_le hF hxBar x
  have heb_sq : (Metric.infDist x (fixSet F)) ^ 2 ≤ K ^ 2 * ‖F x - x‖ ^ 2 := by
    calc (Metric.infDist x (fixSet F)) ^ 2
        ≤ (K * ‖F x - x‖) ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg (heb.2.2 x hxR) 2
      _ = K ^ 2 * ‖F x - x‖ ^ 2 := by ring
  have hdiff_bound : u * ‖x - xBar‖ ^ 2 ≤ (1 - α) / α * ‖F x - x‖ ^ 2 := by
    rw [← hdist]
    have hmul := mul_le_mul_of_nonneg_left heb_sq
      (div_nonneg (div_pos h1α hα0).le (sq_nonneg K))
    have hcoef1 : ((1 - α) / α) / K ^ 2 * (Metric.infDist x (fixSet F)) ^ 2 =
        u * (Metric.infDist x (fixSet F)) ^ 2 := by
      dsimp only [u]; field_simp [hα0.ne', hK.ne']
    have hcoef2 : ((1 - α) / α) / K ^ 2 * (K ^ 2 * ‖F x - x‖ ^ 2) =
        (1 - α) / α * ‖F x - x‖ ^ 2 := by
      field_simp [hα0.ne', hK.ne']
    linarith
  have hsq_le : (Metric.infDist (F x) (fixSet F)) ^ 2 ≤ (1 - u) * ‖x - xBar‖ ^ 2 := by
    have hinf_le : Metric.infDist (F x) (fixSet F) ≤ ‖F x - xBar‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxBar
    calc (Metric.infDist (F x) (fixSet F)) ^ 2
        ≤ ‖F x - xBar‖ ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
      _ ≤ ‖x - xBar‖ ^ 2 - (1 - α) / α * ‖F x - x‖ ^ 2 := by linarith
      _ ≤ ‖x - xBar‖ ^ 2 - u * ‖x - xBar‖ ^ 2 := by linarith
      _ = (1 - u) * ‖x - xBar‖ ^ 2 := by ring
  calc Metric.infDist (F x) (fixSet F)
      = Real.sqrt ((Metric.infDist (F x) (fixSet F)) ^ 2) :=
        (Real.sqrt_sq Metric.infDist_nonneg).symm
    _ ≤ Real.sqrt ((1 - u) * ‖x - xBar‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = ρ * ‖x - xBar‖ := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)]
    _ = ρ * Metric.infDist x (fixSet F) := by rw [← hdist]

/-- Bridge from `HasLocalErrorBound` to `HasLinearConvergenceOn` for an $\alpha$-averaged
operator. -/
theorem hasLinearConvergenceOn_of_hasLocalErrorBound {n : ℕ} {α R K : ℝ} {F : Euc n → Euc n}
    (hF : IsAveragedOp α F) (hfix : (fixSet F).Nonempty) (hne_univ : fixSet F ≠ Set.univ)
    (heb : HasLocalErrorBound F R K) :
    HasLinearConvergenceOn F R (Real.sqrt (1 - (1 - α) / (α * K ^ 2))) := by
  obtain ⟨hρ0, hρ1, _, hstep⟩ := infDist_apply_le_of_hasLocalErrorBound hF hfix hne_univ heb
  exact ⟨heb.1, hρ0, hρ1, hstep⟩

/-- Linear convergence of iterates and distances from a local error bound:
For an $\alpha$-averaged operator $F$ with $\mathcal{F}_F \ne \emptyset$,
$\mathcal{F}_F \ne \mathbb{R}^n$, and `HasLocalErrorBound F R K`, every fixed-point iteration
$x_{k+1} = F(x_k)$ converges to some $\bar{x} \in \mathcal{F}_F$, and whenever
$\mathrm{dist}(x_k, \mathcal{F}_F) \le R$, both the distance-to-solution and iterate sequences
contract linearly with factors $\rho$ and $\tilde{\rho}$. -/
theorem linear_convergence_of_hasLocalErrorBound {n : ℕ} {α R K : ℝ} {F : Euc n → Euc n}
    (hF : IsAveragedOp α F) (hfix : (fixSet F).Nonempty) (hne_univ : fixSet F ≠ Set.univ)
    (heb : HasLocalErrorBound F R K) {x : ℕ → Euc n} (hx : ∀ k : ℕ, x (k + 1) = F (x k)) :
    let ρ := Real.sqrt (1 - (1 - α) / (α * K ^ 2))
    let rhoTilde := Real.sqrt (1 - (1 + ρ) / 2 * (1 - ρ) ^ 2)
    ∃ xBar ∈ fixSet F, Tendsto x atTop (𝓝 xBar) ∧
      0 ≤ ρ ∧ ρ < 1 ∧ ρ ≤ 1 - (1 - α) / (2 * α * K ^ 2) ∧
      0 ≤ rhoTilde ∧ rhoTilde < 1 ∧
      rhoTilde ≤ 1 - (1 - α) ^ 2 / (16 * α ^ 2 * K ^ 4) ∧
      ∀ k : ℕ, Metric.infDist (x k) (fixSet F) ≤ R →
        Metric.infDist (x (k + 1)) (fixSet F) ≤ ρ * Metric.infDist (x k) (fixSet F) ∧
        ‖x (k + 1) - xBar‖ ≤ rhoTilde * ‖x k - xBar‖ := by
  dsimp only
  set u := (1 - α) / (α * K ^ 2)
  set ρ := Real.sqrt (1 - u)
  set rhoTilde := Real.sqrt (1 - (1 + ρ) / 2 * (1 - ρ) ^ 2)
  have hα0 : 0 < α := hF.1.1
  have h1α : 0 < 1 - α := sub_pos.mpr hF.1.2
  have hK : 0 < K := heb.2.1
  have hu_pos : 0 < u := div_pos h1α (mul_pos hα0 (sq_pos_of_pos hK))
  have hu_le1 : u ≤ 1 := by
    have hnonneg := one_sub_div_nonneg_of_fixSet_ne_univ hF hfix hne_univ heb
    dsimp only [u]
    linarith
  obtain ⟨hρ0, hρ1, hρ_upper, hstep⟩ := infDist_apply_le_of_hasLocalErrorBound hF hfix hne_univ heb
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hρ_sq : 1 - ρ ^ 2 = u := by
    have hsq : ρ ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
    linarith
  have hv_pos : 0 < (1 + ρ) / 2 * (1 - ρ) ^ 2 := by positivity
  have hv_le1 : (1 + ρ) / 2 * (1 - ρ) ^ 2 ≤ 1 := by
    have h1 : 1 + ρ ≤ 2 := by linarith
    have h2 : (1 - ρ) ^ 2 ≤ 1 := pow_le_one₀ h1ρ.le (by linarith)
    nlinarith
  have hrt0 : 0 ≤ rhoTilde := Real.sqrt_nonneg _
  have hrt1 : rhoTilde < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hrt_upper : rhoTilde ≤ 1 - (1 - α) ^ 2 / (16 * α ^ 2 * K ^ 4) := by
    have hu2 : u / 2 ≤ 1 - ρ := by
      have hhalf : u / 2 = (1 - α) / (2 * α * K ^ 2) := by
        dsimp only [u]; field_simp [hα0.ne', hK.ne']
      linarith
    have hpow2 : (u / 2) ^ 2 ≤ (1 - ρ) ^ 2 := pow_le_pow_left₀ (by positivity) hu2 2
    have hv_ge : u ^ 2 / 8 ≤ (1 + ρ) / 2 * (1 - ρ) ^ 2 := by nlinarith
    have hsqrt_le : rhoTilde ≤ 1 - ((1 + ρ) / 2 * (1 - ρ) ^ 2) / 2 :=
      sqrt_one_sub_le_one_sub_half hv_le1
    have hsq_u : u ^ 2 / 16 = (1 - α) ^ 2 / (16 * α ^ 2 * K ^ 4) := by
      dsimp only [u]
      field_simp [hα0.ne', hK.ne']
    linarith
  obtain ⟨xBar, hxBar, hxtend⟩ := tendsto_iterate_of_isAveragedOp hF hfix hx
  refine ⟨xBar, hxBar, hxtend, hρ0, hρ1, hρ_upper, hrt0, hrt1, hrt_upper, fun k hkR ↦ ?_⟩
  have hdk1 : Metric.infDist (x (k + 1)) (fixSet F) ≤ ρ * Metric.infDist (x k) (fixSet F) := by
    rw [hx k]; exact hstep (x k) hkR
  refine ⟨hdk1, ?_⟩
  obtain ⟨p, hp_mem, hp_dist⟩ := exists_closest_mem_fixSet hF.continuous hfix (x (k + 1))
  have hnonexp : ∀ j : ℕ, ‖x (k + 1 + j) - p‖ ≤ ‖x (k + 1) - p‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc ‖x (k + 1 + (j + 1)) - p‖
          = ‖F (x (k + 1 + j)) - F p‖ := by rw [← add_assoc, hx (k + 1 + j), hp_mem]
        _ ≤ ‖x (k + 1 + j) - p‖ := hF.isNonexpansive (x (k + 1 + j)) p
        _ ≤ ‖x (k + 1) - p‖ := ih
  have hxbar_p : ‖xBar - p‖ ≤ Metric.infDist (x (k + 1)) (fixSet F) := by
    have hlim : Tendsto (fun j : ℕ ↦ ‖x (k + 1 + j) - p‖) atTop (𝓝 ‖xBar - p‖) := by
      have hshift : Tendsto (fun j : ℕ ↦ x (k + 1 + j)) atTop (𝓝 xBar) := by
        simpa [Function.comp_def, add_comm] using hxtend.comp (tendsto_add_atTop_nat (k + 1))
      exact (continuous_id.sub continuous_const).norm.continuousAt.tendsto.comp hshift
    rw [hp_dist]
    exact le_of_tendsto hlim (Eventually.of_forall hnonexp)
  have hnext_le_2d : ‖x (k + 1) - xBar‖ ≤ 2 * ρ * Metric.infDist (x k) (fixSet F) := by
    have htri : ‖x (k + 1) - xBar‖ ≤ 2 * Metric.infDist (x (k + 1)) (fixSet F) := by
      calc ‖x (k + 1) - xBar‖
          = ‖(x (k + 1) - p) + (p - xBar)‖ := by abel_nf
        _ ≤ ‖x (k + 1) - p‖ + ‖p - xBar‖ := norm_add_le _ _
        _ = ‖x (k + 1) - p‖ + ‖xBar - p‖ := by rw [norm_sub_rev p xBar]
        _ ≤ Metric.infDist (x (k + 1)) (fixSet F) + Metric.infDist (x (k + 1)) (fixSet F) := by
            rw [← hp_dist]; linarith
        _ = 2 * Metric.infDist (x (k + 1)) (fixSet F) := by ring
    linarith
  have hnext_sq_dist :
      ‖x (k + 1) - xBar‖ ^ 2 ≤ 4 * ρ ^ 2 * (Metric.infDist (x k) (fixSet F)) ^ 2 := by
    calc ‖x (k + 1) - xBar‖ ^ 2
        ≤ (2 * ρ * Metric.infDist (x k) (fixSet F)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnext_le_2d 2
      _ = 4 * ρ ^ 2 * (Metric.infDist (x k) (fixSet F)) ^ 2 := by ring
  have havg_k := norm_sub_sq_add_norm_sub_fixedPoint_sq_le hF hxBar (x k)
  rw [← hx k] at havg_k
  have heb_k : (Metric.infDist (x k) (fixSet F)) ^ 2 ≤ K ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    calc (Metric.infDist (x k) (fixSet F)) ^ 2
        ≤ (K * ‖x (k + 1) - x k‖) ^ 2 :=
          pow_le_pow_left₀ Metric.infDist_nonneg (by rw [hx k]; exact heb.2.2 (x k) hkR) 2
      _ = K ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by ring
  have hdrop : u * (Metric.infDist (x k) (fixSet F)) ^ 2 ≤
      (1 - α) / α * ‖x (k + 1) - x k‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left heb_k
      (div_nonneg (div_pos h1α hα0).le (sq_nonneg K))
    have hcoef1 : ((1 - α) / α) / K ^ 2 * (Metric.infDist (x k) (fixSet F)) ^ 2 =
        u * (Metric.infDist (x k) (fixSet F)) ^ 2 := by
      dsimp only [u]; field_simp [hα0.ne', hK.ne']
    have hcoef2 : ((1 - α) / α) / K ^ 2 * (K ^ 2 * ‖x (k + 1) - x k‖ ^ 2) =
        (1 - α) / α * ‖x (k + 1) - x k‖ ^ 2 := by
      field_simp [hα0.ne', hK.ne']
    linarith
  have hnext_sq_drop :
      ‖x (k + 1) - xBar‖ ^ 2 ≤
        ‖x k - xBar‖ ^ 2 - (1 - ρ ^ 2) * (Metric.infDist (x k) (fixSet F)) ^ 2 := by
    rw [← hρ_sq] at hdrop
    linarith
  have h1ρsq_nn : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have h4ρsq_nn : 0 ≤ 4 * ρ ^ 2 := by positivity
  have hden_pos : 0 < 1 + 3 * ρ ^ 2 := by positivity
  have hcomb : (1 + 3 * ρ ^ 2) * ‖x (k + 1) - xBar‖ ^ 2 ≤ 4 * ρ ^ 2 * ‖x k - xBar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnext_sq_drop h4ρsq_nn
    have h2 := mul_le_mul_of_nonneg_left hnext_sq_dist h1ρsq_nn
    linarith
  have hpoly : 4 * ρ ^ 2 ≤ (1 + 3 * ρ ^ 2) * (1 - (1 + ρ) / 2 * (1 - ρ) ^ 2) := by
    have hgap : (1 + 3 * ρ ^ 2) * (1 - (1 + ρ) / 2 * (1 - ρ) ^ 2) - 4 * ρ ^ 2 =
        (1 - ρ) * (2 * ρ ^ 4 + (ρ ^ 2 - 1) ^ 2 + 2 * ρ) / 2 := by ring
    have hgap_nn : 0 ≤ (1 - ρ) * (2 * ρ ^ 4 + (ρ ^ 2 - 1) ^ 2 + 2 * ρ) / 2 := by positivity
    linarith
  have hcomb2 :
      (1 + 3 * ρ ^ 2) * ‖x (k + 1) - xBar‖ ^ 2 ≤
        (1 + 3 * ρ ^ 2) * ((1 - (1 + ρ) / 2 * (1 - ρ) ^ 2) * ‖x k - xBar‖ ^ 2) := by
    calc (1 + 3 * ρ ^ 2) * ‖x (k + 1) - xBar‖ ^ 2
        ≤ 4 * ρ ^ 2 * ‖x k - xBar‖ ^ 2 := hcomb
      _ ≤ (1 + 3 * ρ ^ 2) * (1 - (1 + ρ) / 2 * (1 - ρ) ^ 2) * ‖x k - xBar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
      _ = (1 + 3 * ρ ^ 2) * ((1 - (1 + ρ) / 2 * (1 - ρ) ^ 2) * ‖x k - xBar‖ ^ 2) := by ring
  have hnext_sq :
      ‖x (k + 1) - xBar‖ ^ 2 ≤ (1 - (1 + ρ) / 2 * (1 - ρ) ^ 2) * ‖x k - xBar‖ ^ 2 :=
    le_of_mul_le_mul_left hcomb2 hden_pos
  calc ‖x (k + 1) - xBar‖
      = Real.sqrt (‖x (k + 1) - xBar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 - (1 + ρ) / 2 * (1 - ρ) ^ 2) * ‖x k - xBar‖ ^ 2) :=
        Real.sqrt_le_sqrt hnext_sq
    _ = rhoTilde * ‖x k - xBar‖ := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)]

/-! ### Converse Error Bound and Tight Rate Bounds -/

/-- Local linear convergence implies a local error bound: if
$F$ has nonempty fixed-point set and satisfies local linear convergence in distance form on
$\{x : \mathrm{dist}(x, \mathcal{F}_F) \le R\}$ with rate $\rho_F \in [0, 1)$, then $F$
satisfies the local error-bound condition on the same neighborhood with constant
$K_F = \frac{1}{1 - \rho_F}$. -/
theorem hasLocalErrorBound_of_hasLinearConvergenceOn {n : ℕ} {F : Euc n → Euc n} {R rhoF : ℝ}
    (hfix : (fixSet F).Nonempty) (hlc : HasLinearConvergenceOn F R rhoF) :
    HasLocalErrorBound F R (1 / (1 - rhoF)) := by
  obtain ⟨hR, _, hrho1, hstep⟩ := hlc
  have h1rho : 0 < 1 - rhoF := sub_pos.mpr hrho1
  refine ⟨hR, one_div_pos.mpr h1rho, fun x hxR ↦ ?_⟩
  have htri : Metric.infDist x (fixSet F) ≤ ‖F x - x‖ + Metric.infDist (F x) (fixSet F) := by
    have hle : Metric.infDist x (fixSet F) - ‖F x - x‖ ≤ Metric.infDist (F x) (fixSet F) := by
      refine (Metric.le_infDist hfix).mpr fun z hz ↦ ?_
      have hx_le : Metric.infDist x (fixSet F) ≤ ‖x - z‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hz
      have htri_vec : ‖x - z‖ ≤ ‖F x - x‖ + ‖F x - z‖ := by
        calc ‖x - z‖ = ‖(F x - z) - (F x - x)‖ := by abel_nf
          _ ≤ ‖F x - z‖ + ‖F x - x‖ := norm_sub_le _ _
          _ = ‖F x - x‖ + ‖F x - z‖ := add_comm _ _
      rw [dist_eq_norm]
      linarith
    linarith
  have hle : (1 - rhoF) * Metric.infDist x (fixSet F) ≤ ‖F x - x‖ := by
    linarith [hstep x hxR]
  exact (le_div_iff₀' h1rho).mpr hle |>.trans_eq (one_div_mul_eq_div _ _).symm

/-- Two-sided sharp rate and error-bound inequalities: for an
$\alpha$-averaged operator $F$ with $\mathcal{F}_F \ne \emptyset$,
$\mathcal{F}_F \ne \mathbb{R}^n$, and $R > 0$ admitting a local error bound, the tightest
error-bound constant $\tilde{K}_F$ and tightest linear convergence rate $\tilde{\rho}_F$ satisfy
all four two-sided bounds. -/
theorem tightErrorBoundConst_and_tightLinearRate_bounds {n : ℕ} {α R K₀ : ℝ}
    {F : Euc n → Euc n} (hF : IsAveragedOp α F) (hfix : (fixSet F).Nonempty)
    (hne_univ : fixSet F ≠ Set.univ) (hR : 0 < R) (heb₀ : HasLocalErrorBound F R K₀) :
    let rhoTilde := tightLinearRate F R
    let kTilde := tightErrorBoundConst F R
    0 < kTilde ∧ 0 ≤ rhoTilde ∧ rhoTilde < 1 ∧
      1 - 1 / kTilde ≤ rhoTilde ∧
      rhoTilde ≤ Real.sqrt (1 - (1 - α) / (α * kTilde ^ 2)) ∧
      Real.sqrt ((1 - α) / (α * (1 - rhoTilde ^ 2))) ≤ kTilde ∧
      kTilde ≤ 1 / (1 - rhoTilde) := by
  dsimp only
  set S : Set (Euc n) := {x : Euc n | x ∉ fixSet F ∧ Metric.infDist x (fixSet F) ≤ R}
  set AK : Set ℝ := (fun x : Euc n ↦ Metric.infDist x (fixSet F) / ‖F x - x‖) '' S
  set Aρ : Set ℝ :=
    (fun x : Euc n ↦ Metric.infDist (F x) (fixSet F) / Metric.infDist x (fixSet F)) '' S
  set kTilde := tightErrorBoundConst F R
  set rhoTilde := tightLinearRate F R
  have hα0 : 0 < α := hF.1.1
  have h1α : 0 < 1 - α := sub_pos.mpr hF.1.2
  have hS_ne : S.Nonempty := exists_not_mem_fixSet_infDist_le hF.continuous hfix hne_univ hR
  have hAK_ne : AK.Nonempty := hS_ne.image _
  have hAρ_ne : Aρ.Nonempty := hS_ne.image _
  have hres_pos : ∀ x ∈ S, 0 < ‖F x - x‖ := fun x hx ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
  have hdist_pos : ∀ x ∈ S, 0 < Metric.infDist x (fixSet F) := by
    intro x hx
    obtain ⟨xBar, hxBar, hdist⟩ := exists_closest_mem_fixSet hF.continuous hfix x
    rw [hdist]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx.1 (h ▸ hxBar))
  have hAK_bdd : BddAbove AK := by
    refine ⟨K₀, ?_⟩
    rintro _ ⟨x, hxS, rfl⟩
    exact (div_le_iff₀ (hres_pos x hxS)).mpr (heb₀.2.2 x hxS.2)
  have hk_pos : 0 < kTilde := by
    obtain ⟨y, hyS⟩ := hS_ne
    have hy_pos : 0 < Metric.infDist y (fixSet F) / ‖F y - y‖ :=
      div_pos (hdist_pos y hyS) (hres_pos y hyS)
    exact hy_pos.trans_le (le_csSup hAK_bdd (mem_image_of_mem _ hyS))
  have heb_kTilde : HasLocalErrorBound F R kTilde := by
    refine ⟨hR, hk_pos, fun x hxR ↦ ?_⟩
    by_cases hxfix : x ∈ fixSet F
    · have h0 : Metric.infDist x (fixSet F) = 0 :=
        Metric.infDist_zero_of_mem hxfix
      rw [h0]
      exact mul_nonneg hk_pos.le (norm_nonneg _)
    · have hxS : x ∈ S := ⟨hxfix, hxR⟩
      exact (div_le_iff₀ (hres_pos x hxS)).mp (le_csSup hAK_bdd (mem_image_of_mem _ hxS))
  obtain ⟨_, hρK_lt1, _, hstep_K⟩ :=
    infDist_apply_le_of_hasLocalErrorBound hF hfix hne_univ heb_kTilde
  set ρK := Real.sqrt (1 - (1 - α) / (α * kTilde ^ 2))
  have hAρ_bdd : BddAbove Aρ := by
    refine ⟨ρK, ?_⟩
    rintro _ ⟨x, hxS, rfl⟩
    exact (div_le_iff₀ (hdist_pos x hxS)).mpr (hstep_K x hxS.2)
  have hbound2 : rhoTilde ≤ ρK := csSup_le hAρ_ne (by
    rintro _ ⟨x, hxS, rfl⟩
    exact (div_le_iff₀ (hdist_pos x hxS)).mpr (hstep_K x hxS.2))
  have hρ_nonneg : 0 ≤ rhoTilde := by
    obtain ⟨y, hyS⟩ := hS_ne
    have hy_nn : 0 ≤ Metric.infDist (F y) (fixSet F) / Metric.infDist y (fixSet F) :=
      div_nonneg Metric.infDist_nonneg (hdist_pos y hyS).le
    exact hy_nn.trans (le_csSup hAρ_bdd (mem_image_of_mem _ hyS))
  have hρ_lt1 : rhoTilde < 1 := hbound2.trans_lt hρK_lt1
  have h1ρ : 0 < 1 - rhoTilde := sub_pos.mpr hρ_lt1
  have hlc_rhoTilde : HasLinearConvergenceOn F R rhoTilde := by
    refine ⟨hR, hρ_nonneg, hρ_lt1, fun x hxR ↦ ?_⟩
    by_cases hxfix : x ∈ fixSet F
    · have h0 : Metric.infDist x (fixSet F) = 0 := Metric.infDist_zero_of_mem hxfix
      have hFx0 : Metric.infDist (F x) (fixSet F) = 0 :=
        Metric.infDist_zero_of_mem (by simp [mem_fixSet_iff.mp hxfix])
      rw [h0, hFx0, mul_zero]
    · have hxS : x ∈ S := ⟨hxfix, hxR⟩
      exact (div_le_iff₀ (hdist_pos x hxS)).mp (le_csSup hAρ_bdd (mem_image_of_mem _ hxS))
  have heb_inv := hasLocalErrorBound_of_hasLinearConvergenceOn hfix hlc_rhoTilde
  have hbound4 : kTilde ≤ 1 / (1 - rhoTilde) := csSup_le hAK_ne (by
    rintro _ ⟨x, hxS, rfl⟩
    exact (div_le_iff₀ (hres_pos x hxS)).mpr (heb_inv.2.2 x hxS.2))
  have hbound1 : 1 - 1 / kTilde ≤ rhoTilde := by
    have hmul : kTilde * (1 - rhoTilde) ≤ 1 := (le_div_iff₀ h1ρ).mp hbound4
    have hdiv : 1 - rhoTilde ≤ 1 / kTilde := (le_div_iff₀' hk_pos).mpr hmul
    linarith
  have hbound3 : Real.sqrt ((1 - α) / (α * (1 - rhoTilde ^ 2))) ≤ kTilde := by
    rw [← Real.sqrt_sq hk_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have hnonneg : 0 ≤ 1 - (1 - α) / (α * kTilde ^ 2) :=
      one_sub_div_nonneg_of_fixSet_ne_univ hF hfix hne_univ heb_kTilde
    have hsq : rhoTilde ^ 2 ≤ 1 - (1 - α) / (α * kTilde ^ 2) := by
      calc rhoTilde ^ 2 ≤ ρK ^ 2 := pow_le_pow_left₀ hρ_nonneg hbound2 2
        _ = 1 - (1 - α) / (α * kTilde ^ 2) := Real.sq_sqrt hnonneg
    have h1ρsq : 0 < 1 - rhoTilde ^ 2 := by nlinarith
    have hαk : 0 < α * kTilde ^ 2 := mul_pos hα0 (sq_pos_of_pos hk_pos)
    have hle1 : (1 - α) / (α * kTilde ^ 2) ≤ 1 - rhoTilde ^ 2 := by linarith
    have hle2 : 1 - α ≤ (1 - rhoTilde ^ 2) * (α * kTilde ^ 2) := (div_le_iff₀ hαk).mp hle1
    rw [div_le_iff₀ (mul_pos hα0 h1ρsq)]
    nlinarith
  exact ⟨hk_pos, hρ_nonneg, hρ_lt1, hbound1, hbound2, hbound3, hbound4⟩

/-! ### Sharpness Witnesses for Two-Sided Rate Bounds -/

private lemma image_eq_singleton_of_nonempty {α β : Type*} {s : Set α} (hs : s.Nonempty)
    (g : α → β) (c : β) (hg : ∀ x ∈ s, g x = c) :
    g '' s = {c} := by
  ext y
  simp only [mem_image, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · rintro rfl
    obtain ⟨x₀, hx₀⟩ := hs
    exact ⟨x₀, hx₀, hg x₀ hx₀⟩

/-- Sharpness witness for the left rate bound: for
$f(x) = \frac{1}{2} \|x\|^2$ on $\mathbb{R}^n$ ($n \ge 1$) and $\lambda \in (0, 1)$,
$F_{GD}(x) = (1 - \lambda) x$, $\mathcal{F}_{F_{GD}} = \{0\}$,
$\tilde{K}_{F_{GD}} = 1 / \lambda$, and $\tilde{\rho}_{F_{GD}} = 1 - \lambda =
1 - 1 / \tilde{K}_{F_{GD}}$. -/
theorem ex_gradTight {n : ℕ} (hn : 1 ≤ n) {lam R : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hR : 0 < R) :
    let f : Euc n → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    (∀ x : Euc n, gdOp f lam x = (1 - lam) • x) ∧
      fixSet (gdOp f lam) = {0} ∧
      tightErrorBoundConst (gdOp f lam) R = 1 / lam ∧
      tightLinearRate (gdOp f lam) R = 1 - lam ∧
      tightLinearRate (gdOp f lam) R = 1 - 1 / tightErrorBoundConst (gdOp f lam) R := by
  dsimp only
  set f : Euc n → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hgrad : ∀ x : Euc n, gradient f x = x := by
    intro x
    have hd : HasFDerivAt f (innerSL ℝ x) x := by
      convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ) using 1
      ext v
      simp [nsmul_eq_mul]
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hd).gradient
  have hgd : ∀ x : Euc n, gdOp f lam x = (1 - lam) • x := by
    intro x
    rw [gdOp_apply, hgrad x]
    module
  have hfix : fixSet (gdOp f lam) = {0} := by
    ext x
    simp only [mem_fixSet_iff, hgd x, mem_singleton_iff]
    have hsub : (1 - lam) • x = x ↔ lam • x = 0 := by
      constructor
      · intro h
        have h' : x - (1 - lam) • x = 0 := sub_eq_zero.mpr h.symm
        convert h' using 1
        module
      · intro h
        have h' : (1 - lam) • x - x = -(lam • x) := by module
        rw [← sub_eq_zero, h', h, neg_zero]
    rw [hsub, smul_eq_zero, or_iff_right hlam.1.ne']
  set S : Set (Euc n) :=
    {x : Euc n | x ∉ fixSet (gdOp f lam) ∧ Metric.infDist x (fixSet (gdOp f lam)) ≤ R}
  have hS_ne : S.Nonempty := by
    let u : Euc n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
    refine ⟨R • u, ?_, ?_⟩
    · rw [hfix, mem_singleton_iff, smul_eq_zero, not_or]
      refine ⟨hR.ne', fun hu0 ↦ ?_⟩
      simp [hu0] at hu
    · rw [hfix, Metric.infDist_singleton, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hR.le, hu, mul_one]
  have hK : tightErrorBoundConst (gdOp f lam) R = 1 / lam := by
    rw [tightErrorBoundConst_def]
    have himg : ((fun x : Euc n ↦ Metric.infDist x (fixSet (gdOp f lam)) / ‖gdOp f lam x - x‖) ''
        S) = {1 / lam} := by
      refine image_eq_singleton_of_nonempty hS_ne _ _ fun x hxS ↦ ?_
      have hx0 : x ≠ 0 := by simpa [hfix] using hxS.1
      have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have hres : gdOp f lam x - x = (-lam) • x := by rw [hgd x]; module
      rw [hfix, Metric.infDist_singleton, dist_zero_right, hres, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos hlam.1]
      field_simp [hlam.1.ne', hxn]
    rw [himg, csSup_singleton]
  have hρ : tightLinearRate (gdOp f lam) R = 1 - lam := by
    rw [tightLinearRate_def]
    have himg : ((fun x : Euc n ↦
        Metric.infDist (gdOp f lam x) (fixSet (gdOp f lam)) /
          Metric.infDist x (fixSet (gdOp f lam))) '' S) = {1 - lam} := by
      refine image_eq_singleton_of_nonempty hS_ne _ _ fun x hxS ↦ ?_
      have hx0 : x ≠ 0 := by simpa [hfix] using hxS.1
      have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      rw [hfix, Metric.infDist_singleton, Metric.infDist_singleton, dist_zero_right,
        dist_zero_right, hgd x, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam.2.le)]
      field_simp [hxn]
    rw [himg, csSup_singleton]
  refine ⟨hgd, hfix, hK, hρ, ?_⟩
  rw [hK, hρ]
  field_simp [hlam.1.ne']

/-- Counterclockwise planar rotation by angle $\theta$ on $\mathbb{R}^2$. -/
noncomputable def rotOp (θ : ℝ) (x : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]

/-- Definitional unfolding for `rotOp`. -/
theorem rotOp_def (θ : ℝ) :
    rotOp θ = fun x : Euc 2 ↦
      WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1] :=
  rfl

/-- First coordinate of `rotOp θ x`. -/
@[simp]
theorem rotOp_apply_zero (θ : ℝ) (x : Euc 2) :
    rotOp θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 :=
  rfl

/-- Second coordinate of `rotOp θ x`. -/
@[simp]
theorem rotOp_apply_one (θ : ℝ) (x : Euc 2) :
    rotOp θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 :=
  rfl

/-- Half-averaged planar rotation operator $F_\theta(x) = \frac{1}{2}(x + N_\theta(x))$. -/
noncomputable def rotAvgOp (θ : ℝ) (x : Euc 2) : Euc 2 :=
  (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • rotOp θ x

/-- Definitional unfolding for `rotAvgOp`. -/
theorem rotAvgOp_def (θ : ℝ) :
    rotAvgOp θ = fun x : Euc 2 ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • rotOp θ x :=
  rfl

/-- Evaluation lemma for `rotAvgOp`. -/
@[simp]
theorem rotAvgOp_apply (θ : ℝ) (x : Euc 2) :
    rotAvgOp θ x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • rotOp θ x :=
  rfl

private lemma norm_sq_eucTwo (v : Euc 2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- The planar rotation $N_\theta$ is nonexpansive for every $\theta \in \mathbb{R}$. -/
theorem isNonexpansive_rotOp (θ : ℝ) : IsNonexpansive (rotOp θ) := by
  intro x y
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eucTwo, norm_sq_eucTwo]
  simp only [PiLp.sub_apply, rotOp_apply_zero, rotOp_apply_one]
  have htrig := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Half-averaged rotation $F_\theta$ is $(1 / 2)$-averaged for every $\theta \in \mathbb{R}$. -/
theorem isAveragedOp_rotAvgOp (θ : ℝ) : IsAveragedOp (1 / 2 : ℝ) (rotAvgOp θ) := by
  refine ⟨⟨by norm_num, by norm_num⟩, rotOp θ, isNonexpansive_rotOp θ, fun x ↦ ?_⟩
  rw [rotAvgOp_apply]
  norm_num

/-- Norm identity $\|F_\theta(x)\| = \cos(\theta / 2) \|x\|$ for $\theta \in (0, \pi)$. -/
theorem norm_rotAvgOp {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (x : Euc 2) :
    ‖rotAvgOp θ x‖ = Real.cos (θ / 2) * ‖x‖ := by
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hsq : ‖rotAvgOp θ x‖ ^ 2 = (Real.cos (θ / 2) * ‖x‖) ^ 2 := by
    rw [norm_sq_eucTwo, mul_pow, norm_sq_eucTwo]
    simp only [rotAvgOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotOp_apply_zero, rotOp_apply_one]
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hhalf : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (θ / 2)
    linear_combination ((1 / 4 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)) * htrig +
      ((1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)) * hhalf
  calc ‖rotAvgOp θ x‖ = Real.sqrt (‖rotAvgOp θ x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((Real.cos (θ / 2) * ‖x‖) ^ 2) := by rw [hsq]
    _ = Real.cos (θ / 2) * ‖x‖ := Real.sqrt_sq (mul_nonneg hcos_pos.le (norm_nonneg _))

/-- Residual norm identity $\|F_\theta(x) - x\| = \sin(\theta / 2) \|x\|$ for
$\theta \in (0, \pi)$. -/
theorem norm_rotAvgOp_sub_self {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (x : Euc 2) :
    ‖rotAvgOp θ x - x‖ = Real.sin (θ / 2) * ‖x‖ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hsq : ‖rotAvgOp θ x - x‖ ^ 2 = (Real.sin (θ / 2) * ‖x‖) ^ 2 := by
    rw [norm_sq_eucTwo, mul_pow, norm_sq_eucTwo]
    simp only [rotAvgOp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotOp_apply_zero, rotOp_apply_one]
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hhalf : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (θ / 2)
    have htrig2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ / 2)
    linear_combination ((1 / 4 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)) * htrig -
      ((1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)) * hhalf -
      ((x 0) ^ 2 + (x 1) ^ 2) * htrig2
  calc ‖rotAvgOp θ x - x‖ = Real.sqrt (‖rotAvgOp θ x - x‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((Real.sin (θ / 2) * ‖x‖) ^ 2) := by rw [hsq]
    _ = Real.sin (θ / 2) * ‖x‖ := Real.sqrt_sq (mul_nonneg hsin_pos.le (norm_nonneg _))

/-- For $\theta \in (0, \pi)$, $0$ is the unique fixed point of $F_\theta$. -/
theorem fixSet_rotAvgOp {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    fixSet (rotAvgOp θ) = {0} := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  ext x
  simp only [mem_fixSet_iff, mem_singleton_iff]
  rw [← sub_eq_zero, ← norm_eq_zero, norm_rotAvgOp_sub_self hθ x, mul_eq_zero,
    or_iff_right hsin_pos.ne', norm_eq_zero]

/-- Sharpness witness for the right rate bound at $\alpha = 1/2$: for
$\theta \in (0, \pi)$ and $R > 0$, the half-averaged rotation $F_\theta$ satisfies
$\tilde{K}_{F_\theta} = 1 / \sin(\theta / 2)$ and $\tilde{\rho}_{F_\theta} = \cos(\theta / 2) =
\sqrt{1 - 1 / \tilde{K}_{F_\theta}^2}$. -/
theorem ex_rotTight {θ R : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (hR : 0 < R) :
    IsNonexpansive (rotOp θ) ∧
      IsAveragedOp (1 / 2 : ℝ) (rotAvgOp θ) ∧
      fixSet (rotAvgOp θ) = {0} ∧
      (∀ x : Euc 2, ‖rotAvgOp θ x‖ = Real.cos (θ / 2) * ‖x‖) ∧
      (∀ x : Euc 2, ‖rotAvgOp θ x - x‖ = Real.sin (θ / 2) * ‖x‖) ∧
      tightErrorBoundConst (rotAvgOp θ) R = 1 / Real.sin (θ / 2) ∧
      tightLinearRate (rotAvgOp θ) R = Real.cos (θ / 2) ∧
      tightLinearRate (rotAvgOp θ) R =
        Real.sqrt (1 - 1 / (tightErrorBoundConst (rotAvgOp θ) R) ^ 2) := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hfix := fixSet_rotAvgOp hθ
  set S : Set (Euc 2) :=
    {x : Euc 2 | x ∉ fixSet (rotAvgOp θ) ∧ Metric.infDist x (fixSet (rotAvgOp θ)) ≤ R}
  have hS_ne : S.Nonempty := by
    let u : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
    refine ⟨R • u, ?_, ?_⟩
    · rw [hfix, mem_singleton_iff, smul_eq_zero, not_or]
      refine ⟨hR.ne', fun hu0 ↦ ?_⟩
      simp [hu0] at hu
    · rw [hfix, Metric.infDist_singleton, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hR.le, hu, mul_one]
  have hK : tightErrorBoundConst (rotAvgOp θ) R = 1 / Real.sin (θ / 2) := by
    rw [tightErrorBoundConst_def]
    have himg : ((fun x : Euc 2 ↦
        Metric.infDist x (fixSet (rotAvgOp θ)) / ‖rotAvgOp θ x - x‖) '' S) =
        {1 / Real.sin (θ / 2)} := by
      refine image_eq_singleton_of_nonempty hS_ne _ _ fun x hxS ↦ ?_
      have hx0 : x ≠ 0 := by simpa [hfix] using hxS.1
      have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      rw [hfix, Metric.infDist_singleton, dist_zero_right, norm_rotAvgOp_sub_self hθ x]
      field_simp [hsin_pos.ne', hxn]
    rw [himg, csSup_singleton]
  have hρ : tightLinearRate (rotAvgOp θ) R = Real.cos (θ / 2) := by
    rw [tightLinearRate_def]
    have himg : ((fun x : Euc 2 ↦
        Metric.infDist (rotAvgOp θ x) (fixSet (rotAvgOp θ)) /
          Metric.infDist x (fixSet (rotAvgOp θ))) '' S) = {Real.cos (θ / 2)} := by
      refine image_eq_singleton_of_nonempty hS_ne _ _ fun x hxS ↦ ?_
      have hx0 : x ≠ 0 := by simpa [hfix] using hxS.1
      have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      rw [hfix, Metric.infDist_singleton, Metric.infDist_singleton, dist_zero_right,
        dist_zero_right, norm_rotAvgOp hθ x]
      field_simp [hxn]
    rw [himg, csSup_singleton]
  refine ⟨isNonexpansive_rotOp θ, isAveragedOp_rotAvgOp θ, hfix, norm_rotAvgOp hθ,
    norm_rotAvgOp_sub_self hθ, hK, hρ, ?_⟩
  rw [hK, hρ]
  have hid : 1 - 1 / (1 / Real.sin (θ / 2)) ^ 2 = Real.cos (θ / 2) ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq (θ / 2)
    have hdiv : 1 / (1 / Real.sin (θ / 2)) ^ 2 = Real.sin (θ / 2) ^ 2 := by
      field_simp [hsin_pos.ne']
    linarith
  rw [hid, Real.sqrt_sq hcos_pos.le]

end Papers.arxiv_2510_27540
