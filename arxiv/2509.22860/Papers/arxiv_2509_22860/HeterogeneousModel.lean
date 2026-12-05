module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2509_22860.FixedTimeModel
public import Papers.arxiv_2509_22860.UniversalModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Two-Worker Heterogeneous Distributed Stochastic Quadratic Model

Constructs a genuine two-dimensional (`d = 2`), two-worker (`n = 2`) heterogeneous distributed
stochastic quadratic optimization instance on sample space `Bool` together with heterogeneous
worker computation speeds `τ = ![1, 4]`, jointly witnessing all problem and timing assumptions
of Ringleader ASGD under standard Lean axioms.

## Main declarations

- **Orthonormal anchors and Rademacher probability model**: `heterogeneousAnchor`,
  `bernoulliSign`, `bernoulliHalf`, `instIsProbabilityMeasureBernoulliHalf`,
  `integrable_bernoulliHalf`, `integral_bernoulliHalf`, `heterogeneousMeasure`,
  `instIsProbabilityMeasureHeterogeneousMeasure`.
- **Stochastic quadratic loss, gradients, variance, smoothness, and suboptimality gap**:
  `heterogeneousQuadLoss`, `localObj_heterogeneousQuadLoss`,
  `heterogeneousQuadLoss_nonidentical`, `gradient_localObj_heterogeneousQuadLoss`,
  `minSmoothConst_localObj_heterogeneousQuadLoss`, `sampleGrad_heterogeneousQuadLoss`,
  `variance_heterogeneousQuadLoss`, `boundedStochasticVariance_heterogeneousQuadLoss`,
  `hasJointSmoothness_heterogeneousQuadLoss`, `hasLowerBound_heterogeneousQuadLoss`,
  `suboptimalityGap_heterogeneousQuadLoss_zero_pos`.
- **Heterogeneous worker speeds (`τ 0 = 1 < 4 = τ 1`)**: `heterogeneousTau`,
  `heterogeneousTau_pos`, `heterogeneousTau_strictMono`, `strictMono_heterogeneousTau`,
  `isWorkerClock_fixedCompTime_heterogeneousTau`, `isComputePower_constPower_heterogeneousTau`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 2.1 (`sec:compute_times`), Eq. `eq:problem`, and
  Section 2.3 (`sec:assumption`, Assumptions `ass:stochastic_variance_bounded`,
  `ass:lipschitz_constant`, and `ass:lower_bound`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open InnerProductSpace MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### Orthonormal Anchors and Symmetric Rademacher Measure on `Bool` -/

section AnchorsAndBernoulli

/-- Canonical orthonormal anchor vectors `e₀ = (1, 0)` and `e₁ = (0, 1)` in `ℝ²` serving as the
distinct local minimizers of the two workers' quadratic objectives. -/
def heterogeneousAnchor (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i 1

theorem heterogeneousAnchor_def :
    heterogeneousAnchor = fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ) := by rfl

@[simp]
theorem heterogeneousAnchor_apply (i : Fin 2) :
    heterogeneousAnchor i = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- The two workers' local minimizer anchors `e₀` and `e₁` in `ℝ²` are distinct. -/
theorem heterogeneousAnchor_zero_ne_one :
    heterogeneousAnchor 0 ≠ heterogeneousAnchor 1 := by
  intro h
  have h0 : heterogeneousAnchor 0 0 = heterogeneousAnchor 1 0 := congrArg (fun v ↦ v 0) h
  simp [heterogeneousAnchor_apply] at h0

/-- Each worker's anchor vector `e_i` has unit Euclidean norm `‖e_i‖ = 1`. -/
theorem norm_heterogeneousAnchor (i : Fin 2) : ‖heterogeneousAnchor i‖ = 1 := by
  simp [heterogeneousAnchor_apply]

/-- Symmetric Rademacher sign `+1` / `-1` on `Bool`. -/
def bernoulliSign (ξ : Bool) : ℝ := if ξ then 1 else -1

theorem bernoulliSign_def : bernoulliSign = fun ξ : Bool ↦ if ξ then (1 : ℝ) else -1 := by rfl

theorem bernoulliSign_apply (ξ : Bool) : bernoulliSign ξ = if ξ then 1 else -1 := by rfl

@[simp] theorem bernoulliSign_true : bernoulliSign true = 1 := by rfl

@[simp] theorem bernoulliSign_false : bernoulliSign false = -1 := by rfl

/-- Each Rademacher sign `bernoulliSign ξ` has unit norm `‖bernoulliSign ξ‖ = 1`. -/
theorem norm_bernoulliSign (ξ : Bool) : ‖bernoulliSign ξ‖ = 1 := by
  cases ξ <;> norm_num [bernoulliSign]

/-- Fair `Bernoulli(1/2)` probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
def bernoulliHalf : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

theorem bernoulliHalf_def :
    bernoulliHalf =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `bernoulliHalf` is a genuine probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliHalf : IsProbabilityMeasure bernoulliHalf := by
  refine ⟨?_⟩; rw [bernoulliHalf_def]; simp [ENNReal.inv_two_add_inv_two]

/-- Every normed-space-valued function on `Bool` is integrable under `bernoulliHalf`. -/
theorem integrable_bernoulliHalf {E : Type*} [NormedAddCommGroup E] (F : Bool → E) :
    Integrable F bernoulliHalf :=
  Integrable.of_finite

/-- Exact two-point expectation formula under `bernoulliHalf`. -/
theorem integral_bernoulliHalf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Bool → E) :
    ∫ ξ, F ξ ∂bernoulliHalf = (2⁻¹ : ℝ) • F true + (2⁻¹ : ℝ) • F false := by
  have ht : Integrable F ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (Integrable.of_finite (μ := Measure.dirac true)).smul_measure (by simp)
  have hf : Integrable F ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by simp)
  rw [bernoulliHalf_def, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

/-- Per-worker sample distribution assigning `bernoulliHalf` to each worker `i : Fin 2`. -/
def heterogeneousMeasure (_i : Fin 2) : Measure Bool := bernoulliHalf

theorem heterogeneousMeasure_def : heterogeneousMeasure = fun _ : Fin 2 ↦ bernoulliHalf := by rfl

@[simp]
theorem heterogeneousMeasure_apply (i : Fin 2) : heterogeneousMeasure i = bernoulliHalf := by rfl

/-- Each worker's local sample distribution `heterogeneousMeasure i` is a probability measure. -/
instance instIsProbabilityMeasureHeterogeneousMeasure (i : Fin 2) :
    IsProbabilityMeasure (heterogeneousMeasure i) := by
  rw [heterogeneousMeasure_apply]; infer_instance

end AnchorsAndBernoulli

/-! ### Heterogeneous Stochastic Quadratic Loss, Gradients, Variance, and Smoothness -/

section QuadraticObjective

/-- Local stochastic quadratic loss on `ℝ² × Bool` across `n = 2` workers with distinct local
curvatures (`1` on worker `0`, `2` on worker `1`), distinct minimizers `e₀, e₁`, and mean-zero
Rademacher linear tilt `bernoulliSign ξ * ⟪e_i, x⟫` inducing exact unit gradient variance. -/
def heterogeneousQuadLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) : ℝ :=
  (if i = 0 then (1 / 2 : ℝ) else 1) * ‖x - heterogeneousAnchor i‖ ^ 2 +
    bernoulliSign ξ * ⟪heterogeneousAnchor i, x⟫

theorem heterogeneousQuadLoss_def :
    heterogeneousQuadLoss = fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) ↦
      (if i = 0 then (1 / 2 : ℝ) else 1) * ‖x - heterogeneousAnchor i‖ ^ 2 +
        bernoulliSign ξ * ⟪heterogeneousAnchor i, x⟫ := by rfl

theorem heterogeneousQuadLoss_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) :
    heterogeneousQuadLoss i x ξ =
      (if i = 0 then (1 / 2 : ℝ) else 1) * ‖x - heterogeneousAnchor i‖ ^ 2 +
        bernoulliSign ξ * ⟪heterogeneousAnchor i, x⟫ := by rfl

/-- Exact closed form of worker `i`'s expected local objective
`f_i(x) = E_{ξ ~ D_i}[f_i(x; ξ)]`. -/
theorem localObj_heterogeneousQuadLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    localObj heterogeneousQuadLoss heterogeneousMeasure i x =
      (if i = 0 then (1 / 2 : ℝ) else 1) * ‖x - heterogeneousAnchor i‖ ^ 2 := by
  rw [localObj_apply, heterogeneousMeasure_apply, integral_bernoulliHalf]
  simp only [heterogeneousQuadLoss_apply, bernoulliSign_true, bernoulliSign_false, smul_eq_mul]
  ring

/-- The two workers' local objectives are genuinely distinct (`f_0 ≠ f_1`). -/
theorem heterogeneousQuadLoss_nonidentical :
    localObj heterogeneousQuadLoss heterogeneousMeasure 0 ≠
      localObj heterogeneousQuadLoss heterogeneousMeasure 1 := by
  intro h
  have h0 := congrFun h 0
  rw [localObj_heterogeneousQuadLoss, localObj_heterogeneousQuadLoss] at h0
  simp only [Fin.isValue, ↓reduceIte, zero_sub, norm_neg, norm_heterogeneousAnchor] at h0
  norm_num at h0

private theorem hasGradientAt_const_mul_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (a x : H) :
    HasGradientAt (fun y : H ↦ c * ‖y - a‖ ^ 2) ((2 * c) • (x - a)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((((hasFDerivAt_id x).sub_const a).norm_sq).const_mul c).congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
    innerSL_apply_apply, toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, nsmul_eq_mul,
    smul_eq_mul]
  ring

private theorem hasGradientAt_const_mul_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : ℝ) (a x : H) :
    HasGradientAt (fun y : H ↦ s * ⟪a, y⟫) (s • a) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : (fun y : H ↦ s * ⟪a, y⟫) = fun y : H ↦ toDual ℝ H (s • a) y := by
    ext y
    simp [toDual_apply_apply]
  rw [hlin]
  exact (toDual ℝ H (s • a)).hasFDerivAt

private theorem hasGradientAt_localObj_heterogeneousQuadLoss (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (localObj heterogeneousQuadLoss heterogeneousMeasure i)
      ((if i = 0 then (1 : ℝ) else 2) • (x - heterogeneousAnchor i)) x := by
  have hfun : localObj heterogeneousQuadLoss heterogeneousMeasure i =
      fun y ↦ (if i = 0 then (1 / 2 : ℝ) else 1) * ‖y - heterogeneousAnchor i‖ ^ 2 :=
    funext (localObj_heterogeneousQuadLoss i)
  have hc : 2 * (if i = 0 then (1 / 2 : ℝ) else 1) = if i = 0 then (1 : ℝ) else 2 := by
    split_ifs <;> norm_num
  rw [hfun, ← hc]
  exact hasGradientAt_const_mul_norm_sub_sq _ (heterogeneousAnchor i) x

private theorem hasGradientAt_heterogeneousQuadLoss (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) :
    HasGradientAt (fun y ↦ heterogeneousQuadLoss i y ξ)
      ((if i = 0 then (1 : ℝ) else 2) • (x - heterogeneousAnchor i) +
        bernoulliSign ξ • heterogeneousAnchor i) x := by
  have hc : 2 * (if i = 0 then (1 / 2 : ℝ) else 1) = if i = 0 then (1 : ℝ) else 2 := by
    split_ifs <;> norm_num
  have hquad : HasGradientAt
      (fun y ↦ (if i = 0 then (1 / 2 : ℝ) else 1) * ‖y - heterogeneousAnchor i‖ ^ 2)
      ((if i = 0 then (1 : ℝ) else 2) • (x - heterogeneousAnchor i)) x := by
    rw [← hc]
    exact hasGradientAt_const_mul_norm_sub_sq _ (heterogeneousAnchor i) x
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hquad.hasFDerivAt.add
    (hasGradientAt_const_mul_inner (bernoulliSign ξ) (heterogeneousAnchor i) x).hasFDerivAt

/-- Every local objective `localObj heterogeneousQuadLoss heterogeneousMeasure i` is globally
differentiable on `ℝ²`. -/
theorem differentiable_localObj_heterogeneousQuadLoss (i : Fin 2) :
    Differentiable ℝ (localObj heterogeneousQuadLoss heterogeneousMeasure i) :=
  fun x ↦ (hasGradientAt_localObj_heterogeneousQuadLoss i x).differentiableAt

/-- Exact gradient of worker `i`'s local objective: `(x - e₀)` for worker `0` and `2 • (x - e₁)`
for worker `1`. -/
theorem gradient_localObj_heterogeneousQuadLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (localObj heterogeneousQuadLoss heterogeneousMeasure i) x =
      (if i = 0 then (1 : ℝ) else 2) • (x - heterogeneousAnchor i) :=
  (hasGradientAt_localObj_heterogeneousQuadLoss i x).gradient

/-- Exact sample gradient `∇_x f_i(x; ξ)` of worker `i`'s stochastic quadratic loss. -/
theorem sampleGrad_heterogeneousQuadLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (ξ : Bool) :
    sampleGrad heterogeneousQuadLoss i x ξ =
      (if i = 0 then (1 : ℝ) else 2) • (x - heterogeneousAnchor i) +
        bernoulliSign ξ • heterogeneousAnchor i := by
  rw [sampleGrad_apply]
  exact (hasGradientAt_heterogeneousQuadLoss i x ξ).gradient

/-- Worker `0` and worker `1` have distinct minimal smoothness constants `1` and `2`. -/
theorem minSmoothConst_localObj_heterogeneousQuadLoss (i : Fin 2) :
    minSmoothConst (localObj heterogeneousQuadLoss heterogeneousMeasure i) =
      if i = 0 then 1 else 2 := by
  set c : ℝ := if i = 0 then (1 : ℝ) else 2
  have hc_nonneg : 0 ≤ c := by simp only [c]; split_ifs <;> norm_num
  have hlip : TauCeti.HasLipschitzGrad c
      (localObj heterogeneousQuadLoss heterogeneousMeasure i)
      (gradient (localObj heterogeneousQuadLoss heterogeneousMeasure i)) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨hc_nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hf := (hasGradientAt_localObj_heterogeneousQuadLoss i x).hasFDerivAt
      rw [gradient_localObj_heterogeneousQuadLoss]
      convert hf using 1
      ext w
      simp
    · rw [gradient_localObj_heterogeneousQuadLoss, gradient_localObj_heterogeneousQuadLoss,
        ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hc_nonneg]
  refine le_antisymm (minSmoothConst_le hlip) ?_
  have hmin := (hasLipschitzGrad_minSmoothConst ⟨c, hlip⟩).lipschitz (heterogeneousAnchor i) 0
  rw [gradient_localObj_heterogeneousQuadLoss, gradient_localObj_heterogeneousQuadLoss] at hmin
  simp only [sub_self, smul_zero, zero_sub, sub_zero, smul_neg, sub_neg_eq_add, zero_add,
    norm_smul, Real.norm_of_nonneg hc_nonneg, norm_heterogeneousAnchor, mul_one, c] at hmin
  exact hmin

/-- Every worker's sample gradient has exact unit variance `1 > 0` at every point `x ∈ ℝ²`. -/
theorem variance_heterogeneousQuadLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ ξ, ‖sampleGrad heterogeneousQuadLoss i x ξ -
        gradient (localObj heterogeneousQuadLoss heterogeneousMeasure i) x‖ ^ 2
      ∂(heterogeneousMeasure i)) = 1 := by
  have hnorm : ∀ ξ : Bool,
      ‖sampleGrad heterogeneousQuadLoss i x ξ -
          gradient (localObj heterogeneousQuadLoss heterogeneousMeasure i) x‖ ^ 2 = 1 := by
    intro ξ
    rw [sampleGrad_heterogeneousQuadLoss, gradient_localObj_heterogeneousQuadLoss,
      add_sub_cancel_left, norm_smul, norm_bernoulliSign, norm_heterogeneousAnchor, mul_one,
      one_pow]
  simp_rw [hnorm, heterogeneousMeasure_apply, integral_bernoulliHalf]
  norm_num

/-- `heterogeneousQuadLoss` satisfies unbiased bounded stochastic gradient variance with positive
variance parameter `σ = 1`. -/
theorem boundedStochasticVariance_heterogeneousQuadLoss :
    BoundedStochasticVariance heterogeneousQuadLoss heterogeneousMeasure 1 := by
  rw [boundedStochasticVariance_iff]
  refine ⟨by norm_num, fun i ξ x ↦ (hasGradientAt_heterogeneousQuadLoss i x ξ).differentiableAt,
    ?_, fun i x ↦ by rw [heterogeneousMeasure_apply]; exact integrable_bernoulliHalf _, ?_,
    fun i x ↦ by rw [heterogeneousMeasure_apply]; exact integrable_bernoulliHalf _,
    fun i x ↦ by rw [variance_heterogeneousQuadLoss]; norm_num⟩
  · intro i
    have hsign : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ bernoulliSign p.2) :=
      (continuous_of_discreteTopology (f := bernoulliSign)).comp continuous_snd
    have hcont : Continuous
        (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
          sampleGrad heterogeneousQuadLoss i p.1 p.2) := by
      simp_rw [sampleGrad_heterogeneousQuadLoss]
      exact ((continuous_fst.sub (continuous_const (y := heterogeneousAnchor i))).const_smul
        (if i = 0 then (1 : ℝ) else 2)).add
        (hsign.smul (continuous_const (y := heterogeneousAnchor i)))
    exact hcont.measurable
  · intro i x
    rw [heterogeneousMeasure_apply, integral_bernoulliHalf, sampleGrad_heterogeneousQuadLoss,
      sampleGrad_heterogeneousQuadLoss, gradient_localObj_heterogeneousQuadLoss,
      bernoulliSign_true, bernoulliSign_false]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- `localObj heterogeneousQuadLoss heterogeneousMeasure` is jointly `2`-smooth
(`IsJointSmooth 2`). -/
theorem isJointSmooth_heterogeneousQuadLoss :
    IsJointSmooth 2 (localObj heterogeneousQuadLoss heterogeneousMeasure) := by
  set f := localObj heterogeneousQuadLoss heterogeneousMeasure
  rw [isJointSmooth_iff]
  refine ⟨by norm_num, differentiable_localObj_heterogeneousQuadLoss, fun x y ↦ ?_⟩
  rw [gradient_finiteSumObj differentiable_localObj_heterogeneousQuadLoss x, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity),
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : ‖gradient (f 0) x - gradient (f 0) (y 0)‖ ≤ 2 * ‖x - y 0‖ := by
    simp only [f, gradient_localObj_heterogeneousQuadLoss, Fin.isValue, ↓reduceIte, one_smul,
      sub_sub_sub_cancel_right]
    linarith [norm_nonneg (x - y 0)]
  have h1 : ‖gradient (f 1) x - gradient (f 1) (y 1)‖ ≤ 2 * ‖x - y 1‖ := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [f, gradient_localObj_heterogeneousQuadLoss, h10, ↓reduceIte, ← smul_sub,
      sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), le_rfl]
  have htri : (2 : ℝ)⁻¹ *
      ‖(gradient (f 0) x - gradient (f 0) (y 0)) + (gradient (f 1) x - gradient (f 1) (y 1))‖ ≤
      ‖x - y 0‖ + ‖x - y 1‖ := by
    linarith [(norm_add_le _ _).trans (add_le_add h0 h1)]
  have hsq := pow_le_pow_left₀ (by positivity) htri 2
  nlinarith [sq_nonneg (‖x - y 0‖ - ‖x - y 1‖)]

/-- `localObj heterogeneousQuadLoss heterogeneousMeasure` has strict positive joint averaged
smoothness with constant `L = 2` (`HasJointSmoothness 2`). -/
theorem hasJointSmoothness_heterogeneousQuadLoss :
    HasJointSmoothness 2 (localObj heterogeneousQuadLoss heterogeneousMeasure) :=
  hasJointSmoothness_iff.2 ⟨by norm_num, isJointSmooth_heterogeneousQuadLoss⟩

/-- The global objective is uniformly bounded below by `f^* = 0` on `ℝ²`. -/
theorem hasLowerBound_heterogeneousQuadLoss :
    HasLowerBound 0 (globalObj heterogeneousQuadLoss heterogeneousMeasure) := by
  rw [hasLowerBound_iff]; intro x
  rw [globalObj_apply, Fin.sum_univ_two, localObj_heterogeneousQuadLoss,
    localObj_heterogeneousQuadLoss]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte, h10]; positivity

/-- Exact value `f(0) = 3 / 4` of the global objective at the origin `x₀ = 0`. -/
theorem globalObj_heterogeneousQuadLoss_zero :
    globalObj heterogeneousQuadLoss heterogeneousMeasure 0 = 3 / 4 := by
  rw [globalObj_apply, Fin.sum_univ_two, localObj_heterogeneousQuadLoss,
    localObj_heterogeneousQuadLoss]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte, h10, zero_sub, norm_neg, norm_heterogeneousAnchor]
  norm_num

/-- Strict positive initial suboptimality gap `Δ = f(0) - 0 = 3 / 4 > 0` at `x₀ = 0`. -/
theorem suboptimalityGap_heterogeneousQuadLoss_zero_pos :
    0 < suboptimalityGap (globalObj heterogeneousQuadLoss heterogeneousMeasure) 0 0 := by
  rw [suboptimalityGap_apply, globalObj_heterogeneousQuadLoss_zero]; norm_num

end QuadraticObjective

/-! ### Heterogeneous Two-Worker Speeds (`τ 0 = 1 < 4 = τ 1`) -/

section HeterogeneousSpeeds

/-- Heterogeneous per-gradient computation times `τ = ![1, 4]` for `n = 2` workers. -/
def heterogeneousTau : Fin 2 → ℝ := ![1, 4]

theorem heterogeneousTau_def : heterogeneousTau = ![1, 4] := by rfl

@[simp] theorem heterogeneousTau_zero : heterogeneousTau 0 = 1 := by rfl

@[simp] theorem heterogeneousTau_one : heterogeneousTau 1 = 4 := by rfl

/-- Every worker in `heterogeneousTau` has strictly positive per-gradient computation time. -/
theorem heterogeneousTau_pos : ∀ i : Fin 2, 0 < heterogeneousTau i := by
  intro i; fin_cases i <;> norm_num [heterogeneousTau]

/-- Worker `0` is strictly faster than worker `1` (`τ 0 = 1 < 4 = τ 1`). -/
theorem heterogeneousTau_strictMono : heterogeneousTau 0 < heterogeneousTau 1 := by
  norm_num [heterogeneousTau]

/-- `heterogeneousTau` is strictly increasing across worker indices `Fin 2`. -/
theorem strictMono_heterogeneousTau : StrictMono heterogeneousTau := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [heterogeneousTau]

/-- `fixedCompTime heterogeneousTau` forms a valid asynchronous worker clock family. -/
theorem isWorkerClock_fixedCompTime_heterogeneousTau :
    IsWorkerClock (fixedCompTime heterogeneousTau) :=
  isWorkerClock_fixedCompTime heterogeneousTau_pos

/-- `constPower heterogeneousTau` forms a valid universal compute-power profile. -/
theorem isComputePower_constPower_heterogeneousTau :
    IsComputePower (constPower heterogeneousTau) :=
  isComputePower_constPower heterogeneousTau_pos

end HeterogeneousSpeeds

end Papers.arxiv_2509_22860
