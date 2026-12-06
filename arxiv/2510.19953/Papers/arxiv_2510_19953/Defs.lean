module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaocong Ma, Heng Huang, "On the Optimal
   Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization", arXiv:2510.19953
   (v1), https://arxiv.org/abs/2510.19953. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Instances.PNat
public import TauCeti.Probability.Distributions.Uniform.Finite
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
public import TauCeti.Probability.Distributions.Zipf.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Core Definitions for Unbiased Zeroth-Order Gradient Estimators

This module formalizes the core definitions, probability measures, estimator constructions, and
foundational identities for Shaocong Ma and Heng Huang, "On the Optimal Construction of Unbiased
Gradient Estimators for Zeroth-Order Optimization", `arXiv:2510.19953v1`, verified under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2510_19953.diffQuotient`, `diffRemainder`, `telescopingTerm`,
  `telescopingSummand`: finite-difference quotients, first-order Taylor remainders, and
  telescoping expectation summands.
* `Papers.arxiv_2510_19953.IsPositivePMF`, `IsStepsizeSeq`, `varrho`, `varrhoENNReal`,
  `varphi`, `varphiENNReal`: positive discrete sampling laws on `ℕ+`, vanishing perturbation
  stepsize sequences, and variance functionals.
* `Papers.arxiv_2510_19953.HasIsotropicSecondMoment`, `scaledSphereMeasure`: isotropic
  direction distributions on `EuclideanSpace ℝ (Fin d)` and the uniform measure on the sphere of
  radius `√d`.
* `Papers.arxiv_2510_19953.InUnbiasedFamily`, `uniformFinMeasure`, `estimatorP4`,
  `rawEstimatorP3`, `estimatorP3`, `rawEstimatorP2`, `estimatorP2`, `rawEstimatorP1`,
  `estimatorP1`: the unbiased estimator family and the four specific `P_1`--`P_4` constructions.
* `Papers.arxiv_2510_19953.estimatorJointMeasure`, `gradientMSE`, `estimatorVarianceENNReal`,
  `estimatorVariance`: joint sampling measure, gradient mean-squared error, and vector estimator
  variance.
* `Papers.arxiv_2510_19953.tailStepsize`, `geometricPMF`, `geometricStepsize`, `zipfPMF`,
  `zipfStepsize`: reverse tail stepsize schedule and the geometric and Zipf instantiations.
-/

public section

namespace Papers.arxiv_2510_19953

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

/-- Scoped discrete measurable space on `ℕ+` for probability measures induced by `PMF ℕ+`. -/
@[nolint defsWithUnderscore]
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Every subset of `ℕ+` is measurable under the discrete measurable space. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/-! ### 1. Finite-Difference Quotients, Remainder & Telescoping Terms -/

/-- Forward finite-difference directional quotient `(f (x + μ • v) - f x) / μ`. -/
@[nolint defsWithUnderscore]
noncomputable def diffQuotient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : ℝ :=
  (f (x + μ • v) - f x) / μ

theorem diffQuotient_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    diffQuotient f x v = fun μ ↦ (f (x + μ • v) - f x) / μ := by rfl

@[simp, grind =]
theorem diffQuotient_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    diffQuotient f x v μ = (f (x + μ • v) - f x) / μ := by rfl

/-- First-order finite-difference remainder `(f (x + μ • v) - f x - μ * ⟪∇ f x, v⟫_ℝ) / μ`. -/
@[nolint defsWithUnderscore]
noncomputable def diffRemainder {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : ℝ :=
  (f (x + μ • v) - f x - μ * ⟪∇ f x, v⟫_ℝ) / μ

theorem diffRemainder_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    diffRemainder f x v = fun μ ↦ (f (x + μ • v) - f x - μ * ⟪∇ f x, v⟫_ℝ) / μ := by rfl

@[simp, grind =]
theorem diffRemainder_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    diffRemainder f x v μ = (f (x + μ • v) - f x - μ * ⟪∇ f x, v⟫_ℝ) / μ := by rfl

theorem diffQuotient_eq_inner_add_diffRemainder {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : μ ≠ 0) :
    diffQuotient f x v μ = ⟪∇ f x, v⟫_ℝ + diffRemainder f x v μ := by
  rw [diffQuotient_apply, diffRemainder_apply]
  field_simp
  ring

theorem diffQuotient_sub_diffQuotient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) {μ₁ μ₂ : ℝ} (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) :
    diffQuotient f x v μ₁ - diffQuotient f x v μ₂ =
      diffRemainder f x v μ₁ - diffRemainder f x v μ₂ := by
  rw [diffQuotient_eq_inner_add_diffRemainder f x v h₁,
    diffQuotient_eq_inner_add_diffRemainder f x v h₂]
  ring

theorem tendsto_diffQuotient_nhdsWithin_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (diffQuotient f x v) (𝓝[≠] 0) (𝓝 (lineDeriv ℝ f x v)) := by
  have hline : HasLineDerivAt ℝ f (lineDeriv ℝ f x v) x v := by
    rw [hf.lineDeriv_eq_fderiv]
    exact hf.hasFDerivAt.hasLineDerivAt v
  refine (hasLineDerivAt_iff_tendsto_slope_zero.mp hline).congr fun t ↦ ?_
  rw [diffQuotient_apply, smul_eq_mul, inv_mul_eq_div]

theorem tendsto_diffQuotient_nhdsWithin_zero_inner {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (diffQuotient f x v) (𝓝[≠] 0) (𝓝 ⟪∇ f x, v⟫_ℝ) := by
  rw [inner_gradient_left, ← hf.lineDeriv_eq_fderiv]
  exact tendsto_diffQuotient_nhdsWithin_zero hf v

theorem abs_diffRemainder_le {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f)) (x v : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : μ ≠ 0) :
    |diffRemainder f x v μ| ≤ L / 2 * |μ| * ‖v‖ ^ 2 := by
  have hpos : 0 < |μ| := abs_pos.mpr hμ
  rw [diffRemainder_apply, abs_div, div_le_iff₀ hpos]
  have h := hsmooth.abs_sub_sub_inner_le x (x + μ • v)
  have hsub : x + μ • v - x = μ • v := add_sub_cancel_left x (μ • v)
  rw [hsub, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  calc |f (x + μ • v) - f x - μ * ⟪∇ f x, v⟫_ℝ|
      ≤ L / 2 * (μ ^ 2 * ‖v‖ ^ 2) := h
    _ = L / 2 * |μ| * ‖v‖ ^ 2 * |μ| := by rw [← sq_abs μ]; ring

/-- Telescoping conditional expectation target
`diffQuotient f x v (μ 1) + (diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / p_n`. -/
@[nolint defsWithUnderscore]
noncomputable def telescopingTerm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ)
    (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffQuotient f x v (μ 1) +
    (diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal

theorem telescopingTerm_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ)
    (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d)) :
    telescopingTerm f μ p x = fun n v ↦
      diffQuotient f x v (μ 1) +
        (diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal := by rfl

@[simp, grind =]
theorem telescopingTerm_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ)
    (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    telescopingTerm f μ p x n v =
      diffQuotient f x v (μ 1) +
        (diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal := by rfl

theorem telescopingTerm_eq_inner_add_diffRemainder {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ+)
    (v : EuclideanSpace ℝ (Fin d)) (h1 : μ 1 ≠ 0) (hn : μ n ≠ 0) (hn1 : μ (n + 1) ≠ 0) :
    telescopingTerm f μ p x n v =
      ⟪∇ f x, v⟫_ℝ + diffRemainder f x v (μ 1) +
        (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal := by
  rw [telescopingTerm_apply, diffQuotient_eq_inner_add_diffRemainder f x v h1,
    diffQuotient_sub_diffQuotient f x v hn1 hn]

/-- Probability-weighted telescoping summand `(p n).toReal * telescopingTerm f μ p x n v`. -/
@[nolint defsWithUnderscore]
noncomputable def telescopingSummand {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ)
    (p : PMF ℕ+) (x v : EuclideanSpace ℝ (Fin d)) (n : ℕ+) : ℝ :=
  (p n).toReal * telescopingTerm f μ p x n v

theorem telescopingSummand_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ)
    (p : PMF ℕ+) (x v : EuclideanSpace ℝ (Fin d)) :
    telescopingSummand f μ p x v = fun n ↦ (p n).toReal * telescopingTerm f μ p x n v := by rfl

@[simp, grind =]
theorem telescopingSummand_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ)
    (p : PMF ℕ+) (x v : EuclideanSpace ℝ (Fin d)) (n : ℕ+) :
    telescopingSummand f μ p x v n = (p n).toReal * telescopingTerm f μ p x n v := by rfl

theorem telescopingSummand_eq_of_ne_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x v : EuclideanSpace ℝ (Fin d)) {n : ℕ+} (hp : p n ≠ 0) :
    telescopingSummand f μ p x v n =
      (p n).toReal * diffQuotient f x v (μ 1) +
        (diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) := by
  have hp_real : (p n).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hp, p.apply_ne_top n⟩
  rw [telescopingSummand_apply, telescopingTerm_apply, mul_add, mul_div_cancel₀ _ hp_real]

/-! ### 2. Positive PMFs, Perturbation Stepsize Sequences, `varrho` & `varphi` -/

/-- A probability mass function on `ℕ+` assigning strictly positive mass to every `n : ℕ+`. -/
@[nolint defsWithUnderscore]
def IsPositivePMF (p : PMF ℕ+) : Prop := ∀ n : ℕ+, p n ≠ 0

theorem isPositivePMF_def (p : PMF ℕ+) : IsPositivePMF p = (∀ n : ℕ+, p n ≠ 0) := by rfl

@[simp, grind =]
theorem isPositivePMF_iff {p : PMF ℕ+} : IsPositivePMF p ↔ ∀ n : ℕ+, p n ≠ 0 := Iff.rfl

theorem IsPositivePMF.pos {p : PMF ℕ+} (hp : IsPositivePMF p) (n : ℕ+) : 0 < p n :=
  pos_iff_ne_zero.mpr (hp n)

theorem IsPositivePMF.lt_one {p : PMF ℕ+} (hp : IsPositivePMF p) (n : ℕ+) : p n < 1 := by
  refine lt_of_le_of_ne (p.coe_le_one n) fun h1 ↦ ?_
  have hsupp : p.support = {n} := (p.apply_eq_one_iff n).mp h1
  have hmem : n + 1 ∈ p.support := (p.mem_support_iff (n + 1)).mpr (hp (n + 1))
  rw [hsupp, Set.mem_singleton_iff] at hmem
  exact (PNat.lt_add_right n 1).ne' hmem

theorem IsPositivePMF.toReal_pos {p : PMF ℕ+} (hp : IsPositivePMF p) (n : ℕ+) :
    0 < (p n).toReal :=
  ENNReal.toReal_pos (hp n) (p.apply_ne_top n)

theorem IsPositivePMF.toReal_ne_zero {p : PMF ℕ+} (hp : IsPositivePMF p) (n : ℕ+) :
    (p n).toReal ≠ 0 :=
  (hp.toReal_pos n).ne'

theorem IsPositivePMF.toReal_lt_one {p : PMF ℕ+} (hp : IsPositivePMF p) (n : ℕ+) :
    (p n).toReal < 1 := by
  simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top (hp.lt_one n)

theorem hasSum_pmf_toReal {α : Type*} (p : PMF α) : HasSum (fun a ↦ (p a).toReal) 1 := by
  have h := ENNReal.hasSum_toReal p.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at h
  exact h

theorem summable_pmf_toReal {α : Type*} (p : PMF α) : Summable (fun a ↦ (p a).toReal) :=
  (hasSum_pmf_toReal p).summable

@[scoped simp]
theorem tsum_pmf_toReal {α : Type*} (p : PMF α) : ∑' a, (p a).toReal = 1 :=
  (hasSum_pmf_toReal p).tsum_eq

/-- A positive perturbation stepsize sequence `μ : ℕ+ → ℝ` converging to `0` as `n → ∞`. -/
@[nolint defsWithUnderscore]
def IsStepsizeSeq (μ : ℕ+ → ℝ) : Prop :=
  (∀ n : ℕ+, 0 < μ n) ∧ Tendsto μ atTop (𝓝 0)

theorem isStepsizeSeq_def (μ : ℕ+ → ℝ) :
    IsStepsizeSeq μ = ((∀ n : ℕ+, 0 < μ n) ∧ Tendsto μ atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isStepsizeSeq_iff {μ : ℕ+ → ℝ} :
    IsStepsizeSeq μ ↔ (∀ n : ℕ+, 0 < μ n) ∧ Tendsto μ atTop (𝓝 0) := Iff.rfl

theorem IsStepsizeSeq.pos {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) (n : ℕ+) : 0 < μ n := hμ.1 n

theorem IsStepsizeSeq.nonneg {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) (n : ℕ+) : 0 ≤ μ n :=
  (hμ.pos n).le

theorem IsStepsizeSeq.ne_zero {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) (n : ℕ+) : μ n ≠ 0 :=
  (hμ.pos n).ne'

theorem IsStepsizeSeq.tendsto_zero {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) :
    Tendsto μ atTop (𝓝 0) := hμ.2

theorem IsStepsizeSeq.tendsto_nhdsWithin_ne_zero {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) :
    Tendsto μ atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨hμ.tendsto_zero, Eventually.of_forall hμ.ne_zero⟩

theorem tendsto_diffQuotient_stepsizeSeq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin d)) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) :
    Tendsto (fun n ↦ diffQuotient f x v (μ n)) atTop (𝓝 (lineDeriv ℝ f x v)) :=
  (tendsto_diffQuotient_nhdsWithin_zero hf v).comp hμ.tendsto_nhdsWithin_ne_zero

theorem isStepsizeSeq_of_summable {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hsum : Summable μ) : IsStepsizeSeq μ := by
  refine ⟨hpos, ?_⟩
  have hnat : Tendsto (fun k : ℕ ↦ μ (Nat.succPNat k)) atTop (𝓝 0) :=
    (hsum.comp_injective Nat.succPNat_injective).tendsto_atTop_zero
  refine (hnat.comp OrderIso.pnatIsoNat.tendsto_atTop).congr fun n ↦ ?_
  have hn : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
    rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
  exact congrArg μ hn

/-- Extended nonnegative series `∑' n, ENNReal.ofReal ((μ (n + 1) - μ n)^2 / p_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def varrhoENNReal (μ : ℕ+ → ℝ) (p : PMF ℕ+) : ℝ≥0∞ :=
  ∑' n : ℕ+, ENNReal.ofReal ((μ (n + 1) - μ n) ^ 2 / (p n).toReal)

theorem varrhoENNReal_def (μ : ℕ+ → ℝ) (p : PMF ℕ+) :
    varrhoENNReal μ p = ∑' n : ℕ+, ENNReal.ofReal ((μ (n + 1) - μ n) ^ 2 / (p n).toReal) := by
  rfl

/-- Variance functional `ϱ = ∑' n, (μ (n + 1) - μ n)^2 / p_n`. -/
@[nolint defsWithUnderscore]
noncomputable def varrho (μ : ℕ+ → ℝ) (p : PMF ℕ+) : ℝ :=
  ∑' n : ℕ+, (μ (n + 1) - μ n) ^ 2 / (p n).toReal

theorem varrho_def (μ : ℕ+ → ℝ) (p : PMF ℕ+) :
    varrho μ p = ∑' n : ℕ+, (μ (n + 1) - μ n) ^ 2 / (p n).toReal := by rfl

/-- Extended nonnegative series `∑' n, ENNReal.ofReal ((μ n)^2 / p_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def varphiENNReal (μ : ℕ+ → ℝ) (p : PMF ℕ+) : ℝ≥0∞ :=
  ∑' n : ℕ+, ENNReal.ofReal ((μ n) ^ 2 / (p n).toReal)

theorem varphiENNReal_def (μ : ℕ+ → ℝ) (p : PMF ℕ+) :
    varphiENNReal μ p = ∑' n : ℕ+, ENNReal.ofReal ((μ n) ^ 2 / (p n).toReal) := by rfl

/-- Variance functional `φ = ∑' n, (μ n)^2 / p_n`. -/
@[nolint defsWithUnderscore]
noncomputable def varphi (μ : ℕ+ → ℝ) (p : PMF ℕ+) : ℝ :=
  ∑' n : ℕ+, (μ n) ^ 2 / (p n).toReal

theorem varphi_def (μ : ℕ+ → ℝ) (p : PMF ℕ+) :
    varphi μ p = ∑' n : ℕ+, (μ n) ^ 2 / (p n).toReal := by rfl

theorem varrho_nonneg (μ : ℕ+ → ℝ) (p : PMF ℕ+) : 0 ≤ varrho μ p := by
  rw [varrho_def]
  exact tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

theorem varphi_nonneg (μ : ℕ+ → ℝ) (p : PMF ℕ+) : 0 ≤ varphi μ p := by
  rw [varphi_def]
  exact tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

theorem varrhoENNReal_eq_ofReal {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    (h : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal)) :
    varrhoENNReal μ p = ENNReal.ofReal (varrho μ p) := by
  rw [varrhoENNReal_def, varrho_def]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) h).symm

theorem varphiENNReal_eq_ofReal {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    (h : Summable (fun n : ℕ+ ↦ (μ n) ^ 2 / (p n).toReal)) :
    varphiENNReal μ p = ENNReal.ofReal (varphi μ p) := by
  rw [varphiENNReal_def, varphi_def]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) h).symm

/-! ### 3. Isotropic Direction Distributions & Scaled Sphere Measure -/

/-- A probability measure `V` on `EuclideanSpace ℝ (Fin d)` has isotropic second moment
(`𝔼[v v^⊤] = I_d`) when `v` is square-integrable and `∫ ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ dV = ⟪u, w⟫_ℝ` for
all `u, w`. -/
@[nolint defsWithUnderscore]
def HasIsotropicSecondMoment {d : ℕ} (V : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure V ∧ MemLp id 2 V ∧
    ∀ u w : EuclideanSpace ℝ (Fin d), ∫ v, ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ ∂V = ⟪u, w⟫_ℝ

theorem hasIsotropicSecondMoment_def {d : ℕ} (V : Measure (EuclideanSpace ℝ (Fin d))) :
    HasIsotropicSecondMoment V =
      (IsProbabilityMeasure V ∧ MemLp id 2 V ∧
        ∀ u w : EuclideanSpace ℝ (Fin d), ∫ v, ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ ∂V = ⟪u, w⟫_ℝ) := by rfl

@[simp, grind =]
theorem hasIsotropicSecondMoment_iff {d : ℕ} {V : Measure (EuclideanSpace ℝ (Fin d))} :
    HasIsotropicSecondMoment V ↔
      IsProbabilityMeasure V ∧ MemLp id 2 V ∧
        ∀ u w : EuclideanSpace ℝ (Fin d), ∫ v, ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ ∂V = ⟪u, w⟫_ℝ := Iff.rfl

theorem HasIsotropicSecondMoment.isProbabilityMeasure {d : ℕ}
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V) :
    IsProbabilityMeasure V := hV.1

theorem HasIsotropicSecondMoment.memLp_id {d : ℕ}
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V) :
    MemLp id 2 V := hV.2.1

theorem HasIsotropicSecondMoment.integrable_norm_sq {d : ℕ}
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) V := by
  simpa using hV.memLp_id.integrable_norm_pow two_ne_zero

theorem HasIsotropicSecondMoment.integrable_inner_smul {d : ℕ}
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V)
    (g : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪g, v⟫_ℝ • v) V := by
  have hmeas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪g, v⟫_ℝ • v) V := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪g, v⟫_ℝ • v) :=
      ((innerSL ℝ g).continuous).smul continuous_id
    exact hcont.comp_aestronglyMeasurable hV.memLp_id.aestronglyMeasurable
  refine (hV.integrable_norm_sq.const_mul ‖g‖).mono' hmeas (Eventually.of_forall fun v ↦ ?_)
  calc ‖⟪g, v⟫_ℝ • v‖
      = |⟪g, v⟫_ℝ| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (‖g‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g v) (norm_nonneg v)
    _ = ‖g‖ * ‖v‖ ^ 2 := by ring

theorem HasIsotropicSecondMoment.integral_inner_smul {d : ℕ}
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V)
    (g : EuclideanSpace ℝ (Fin d)) :
    ∫ v, ⟪g, v⟫_ℝ • v ∂V = g := by
  refine ext_inner_left ℝ fun u ↦ ?_
  have hcomm := (innerSL ℝ u).integral_comp_comm (hV.integrable_inner_smul g)
  dsimp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  have hcongr : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪u, ⟪g, v⟫_ℝ • v⟫_ℝ) =
      fun v ↦ ⟪g, v⟫_ℝ * ⟪u, v⟫_ℝ := by
    ext v
    exact real_inner_smul_right u v ⟪g, v⟫_ℝ
  rw [hcongr, hV.2.2 g u, real_inner_comm]

theorem HasIsotropicSecondMoment.integral_norm_sq {d : ℕ}
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V) :
    ∫ v, ‖v‖ ^ 2 ∂V = (d : ℝ) := by
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hparseval : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) =
      fun v ↦ ∑ i : Fin d, ⟪b i, v⟫_ℝ * ⟪b i, v⟫_ℝ := by
    ext v
    simpa [sq, real_inner_comm] using (b.sum_inner_mul_inner v v).symm
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪b i, v⟫_ℝ * ⟪b i, v⟫_ℝ) V := by
    intro i _
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪b i, v⟫_ℝ * ⟪b i, v⟫_ℝ) :=
      ((innerSL ℝ (b i)).continuous).mul ((innerSL ℝ (b i)).continuous)
    refine hV.integrable_norm_sq.mono'
      (hcont.comp_aestronglyMeasurable hV.memLp_id.aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← sq]
    calc |⟪b i, v⟫_ℝ| ^ 2
        ≤ (‖b i‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (b i) v) 2
      _ = ‖v‖ ^ 2 := by rw [b.norm_eq_one i, one_mul]
  rw [hparseval, integral_finsetSum Finset.univ hint]
  have hterm : ∀ i : Fin d, ∫ v, ⟪b i, v⟫_ℝ * ⟪b i, v⟫_ℝ ∂V = (1 : ℝ) := by
    intro i
    rw [hV.2.2 (b i) (b i), real_inner_self_eq_norm_sq, b.norm_eq_one i, one_pow]
  simp [hterm]

/-- Uniform distribution on the sphere of radius `√d` in `EuclideanSpace ℝ (Fin d)`, defined as
the pushforward of `uniformSphereMeasure` under `u ↦ √d • u`. -/
@[nolint defsWithUnderscore]
noncomputable def scaledSphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.sqrt (d : ℝ) • (u : EuclideanSpace ℝ (Fin d)))

theorem scaledSphereMeasure_def (d : ℕ) :
    scaledSphereMeasure d =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          Real.sqrt (d : ℝ) • (u : EuclideanSpace ℝ (Fin d))) := by rfl

private theorem continuous_scaleSphere (d : ℕ) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.sqrt (d : ℝ) • (u : EuclideanSpace ℝ (Fin d))) :=
  continuous_subtype_val.const_smul (Real.sqrt (d : ℝ))

instance isProbabilityMeasure_scaledSphereMeasure {d : ℕ} [NeZero d] :
    IsProbabilityMeasure (scaledSphereMeasure d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  rw [scaledSphereMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_scaleSphere d).measurable.aemeasurable).mpr inferInstance

theorem ae_norm_scaledSphereMeasure {d : ℕ} [NeZero d] :
    ∀ᵐ v ∂scaledSphereMeasure d, ‖v‖ = Real.sqrt (d : ℝ) := by
  have _ : IsProbabilityMeasure (scaledSphereMeasure d) := inferInstance
  have hmeas : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | ‖v‖ = Real.sqrt (d : ℝ)} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [scaledSphereMeasure_def,
    ae_map_iff (continuous_scaleSphere d).measurable.aemeasurable hmeas]
  refine Eventually.of_forall fun u ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (d : ℝ)),
    norm_eq_of_mem_sphere u, mul_one]

theorem ae_norm_sq_scaledSphereMeasure {d : ℕ} [NeZero d] :
    ∀ᵐ v ∂scaledSphereMeasure d, ‖v‖ ^ 2 = (d : ℝ) := by
  filter_upwards [ae_norm_scaledSphereMeasure] with v hv
  rw [hv, Real.sq_sqrt (Nat.cast_nonneg d)]

theorem integral_id_scaledSphereMeasure {d : ℕ} :
    ∫ v, v ∂scaledSphereMeasure d = 0 := by
  rw [scaledSphereMeasure_def, integral_map (continuous_scaleSphere d).measurable.aemeasurable
    (f := fun v ↦ v) aestronglyMeasurable_id]
  simp only [integral_smul, TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero]

theorem hasIsotropicSecondMoment_scaledSphereMeasure {d : ℕ} [NeZero d] :
    HasIsotropicSecondMoment (scaledSphereMeasure d) := by
  refine ⟨isProbabilityMeasure_scaledSphereMeasure, ?_, ?_⟩
  · have hmem : MemLp
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          Real.sqrt (d : ℝ) • (u : EuclideanSpace ℝ (Fin d)))
        2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      (TauCeti.Probability.memLp_coe_uniformSphereMeasure 2).const_smul (Real.sqrt (d : ℝ))
    rwa [scaledSphereMeasure_def,
      memLp_map_measure_iff aestronglyMeasurable_id
        (continuous_scaleSphere d).measurable.aemeasurable]
  · intro u w
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ) :=
      ((innerSL ℝ u).continuous).mul ((innerSL ℝ w).continuous)
    rw [scaledSphereMeasure_def,
      integral_map (continuous_scaleSphere d).measurable.aemeasurable hcont.aestronglyMeasurable]
    have hsimp : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪u, Real.sqrt (d : ℝ) • (x : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪w, Real.sqrt (d : ℝ) • (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) =
        fun (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦ (d : ℝ) *
          (⟪u, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪w, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) := by
      ext x
      rw [real_inner_smul_right, real_inner_smul_right]
      calc (Real.sqrt (d : ℝ) * ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
            (Real.sqrt (d : ℝ) * ⟪w, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ)
          = (Real.sqrt (d : ℝ) ^ 2) *
              (⟪u, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪w, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) := by ring
        _ = (d : ℝ) *
              (⟪u, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪w, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    rw [hsimp, integral_const_mul,
      TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      finrank_euclideanSpace_fin]
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    exact mul_div_cancel₀ _ hd

/-! ### 4. Unbiased Estimator Family `mathscr{P}` & Constructions `P_1 .. P_4` -/

/-- Membership in the unbiased directional-derivative estimator family
`mathscr{P}(f, μ, p, V)` at `x`, parameterized by auxiliary randomness `(Ω, Q)`. -/
@[nolint defsWithUnderscore]
def InUnbiasedFamily {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    (x : EuclideanSpace ℝ (Fin d))
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ IsStepsizeSeq μ ∧ IsPositivePMF p ∧
    IsProbabilityMeasure V ∧ IsProbabilityMeasure Q ∧
    (∀ᵐ v ∂V, Summable (fun n : ℕ+ ↦
      diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n))) ∧
    (∀ n : ℕ+, ∀ᵐ v ∂V, Integrable (P n v) Q ∧
      ∫ ω, P n v ω ∂Q = telescopingTerm f μ p x n v)

theorem inUnbiasedFamily_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    (x : EuclideanSpace ℝ (Fin d)) (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    InUnbiasedFamily f μ p V Q x P =
      (ContDiff ℝ 1 f ∧ IsStepsizeSeq μ ∧ IsPositivePMF p ∧
        IsProbabilityMeasure V ∧ IsProbabilityMeasure Q ∧
        (∀ᵐ v ∂V, Summable (fun n : ℕ+ ↦
          diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n))) ∧
        (∀ n : ℕ+, ∀ᵐ v ∂V, Integrable (P n v) Q ∧
          ∫ ω, P n v ω ∂Q = telescopingTerm f μ p x n v)) := by rfl

@[simp, grind =]
theorem inUnbiasedFamily_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    {V : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure Ω}
    {x : EuclideanSpace ℝ (Fin d)} {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ} :
    InUnbiasedFamily f μ p V Q x P ↔
      ContDiff ℝ 1 f ∧ IsStepsizeSeq μ ∧ IsPositivePMF p ∧
        IsProbabilityMeasure V ∧ IsProbabilityMeasure Q ∧
        (∀ᵐ v ∂V, Summable (fun n : ℕ+ ↦
          diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n))) ∧
        (∀ n : ℕ+, ∀ᵐ v ∂V, Integrable (P n v) Q ∧
          ∫ ω, P n v ω ∂Q = telescopingTerm f μ p x n v) := Iff.rfl

/-- Uniform probability measure on `Fin k`, defined as `ProbabilityTheory.uniformOn Set.univ`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformFinMeasure (k : ℕ) : Measure (Fin k) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))

theorem uniformFinMeasure_def (k : ℕ) :
    uniformFinMeasure k = ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)) := by rfl

instance isProbabilityMeasure_uniformFinMeasure {k : ℕ} [NeZero k] :
    IsProbabilityMeasure (uniformFinMeasure k) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  rw [uniformFinMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem integrable_uniformFinMeasure {k : ℕ} {E : Type*} [SeminormedAddGroup E]
    (g : Fin k → E) : Integrable g (uniformFinMeasure k) := by
  simpa [uniformFinMeasure_def] using
    Finset.integrable_uniformOn_finset (Finset.univ : Finset (Fin k)) g

theorem integral_uniformFinMeasure {k : ℕ} [NeZero k] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Fin k → E) :
    ∫ u, g u ∂uniformFinMeasure k = (k : ℝ)⁻¹ • ∑ u : Fin k, g u := by
  have _ : IsProbabilityMeasure (uniformFinMeasure k) := inferInstance
  simpa [uniformFinMeasure_def, Fintype.card_fin] using
    TauCeti.Probability.integral_uniformOn_univ g

section SpecificEstimators

variable {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
  (x : EuclideanSpace ℝ (Fin d))

/-- Four-evaluation estimator `P_4(n, v)` (`Fin 1` auxiliary space). -/
@[nolint defsWithUnderscore]
noncomputable def estimatorP4 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (_ : Fin 1) : ℝ :=
  telescopingTerm f μ p x n v

theorem estimatorP4_def : estimatorP4 f μ p x = fun n v _ ↦ telescopingTerm f μ p x n v := by rfl

@[simp, grind =]
theorem estimatorP4_apply (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 1) :
    estimatorP4 f μ p x n v u = telescopingTerm f μ p x n v := by rfl

theorem integral_estimatorP4 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u, estimatorP4 f μ p x n v u ∂uniformFinMeasure 1 = telescopingTerm f μ p x n v := by
  rw [integral_uniformFinMeasure]
  simp

/-- Unrescaled selection formula for `P_3(n, v)` matching the literal display formula in the
source paper via `u ∈ Fin 2`. -/
@[nolint defsWithUnderscore]
noncomputable def rawEstimatorP3 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 2) : ℝ :=
  diffQuotient f x v (μ 1) * (u.val : ℝ) +
    ((diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal) *
      (1 - (u.val : ℝ))

theorem rawEstimatorP3_def :
    rawEstimatorP3 f μ p x = fun n v u ↦
      diffQuotient f x v (μ 1) * (u.val : ℝ) +
        ((diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal) *
          (1 - (u.val : ℝ)) := by rfl

theorem rawEstimatorP3_apply (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 2) :
    rawEstimatorP3 f μ p x n v u =
      diffQuotient f x v (μ 1) * (u.val : ℝ) +
        ((diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal) *
          (1 - (u.val : ℝ)) := by rfl

@[simp, grind =]
theorem rawEstimatorP3_zero (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP3 f μ p x n v 0 =
      (diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal := by
  simp [rawEstimatorP3_apply]

@[simp, grind =]
theorem rawEstimatorP3_one (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP3 f μ p x n v 1 = diffQuotient f x v (μ 1) := by
  simp [rawEstimatorP3_apply]

/-- Unbiased three-evaluation estimator `P_3(n, v) = 2 * rawEstimatorP3` over `Fin 2`. -/
@[nolint defsWithUnderscore]
noncomputable def estimatorP3 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 2) : ℝ :=
  2 * rawEstimatorP3 f μ p x n v u

theorem estimatorP3_def :
    estimatorP3 f μ p x = fun n v u ↦ 2 * rawEstimatorP3 f μ p x n v u := by rfl

theorem estimatorP3_apply (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 2) :
    estimatorP3 f μ p x n v u = 2 * rawEstimatorP3 f μ p x n v u := by rfl

@[simp, grind =]
theorem estimatorP3_zero (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP3 f μ p x n v 0 =
      2 * ((diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal) := by
  simp [estimatorP3_apply]

@[simp, grind =]
theorem estimatorP3_one (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP3 f μ p x n v 1 = 2 * diffQuotient f x v (μ 1) := by
  simp [estimatorP3_apply]

theorem integral_estimatorP3 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u, estimatorP3 f μ p x n v u ∂uniformFinMeasure 2 = telescopingTerm f μ p x n v := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_two]
  simp only [estimatorP3_zero, estimatorP3_one, Nat.cast_ofNat, smul_eq_mul,
    telescopingTerm_apply]
  ring

/-- Unrescaled selection formula for `P_2(n, v)` matching the literal display formula in the
source paper via `u ∈ Fin 3`. -/
@[nolint defsWithUnderscore]
noncomputable def rawEstimatorP2 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 3) : ℝ :=
  (if u.val = 0 then diffQuotient f x v (μ 1) else 0) +
    ((if u.val = 1 then diffQuotient f x v (μ (n + 1)) else 0) -
      (if u.val = 2 then diffQuotient f x v (μ n) else 0)) / (p n).toReal

theorem rawEstimatorP2_def :
    rawEstimatorP2 f μ p x = fun n v u ↦
      (if u.val = 0 then diffQuotient f x v (μ 1) else 0) +
        ((if u.val = 1 then diffQuotient f x v (μ (n + 1)) else 0) -
          (if u.val = 2 then diffQuotient f x v (μ n) else 0)) / (p n).toReal := by rfl

theorem rawEstimatorP2_apply (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 3) :
    rawEstimatorP2 f μ p x n v u =
      (if u.val = 0 then diffQuotient f x v (μ 1) else 0) +
        ((if u.val = 1 then diffQuotient f x v (μ (n + 1)) else 0) -
          (if u.val = 2 then diffQuotient f x v (μ n) else 0)) / (p n).toReal := by rfl

@[simp, grind =]
theorem rawEstimatorP2_zero (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP2 f μ p x n v 0 = diffQuotient f x v (μ 1) := by simp [rawEstimatorP2_apply]

@[simp, grind =]
theorem rawEstimatorP2_one (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP2 f μ p x n v 1 = diffQuotient f x v (μ (n + 1)) / (p n).toReal := by
  simp [rawEstimatorP2_apply]

@[simp, grind =]
theorem rawEstimatorP2_two (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP2 f μ p x n v 2 = -diffQuotient f x v (μ n) / (p n).toReal := by
  simp [rawEstimatorP2_apply]

/-- Unbiased two-evaluation estimator `P_2(n, v) = 3 * rawEstimatorP2` over `Fin 3`. -/
@[nolint defsWithUnderscore]
noncomputable def estimatorP2 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 3) : ℝ :=
  3 * rawEstimatorP2 f μ p x n v u

theorem estimatorP2_def :
    estimatorP2 f μ p x = fun n v u ↦ 3 * rawEstimatorP2 f μ p x n v u := by rfl

theorem estimatorP2_apply (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 3) :
    estimatorP2 f μ p x n v u = 3 * rawEstimatorP2 f μ p x n v u := by rfl

@[simp, grind =]
theorem estimatorP2_zero (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP2 f μ p x n v 0 = 3 * diffQuotient f x v (μ 1) := by simp [estimatorP2_apply]

@[simp, grind =]
theorem estimatorP2_one (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP2 f μ p x n v 1 = 3 * (diffQuotient f x v (μ (n + 1)) / (p n).toReal) := by
  simp [estimatorP2_apply]

@[simp, grind =]
theorem estimatorP2_two (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP2 f μ p x n v 2 = 3 * (-diffQuotient f x v (μ n) / (p n).toReal) := by
  simp [estimatorP2_apply]

theorem integral_estimatorP2 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u, estimatorP2 f μ p x n v u ∂uniformFinMeasure 3 = telescopingTerm f μ p x n v := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_three]
  simp only [estimatorP2_zero, estimatorP2_one, estimatorP2_two, Nat.cast_ofNat, smul_eq_mul,
    telescopingTerm_apply]
  ring

/-- Unrescaled selection formula for `P_1(n, v)` matching the literal display formula in the
source paper via `u ∈ Fin 4`. -/
@[nolint defsWithUnderscore]
noncomputable def rawEstimatorP1 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 4) : ℝ :=
  ((if u.val = 1 then f (x + μ 1 • v) else 0) - (if u.val = 0 then f x else 0)) / μ 1 +
    (((if u.val = 2 then f (x + μ (n + 1) • v) else 0) - (if u.val = 0 then f x else 0)) /
        μ (n + 1) -
      ((if u.val = 3 then f (x + μ n • v) else 0) - (if u.val = 0 then f x else 0)) / μ n) /
      (p n).toReal

theorem rawEstimatorP1_def :
    rawEstimatorP1 f μ p x = fun n v u ↦
      ((if u.val = 1 then f (x + μ 1 • v) else 0) - (if u.val = 0 then f x else 0)) / μ 1 +
        (((if u.val = 2 then f (x + μ (n + 1) • v) else 0) - (if u.val = 0 then f x else 0)) /
            μ (n + 1) -
          ((if u.val = 3 then f (x + μ n • v) else 0) - (if u.val = 0 then f x else 0)) / μ n) /
          (p n).toReal := by rfl

theorem rawEstimatorP1_apply (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 4) :
    rawEstimatorP1 f μ p x n v u =
      ((if u.val = 1 then f (x + μ 1 • v) else 0) - (if u.val = 0 then f x else 0)) / μ 1 +
        (((if u.val = 2 then f (x + μ (n + 1) • v) else 0) - (if u.val = 0 then f x else 0)) /
            μ (n + 1) -
          ((if u.val = 3 then f (x + μ n • v) else 0) - (if u.val = 0 then f x else 0)) / μ n) /
          (p n).toReal := by rfl

@[simp, grind =]
theorem rawEstimatorP1_zero (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP1 f μ p x n v 0 =
      -f x / μ 1 + (-f x / μ (n + 1) - (-f x / μ n)) / (p n).toReal := by
  simp [rawEstimatorP1_apply]

@[simp, grind =]
theorem rawEstimatorP1_one (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP1 f μ p x n v 1 = f (x + μ 1 • v) / μ 1 := by simp [rawEstimatorP1_apply]

@[simp, grind =]
theorem rawEstimatorP1_two (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP1 f μ p x n v 2 = (f (x + μ (n + 1) • v) / μ (n + 1)) / (p n).toReal := by
  simp [rawEstimatorP1_apply]

@[simp, grind =]
theorem rawEstimatorP1_three (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    rawEstimatorP1 f μ p x n v 3 = -(f (x + μ n • v) / μ n) / (p n).toReal := by
  simp [rawEstimatorP1_apply]

/-- Unbiased single-evaluation estimator `P_1(n, v) = 4 * rawEstimatorP1` over `Fin 4`. -/
@[nolint defsWithUnderscore]
noncomputable def estimatorP1 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 4) : ℝ :=
  4 * rawEstimatorP1 f μ p x n v u

theorem estimatorP1_def :
    estimatorP1 f μ p x = fun n v u ↦ 4 * rawEstimatorP1 f μ p x n v u := by rfl

theorem estimatorP1_apply (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 4) :
    estimatorP1 f μ p x n v u = 4 * rawEstimatorP1 f μ p x n v u := by rfl

@[simp, grind =]
theorem estimatorP1_zero (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP1 f μ p x n v 0 =
      4 * (-f x / μ 1 + (-f x / μ (n + 1) - (-f x / μ n)) / (p n).toReal) := by
  simp [estimatorP1_apply]

@[simp, grind =]
theorem estimatorP1_one (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP1 f μ p x n v 1 = 4 * (f (x + μ 1 • v) / μ 1) := by simp [estimatorP1_apply]

@[simp, grind =]
theorem estimatorP1_two (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP1 f μ p x n v 2 = 4 * ((f (x + μ (n + 1) • v) / μ (n + 1)) / (p n).toReal) := by
  simp [estimatorP1_apply]

@[simp, grind =]
theorem estimatorP1_three (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    estimatorP1 f μ p x n v 3 = 4 * (-(f (x + μ n • v) / μ n) / (p n).toReal) := by
  simp [estimatorP1_apply]

theorem integral_estimatorP1 (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u, estimatorP1 f μ p x n v u ∂uniformFinMeasure 4 = telescopingTerm f μ p x n v := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_four]
  simp only [estimatorP1_zero, estimatorP1_one, estimatorP1_two, estimatorP1_three,
    Nat.cast_ofNat, smul_eq_mul, telescopingTerm_apply, diffQuotient_apply]
  ring

end SpecificEstimators

/-! ### 5. Joint Measure, Gradient MSE & Vector Estimator Variance -/

/-- Joint product measure `p.toMeasure.prod (V.prod Q)` on `ℕ+ × EuclideanSpace ℝ (Fin d) × Ω`
for independent sampling of `n ~ p`, `v ~ V`, and auxiliary randomness `ω ~ Q`. -/
@[nolint defsWithUnderscore]
noncomputable def estimatorJointMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF ℕ+) (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω) :
    Measure (ℕ+ × EuclideanSpace ℝ (Fin d) × Ω) :=
  p.toMeasure.prod (V.prod Q)

theorem estimatorJointMeasure_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF ℕ+) (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω) :
    estimatorJointMeasure p V Q = p.toMeasure.prod (V.prod Q) := by rfl

instance isProbabilityMeasure_estimatorJointMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF ℕ+) (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    [IsProbabilityMeasure V] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (estimatorJointMeasure p V Q) := by
  rw [estimatorJointMeasure_def]
  infer_instance

instance isFiniteMeasure_estimatorJointMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF ℕ+) (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    [IsFiniteMeasure V] [IsFiniteMeasure Q] :
    IsFiniteMeasure (estimatorJointMeasure p V Q) := by
  rw [estimatorJointMeasure_def]
  infer_instance

/-- Squared Euclidean error `‖gHat - ∇ f x‖^2` of a gradient estimate `gHat` at `x`. -/
@[nolint defsWithUnderscore]
noncomputable def gradientMSE {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x gHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖gHat - ∇ f x‖ ^ 2

theorem gradientMSE_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradientMSE f x = fun gHat ↦ ‖gHat - ∇ f x‖ ^ 2 := by rfl

@[simp, grind =]
theorem gradientMSE_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x gHat : EuclideanSpace ℝ (Fin d)) :
    gradientMSE f x gHat = ‖gHat - ∇ f x‖ ^ 2 := by rfl

theorem gradientMSE_eq_inner {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x gHat : EuclideanSpace ℝ (Fin d)) :
    gradientMSE f x gHat = ⟪gHat - ∇ f x, gHat - ∇ f x⟫_ℝ := by
  rw [gradientMSE_apply, real_inner_self_eq_norm_sq]

theorem gradientMSE_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x gHat : EuclideanSpace ℝ (Fin d)) : 0 ≤ gradientMSE f x gHat := by
  rw [gradientMSE_apply]
  exact sq_nonneg _

/-- Extended nonnegative variance `∫⁻ q, ‖P(n, v, ω) • v - ∇ f x‖₊^2` of a vector gradient
estimator `P(n, v, ω) • v` under `estimatorJointMeasure p V Q`, allowing `+∞` when the
estimator fails to be square-integrable. -/
@[nolint defsWithUnderscore]
noncomputable def estimatorVarianceENNReal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PMF ℕ+)
    (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    (x : EuclideanSpace ℝ (Fin d))
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ‖P q.1 q.2.1 q.2.2 • q.2.1 - ∇ f x‖₊ ^ 2 ∂estimatorJointMeasure p V Q

theorem estimatorVarianceENNReal_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PMF ℕ+)
    (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    (x : EuclideanSpace ℝ (Fin d))
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    estimatorVarianceENNReal f p V Q x P =
      ∫⁻ q, ‖P q.1 q.2.1 q.2.2 • q.2.1 - ∇ f x‖₊ ^ 2 ∂estimatorJointMeasure p V Q := by rfl

/-- Real-valued variance `∫ q, ‖P(n, v, ω) • v - ∇ f x‖^2` of a vector gradient estimator
`P(n, v, ω) • v` under `estimatorJointMeasure p V Q`. -/
@[nolint defsWithUnderscore]
noncomputable def estimatorVariance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PMF ℕ+)
    (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    (x : EuclideanSpace ℝ (Fin d))
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ) : ℝ :=
  ∫ q, ‖P q.1 q.2.1 q.2.2 • q.2.1 - ∇ f x‖ ^ 2 ∂estimatorJointMeasure p V Q

theorem estimatorVariance_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PMF ℕ+)
    (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    (x : EuclideanSpace ℝ (Fin d))
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    estimatorVariance f p V Q x P =
      ∫ q, ‖P q.1 q.2.1 q.2.2 • q.2.1 - ∇ f x‖ ^ 2 ∂estimatorJointMeasure p V Q := by rfl

theorem estimatorVariance_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PMF ℕ+)
    (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    (x : EuclideanSpace ℝ (Fin d))
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    0 ≤ estimatorVariance f p V Q x P := by
  rw [estimatorVariance_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem estimatorVarianceENNReal_eq_ofReal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PMF ℕ+)
    (V : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Ω)
    [IsFiniteMeasure V] [IsFiniteMeasure Q]
    (x : EuclideanSpace ℝ (Fin d))
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (hP : MemLp (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1) 2 (estimatorJointMeasure p V Q)) :
    estimatorVarianceENNReal f p V Q x P = ENNReal.ofReal (estimatorVariance f p V Q x P) := by
  have hsub : MemLp (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1 - ∇ f x) 2
      (estimatorJointMeasure p V Q) :=
    hP.sub (memLp_const (∇ f x))
  have hint : Integrable (fun q ↦ ‖P q.1 q.2.1 q.2.2 • q.2.1 - ∇ f x‖ ^ 2)
      (estimatorJointMeasure p V Q) := by
    simpa using hsub.integrable_norm_pow two_ne_zero
  rw [estimatorVarianceENNReal_def, estimatorVariance_def,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun q ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

/-! ### 6. Reverse Tail Stepsize & Canonical Geometric / Zipf Schedules -/

/-- Reverse tail stepsize schedule `μ_n = μ_1 * P(N ≥ n)` associated with a PMF `p` on `ℕ+`. -/
@[nolint defsWithUnderscore]
noncomputable def tailStepsize (μ₁ : ℝ) (p : PMF ℕ+) (n : ℕ+) : ℝ :=
  μ₁ * (p.toMeasure).real (Set.Ici n)

theorem tailStepsize_def (μ₁ : ℝ) (p : PMF ℕ+) :
    tailStepsize μ₁ p = fun n ↦ μ₁ * (p.toMeasure).real (Set.Ici n) := by rfl

theorem tailStepsize_apply (μ₁ : ℝ) (p : PMF ℕ+) (n : ℕ+) :
    tailStepsize μ₁ p n = μ₁ * (p.toMeasure).real (Set.Ici n) := by rfl

@[simp, grind =]
theorem tailStepsize_one (μ₁ : ℝ) (p : PMF ℕ+) :
    tailStepsize μ₁ p 1 = μ₁ := by
  have hIci : Set.Ici (1 : ℕ+) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Set.mem_Ici.mpr one_le
  rw [tailStepsize_apply, hIci, probReal_univ, mul_one]

theorem tailStepsize_sub_succ (μ₁ : ℝ) (p : PMF ℕ+) (n : ℕ+) :
    tailStepsize μ₁ p n - tailStepsize μ₁ p (n + 1) = μ₁ * (p n).toReal := by
  have hsplit : Set.Ici n = {n} ∪ Set.Ici (n + 1) := by
    ext m
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, PNat.add_one_le_iff]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
      fun h ↦ h.elim (fun hm ↦ hm.symm.le) le_of_lt⟩
  have hdisj : Disjoint ({n} : Set ℕ+) (Set.Ici (n + 1)) := by
    rw [Set.disjoint_singleton_left, Set.mem_Ici, not_le]
    exact PNat.lt_add_right n 1
  have hunion : (p.toMeasure).real (Set.Ici n) =
      (p.toMeasure).real {n} + (p.toMeasure).real (Set.Ici (n + 1)) := by
    rw [hsplit, measureReal_union hdisj MeasurableSet.of_discrete]
  have hsing : (p.toMeasure).real {n} = (p n).toReal := by
    rw [measureReal_def, p.toMeasure_apply_singleton n MeasurableSet.of_discrete]
  rw [tailStepsize_apply, tailStepsize_apply, hunion, hsing]
  ring

theorem tailStepsize_pos {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (n : ℕ+) : 0 < tailStepsize μ₁ p n := by
  rw [tailStepsize_apply]
  refine mul_pos hμ₁ ?_
  rw [measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top p.toMeasure (Set.Ici n))
  refine ne_of_gt (lt_of_lt_of_le ?_
    (measure_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))))
  rw [p.toMeasure_apply_singleton n MeasurableSet.of_discrete]
  exact hp.pos n

theorem tailStepsize_strictAnti {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p) :
    StrictAnti (tailStepsize μ₁ p) := by
  have hanti : StrictAnti (fun k : ℕ ↦ tailStepsize μ₁ p (Nat.succPNat k)) :=
    strictAnti_nat_of_succ_lt fun k ↦ by
      have hsucc : Nat.succPNat (k + 1) = Nat.succPNat k + 1 := Subtype.ext rfl
      have hsub : tailStepsize μ₁ p (Nat.succPNat k) -
          tailStepsize μ₁ p (Nat.succPNat (k + 1)) =
            μ₁ * (p (Nat.succPNat k)).toReal := by
        rw [hsucc]
        exact tailStepsize_sub_succ μ₁ p (Nat.succPNat k)
      linarith [mul_pos hμ₁ (hp.toReal_pos (Nat.succPNat k))]
  intro m n hmn
  have hlt : OrderIso.pnatIsoNat m < OrderIso.pnatIsoNat n :=
    OrderIso.pnatIsoNat.strictMono hmn
  have hstep := hanti hlt
  have hm : Nat.succPNat (OrderIso.pnatIsoNat m) = m := by
    rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
  have hn : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
    rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
  dsimp only at hstep
  rwa [hm, hn] at hstep

theorem tendsto_tailStepsize_zero (μ₁ : ℝ) (p : PMF ℕ+) :
    Tendsto (tailStepsize μ₁ p) atTop (𝓝 0) := by
  have hanti : Antitone (fun k : ℕ ↦ Set.Ici (Nat.succPNat k)) :=
    fun _ _ h ↦ Set.Ici_subset_Ici.mpr (Nat.succPNat_mono h)
  have hinter : (⋂ k : ℕ, Set.Ici (Nat.succPNat k)) = (∅ : Set ℕ+) := by
    ext m
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    refine ⟨m, ?_⟩
    rw [← PNat.add_one m]
    exact PNat.lt_add_right m 1
  have hmeas_tendsto : Tendsto (fun k : ℕ ↦ p.toMeasure (Set.Ici (Nat.succPNat k))) atTop
      (𝓝 0) := by
    simpa [hinter, Function.comp_def] using
      tendsto_measure_iInter_atTop (fun _ ↦ MeasurableSet.of_discrete.nullMeasurableSet) hanti
        ⟨0, measure_ne_top p.toMeasure _⟩
  have hreal_nat : Tendsto (fun k : ℕ ↦ (p.toMeasure).real (Set.Ici (Nat.succPNat k))) atTop
      (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_tendsto
  have hreal : Tendsto (fun n : ℕ+ ↦ (p.toMeasure).real (Set.Ici n)) atTop (𝓝 0) := by
    refine (hreal_nat.comp OrderIso.pnatIsoNat.tendsto_atTop).congr fun n ↦ ?_
    have hn : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
      rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
    exact congrArg (fun m ↦ (p.toMeasure).real (Set.Ici m)) hn
  simpa [tailStepsize_def, mul_zero] using hreal.const_mul μ₁

theorem isStepsizeSeq_tailStepsize {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {p : PMF ℕ+}
    (hp : IsPositivePMF p) : IsStepsizeSeq (tailStepsize μ₁ p) :=
  ⟨tailStepsize_pos hμ₁ hp, tendsto_tailStepsize_zero μ₁ p⟩

private theorem hasSum_geometricWeight (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    HasSum (fun n : ℕ+ ↦ ENNReal.ofReal ((1 - c) * c ^ ((n : ℕ) - 1))) 1 := by
  let q : unitInterval := ⟨1 - c, by linarith, by linarith⟩
  have hq : q ≠ 0 := by
    intro h
    have : (q : ℝ) = 0 := congrArg Subtype.val h
    linarith [show (q : ℝ) = 1 - c from rfl]
  have hgeom : HasSum (fun k : ℕ ↦ (1 - c) * c ^ k) 1 := by
    have hfun : (fun k : ℕ ↦ (1 - (q : ℝ)) ^ k * (q : ℝ)) = fun k : ℕ ↦ (1 - c) * c ^ k := by
      ext k
      change (1 - (1 - c)) ^ k * (1 - c) = (1 - c) * c ^ k
      ring
    exact hfun ▸ ProbabilityTheory.hasSum_one_geometricMeasure hq
  have hreal : HasSum (fun n : ℕ+ ↦ (1 - c) * c ^ ((n : ℕ) - 1)) 1 := by
    have heq : (fun n : ℕ+ ↦ (1 - c) * c ^ ((n : ℕ) - 1)) =
        (fun k : ℕ ↦ (1 - c) * c ^ k) ∘ OrderIso.pnatIsoNat := by
      ext n
      have hn : (OrderIso.pnatIsoNat n : ℕ) = (n : ℕ) - 1 := by
        have hsymm : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
          rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
        have hval : (OrderIso.pnatIsoNat n : ℕ) + 1 = (n : ℕ) := congrArg Subtype.val hsymm
        omega
      dsimp only [Function.comp_apply]
      rw [hn]
    rw [heq]
    exact OrderIso.pnatIsoNat.toEquiv.hasSum_iff.mpr hgeom
  have hnn : ∀ n : ℕ+, 0 ≤ (1 - c) * c ^ ((n : ℕ) - 1) :=
    fun _ ↦ mul_nonneg (by linarith) (pow_nonneg hc0.le _)
  have htsum : ∑' n : ℕ+, ENNReal.ofReal ((1 - c) * c ^ ((n : ℕ) - 1)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hreal.summable, hreal.tsum_eq, ENNReal.ofReal_one]
  exact htsum ▸ CompleteLattice.summable.hasSum

/-- Geometric probability mass function on `ℕ+` with parameter `c ∈ (0, 1)`, assigning mass
`(1 - c) * c^(n - 1)` to `n : ℕ+`. -/
@[nolint defsWithUnderscore]
noncomputable def geometricPMF (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) : PMF ℕ+ :=
  ⟨fun n ↦ ENNReal.ofReal ((1 - c) * c ^ ((n : ℕ) - 1)), hasSum_geometricWeight c hc0 hc1⟩

theorem geometricPMF_apply (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ+) :
    geometricPMF c hc0 hc1 n = ENNReal.ofReal ((1 - c) * c ^ ((n : ℕ) - 1)) := by rfl

@[simp, grind =]
theorem geometricPMF_toReal_apply (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ+) :
    (geometricPMF c hc0 hc1 n).toReal = (1 - c) * c ^ ((n : ℕ) - 1) := by
  rw [geometricPMF_apply]
  exact ENNReal.toReal_ofReal (mul_nonneg (by linarith) (pow_nonneg hc0.le _))

theorem isPositivePMF_geometricPMF (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    IsPositivePMF (geometricPMF c hc0 hc1) := by
  intro n
  rw [geometricPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact mul_pos (by linarith) (pow_pos hc0 _)

theorem toMeasure_geometricPMF (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (geometricPMF c hc0 hc1).toMeasure =
      (ProbabilityTheory.geometricMeasure ⟨1 - c, by linarith, by linarith⟩).map
        Nat.succPNat := by
  let q : unitInterval := ⟨1 - c, by linarith, by linarith⟩
  have hq : q ≠ 0 := by
    intro h
    have : (q : ℝ) = 0 := congrArg Subtype.val h
    linarith [show (q : ℝ) = 1 - c from rfl]
  have hmeas : Measurable Nat.succPNat := Measurable.of_discrete
  have : IsProbabilityMeasure ((ProbabilityTheory.geometricMeasure q).map Nat.succPNat) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [PMF.toMeasure_eq_iff_eq_toPMF]
  ext n
  rw [Measure.toPMF_apply, Measure.map_apply hmeas MeasurableSet.of_discrete]
  have hpre : Nat.succPNat ⁻¹' ({n} : Set ℕ+) = {(n : ℕ) - 1} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← PNat.coe_inj]
    change k + 1 = (n : ℕ) ↔ k = (n : ℕ) - 1
    have hn : 0 < (n : ℕ) := n.pos
    omega
  rw [hpre, ProbabilityTheory.geometricMeasure_singleton hq, geometricPMF_apply]
  congr 1
  change (1 - c) * c ^ ((n : ℕ) - 1) = (1 - (1 - c)) ^ ((n : ℕ) - 1) * (1 - c)
  ring

/-- Closed-form geometric perturbation stepsize `μ_n = μ_1 * c^(n - 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def geometricStepsize (μ₁ c : ℝ) (n : ℕ+) : ℝ :=
  μ₁ * c ^ ((n : ℕ) - 1)

theorem geometricStepsize_def (μ₁ c : ℝ) :
    geometricStepsize μ₁ c = fun (n : ℕ+) ↦ μ₁ * c ^ ((n : ℕ) - 1) := by rfl

@[simp, grind =]
theorem geometricStepsize_apply (μ₁ c : ℝ) (n : ℕ+) :
    geometricStepsize μ₁ c n = μ₁ * c ^ ((n : ℕ) - 1) := by rfl

theorem tailStepsize_geometricPMF (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ+) :
    tailStepsize μ₁ (geometricPMF c hc0 hc1) n = geometricStepsize μ₁ c n := by
  induction n using PNat.recOn with
  | one => simp
  | succ m ih =>
    have hsub := tailStepsize_sub_succ μ₁ (geometricPMF c hc0 hc1) m
    rw [ih, geometricStepsize_apply, geometricPMF_toReal_apply] at hsub
    have hval : ((m + 1 : ℕ+) : ℕ) - 1 = (m : ℕ) := by rw [PNat.add_coe]; rfl
    have hm : (m : ℕ) = ((m : ℕ) - 1) + 1 := by
      have := m.pos
      omega
    rw [geometricStepsize_apply, hval, hm, pow_succ]
    linarith

private theorem hasSum_zipfWeightPNat (s : ℝ) (hs : 1 < s) :
    HasSum (fun n : ℕ+ ↦ TauCeti.Probability.zipfWeight s (n : ℕ)) 1 := by
  have hreal : HasSum (fun n : ℕ+ ↦ TauCeti.Probability.zipfWeightReal s (n : ℕ)) 1 := by
    refine (Function.Injective.hasSum_iff PNat.coe_injective ?_).mpr
      (TauCeti.Probability.hasSum_zipfWeightReal hs)
    intro k hk
    have hk0 : k = 0 := by
      by_contra hne
      exact hk ⟨⟨k, Nat.pos_of_ne_zero hne⟩, rfl⟩
    rw [hk0]
    exact TauCeti.Probability.zipfWeightReal_zero (by linarith)
  have hnn : ∀ n : ℕ+, 0 ≤ TauCeti.Probability.zipfWeightReal s (n : ℕ) :=
    fun n ↦ TauCeti.Probability.zipfWeightReal_nonneg hs (n : ℕ)
  have htsum : ∑' n : ℕ+, TauCeti.Probability.zipfWeight s (n : ℕ) = 1 := by
    simp_rw [TauCeti.Probability.zipfWeight_def]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hreal.summable, hreal.tsum_eq, ENNReal.ofReal_one]
  exact htsum ▸ CompleteLattice.summable.hasSum

/-- Zipf probability mass function on `ℕ+` with exponent `s > 1`, assigning mass
`n^(-s) / ζ(s)` to `n : ℕ+`. -/
@[nolint defsWithUnderscore]
noncomputable def zipfPMF (s : ℝ) (hs : 1 < s) : PMF ℕ+ :=
  ⟨fun n ↦ TauCeti.Probability.zipfWeight s (n : ℕ), hasSum_zipfWeightPNat s hs⟩

theorem zipfPMF_apply (s : ℝ) (hs : 1 < s) (n : ℕ+) :
    zipfPMF s hs n = TauCeti.Probability.zipfWeight s (n : ℕ) := by rfl

@[simp, grind =]
theorem zipfPMF_toReal_apply (s : ℝ) (hs : 1 < s) (n : ℕ+) :
    (zipfPMF s hs n).toReal = TauCeti.Probability.zipfWeightReal s (n : ℕ) := by
  rw [zipfPMF_apply]
  exact TauCeti.Probability.zipfWeight_toReal hs (n : ℕ)

theorem zipfPMF_toReal_eq_rpow_div_zeta (s : ℝ) (hs : 1 < s) (n : ℕ+) :
    (zipfPMF s hs n).toReal = ((n : ℕ) : ℝ) ^ (-s) / (riemannZeta s).re := by
  rw [zipfPMF_toReal_apply, TauCeti.Probability.zipfWeightReal_def]

theorem isPositivePMF_zipfPMF (s : ℝ) (hs : 1 < s) :
    IsPositivePMF (zipfPMF s hs) := by
  intro n
  rw [zipfPMF_apply, ne_eq, TauCeti.Probability.zipfWeight_eq_zero_iff hs]
  exact n.ne_zero

theorem map_coe_toMeasure_zipfPMF (s : ℝ) (hs : 1 < s) :
    (zipfPMF s hs).toMeasure.map (fun n : ℕ+ ↦ (n : ℕ)) =
      TauCeti.Probability.zipfMeasure s := by
  have hmeas : Measurable (fun n : ℕ+ ↦ (n : ℕ)) := Measurable.of_discrete
  have : IsProbabilityMeasure (TauCeti.Probability.zipfMeasure s) :=
    TauCeti.Probability.isProbabilityMeasure_zipfMeasure hs
  rw [PMF.toMeasure_map (fun n : ℕ+ ↦ (n : ℕ)) (zipfPMF s hs) hmeas,
    PMF.toMeasure_eq_iff_eq_toPMF]
  ext k
  rw [PMF.map_apply, Measure.toPMF_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [TauCeti.Probability.zipfMeasure_singleton_zero]
    refine tsum_eq_zero_iff.mpr fun i ↦ ?_
    split_ifs with hi
    · exact absurd hi.symm i.ne_zero
    · rfl
  · let n0 : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
    rw [tsum_eq_single n0]
    · split_ifs with hn0
      · rw [zipfPMF_apply, TauCeti.Probability.zipfMeasure_singleton hs, ← hn0]
      · exact absurd rfl hn0
    · intro b hb
      split_ifs with hkb
      · exact absurd (PNat.coe_inj.mp hkb.symm) hb
      · rfl

/-- Reverse tail stepsize schedule associated with `zipfPMF s hs`. -/
@[nolint defsWithUnderscore]
noncomputable def zipfStepsize (μ₁ s : ℝ) (hs : 1 < s) (n : ℕ+) : ℝ :=
  tailStepsize μ₁ (zipfPMF s hs) n

theorem zipfStepsize_def (μ₁ s : ℝ) (hs : 1 < s) :
    zipfStepsize μ₁ s hs = tailStepsize μ₁ (zipfPMF s hs) := by rfl

@[simp, grind =]
theorem zipfStepsize_apply (μ₁ s : ℝ) (hs : 1 < s) (n : ℕ+) :
    zipfStepsize μ₁ s hs n = tailStepsize μ₁ (zipfPMF s hs) n := by rfl

theorem zipfStepsize_eq_one_sub_sum (μ₁ : ℝ) {s : ℝ} (hs : 1 < s) (n : ℕ+) :
    zipfStepsize μ₁ s hs n =
      μ₁ * (1 - (∑ j ∈ Finset.Ico 1 (n : ℕ), (j : ℝ) ^ (-s)) / (riemannZeta s).re) := by
  induction n using PNat.recOn with
  | one => simp
  | succ m ih =>
    have hsub := tailStepsize_sub_succ μ₁ (zipfPMF s hs) m
    rw [← zipfStepsize_apply, ← zipfStepsize_apply, ih,
      zipfPMF_toReal_eq_rpow_div_zeta] at hsub
    have hcoe : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 := PNat.add_coe m 1
    rw [zipfStepsize_apply] at hsub ⊢
    rw [← zipfStepsize_apply, hcoe, Finset.sum_Ico_succ_top m.pos]
    rw [← zipfStepsize_apply] at hsub
    linarith [show μ₁ * (1 - (∑ j ∈ Finset.Ico 1 (m : ℕ), (j : ℝ) ^ (-s) +
          ((m : ℕ) : ℝ) ^ (-s)) / (riemannZeta s).re) =
        μ₁ * (1 - (∑ j ∈ Finset.Ico 1 (m : ℕ), (j : ℝ) ^ (-s)) / (riemannZeta s).re) -
          μ₁ * (((m : ℕ) : ℝ) ^ (-s) / (riemannZeta s).re) by ring]

end Papers.arxiv_2510_19953
