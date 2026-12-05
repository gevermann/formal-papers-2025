module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily
public import Papers.arxiv_2505_17851.SimpleNull

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2505_17851.StructuralResults

/-!
# Exponential-Family Models, Discrete Instantiations, and Neyman–Pearson / MLR Reductions

This module formalizes Corollary 7, concrete continuous/discrete/i.i.d. exponential families
(Section IV-A), and the Neyman–Pearson and monotone-likelihood-ratio UMP reductions of Section
IV-D (`arXiv:2505.17851v1`) under standard Lean axioms:

1. **Corollary 7**: `cor_exponentialFamily_simpleNull` and
   deterministic atomless refinement `cor_exponentialFamily_simpleNull_det`.
2. **Concrete models** (`arXiv_SongDulekGezici.tex:473-489`): Geometric and Poisson families on
   `ℕ` (`geometricBaseDensity`, `geometricSuffStat`, `expFamilyDomain_geometric_eq_Iio`,
   `expFamilyNormConst_geometric`, `expFamilyDensity_geometric_eq_geometricMeasure`,
   `simpleNull_geometric`, `poissonBaseDensity`, `poissonSuffStat`,
   `expFamilyDomain_poisson_eq_univ`, `expFamilyNormConst_poisson`,
   `expFamilyDensity_poisson_eq_poissonMeasure`, `simpleNull_poisson`), plus Gaussian location,
   Exponential rate, single-shape Beta, Binomial (natural & probability parameterizations), and
   `n`-sample i.i.d. families (`simpleNull_gaussianLocation_det`, `simpleNull_expRate_det`,
   `simpleNull_betaShape_det`, `simpleNull_binomial_expFamily`, `simpleNull_binomialProb`,
   `simpleNull_iid_expFamily`, `simpleNull_iid_gaussian_det`).
3. **Section IV-D reductions** (`arXiv_SongDulekGezici.tex:606-632`):
   `simpleNull_linear_singleton_iff_isMostPowerfulTest`, `simpleNull_np_threshold`,
   `simpleNull_mlr_exists_isUMPTest`, `simpleNull_linear_mlr_threshold`,
   `simpleNull_linear_mlr_det_ump_of_atomless`, and `simpleNull_linear_mlr_det_ump`.
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### 1. Corollary 7: Exponential-Family Two-Sided Optimality -/

/-- **Corollary 7 (General Exponential Family)**: on any compact subset
`Θ ⊆ expFamilyDomain μ h T`, a simple-null composite-alternative problem with regular strictly
increasing utility admits an optimal two-sided sufficient-statistic rule `twoSidedStatRule T ℓ u γ`
with `ℓ ≤ u` and exact Type I size `α`. -/
theorem cor_exponentialFamily_simpleNull {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : EReal) (γ : Y → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalSimpleNull μ (fun θ : Θ ↦ expFamilyDensity μ h T θ) θ₀ Θ₁ g Λ₁ α
        (twoSidedStatRule T ℓ u γ) ∧
      powerFun μ (fun θ : Θ ↦ expFamilyDensity μ h T θ)
        (twoSidedStatRule T ℓ u γ) θ₀ = α := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  exact simpleNull_convex_suffStat
    (isDensityFamily_expFamilyDensity hh_meas hh_nonneg hT_meas hh_pos hΘ_sub)
    (hasTVContinuousMutuallyAbsCont_expFamilyDensity hh_nonneg hh_pos hΘ_compact hΘ_sub)
    θ₀ Θ₁ Λ₁ hα hg hg_pos hT_meas (fun θ z ↦ expFamilyLikelihoodRatio μ h T θ₀ θ z)
    (fun θ hθ ↦ strictConvexOn_expFamilyLikelihoodRatio hh_nonneg hh_pos (hΘ_sub θ₀.2)
      (hΘ_sub θ.2) (Subtype.coe_ne_coe.mpr (hΘ₁_ne θ hθ)))
    (fun θ hθ y ↦ (expFamilyDensity_likelihood_ratio_strictConvexOn hh_nonneg hh_pos
      (hΘ_sub θ₀.2) (hΘ_sub θ.2) (Subtype.coe_ne_coe.mpr (hΘ₁_ne θ hθ))).2.1 y)

/-- **Corollary 7 (Deterministic Atomless Exponential Family)**: when the sufficient statistic `T`
has no point masses under `μ`, the optimal rule in `cor_exponentialFamily_simpleNull` refines to
the deterministic strict-interval test `detTwoSidedStatRule T ℓ u` with `ℓ < u`. -/
theorem cor_exponentialFamily_simpleNull_det {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    (hT_atomless : ∀ c : ℝ, μ {y | T y = c} = 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalSimpleNull μ (fun θ : Θ ↦ expFamilyDensity μ h T θ) θ₀ Θ₁ g Λ₁ α
        (detTwoSidedStatRule T ℓ u) ∧
      powerFun μ (fun θ : Θ ↦ expFamilyDensity μ h T θ)
        (detTwoSidedStatRule T ℓ u) θ₀ = α := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  exact simpleNull_convex_suffStat_det
    (isDensityFamily_expFamilyDensity hh_meas hh_nonneg hT_meas hh_pos hΘ_sub)
    (hasTVContinuousMutuallyAbsCont_expFamilyDensity hh_nonneg hh_pos hΘ_compact hΘ_sub)
    θ₀ Θ₁ Λ₁ hα hg hg_pos hT_meas hT_atomless (fun θ z ↦ expFamilyLikelihoodRatio μ h T θ₀ θ z)
    (fun θ hθ ↦ strictConvexOn_expFamilyLikelihoodRatio hh_nonneg hh_pos (hΘ_sub θ₀.2)
      (hΘ_sub θ.2) (Subtype.coe_ne_coe.mpr (hΘ₁_ne θ hθ)))
    (fun θ hθ y ↦ (expFamilyDensity_likelihood_ratio_strictConvexOn hh_nonneg hh_pos
      (hΘ_sub θ₀.2) (hΘ_sub θ.2) (Subtype.coe_ne_coe.mpr (hΘ₁_ne θ hθ))).2.1 y)

/-! ### 2. Geometric, Poisson, Continuous, Binomial, and i.i.d. Exponential Family Models -/

/-- Base density `h(y) = 1` for the Geometric exponential family on `ℕ` w.r.t. `Measure.count`. -/
def geometricBaseDensity (_ : ℕ) : ℝ := 1

/-- Unapplied definitional equality for `geometricBaseDensity`. -/
theorem geometricBaseDensity_def : geometricBaseDensity = fun _ : ℕ ↦ (1 : ℝ) := (rfl)

/-- Pointwise evaluation of `geometricBaseDensity`. -/
@[simp, grind =] theorem geometricBaseDensity_apply (y : ℕ) : geometricBaseDensity y = 1 := (rfl)

/-- Sufficient statistic `T(y) = y` for the Geometric exponential family on `ℕ`. -/
def geometricSuffStat (y : ℕ) : ℝ := (y : ℝ)

/-- Unapplied definitional equality for `geometricSuffStat`. -/
theorem geometricSuffStat_def : geometricSuffStat = fun y : ℕ ↦ (y : ℝ) := (rfl)

/-- Pointwise evaluation of `geometricSuffStat`. -/
@[simp, grind =] theorem geometricSuffStat_apply (y : ℕ) : geometricSuffStat y = (y : ℝ) := (rfl)

private lemma geometric_integrand_eq (θ : ℝ) :
    (fun y : ℕ ↦ geometricBaseDensity y * Real.exp (θ * geometricSuffStat y)) =
      fun y : ℕ ↦ (Real.exp θ) ^ y := by
  ext y; rw [geometricBaseDensity_apply, geometricSuffStat_apply, one_mul, mul_comm,
    Real.exp_nat_mul]

/-- Exact natural parameter domain `(-∞, 0)` of the Geometric exponential family on `ℕ`. -/
theorem expFamilyDomain_geometric_eq_Iio :
    expFamilyDomain Measure.count geometricBaseDensity geometricSuffStat = Iio (0 : ℝ) := by
  ext θ
  rw [mem_expFamilyDomain_iff, geometric_integrand_eq, integrable_count_iff, mem_Iio]
  have hnorm : (fun y : ℕ ↦ ‖(Real.exp θ) ^ y‖) = fun y : ℕ ↦ (Real.exp θ) ^ y := by
    ext y; exact Real.norm_of_nonneg (pow_nonneg (Real.exp_pos θ).le y)
  rw [hnorm, summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg (Real.exp_pos θ).le,
    Real.exp_lt_one_iff]

/-- Normalizing constant `1 - exp θ` for the Geometric exponential family at `θ < 0`. -/
theorem expFamilyNormConst_geometric {θ : ℝ} (hθ : θ < 0) :
    expFamilyNormConst Measure.count geometricBaseDensity geometricSuffStat θ =
      1 - Real.exp θ := by
  have hint : Integrable (fun y : ℕ ↦ (Real.exp θ) ^ y) Measure.count := by
    have hθ_mem : θ ∈ expFamilyDomain Measure.count geometricBaseDensity geometricSuffStat := by
      rw [expFamilyDomain_geometric_eq_Iio]; exact hθ
    have h1 := mem_expFamilyDomain_iff.mp hθ_mem
    rwa [geometric_integrand_eq] at h1
  rw [expFamilyNormConst_apply, geometric_integrand_eq, integral_countable hint]
  simp_rw [count_real_singleton, smul_eq_mul, one_mul,
    tsum_geometric_of_lt_one (Real.exp_pos θ).le (Real.exp_lt_one_iff.mpr hθ), inv_inv]

/-- Identification of the Geometric exponential family with `ProbabilityTheory.geometricMeasure`
at success probability `1 - exp θ`. -/
theorem expFamilyDensity_geometric_eq_geometricMeasure {θ : ℝ} (hθ : θ < 0) (y : ℕ) :
    expFamilyDensity Measure.count geometricBaseDensity geometricSuffStat θ y =
      (geometricMeasure ⟨1 - Real.exp θ,
        ⟨sub_nonneg.mpr (Real.exp_lt_one_iff.mpr hθ).le,
         sub_le_self 1 (Real.exp_pos θ).le⟩⟩).real {y} := by
  let p : unitInterval := ⟨1 - Real.exp θ,
    ⟨sub_nonneg.mpr (Real.exp_lt_one_iff.mpr hθ).le, sub_le_self 1 (Real.exp_pos θ).le⟩⟩
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have hval : (p : ℝ) = 0 := congrArg Subtype.val h0
    have := Real.exp_lt_one_iff.mpr hθ; dsimp only [p] at hval; linarith
  rw [geometricMeasure_real_singleton hp0 y, expFamilyDensity_apply,
    expFamilyNormConst_geometric hθ, geometricBaseDensity_apply, geometricSuffStat_apply,
    mul_one, mul_comm θ (y : ℝ), Real.exp_nat_mul]
  change (1 - Real.exp θ) * Real.exp θ ^ y = (1 - (1 - Real.exp θ)) ^ y * (1 - Real.exp θ)
  ring

/-- Corollary 7 applied to the Geometric exponential family on any compact `Θ ⊆ (-∞, 0)`. -/
theorem simpleNull_geometric {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ Iio (0 : ℝ))
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : EReal) (γ : ℕ → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalSimpleNull Measure.count
        (fun θ : Θ ↦ expFamilyDensity Measure.count geometricBaseDensity geometricSuffStat θ)
        θ₀ Θ₁ g Λ₁ α (twoSidedStatRule geometricSuffStat ℓ u γ) ∧
      powerFun Measure.count
        (fun θ : Θ ↦ expFamilyDensity Measure.count geometricBaseDensity geometricSuffStat θ)
        (twoSidedStatRule geometricSuffStat ℓ u γ) θ₀ = α := by
  have hh_pos : (Measure.count : Measure ℕ) {y | 0 < geometricBaseDensity y} ≠ 0 := by
    rw [show {y : ℕ | 0 < geometricBaseDensity y} = univ by ext y; simp, Measure.count_univ]; simp
  exact cor_exponentialFamily_simpleNull .of_discrete (fun _ ↦ zero_le_one) .of_discrete hh_pos
    hΘ_compact (hΘ_sub.trans expFamilyDomain_geometric_eq_Iio.symm.subset)
    θ₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos

/-- Base density `h(y) = (y!)⁻¹` for the Poisson exponential family on `ℕ` w.r.t.
`Measure.count`. -/
noncomputable def poissonBaseDensity (y : ℕ) : ℝ := (Nat.factorial y : ℝ)⁻¹

/-- Unapplied definitional equality for `poissonBaseDensity`. -/
theorem poissonBaseDensity_def : poissonBaseDensity = fun y : ℕ ↦ (Nat.factorial y : ℝ)⁻¹ := (rfl)

/-- Pointwise evaluation of `poissonBaseDensity`. -/
@[simp, grind =] theorem poissonBaseDensity_apply (y : ℕ) :
    poissonBaseDensity y = (Nat.factorial y : ℝ)⁻¹ := (rfl)

/-- Sufficient statistic `T(y) = y` for the Poisson exponential family on `ℕ`. -/
def poissonSuffStat (y : ℕ) : ℝ := (y : ℝ)

/-- Unapplied definitional equality for `poissonSuffStat`. -/
theorem poissonSuffStat_def : poissonSuffStat = fun y : ℕ ↦ (y : ℝ) := (rfl)

/-- Pointwise evaluation of `poissonSuffStat`. -/
@[simp, grind =] theorem poissonSuffStat_apply (y : ℕ) : poissonSuffStat y = (y : ℝ) := (rfl)

private lemma poisson_integrand_eq (θ : ℝ) :
    (fun y : ℕ ↦ poissonBaseDensity y * Real.exp (θ * poissonSuffStat y)) =
      fun y : ℕ ↦ (Real.exp θ) ^ y / (Nat.factorial y : ℝ) := by
  ext y; rw [poissonBaseDensity_apply, poissonSuffStat_apply, mul_comm θ (y : ℝ),
    Real.exp_nat_mul, div_eq_inv_mul, mul_comm]

/-- Exact natural parameter domain `ℝ` of the Poisson exponential family on `ℕ`. -/
theorem expFamilyDomain_poisson_eq_univ :
    expFamilyDomain Measure.count poissonBaseDensity poissonSuffStat = univ := by
  ext θ
  simp only [mem_expFamilyDomain_iff, mem_univ, iff_true, poisson_integrand_eq,
    integrable_count_iff]
  have hnorm : (fun y : ℕ ↦ ‖(Real.exp θ) ^ y / (Nat.factorial y : ℝ)‖) =
      fun y : ℕ ↦ (Real.exp θ) ^ y / (Nat.factorial y : ℝ) := by
    ext y; exact Real.norm_of_nonneg (div_nonneg (pow_nonneg (Real.exp_pos θ).le y)
      (Nat.cast_nonneg _))
  rw [hnorm]; exact (NormedSpace.expSeries_div_hasSum_exp (Real.exp θ)).summable

/-- Normalizing constant `exp(-exp θ)` for the Poisson exponential family. -/
theorem expFamilyNormConst_poisson (θ : ℝ) :
    expFamilyNormConst Measure.count poissonBaseDensity poissonSuffStat θ =
      Real.exp (-Real.exp θ) := by
  have hint : Integrable (fun y : ℕ ↦ (Real.exp θ) ^ y / (Nat.factorial y : ℝ)) Measure.count := by
    have h1 := mem_expFamilyDomain_iff.mp (expFamilyDomain_poisson_eq_univ.symm ▸ mem_univ θ)
    rwa [poisson_integrand_eq] at h1
  rw [expFamilyNormConst_apply, poisson_integrand_eq, integral_countable hint]
  simp_rw [count_real_singleton, smul_eq_mul, one_mul]
  rw [(NormedSpace.expSeries_div_hasSum_exp (Real.exp θ)).tsum_eq, ← Real.exp_eq_exp_ℝ,
    ← Real.exp_neg]

/-- Identification of the Poisson exponential family with `ProbabilityTheory.poissonMeasure`
at rate `exp θ`. -/
theorem expFamilyDensity_poisson_eq_poissonMeasure (θ : ℝ) (y : ℕ) :
    expFamilyDensity Measure.count poissonBaseDensity poissonSuffStat θ y =
      (poissonMeasure ⟨Real.exp θ, (Real.exp_pos θ).le⟩).real {y} := by
  let r : NNReal := ⟨Real.exp θ, (Real.exp_pos θ).le⟩
  rw [show (⟨Real.exp θ, (Real.exp_pos θ).le⟩ : NNReal) = r from rfl,
    poissonMeasure_real_singleton r y, expFamilyDensity_apply, expFamilyNormConst_poisson,
    poissonBaseDensity_apply, poissonSuffStat_apply, mul_comm θ (y : ℝ), Real.exp_nat_mul]
  change Real.exp (-Real.exp θ) * (Nat.factorial y : ℝ)⁻¹ * Real.exp θ ^ y =
    Real.exp (-Real.exp θ) * Real.exp θ ^ y / (Nat.factorial y : ℝ)
  ring

/-- Corollary 7 applied to the Poisson exponential family on any compact `Θ : Set ℝ`. -/
theorem simpleNull_poisson {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : EReal) (γ : ℕ → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalSimpleNull Measure.count
        (fun θ : Θ ↦ expFamilyDensity Measure.count poissonBaseDensity poissonSuffStat θ)
        θ₀ Θ₁ g Λ₁ α (twoSidedStatRule poissonSuffStat ℓ u γ) ∧
      powerFun Measure.count
        (fun θ : Θ ↦ expFamilyDensity Measure.count poissonBaseDensity poissonSuffStat θ)
        (twoSidedStatRule poissonSuffStat ℓ u γ) θ₀ = α := by
  have hh_pos : (Measure.count : Measure ℕ) {y | 0 < poissonBaseDensity y} ≠ 0 := by
    rw [show {y : ℕ | 0 < poissonBaseDensity y} = univ by
      ext y; simp [poissonBaseDensity_apply, Nat.factorial_pos y], Measure.count_univ]; simp
  exact cor_exponentialFamily_simpleNull .of_discrete
    (fun y ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) .of_discrete hh_pos hΘ_compact
    (expFamilyDomain_poisson_eq_univ ▸ subset_univ Θ) θ₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos

/-- Corollary 7 (deterministic strict-interval rule) applied to the Gaussian location family
`gaussianLocationDensity σ` (`σ > 0`) on any compact `Θ : Set ℝ`. -/
theorem simpleNull_gaussianLocation_det {σ : ℝ} (hσ : 0 < σ)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalSimpleNull volume (fun θ : Θ ↦ gaussianLocationDensity σ θ) θ₀ Θ₁ g Λ₁ α
        (detTwoSidedStatRule (gaussianSuffStat σ) ℓ u) ∧
      powerFun volume (fun θ : Θ ↦ gaussianLocationDensity σ θ)
        (detTwoSidedStatRule (gaussianSuffStat σ) ℓ u) θ₀ = α := by
  have hh_pos : (volume : Measure ℝ) {y | 0 < gaussianBaseMeasureDensity σ y} ≠ 0 := by
    rw [show {y : ℝ | 0 < gaussianBaseMeasureDensity σ y} = univ by
      ext y; simp only [mem_ofPred_eq, mem_univ, iff_true, gaussianBaseMeasureDensity_apply]
      positivity, Real.volume_univ]; simp
  have hcor := cor_exponentialFamily_simpleNull_det
    (by rw [gaussianBaseMeasureDensity_def]; fun_prop)
    (fun y ↦ by rw [gaussianBaseMeasureDensity_apply]; positivity)
    (by rw [gaussianSuffStat_def]; fun_prop) hh_pos (volume_gaussianSuffStat_eq_const hσ)
    hΘ_compact ((expFamilyDomain_gaussian_eq_univ hσ).symm ▸ subset_univ Θ)
    θ₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos
  have heq : (fun θ : Θ ↦ expFamilyDensity volume (gaussianBaseMeasureDensity σ)
      (gaussianSuffStat σ) θ) = fun θ : Θ ↦ gaussianLocationDensity σ θ := by
    ext θ y; exact (gaussianLocationDensity_eq_expFamilyDensity hσ θ y).symm
  rwa [heq] at hcor

/-- Corollary 7 (deterministic strict-interval rule) applied to the Exponential rate family on any
compact `Θ ⊆ (0, ∞)`. -/
theorem simpleNull_expRate_det {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ Ioi (0 : ℝ))
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalSimpleNull volume
        (fun θ : Θ ↦ expFamilyDensity volume expRateBaseDensity expRateSuffStat θ)
        θ₀ Θ₁ g Λ₁ α (detTwoSidedStatRule expRateSuffStat ℓ u) ∧
      powerFun volume
        (fun θ : Θ ↦ expFamilyDensity volume expRateBaseDensity expRateSuffStat θ)
        (detTwoSidedStatRule expRateSuffStat ℓ u) θ₀ = α := by
  have hh_pos : (volume : Measure ℝ) {y | 0 < expRateBaseDensity y} ≠ 0 := by
    have hset : {y : ℝ | 0 < expRateBaseDensity y} = Ioi (0 : ℝ) := by
      ext y; by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [expRateBaseDensity_apply, hy]
    rw [hset, Real.volume_Ioi]; simp
  exact cor_exponentialFamily_simpleNull_det
    (by rw [expRateBaseDensity_def]; exact measurable_const.indicator measurableSet_Ioi)
    (fun y ↦ by rw [expRateBaseDensity_apply]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    (by rw [expRateSuffStat_def]; fun_prop) hh_pos volume_expRateSuffStat_eq_const hΘ_compact
    (hΘ_sub.trans expFamilyDomain_expRate_eq_Ioi.symm.subset) θ₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos

/-- Corollary 7 (deterministic strict-interval rule) applied to the single-shape Beta family on
any compact `Θ ⊆ (0, ∞)`. -/
theorem simpleNull_betaShape_det {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (hΘ_sub : Θ ⊆ Ioi (0 : ℝ)) (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalSimpleNull volume
        (fun θ : Θ ↦ expFamilyDensity volume betaShapeBaseDensity betaShapeSuffStat θ)
        θ₀ Θ₁ g Λ₁ α (detTwoSidedStatRule betaShapeSuffStat ℓ u) ∧
      powerFun volume
        (fun θ : Θ ↦ expFamilyDensity volume betaShapeBaseDensity betaShapeSuffStat θ)
        (detTwoSidedStatRule betaShapeSuffStat ℓ u) θ₀ = α := by
  have hh_pos : (volume : Measure ℝ) {y | 0 < betaShapeBaseDensity y} ≠ 0 := by
    have hset : {y : ℝ | 0 < betaShapeBaseDensity y} = Ioo (0 : ℝ) 1 := by
      ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · simp [betaShapeBaseDensity_apply, hy, hy.1]
      · simp [betaShapeBaseDensity_apply, hy]
    rw [hset, Real.volume_Ioo]; simp
  exact cor_exponentialFamily_simpleNull_det
    (by rw [betaShapeBaseDensity_def]; exact measurable_inv.indicator measurableSet_Ioo)
    (fun y ↦ by
      rw [betaShapeBaseDensity_apply]
      exact indicator_nonneg (fun z (hz : z ∈ Ioo 0 1) ↦ inv_nonneg.mpr hz.1.le) y)
    (by rw [betaShapeSuffStat_def]; exact Real.measurable_log) hh_pos
    volume_betaShapeSuffStat_eq_const hΘ_compact
    (hΘ_sub.trans expFamilyDomain_betaShape_eq_Ioi.symm.subset) θ₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos

/-- Corollary 7 applied to the `n`-trial Binomial exponential family in its natural parameter on
any compact `Θ : Set ℝ`. -/
theorem simpleNull_binomial_expFamily (n : ℕ) {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : EReal) (γ : Fin (n + 1) → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalSimpleNull Measure.count (fun θ : Θ ↦
        expFamilyDensity Measure.count (binomialBaseDensity n) (binomialSuffStat n) θ)
        θ₀ Θ₁ g Λ₁ α (twoSidedStatRule (binomialSuffStat n) ℓ u γ) ∧
      powerFun Measure.count (fun θ : Θ ↦
        expFamilyDensity Measure.count (binomialBaseDensity n) (binomialSuffStat n) θ)
        (twoSidedStatRule (binomialSuffStat n) ℓ u γ) θ₀ = α :=
  cor_exponentialFamily_simpleNull .of_discrete (binomialBaseDensity_nonneg n) .of_discrete
    (measure_count_pos_binomialBaseDensity n) hΘ_compact
    ((expFamilyDomain_binomial_eq_univ n).symm ▸ subset_univ Θ) θ₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos

/-- Corollary 7 applied to the `n`-trial Binomial family `binomialProbDensity n` parameterized by
success probability `p ∈ Θ ⊆ (0, 1)` on compact `Θ`. -/
theorem simpleNull_binomialProb (n : ℕ) {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (hΘ_sub : Θ ⊆ Ioo (0 : ℝ) 1) (p₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁)
    [IsProbabilityMeasure Λ₁] (hΘ₁_ne : ∀ p ∈ Θ₁, p ≠ p₀)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsRegularUtility g)
    (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : EReal) (γ : Fin (n + 1) → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalSimpleNull Measure.count
        (fun p : Θ ↦ binomialProbDensity n (p : ℝ)) p₀ Θ₁ g Λ₁ α
        (twoSidedStatRule (binomialSuffStat n) ℓ u γ) ∧
      powerFun Measure.count
        (fun p : Θ ↦ binomialProbDensity n (p : ℝ))
        (twoSidedStatRule (binomialSuffStat n) ℓ u γ) p₀ = α := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  let f : Θ → Fin (n + 1) → ℝ := fun p ↦ binomialProbDensity n (p : ℝ)
  have hf : IsDensityFamily Measure.count f := by
    rw [isDensityFamily_iff]
    refine ⟨?_, fun p y ↦ binomialProbDensity_nonneg (Ioo_subset_Icc_self (hΘ_sub p.2)) y,
      fun p ↦ integral_binomialProbDensity n p.1⟩
    have hsum : Function.uncurry f = fun q : Θ × Fin (n + 1) ↦ ∑ k : Fin (n + 1), if q.2 = k then
        (Nat.choose n k.1 : ℝ) * (q.1 : ℝ) ^ k.1 * (1 - (q.1 : ℝ)) ^ (n - k.1) else 0 := by
      ext q; rw [Function.uncurry_apply_pair, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      exact binomialProbDensity_apply n q.1 q.2
    have hm : Measurable (fun q : Θ × Fin (n + 1) ↦ (q.1 : ℝ)) :=
      measurable_subtype_coe.comp measurable_fst
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
      (measurable_snd (measurableSet_singleton k))
      ((measurable_const.mul (hm.pow_const k.1)).mul ((measurable_const.sub hm).pow_const _))
      measurable_const
  have hcont := hasTVContinuousMutuallyAbsCont_of_dominated hf
    (Filter.Eventually.of_forall fun y ↦ by simp only [f, binomialProbDensity_apply]; fun_prop)
    (MeasureTheory.Integrable.of_finite :
      Integrable (fun y : Fin (n + 1) ↦ (Nat.choose n y.1 : ℝ)) Measure.count)
    (Filter.Eventually.of_forall fun y p ↦ by
      have hp_mem := Ioo_subset_Icc_self (hΘ_sub p.2)
      rw [abs_of_nonneg (binomialProbDensity_nonneg hp_mem y), binomialProbDensity_apply, mul_assoc]
      have hmul : (p : ℝ) ^ y.1 * (1 - (p : ℝ)) ^ (n - y.1) ≤ 1 := (mul_le_mul
        (pow_le_one₀ hp_mem.1 hp_mem.2) (pow_le_one₀ (sub_nonneg.mpr hp_mem.2)
          (sub_le_self 1 hp_mem.1))
        (pow_nonneg (sub_nonneg.mpr hp_mem.2) _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)).trans_eq (mul_one _))
    (fun p p' ↦ Filter.Eventually.of_forall fun y ↦ by
      have hpos : ∀ q : Θ, 0 < f q y := fun q ↦ by
        have hq0 := (hΘ_sub q.2).1; have h1q := sub_pos.mpr (hΘ_sub q.2).2
        have hc : (0 : ℝ) < Nat.choose n y.1 :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp y.2))
        dsimp only [f]; rw [binomialProbDensity_apply]; positivity
      exact ⟨fun h ↦ absurd h (hpos p).ne', fun h ↦ absurd h (hpos p').ne'⟩)
  let logit : ℝ → ℝ := fun p ↦ Real.log (p / (1 - p))
  have hlogit_inj : ∀ {p₁ p₂ : ℝ}, p₁ ∈ Ioo (0 : ℝ) 1 → p₂ ∈ Ioo (0 : ℝ) 1 →
      p₁ ≠ p₂ → logit p₁ ≠ logit p₂ := fun {p₁ p₂} hp₁ hp₂ hne heq ↦ by
    have hfrac : p₁ / (1 - p₁) = p₂ / (1 - p₂) := by
      have := congrArg Real.exp heq
      rwa [Real.exp_log (div_pos hp₁.1 (sub_pos.mpr hp₁.2)),
        Real.exp_log (div_pos hp₂.1 (sub_pos.mpr hp₂.2))] at this
    field_simp [(sub_pos.mpr hp₁.2).ne', (sub_pos.mpr hp₂.2).ne'] at hfrac
    exact hne (by linarith)
  have hdom : ∀ p : ℝ, p ∈ expFamilyDomain Measure.count (binomialBaseDensity n)
      (binomialSuffStat n) := fun p ↦ by rw [expFamilyDomain_binomial_eq_univ]; exact mem_univ p
  let φ : Θ → ℝ → ℝ := fun p z ↦ expFamilyLikelihoodRatio Measure.count
    (binomialBaseDensity n) (binomialSuffStat n) (logit p₀.1) (logit p.1) z
  refine simpleNull_convex_suffStat hf hcont p₀ Θ₁ Λ₁ hα hg hg_pos .of_discrete φ
    (fun p hp ↦ strictConvexOn_expFamilyLikelihoodRatio (binomialBaseDensity_nonneg n)
      (measure_count_pos_binomialBaseDensity n) (hdom _) (hdom _)
      (hlogit_inj (hΘ_sub p.2) (hΘ_sub p₀.2) (Subtype.coe_ne_coe.mpr (hΘ₁_ne p hp))))
    (fun p hp y ↦ ?_)
  have h_ex := (expFamilyDensity_likelihood_ratio_strictConvexOn (binomialBaseDensity_nonneg n)
    (measure_count_pos_binomialBaseDensity n) (hdom (logit p₀.1)) (hdom (logit p.1))
    (hlogit_inj (hΘ_sub p.2) (hΘ_sub p₀.2) (Subtype.coe_ne_coe.mpr (hΘ₁_ne p hp)))).2.1 y
  dsimp only [f, φ]
  rwa [binomialProbDensity_eq_expFamilyDensity (hΘ_sub p.2).1 (hΘ_sub p.2).2 y,
    binomialProbDensity_eq_expFamilyDensity (hΘ_sub p₀.2).1 (hΘ_sub p₀.2).2 y]

private lemma measurable_iidBaseDensity (n : ℕ) {Y : Type*} [MeasurableSpace Y]
    {h : Y → ℝ} (hh : Measurable h) : Measurable (iidBaseDensity n h) := by
  rw [iidBaseDensity_def]; exact Finset.measurable_prod Finset.univ fun i _ ↦
    hh.comp (measurable_pi_apply i)

private lemma iidBaseDensity_nonneg (n : ℕ) {Y : Type*} {h : Y → ℝ}
    (hh : ∀ y, 0 ≤ h y) (y : Fin n → Y) : 0 ≤ iidBaseDensity n h y := by
  rw [iidBaseDensity_apply]; exact Finset.prod_nonneg fun i _ ↦ hh (y i)

private lemma measurable_iidSuffStat (n : ℕ) {Y : Type*} [MeasurableSpace Y]
    {T : Y → ℝ} (hT : Measurable T) : Measurable (iidSuffStat n T) := by
  rw [iidSuffStat_def]; exact Finset.measurable_sum Finset.univ fun i _ ↦
    hT.comp (measurable_pi_apply i)

/-- Corollary 7 applied to an `n`-sample i.i.d. product exponential family (`n ≥ 1`) on any
compact `Θ ⊆ expFamilyDomain μ h T`. -/
theorem simpleNull_iid_expFamily (n : ℕ) [NeZero n] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : EReal) (γ : (Fin n → Y) → ℝ), IsRandomizedTest γ ∧ ℓ ≤ u ∧
      IsOptimalSimpleNull (Measure.pi fun _ : Fin n ↦ μ)
        (fun θ : Θ ↦ expFamilyDensity (Measure.pi fun _ : Fin n ↦ μ)
          (iidBaseDensity n h) (iidSuffStat n T) θ)
        θ₀ Θ₁ g Λ₁ α (twoSidedStatRule (iidSuffStat n T) ℓ u γ) ∧
      powerFun (Measure.pi fun _ : Fin n ↦ μ)
        (fun θ : Θ ↦ expFamilyDensity (Measure.pi fun _ : Fin n ↦ μ)
          (iidBaseDensity n h) (iidSuffStat n T) θ)
        (twoSidedStatRule (iidSuffStat n T) ℓ u γ) θ₀ = α := by
  let μProd : Measure (Fin n → Y) := Measure.pi fun _ : Fin n ↦ μ
  have hh_prod_pos : μProd {y : Fin n → Y | 0 < iidBaseDensity n h y} ≠ 0 := by
    have hsub : Set.univ.pi (fun _ : Fin n ↦ {z : Y | 0 < h z}) ⊆
        {y : Fin n → Y | 0 < iidBaseDensity n h y} := fun y hy ↦ by
      rw [mem_ofPred_eq, iidBaseDensity_apply]; exact Finset.prod_pos fun i _ ↦ hy i trivial
    intro h0; have hpi0 := measure_mono_null hsub h0
    rw [show μProd = Measure.pi fun _ : Fin n ↦ μ from rfl, Measure.pi_pi] at hpi0
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpi0
    exact hh_pos ((pow_eq_zero_iff (NeZero.ne n)).mp hpi0)
  exact cor_exponentialFamily_simpleNull (measurable_iidBaseDensity n hh_meas)
    (iidBaseDensity_nonneg n hh_nonneg) (measurable_iidSuffStat n hT_meas) hh_prod_pos hΘ_compact
    (by rw [expFamilyDomain_iid_eq n hh_nonneg hh_pos]; exact hΘ_sub)
    θ₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos

/-- Corollary 7 (deterministic strict-interval rule) applied to `n` i.i.d. Gaussian location
observations `∏ i, gaussianLocationDensity σ θ (y i)` (`n ≥ 1`, `σ > 0`). -/
theorem simpleNull_iid_gaussian_det (n : ℕ) [NeZero n] {σ : ℝ} (hσ : 0 < σ)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁]
    (hΘ₁_ne : ∀ θ ∈ Θ₁, θ ≠ θ₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalSimpleNull (Measure.pi fun _ : Fin n ↦ volume)
        (fun θ : Θ ↦ fun y : Fin n → ℝ ↦ ∏ i : Fin n, gaussianLocationDensity σ θ (y i))
        θ₀ Θ₁ g Λ₁ α (detTwoSidedStatRule (iidSuffStat n (gaussianSuffStat σ)) ℓ u) ∧
      powerFun (Measure.pi fun _ : Fin n ↦ volume)
        (fun θ : Θ ↦ fun y : Fin n → ℝ ↦ ∏ i : Fin n, gaussianLocationDensity σ θ (y i))
        (detTwoSidedStatRule (iidSuffStat n (gaussianSuffStat σ)) ℓ u) θ₀ = α := by
  let μProd : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ volume
  have hh_single : Measurable (gaussianBaseMeasureDensity σ) := by
    rw [gaussianBaseMeasureDensity_def]; fun_prop
  have hh_nn_single : ∀ y, 0 ≤ gaussianBaseMeasureDensity σ y := fun y ↦ by
    rw [gaussianBaseMeasureDensity_apply]; positivity
  have hT_single : Measurable (gaussianSuffStat σ) := by rw [gaussianSuffStat_def]; fun_prop
  have hh_pos : μProd {y | 0 < iidBaseDensity n (gaussianBaseMeasureDensity σ) y} ≠ 0 := by
    rw [show {y : Fin n → ℝ | 0 < iidBaseDensity n (gaussianBaseMeasureDensity σ) y} = univ by
      ext y; simp only [mem_ofPred_eq, mem_univ, iff_true, iidBaseDensity_apply]
      exact Finset.prod_pos fun i _ ↦ by rw [gaussianBaseMeasureDensity_apply]; positivity,
      show μProd = Measure.pi fun _ : Fin n ↦ volume from rfl, Measure.pi_univ]; simp
  have hT_atomless : ∀ c : ℝ,
      μProd {y : Fin n → ℝ | iidSuffStat n (gaussianSuffStat σ) y = c} = 0 := fun c ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let S' : Set (ℝ × (Fin m → ℝ)) := {p | p.1 / σ ^ 2 + ∑ i : Fin m, p.2 i / σ ^ 2 = c}
    have hpre : e ⁻¹' S' =
        {y : Fin (m + 1) → ℝ | iidSuffStat (m + 1) (gaussianSuffStat σ) y = c} := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, S', iidSuffStat_apply, gaussianSuffStat_apply,
        Fin.sum_univ_succ]; rfl
    have hS'_meas : MeasurableSet S' := measurableSet_eq_fun
      ((measurable_fst.div_const (σ ^ 2)).add (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i : Measurable fun x : Fin m → ℝ ↦ x i).comp
          measurable_snd).div_const (σ ^ 2))) measurable_const
    have hpre' : e ⁻¹' S' =
        {y : Fin (m + 1) → ℝ | iidSuffStat (m + 1) (gaussianSuffStat σ) y = c} := hpre
    rw [show μProd {y : Fin m.succ → ℝ | iidSuffStat m.succ (gaussianSuffStat σ) y = c} =
          (volume : Measure (Fin (m + 1) → ℝ)) (e ⁻¹' S') from by rw [hpre']; rfl,
      hmp.measure_preimage_emb e.measurableEmbedding]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) S' = 0
    rw [Measure.prod_apply_symm hS'_meas]
    have hae : ∀ᵐ y' ∂(volume : Measure (Fin m → ℝ)),
        (volume : Measure ℝ) ((fun t : ℝ ↦ (t, y')) ⁻¹' S') = 0 :=
      Filter.Eventually.of_forall fun y' ↦ by
        have hslice : (fun t : ℝ ↦ (t, y')) ⁻¹' S' =
            {(c - ∑ i : Fin m, y' i / σ ^ 2) * σ ^ 2} := by
          ext t; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, S']
          rw [← eq_sub_iff_add_eq, div_eq_iff (pow_ne_zero 2 hσ.ne')]
        rw [hslice, Real.volume_singleton]
    simpa using lintegral_congr_ae hae
  have hh_pos_single : (volume : Measure ℝ) {y | 0 < gaussianBaseMeasureDensity σ y} ≠ 0 := by
    rw [show {y : ℝ | 0 < gaussianBaseMeasureDensity σ y} = univ by
      ext y; simp only [mem_ofPred_eq, mem_univ, iff_true, gaussianBaseMeasureDensity_apply]
      positivity, Real.volume_univ]; simp
  have hcor := cor_exponentialFamily_simpleNull_det (μ := μProd)
    (measurable_iidBaseDensity n hh_single) (iidBaseDensity_nonneg n hh_nn_single)
    (measurable_iidSuffStat n hT_single) hh_pos hT_atomless hΘ_compact
    (by rw [expFamilyDomain_iid_eq n hh_nn_single hh_pos_single, expFamilyDomain_gaussian_eq_univ
      hσ]; exact subset_univ Θ) θ₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos
  have heq : (fun θ : Θ ↦ expFamilyDensity μProd (iidBaseDensity n (gaussianBaseMeasureDensity σ))
      (iidSuffStat n (gaussianSuffStat σ)) θ) =
      fun θ : Θ ↦ fun y : Fin n → ℝ ↦ ∏ i : Fin n, gaussianLocationDensity σ θ (y i) := by
    ext θ y; rw [expFamilyDensity_iid]
    exact Finset.prod_congr rfl fun i _ ↦ (gaussianLocationDensity_eq_expFamilyDensity hσ θ _).symm
  rwa [heq] at hcor

/-! ### 3. Section IV-D Simple-vs-Simple NP & One-Sided MLR UMP Reductions -/

/-- For linear utility `g = id` and a singleton alternative `Θ₁ = {θ₁}` with Dirac prior
`Measure.dirac ⟨θ₁, rfl⟩`, `IsOptimalSimpleNull` is equivalent to `IsMostPowerfulTest`. -/
theorem simpleNull_linear_singleton_iff_isMostPowerfulTest {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y}
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (θ₀ θ₁ : Θ) (α : ℝ) (δStar : Y → ℝ) :
    IsOptimalSimpleNull μ f θ₀ {θ₁} id (Measure.dirac ⟨θ₁, rfl⟩) α δStar ↔
      IsMostPowerfulTest (obsMeasure μ f θ₀) (obsMeasure μ f θ₁) α δStar := by
  have : MeasurableSingletonClass ({θ₁} : Set Θ) := Subsingleton.measurableSingletonClass
  rw [isOptimalSimpleNull_iff, isMostPowerfulTest_iff]; simp_rw [hf.powerFun_eq_testPower]
  constructor <;> rintro ⟨hδ, hle, hopt⟩ <;>
    exact ⟨hδ, hle, fun δ hδ' hδ'le ↦ by simpa only [id_eq, integral_dirac] using hopt δ hδ' hδ'le⟩

/-- Existence of an optimal Neyman–Pearson likelihood-ratio threshold rule for simple-vs-simple
testing at any interior level `α ∈ (0, 1)`. -/
theorem simpleNull_np_threshold {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (θ₀ θ₁ : Θ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ (κ γ : ℝ), 0 ≤ κ ∧ γ ∈ Icc (0 : ℝ) 1 ∧
      IsMostPowerfulTest (obsMeasure μ f θ₀) (obsMeasure μ f θ₁) α
        (thresholdDensityRule (f θ₁) (f θ₀) κ (constDecisionRule γ)) ∧
      IsOptimalSimpleNull μ f θ₀ {θ₁} id (Measure.dirac ⟨θ₁, rfl⟩) α
        (thresholdDensityRule (f θ₁) (f θ₀) κ (constDecisionRule γ)) ∧
      powerFun μ f (thresholdDensityRule (f θ₁) (f θ₀) κ (constDecisionRule γ)) θ₀ = α := by
  let P₀ := obsMeasure μ f θ₀; let P₁ := obsMeasure μ f θ₁
  have : IsProbabilityMeasure P₀ := hf.isProbabilityMeasure_obsMeasure θ₀
  have : IsProbabilityMeasure P₁ := hf.isProbabilityMeasure_obsMeasure θ₁
  let κ := npQuantileThreshold P₀ P₁ α; let γ := npQuantileWeight P₀ P₁ α
  have hγ := npQuantileWeight_mem_Icc P₀ P₁ hα
  have hmp := isMostPowerfulTest_npTest_npQuantile P₀ P₁ hα
  have hpow := testPower_npTest_npQuantile_eq P₀ P₁ hα
  let δ := thresholdDensityRule (f θ₁) (f θ₀) κ (constDecisionRule γ)
  have hδ := isRandomizedTest_thresholdDensityRule (hf.measurable θ₁) (hf.measurable θ₀) κ
    (isRandomizedTest_constDecisionRule hγ)
  let Q := P₀ + P₁
  have hQ_eq : Q = μ.withDensity (fun y ↦ ENNReal.ofReal (f θ₀ y + f θ₁ y)) := by
    simp only [Q, P₀, P₁, obsMeasure_apply]
    rw [← withDensity_add_left (hf.measurable θ₀).ennreal_ofReal _]
    exact withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦
      (ENNReal.ofReal_add (hf.nonneg θ₀ y) (hf.nonneg θ₁ y)).symm)
  have hQ_ac : Q ≪ μ := hQ_eq ▸ withDensity_absolutelyContinuous μ _
  have hP₀Q : P₀ ≪ Q := Measure.AbsolutelyContinuous.rfl.add_right P₁
  have hP₁Q : P₁ ≪ Q := by
    dsimp only [Q]; rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P₀
  have hrn_Q : Q.rnDeriv μ =ᵐ[μ] fun y ↦ ENNReal.ofReal (f θ₀ y + f θ₁ y) := by
    rw [hQ_eq]; exact Measure.rnDeriv_withDensity μ
      ((hf.measurable θ₀).add (hf.measurable θ₁)).ennreal_ofReal
  have hrn_P₀ : P₀.rnDeriv μ =ᵐ[μ] fun y ↦ ENNReal.ofReal (f θ₀ y) := by
    dsimp only [P₀]; rw [obsMeasure_apply]
    exact Measure.rnDeriv_withDensity μ (hf.measurable θ₀).ennreal_ofReal
  have hrn_P₁ : P₁.rnDeriv μ =ᵐ[μ] fun y ↦ ENNReal.ofReal (f θ₁ y) := by
    dsimp only [P₁]; rw [obsMeasure_apply]
    exact Measure.rnDeriv_withDensity μ (hf.measurable θ₁).ennreal_ofReal
  have hQ_pos : ∀ᵐ y ∂Q, 0 < f θ₀ y + f θ₁ y := by
    have hZ_meas : MeasurableSet {y | f θ₀ y + f θ₁ y = 0} :=
      measurableSet_eq_fun ((hf.measurable θ₀).add (hf.measurable θ₁)) measurable_const
    have hZ0 : Q {y | f θ₀ y + f θ₁ y = 0} = 0 := by
      rw [hQ_eq, withDensity_apply _ hZ_meas]; refine lintegral_eq_zero_of_ae_eq_zero ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' hZ_meas]
      exact Filter.Eventually.of_forall fun y (hy : f θ₀ y + f θ₁ y = 0) ↦ by simp [hy]
    rw [ae_iff]; convert hZ0 using 2; ext y; simp only [mem_ofPred_eq, not_lt]
    exact ⟨fun hle ↦ le_antisymm hle (add_nonneg (hf.nonneg θ₀ y) (hf.nonneg θ₁ y)), fun h ↦ h.le⟩
  have hae_Q : npTest P₀ P₁ κ γ =ᵐ[Q] δ := by
    filter_upwards [hQ_pos, hQ_ac.ae_le hrn_Q, hQ_ac.ae_le hrn_P₀, hQ_ac.ae_le hrn_P₁,
      hQ_ac.ae_le (Measure.rnDeriv_mul_rnDeriv hP₀Q),
      hQ_ac.ae_le (Measure.rnDeriv_mul_rnDeriv hP₁Q)] with y hy_pos hq h0 h1 hc0 hc1
    have hp_eq : ∀ {P : Measure Y} {g : Y → ℝ}, (∀ y, 0 ≤ g y) →
        P.rnDeriv μ y = ENNReal.ofReal (g y) → (P.rnDeriv Q * Q.rnDeriv μ) y = P.rnDeriv μ y →
        (P.rnDeriv Q y).toReal * (f θ₀ y + f θ₁ y) = g y := fun {P g} hgnn hrn hc ↦ by
      have hc' : P.rnDeriv Q y * ENNReal.ofReal (f θ₀ y + f θ₁ y) = ENNReal.ofReal (g y) := by
        simpa [Pi.mul_apply, hq] using hc.trans hrn
      have := congrArg ENNReal.toReal hc'
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg (hf.nonneg θ₀ y)
        (hf.nonneg θ₁ y)), ENNReal.toReal_ofReal (hgnn y)] at this
    have hp0_eq := hp_eq (hf.nonneg θ₀) h0 hc0
    have hp1_eq := hp_eq (hf.nonneg θ₁) h1 hc1
    have hmul : (κ * (P₀.rnDeriv Q y).toReal) * (f θ₀ y + f θ₁ y) = κ * f θ₀ y := by
      rw [mul_assoc, hp0_eq]
    have hlt_iff : κ * (P₀.rnDeriv Q y).toReal < (P₁.rnDeriv Q y).toReal ↔
        κ * f θ₀ y < f θ₁ y := by rw [← mul_lt_mul_iff_left₀ hy_pos, hmul, hp1_eq]
    have heq_iff : κ * (P₀.rnDeriv Q y).toReal = (P₁.rnDeriv Q y).toReal ↔
        f θ₁ y = κ * f θ₀ y := by rw [← mul_left_inj' hy_pos.ne', hmul, hp1_eq, eq_comm]
    dsimp only [δ]; rw [npTest_apply, thresholdDensityRule_apply, constDecisionRule_apply]
    by_cases hlt : κ * f θ₀ y < f θ₁ y
    · rw [ite_eq_left (hlt_iff.mpr hlt), ite_eq_left hlt]
    · rw [ite_eq_right (mt hlt_iff.mp hlt), ite_eq_right hlt]
      by_cases heq : f θ₁ y = κ * f θ₀ y
      · rw [ite_eq_left (heq_iff.mpr heq), ite_eq_left heq]
      · rw [ite_eq_right (mt heq_iff.mp heq), ite_eq_right heq]
  have hpow₀ : testPower δ P₀ = α := by
    rw [testPower_def, ← integral_congr_ae (hP₀Q.ae_eq hae_Q), ← testPower_def, hpow]
  have hpow₁ : testPower δ P₁ = testPower (npTest P₀ P₁ κ γ) P₁ := by
    rw [testPower_def, ← integral_congr_ae (hP₁Q.ae_eq hae_Q), ← testPower_def]
  have hmp' : IsMostPowerfulTest P₀ P₁ α δ := by
    rw [isMostPowerfulTest_iff] at hmp ⊢
    exact ⟨hδ, hpow₀.le, fun φ hφ hφle ↦ (hmp.2.2 φ hφ hφle).trans_eq hpow₁.symm⟩
  exact ⟨κ, γ, npQuantileThreshold_nonneg P₀ P₁ hα, hγ, hmp',
    (simpleNull_linear_singleton_iff_isMostPowerfulTest hf θ₀ θ₁ α δ).mpr hmp',
    by rw [hf.powerFun_eq_testPower δ θ₀, hpow₀]⟩

private lemma exists_quantile_statThresholdTest {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {T : Y → ℝ} (hT : Measurable T) (θ₀ : Θ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ t γ : ℝ, γ ∈ Icc (0 : ℝ) 1 ∧ powerFun μ f (statThresholdTest T t γ) θ₀ = α := by
  let P₀ := obsMeasure μ f θ₀
  have : IsProbabilityMeasure P₀ := hf.isProbabilityMeasure_obsMeasure θ₀
  let μT := P₀.map T
  have : IsProbabilityMeasure μT :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  let t := μT.quantile (1 - α)
  have hIio := μT.measureReal_Iio_quantile_le (sub_pos.mpr hα.2)
  have hIic : 1 - α ≤ μT.real (Iic t) := by
    have h := μT.le_cdf_quantile (sub_lt_self 1 hα.1); rwa [cdf_eq_real] at h
  have hIoi : μT.real (Ioi t) ≤ α := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; linarith
  have hIci_eq : μT.real (Ici t) = 1 - μT.real (Iio t) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  have hIci_add : μT.real (Ici t) = μT.real {t} + μT.real (Ioi t) := by
    rw [show Ici t = {t} ∪ Ioi t by ext y; simp [le_iff_eq_or_lt, eq_comm],
      measureReal_union (by simp) measurableSet_Ioi]
  let γ := if μT.real {t} = 0 then 0 else (α - μT.real (Ioi t)) / μT.real {t}
  have hγ : γ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [γ]; split_ifs with ht0
    · exact ⟨le_rfl, zero_le_one⟩
    · have ht_pos : 0 < μT.real {t} := lt_of_le_of_ne measureReal_nonneg (Ne.symm ht0)
      exact ⟨div_nonneg (sub_nonneg.mpr hIoi) ht_pos.le, (div_le_one ht_pos).mpr (by linarith)⟩
  refine ⟨t, γ, hγ, ?_⟩
  rw [hf.powerFun_eq_testPower _ θ₀]
  have hsplit : statThresholdTest T t γ = fun y ↦
      (T ⁻¹' Ioi t).indicator (1 : Y → ℝ) y + γ * (T ⁻¹' {t}).indicator (1 : Y → ℝ) y := by
    ext y; rw [statThresholdTest_apply]
    by_cases h1 : t < T y
    · rw [ite_eq_left h1, indicator_of_mem (h1 : y ∈ T ⁻¹' Ioi t),
        indicator_of_notMem (by simpa using h1.ne'), Pi.one_apply, mul_zero, add_zero]
    · rw [ite_eq_right h1, indicator_of_notMem (h1 : y ∉ T ⁻¹' Ioi t), zero_add]
      by_cases h2 : T y = t
      · rw [ite_eq_left h2, indicator_of_mem (h2 : y ∈ T ⁻¹' {t}), Pi.one_apply, mul_one]
      · rw [ite_eq_right h2, indicator_of_notMem (h2 : y ∉ T ⁻¹' {t}), mul_zero]
  have hm_gt : MeasurableSet (T ⁻¹' Ioi t) := hT measurableSet_Ioi
  have hm_eq : MeasurableSet (T ⁻¹' {t}) := hT (measurableSet_singleton t)
  have hi1 : Integrable ((T ⁻¹' Ioi t).indicator (1 : Y → ℝ)) P₀ :=
    (integrable_indicator_iff hm_gt).2 integrableOn_const
  have hi2 : Integrable (fun x ↦ γ * (T ⁻¹' {t}).indicator (1 : Y → ℝ) x) P₀ :=
    ((integrable_indicator_iff hm_eq).2 integrableOn_const).const_mul γ
  rw [testPower_def, hsplit]
  dsimp only
  rw [integral_add hi1 hi2, integral_const_mul, integral_indicator_one hm_gt,
    integral_indicator_one hm_eq, ← map_measureReal_apply hT measurableSet_Ioi,
    ← map_measureReal_apply hT (measurableSet_singleton t)]
  change μT.real (Ioi t) + γ * μT.real {t} = α
  dsimp only [γ]; split_ifs with ht0
  · rw [ht0] at hIci_add; linarith
  · rw [div_mul_cancel₀ _ ht0]; ring

/-- **Karlin–Rubin One-Sided UMP Existence**: under `HasMonotoneLikelihoodRatio μ T f`, for
every `θ₀ : Θ` and `α ∈ (0, 1)`, there exists a quantile-calibrated threshold test
`statThresholdTest T t γ` of exact level `α` that is uniformly most powerful for
`{θ | θ ≤ θ₀}` vs `{θ | θ₀ ≤ θ}` and for `{θ₀}` vs `{θ | θ₀ ≤ θ}`. -/
theorem simpleNull_mlr_exists_isUMPTest {Θ Y : Type*} [Preorder Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y}
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {T : Y → ℝ} (hT : Measurable T)
    (hmlr : HasMonotoneLikelihoodRatio μ T f) (θ₀ : Θ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ t γ : ℝ, γ ∈ Icc (0 : ℝ) 1 ∧
      IsUMPTest (obsMeasure μ f) {θ | θ ≤ θ₀} {θ | θ₀ ≤ θ} α (statThresholdTest T t γ) ∧
      IsUMPTest (obsMeasure μ f) {θ₀} {θ | θ₀ ≤ θ} α (statThresholdTest T t γ) ∧
      powerFun μ f (statThresholdTest T t γ) θ₀ = α := by
  obtain ⟨t, γ, hγ, hpow⟩ := exists_quantile_statThresholdTest hf hT θ₀ hα
  have : ∀ θ, IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x)) := fun θ ↦ by
    simpa only [obsMeasure_apply] using hf.isProbabilityMeasure_obsMeasure θ
  have hump_le := isUMPTest_statThresholdTest_withDensity hT hf.measurable hf.nonneg hf.integrable
    hmlr θ₀ t hγ
  have hobs : (fun θ ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f θ x)) = obsMeasure μ f :=
    funext fun θ ↦ (obsMeasure_apply μ f θ).symm
  have hpow_tp : testPower (statThresholdTest T t γ) (obsMeasure μ f θ₀) = α := by
    rwa [← hf.powerFun_eq_testPower]
  have hpow_wd : testPower (statThresholdTest T t γ)
      (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₀ x)) = α := by
    rw [← obsMeasure_apply μ f θ₀]; exact hpow_tp
  have hump_full : IsUMPTest (obsMeasure μ f) {θ | θ ≤ θ₀} {θ | θ₀ ≤ θ} α
      (statThresholdTest T t γ) := by rwa [hobs, hpow_wd] at hump_le
  have hump_sing : IsUMPTest (obsMeasure μ f) {θ₀} {θ | θ₀ ≤ θ} α (statThresholdTest T t γ) := by
    rw [isUMPTest_iff]
    refine ⟨(isUMPTest_iff.mp hump_full).1, fun θ hθ ↦ ?_, fun φ hφ hsize θ₁ hθ₁ ↦ ?_⟩
    · rw [mem_singleton_iff.mp hθ]; exact hpow_tp.le
    · obtain ⟨g, hg_mono, hg_nn, hg_ae⟩ := (hasMonotoneLikelihoodRatio_iff.mp hmlr) hθ₁
      have hex := statThresholdTest_excess_power_le hT (hf.nonneg θ₀) (hf.integrable θ₀)
        (hf.integrable θ₁)
        (fun ψ _ ↦ (hf.powerFun_eq_testPower ψ θ₀).symm.trans (powerFun_apply μ f ψ θ₀))
        (fun ψ _ ↦ (hf.powerFun_eq_testPower ψ θ₁).symm.trans (powerFun_apply μ f ψ θ₁))
        hg_mono hg_ae t hγ hφ
      have h0 : testPower φ (obsMeasure μ f θ₀) ≤
          testPower (statThresholdTest T t γ) (obsMeasure μ f θ₀) :=
        (hsize θ₀ rfl).trans_eq hpow_tp.symm
      linarith [mul_nonneg (hg_nn t) (sub_nonneg.mpr h0)]
  exact ⟨t, γ, hγ, hump_full, hump_sing, hpow⟩

private lemma isOptimalSimpleNull_of_isUMPTest_singleton {Θ Y : Type*} [Preorder Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {θ₀ : Θ} {Θ₁ : Set Θ}
    (hΘ₁ : Θ₁ ⊆ {θ | θ₀ ≤ θ}) (Λ₁ : Measure Θ₁) [IsFiniteMeasure Λ₁]
    {α : ℝ} {δStar : Y → ℝ} (hpow : powerFun μ f δStar θ₀ = α)
    (hump : IsUMPTest (obsMeasure μ f) {θ₀} {θ | θ₀ ≤ θ} α δStar) :
    IsOptimalSimpleNull μ f θ₀ Θ₁ id Λ₁ α δStar := by
  have hump' := isUMPTest_iff.mp hump
  have hint : ∀ {δ}, IsRandomizedTest δ → Integrable (fun θ : Θ₁ ↦ id (powerFun μ f δ θ)) Λ₁ :=
    fun hδ ↦ Integrable.of_mem_Icc 0 1
      ((hf.measurable_powerFun hδ.measurable).comp measurable_subtype_coe).aemeasurable
      (Filter.Eventually.of_forall fun θ ↦ hf.powerFun_mem_Icc hδ θ.1)
  rw [isOptimalSimpleNull_iff]
  refine ⟨hump'.1, hpow.le, fun δ hδ hδle ↦ integral_mono (hint hδ) (hint hump'.1) fun θ ↦ ?_⟩
  rw [hf.powerFun_eq_testPower, hf.powerFun_eq_testPower]
  exact hump'.2.2 δ hδ (fun θ' hθ' ↦ by
    rw [mem_singleton_iff.mp hθ', ← hf.powerFun_eq_testPower]; exact hδle) θ.1 (hΘ₁ θ.2)

/-- Section IV-D one-sided MLR reduction (`g = id`): when `∀ θ ∈ Θ₁, (θ₀ : ℝ) < (θ : ℝ)` and
`HasMonotoneLikelihoodRatio μ T f`, a single statistic threshold rule `statThresholdTest T κ γ` is
optimal for every finite weighting measure `Λ₁` on `Θ₁`. -/
theorem simpleNull_linear_mlr_threshold {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {Θ : Set ℝ} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    {T : Y → ℝ} (hT : Measurable T) (hmlr : HasMonotoneLikelihoodRatio μ T f)
    (θ₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁) [IsFiniteMeasure Λ₁]
    (hΘ₁ : ∀ θ ∈ Θ₁, (θ₀ : ℝ) < (θ : ℝ)) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ κ γ : ℝ, γ ∈ Icc (0 : ℝ) 1 ∧
      IsUMPTest (obsMeasure μ f) {θ₀} {θ | θ₀ ≤ θ} α (statThresholdTest T κ γ) ∧
      IsOptimalSimpleNull μ f θ₀ Θ₁ id Λ₁ α (statThresholdTest T κ γ) ∧
      powerFun μ f (statThresholdTest T κ γ) θ₀ = α := by
  obtain ⟨κ, γ, hγ, _, hump_sing, hpow⟩ := simpleNull_mlr_exists_isUMPTest hf hT hmlr θ₀ hα
  exact ⟨κ, γ, hγ, hump_sing, isOptimalSimpleNull_of_isUMPTest_singleton hf
    (fun θ hθ ↦ Subtype.coe_le_coe.mp (hΘ₁ θ hθ).le) Λ₁ hpow hump_sing, hpow⟩

/-- Deterministic one-sided MLR UMP theorem under atomlessness of `T`: the indicator rule
`statThresholdTest T κ 1` (`1{T ≥ κ}`) is uniformly most powerful of exact size `α` and solves
every linear simple-null problem on `Θ₁ ⊆ {θ | θ₀ ≤ θ}`. -/
theorem simpleNull_linear_mlr_det_ump_of_atomless {Θ Y : Type*} [Preorder Θ]
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {T : Y → ℝ} (hT : Measurable T)
    (hT_atomless : ∀ c : ℝ, μ {y | T y = c} = 0)
    (hmlr : HasMonotoneLikelihoodRatio μ T f) (θ₀ : Θ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ κ : ℝ,
      IsUMPTest (obsMeasure μ f) {θ | θ ≤ θ₀} {θ | θ₀ ≤ θ} α (statThresholdTest T κ 1) ∧
      IsUMPTest (obsMeasure μ f) {θ₀} {θ | θ₀ ≤ θ} α (statThresholdTest T κ 1) ∧
      powerFun μ f (statThresholdTest T κ 1) θ₀ = α ∧
      ∀ (Θ₁ : Set Θ) (_ : Θ₁ ⊆ {θ | θ₀ ≤ θ}) (Λ₁ : Measure Θ₁) [IsFiniteMeasure Λ₁],
        IsOptimalSimpleNull μ f θ₀ Θ₁ id Λ₁ α (statThresholdTest T κ 1) := by
  obtain ⟨κ, γ, _, hump_full, hump_sing, hpow⟩ := simpleNull_mlr_exists_isUMPTest hf hT hmlr θ₀ hα
  have hdet_test := isRandomizedTest_statThresholdTest hT κ ⟨zero_le_one, le_rfl⟩
  have hae : statThresholdTest T κ 1 =ᵐ[μ] statThresholdTest T κ γ := by
    filter_upwards [ae_iff.mpr (by simpa using hT_atomless κ : μ {y | ¬T y ≠ κ} = 0)] with y hy
    rw [statThresholdTest_apply, statThresholdTest_apply]
    by_cases hgt : κ < T y
    · rw [ite_eq_left hgt, ite_eq_left hgt]
    · rw [ite_eq_right hgt, ite_eq_right hgt, ite_eq_right hy, ite_eq_right hy]
  have hpow_eq := powerFun_congr_ae (f := f) hae
  have htp_eq : ∀ θ : Θ, testPower (statThresholdTest T κ 1) (obsMeasure μ f θ) =
      testPower (statThresholdTest T κ γ) (obsMeasure μ f θ) := fun θ ↦ by
    rw [← hf.powerFun_eq_testPower, ← hf.powerFun_eq_testPower, hpow_eq]
  have hump_full' : IsUMPTest (obsMeasure μ f) {θ | θ ≤ θ₀} {θ | θ₀ ≤ θ} α
      (statThresholdTest T κ 1) := by
    rw [isUMPTest_iff] at hump_full ⊢
    exact ⟨hdet_test, fun θ hθ ↦ by rw [htp_eq θ]; exact hump_full.2.1 θ hθ,
      fun φ hφ hφle θ₁ hθ₁ ↦ by rw [htp_eq θ₁]; exact hump_full.2.2 φ hφ hφle θ₁ hθ₁⟩
  have hump_sing' : IsUMPTest (obsMeasure μ f) {θ₀} {θ | θ₀ ≤ θ} α
      (statThresholdTest T κ 1) := by
    rw [isUMPTest_iff] at hump_sing ⊢
    exact ⟨hdet_test, fun θ hθ ↦ by rw [htp_eq θ]; exact hump_sing.2.1 θ hθ,
      fun φ hφ hφle θ₁ hθ₁ ↦ by rw [htp_eq θ₁]; exact hump_sing.2.2 φ hφ hφle θ₁ hθ₁⟩
  have hpow' : powerFun μ f (statThresholdTest T κ 1) θ₀ = α := by rw [hpow_eq, hpow]
  exact ⟨κ, hump_full', hump_sing', hpow', fun Θ₁ hΘ₁ Λ₁ _ ↦
    isOptimalSimpleNull_of_isUMPTest_singleton hf hΘ₁ Λ₁ hpow' hump_sing'⟩

/-- Section IV-D deterministic UMP reduction (`arXiv_SongDulekGezici.tex:625-632`): when
`Θ₁` is nonempty with `∀ θ ∈ Θ₁, (θ₀ : ℝ) < (θ : ℝ)` and every mixture likelihood boundary
`{y | ∫_{Θ₁} f_θ(y) dν(θ) = c f_{θ₀}(y)}` (`c ≥ 0`) has `μ`-measure zero, `T` is atomless under
`μ` and there exists a deterministic UMP test `statThresholdTest T κ 1` (`1{T ≥ κ}`) of exact
size `α`. -/
theorem simpleNull_linear_mlr_det_ump {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {Θ : Set ℝ} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    {T : Y → ℝ} (hT : Measurable T) (hmlr : HasMonotoneLikelihoodRatio μ T f)
    (θ₀ : Θ) {Θ₁ : Set Θ} (hΘ₁_ne : Θ₁.Nonempty) (hΘ₁ : ∀ θ ∈ Θ₁, (θ₀ : ℝ) < (θ : ℝ))
    (hzero : ∀ (ν : Measure Θ₁) [IsProbabilityMeasure ν] (c : ℝ), 0 ≤ c →
      μ {y | ∫ θ : Θ₁, f θ y ∂ν = c * f θ₀ y} = 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ κ : ℝ,
      IsUMPTest (obsMeasure μ f) {θ₀} {θ | θ₀ ≤ θ} α (statThresholdTest T κ 1) ∧
      powerFun μ f (statThresholdTest T κ 1) θ₀ = α ∧
      ∀ (Λ₁ : Measure Θ₁) [IsFiniteMeasure Λ₁],
        IsOptimalSimpleNull μ f θ₀ Θ₁ id Λ₁ α (statThresholdTest T κ 1) := by
  have hT_atomless : ∀ c : ℝ, μ {y | T y = c} = 0 := fun c ↦ by
    obtain ⟨θ₁, hθ₁⟩ := hΘ₁_ne
    obtain ⟨g, _, hg_nn, hg_ae⟩ :=
      (hasMonotoneLikelihoodRatio_iff.mp hmlr) (Subtype.coe_le_coe.mp (hΘ₁ θ₁ hθ₁).le)
    let ν : Measure Θ₁ := Measure.dirac ⟨θ₁, hθ₁⟩
    have hν_null := hzero ν (g c) (hg_nn c)
    have hsub : {y | T y = c} ⊆
        {y | ∫ θ : Θ₁, f θ y ∂ν = g c * f θ₀ y} ∪ {y | f θ₁ y ≠ g (T y) * f θ₀ y} := by
      intro y hy
      by_cases hae : f θ₁ y = g (T y) * f θ₀ y
      · left; rw [mem_ofPred_eq, integral_dirac]; rwa [← (hy : T y = c)]
      · exact Or.inr hae
    exact measure_mono_null hsub (measure_union_null hν_null (ae_iff.mp hg_ae))
  obtain ⟨κ, _, hump_sing, hpow, hopt⟩ :=
    simpleNull_linear_mlr_det_ump_of_atomless hf hT hT_atomless hmlr θ₀ hα
  exact ⟨κ, hump_sing, hpow,
    fun Λ₁ _ ↦ hopt Θ₁ (fun θ hθ ↦ Subtype.coe_le_coe.mp (hΘ₁ θ hθ).le) Λ₁⟩

end Papers.arxiv_2505_17851
