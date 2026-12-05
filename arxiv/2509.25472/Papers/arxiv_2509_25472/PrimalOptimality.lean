module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25472.FeedbackRepresentation

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Primal Optimality, Uniqueness, and Risk-Aversion Scaling

This module completes the primal verification and uniqueness proof of Theorem 1.1
(`\label{thm1.1}`, `\eqref{problem}`, `\eqref{port}`, `\eqref{value}`) in
`arxiv.tex` under standard Lean axioms, without invoking external
convex-duality oracles.

For any $\mathcal{F}_t$-optional admissible strategy $\phi \in \mathcal{A}$ with
$\exp(-V_T^{\Phi_0,\phi}) \in L^1(P)$, the scalar Fenchel–Young inequality bounds
$(-V_T^{\Phi_0,\phi})^+ \in L^1(\hat{\mathbb{Q}})$ and yields joint product square-integrability
$\phi \in L^2((0, T] \times \Omega, \mathrm{d}t \otimes \hat{\mathbb{Q}})$ as well as
$V_T^{\Phi_0,\phi} \in L^1(\hat{\mathbb{Q}})$. Combining Fubini's theorem with the conditional
expectation representation $\hat{\phi}_t = \delta\,\mathbb{E}_{\hat{\mathbb{Q}}}[B_T - B_t \mid
\mathcal{F}_t]$ (`optimalFeedbackStrategy_ae_eq_condExp_optimalDualMeasure`) gives the exact
quadratic gap identity
$$\mathbb{E}_{\hat{\mathbb{Q}}}\bigl[V_T^{\Phi_0,\phi} - V_T^{\Phi_0,\hat{\phi}}\bigr]
  = -\frac{1}{2\delta}\int_{(0,T]\times\Omega}(\phi_t - \hat{\phi}_t)^2\,\mathrm{d}t\,
  \mathrm{d}\hat{\mathbb{Q}},$$
and Jensen's inequality under $\hat{\mathbb{Q}}$ establishes both primal optimality and
$((\mathrm{d}t\text{ on }(0,T]) \otimes P)$-a.e. uniqueness. An unconditional `ENNReal` lower
bound with no integrability hypothesis on $\phi$, continuous-pathwise uniqueness on $[0, T]$,
general risk-aversion scaling $\alpha > 0$, and zero-initial-holding Theorem 1.1 evaluation are
also proved.

## Main declarations

* `Papers.«arxiv-2509.25472».measurable_portfolioWealth_of_isAdmissibleStrategy`,
  `Papers.«arxiv-2509.25472».measurable_intervalPortfolioWealth_of_isAdmissibleStrategy`:
  measurability of mark-to-market terminal and interval portfolio wealth for every admissible
  optional strategy $\phi \in \mathcal{A}$.
* `Papers.«arxiv-2509.25472».integral_portfolioWealth_sub_optimal_eq`,
  `Papers.«arxiv-2509.25472».integral_exp_neg_portfolioWealth_sub_optimal`: exact
  $\hat{\mathbb{Q}}$ expectation-difference identity and change-of-measure factorization.
* `Papers.«arxiv-2509.25472».ofReal_exp_neg_optimalCertaintyEquivalent_le_lintegral`,
  `Papers.«arxiv-2509.25472».expectedExpUtility_le_optimalFeedbackStrategy`,
  `Papers.«arxiv-2509.25472».eq_optimalFeedbackStrategy_ae_of_expectedExpUtility_eq`:
  unconditional `ENNReal` optimality, Bochner expected-utility optimality, and a.e. uniqueness.
* `Papers.«arxiv-2509.25472».optimalAlphaFeedbackStrategy`,
  `Papers.«arxiv-2509.25472».expectedExpUtility_alpha_le_optimal`,
  `Papers.«arxiv-2509.25472».expectedExpUtility_zero_le_optimalFeedbackStrategy`: general
  $\alpha > 0$ and Theorem 1.1 ($\Phi_0 = 0$) optimality and uniqueness.

## Source correspondence

* Section 1, Theorem 1.1 (`\label{thm1.1}`), `\eqref{problem}`, `\eqref{port}`, `\eqref{value}`,
  and risk-aversion reduction (lines 112–150) of `arxiv.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Measurability of Portfolio Wealth for Admissible Optional Strategies -/

section Measurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma stronglyMeasurable_uncurry_of_isStronglyOptional {ℱ : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyOptional ℱ φ) :
    StronglyMeasurable (Function.uncurry φ) :=
  ((ℱ.stronglyMeasurable_progressive_iff).mpr hφ.isStronglyProgressive_nnreal).mono
    ℱ.progressive_le_prod

private lemma stronglyMeasurable_uncurry_ouStockPrice {ℱ : Filtration ℝ≥0 mΩ}
    (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} (hW_adp : StronglyAdapted ℱ W)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    StronglyMeasurable (Function.uncurry (ouStockPrice μ S₀ W)) :=
  ((ℱ.stronglyMeasurable_progressive_iff).mpr
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc)
      fun ω ↦ continuous_ouStockPrice μ S₀ (hWc ω))).mono ℱ.progressive_le_prod

private lemma stronglyMeasurable_uncurry_ouCenteredPrice {ℱ : Filtration ℝ≥0 mΩ}
    (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} (hW_adp : StronglyAdapted ℱ W)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    StronglyMeasurable (Function.uncurry (ouCenteredPrice μ S₀ W)) :=
  (stronglyMeasurable_uncurry_ouStockPrice μ S₀ hW_adp hWc).sub stronglyMeasurable_const

private lemma isFiniteMeasure_nnvolume_Ioc (a b : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩

/-- Ambient measurability of `sharePosition Φ₀ φ t₀` for any strongly optional strategy `φ`. -/
theorem measurable_sharePosition_of_isStronglyOptional {ℱ : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyOptional ℱ φ) (Φ₀ : ℝ) (t₀ : ℝ≥0) :
    Measurable (sharePosition Φ₀ φ t₀) := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t₀)) := isFiniteMeasure_nnvolume_Ioc 0 t₀
  have hint_sm : StronglyMeasurable fun ω ↦ ∫ s in Ioc 0 t₀, φ s ω ∂nnvolume :=
    (stronglyMeasurable_uncurry_of_isStronglyOptional hφ).integral_prod_left
  have heq : sharePosition Φ₀ φ t₀ =
      (fun _ ↦ Φ₀) + fun ω ↦ ∫ s in Ioc 0 t₀, φ s ω ∂nnvolume := by
    ext ω; simp only [Pi.add_apply, sharePosition_apply]
  exact (heq ▸ (stronglyMeasurable_const.add hint_sm)).measurable

/-- Ambient measurability of `intervalPortfolioWealth δ (Φ_t₀ ω) (ouStockPrice μ S₀ W) φ t₀ T ω`
for any measurable initial holding `Φ_t₀` and strongly optional strategy `φ`. -/
theorem measurable_intervalPortfolioWealth_of_isStronglyOptional {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (δ : ℝ) (μ S₀ : ℝ)
    {Φ_t₀ : Ω → ℝ} (hΦ_meas : Measurable Φ_t₀) {φ : ℝ≥0 → Ω → ℝ}
    (hφ : IsStronglyOptional ℱ φ) (t₀ T : ℝ≥0) :
    Measurable fun ω ↦
      intervalPortfolioWealth δ (Φ_t₀ ω) (ouStockPrice μ S₀ W) φ t₀ T ω := by
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hS_adp := stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc
  have hS_sm := stronglyMeasurable_uncurry_ouStockPrice μ S₀ hW_adp hWc
  have hφ_sm := stronglyMeasurable_uncurry_of_isStronglyOptional hφ
  have : IsFiniteMeasure (nnvolume.restrict (Ioc t₀ T)) := isFiniteMeasure_nnvolume_Ioc t₀ T
  have hint_cross : StronglyMeasurable fun ω ↦ ∫ t in Ioc t₀ T,
      φ t ω * (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W t ω) ∂nnvolume :=
    (hφ_sm.mul ((((hS_adp T).mono (ℱ.le T)).comp_measurable measurable_snd).sub
      hS_sm)).integral_prod_left
  have hint_sq : StronglyMeasurable fun ω ↦ ∫ t in Ioc t₀ T, (φ t ω) ^ 2 ∂nnvolume :=
    (hφ_sm.pow 2).integral_prod_left
  have hbuy_sm : StronglyMeasurable
      fun ω ↦ Φ_t₀ ω * (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W t₀ ω) :=
    hΦ_meas.stronglyMeasurable.mul
      (((hS_adp T).mono (ℱ.le T)).sub ((hS_adp t₀).mono (ℱ.le t₀)))
  have heq : (fun ω ↦ intervalPortfolioWealth δ (Φ_t₀ ω) (ouStockPrice μ S₀ W) φ t₀ T ω) =
      ((fun ω ↦ Φ_t₀ ω * (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W t₀ ω)) +
        fun ω ↦ ∫ t in Ioc t₀ T,
          φ t ω * (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W t ω) ∂nnvolume) -
        fun ω ↦ (1 / (2 * δ)) * ∫ t in Ioc t₀ T, (φ t ω) ^ 2 ∂nnvolume := by
    ext ω; simp only [Pi.sub_apply, Pi.add_apply, intervalPortfolioWealth_apply]
  exact (heq ▸ ((hbuy_sm.add hint_cross).sub (hint_sq.const_mul (1 / (2 * δ))))).measurable

/-- Ambient measurability of `portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T` for any
admissible strategy `φ ∈ 𝒜`. -/
theorem measurable_portfolioWealth_of_isAdmissibleStrategy {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (δ Φ₀ μ S₀ : ℝ) {T : ℝ≥0}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) :
    Measurable fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω :=
  measurable_intervalPortfolioWealth_of_isStronglyOptional hW hWc δ μ S₀ measurable_const hφ.1 0 T

/-- Ambient measurability of `intervalPortfolioWealth δ (sharePosition Φ₀ φ t₀ ω) S φ t₀ T ω`
for any admissible strategy `φ ∈ 𝒜`. -/
theorem measurable_intervalPortfolioWealth_of_isAdmissibleStrategy {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (δ Φ₀ μ S₀ : ℝ) {T : ℝ≥0}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) (t₀ : ℝ≥0) :
    Measurable fun ω ↦
      intervalPortfolioWealth δ (sharePosition Φ₀ φ t₀ ω) (ouStockPrice μ S₀ W) φ t₀ T ω :=
  measurable_intervalPortfolioWealth_of_isStronglyOptional hW hWc δ μ S₀
    (measurable_sharePosition_of_isStronglyOptional hφ.1 Φ₀ t₀) hφ.1 t₀ T

end Measurability

/-! ### 2. Fenchel–Young Bound, Product $L^2$ Integrability, and Jensen under $\hat{\mathbb{Q}}$
-/

section DualityAndJensen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma scalar_young_ineq (a : ℝ) {y : ℝ} (hy : 0 < y) :
    a * y ≤ Real.exp a + y * (Real.log y - 1) := by
  have h1 : a - Real.log y + 1 ≤ Real.exp (a - Real.log y) := Real.add_one_le_exp (a - Real.log y)
  have h2 := mul_le_mul_of_nonneg_left h1 hy.le
  rw [Real.exp_sub, Real.exp_log hy, mul_div_cancel₀ _ hy.ne'] at h2
  linarith

private lemma ae_ae_eq_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f g : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (hae : Function.uncurry f =ᵐ[μ.prod ν] Function.uncurry g) :
    ∀ᵐ y ∂ν, (fun x ↦ f x y) =ᵐ[μ] (fun x ↦ g x y) := by
  let s : Set (α × β) := {p | Function.uncurry f p ≠ Function.uncurry g p}
  have hs_meas : MeasurableSet s := (measurableSet_eq_fun hf hg).compl
  let f0 : α → β → ℝ≥0∞ := fun x y ↦ s.indicator (fun _ ↦ 1) (x, y)
  have hf0 : Measurable (Function.uncurry f0) := measurable_const.indicator hs_meas
  have hlin_zero : ∫⁻ y, ∫⁻ x, f0 x y ∂μ ∂ν = 0 := by
    have hprod_eq : (∫⁻ y, ∫⁻ x, f0 x y ∂μ ∂ν) = ∫⁻ p, Function.uncurry f0 p ∂(μ.prod ν) :=
      (lintegral_prod_symm (Function.uncurry f0) hf0.aemeasurable).symm
    rw [hprod_eq, show Function.uncurry f0 = s.indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator hs_meas, lintegral_one, Measure.restrict_apply_univ, ae_iff.mp hae]
  refine ((lintegral_eq_zero_iff (Measurable.lintegral_prod_left hf0)).mp hlin_zero).mono
    fun y hy ↦ ?_
  refine ((lintegral_eq_zero_iff (hf0.comp (measurable_id.prodMk measurable_const))).mp hy).mono
    fun x hx ↦ ?_
  by_contra hne
  have hmem : (x, y) ∈ s := hne
  simp [f0, indicator_of_mem hmem] at hx

private lemma optimalDualMeasure_eq_withDensity {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    let Z := hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T
    optimalDualMeasure δ Φ₀ μ S₀ hW T = P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) ∧
      AEMeasurable Z P ∧ 0 ≤ᵐ[P] Z := by
  have hGh := locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T
  have hZ_meas : Measurable (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T) :=
    ((hW.stronglyAdapted_stochasticExp hGh.isStronglyPredictable T).mono (ℱ.le T)).measurable
  refine ⟨?_, hZ_meas.aemeasurable, .of_forall fun ω ↦ (hW.stochasticExp_pos _ T ω).le⟩
  rw [optimalDualMeasure_def, girsanovMeasure_def]

private lemma stochasticExp_dualDensityDrift_ae_eq_exp {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T =ᵐ[P] fun ω ↦
      Real.exp (optimalCertaintyEquivalent δ Φ₀ μ S₀ T -
        portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) := by
  filter_upwards [exp_neg_portfolioWealth_optimal_ae_eq hW hWc hδ Φ₀ μ S₀ T] with ω hω
  have h1 : Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
      (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) /
      Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T) =
      hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω := by
    rw [hω, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rw [← Real.exp_sub] at h1
  simpa only [sub_neg_eq_add, add_comm, ← sub_eq_add_neg] using h1.symm

private lemma portfolioWealth_eq_ouCenteredPrice (δ Φ₀ μ S₀ : ℝ) (W φ : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) :
    portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω =
      Φ₀ * ouCenteredPrice μ S₀ W T ω +
        (∫ t in Ioc 0 T,
          φ t ω * (ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W t ω) ∂nnvolume) -
        (1 / (2 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume := by
  rw [portfolioWealth_apply]
  have hS0 : ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W 0 ω = ouCenteredPrice μ S₀ W T ω := by
    rw [ouStockPrice_zero, ouCenteredPrice_apply]
  have hcongr : (∫ t in Ioc 0 T, φ t ω *
      (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W t ω) ∂nnvolume) =
      ∫ t in Ioc 0 T, φ t ω *
        (ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W t ω) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [ouCenteredPrice_apply, ouCenteredPrice_apply]; ring
  rw [hS0, hcongr]

private lemma integrable_mul_prod_of_sq {ν : Measure (ℝ≥0 × Ω)} {f g : ℝ≥0 → Ω → ℝ}
    (hf_sm : StronglyMeasurable (Function.uncurry f))
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hf_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (f p.1 p.2) ^ 2) ν)
    (hg_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (g p.1 p.2) ^ 2) ν)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun p : ℝ≥0 × Ω ↦ c * (f p.1 p.2 * g p.1 p.2)) ν := by
  refine ((hf_sq.add hg_sq).const_mul c).mono'
    ((hf_sm.mul hg_sm).const_mul c).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hc <;> simp only [Pi.add_apply]
  · nlinarith [sq_nonneg (f p.1 p.2 + g p.1 p.2)]
  · nlinarith [sq_nonneg (f p.1 p.2 - g p.1 p.2)]

/-- Negative-part integrability `max (-V_T^{Φ₀, φ}) 0 ∈ L¹(Qhat)` for any admissible strategy `φ`
satisfying `exp(-V_T^{Φ₀, φ}) ∈ L¹(P)`. -/
theorem integrable_max_neg_portfolioWealth_zero_optimalDual {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    Integrable (fun ω ↦
        max (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) 0)
      (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  let V : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω
  let Vh : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
    (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω
  let Z : Ω → ℝ := fun ω ↦ hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω
  let C₀ : ℝ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  obtain ⟨hQ_eq, hZ_aem, hZ_nn⟩ := optimalDualMeasure_eq_withDensity hW hWc hδ Φ₀ μ S₀ T
  have hmax_meas : Measurable fun ω ↦ max (-V ω) 0 :=
    (measurable_portfolioWealth_of_isAdmissibleStrategy hW hWc δ Φ₀ μ S₀
      hφ).neg.max measurable_const
  have hlin_int_Q : Integrable (fun ω ↦ C₀ - 1 - Vh ω) Qhat :=
    (integrable_const (C₀ - 1)).sub
      (integrable_portfolioWealth_optimal_optimalDual hW hWc hδ Φ₀ μ S₀ T)
  have hlin_int_P : Integrable (fun ω ↦ Z ω * (C₀ - 1 - Vh ω)) P := by
    dsimp only [Qhat] at hlin_int_Q
    rw [hQ_eq] at hlin_int_Q
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff hZ_aem hZ_nn).mp hlin_int_Q
  have hZ_log_ae : (fun ω ↦ Z ω * (Real.log (Z ω) - 1)) =ᵐ[P]
      fun ω ↦ Z ω * (C₀ - 1 - Vh ω) := by
    filter_upwards [stochasticExp_dualDensityDrift_ae_eq_exp hW hWc hδ Φ₀ μ S₀ T] with ω hω
    have hZ_eq : Z ω = Real.exp (C₀ - Vh ω) := hω
    rw [hZ_eq, Real.log_exp]; ring
  have hbound_int : Integrable (fun ω ↦ (Real.exp (-V ω) + 1) + Z ω * (Real.log (Z ω) - 1)) P :=
    (hint.add (integrable_const 1)).add (hlin_int_P.congr hZ_log_ae.symm)
  have hprod_int : Integrable (fun ω ↦ Z ω * max (-V ω) 0) P := by
    refine hbound_int.mono' (hZ_aem.mul hmax_meas.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hZ_pos : 0 < Z ω := hW.stochasticExp_pos _ T ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hZ_pos.le (le_max_right _ _)), mul_comm (Z ω)]
    have hy := scalar_young_ineq (max (-V ω) 0) hZ_pos
    have hexp_le : Real.exp (max (-V ω) 0) ≤ Real.exp (-V ω) + 1 := by
      rcases le_total (-V ω) 0 with h | h
      · rw [max_eq_right h, Real.exp_zero]; linarith [Real.exp_pos (-V ω)]
      · rw [max_eq_left h]; linarith
    linarith
  rw [hQ_eq]
  exact (TauCeti.Probability.integrable_withDensity_ofReal_iff hZ_aem hZ_nn).mpr
    (by simpa only [smul_eq_mul] using hprod_int)

/-- `Qhat`-integrability of the pathwise squared-turnover integral
`ω ↦ ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume` whenever `exp (-V_T^{Φ₀, φ}) ∈ L¹(P)`. -/
theorem integrable_sq_integral_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    Integrable (fun ω ↦ ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume)
      (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQ_ac : Qhat ≪ P := optimalDualMeasure_absolutelyContinuous hW δ Φ₀ μ S₀ T
  let B := ouCenteredPrice μ S₀ W
  let V : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω
  have hφ_sm := stronglyMeasurable_uncurry_of_isStronglyOptional hφ.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) := isFiniteMeasure_nnvolume_Ioc 0 T
  have hdom_int : Integrable (fun ω ↦ (4 * δ) *
      (max (-V ω) 0 + Φ₀ ^ 2 / 2 + (1 / 2 + 4 * δ * (T : ℝ)) * pathSupSq B T ω)) Qhat :=
    (((integrable_max_neg_portfolioWealth_zero_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint).add
      (integrable_const _)).add
      ((integrable_pathSupSq_optimalDual hW hWc hδ Φ₀ μ S₀ T).const_mul _)).const_mul (4 * δ)
  refine hdom_int.mono' ((hφ_sm.pow 2).integral_prod_left.aestronglyMeasurable) ?_
  filter_upwards [hQ_ac hφ.2] with ω hφ_sq
  rw [Real.norm_eq_abs,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
  have hBc := continuous_ouCenteredPrice μ S₀ (hWc ω)
  let M : ℝ := pathSupSq B T ω
  have hφ_meas : AEStronglyMeasurable (fun t : ℝ≥0 ↦ φ t ω) (nnvolume.restrict (Ioc 0 T)) :=
    (hφ_sm.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hcross_int : IntegrableOn (fun t ↦ φ t ω * (B T ω - B t ω)) (Ioc 0 T) nnvolume := by
    have hcont : Continuous fun t : ℝ≥0 ↦ B T ω - B t ω := continuous_const.sub hBc
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn
    have hφ_on : IntegrableOn (fun t ↦ φ t ω) (Ioc 0 T) nnvolume :=
      ((memLp_two_iff_integrable_sq hφ_meas).mpr hφ_sq).integrable one_le_two
    refine (hφ_on.norm.const_mul (max C 0)).mono'
      (hφ_meas.mul hcont.measurable.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hCt : |B T ω - B t ω| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC t ⟨bot_le, ht.2⟩
    have ht_bd : |B T ω - B t ω| ≤ max C 0 := hCt.trans (le_max_left C 0)
    nlinarith [abs_nonneg (φ t ω)]
  have hrhs_int : IntegrableOn
      (fun t ↦ (1 / (4 * δ)) * (φ t ω) ^ 2 + 4 * δ * M) (Ioc 0 T) nnvolume :=
    (hφ_sq.const_mul _).add (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
  have hcross_le : (∫ t in Ioc 0 T, φ t ω * (B T ω - B t ω) ∂nnvolume) ≤
      (1 / (4 * δ)) * (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) + 4 * δ * (T : ℝ) * M := by
    have hpt : ∀ t ∈ Ioc 0 T, φ t ω * (B T ω - B t ω) ≤
        (1 / (4 * δ)) * (φ t ω) ^ 2 + 4 * δ * M := fun t ht ↦ by
      have hB_sq : (B T ω - B t ω) ^ 2 ≤ 4 * M := by
        have h1 : (B T ω) ^ 2 ≤ M := sq_le_pathSupSq (le_refl T) hBc
        have h2 : (B t ω) ^ 2 ≤ M := sq_le_pathSupSq ht.2 hBc
        nlinarith [sq_nonneg (B T ω + B t ω)]
      have hmul : 4 * δ * (φ t ω * (B T ω - B t ω)) ≤
          (φ t ω) ^ 2 + 4 * δ ^ 2 * (B T ω - B t ω) ^ 2 := by
        nlinarith [sq_nonneg (φ t ω - 2 * δ * (B T ω - B t ω))]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 4 * δ)
      have hlhs : 4 * δ * (φ t ω * (B T ω - B t ω)) / (4 * δ) =
          φ t ω * (B T ω - B t ω) := by field_simp [hδ.ne']
      have hrhs : ((φ t ω) ^ 2 + 4 * δ ^ 2 * (B T ω - B t ω) ^ 2) / (4 * δ) =
          (1 / (4 * δ)) * (φ t ω) ^ 2 + δ * (B T ω - B t ω) ^ 2 := by field_simp [hδ.ne']
      rw [hlhs, hrhs] at hdiv
      linarith [mul_le_mul_of_nonneg_left hB_sq hδ.le]
    have hmono := setIntegral_mono_on hcross_int hrhs_int measurableSet_Ioc hpt
    have hadd : (∫ t in Ioc 0 T, ((1 / (4 * δ)) * (φ t ω) ^ 2 + 4 * δ * M) ∂nnvolume) =
        (1 / (4 * δ)) * (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) + 4 * δ * (T : ℝ) * M := by
      rw [integral_add (hφ_sq.const_mul _) (integrableOn_const
          (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)),
        integral_const_mul, setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, smul_eq_mul]; ring
    linarith
  have hbuy_le : Φ₀ * B T ω ≤ Φ₀ ^ 2 / 2 + M / 2 := by
    nlinarith [sq_le_pathSupSq (le_refl T) hBc, sq_nonneg (Φ₀ - B T ω)]
  have hV_eq := portfolioWealth_eq_ouCenteredPrice δ Φ₀ μ S₀ W φ T ω
  have hdiff_coeff : (1 / (2 * δ)) - (1 / (4 * δ)) = 1 / (4 * δ) := by
    field_simp [hδ.ne']; ring
  have hnegV : (1 / (4 * δ)) * (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) ≤
      max (-V ω) 0 + Φ₀ ^ 2 / 2 + (1 / 2 + 4 * δ * (T : ℝ)) * M := by
    have h1 : -V ω ≤ max (-V ω) 0 := le_max_left _ _
    have h2 : (1 / (4 * δ)) * (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) =
        (1 / (2 * δ)) * (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) -
          (1 / (4 * δ)) * (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) := by
      rw [← sub_mul, hdiff_coeff]
    dsimp only [V, B] at h1 hV_eq ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_left hnegV (by positivity : 0 ≤ 4 * δ)
  have hcancel : (4 * δ) * ((1 / (4 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) =
      ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume := by field_simp [hδ.ne']
  linarith

/-- Product $L^2((0, T] \times \Omega, \mathrm{d}t \otimes \hat{\mathbb{Q}})$ integrability of `φ`
whenever `exp (-V_T^{Φ₀, φ}) ∈ L¹(P)`. -/
theorem integrable_sq_prod_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    Integrable (fun p : ℝ≥0 × Ω ↦ (φ p.1 p.2) ^ 2)
      ((nnvolume.restrict (Ioc 0 T)).prod (optimalDualMeasure δ Φ₀ μ S₀ hW T)) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQ_ac : Qhat ≪ P := optimalDualMeasure_absolutelyContinuous hW δ Φ₀ μ S₀ T
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) := isFiniteMeasure_nnvolume_Ioc 0 T
  have hsq_aem : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (φ p.1 p.2) ^ 2)
      ((nnvolume.restrict (Ioc 0 T)).prod Qhat) :=
    ((stronglyMeasurable_uncurry_of_isStronglyOptional hφ.1).pow 2).aestronglyMeasurable
  rw [integrable_prod_iff' hsq_aem]
  refine ⟨hQ_ac hφ.2, (integrable_sq_integral_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint).congr
    (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun t ↦ ?_))⟩
  dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

private lemma integrable_cross_prod_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    Integrable (fun p : ℝ≥0 × Ω ↦
        φ p.1 p.2 * (ouCenteredPrice μ S₀ W T p.2 - ouCenteredPrice μ S₀ W p.1 p.2))
      ((nnvolume.restrict (Ioc 0 T)).prod (optimalDualMeasure δ Φ₀ μ S₀ hW T)) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let μT := nnvolume.restrict (Ioc 0 T)
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have : IsFiniteMeasure μT := isFiniteMeasure_nnvolume_Ioc 0 T
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hcross_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
      φ p.1 p.2 * (ouCenteredPrice μ S₀ W T p.2 - ouCenteredPrice μ S₀ W p.1 p.2)) :=
    (stronglyMeasurable_uncurry_of_isStronglyOptional hφ.1).mul
      ((((stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc T).mono
        (ℱ.le T)).comp_measurable measurable_snd).sub
        (stronglyMeasurable_uncurry_ouCenteredPrice μ S₀ hW_adp hWc))
  have hsq_prod := integrable_sq_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint
  have hsup_prod : Integrable
      (fun p : ℝ≥0 × Ω ↦ pathSupSq (ouCenteredPrice μ S₀ W) T p.2) (μT.prod Qhat) :=
    (integrable_pathSupSq_optimalDual hW hWc hδ Φ₀ μ S₀ T).comp_snd μT
  have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂(μT.prod Qhat), p.1 ≤ T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ h.2)
  refine (hsq_prod.add (hsup_prod.const_mul 4)).mono' hcross_sm.aestronglyMeasurable
    (hae_le.mono fun p hp ↦ ?_)
  have hBc := continuous_ouCenteredPrice μ S₀ (hWc p.2)
  have hdiff : (ouCenteredPrice μ S₀ W T p.2 - ouCenteredPrice μ S₀ W p.1 p.2) ^ 2 ≤
      4 * pathSupSq (ouCenteredPrice μ S₀ W) T p.2 := by
    have h1 : (ouCenteredPrice μ S₀ W T p.2) ^ 2 ≤ pathSupSq (ouCenteredPrice μ S₀ W) T p.2 :=
      sq_le_pathSupSq (le_refl T) hBc
    have h2 : (ouCenteredPrice μ S₀ W p.1 p.2) ^ 2 ≤ pathSupSq (ouCenteredPrice μ S₀ W) T p.2 :=
      sq_le_pathSupSq hp hBc
    nlinarith [sq_nonneg (ouCenteredPrice μ S₀ W T p.2 + ouCenteredPrice μ S₀ W p.1 p.2)]
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]; constructor
  · nlinarith [sq_nonneg (φ p.1 p.2 + (ouCenteredPrice μ S₀ W T p.2 -
      ouCenteredPrice μ S₀ W p.1 p.2))]
  · nlinarith [sq_nonneg (φ p.1 p.2 - (ouCenteredPrice μ S₀ W T p.2 -
      ouCenteredPrice μ S₀ W p.1 p.2))]

/-- `Qhat`-integrability of `portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T` for any admissible
strategy `φ ∈ 𝒜` with `exp (-V_T^{Φ₀, φ}) ∈ L¹(P)`. -/
theorem integrable_portfolioWealth_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    Integrable (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)
      (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) := isFiniteMeasure_nnvolume_Ioc 0 T
  have h1 : Integrable (fun ω ↦ Φ₀ * ouCenteredPrice μ S₀ W T ω) Qhat :=
    ((memLp_ouCenteredPrice_optimalDual hW hWc hδ Φ₀ μ S₀ le_rfl).integrable
      one_le_two).const_mul Φ₀
  have h2 : Integrable (fun ω ↦ ∫ t in Ioc 0 T,
      φ t ω * (ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W t ω) ∂nnvolume) Qhat :=
    (integrable_cross_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint).integral_prod_right
  have h3 : Integrable (fun ω ↦ (1 / (2 * δ)) *
      ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) Qhat :=
    (integrable_sq_integral_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint).const_mul _
  refine ((h1.add h2).sub h3).congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, Pi.add_apply]
  exact (portfolioWealth_eq_ouCenteredPrice δ Φ₀ μ S₀ W φ T ω).symm

private lemma integral_portfolioWealth_optimalDual_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    ∫ ω, portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω
        ∂optimalDualMeasure δ Φ₀ μ S₀ hW T =
      Φ₀ * ∫ ω, ouCenteredPrice μ S₀ W T ω ∂optimalDualMeasure δ Φ₀ μ S₀ hW T +
        ∫ p : ℝ≥0 × Ω, ((1 / δ) * (φ p.1 p.2 *
            optimalFeedbackStrategy δ Φ₀ μ S₀ W T p.1 p.2) -
          (1 / (2 * δ)) * (φ p.1 p.2) ^ 2)
          ∂((nnvolume.restrict (Ioc 0 T)).prod (optimalDualMeasure δ Φ₀ μ S₀ hW T)) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let μT := nnvolume.restrict (Ioc 0 T)
  let B := ouCenteredPrice μ S₀ W
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have : IsFiniteMeasure μT := isFiniteMeasure_nnvolume_Ioc 0 T
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hφh_adm : IsAdmissibleStrategy ℱ P T φh :=
    isAdmissibleStrategy_optimalFeedbackStrategy hδ Φ₀ μ S₀ P hW_adp hWc T
  have hφh_int : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φh T ω)) P :=
    (integral_exp_neg_portfolioWealth_optimal hW hWc hδ Φ₀ μ S₀ T).1
  have hsq_φ := integrable_sq_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint
  have hsq_φh := integrable_sq_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφh_adm hφh_int
  have hcross_φ := integrable_cross_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint
  have hmul_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / δ) * (φ p.1 p.2 * φh p.1 p.2))
      (μT.prod Qhat) :=
    integrable_mul_prod_of_sq (stronglyMeasurable_uncurry_of_isStronglyOptional hφ.1)
      (stronglyMeasurable_uncurry_of_isStronglyOptional hφh_adm.1) hsq_φ hsq_φh (by positivity)
  have hslice_eq : ∀ᵐ t ∂μT,
      (∫ ω, φ t ω * (B T ω - B t ω) ∂Qhat) = ∫ ω, (1 / δ) * (φ t ω * φh t ω) ∂Qhat := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hsq_φ.prod_right_ae] with t ht ht_sq
    have hφt_sm : StronglyMeasurable[ℱ t] (φ t) := hφ.stronglyAdapted t
    have hφt_mem : MemLp (φ t) 2 Qhat :=
      (memLp_two_iff_integrable_sq ((hφt_sm.mono (ℱ.le t)).aestronglyMeasurable)).mpr ht_sq
    have hBt_mem : MemLp (fun ω ↦ B T ω - B t ω) 2 Qhat :=
      (memLp_ouCenteredPrice_optimalDual hW hWc hδ Φ₀ μ S₀ le_rfl).sub
        (memLp_ouCenteredPrice_optimalDual hW hWc hδ Φ₀ μ S₀ ht.2)
    have hce := ProbabilityTheory.integral_condExp_mul_eq (ℱ.le t) hBt_mem hφt_mem
      hφt_sm.aestronglyMeasurable
    have hrep :=
      (optimalFeedbackStrategy_ae_eq_condExp_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ ht.2).1
    have hcongr1 : (∫ ω, φ t ω * (B T ω - B t ω) ∂Qhat) =
        ∫ ω, Qhat[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω * φ t ω ∂Qhat := by
      rw [hce]; exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
    have hcongr2 : (∫ ω, Qhat[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω * φ t ω ∂Qhat) =
        ∫ ω, (1 / δ) * (φ t ω * φh t ω) ∂Qhat := by
      refine integral_congr_ae (hrep.mono fun ω hω ↦ ?_)
      have hω' : φh t ω = δ * Qhat[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω := hω
      dsimp only; rw [hω']; field_simp [hδ.ne']
    exact hcongr1.trans hcongr2
  have hfub_cross : (∫ ω, (∫ t in Ioc 0 T, φ t ω * (B T ω - B t ω) ∂nnvolume) ∂Qhat) =
      ∫ p : ℝ≥0 × Ω, (1 / δ) * (φ p.1 p.2 * φh p.1 p.2) ∂(μT.prod Qhat) := by
    rw [← integral_prod_symm _ hcross_φ, integral_prod _ hcross_φ, integral_congr_ae hslice_eq,
      ← integral_prod _ hmul_prod]
  have hfub_sq : (1 / (2 * δ)) * (∫ ω, (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) ∂Qhat) =
      ∫ p : ℝ≥0 × Ω, (1 / (2 * δ)) * (φ p.1 p.2) ^ 2 ∂(μT.prod Qhat) := by
    rw [← integral_prod_symm _ hsq_φ, ← integral_const_mul]
  have h1 : Integrable (fun ω ↦ Φ₀ * B T ω) Qhat :=
    ((memLp_ouCenteredPrice_optimalDual hW hWc hδ Φ₀ μ S₀ le_rfl).integrable
      one_le_two).const_mul Φ₀
  have h2 : Integrable (fun ω ↦ ∫ t in Ioc 0 T, φ t ω * (B T ω - B t ω) ∂nnvolume) Qhat :=
    hcross_φ.integral_prod_right
  have h3 : Integrable (fun ω ↦ (1 / (2 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) Qhat :=
    (integrable_sq_integral_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint).const_mul _
  have hV_congr : (∫ ω, portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω ∂Qhat) =
      ∫ ω, (Φ₀ * B T ω + (∫ t in Ioc 0 T, φ t ω * (B T ω - B t ω) ∂nnvolume) -
        (1 / (2 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) ∂Qhat :=
    integral_congr_ae (.of_forall fun ω ↦ portfolioWealth_eq_ouCenteredPrice δ Φ₀ μ S₀ W φ T ω)
  have hadd12 := integral_add h1 h2
  have hsub123 := integral_sub (h1.add h2) h3
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd12 hsub123
  dsimp only [Qhat, μT, φh, B] at hV_congr hsub123 hadd12 hfub_cross hfub_sq hmul_prod hsq_φ ⊢
  rw [hV_congr, hsub123, hadd12, integral_const_mul, integral_const_mul, hfub_cross, hfub_sq,
    add_sub_assoc, ← integral_sub hmul_prod (hsq_φ.const_mul _)]

/-- Key expectation-difference identity under the optimal dual measure $\hat{\mathbb{Q}}$:
$$\mathbb{E}_{\hat{\mathbb{Q}}}\bigl[V_T^{\Phi_0,\phi} - V_T^{\Phi_0,\hat{\phi}}\bigr]
  = -\frac{1}{2\delta}\int_{(0, T] \times \Omega} (\phi_t(\omega) - \hat{\phi}_t(\omega))^2\,
  \mathrm{d}t\,\mathrm{d}\hat{\mathbb{Q}}.$$ -/
theorem integral_portfolioWealth_sub_optimal_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    ∫ ω, (portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω -
        portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω)
      ∂optimalDualMeasure δ Φ₀ μ S₀ hW T =
      -(1 / (2 * δ)) *
        ∫ p : ℝ≥0 × Ω,
          (φ p.1 p.2 - optimalFeedbackStrategy δ Φ₀ μ S₀ W T p.1 p.2) ^ 2
        ∂((nnvolume.restrict (Ioc 0 T)).prod (optimalDualMeasure δ Φ₀ μ S₀ hW T)) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let μT := nnvolume.restrict (Ioc 0 T)
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have : IsFiniteMeasure μT := isFiniteMeasure_nnvolume_Ioc 0 T
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hφh_adm : IsAdmissibleStrategy ℱ P T φh :=
    isAdmissibleStrategy_optimalFeedbackStrategy hδ Φ₀ μ S₀ P hW_adp hWc T
  have hφh_int : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φh T ω)) P :=
    (integral_exp_neg_portfolioWealth_optimal hW hWc hδ Φ₀ μ S₀ T).1
  have hsq_φ := integrable_sq_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint
  have hsq_φh := integrable_sq_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφh_adm hφh_int
  have hmul_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / δ) * (φ p.1 p.2 * φh p.1 p.2))
      (μT.prod Qhat) :=
    integrable_mul_prod_of_sq (stronglyMeasurable_uncurry_of_isStronglyOptional hφ.1)
      (stronglyMeasurable_uncurry_of_isStronglyOptional hφh_adm.1) hsq_φ hsq_φh (by positivity)
  have hmul_hh : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / δ) * (φh p.1 p.2 * φh p.1 p.2))
      (μT.prod Qhat) := by simpa only [sq] using hsq_φh.const_mul (1 / δ)
  have hf1 : Integrable (fun p : ℝ≥0 × Ω ↦
      (1 / δ) * (φ p.1 p.2 * φh p.1 p.2) - (1 / (2 * δ)) * (φ p.1 p.2) ^ 2) (μT.prod Qhat) :=
    hmul_prod.sub (hsq_φ.const_mul (1 / (2 * δ)))
  have hf2 : Integrable (fun p : ℝ≥0 × Ω ↦
      (1 / δ) * (φh p.1 p.2 * φh p.1 p.2) - (1 / (2 * δ)) * (φh p.1 p.2) ^ 2) (μT.prod Qhat) :=
    hmul_hh.sub (hsq_φh.const_mul (1 / (2 * δ)))
  rw [integral_sub (integrable_portfolioWealth_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint)
      (integrable_portfolioWealth_optimalDual hW hWc hδ Φ₀ μ S₀ hφh_adm hφh_int),
    integral_portfolioWealth_optimalDual_eq hW hWc hδ Φ₀ μ S₀ hφ hint,
    integral_portfolioWealth_optimalDual_eq hW hWc hδ Φ₀ μ S₀ hφh_adm hφh_int]
  have hcancel_buy : ∀ a b c : ℝ, (a + b) - (a + c) = b - c := fun a b c ↦ by ring
  rw [hcancel_buy]
  dsimp only [Qhat, μT, φh] at hf1 hf2 ⊢
  rw [← integral_sub hf1 hf2, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p ↦ by ring)

/-- Dual change-of-measure factorization of $\mathbb{E}_P[\exp(-V_T^{\Phi_0,\phi})]$:
$$\mathbb{E}_P\bigl[\exp(-V_T^{\Phi_0,\phi})\bigr]
  = \exp(-C_0)\,\mathbb{E}_{\hat{\mathbb{Q}}}\bigl[
    \exp\bigl(-(V_T^{\Phi_0,\phi} - V_T^{\Phi_0,\hat{\phi}})\bigr)\bigr].$$ -/
theorem integral_exp_neg_portfolioWealth_sub_optimal {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ}
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    Integrable (fun ω ↦ Real.exp (-(portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω -
        portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω)))
      (optimalDualMeasure δ Φ₀ μ S₀ hW T) ∧
    ∫ ω, Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) ∂P =
      Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T) *
        ∫ ω, Real.exp (-(portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω -
            portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
              (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω))
          ∂(optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let V : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω
  let Vh : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
    (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω
  let Z : Ω → ℝ := fun ω ↦ hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω
  let C₀ : ℝ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  obtain ⟨hQ_eq, hZ_aem, hZ_nn⟩ := optimalDualMeasure_eq_withDensity hW hWc hδ Φ₀ μ S₀ T
  have hae_Z : (fun ω ↦ Z ω * Real.exp (-(V ω - Vh ω))) =ᵐ[P]
      fun ω ↦ Real.exp C₀ * Real.exp (-V ω) := by
    filter_upwards [stochasticExp_dualDensityDrift_ae_eq_exp hW hWc hδ Φ₀ μ S₀ T] with ω hω
    have hZ_eq : Z ω = Real.exp (C₀ - Vh ω) := hω
    rw [hZ_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hQ_int : Integrable (fun ω ↦ Real.exp (-(V ω - Vh ω))) Qhat := by
    dsimp only [Qhat]
    rw [hQ_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff hZ_aem hZ_nn]
    simpa only [smul_eq_mul] using (hint.const_mul (Real.exp C₀)).congr hae_Z.symm
  refine ⟨hQ_int, ?_⟩
  have hQ_eval : (∫ ω, Real.exp (-(V ω - Vh ω)) ∂Qhat) =
      Real.exp C₀ * ∫ ω, Real.exp (-V ω) ∂P := by
    dsimp only [Qhat]
    rw [hQ_eq, TauCeti.Probability.integral_withDensity_ofReal hZ_aem hZ_nn]
    simpa only [smul_eq_mul] using
      (integral_congr_ae hae_Z).trans (integral_const_mul (Real.exp C₀) _)
  rw [hQ_eval, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end DualityAndJensen

/-! ### 3. Primal Optimality, Uniqueness, General $\alpha > 0$, and Theorem 1.1 -/

section PrimalOptimalityTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Lower bound $\exp(-C_0) \le \mathbb{E}_P[\exp(-V_T^{\Phi_0,\phi})]$ for any admissible
strategy `φ ∈ 𝒜` with `exp (-V_T^{Φ₀, φ}) ∈ L¹(P)`. -/
theorem integral_exp_neg_optimalCertaintyEquivalent_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T) ≤
      ∫ ω, Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) ∂P := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let V : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω
  let Vh : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φh T ω
  let C₀ : ℝ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hφh_adm : IsAdmissibleStrategy ℱ P T φh :=
    isAdmissibleStrategy_optimalFeedbackStrategy hδ Φ₀ μ S₀ P hW_adp hWc T
  have hφh_int : Integrable (fun ω ↦ Real.exp (-Vh ω)) P :=
    (integral_exp_neg_portfolioWealth_optimal hW hWc hδ Φ₀ μ S₀ T).1
  have hdiff_int : Integrable (fun ω ↦ -(V ω - Vh ω)) Qhat :=
    ((integrable_portfolioWealth_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint).sub
      (integrable_portfolioWealth_optimalDual hW hWc hδ Φ₀ μ S₀ hφh_adm hφh_int)).neg
  obtain ⟨hexp_int, hfac⟩ := integral_exp_neg_portfolioWealth_sub_optimal hW hWc hδ Φ₀ μ S₀ hint
  have hjensen := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) hdiff_int hexp_int
  have hmean_nn : 0 ≤ ∫ ω, -(V ω - Vh ω) ∂Qhat := by
    rw [integral_neg, integral_portfolioWealth_sub_optimal_eq hW hWc hδ Φ₀ μ S₀ hφ hint]
    have hsq_nn : 0 ≤ ∫ p : ℝ≥0 × Ω, (φ p.1 p.2 - φh p.1 p.2) ^ 2
        ∂((nnvolume.restrict (Ioc 0 T)).prod Qhat) := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * δ)) hsq_nn]
  have h1_le : 1 ≤ ∫ ω, Real.exp (-(V ω - Vh ω)) ∂Qhat :=
    (Real.one_le_exp hmean_nn).trans hjensen
  calc Real.exp (-C₀)
      = Real.exp (-C₀) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-C₀) * ∫ ω, Real.exp (-(V ω - Vh ω)) ∂Qhat :=
        mul_le_mul_of_nonneg_left h1_le (Real.exp_pos _).le
    _ = ∫ ω, Real.exp (-V ω) ∂P := hfac.symm

/-- Unconditional extended-nonnegative lower bound valid for EVERY admissible strategy `φ ∈ 𝒜`
without any integrability hypothesis on `φ`:
$$\exp(-C_0) \le \int_{\Omega} \exp\bigl(-V_T^{\Phi_0,\phi}\bigr)\,\mathrm{d}P.$$ -/
theorem ofReal_exp_neg_optimalCertaintyEquivalent_le_lintegral {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) :
    ENNReal.ofReal (Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T)) ≤
      ∫⁻ ω, ENNReal.ofReal
        (Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) ∂P := by
  let V : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω
  by_cases htop : (∫⁻ ω, ENNReal.ofReal (Real.exp (-V ω)) ∂P) = ∞
  · rw [htop]; exact le_top
  · have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp (-V ω)) P :=
      (Real.continuous_exp.measurable.comp
        (measurable_portfolioWealth_of_isAdmissibleStrategy hW hWc δ Φ₀ μ S₀
          hφ).neg).aestronglyMeasurable
    have hfin : HasFiniteIntegral (fun ω ↦ Real.exp (-V ω)) P :=
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
        (lt_top_iff_ne_top.mpr htop)
    have hint : Integrable (fun ω ↦ Real.exp (-V ω)) P := ⟨haesm, hfin⟩
    have hle := integral_exp_neg_optimalCertaintyEquivalent_le hW hWc hδ Φ₀ μ S₀ hφ hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle

/-- Primal expected exponential utility optimality (`α = 1`, general initial holding `Φ₀`):
for every admissible strategy `φ ∈ 𝒜` with `exp (-V_T^{Φ₀, φ}) ∈ L¹(P)`,
$$\mathbb{E}_P\bigl[-\exp(-V_T^{\Phi_0,\phi})\bigr]
  \le \mathbb{E}_P\bigl[-\exp(-V_T^{\Phi_0,\hat{\phi}})\bigr].$$ -/
theorem expectedExpUtility_le_optimalFeedbackStrategy {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) ≤
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) := by
  rw [expectedExpUtility_optimalFeedbackStrategy hW hWc hδ Φ₀ μ S₀ T]
  simp only [expectedExpUtility_apply, expUtility_apply, neg_mul, one_mul, integral_neg]
  exact neg_le_neg (integral_exp_neg_optimalCertaintyEquivalent_le hW hWc hδ Φ₀ μ S₀ hφ hint)

/-- Necessary and sufficient $((\mathrm{d}t\text{ on }(0, T]) \otimes P)$-a.e. characterization
of primal optimality for `α = 1`. -/
theorem expectedExpUtility_eq_optimalFeedbackStrategy_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) =
        expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) ↔
      Function.uncurry φ =ᵐ[(nnvolume.restrict (Ioc 0 T)).prod P]
        Function.uncurry (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let μT := nnvolume.restrict (Ioc 0 T)
  let S := ouStockPrice μ S₀ W
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let V : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ S φ T ω
  let Vh : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ S φh T ω
  let C₀ : ℝ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure μT := isFiniteMeasure_nnvolume_Ioc 0 T
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hφh_adm : IsAdmissibleStrategy ℱ P T φh :=
    isAdmissibleStrategy_optimalFeedbackStrategy hδ Φ₀ μ S₀ P hW_adp hWc T
  have hφh_int : Integrable (fun ω ↦ Real.exp (-Vh ω)) P :=
    (integral_exp_neg_portfolioWealth_optimal hW hWc hδ Φ₀ μ S₀ T).1
  constructor
  · intro heq
    rw [expectedExpUtility_optimalFeedbackStrategy hW hWc hδ Φ₀ μ S₀ T] at heq
    simp only [expectedExpUtility_apply, expUtility_apply, neg_mul, one_mul, integral_neg,
      neg_inj] at heq
    obtain ⟨hexp_int, hfac⟩ := integral_exp_neg_portfolioWealth_sub_optimal hW hWc hδ Φ₀ μ S₀ hint
    have hjensen := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ mem_univ _)
      ((integrable_portfolioWealth_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint).sub
        (integrable_portfolioWealth_optimalDual hW hWc hδ Φ₀ μ S₀ hφh_adm hφh_int)).neg hexp_int
    have hint_one : ∫ ω, Real.exp (-(V ω - Vh ω)) ∂Qhat = 1 :=
      mul_left_cancel₀ (Real.exp_pos (-C₀)).ne' (by rw [← hfac, heq, mul_one])
    have hmean_le : ∫ ω, -(V ω - Vh ω) ∂Qhat ≤ 0 :=
      Real.exp_le_one_iff.mp (hjensen.trans_eq hint_one)
    have hsq_le : (1 / (2 * δ)) *
        ∫ p : ℝ≥0 × Ω, (φ p.1 p.2 - φh p.1 p.2) ^ 2 ∂(μT.prod Qhat) ≤ 0 := by
      have hgap := integral_portfolioWealth_sub_optimal_eq hW hWc hδ Φ₀ μ S₀ hφ hint
      rw [integral_neg, hgap] at hmean_le; linarith
    have hsq_nn : 0 ≤ ∫ p : ℝ≥0 × Ω, (φ p.1 p.2 - φh p.1 p.2) ^ 2 ∂(μT.prod Qhat) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_zero : ∫ p : ℝ≥0 × Ω, (φ p.1 p.2 - φh p.1 p.2) ^ 2 ∂(μT.prod Qhat) = 0 := by
      have hc : (0 : ℝ) < 1 / (2 * δ) := by positivity
      nlinarith
    have hsq_int : Integrable (fun p : ℝ≥0 × Ω ↦ (φ p.1 p.2 - φh p.1 p.2) ^ 2)
        (μT.prod Qhat) := by
      have h1 := integrable_sq_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφ hint
      have h2 := integrable_sq_prod_optimalDual hW hWc hδ Φ₀ μ S₀ hφh_adm hφh_int
      have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (φ p.1 p.2 - φh p.1 p.2) ^ 2) :=
        ((stronglyMeasurable_uncurry_of_isStronglyOptional hφ.1).sub
          (stronglyMeasurable_uncurry_of_isStronglyOptional hφh_adm.1)).pow 2
      refine ((h1.add h2).const_mul 2).mono' hsm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
      nlinarith [sq_nonneg (φ p.1 p.2 + φh p.1 p.2)]
    have hae_Q : Function.uncurry φ =ᵐ[μT.prod Qhat] Function.uncurry φh :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hsq_zero).mono
        fun p hp ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
    exact (Measure.AbsolutelyContinuous.rfl.prod
      (absolutelyContinuous_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T)) hae_Q
  · intro hae
    have hae_ae : ∀ᵐ ω ∂P, (fun t ↦ φ t ω) =ᵐ[μT] (fun t ↦ φh t ω) :=
      ae_ae_eq_of_ae_prod (stronglyMeasurable_uncurry_of_isStronglyOptional hφ.1).measurable
        (stronglyMeasurable_uncurry_of_isStronglyOptional hφh_adm.1).measurable hae
    have hV_ae : (fun ω ↦ portfolioWealth δ Φ₀ S φ T ω) =ᵐ[P]
        fun ω ↦ portfolioWealth δ Φ₀ S φh T ω := hae_ae.mono fun ω hω ↦ by
      have h1 : (∫ t in Ioc 0 T, φ t ω * (S T ω - S t ω) ∂nnvolume) =
          ∫ t in Ioc 0 T, φh t ω * (S T ω - S t ω) ∂nnvolume :=
        integral_congr_ae (hω.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
      have h2 : (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) =
          ∫ t in Ioc 0 T, (φh t ω) ^ 2 ∂nnvolume :=
        integral_congr_ae (hω.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
      dsimp only
      rw [portfolioWealth_apply, portfolioWealth_apply, h1, h2]
    simp only [expectedExpUtility_apply, expUtility_apply]
    exact integral_congr_ae (hV_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])

/-- A.e. uniqueness of the optimal primal strategy under `expectedExpUtility` equality. -/
theorem eq_optimalFeedbackStrategy_ae_of_expectedExpUtility_eq {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P)
    (heq : expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) =
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω)) :
    Function.uncurry φ =ᵐ[(nnvolume.restrict (Ioc 0 T)).prod P]
      Function.uncurry (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) :=
  (expectedExpUtility_eq_optimalFeedbackStrategy_iff hW hWc hδ Φ₀ μ S₀ hφ hint).mp heq

private lemma continuous_eq_on_Icc_of_ae_eq_Ioc {T : ℝ≥0} (hT : 0 < T) {f g : ℝ≥0 → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[nnvolume.restrict (Ioc 0 T)] g) :
    ∀ t ≤ T, f t = g t := by
  intro t ht
  by_contra hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hf hg) t hne
  have hnull : (nnvolume.restrict (Ioc 0 T)) {s : ℝ≥0 | f s ≠ g s} = 0 := ae_iff.mp hae
  have hne_zero : ∀ a b : ℝ≥0, a < b → b ≤ T → Ioc a b ⊆ Metric.ball t ε → False := by
    intro a b hab hbT hsub_ball
    have hsub_Ioc : Ioc a b ⊆ Ioc 0 T := fun s hs ↦ ⟨bot_le.trans_lt hs.1, hs.2.trans hbT⟩
    have h0 := measure_mono_null (fun s hs ↦ hball (hsub_ball hs)) hnull
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub_Ioc, nnvolume_Ioc] at h0
    exact (ENNReal.coe_pos.mpr (tsub_pos_of_lt hab)).ne' h0
  have hhalf : (0 : ℝ≥0) < ⟨ε / 2, by positivity⟩ :=
    NNReal.coe_lt_coe.mp (half_pos hε)
  by_cases ht0 : 0 < t
  · refine hne_zero (t - ⟨ε / 2, by positivity⟩) t (tsub_lt_self ht0 hhalf) ht fun s hs ↦ ?_
    rw [Metric.mem_ball, NNReal.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hs.2))]
    have hge : (t : ℝ) - ε / 2 ≤ (s : ℝ) := by
      by_cases hεt : ⟨ε / 2, by positivity⟩ ≤ t
      · have h1 := NNReal.coe_le_coe.mpr hs.1.le; rw [NNReal.coe_sub hεt] at h1; exact h1
      · have hlt : (t : ℝ) < ε / 2 := NNReal.coe_lt_coe.mpr (not_le.mp hεt)
        linarith [s.coe_nonneg]
    linarith
  · have ht_eq : t = 0 := le_antisymm (not_lt.mp ht0) bot_le
    refine hne_zero 0 (min T ⟨ε / 2, by positivity⟩) (lt_min hT hhalf) (min_le_left _ _)
      fun s hs ↦ ?_
    rw [Metric.mem_ball, NNReal.dist_eq, ht_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg s.coe_nonneg]
    have hs_le : (s : ℝ) ≤ ε / 2 := NNReal.coe_le_coe.mpr (hs.2.trans (min_le_right _ _))
    linarith

/-- Pathwise pointwise uniqueness on `[0, T]` when `0 < T` and `φ` has continuous sample paths:
if `expectedExpUtility P 1 (V_T^{Φ₀, φ}) = expectedExpUtility P 1 (V_T^{Φ₀, φ̂})`, then
$P$-almost surely $\phi_t(\omega) = \hat{\phi}_t(\omega)$ for all $t \in [0, T]$. -/
theorem eq_optimalFeedbackStrategy_ae_of_continuous_of_expectedExpUtility_eq
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} (hT : 0 < T) {φ : ℝ≥0 → Ω → ℝ}
    (hφ : IsAdmissibleStrategy ℱ P T φ) (hφ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ φ t ω)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P)
    (heq : expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) =
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, φ t ω = optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω := by
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hφh_adm : IsAdmissibleStrategy ℱ P T φh :=
    isAdmissibleStrategy_optimalFeedbackStrategy hδ Φ₀ μ S₀ P hW_adp hWc T
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) := isFiniteMeasure_nnvolume_Ioc 0 T
  have hae_slice : ∀ᵐ ω ∂P, (fun t ↦ φ t ω) =ᵐ[nnvolume.restrict (Ioc 0 T)] (fun t ↦ φh t ω) :=
    ae_ae_eq_of_ae_prod (stronglyMeasurable_uncurry_of_isStronglyOptional hφ.1).measurable
      (stronglyMeasurable_uncurry_of_isStronglyOptional hφh_adm.1).measurable
      (eq_optimalFeedbackStrategy_ae_of_expectedExpUtility_eq hW hWc hδ Φ₀ μ S₀ hφ hint heq)
  exact hae_slice.mono fun ω hω ↦
    continuous_eq_on_Icc_of_ae_eq_Ioc hT (hφ_cont ω)
      (continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)) hω

/-- Optimal feedback trading rate for general absolute risk aversion $\alpha > 0$:
$$\hat{\phi}^{\alpha}_t = \alpha^{-1}\,\hat{\phi}_t(\alpha\delta, \alpha\Phi_0).$$ -/
def optimalAlphaFeedbackStrategy (α δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (T t : ℝ≥0) (ω : Ω) : ℝ :=
  α⁻¹ * optimalFeedbackStrategy (α * δ) (α * Φ₀) μ S₀ W T t ω

/-- Unfolding equation for `optimalAlphaFeedbackStrategy`. -/
theorem optimalAlphaFeedbackStrategy_def (α δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T = fun t ω ↦
      α⁻¹ * optimalFeedbackStrategy (α * δ) (α * Φ₀) μ S₀ W T t ω := by rfl

/-- Pointwise evaluation rule for `optimalAlphaFeedbackStrategy`. -/
@[simp, grind =]
theorem optimalAlphaFeedbackStrategy_apply (α δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (T t : ℝ≥0) (ω : Ω) :
    optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T t ω =
      α⁻¹ * optimalFeedbackStrategy (α * δ) (α * Φ₀) μ S₀ W T t ω := by rfl

/-- Admissibility of `optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T` in $\mathcal{A}$
(`0 < α`, `0 < δ`). -/
theorem isAdmissibleStrategy_optimalAlphaFeedbackStrategy {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P T (optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T) :=
  (isAdmissibleStrategy_optimalFeedbackStrategy (mul_pos hα hδ) (α * Φ₀) μ S₀ P hW hWc
    T).const_mul α⁻¹

/-- Exact expected exponential utility of `optimalAlphaFeedbackStrategy` for general $\alpha > 0$.
-/
theorem expectedExpUtility_optimalAlphaFeedbackStrategy {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    expectedExpUtility P α (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T) T ω) =
      -Real.exp (-optimalCertaintyEquivalent (α * δ) (α * Φ₀) μ S₀ T) := by
  rw [expectedExpUtility_portfolioWealth_eq_one hα.ne']
  have heq : (fun t ω ↦ α * optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T t ω) =
      optimalFeedbackStrategy (α * δ) (α * Φ₀) μ S₀ W T := by
    ext t ω; rw [optimalAlphaFeedbackStrategy_apply, mul_inv_cancel_left₀ hα.ne']
  rw [heq]
  exact expectedExpUtility_optimalFeedbackStrategy hW hWc (mul_pos hα hδ) (α * Φ₀) μ S₀ T

/-- Unconditional extended-nonnegative lower bound for general absolute risk aversion `α > 0`. -/
theorem ofReal_exp_neg_optimalCertaintyEquivalent_alpha_le_lintegral {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) :
    ENNReal.ofReal (Real.exp (-optimalCertaintyEquivalent (α * δ) (α * Φ₀) μ S₀ T)) ≤
      ∫⁻ ω, ENNReal.ofReal
        (Real.exp (-α * portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) ∂P := by
  have heq (ω : Ω) : -α * portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω =
      -portfolioWealth (α * δ) (α * Φ₀) (ouStockPrice μ S₀ W)
        (fun t ω' ↦ α * φ t ω') T ω := by
    rw [← alpha_mul_portfolioWealth hα.ne']; ring
  simp_rw [heq]
  exact ofReal_exp_neg_optimalCertaintyEquivalent_le_lintegral hW hWc (mul_pos hα hδ)
    (α * Φ₀) μ S₀ (hφ.const_mul α)

/-- Primal expected exponential utility optimality for general absolute risk aversion
$\alpha > 0$. -/
theorem expectedExpUtility_alpha_le_optimal {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-α * portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P) :
    expectedExpUtility P α (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) ≤
      expectedExpUtility P α (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T) T ω) := by
  rw [expectedExpUtility_portfolioWealth_eq_one hα.ne',
    expectedExpUtility_optimalAlphaFeedbackStrategy hW hWc hα hδ Φ₀ μ S₀ T,
    ← expectedExpUtility_optimalFeedbackStrategy hW hWc (mul_pos hα hδ) (α * Φ₀) μ S₀ T]
  have hint' : Integrable (fun ω ↦ Real.exp (-portfolioWealth (α * δ) (α * Φ₀)
      (ouStockPrice μ S₀ W) (fun t ω' ↦ α * φ t ω') T ω)) P :=
    hint.congr (.of_forall fun ω ↦ by
      dsimp only; rw [← alpha_mul_portfolioWealth hα.ne']; congr 1; ring)
  exact expectedExpUtility_le_optimalFeedbackStrategy hW hWc (mul_pos hα hδ) (α * Φ₀) μ S₀
    (hφ.const_mul α) hint'

/-- A.e. uniqueness of `optimalAlphaFeedbackStrategy` for general $\alpha > 0$. -/
theorem eq_optimalAlphaFeedbackStrategy_ae_of_expectedExpUtility_eq {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-α * portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω)) P)
    (heq : expectedExpUtility P α (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω) =
      expectedExpUtility P α (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T) T ω)) :
    Function.uncurry φ =ᵐ[(nnvolume.restrict (Ioc 0 T)).prod P]
      Function.uncurry (optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T) := by
  rw [expectedExpUtility_portfolioWealth_eq_one hα.ne',
    expectedExpUtility_optimalAlphaFeedbackStrategy hW hWc hα hδ Φ₀ μ S₀ T,
    ← expectedExpUtility_optimalFeedbackStrategy hW hWc (mul_pos hα hδ) (α * Φ₀) μ S₀ T] at heq
  have hint' : Integrable (fun ω ↦ Real.exp (-portfolioWealth (α * δ) (α * Φ₀)
      (ouStockPrice μ S₀ W) (fun t ω' ↦ α * φ t ω') T ω)) P :=
    hint.congr (.of_forall fun ω ↦ by
      dsimp only; rw [← alpha_mul_portfolioWealth hα.ne']; congr 1; ring)
  have hae := eq_optimalFeedbackStrategy_ae_of_expectedExpUtility_eq hW hWc (mul_pos hα hδ)
    (α * Φ₀) μ S₀ (hφ.const_mul α) hint' heq
  refine hae.mono fun p hp ↦ ?_
  change α * φ p.1 p.2 = optimalFeedbackStrategy (α * δ) (α * Φ₀) μ S₀ W T p.1 p.2 at hp
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    optimalAlphaFeedbackStrategy_apply, ← hp, inv_mul_cancel_left₀ hα.ne']

/-- Theorem 1.1 (`\label{thm1.1}`, `\eqref{value}`) primal optimality for zero initial holding
$\Phi_0 = 0$: `optimalFeedbackStrategy δ 0 μ S₀ W T` is the
$((\mathrm{d}t\text{ on }(0, T]) \otimes P)$-a.e. unique maximizer of expected exponential
utility, attaining the closed-form value
$-\exp\bigl(-\frac{1}{2}\mathcal{V}(\delta, T)(\mu - S_0)^2 - \frac{1}{2}\int_0^T
\mathcal{V}(\delta, t)\,\mathrm{d}t\bigr)$. -/
theorem expectedExpUtility_zero_le_optimalFeedbackStrategy {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (μ S₀ : ℝ) {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦
      Real.exp (-portfolioWealth δ 0 (ouStockPrice μ S₀ W) φ T ω)) P) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ S₀ W) φ T ω) ≤
      -Real.exp (-(1 / 2 : ℝ) * hedgingValueKernel δ T * (μ - S₀) ^ 2 -
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t) := by
  rw [← expectedExpUtility_optimalFeedbackStrategy_zero hW hWc hδ μ S₀ T]
  exact expectedExpUtility_le_optimalFeedbackStrategy hW hWc hδ 0 μ S₀ hφ hint

end PrimalOptimalityTheorems

end Papers.arxiv_2509_25472

end
