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

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2509_25472.FeedbackRepresentation

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Probability.Density

/-!
# Dual Variational Problem, Optimality, and Uniqueness of the Optimal Dual Measure

This module formalizes the dual variational problem `\eqref{duality}` over the class
$\mathcal{Q}$ of finite-entropy equivalent probability measures $\mathbb{Q} \sim \hat{\mathbb{P}}$
(`IsDualAdmissibleMeasure`), proves that `optimalDualMeasure` ($\hat{\mathbb{Q}}$) is dual
admissible, derives the exact quadratic-completion and relative-entropy gap formula
$$J_{\mathrm{dual}}(\mathbb{Q}) - C_0 = D_{\mathrm{KL}}(\mathbb{Q} \parallel \hat{\mathbb{Q}})
+ \frac{1}{2\delta}\int_0^T \mathbb{E}_{\mathbb{Q}}\bigl[
(\hat{\phi}_t - \delta\,\mathbb{E}_{\mathbb{Q}}[B_T - B_t \mid \mathcal{F}_t])^2\bigr]
\,\mathrm{d}t,$$
and establishes dual optimality, uniqueness of $\hat{\mathbb{Q}} \in \mathcal{Q}$, and evaluation
of the dual infimum as `optimalCertaintyEquivalent` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.25472».IsDualAdmissibleMeasure`,
  `Papers.«arxiv-2509.25472».dualObjective`: dual admissible measure class $\mathcal{Q}$ and
  dual objective functional from `\eqref{duality}`.
* `Papers.«arxiv-2509.25472».integrable_pathSupSq_of_klDiv_ne_top`,
  `Papers.«arxiv-2509.25472».memLp_ouCenteredPrice_of_klDiv_ne_top`,
  `Papers.«arxiv-2509.25472».integrable_ouLogDensityPathwise_of_klDiv_ne_top`,
  `Papers.«arxiv-2509.25472».integrable_portfolioWealth_optimal_of_klDiv_ne_top`,
  `Papers.«arxiv-2509.25472».llr_optimalDualMeasure_ae_eq`,
  `Papers.«arxiv-2509.25472».integrable_llr_optimalDualMeasure_of_klDiv_ne_top`: moment and
  log-likelihood bridges for any finite-entropy measure `Q ≪ refMeasure`.
* `Papers.«arxiv-2509.25472».integrableOn_integral_sq_condExp_sub`,
  `Papers.«arxiv-2509.25472».dualObjective_sub_optimalCertaintyEquivalent`: $L^2$ conditional
  expectation monotonicity and exact KL/quadratic-completion identity.
* `Papers.«arxiv-2509.25472».isDualAdmissibleMeasure_optimalDualMeasure`,
  `Papers.«arxiv-2509.25472».optimalCertaintyEquivalent_le_dualObjective`,
  `Papers.«arxiv-2509.25472».dualObjective_optimalDualMeasure`,
  `Papers.«arxiv-2509.25472».eq_optimalDualMeasure_of_dualObjective_eq`,
  `Papers.«arxiv-2509.25472».sInf_dualObjective_eq_optimalCertaintyEquivalent`: attainment,
  global optimality, uniqueness, and dual value evaluation.

## Source correspondence

* Section 2, `\eqref{duality}`, `\eqref{portfolio}`, and Theorem 1.1 (`\label{thm1.1}`) of
  `arxiv.tex`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Dual Admissible Measures and Dual Objective Functional -/

section DualObjectiveDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Dual admissible measure class $\mathcal{Q}$ from `\eqref{duality}`: probability measures
$Q \sim \hat{\mathbb{P}}$ (`refMeasure hW μ S₀ T`) with finite relative entropy
`klDiv Q (refMeasure hW μ S₀ T) ≠ ∞`. -/
def IsDualAdmissibleMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (μ S₀ : ℝ) (T : ℝ≥0) (Q : Measure Ω) : Prop :=
  IsProbabilityMeasure Q ∧ Q ≪ refMeasure hW μ S₀ T ∧ refMeasure hW μ S₀ T ≪ Q ∧
    klDiv Q (refMeasure hW μ S₀ T) ≠ ∞

/-- Unfolding equation for `IsDualAdmissibleMeasure`. -/
theorem isDualAdmissibleMeasure_def {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (μ S₀ : ℝ) (T : ℝ≥0) (Q : Measure Ω) :
    IsDualAdmissibleMeasure hW μ S₀ T Q =
      (IsProbabilityMeasure Q ∧ Q ≪ refMeasure hW μ S₀ T ∧ refMeasure hW μ S₀ T ≪ Q ∧
        klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) := by rfl

/-- Equivalence characterization of `IsDualAdmissibleMeasure`. -/
@[simp, grind =]
theorem isDualAdmissibleMeasure_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (μ S₀ : ℝ) (T : ℝ≥0) (Q : Measure Ω) :
    IsDualAdmissibleMeasure hW μ S₀ T Q ↔
      IsProbabilityMeasure Q ∧ Q ≪ refMeasure hW μ S₀ T ∧ refMeasure hW μ S₀ T ≪ Q ∧
        klDiv Q (refMeasure hW μ S₀ T) ≠ ∞ := .rfl

/-- Dual objective functional in `\eqref{duality}`:
$$\mathbb{E}_Q\Bigl[\Phi_0 B_T - X + \log\frac{\mathrm{d}Q}{\mathrm{d}\hat{\mathbb{P}}}\Bigr]
+ \frac{\delta}{2}\int_0^T \mathbb{E}_Q\bigl[\bigl(\mathbb{E}_Q[B_T - B_t \mid
\mathcal{F}_t]\bigr)^2\bigr]\,\mathrm{d}t.$$ -/
def dualObjective (δ Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (Q : Measure Ω) : ℝ :=
  (∫ ω, Φ₀ * ouCenteredPrice μ S₀ W T ω -
      ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω +
      llr Q (refMeasure hW μ S₀ T) ω ∂Q) +
    (δ / 2) * ∫ t in Ioc 0 T,
      ∫ ω, (Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' |
        ℱ t] ω) ^ 2 ∂Q ∂nnvolume

/-- Unfolding equation for `dualObjective`. -/
theorem dualObjective_def (δ Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) :
    dualObjective δ Φ₀ μ S₀ hW T = fun Q ↦
      (∫ ω, Φ₀ * ouCenteredPrice μ S₀ W T ω -
          ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω +
          llr Q (refMeasure hW μ S₀ T) ω ∂Q) +
        (δ / 2) * ∫ t in Ioc 0 T,
          ∫ ω, (Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' |
            ℱ t] ω) ^ 2 ∂Q ∂nnvolume := by rfl

/-- Pointwise evaluation rule for `dualObjective`. -/
@[simp, grind =]
theorem dualObjective_apply (δ Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (Q : Measure Ω) :
    dualObjective δ Φ₀ μ S₀ hW T Q =
      (∫ ω, Φ₀ * ouCenteredPrice μ S₀ W T ω -
          ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω +
          llr Q (refMeasure hW μ S₀ T) ω ∂Q) +
        (δ / 2) * ∫ t in Ioc 0 T,
          ∫ ω, (Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' |
            ℱ t] ω) ^ 2 ∂Q ∂nnvolume := by rfl

end DualObjectiveDefs

/-! ### 2. Moment & Integrability Bridges for Finite-Entropy Measures -/

section MomentBridges

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Any probability measure `Q ≪ refMeasure hW μ S₀ T` with finite relative entropy
`klDiv Q (refMeasure hW μ S₀ T) ≠ ∞` integrates `pathSupSq (ouCenteredPrice μ S₀ W) T`. -/
theorem integrable_pathSupSq_of_klDiv_ne_top {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQR : Q ≪ refMeasure hW μ S₀ T)
    (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) :
    Integrable (pathSupSq (ouCenteredPrice μ S₀ W) T) Q := by
  let B := ouCenteredPrice μ S₀ W
  let R := refMeasure hW μ S₀ T
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨ε, hε, hexp_R⟩ := (exists_integrable_exp_mul_sup_sq_ouStockPrice hW hWc μ S₀ T).1
  let f : Ω → ℝ := fun ω ↦ ε * pathSupSq B T ω
  have hB_adp := stronglyAdapted_ouCenteredPrice μ S₀
    (fun t ↦ (hW.adapted t).stronglyMeasurable) hWc
  have hB_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω :=
    fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω)
  have hsup_aem : AEMeasurable (pathSupSq B T) Q :=
    aemeasurable_pathSupSq (fun t ↦ ((hB_adp t).mono (ℱ.le t)).aemeasurable) T
      (.of_forall hB_cont)
  have hf_aem : AEMeasurable f Q := hsup_aem.const_mul ε
  have : IsProbabilityMeasure (R.tilted f) := isProbabilityMeasure_tilted hexp_R
  have hQ_tilt : Q ≪ R.tilted f := hQR.trans (absolutelyContinuous_tilted hexp_R)
  have hllr_QR : Integrable (llr Q R) Q := (klDiv_ne_top_iff.mp hkl).2
  let c : ℝ := Real.log (∫ z, Real.exp (f z) ∂R)
  have hg_int : Integrable (fun ω ↦ c + llr Q R ω) Q := (integrable_const c).add hllr_QR
  have hllr_tilt : llr Q (R.tilted f) =ᵐ[Q] fun ω ↦ -f ω + c + llr Q R ω :=
    llr_tilted_right hQR hexp_R
  have hf_nn (ω : Ω) : 0 ≤ f ω := mul_nonneg hε.le (pathSupSq_nonneg T (hB_cont ω))
  have hllr_le : ∀ᵐ ω ∂Q, llr Q (R.tilted f) ω ≤ c + llr Q R ω := by
    filter_upwards [hllr_tilt] with ω hω
    rw [hω]
    linarith [hf_nn ω]
  have hllr_tilt_int : Integrable (llr Q (R.tilted f)) Q :=
    TauCeti.integrable_llr_of_ae_le hQ_tilt hg_int hllr_le
  have hf_ae : (fun ω ↦ c + llr Q R ω - llr Q (R.tilted f) ω) =ᵐ[Q] f := by
    filter_upwards [hllr_tilt] with ω hω
    linarith
  have hf_int : Integrable f Q := (hg_int.sub hllr_tilt_int).congr hf_ae
  have heq : (fun ω ↦ ε⁻¹ * f ω) = pathSupSq B T := by
    ext ω; dsimp only [f]; field_simp [hε.ne']
  exact heq ▸ hf_int.const_mul ε⁻¹

/-- For `t ≤ T`, `ouCenteredPrice μ S₀ W t` belongs to `L²(Q)` whenever `Q ≪ refMeasure` and
`klDiv Q (refMeasure hW μ S₀ T) ≠ ∞`. -/
theorem memLp_ouCenteredPrice_of_klDiv_ne_top {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQR : Q ≪ refMeasure hW μ S₀ T)
    (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (ouCenteredPrice μ S₀ W t) 2 Q := by
  have hsup := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
  have hB_sm : StronglyMeasurable (ouCenteredPrice μ S₀ W t) :=
    (stronglyAdapted_ouCenteredPrice μ S₀ (fun s ↦ (hW.adapted s).stronglyMeasurable) hWc t).mono
      (ℱ.le t)
  refine (memLp_two_iff_integrable_sq hB_sm.aestronglyMeasurable).mpr ?_
  refine hsup.mono' (hB_sm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_pathSupSq ht (continuous_ouCenteredPrice μ S₀ (hWc ω))

/-- `Q`-integrability of `ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T` whenever
`Q ≪ refMeasure` and `klDiv Q (refMeasure hW μ S₀ T) ≠ ∞`. -/
theorem integrable_ouLogDensityPathwise_of_klDiv_ne_top {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQR : Q ≪ refMeasure hW μ S₀ T)
    (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) :
    Integrable (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) Q := by
  obtain ⟨B₁, B₂, _, _, hbnd⟩ :=
    exists_quad_bound_ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T
  have hsup := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
  have hX_sm : StronglyMeasurable (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) :=
    ((measurable_ouLogDensityPathwise μ S₀ hW hWc T).mono (ℱ.le T) le_rfl).stronglyMeasurable
  exact ((integrable_const B₁).add (hsup.const_mul B₂)).mono' hX_sm.aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hbnd (continuous_ouCenteredPrice μ S₀ (hWc ω)))

/-- `Q`-integrability of the optimal terminal portfolio wealth `portfolioWealth` (`0 < δ`)
whenever `Q ≪ refMeasure` and `klDiv Q (refMeasure hW μ S₀ T) ≠ ∞`. -/
theorem integrable_portfolioWealth_optimal_of_klDiv_ne_top {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQR : Q ≪ refMeasure hW μ S₀ T) (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) :
    Integrable (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) Q := by
  obtain ⟨A₁, A₂, _, _, hbnd⟩ :=
    exists_quad_bound_portfolioWealth_optimal (W := W) hδ Φ₀ μ S₀ T
  have hsup := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
  have hQP : Q ≪ P := hQR.trans (refMeasure_absolutelyContinuous hW μ S₀ T)
  have hZ_ae := exp_neg_portfolioWealth_optimal_ae_eq hW hWc hδ Φ₀ μ S₀ T
  have hV_aem : AEStronglyMeasurable (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
      (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) Q := by
    have hV_eq : (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) =ᵐ[Q]
        fun ω ↦ optimalCertaintyEquivalent δ Φ₀ μ S₀ T -
          Real.log (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω) := by
      filter_upwards [hQP hZ_ae] with ω hω
      have h1 : Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) /
          Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T) =
          hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω := by
        rw [hω, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
      rw [← Real.exp_sub] at h1
      have h2 := congrArg Real.log h1
      rw [Real.log_exp] at h2
      linarith
    have hlog_sm : StronglyMeasurable fun ω ↦ optimalCertaintyEquivalent δ Φ₀ μ S₀ T -
        Real.log (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω) :=
      stronglyMeasurable_const.sub (Real.measurable_log.comp
        ((hW.stronglyAdapted_stochasticExp
          (locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T).isStronglyPredictable
          T).mono (ℱ.le T)).measurable).stronglyMeasurable
    exact hlog_sm.aestronglyMeasurable.congr hV_eq.symm
  exact ((integrable_const A₁).add (hsup.const_mul A₂)).mono' hV_aem
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbnd (hWc ω))

/-- Log-likelihood ratio of `optimalDualMeasure` against the underlying measure `P`:
`llr (optimalDualMeasure ...) P =ᵐ[P] fun ω ↦ C₀ - V̂ ω` (`0 < δ`). -/
theorem llr_optimalDualMeasure_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    llr (optimalDualMeasure δ Φ₀ μ S₀ hW T) P =ᵐ[P] fun ω ↦
      optimalCertaintyEquivalent δ Φ₀ μ S₀ T -
        portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Gh := dualDensityDrift δ Φ₀ μ S₀ W T
  have hQhat_eq : optimalDualMeasure δ Φ₀ μ S₀ hW T =
      P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (Real.log (hW.stochasticExp Gh T ω)))) := by
    rw [optimalDualMeasure_def, girsanovMeasure_def]
    congr 1; ext ω
    rw [Real.exp_log (hW.stochasticExp_pos Gh T ω)]
  have hlog_meas : Measurable fun ω ↦ Real.log (hW.stochasticExp Gh T ω) :=
    Real.measurable_log.comp
      ((hW.stronglyAdapted_stochasticExp
        (locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T).isStronglyPredictable
        T).mono (ℱ.le T)).measurable
  have hllr := TauCeti.llr_withDensity_exp (R := P) hlog_meas.aemeasurable
  rw [← hQhat_eq] at hllr
  filter_upwards [hllr, exp_neg_portfolioWealth_optimal_ae_eq hW hWc hδ Φ₀ μ S₀ T] with ω h1 h2
  have h3 : hW.stochasticExp Gh T ω =
      Real.exp (optimalCertaintyEquivalent δ Φ₀ μ S₀ T -
        portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) := by
    have h4 : Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) /
        Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T) = hW.stochasticExp Gh T ω := by
      rw [h2, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    rw [← h4, ← Real.exp_sub]
    congr 1; ring
  rw [h1, h3, Real.log_exp]

/-- Change-of-reference log-likelihood ratio against `optimalDualMeasure`: for any probability
measure `Q ≪ refMeasure hW μ S₀ T`, `Q ≪ optimalDualMeasure` and
`llr Q Qhat =ᵐ[Q] fun ω ↦ llr Q R ω - X ω - C₀ + V̂ ω` (`0 < δ`). -/
theorem llr_sub_optimalDualMeasure_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQR : Q ≪ refMeasure hW μ S₀ T) :
    llr Q (optimalDualMeasure δ Φ₀ μ S₀ hW T) =ᵐ[Q] fun ω ↦
      llr Q (refMeasure hW μ S₀ T) ω -
        ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω -
        optimalCertaintyEquivalent δ Φ₀ μ S₀ T +
        portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQP : Q ≪ P := hQR.trans (refMeasure_absolutelyContinuous hW μ S₀ T)
  have hQQhat : Q ≪ Qhat :=
    hQP.trans (absolutelyContinuous_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T)
  have hchain := TauCeti.llr_add_llr hQQhat hQP
  have hQhatP := hQP.ae_eq (llr_optimalDualMeasure_ae_eq hW hWc hδ Φ₀ μ S₀ T)
  have hQRP := llr_sub_ouLogDensityPathwise_ae_eq hW hWc μ S₀ T hQP
  filter_upwards [hchain, hQhatP, hQRP] with ω hc h1 h2
  rw [Pi.add_apply, h1] at hc
  linarith

/-- `Q`-integrability of `llr Q (optimalDualMeasure ...)` and finiteness of
`klDiv Q (optimalDualMeasure ...)` whenever `Q ≪ refMeasure` and `klDiv Q refMeasure ≠ ∞`
(`0 < δ`). -/
theorem integrable_llr_optimalDualMeasure_of_klDiv_ne_top {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQR : Q ≪ refMeasure hW μ S₀ T) (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) :
    Integrable (llr Q (optimalDualMeasure δ Φ₀ μ S₀ hW T)) Q ∧
      klDiv Q (optimalDualMeasure δ Φ₀ μ S₀ hW T) ≠ ∞ := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQQhat : Q ≪ Qhat :=
    (hQR.trans (refMeasure_absolutelyContinuous hW μ S₀ T)).trans
      (absolutelyContinuous_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T)
  have hllr_QR : Integrable (llr Q (refMeasure hW μ S₀ T)) Q := (klDiv_ne_top_iff.mp hkl).2
  have hX_int := integrable_ouLogDensityPathwise_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
  have hV_int := integrable_portfolioWealth_optimal_of_klDiv_ne_top hW hWc hδ Φ₀ μ S₀ T hQR hkl
  have hint_rhs : Integrable (fun ω ↦ llr Q (refMeasure hW μ S₀ T) ω -
      ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω -
      optimalCertaintyEquivalent δ Φ₀ μ S₀ T +
      portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) Q :=
    ((hllr_QR.sub hX_int).sub (integrable_const _)).add hV_int
  have hint : Integrable (llr Q Qhat) Q :=
    hint_rhs.congr (llr_sub_optimalDualMeasure_ae_eq hW hWc hδ Φ₀ μ S₀ T hQR).symm
  exact ⟨hint, klDiv_ne_top hQQhat hint⟩

end MomentBridges

/-! ### 3. Conditional Expectation `L²` Monotonicity and Quadratic Completion -/

section QuadraticCompletion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integrableOn_nnvolume_of_integrableOn_real {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn (fun x : ℝ ↦ f x.toNNReal) (Ioc (0 : ℝ) (T : ℝ)) volume) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  have hsub : Set.Ici (0 : ℝ) ∩ Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc (0 : ℝ) (T : ℝ) :=
    Set.inter_eq_right.mpr fun u hu ↦ Set.mem_Ici.mpr hu.1.le
  have hmap : (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, hsub]
  rw [IntegrableOn, ← hmap] at hf
  have hnn := NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mp hf
  exact hnn.congr (.of_forall fun s ↦ by dsimp; rw [Real.toNNReal_coe])

/-- Time-integrability of `t ↦ ∫ ω, (Q[B T - B t | ℱ t] ω)^2 ∂Q` on `(0, T]` for any
probability measure `Q ≪ refMeasure` with `klDiv Q (refMeasure hW μ S₀ T) ≠ ∞`. -/
theorem integrableOn_integral_sq_condExp_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQR : Q ≪ refMeasure hW μ S₀ T)
    (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) :
    IntegrableOn (fun t ↦ ∫ ω, (Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' -
        ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2 ∂Q) (Ioc 0 T) nnvolume := by
  let B := ouCenteredPrice μ S₀ W
  have hsup := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
  have hBT_lp : MemLp (B T) 2 Q :=
    memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl le_rfl
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hB_adp : StronglyAdapted ℱ B := stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc
  have hB_cont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω :=
    fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω)
  let f₁ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (Q[B T | ℱ t] ω) ^ 2 ∂Q
  let f₂ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, B T ω * B (min t T) ω ∂Q
  let f₃ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (B (min t T) ω) ^ 2 ∂Q
  have hf₁_mono : Monotone f₁ := by
    intro s t hst
    let z : Ω →₂[Q] ℝ := hBT_lp.toLp (B T)
    have hnorm_sq (u : ℝ≥0) :
        ‖(condExpL2 ℝ ℝ (ℱ.le u) z : Ω →₂[Q] ℝ)‖ ^ 2 = f₁ u := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hBT_lp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (ℱ.le u)] with ω hω
      rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    dsimp only [f₁] at hnorm_sq ⊢
    rw [← hnorm_sq s, ← hnorm_sq t]
    linarith [norm_condExpL2_sub_sq (ℱ.le t) (ℱ.le s) (ℱ.mono hst) z,
      sq_nonneg ‖(condExpL2 ℝ ℝ (ℱ.le t) z : Ω →₂[Q] ℝ) -
        (condExpL2 ℝ ℝ (ℱ.le s) z : Ω →₂[Q] ℝ)‖]
  have hf₁_int : IntegrableOn f₁ (Ioc 0 T) nnvolume := by
    have hg_mono : MonotoneOn (fun x : ℝ ↦ f₁ x.toNNReal) (uIcc 0 (T : ℝ)) :=
      fun _ _ _ _ hxy ↦ hf₁_mono (Real.toNNReal_mono hxy)
    have hI := hg_mono.intervalIntegrable (μ := volume)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg] at hI
    exact integrableOn_nnvolume_of_integrableOn_real hI
  have hf₂_cont : Continuous f₂ := by
    refine MeasureTheory.continuous_of_dominated
      (F := fun t ω ↦ B T ω * B (min t T) ω) (bound := pathSupSq B T) ?_ ?_ hsup ?_
    · intro t
      exact ((hBT_lp.integrable one_le_two).aestronglyMeasurable.mul
        ((memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
          (min_le_right t T)).integrable one_le_two).aestronglyMeasurable)
    · intro t
      refine .of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hM_nn : 0 ≤ pathSupSq B T ω := pathSupSq_nonneg T (hB_cont ω)
      have h1 : |B T ω| ≤ Real.sqrt (pathSupSq B T ω) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq le_rfl (hB_cont ω))
      have h2 : |B (min t T) ω| ≤ Real.sqrt (pathSupSq B T ω) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (sq_le_pathSupSq (min_le_right t T) (hB_cont ω))
      calc |B T ω| * |B (min t T) ω|
          ≤ Real.sqrt (pathSupSq B T ω) * Real.sqrt (pathSupSq B T ω) :=
            mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = pathSupSq B T ω := Real.mul_self_sqrt hM_nn
    · exact .of_forall fun ω ↦
        continuous_const.mul ((hB_cont ω).comp (continuous_id.min continuous_const))
  have hf₃_cont : Continuous f₃ := by
    refine MeasureTheory.continuous_of_dominated
      (F := fun t ω ↦ (B (min t T) ω) ^ 2) (bound := pathSupSq B T) ?_ ?_ hsup ?_
    · intro t
      exact ((memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
        (min_le_right t T)).integrable_sq).aestronglyMeasurable
    · intro t
      refine .of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_pathSupSq (min_le_right t T) (hB_cont ω)
    · exact .of_forall fun ω ↦ ((hB_cont ω).comp (continuous_id.min continuous_const)).pow 2
  have hf₂_int : IntegrableOn f₂ (Ioc 0 T) nnvolume := integrableOn_Ioc_of_continuous hf₂_cont T
  have hf₃_int : IntegrableOn f₃ (Ioc 0 T) nnvolume := integrableOn_Ioc_of_continuous hf₃_cont T
  have hsum_int : IntegrableOn (fun t ↦ f₁ t - 2 * f₂ t + f₃ t) (Ioc 0 T) nnvolume :=
    (hf₁_int.sub (hf₂_int.const_mul 2)).add hf₃_int
  refine hsum_int.congr_fun ?_ measurableSet_Ioc
  intro t ht
  have hmin : min t T = t := min_eq_left ht.2
  have hBt_lp : MemLp (B t) 2 Q :=
    memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl ht.2
  have hCE_lp : MemLp (Q[B T | ℱ t]) 2 Q := hBT_lp.condExp one_le_two
  have hsub_ae : Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] =ᵐ[Q] fun ω ↦ Q[B T | ℱ t] ω - B t ω := by
    have hsub := condExp_sub (m := ℱ t) (hBT_lp.integrable one_le_two)
      (hBt_lp.integrable one_le_two)
    have hself := condExp_of_stronglyMeasurable (ℱ.le t) (hB_adp t) (hBt_lp.integrable one_le_two)
    filter_upwards [hsub] with ω hω
    exact hω.trans (by rw [Pi.sub_apply, hself])
  have hsq_ae : (fun ω ↦ (Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2) =ᵐ[Q]
      fun ω ↦ (Q[B T | ℱ t] ω) ^ 2 - 2 * (Q[B T | ℱ t] ω * B t ω) + (B t ω) ^ 2 := by
    filter_upwards [hsub_ae] with ω hω
    rw [hω]; ring
  have hcross_eq : ∫ ω, Q[B T | ℱ t] ω * B t ω ∂Q = ∫ ω, B T ω * B t ω ∂Q :=
    ProbabilityTheory.integral_condExp_mul_eq (ℱ.le t) hBT_lp hBt_lp
      (hB_adp t).aestronglyMeasurable
  have h1_int : Integrable (fun ω ↦ (Q[B T | ℱ t] ω) ^ 2) Q := hCE_lp.integrable_sq
  have h2_int : Integrable (fun ω ↦ 2 * (Q[B T | ℱ t] ω * B t ω)) Q :=
    (hCE_lp.integrable_mul hBt_lp).const_mul 2
  have h3_int : Integrable (fun ω ↦ (B t ω) ^ 2) Q := hBt_lp.integrable_sq
  dsimp only [f₁, f₂, f₃]
  rw [hmin]
  symm
  calc ∫ ω, (Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂Q
      = ∫ ω, ((Q[B T | ℱ t] ω) ^ 2 - 2 * (Q[B T | ℱ t] ω * B t ω) + (B t ω) ^ 2) ∂Q :=
        integral_congr_ae hsq_ae
    _ = (∫ ω, ((Q[B T | ℱ t] ω) ^ 2 - 2 * (Q[B T | ℱ t] ω * B t ω)) ∂Q) +
          ∫ ω, (B t ω) ^ 2 ∂Q :=
        integral_add (h1_int.sub h2_int) h3_int
    _ = (∫ ω, (Q[B T | ℱ t] ω) ^ 2 ∂Q) - 2 * (∫ ω, B T ω * B t ω ∂Q) +
          ∫ ω, (B t ω) ^ 2 ∂Q := by
        rw [integral_sub h1_int h2_int, integral_const_mul, hcross_eq]

/-- Exact KL and quadratic-completion gap formula for `dualObjective` (`0 < δ`):
for any probability measure `Q ≪ refMeasure` with `klDiv Q (refMeasure hW μ S₀ T) ≠ ∞`,
`dualObjective δ Φ₀ μ S₀ hW T Q - optimalCertaintyEquivalent δ Φ₀ μ S₀ T` equals
`(klDiv Q (optimalDualMeasure ...)).toReal` plus
`(1 / (2 * δ)) * ∫ t in Ioc 0 T, ∫ ω, (φ̂ t ω - δ * Q[B T - B t | ℱ t] ω)^2 ∂Q ∂nnvolume`. -/
theorem dualObjective_sub_optimalCertaintyEquivalent {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQR : Q ≪ refMeasure hW μ S₀ T) (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) :
    dualObjective δ Φ₀ μ S₀ hW T Q - optimalCertaintyEquivalent δ Φ₀ μ S₀ T =
      (klDiv Q (optimalDualMeasure δ Φ₀ μ S₀ hW T)).toReal +
        (1 / (2 * δ)) * ∫ t in Ioc 0 T,
          ∫ ω, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω -
            δ * Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' -
              ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2 ∂Q ∂nnvolume := by
  let R := refMeasure hW μ S₀ T
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let B := ouCenteredPrice μ S₀ W
  let S := ouStockPrice μ S₀ W
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let Vh : Ω → ℝ := fun ω ↦ portfolioWealth δ Φ₀ S φh T ω
  let C₀ : ℝ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  let X : Ω → ℝ := ouLogDensityPathwise μ S₀ B T
  let CE : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQQhat : Q ≪ Qhat :=
    (hQR.trans (refMeasure_absolutelyContinuous hW μ S₀ T)).trans
      (absolutelyContinuous_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T)
  have hsup := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
  have hBT_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl le_rfl
  have hV_int := integrable_portfolioWealth_optimal_of_klDiv_ne_top hW hWc hδ Φ₀ μ S₀ T hQR hkl
  obtain ⟨hllr_QQhat_int, _⟩ :=
    integrable_llr_optimalDualMeasure_of_klDiv_ne_top hW hWc hδ Φ₀ μ S₀ T hQR hkl
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hB_adp := stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc
  have hB_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω :=
    fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω)
  have hφ_adp := stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW_adp hWc T
  have hφ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ φh t ω :=
    fun ω ↦ continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
  have hB_pred : IsStronglyPredictable ℱ B := hB_adp.isStronglyPredictable_of_continuous hB_cont
  have hφ_pred : IsStronglyPredictable ℱ φh := hφ_adp.isStronglyPredictable_of_continuous hφ_cont
  have hB_unc : StronglyMeasurable (Function.uncurry B) := hB_pred.mono ℱ.predictable_le_prod
  have hφ_unc : StronglyMeasurable (Function.uncurry φh) := hφ_pred.mono ℱ.predictable_le_prod
  have hBT_sm : StronglyMeasurable (B T) := (hB_adp T).mono (ℱ.le T)
  obtain ⟨K₁, K₂, hK₁, hK₂, hφ_lin⟩ :=
    exists_linear_bound_optimalFeedbackStrategy (W := W) hδ Φ₀ μ S₀ T
  let μₜ : Measure ℝ≥0 := nnvolume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μₜ :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hsup_prod : Integrable (fun p : ℝ≥0 × Ω ↦ pathSupSq B T p.2) (μₜ.prod Q) :=
    hsup.comp_snd μₜ
  have hφ_sq_pt (t : ℝ≥0) (ω : Ω) :
      (φh t ω) ^ 2 ≤ 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * pathSupSq B T ω := by
    have h1 := hφ_lin t (hWc ω)
    have hM_nn : 0 ≤ pathSupSq B T ω := pathSupSq_nonneg T (hB_cont ω)
    have h2 : (K₁ + K₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
        2 * K₁ ^ 2 + 2 * (K₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
      nlinarith [sq_nonneg (K₁ - K₂ * Real.sqrt (pathSupSq B T ω))]
    calc (φh t ω) ^ 2 = |φh t ω| ^ 2 := (sq_abs _).symm
      _ ≤ (K₁ + K₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ 2 * K₁ ^ 2 + 2 * (K₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := h2
      _ = 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * pathSupSq B T ω := by rw [mul_pow, Real.sq_sqrt hM_nn]; ring
  have hφsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (φh p.1 p.2) ^ 2) (μₜ.prod Q) := by
    refine ((integrable_const (2 * K₁ ^ 2)).add (hsup_prod.const_mul (2 * K₂ ^ 2))).mono'
      (hφ_unc.pow 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hφ_sq_pt p.1 p.2
  have hcross_prod : Integrable (fun p : ℝ≥0 × Ω ↦ φh p.1 p.2 * (B T p.2 - B p.1 p.2))
      (μₜ.prod Q) := by
    have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ φh p.1 p.2 * (B T p.2 - B p.1 p.2)) :=
      hφ_unc.mul ((hBT_sm.comp_measurable measurable_snd).sub hB_unc)
    refine ((integrable_const (2 * K₁ ^ 2)).add
        (hsup_prod.const_mul (2 * K₂ ^ 2 + 4))).mono'
      hsm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hM_nn : 0 ≤ pathSupSq B T p.2 := pathSupSq_nonneg T (hB_cont p.2)
    by_cases hp : p.1 ≤ T
    · have hBT_le : |B T p.2| ≤ Real.sqrt (pathSupSq B T p.2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq le_rfl (hB_cont p.2))
      have hBp_le : |B p.1 p.2| ≤ Real.sqrt (pathSupSq B T p.2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq hp (hB_cont p.2))
      have hdiff_sq : (B T p.2 - B p.1 p.2) ^ 2 ≤ 4 * pathSupSq B T p.2 := by
        have hd : |B T p.2 - B p.1 p.2| ≤ 2 * Real.sqrt (pathSupSq B T p.2) :=
          (abs_sub _ _).trans (by linarith)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
        rw [sq_abs] at h2
        calc (B T p.2 - B p.1 p.2) ^ 2 ≤ (2 * Real.sqrt (pathSupSq B T p.2)) ^ 2 := h2
          _ = 4 * pathSupSq B T p.2 := by rw [mul_pow, Real.sq_sqrt hM_nn]; ring
      have hy : |φh p.1 p.2 * (B T p.2 - B p.1 p.2)| ≤
          (φh p.1 p.2) ^ 2 + (B T p.2 - B p.1 p.2) ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|φh p.1 p.2| - |B T p.2 - B p.1 p.2|), sq_abs (φh p.1 p.2),
          sq_abs (B T p.2 - B p.1 p.2)]
      linarith [hφ_sq_pt p.1 p.2]
    · have hz : φh p.1 p.2 = 0 := optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W (lt_of_not_ge hp) p.2
      rw [hz, zero_mul, abs_zero]
      positivity
  have hφ_lp {t : ℝ≥0} : MemLp (φh t) 2 Q := by
    have hsm : StronglyMeasurable (φh t) := (hφ_adp t).mono (ℱ.le t)
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    refine ((integrable_const (2 * K₁ ^ 2)).add (hsup.const_mul (2 * K₂ ^ 2))).mono'
      (hsm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hφ_sq_pt t ω
  have hfub₁ : (∫ ω, (∫ t in Ioc 0 T, (φh t ω) ^ 2 ∂nnvolume) ∂Q) =
      ∫ t in Ioc 0 T, (∫ ω, (φh t ω) ^ 2 ∂Q) ∂nnvolume :=
    (integral_integral_swap (f := fun t ω ↦ (φh t ω) ^ 2) hφsq_prod).symm
  have hfub₂ : (∫ ω, (∫ t in Ioc 0 T, φh t ω * (B T ω - B t ω) ∂nnvolume) ∂Q) =
      ∫ t in Ioc 0 T, (∫ ω, φh t ω * (B T ω - B t ω) ∂Q) ∂nnvolume :=
    (integral_integral_swap (f := fun t ω ↦ φh t ω * (B T ω - B t ω)) hcross_prod).symm
  have hV_sub_eq (ω : Ω) : Φ₀ * B T ω - Vh ω =
      (1 / (2 * δ)) * (∫ t in Ioc 0 T, (φh t ω) ^ 2 ∂nnvolume) -
        (∫ t in Ioc 0 T, φh t ω * (B T ω - B t ω) ∂nnvolume) := by
    have hS0 : S 0 ω = S₀ := ouStockPrice_zero μ S₀ W ω
    have hS_diff (t : ℝ≥0) : S T ω - S t ω = B T ω - B t ω := by
      dsimp only [B, S]; rw [ouCenteredPrice_apply, ouCenteredPrice_apply]; ring
    dsimp only [Vh]
    rw [portfolioWealth_apply, hS0]
    have hST0 : S T ω - S₀ = B T ω := (ouCenteredPrice_apply μ S₀ W T ω).symm
    have hcongr : (∫ t in Ioc 0 T, φh t ω * (S T ω - S t ω) ∂nnvolume) =
        ∫ t in Ioc 0 T, φh t ω * (B T ω - B t ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [hS_diff t]
    rw [hST0, hcongr]
    ring
  have hΦB_V_int : Integrable (fun ω ↦ Φ₀ * B T ω - Vh ω) Q :=
    ((hBT_lp.integrable one_le_two).const_mul Φ₀).sub hV_int
  have hV_int_eq : ∫ ω, (Φ₀ * B T ω - Vh ω) ∂Q =
      (1 / (2 * δ)) * (∫ t in Ioc 0 T, (∫ ω, (φh t ω) ^ 2 ∂Q) ∂nnvolume) -
        ∫ t in Ioc 0 T, (∫ ω, φh t ω * (B T ω - B t ω) ∂Q) ∂nnvolume := by
    have h1 : Integrable (fun ω ↦ (1 / (2 * δ)) * ∫ t in Ioc 0 T, (φh t ω) ^ 2 ∂nnvolume) Q :=
      (hφsq_prod.integral_prod_right).const_mul _
    have h2 : Integrable (fun ω ↦ ∫ t in Ioc 0 T, φh t ω * (B T ω - B t ω) ∂nnvolume) Q :=
      hcross_prod.integral_prod_right
    rw [show (fun ω ↦ Φ₀ * B T ω - Vh ω) = fun ω ↦
        (1 / (2 * δ)) * (∫ t in Ioc 0 T, (φh t ω) ^ 2 ∂nnvolume) -
          (∫ t in Ioc 0 T, φh t ω * (B T ω - B t ω) ∂nnvolume) from funext hV_sub_eq,
      integral_sub h1 h2, integral_const_mul, hfub₁, hfub₂]
  have hcross_ce (t : ℝ≥0) (ht : t ≤ T) :
      (∫ ω, φh t ω * (B T ω - B t ω) ∂Q) = ∫ ω, φh t ω * CE t ω ∂Q := by
    have hdiff_lp : MemLp (fun ω ↦ B T ω - B t ω) 2 Q :=
      hBT_lp.sub (memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl ht)
    have hce := ProbabilityTheory.integral_condExp_mul_eq (ℱ.le t) hdiff_lp hφ_lp
      (hφ_adp t).aestronglyMeasurable
    calc (∫ ω, φh t ω * (B T ω - B t ω) ∂Q)
        = ∫ ω, (B T ω - B t ω) * φh t ω ∂Q := by
          refine integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
      _ = ∫ ω, CE t ω * φh t ω ∂Q := hce.symm
      _ = ∫ ω, φh t ω * CE t ω ∂Q := by
          refine integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  have hI₂_rw : (∫ t in Ioc 0 T, (∫ ω, φh t ω * (B T ω - B t ω) ∂Q) ∂nnvolume) =
      ∫ t in Ioc 0 T, (∫ ω, φh t ω * CE t ω ∂Q) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hcross_ce t ht.2
  have hI₁_int : IntegrableOn (fun t ↦ ∫ ω, (φh t ω) ^ 2 ∂Q) (Ioc 0 T) nnvolume :=
    hφsq_prod.integral_prod_left
  have hI₂_int : IntegrableOn (fun t ↦ ∫ ω, φh t ω * CE t ω ∂Q) (Ioc 0 T) nnvolume :=
    IntegrableOn.congr_fun hcross_prod.integral_prod_left
      (fun t ht ↦ hcross_ce t ht.2) measurableSet_Ioc
  have hI₃_int : IntegrableOn (fun t ↦ ∫ ω, (CE t ω) ^ 2 ∂Q) (Ioc 0 T) nnvolume :=
    integrableOn_integral_sq_condExp_sub hW hWc μ S₀ T hQR hkl
  have hquad_collect :
      (1 / (2 * δ)) * (∫ t in Ioc 0 T, (∫ ω, (φh t ω) ^ 2 ∂Q) ∂nnvolume) -
          (∫ t in Ioc 0 T, (∫ ω, φh t ω * CE t ω ∂Q) ∂nnvolume) +
          (δ / 2) * (∫ t in Ioc 0 T, (∫ ω, (CE t ω) ^ 2 ∂Q) ∂nnvolume) =
        (1 / (2 * δ)) * ∫ t in Ioc 0 T, ∫ ω, (φh t ω - δ * CE t ω) ^ 2 ∂Q ∂nnvolume := by
    have hcongr_in : ∀ t ∈ Ioc 0 T,
        (∫ ω, (φh t ω) ^ 2 ∂Q) - 2 * δ * (∫ ω, φh t ω * CE t ω ∂Q) +
            δ ^ 2 * (∫ ω, (CE t ω) ^ 2 ∂Q) =
          ∫ ω, (φh t ω - δ * CE t ω) ^ 2 ∂Q := by
      intro t ht
      have hdiff_lp : MemLp (fun ω ↦ B T ω - B t ω) 2 Q :=
        hBT_lp.sub (memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl ht.2)
      have hCE_lp : MemLp (CE t) 2 Q := hdiff_lp.condExp one_le_two
      have h1 : Integrable (fun ω ↦ (φh t ω) ^ 2) Q := hφ_lp.integrable_sq
      have h2 : Integrable (fun ω ↦ 2 * δ * (φh t ω * CE t ω)) Q :=
        (hφ_lp.integrable_mul hCE_lp).const_mul (2 * δ)
      have h3 : Integrable (fun ω ↦ δ ^ 2 * (CE t ω) ^ 2) Q :=
        hCE_lp.integrable_sq.const_mul (δ ^ 2)
      symm
      calc ∫ ω, (φh t ω - δ * CE t ω) ^ 2 ∂Q
          = ∫ ω, ((φh t ω) ^ 2 - 2 * δ * (φh t ω * CE t ω) + δ ^ 2 * (CE t ω) ^ 2) ∂Q :=
            integral_congr_ae (.of_forall fun ω ↦ by ring)
        _ = (∫ ω, ((φh t ω) ^ 2 - 2 * δ * (φh t ω * CE t ω)) ∂Q) +
              ∫ ω, δ ^ 2 * (CE t ω) ^ 2 ∂Q :=
            integral_add (h1.sub h2) h3
        _ = (∫ ω, (φh t ω) ^ 2 ∂Q) - 2 * δ * (∫ ω, φh t ω * CE t ω ∂Q) +
              δ ^ 2 * (∫ ω, (CE t ω) ^ 2 ∂Q) := by
            rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]
    have hcomb : (∫ t in Ioc 0 T, (∫ ω, (φh t ω) ^ 2 ∂Q) ∂nnvolume) -
          2 * δ * (∫ t in Ioc 0 T, (∫ ω, φh t ω * CE t ω ∂Q) ∂nnvolume) +
          δ ^ 2 * (∫ t in Ioc 0 T, (∫ ω, (CE t ω) ^ 2 ∂Q) ∂nnvolume) =
        ∫ t in Ioc 0 T, ∫ ω, (φh t ω - δ * CE t ω) ^ 2 ∂Q ∂nnvolume := by
      symm
      calc ∫ t in Ioc 0 T, ∫ ω, (φh t ω - δ * CE t ω) ^ 2 ∂Q ∂nnvolume
          = ∫ t in Ioc 0 T, ((∫ ω, (φh t ω) ^ 2 ∂Q) - 2 * δ * (∫ ω, φh t ω * CE t ω ∂Q) +
              δ ^ 2 * (∫ ω, (CE t ω) ^ 2 ∂Q)) ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (hcongr_in t ht).symm
        _ = (∫ t in Ioc 0 T, ((∫ ω, (φh t ω) ^ 2 ∂Q) -
              2 * δ * (∫ ω, φh t ω * CE t ω ∂Q)) ∂nnvolume) +
              ∫ t in Ioc 0 T, δ ^ 2 * (∫ ω, (CE t ω) ^ 2 ∂Q) ∂nnvolume :=
            integral_add (hI₁_int.sub (hI₂_int.const_mul _)) (hI₃_int.const_mul _)
        _ = (∫ t in Ioc 0 T, (∫ ω, (φh t ω) ^ 2 ∂Q) ∂nnvolume) -
              2 * δ * (∫ t in Ioc 0 T, (∫ ω, φh t ω * CE t ω ∂Q) ∂nnvolume) +
              δ ^ 2 * (∫ t in Ioc 0 T, (∫ ω, (CE t ω) ^ 2 ∂Q) ∂nnvolume) := by
            rw [integral_sub hI₁_int (hI₂_int.const_mul _),
              integral_const_mul, integral_const_mul]
    rw [← hcomb]
    field_simp [hδ.ne']
  have hobj_split : (∫ ω, Φ₀ * B T ω - X ω + llr Q R ω ∂Q) =
      (∫ ω, llr Q Qhat ω ∂Q) + C₀ + ∫ ω, (Φ₀ * B T ω - Vh ω) ∂Q := by
    have hae : (fun ω ↦ Φ₀ * B T ω - X ω + llr Q R ω) =ᵐ[Q]
        fun ω ↦ llr Q Qhat ω + C₀ + (Φ₀ * B T ω - Vh ω) := by
      filter_upwards [llr_sub_optimalDualMeasure_ae_eq hW hWc hδ Φ₀ μ S₀ T hQR] with ω hω
      dsimp only [C₀, X, Vh, R, Qhat] at hω ⊢
      linarith
    calc ∫ ω, Φ₀ * B T ω - X ω + llr Q R ω ∂Q
        = ∫ ω, (llr Q Qhat ω + C₀) + (Φ₀ * B T ω - Vh ω) ∂Q := integral_congr_ae hae
      _ = (∫ ω, llr Q Qhat ω + C₀ ∂Q) + ∫ ω, (Φ₀ * B T ω - Vh ω) ∂Q :=
          integral_add (hllr_QQhat_int.add (integrable_const C₀)) hΦB_V_int
      _ = (∫ ω, llr Q Qhat ω ∂Q) + C₀ + ∫ ω, (Φ₀ * B T ω - Vh ω) ∂Q := by
          rw [integral_add hllr_QQhat_int (integrable_const C₀), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
  have hkl_eq : (klDiv Q Qhat).toReal = ∫ ω, llr Q Qhat ω ∂Q :=
    toReal_klDiv_of_measure_eq hQQhat (by simp only [measure_univ])
  rw [dualObjective_apply]
  change (∫ ω, Φ₀ * B T ω - X ω + llr Q R ω ∂Q) +
      (δ / 2) * (∫ t in Ioc 0 T, (∫ ω, (CE t ω) ^ 2 ∂Q) ∂nnvolume) - C₀ = _
  rw [hobj_split, hV_int_eq, hI₂_rw, ← hkl_eq]
  linarith [hquad_collect]

end QuadraticCompletion

/-! ### 4. Dual Optimality, Uniqueness, and Infimum Evaluation -/

section DualOptimalityMain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `optimalDualMeasure` belongs to the dual admissible measure class `IsDualAdmissibleMeasure`
(`0 < δ`). -/
theorem isDualAdmissibleMeasure_optimalDualMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    IsDualAdmissibleMeasure hW μ S₀ T (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let R := refMeasure hW μ S₀ T
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hQhat_prob : IsProbabilityMeasure Qhat :=
    isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQhatP : Qhat ≪ P := optimalDualMeasure_absolutelyContinuous hW δ Φ₀ μ S₀ T
  have hPQhat : P ≪ Qhat := absolutelyContinuous_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQhatR : Qhat ≪ R := hQhatP.trans (absolutelyContinuous_refMeasure hW hWc μ S₀ T)
  have hRQhat : R ≪ Qhat := (refMeasure_absolutelyContinuous hW μ S₀ T).trans hPQhat
  have hV_int : Integrable (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
      (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) Qhat :=
    integrable_portfolioWealth_optimal_optimalDual hW hWc hδ Φ₀ μ S₀ T
  have hX_int : Integrable (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) Qhat :=
    integrable_ouLogDensityPathwise_optimalDual hW hWc hδ Φ₀ μ S₀ T
  have hae : llr Qhat R =ᵐ[Qhat] fun ω ↦ optimalCertaintyEquivalent δ Φ₀ μ S₀ T -
      portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω +
      ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω := by
    filter_upwards [llr_sub_ouLogDensityPathwise_ae_eq hW hWc μ S₀ T hQhatP,
      hQhatP.ae_eq (llr_optimalDualMeasure_ae_eq hW hWc hδ Φ₀ μ S₀ T)] with ω h1 h2
    linarith
  have hllr_int : Integrable (llr Qhat R) Qhat :=
    (((integrable_const _).sub hV_int).add hX_int).congr hae.symm
  exact ⟨hQhat_prob, hQhatR, hRQhat, klDiv_ne_top hQhatR hllr_int⟩

/-- Lower bound `optimalCertaintyEquivalent ≤ dualObjective` for any probability measure
`Q ≪ refMeasure` with `klDiv Q (refMeasure hW μ S₀ T) ≠ ∞` (`0 < δ`). -/
theorem optimalCertaintyEquivalent_le_dualObjective_of_klDiv_ne_top {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQR : Q ≪ refMeasure hW μ S₀ T) (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) :
    optimalCertaintyEquivalent δ Φ₀ μ S₀ T ≤ dualObjective δ Φ₀ μ S₀ hW T Q := by
  have hgap := dualObjective_sub_optimalCertaintyEquivalent hW hWc hδ Φ₀ μ S₀ T hQR hkl
  have hkl_nn : 0 ≤ (klDiv Q (optimalDualMeasure δ Φ₀ μ S₀ hW T)).toReal :=
    ENNReal.toReal_nonneg
  have hint_nn : 0 ≤ (1 / (2 * δ)) * ∫ t in Ioc 0 T,
      ∫ ω, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω -
        δ * Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' -
          ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2 ∂Q ∂nnvolume :=
    mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- Lower bound `optimalCertaintyEquivalent ≤ dualObjective` for every dual admissible measure
`Q ∈ IsDualAdmissibleMeasure hW μ S₀ T` (`0 < δ`). -/
theorem optimalCertaintyEquivalent_le_dualObjective {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {Q : Measure Ω}
    (hQ : IsDualAdmissibleMeasure hW μ S₀ T Q) :
    optimalCertaintyEquivalent δ Φ₀ μ S₀ T ≤ dualObjective δ Φ₀ μ S₀ hW T Q := by
  have := hQ.1
  exact optimalCertaintyEquivalent_le_dualObjective_of_klDiv_ne_top hW hWc hδ Φ₀ μ S₀ T
    hQ.2.1 hQ.2.2.2

/-- Attainment of the dual infimum at `optimalDualMeasure` (`0 < δ`):
`dualObjective δ Φ₀ μ S₀ hW T (optimalDualMeasure ...) = optimalCertaintyEquivalent δ Φ₀ μ S₀ T`.
-/
theorem dualObjective_optimalDualMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    dualObjective δ Φ₀ μ S₀ hW T (optimalDualMeasure δ Φ₀ μ S₀ hW T) =
      optimalCertaintyEquivalent δ Φ₀ μ S₀ T := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have hQhat := isDualAdmissibleMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have : IsProbabilityMeasure Qhat := hQhat.1
  have hgap := dualObjective_sub_optimalCertaintyEquivalent hW hWc hδ Φ₀ μ S₀ T
    hQhat.2.1 hQhat.2.2.2
  have hzero : ∫ t in Ioc 0 T, ∫ ω, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω -
      δ * Qhat[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' -
        ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2 ∂Qhat ∂nnvolume = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hae := (optimalFeedbackStrategy_ae_eq_condExp_optimalDualMeasure hW hWc hδ Φ₀ μ S₀
      ht.2).1
    have hae_sq : (fun ω ↦ (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω -
        δ * Qhat[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' -
          ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2) =ᵐ[Qhat] 0 := by
      filter_upwards [hae] with ω hω
      rw [Pi.zero_apply, hω, sub_self, sq, mul_zero]
    exact (integral_congr_ae hae_sq).trans (integral_zero _ _)
  rw [klDiv_self, ENNReal.toReal_zero, hzero, mul_zero, add_zero] at hgap
  exact sub_eq_zero.mp hgap

/-- Uniqueness of the dual minimizer (`0 < δ`): any finite-entropy probability measure
`Q ≪ refMeasure` achieving `dualObjective ... Q = optimalCertaintyEquivalent ...` equals
`optimalDualMeasure`. -/
theorem eq_optimalDualMeasure_of_dualObjective_eq_of_klDiv_ne_top {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQR : Q ≪ refMeasure hW μ S₀ T) (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞)
    (heq : dualObjective δ Φ₀ μ S₀ hW T Q = optimalCertaintyEquivalent δ Φ₀ μ S₀ T) :
    Q = optimalDualMeasure δ Φ₀ μ S₀ hW T := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hgap := dualObjective_sub_optimalCertaintyEquivalent hW hWc hδ Φ₀ μ S₀ T hQR hkl
  have hkl_ne_top :=
    (integrable_llr_optimalDualMeasure_of_klDiv_ne_top hW hWc hδ Φ₀ μ S₀ T hQR hkl).2
  have hint_nn : 0 ≤ (1 / (2 * δ)) * ∫ t in Ioc 0 T,
      ∫ ω, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω -
        δ * Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' -
          ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2 ∂Q ∂nnvolume :=
    mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hkl_nn : 0 ≤ (klDiv Q Qhat).toReal := ENNReal.toReal_nonneg
  have hkl_toReal_zero : (klDiv Q Qhat).toReal = 0 := by
    dsimp only [Qhat]; linarith
  have hkl_zero : klDiv Q Qhat = 0 := by
    have hiff := ENNReal.toReal_eq_zero_iff (klDiv Q Qhat)
    rcases hiff.mp hkl_toReal_zero with h | h
    · exact h
    · exact absurd h hkl_ne_top
  exact klDiv_eq_zero_iff.mp hkl_zero

/-- Uniqueness of the dual minimizer in `IsDualAdmissibleMeasure` (`0 < δ`): any
`Q ∈ IsDualAdmissibleMeasure hW μ S₀ T` with
`dualObjective ... Q = optimalCertaintyEquivalent ...` equals `optimalDualMeasure`. -/
theorem eq_optimalDualMeasure_of_dualObjective_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {Q : Measure Ω}
    (hQ : IsDualAdmissibleMeasure hW μ S₀ T Q)
    (heq : dualObjective δ Φ₀ μ S₀ hW T Q = optimalCertaintyEquivalent δ Φ₀ μ S₀ T) :
    Q = optimalDualMeasure δ Φ₀ μ S₀ hW T := by
  have := hQ.1
  exact eq_optimalDualMeasure_of_dualObjective_eq_of_klDiv_ne_top hW hWc hδ Φ₀ μ S₀ T
    hQ.2.1 hQ.2.2.2 heq

/-- Exact evaluation of the dual infimum in `\eqref{duality}` (`0 < δ`):
$$\inf_{Q \in \mathcal{Q}} J_{\mathrm{dual}}(Q) = C_0.$$ -/
theorem sInf_dualObjective_eq_optimalCertaintyEquivalent {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    sInf (dualObjective δ Φ₀ μ S₀ hW T '' {Q | IsDualAdmissibleMeasure hW μ S₀ T Q}) =
      optimalCertaintyEquivalent δ Φ₀ μ S₀ T := by
  let S_set : Set ℝ :=
    dualObjective δ Φ₀ μ S₀ hW T '' {Q | IsDualAdmissibleMeasure hW μ S₀ T Q}
  have hQhat := isDualAdmissibleMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hmem : optimalCertaintyEquivalent δ Φ₀ μ S₀ T ∈ S_set :=
    ⟨optimalDualMeasure δ Φ₀ μ S₀ hW T, hQhat,
      dualObjective_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T⟩
  have hbdd : BddBelow S_set := ⟨optimalCertaintyEquivalent δ Φ₀ μ S₀ T, by
    rintro y ⟨Q, hQ, rfl⟩
    exact optimalCertaintyEquivalent_le_dualObjective hW hWc hδ Φ₀ μ S₀ T hQ⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨_, hmem⟩ fun y ⟨Q, hQ, hy⟩ ↦
    hy ▸ optimalCertaintyEquivalent_le_dualObjective hW hWc hδ Φ₀ μ S₀ T hQ)

end DualOptimalityMain

end Papers.arxiv_2509_25472

end
