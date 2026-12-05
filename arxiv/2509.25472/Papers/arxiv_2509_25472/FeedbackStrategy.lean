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

public import Papers.arxiv_2509_25472.HitsudaGirsanov
public import Papers.arxiv_2509_25472.RiccatiHJB

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.Progressive

/-!
# Explicit Linear Feedback Strategy, ODE Characterization, and Linear Growth Bounds

This module constructs the explicit linear feedback hedging strategy $(\hat{\phi}, \hat{\Phi})$,
the optimal certainty equivalent $C_0$, and the Riccati–Girsanov dual density drift $\hat{G}$ for
exponential hedging of an Ornstein–Uhlenbeck asset under linear temporary price impact, and proves
sample-path continuity, the exact feedback ODE identity (`\eqref{port}`), strong adaptedness,
admissibility in $\mathcal{A}$, and pathwise linear growth bounds.

## Main declarations

* `Papers.«arxiv-2509.25472».optimalSharePosition`,
  `Papers.«arxiv-2509.25472».optimalFeedbackStrategy`: explicit linear feedback share position
  $\hat{\Phi}_t$ and trading rate $\hat{\phi}_t$ matching `feedbackRate` on $[0, T)$ and
  vanishing for $t \ge T$.
* `Papers.«arxiv-2509.25472».optimalCertaintyEquivalent`,
  `Papers.«arxiv-2509.25472».dualDensityDrift`: optimal certainty equivalent $C_0$ and dual
  change-of-measure Girsanov drift $\hat{G}_t = P_{11}(\delta, T - t)(\mu - S_t) +
  (P_{12}(\delta, T - t) - 1)\hat{\Phi}_t$.
* `Papers.«arxiv-2509.25472».optimalFeedbackStrategy_eq_feedbackRate`,
  `Papers.«arxiv-2509.25472».isAdmissibleStrategy_optimalFeedbackStrategy`,
  `Papers.«arxiv-2509.25472».exists_linear_bound_optimalSharePosition`,
  `Papers.«arxiv-2509.25472».exists_linear_bound_dualDensityDrift`: feedback ODE identity,
  admissibility, and pathwise supremum-square linear growth estimates.

## Source correspondence

* Section 1, Theorem 1.1 (`\label{thm1.1}`), `\eqref{port}`, and Section 2 of
  `arxiv.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Measurability and Interval-Integral Helpers -/

section MeasureAndIntegralHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_local (t : ℝ≥0) (f : ℝ → ℝ) :
    (∫ s in Ioc 0 t, f (s : ℝ) ∂nnvolume) = ∫ u in (0 : ℝ)..(t : ℝ), f u := by
  have hsub : Set.Ici (0 : ℝ) ∩ Set.Ioc (0 : ℝ) t = Set.Ioc (0 : ℝ) t :=
    Set.inter_eq_right.mpr fun u (hu : u ∈ Set.Ioc (0 : ℝ) t) ↦ Set.mem_Ici.mpr hu.1.le
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) t) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, hsub]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) t) volume
  · rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot : ¬ IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 t) nnvolume := fun h ↦
      hint (by
        rw [IntegrableOn, ← hmap]
        exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr h)
    rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_undef hnot, integral_undef hint]

private lemma stronglyAdapted_integral_Ioc_min {ℱ : Filtration ℝ≥0 mΩ}
    {f : ℝ≥0 → Ω → ℝ} (hf_adp : StronglyAdapted ℱ f)
    (hf_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ f t ω) (T : ℝ≥0) :
    StronglyAdapted ℱ (fun t ω ↦ ∫ s in Ioc 0 (min t T), f s ω ∂nnvolume) := by
  have hprog : IsStronglyProgressive ℱ f :=
    hf_adp.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hf_cont ω).isRightContinuous
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hsm_sub : StronglyMeasurable (fun p : Iic t × Ω ↦ f p.1 p.2) := hprog t
  let ν : Measure (Iic t) := (nnvolume.restrict (Ioc 0 (min t T))).comap Subtype.val
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have hm := MeasurableEmbedding.subtype_coe (measurableSet_Iic (a := t))
    dsimp only [ν]
    rw [hm.comap_apply, Set.image_univ, Subtype.range_coe]
    calc (nnvolume.restrict (Ioc 0 (min t T))) (Iic t)
        ≤ (nnvolume.restrict (Ioc 0 (min t T))) univ := measure_mono (subset_univ _)
      _ = nnvolume (Ioc 0 (min t T)) := Measure.restrict_apply_univ _
      _ < ∞ := by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
  have hsm_int : StronglyMeasurable (fun ω ↦ ∫ p : Iic t, f p.1 ω ∂ν) :=
    hsm_sub.integral_prod_left
  have heq : (fun ω ↦ ∫ p : Iic t, f p.1 ω ∂ν) =
      fun ω ↦ ∫ s in Ioc 0 (min t T), f s ω ∂nnvolume := by
    ext ω
    have hm := MeasurableEmbedding.subtype_coe (measurableSet_Iic (a := t))
    have hsub : Ioc 0 (min t T) ⊆ Iic t := fun s hs ↦ hs.2.trans (min_le_left t T)
    have hmap : ν.map Subtype.val = nnvolume.restrict (Ioc 0 (min t T)) := by
      dsimp only [ν]
      rw [hm.map_comap, Subtype.range_coe, Measure.restrict_restrict measurableSet_Iic,
        inter_eq_right.mpr hsub]
    have hf_aem : AEStronglyMeasurable (fun s : ℝ≥0 ↦ f s ω) (ν.map Subtype.val) := by
      rw [hmap]
      exact (hf_cont ω).measurable.aestronglyMeasurable
    rw [← hmap, integral_map hm.measurable.aemeasurable hf_aem]
  dsimp only
  exact heq ▸ hsm_int

end MeasureAndIntegralHelpers

/-! ### 2. Explicit Linear Feedback Strategy, ODE Solution, and Admissibility -/

section FeedbackStrategyDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Explicit solution $\hat{\Phi}_t(\omega)$ to the linear feedback ODE
$\dot{\hat{\Phi}}_t = \delta P_{12}(\delta, T - t)(\mu - S_t)
+ \delta P_{22}(\delta, T - t)\hat{\Phi}_t$
with initial condition $\hat{\Phi}_0 = \Phi_0$, stopped at maturity $T$. -/
def optimalSharePosition (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  let r : ℝ := ((min t T : ℝ≥0) : ℝ)
  Real.exp (∫ s in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - s)) *
    (Φ₀ + ∫ s in (0 : ℝ)..r,
      Real.exp (-∫ u in (0 : ℝ)..s, δ * riccatiP22 δ ((T : ℝ) - u)) *
        (δ * riccatiP12 δ ((T : ℝ) - s) * (μ - ouStockPrice μ S₀ W s.toNNReal ω)))

/-- Unfolding equation for `optimalSharePosition`. -/
theorem optimalSharePosition_def (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    optimalSharePosition δ Φ₀ μ S₀ W T = fun t ω ↦
      let r : ℝ := ((min t T : ℝ≥0) : ℝ)
      Real.exp (∫ s in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - s)) *
        (Φ₀ + ∫ s in (0 : ℝ)..r,
          Real.exp (-∫ u in (0 : ℝ)..s, δ * riccatiP22 δ ((T : ℝ) - u)) *
            (δ * riccatiP12 δ ((T : ℝ) - s) *
              (μ - ouStockPrice μ S₀ W s.toNNReal ω))) := by
  rfl

/-- Pointwise evaluation rule for `optimalSharePosition`. -/
@[simp, grind =]
theorem optimalSharePosition_apply (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    optimalSharePosition δ Φ₀ μ S₀ W T t ω =
      let r : ℝ := ((min t T : ℝ≥0) : ℝ)
      Real.exp (∫ s in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - s)) *
        (Φ₀ + ∫ s in (0 : ℝ)..r,
          Real.exp (-∫ u in (0 : ℝ)..s, δ * riccatiP22 δ ((T : ℝ) - u)) *
            (δ * riccatiP12 δ ((T : ℝ) - s) *
              (μ - ouStockPrice μ S₀ W s.toNNReal ω))) := by
  rfl

/-- Initial share condition `optimalSharePosition δ Φ₀ μ S₀ W T 0 ω = Φ₀`. -/
theorem optimalSharePosition_zero (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    optimalSharePosition δ Φ₀ μ S₀ W T 0 ω = Φ₀ := by
  simp [optimalSharePosition_apply]

/-- Stopped constancy
`optimalSharePosition δ Φ₀ μ S₀ W T t ω = optimalSharePosition ... (min t T) ω`. -/
theorem optimalSharePosition_eq_min (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    optimalSharePosition δ Φ₀ μ S₀ W T t ω =
      optimalSharePosition δ Φ₀ μ S₀ W T (min t T) ω := by
  rw [optimalSharePosition_apply, optimalSharePosition_apply]
  simp only [min_assoc, min_self]

/-- Optimal linear feedback trading rate $\hat{\phi}_t(\omega)$ on $\mathbb{R}_{\ge 0}$, given by
$\delta\bigl(P_{12}(\delta, T - t)(\mu - S_t) + P_{22}(\delta, T - t)\hat{\Phi}_t\bigr)$ for
$t \le T$ and $0$ for $t > T$. -/
def optimalFeedbackStrategy (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ T then
    δ * (riccatiP12 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
      riccatiP22 δ ((T : ℝ) - (t : ℝ)) * optimalSharePosition δ Φ₀ μ S₀ W T t ω)
  else 0

/-- Unfolding equation for `optimalFeedbackStrategy`. -/
theorem optimalFeedbackStrategy_def (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    optimalFeedbackStrategy δ Φ₀ μ S₀ W T = fun t ω ↦
      if t ≤ T then
        δ * (riccatiP12 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
          riccatiP22 δ ((T : ℝ) - (t : ℝ)) * optimalSharePosition δ Φ₀ μ S₀ W T t ω)
      else 0 := by
  rfl

/-- Pointwise evaluation rule for `optimalFeedbackStrategy`. -/
@[simp, grind =]
theorem optimalFeedbackStrategy_apply (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω =
      if t ≤ T then
        δ * (riccatiP12 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
          riccatiP22 δ ((T : ℝ) - (t : ℝ)) * optimalSharePosition δ Φ₀ μ S₀ W T t ω)
      else 0 := by
  rfl

/-- At maturity $t = T$, the optimal feedback trading rate vanishes: $\hat{\phi}_T(\omega) = 0$. -/
theorem optimalFeedbackStrategy_at_maturity (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) :
    optimalFeedbackStrategy δ Φ₀ μ S₀ W T T ω = 0 := by
  rw [optimalFeedbackStrategy_apply, ite_eq_left le_rfl, sub_self,
    riccatiP12_zero, riccatiP22_zero]
  ring

/-- After maturity $t > T$, `optimalFeedbackStrategy` vanishes identically. -/
theorem optimalFeedbackStrategy_of_gt (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) {T t : ℝ≥0}
    (ht : T < t) (ω : Ω) :
    optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω = 0 := by
  rw [optimalFeedbackStrategy_apply, ite_eq_right (not_le_of_gt ht)]

/-- Optimal certainty equivalent $C_0 = q(\delta, T, \mu - S_0, \Phi_0) +
\frac{1}{2}\int_0^T \mathcal{V}(\delta, t)\,\mathrm{d}t$. -/
def optimalCertaintyEquivalent (δ Φ₀ μ S₀ : ℝ) (T : ℝ≥0) : ℝ :=
  riccatiQuadForm δ T (μ - S₀) Φ₀ + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t

/-- Unfolding equation for `optimalCertaintyEquivalent`. -/
theorem optimalCertaintyEquivalent_def (δ Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    optimalCertaintyEquivalent δ Φ₀ μ S₀ T =
      riccatiQuadForm δ T (μ - S₀) Φ₀ +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t := by
  rfl

/-- Pointwise evaluation rule for `optimalCertaintyEquivalent`. -/
@[simp, grind =]
theorem optimalCertaintyEquivalent_apply (δ Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    optimalCertaintyEquivalent δ Φ₀ μ S₀ T =
      riccatiQuadForm δ T (μ - S₀) Φ₀ +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t := by
  rfl

/-- At initial share position $\Phi_0 = 0$, the certainty equivalent simplifies to
$\frac{1}{2}\mathcal{V}(\delta, T)(\mu - S_0)^2 +
\frac{1}{2}\int_0^T \mathcal{V}(\delta, t)\,\mathrm{d}t$, matching `\eqref{value}`. -/
theorem optimalCertaintyEquivalent_zero (δ μ S₀ : ℝ) (T : ℝ≥0) :
    optimalCertaintyEquivalent δ 0 μ S₀ T =
      (1 / 2 : ℝ) * hedgingValueKernel δ T * (μ - S₀) ^ 2 +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t := by
  rw [optimalCertaintyEquivalent_def, riccatiQuadForm_def, riccatiP11_def]
  ring

/-- Dual change-of-measure Girsanov drift $\hat{G}_t(\omega) =
q_y(\delta, T - t, \mu - S_t, \hat{\Phi}_t) - \hat{\Phi}_t$ for $t \le T$ and $0$ for $t > T$. -/
def dualDensityDrift (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ T then
    riccatiP11 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
      (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) * optimalSharePosition δ Φ₀ μ S₀ W T t ω
  else 0

/-- Unfolding equation for `dualDensityDrift`. -/
theorem dualDensityDrift_def (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    dualDensityDrift δ Φ₀ μ S₀ W T = fun t ω ↦
      if t ≤ T then
        riccatiP11 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
          (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) * optimalSharePosition δ Φ₀ μ S₀ W T t ω
      else 0 := by
  rfl

/-- Pointwise evaluation rule for `dualDensityDrift`. -/
@[simp, grind =]
theorem dualDensityDrift_apply (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    dualDensityDrift δ Φ₀ μ S₀ W T t ω =
      if t ≤ T then
        riccatiP11 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
          (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) * optimalSharePosition δ Φ₀ μ S₀ W T t ω
      else 0 := by
  rfl

private lemma continuous_riccatiP11_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP11 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP12_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP12 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP22_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP22 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP22 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private noncomputable def sharePositionReal (δ Φ₀ μ S₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (r : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..r, δ * riccatiP22 δ (max 0 ((T : ℝ) - s))) *
    (Φ₀ + ∫ s in (0 : ℝ)..r,
      Real.exp (-∫ u in (0 : ℝ)..s, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))) *
        (δ * riccatiP12 δ (max 0 ((T : ℝ) - s)) * (μ - ouStockPrice μ S₀ W s.toNNReal ω)))

private lemma sharePositionReal_eq {δ : ℝ} (Φ₀ μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0}
    (ht : t ≤ T) (ω : Ω) :
    sharePositionReal δ Φ₀ μ S₀ W T ω (t : ℝ) = optimalSharePosition δ Φ₀ μ S₀ W T t ω := by
  have hmax (s : ℝ) (hs : s ∈ uIcc 0 (t : ℝ)) : max 0 ((T : ℝ) - s) = (T : ℝ) - s := by
    rw [uIcc_of_le t.coe_nonneg] at hs
    exact max_eq_right (sub_nonneg.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht)))
  have h1 : (∫ s in (0 : ℝ)..(t : ℝ), δ * riccatiP22 δ (max 0 ((T : ℝ) - s))) =
      ∫ s in (0 : ℝ)..(t : ℝ), δ * riccatiP22 δ ((T : ℝ) - s) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [hmax s hs]
  have h2 : (∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (-∫ u in (0 : ℝ)..s, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))) *
        (δ * riccatiP12 δ (max 0 ((T : ℝ) - s)) * (μ - ouStockPrice μ S₀ W s.toNNReal ω))) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-∫ u in (0 : ℝ)..s, δ * riccatiP22 δ ((T : ℝ) - u)) *
          (δ * riccatiP12 δ ((T : ℝ) - s) * (μ - ouStockPrice μ S₀ W s.toNNReal ω)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hus : ∫ u in (0 : ℝ)..s, δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) =
        ∫ u in (0 : ℝ)..s, δ * riccatiP22 δ ((T : ℝ) - u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs.1] at hu
      have huT : u ≤ (T : ℝ) := hu.2.trans (hs.2.trans (NNReal.coe_le_coe.mpr ht))
      rw [max_eq_right (sub_nonneg.mpr huT)]
    rw [hus, hmax s (by rw [uIcc_of_le t.coe_nonneg]; exact hs)]
  dsimp only [sharePositionReal]
  rw [h1, h2, optimalSharePosition_apply]
  simp [min_eq_left ht]

private lemma hasDerivAt_sharePositionReal {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) :
    HasDerivAt (sharePositionReal δ Φ₀ μ S₀ W T ω)
      (δ * (riccatiP12 δ ((T : ℝ) - r) * (μ - ouStockPrice μ S₀ W r.toNNReal ω) +
        riccatiP22 δ ((T : ℝ) - r) * sharePositionReal δ Φ₀ μ S₀ W T ω r)) r := by
  let g₂₂ : ℝ → ℝ := fun s ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - s))
  let g₁₂ : ℝ → ℝ := fun s ↦ δ * riccatiP12 δ (max 0 ((T : ℝ) - s))
  let Y : ℝ → ℝ := fun s ↦ μ - ouStockPrice μ S₀ W s.toNNReal ω
  have hg₂₂_cont : Continuous g₂₂ := continuous_const.mul (continuous_riccatiP22_cut hδ T)
  have hg₁₂_cont : Continuous g₁₂ := continuous_const.mul (continuous_riccatiP12_cut hδ T)
  have hY_cont : Continuous Y :=
    continuous_const.sub ((continuous_ouStockPrice μ S₀ hWc).comp continuous_real_toNNReal)
  let I : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g₂₂ s
  have hI_deriv (x : ℝ) : HasDerivAt I (g₂₂ x) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hg₂₂_cont.intervalIntegrable 0 x)
      (hg₂₂_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg₂₂_cont.continuousAt).hasDerivAt
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun x ↦
    (hI_deriv x).continuousAt
  let h : ℝ → ℝ := fun s ↦ Real.exp (-I s) * (g₁₂ s * Y s)
  have hh_cont : Continuous h := (Real.continuous_exp.comp hI_cont.neg).mul (hg₁₂_cont.mul hY_cont)
  let J : ℝ → ℝ := fun x ↦ Φ₀ + ∫ s in (0 : ℝ)..x, h s
  have hJ_deriv (x : ℝ) : HasDerivAt J (h x) x :=
    ((intervalIntegral.integral_hasStrictDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hh_cont.continuousAt).hasDerivAt).const_add Φ₀
  have hE_deriv (x : ℝ) : HasDerivAt (fun u ↦ Real.exp (I u)) (Real.exp (I x) * g₂₂ x) x :=
    (hI_deriv x).exp
  have hprod := (hE_deriv r).mul (hJ_deriv r)
  change HasDerivAt (sharePositionReal δ Φ₀ μ S₀ W T ω)
    (Real.exp (I r) * g₂₂ r * J r + Real.exp (I r) * h r) r at hprod
  refine hprod.congr_deriv ?_
  have hrT : max 0 ((T : ℝ) - r) = (T : ℝ) - r := max_eq_right (sub_nonneg.mpr hr.2)
  have hexp_cancel : Real.exp (I r) * Real.exp (-I r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp [g₂₂, h, g₁₂, Y]
  rw [hrT]
  change (Real.exp (I r) * (δ * riccatiP22 δ ((T : ℝ) - r))) * J r +
    Real.exp (I r) * (Real.exp (-I r) * (δ * riccatiP12 δ ((T : ℝ) - r) *
      (μ - ouStockPrice μ S₀ W r.toNNReal ω))) = _
  calc (Real.exp (I r) * (δ * riccatiP22 δ ((T : ℝ) - r))) * J r +
        Real.exp (I r) * (Real.exp (-I r) * (δ * riccatiP12 δ ((T : ℝ) - r) *
          (μ - ouStockPrice μ S₀ W r.toNNReal ω)))
      = δ * riccatiP22 δ ((T : ℝ) - r) * (Real.exp (I r) * J r) +
          (Real.exp (I r) * Real.exp (-I r)) * (δ * riccatiP12 δ ((T : ℝ) - r) *
            (μ - ouStockPrice μ S₀ W r.toNNReal ω)) := by ring
    _ = δ * (riccatiP12 δ ((T : ℝ) - r) * (μ - ouStockPrice μ S₀ W r.toNNReal ω) +
          riccatiP22 δ ((T : ℝ) - r) * sharePositionReal δ Φ₀ μ S₀ W T ω r) := by
        have hS : Real.exp (I r) * J r = sharePositionReal δ Φ₀ μ S₀ W T ω r := rfl
        rw [hexp_cancel, one_mul, hS]
        ring

/-- Sample-path continuity of `t ↦ optimalSharePosition δ Φ₀ μ S₀ W T t ω` on $\mathbb{R}_{\ge 0}$
along any continuous trajectory of $W$ (`0 < δ`). -/
theorem continuous_optimalSharePosition {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) :
    Continuous fun t : ℝ≥0 ↦ optimalSharePosition δ Φ₀ μ S₀ W T t ω := by
  let g₂₂ : ℝ → ℝ := fun s ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - s))
  let g₁₂ : ℝ → ℝ := fun s ↦ δ * riccatiP12 δ (max 0 ((T : ℝ) - s))
  let Y : ℝ → ℝ := fun s ↦ μ - ouStockPrice μ S₀ W s.toNNReal ω
  have hg₂₂_cont : Continuous g₂₂ := continuous_const.mul (continuous_riccatiP22_cut hδ T)
  have hg₁₂_cont : Continuous g₁₂ := continuous_const.mul (continuous_riccatiP12_cut hδ T)
  have hY_cont : Continuous Y :=
    continuous_const.sub ((continuous_ouStockPrice μ S₀ hWc).comp continuous_real_toNNReal)
  let I : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g₂₂ s
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun x ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hg₂₂_cont.intervalIntegrable 0 x)
      (hg₂₂_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hg₂₂_cont.continuousAt).hasDerivAt.continuousAt
  let h : ℝ → ℝ := fun s ↦ Real.exp (-I s) * (g₁₂ s * Y s)
  have hh_cont : Continuous h := (Real.continuous_exp.comp hI_cont.neg).mul (hg₁₂_cont.mul hY_cont)
  let J : ℝ → ℝ := fun x ↦ Φ₀ + ∫ s in (0 : ℝ)..x, h s
  have hJ_cont : Continuous J := continuous_iff_continuousAt.mpr fun x ↦
    ((intervalIntegral.integral_hasStrictDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hh_cont.continuousAt).hasDerivAt.const_add Φ₀).continuousAt
  have hreal : Continuous (sharePositionReal δ Φ₀ μ S₀ W T ω) :=
    (Real.continuous_exp.comp hI_cont).mul hJ_cont
  have hcomp : Continuous fun t : ℝ≥0 ↦ sharePositionReal δ Φ₀ μ S₀ W T ω ((min t T : ℝ≥0) : ℝ) :=
    hreal.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  refine hcomp.congr fun t ↦ ?_
  rw [sharePositionReal_eq Φ₀ μ S₀ (min_le_right t T) ω, ← optimalSharePosition_eq_min]

/-- Sample-path continuity of `t ↦ optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω` on
$\mathbb{R}_{\ge 0}$ along any continuous trajectory of $W$ (`0 < δ`). -/
theorem continuous_optimalFeedbackStrategy {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) :
    Continuous fun t : ℝ≥0 ↦ optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω := by
  let g : ℝ≥0 → ℝ := fun t ↦ δ *
    (riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) * (μ - ouStockPrice μ S₀ W t ω) +
      riccatiP22 δ (max 0 ((T : ℝ) - (t : ℝ))) * optimalSharePosition δ Φ₀ μ S₀ W T t ω)
  have hg_cont : Continuous g := by
    refine continuous_const.mul (((((continuous_riccatiP12_cut hδ T).comp
      NNReal.continuous_coe).mul (continuous_const.sub (continuous_ouStockPrice μ S₀ hWc)))).add
        (((continuous_riccatiP22_cut hδ T).comp NNReal.continuous_coe).mul
          (continuous_optimalSharePosition hδ Φ₀ μ S₀ hWc)))
  have hg_zero : g T = 0 := by
    dsimp only [g]
    rw [sub_self, max_self, riccatiP12_zero, riccatiP22_zero]
    ring
  have heq : (fun t : ℝ≥0 ↦ optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω) =
      fun t : ℝ≥0 ↦ if t ≤ T then g t else 0 := by
    ext t
    rw [optimalFeedbackStrategy_apply]
    split_ifs with h
    · dsimp [g]; rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    · rfl
  rw [heq]
  exact hg_cont.if_le continuous_const continuous_id continuous_const fun t ht ↦ by
    rw [ht, hg_zero]

/-- Exact share-position integral identity: for all `t ≤ T` and continuous `W · ω`,
`optimalSharePosition δ Φ₀ μ S₀ W T t ω = sharePosition Φ₀ (optimalFeedbackStrategy ...) t ω`. -/
theorem optimalSharePosition_eq_sharePosition {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (ht : t ≤ T) {ω : Ω}
    (hWc : Continuous fun s : ℝ≥0 ↦ W s ω) :
    optimalSharePosition δ Φ₀ μ S₀ W T t ω =
      sharePosition Φ₀ (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) t ω := by
  rw [sharePosition_apply]
  have hint_real : (∫ s in Ioc 0 t, optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω ∂nnvolume) =
      ∫ u in (0 : ℝ)..(t : ℝ), optimalFeedbackStrategy δ Φ₀ μ S₀ W T u.toNNReal ω := by
    rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral_local]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Real.toNNReal_coe]
  have hint_deriv : ∫ u in (0 : ℝ)..(t : ℝ),
        optimalFeedbackStrategy δ Φ₀ μ S₀ W T u.toNNReal ω =
      sharePositionReal δ Φ₀ μ S₀ W T ω (t : ℝ) - sharePositionReal δ Φ₀ μ S₀ W T ω 0 := by
    have hcont : ContinuousOn (sharePositionReal δ Φ₀ μ S₀ W T ω) (Icc 0 (t : ℝ)) := by
      refine Continuous.continuousOn ?_
      let g₂₂ : ℝ → ℝ := fun s ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - s))
      let g₁₂ : ℝ → ℝ := fun s ↦ δ * riccatiP12 δ (max 0 ((T : ℝ) - s))
      let Y : ℝ → ℝ := fun s ↦ μ - ouStockPrice μ S₀ W s.toNNReal ω
      have hg₂₂ : Continuous g₂₂ := continuous_const.mul (continuous_riccatiP22_cut hδ T)
      have hg₁₂ : Continuous g₁₂ := continuous_const.mul (continuous_riccatiP12_cut hδ T)
      have hY : Continuous Y :=
        continuous_const.sub ((continuous_ouStockPrice μ S₀ hWc).comp continuous_real_toNNReal)
      let I : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g₂₂ s
      have hI : Continuous I := continuous_iff_continuousAt.mpr fun x ↦
        (intervalIntegral.integral_hasStrictDerivAt_right (hg₂₂.intervalIntegrable 0 x)
          (hg₂₂.stronglyMeasurableAtFilter volume (𝓝 x)) hg₂₂.continuousAt).hasDerivAt.continuousAt
      have hh : Continuous fun s ↦ Real.exp (-I s) * (g₁₂ s * Y s) :=
        (Real.continuous_exp.comp hI.neg).mul (hg₁₂.mul hY)
      have hJ : Continuous fun x ↦ Φ₀ + ∫ s in (0 : ℝ)..x,
          Real.exp (-I s) * (g₁₂ s * Y s) := continuous_iff_continuousAt.mpr fun x ↦
        ((intervalIntegral.integral_hasStrictDerivAt_right (hh.intervalIntegrable 0 x)
          (hh.stronglyMeasurableAtFilter volume (𝓝 x))
          hh.continuousAt).hasDerivAt.const_add Φ₀).continuousAt
      exact (Real.continuous_exp.comp hI).mul hJ
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) (t : ℝ),
        HasDerivAt (sharePositionReal δ Φ₀ μ S₀ W T ω)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T u.toNNReal ω) u := by
      intro u hu
      have huT : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2.le.trans (NNReal.coe_le_coe.mpr ht)⟩
      have hu_nn : u.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1.le]; exact huT.2
      have hd := hasDerivAt_sharePositionReal hδ Φ₀ μ S₀ hWc huT
      have hu_eq : sharePositionReal δ Φ₀ μ S₀ W T ω u =
          optimalSharePosition δ Φ₀ μ S₀ W T u.toNNReal ω := by
        conv_lhs => rw [← Real.coe_toNNReal u hu.1.le]
        exact sharePositionReal_eq Φ₀ μ S₀ hu_nn ω
      rw [hu_eq] at hd
      refine hd.congr_deriv ?_
      rw [optimalFeedbackStrategy_apply, ite_eq_left hu_nn, Real.coe_toNNReal _ hu.1.le]
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ optimalFeedbackStrategy δ Φ₀ μ S₀ W T u.toNNReal ω) volume 0 (t : ℝ) :=
      ((continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ hWc).comp
        continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg hcont hderiv hint
  have h0T : (0 : ℝ≥0) ≤ T := bot_le
  rw [hint_real, hint_deriv, sharePositionReal_eq Φ₀ μ S₀ ht ω,
    show (0 : ℝ) = ((0 : ℝ≥0) : ℝ) from rfl, sharePositionReal_eq Φ₀ μ S₀ h0T ω,
    optimalSharePosition_zero]
  ring

/-- Theorem 1.1 feedback equation `\eqref{port}`: for every $t < T$ and continuous trajectory of
$W$, `optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω` equals
`feedbackRate δ (T - t) (μ - ouStockPrice μ S₀ W t ω)` evaluated at `sharePosition`. -/
theorem optimalFeedbackStrategy_eq_feedbackRate {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (ht : t < T) {ω : Ω}
    (hWc : Continuous fun s : ℝ≥0 ↦ W s ω) :
    optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω =
      feedbackRate δ ((T : ℝ) - (t : ℝ)) (μ - ouStockPrice μ S₀ W t ω)
        (sharePosition Φ₀ (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) t ω) := by
  have hu : 0 < (T : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  rw [optimalFeedbackStrategy_apply, ite_eq_left ht.le,
    ← optimalSharePosition_eq_sharePosition hδ Φ₀ μ S₀ ht.le hWc]
  exact mul_riccati_eq_feedbackRate hδ hu _ _

/-- Strong $\mathcal{F}_t$-adaptedness of `optimalSharePosition` when $W$ is strongly adapted and
everywhere continuous (`0 < δ`). -/
theorem stronglyAdapted_optimalSharePosition {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : StronglyAdapted ℱ W)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (T : ℝ≥0) :
    StronglyAdapted ℱ (optimalSharePosition δ Φ₀ μ S₀ W T) := by
  have hS_adp := stronglyAdapted_ouStockPrice μ S₀ hW hWc
  have hS_cont : ∀ ω, Continuous fun s : ℝ≥0 ↦ ouStockPrice μ S₀ W s ω := fun ω ↦
    continuous_ouStockPrice μ S₀ (hWc ω)
  let g₂₂ : ℝ → ℝ := fun s ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - s))
  let g₁₂ : ℝ → ℝ := fun s ↦ δ * riccatiP12 δ (max 0 ((T : ℝ) - s))
  have hg₂₂ : Continuous g₂₂ := continuous_const.mul (continuous_riccatiP22_cut hδ T)
  have hg₁₂ : Continuous g₁₂ := continuous_const.mul (continuous_riccatiP12_cut hδ T)
  let I : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g₂₂ s
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun x ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hg₂₂.intervalIntegrable 0 x)
      (hg₂₂.stronglyMeasurableAtFilter volume (𝓝 x)) hg₂₂.continuousAt).hasDerivAt.continuousAt
  let f : ℝ≥0 → Ω → ℝ := fun s ω ↦
    Real.exp (-I (s : ℝ)) * (g₁₂ (s : ℝ) * (μ - ouStockPrice μ S₀ W s ω))
  have hf_adp : StronglyAdapted ℱ f := fun s ↦
    stronglyMeasurable_const.mul (stronglyMeasurable_const.mul (stronglyMeasurable_const.sub
      (hS_adp s)))
  have hf_cont : ∀ ω, Continuous fun s : ℝ≥0 ↦ f s ω := fun ω ↦
    ((Real.continuous_exp.comp hI_cont.neg).comp NNReal.continuous_coe).mul
      ((hg₁₂.comp NNReal.continuous_coe).mul (continuous_const.sub (hS_cont ω)))
  have hint_adp := stronglyAdapted_integral_Ioc_min hf_adp hf_cont T
  intro t
  have heq : optimalSharePosition δ Φ₀ μ S₀ W T t = fun ω ↦
      Real.exp (I ((min t T : ℝ≥0) : ℝ)) *
        (Φ₀ + ∫ s in Ioc 0 (min t T), f s ω ∂nnvolume) := by
    ext ω
    rw [optimalSharePosition_eq_min, ← sharePositionReal_eq Φ₀ μ S₀ (min_le_right t T) ω]
    have hnn : (∫ s in Ioc 0 (min t T), f s ω ∂nnvolume) =
        ∫ s in (0 : ℝ)..((min t T : ℝ≥0) : ℝ),
          Real.exp (-I s) * (g₁₂ s * (μ - ouStockPrice μ S₀ W s.toNNReal ω)) := by
      have hcongr : (∫ s in Ioc 0 (min t T), f s ω ∂nnvolume) =
          ∫ s in Ioc 0 (min t T),
            (fun u : ℝ ↦ Real.exp (-I u) *
              (g₁₂ u * (μ - ouStockPrice μ S₀ W u.toNNReal ω))) (s : ℝ) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [f, Real.toNNReal_coe]
      exact hcongr.trans (setIntegral_Ioc_nnvolume_eq_intervalIntegral_local (min t T)
        (fun u : ℝ ↦ Real.exp (-I u) * (g₁₂ u * (μ - ouStockPrice μ S₀ W u.toNNReal ω))))
    rw [hnn]
    rfl
  rw [heq]
  exact stronglyMeasurable_const.mul (stronglyMeasurable_const.add (hint_adp t))

/-- Strong $\mathcal{F}_t$-adaptedness of `optimalFeedbackStrategy` (`0 < δ`). -/
theorem stronglyAdapted_optimalFeedbackStrategy {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : StronglyAdapted ℱ W)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (T : ℝ≥0) :
    StronglyAdapted ℱ (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) := by
  have hS_adp := stronglyAdapted_ouStockPrice μ S₀ hW hWc
  have hΦ_adp := stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW hWc T
  intro t
  by_cases ht : t ≤ T
  · have heq : optimalFeedbackStrategy δ Φ₀ μ S₀ W T t = fun ω ↦
        δ * (riccatiP12 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
          riccatiP22 δ ((T : ℝ) - (t : ℝ)) * optimalSharePosition δ Φ₀ μ S₀ W T t ω) := by
      ext ω; rw [optimalFeedbackStrategy_apply, ite_eq_left ht]
    rw [heq]
    exact ((stronglyMeasurable_const.mul (stronglyMeasurable_const.sub (hS_adp t))).add
      (stronglyMeasurable_const.mul (hΦ_adp t))).const_mul δ
  · have heq : optimalFeedbackStrategy δ Φ₀ μ S₀ W T t = fun _ ↦ (0 : ℝ) := by
      ext ω; rw [optimalFeedbackStrategy_apply, ite_eq_right ht]
    rw [heq]
    exact stronglyMeasurable_const

/-- Admissibility of `optimalFeedbackStrategy δ Φ₀ μ S₀ W T` in $\mathcal{A}$ (`0 < δ`). -/
theorem isAdmissibleStrategy_optimalFeedbackStrategy {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ} (hW : StronglyAdapted ℱ W)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P T (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) :=
  isAdmissibleStrategy_of_continuous P T
    (stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW hWc T)
    (fun ω ↦ continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω))

/-- Pathwise linear growth bound for `optimalSharePosition` in terms of
`pathSupSq (ouStockPrice μ S₀ W) T`: there exist deterministic constants `C₁, C₂ ≥ 0`
independent of `t, ω` such that for all `t : ℝ≥0` and all continuous trajectories of `W`,
`|optimalSharePosition δ Φ₀ μ S₀ W T t ω| ≤ C₁ + C₂ * Real.sqrt (pathSupSq S T ω)`. -/
theorem exists_linear_bound_optimalSharePosition {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (t : ℝ≥0) {ω : Ω},
      (Continuous fun s : ℝ≥0 ↦ W s ω) →
      |optimalSharePosition δ Φ₀ μ S₀ W T t ω| ≤
        C₁ + C₂ * Real.sqrt (pathSupSq (ouStockPrice μ S₀ W) T ω) := by
  obtain ⟨M₂₂, hM₂₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (T : ℝ)) (continuous_riccatiP22_cut hδ T).continuousOn
  obtain ⟨M₁₂, hM₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (T : ℝ)) (continuous_riccatiP12_cut hδ T).continuousOn
  let K₂₂ : ℝ := δ * max M₂₂ 0
  let K₁₂ : ℝ := δ * max M₁₂ 0
  have hK₂₂_nn : 0 ≤ K₂₂ := mul_nonneg hδ.le (le_max_right _ _)
  have hK₁₂_nn : 0 ≤ K₁₂ := mul_nonneg hδ.le (le_max_right _ _)
  let E : ℝ := Real.exp (K₂₂ * (T : ℝ))
  have hE_pos : 0 < E := Real.exp_pos _
  refine ⟨E * (|Φ₀| + E * K₁₂ * (T : ℝ) * |μ|), E * E * K₁₂ * (T : ℝ),
    by positivity, by positivity, fun t ω hWc ↦ ?_⟩
  let r : ℝ≥0 := min t T
  have hrT : r ≤ T := min_le_right t T
  have hSc := continuous_ouStockPrice μ S₀ hWc
  let M_S : ℝ := Real.sqrt (pathSupSq (ouStockPrice μ S₀ W) T ω)
  have hMS_nn : 0 ≤ M_S := Real.sqrt_nonneg _
  have hS_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (r : ℝ)) :
      |ouStockPrice μ S₀ W s.toNNReal ω| ≤ M_S := by
    have hs_nn : s.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]
      exact hs.2.trans (NNReal.coe_le_coe.mpr hrT)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_le_pathSupSq hs_nn hSc)
  have hp22_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T : ℝ)) :
      |δ * riccatiP22 δ (max 0 ((T : ℝ) - s))| ≤ K₂₂ := by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left ((hM₂₂ s hs).trans (le_max_left _ _)) hδ.le
  have hp12_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T : ℝ)) :
      |δ * riccatiP12 δ (max 0 ((T : ℝ) - s))| ≤ K₁₂ := by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left ((hM₁₂ s hs).trans (le_max_left _ _)) hδ.le
  have hI_le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (T : ℝ)) :
      |∫ u in (0 : ℝ)..x, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))| ≤ K₂₂ * (T : ℝ) := by
    have h1 : |∫ u in (0 : ℝ)..x, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))| ≤
        ∫ u in (0 : ℝ)..x, K₂₂ := by
      calc |∫ u in (0 : ℝ)..x, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))|
          ≤ ∫ u in (0 : ℝ)..x, |δ * riccatiP22 δ (max 0 ((T : ℝ) - u))| :=
            intervalIntegral.abs_integral_le_integral_abs hx.1
        _ ≤ ∫ u in (0 : ℝ)..x, K₂₂ := by
            refine intervalIntegral.integral_mono_on hx.1 ?_ intervalIntegrable_const fun u hu ↦
              hp22_le u ⟨hu.1, hu.2.trans hx.2⟩
            exact ((continuous_const.mul
              (continuous_riccatiP22_cut hδ T)).abs).intervalIntegrable 0 x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hx.2 hK₂₂_nn)
  have hexp1_le : Real.exp (∫ s in (0 : ℝ)..(r : ℝ), δ * riccatiP22 δ (max 0 ((T : ℝ) - s))) ≤ E :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hI_le r ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hrT⟩))
  have hJ_le : |Φ₀ + ∫ s in (0 : ℝ)..(r : ℝ),
      Real.exp (-∫ u in (0 : ℝ)..s, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))) *
        (δ * riccatiP12 δ (max 0 ((T : ℝ) - s)) * (μ - ouStockPrice μ S₀ W s.toNNReal ω))| ≤
      |Φ₀| + E * K₁₂ * (T : ℝ) * (|μ| + M_S) := by
    let hfun : ℝ → ℝ := fun s ↦
      Real.exp (-∫ u in (0 : ℝ)..s, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))) *
        (δ * riccatiP12 δ (max 0 ((T : ℝ) - s)) * (μ - ouStockPrice μ S₀ W s.toNNReal ω))
    have hh_cont : Continuous hfun := by
      have hg₂₂ : Continuous fun u : ℝ ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
        continuous_const.mul (continuous_riccatiP22_cut hδ T)
      have hIc : Continuous fun s : ℝ ↦ ∫ u in (0 : ℝ)..s,
          δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
        continuous_iff_continuousAt.mpr fun s ↦
          (intervalIntegral.integral_hasStrictDerivAt_right (hg₂₂.intervalIntegrable 0 s)
            (hg₂₂.stronglyMeasurableAtFilter volume (𝓝 s))
            hg₂₂.continuousAt).hasDerivAt.continuousAt
      exact (Real.continuous_exp.comp hIc.neg).mul
        ((continuous_const.mul (continuous_riccatiP12_cut hδ T)).mul
          (continuous_const.sub (hSc.comp continuous_real_toNNReal)))
    have hint_abs : |∫ s in (0 : ℝ)..(r : ℝ), hfun s| ≤
        E * K₁₂ * (T : ℝ) * (|μ| + M_S) := by
      calc |∫ s in (0 : ℝ)..(r : ℝ), hfun s|
          ≤ ∫ s in (0 : ℝ)..(r : ℝ), |hfun s| :=
            intervalIntegral.abs_integral_le_integral_abs r.coe_nonneg
        _ ≤ ∫ _ in (0 : ℝ)..(r : ℝ), E * K₁₂ * (|μ| + M_S) := by
            refine intervalIntegral.integral_mono_on r.coe_nonneg
              (hh_cont.abs.intervalIntegrable 0 r) intervalIntegrable_const fun s hs ↦ ?_
            have hsT : s ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr hrT)⟩
            have hexp_s : Real.exp (-∫ u in (0 : ℝ)..s,
                δ * riccatiP22 δ (max 0 ((T : ℝ) - u))) ≤ E := by
              refine Real.exp_le_exp.mpr ?_
              exact (neg_le_abs _).trans (hI_le s hsT)
            have hY_s : |μ - ouStockPrice μ S₀ W s.toNNReal ω| ≤ |μ| + M_S :=
              (abs_sub _ _).trans (add_le_add le_rfl (hS_le s hs))
            dsimp [hfun]
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 := mul_le_mul hexp_s (hp12_le s hsT) (abs_nonneg _) hE_pos.le
            have h2 := mul_le_mul h1 hY_s (abs_nonneg _) (mul_nonneg hE_pos.le hK₁₂_nn)
            simpa [mul_assoc] using h2
        _ = (r : ℝ) * (E * K₁₂ * (|μ| + M_S)) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ (T : ℝ) * (E * K₁₂ * (|μ| + M_S)) :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hrT) (by positivity)
        _ = E * K₁₂ * (T : ℝ) * (|μ| + M_S) := by ring
    exact (abs_add_le _ _).trans (add_le_add le_rfl hint_abs)
  rw [optimalSharePosition_eq_min, ← sharePositionReal_eq Φ₀ μ S₀ hrT ω]
  dsimp [sharePositionReal]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmul := mul_le_mul hexp1_le hJ_le (abs_nonneg _) hE_pos.le
  refine hmul.trans_eq ?_
  change E * (|Φ₀| + E * K₁₂ * (T : ℝ) * (|μ| + M_S)) =
    E * (|Φ₀| + E * K₁₂ * (T : ℝ) * |μ|) + E * E * K₁₂ * (T : ℝ) * M_S
  ring

/-- Pathwise linear growth bound for `dualDensityDrift` in terms of
`pathSupSq (ouStockPrice μ S₀ W) T`: there exist deterministic constants `C₃, C₄ ≥ 0`
independent of `t, ω` such that for all `t : ℝ≥0` and all continuous trajectories of `W`,
`|dualDensityDrift δ Φ₀ μ S₀ W T t ω| ≤ C₃ + C₄ * Real.sqrt (pathSupSq S T ω)`. -/
theorem exists_linear_bound_dualDensityDrift {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) :
    ∃ C₃ C₄ : ℝ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ ∀ (t : ℝ≥0) {ω : Ω},
      (Continuous fun s : ℝ≥0 ↦ W s ω) →
      |dualDensityDrift δ Φ₀ μ S₀ W T t ω| ≤
        C₃ + C₄ * Real.sqrt (pathSupSq (ouStockPrice μ S₀ W) T ω) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hΦ⟩ := exists_linear_bound_optimalSharePosition (W := W) hδ Φ₀ μ S₀ T
  obtain ⟨M₁₁, hM₁₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (T : ℝ)) (continuous_riccatiP11_cut hδ T).continuousOn
  obtain ⟨M₁₂, hM₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (T : ℝ)) (continuous_riccatiP12_cut hδ T).continuousOn
  let K₁₁ : ℝ := max M₁₁ 0
  let K₁₂ : ℝ := max M₁₂ 0 + 1
  have hK₁₁ : 0 ≤ K₁₁ := le_max_right _ _
  have hK₁₂ : 0 ≤ K₁₂ := by positivity
  refine ⟨K₁₁ * |μ| + K₁₂ * C₁, K₁₁ + K₁₂ * C₂, by positivity, by positivity, fun t ω hWc ↦ ?_⟩
  rw [dualDensityDrift_apply]
  split_ifs with ht
  · have hSc := continuous_ouStockPrice μ S₀ hWc
    let M_S : ℝ := Real.sqrt (pathSupSq (ouStockPrice μ S₀ W) T ω)
    have hSt_le : |ouStockPrice μ S₀ W t ω| ≤ M_S := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq ht hSc)
    have htT : (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hmax : max 0 ((T : ℝ) - (t : ℝ)) = (T : ℝ) - (t : ℝ) :=
      max_eq_right (sub_nonneg.mpr htT.2)
    have hp11 : |riccatiP11 δ ((T : ℝ) - (t : ℝ))| ≤ K₁₁ := by
      rw [← hmax]
      exact (hM₁₁ (t : ℝ) htT).trans (le_max_left M₁₁ 0)
    have hp12 : |riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1| ≤ K₁₂ := by
      have h1 : |riccatiP12 δ ((T : ℝ) - (t : ℝ))| ≤ max M₁₂ 0 := by
        rw [← hmax]
        exact (hM₁₂ (t : ℝ) htT).trans (le_max_left M₁₂ 0)
      exact (abs_sub _ _).trans (add_le_add h1 (by simp))
    have hY_le : |μ - ouStockPrice μ S₀ W t ω| ≤ |μ| + M_S :=
      (abs_sub _ _).trans (add_le_add le_rfl hSt_le)
    have hΦ_le := hΦ t hWc
    calc |riccatiP11 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
          (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) * optimalSharePosition δ Φ₀ μ S₀ W T t ω|
        ≤ |riccatiP11 δ ((T : ℝ) - (t : ℝ))| * |μ - ouStockPrice μ S₀ W t ω| +
            |riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1| * |optimalSharePosition δ Φ₀ μ S₀ W T t ω| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ K₁₁ * (|μ| + M_S) + K₁₂ * (C₁ + C₂ * M_S) :=
          add_le_add (mul_le_mul hp11 hY_le (abs_nonneg _) hK₁₁)
            (mul_le_mul hp12 hΦ_le (abs_nonneg _) hK₁₂)
      _ = (K₁₁ * |μ| + K₁₂ * C₁) + (K₁₁ + K₁₂ * C₂) * M_S := by ring
  · rw [abs_zero]
    positivity

end FeedbackStrategyDefs

end Papers.arxiv_2509_25472

end
