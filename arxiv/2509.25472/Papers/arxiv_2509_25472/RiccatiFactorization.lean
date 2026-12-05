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

public import Papers.arxiv_2509_25472.FeedbackStrategy
public import Papers.arxiv_2509_25472.ItoProcessCalculus

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riccati–Itô Factorization, Novikov Martingale Property, and Optimal Value

This module establishes the Riccati–Itô stochastic exponential factorization for the explicit linear
feedback strategy $(\hat{\phi}, \hat{\Phi})$, proves the time-sliced Novikov martingale property of
the dual density $\mathcal{E}(\hat{G} \bullet W)_{t \wedge T}$, and evaluates the exact optimal
expected exponential utility (`\eqref{value}`).

## Main declarations

* `Papers.«arxiv-2509.25472».locallyBrownianIntegrable_dualDensityDrift`: local Brownian
  integrability of the càglàd dual density drift $\hat{G}$.
* `Papers.«arxiv-2509.25472».isItoProcess_optimalSharePosition`: finite-variation Itô-process
  structure of the optimal share holding process $\hat{\Phi}$.
* `Papers.«arxiv-2509.25472».portfolioWealth_optimal_ae_eq`: integration-by-parts representation
  of terminal portfolio wealth $V_T^{\Phi_0, \hat{\phi}}$.
* `Papers.«arxiv-2509.25472».riccatiQuadForm_ito_factorization`,
  `Papers.«arxiv-2509.25472».exp_neg_portfolioWealth_optimal_ae_eq`: exact Riccati–Itô
  factorization $\exp(-V_T^{\Phi_0, \hat{\phi}}) = \exp(-C_0)\,\mathcal{E}(\hat{G}\bullet W)_T$.
* `Papers.«arxiv-2509.25472».novikov_dualDensityDrift_subinterval`,
  `Papers.«arxiv-2509.25472».martingale_stochasticExp_dualDensityDrift_min`,
  `Papers.«arxiv-2509.25472».integral_stochasticExp_dualDensityDrift_eq_one`: subinterval Novikov
  integrability and true $(\mathcal{F}_t, P)$-martingale property of
  $\mathcal{E}(\hat{G}\bullet W)_{t \wedge T}$.
* `Papers.«arxiv-2509.25472».integral_exp_neg_portfolioWealth_optimal`,
  `Papers.«arxiv-2509.25472».expectedExpUtility_optimalFeedbackStrategy`,
  `Papers.«arxiv-2509.25472».expectedExpUtility_optimalFeedbackStrategy_zero`: exact primal expected
  exponential utility evaluation matching `\eqref{value}`.

## Source correspondence

* Theorem 1.1 (`\label{thm1.1}`), `\eqref{value}`, and the Riccati–HJB verification underlying
  `\eqref{duality}` and `\eqref{portfolio}` of `arxiv.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section RiccatiItoFactorization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Local Brownian integrability of the càglàd dual density drift `dualDensityDrift` (`0 < δ`). -/
theorem locallyBrownianIntegrable_dualDensityDrift {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    LocallyBrownianIntegrable ℱ P (dualDensityDrift δ Φ₀ μ S₀ W T) := by
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  let Y := ouDrift μ S₀ W
  let Φh := optimalSharePosition δ Φ₀ μ S₀ W T
  let Gh₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) * Y t ω +
      (riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) - 1) * Φh t ω
  have hGh₀_adp : StronglyAdapted ℱ Gh₀ := by
    intro t
    have hY_adp : StronglyAdapted ℱ Y := fun s ↦ stronglyMeasurable_const.sub
      (stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc s)
    have hΦ_adp := stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW_adp hWc T
    exact (stronglyMeasurable_const.mul (hY_adp t)).add (stronglyMeasurable_const.mul (hΦ_adp t))
  have hGh₀_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ Gh₀ t ω := fun ω ↦ by
    have hp11 : Continuous fun t : ℝ≥0 ↦ riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) :=
      (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
        (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
        fun _ ↦ le_max_left 0 _
    have hp12 : Continuous fun t : ℝ≥0 ↦ riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) :=
      (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
        (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
        fun _ ↦ le_max_left 0 _
    exact (hp11.mul (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω)))).add
      ((hp12.sub continuous_const).mul (continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)))
  have hGh_eq : dualDensityDrift δ Φ₀ μ S₀ W T = fun t ω ↦ if t ≤ T then Gh₀ t ω else 0 := by
    ext t ω; rw [dualDensityDrift_apply]
    split_ifs with ht
    · dsimp only [Gh₀, Y, Φh]; rw [ouDrift_apply]
      rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]
    · rfl
  rw [hGh_eq]
  simpa only [Function.const_apply, WithTop.coe_le_coe] using
    (locallyBrownianIntegrable_of_continuous hGh₀_adp hGh₀_cont).ite_le (isStoppingTime_const ℱ T)

/-- `optimalSharePosition δ Φ₀ μ S₀ W T` is a continuous finite-variation `IsItoProcess` with
zero Brownian diffusion and drift `t ↦ if t ≤ T then optimalFeedbackStrategy ... t else 0`. -/
theorem isItoProcess_optimalSharePosition {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    IsItoProcess ℱ W P (optimalSharePosition δ Φ₀ μ S₀ W T)
      (fun t ω ↦ if t ≤ T then optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω else 0) 0 := by
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := .of_forall hWc
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  let Φh := optimalSharePosition δ Φ₀ μ S₀ W T
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let μΦ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then φh t ω else 0
  have hΦ_adp := stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW_adp hWc T
  have hΦ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ Φh t ω := fun ω ↦
    continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)
  have hφ_adp := stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW_adp hWc T
  have hφ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ φh t ω := fun ω ↦
    continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
  have hφ_pred : IsStronglyPredictable ℱ φh := hφ_adp.isStronglyPredictable_of_continuous hφ_cont
  have hμ_pred : IsStronglyPredictable ℱ μΦ := isStronglyPredictable_ite_le_const T hφ_pred
  have hμ_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ μΦ s ω) (Ioc 0 S) nnvolume :=
    .of_forall fun ω S ↦ by
      have hint := integrableOn_Ioc_of_continuous (hφ_cont ω) S
      refine hint.congr_fun ?_ measurableSet_Ioc
      intro s _
      dsimp only [μΦ, φh]
      split_ifs with h
      · rfl
      · exact optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W (lt_of_not_ge h) ω
  refine isItoProcess_of_integral hW hc (hΦ_adp.isStronglyPredictable_of_continuous hΦ_cont)
    (.of_forall hΦ_cont) hμ_pred hμ_int (.of_forall fun ω t ↦ ?_)
  dsimp only
  rw [optimalSharePosition_zero]
  have heq : (fun s : ℝ≥0 ↦ μΦ s ω) = fun s ↦ φh s ω := by
    ext s; dsimp only [μΦ, φh]; split_ifs with h
    · rfl
    · exact (optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W (lt_of_not_ge h) ω).symm
  rw [heq]
  have hinter : (∫ s in Ioc 0 t, φh s ω ∂nnvolume) = ∫ s in Ioc 0 (min t T), φh s ω ∂nnvolume := by
    rcases le_total t T with htT | hTt
    · rw [min_eq_left htT]
    · rw [min_eq_right hTt]
      have hun : Ioc 0 T ∪ Ioc T t = Ioc 0 t := Ioc_union_Ioc_eq_Ioc bot_le hTt
      have hint_t := integrableOn_Ioc_of_continuous (hφ_cont ω) t
      rw [← hun, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_t.mono_set (Ioc_subset_Ioc_right hTt))
        (hint_t.mono_set (Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ T)))]
      have hz : ∫ s in Ioc T t, φh s ω ∂nnvolume = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
          optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W hs.1 ω
      rw [hz, add_zero]
  rw [hinter, optimalSharePosition_eq_min,
    optimalSharePosition_eq_sharePosition hδ Φ₀ μ S₀ (min_le_right t T) (hWc ω),
    sharePosition_apply]

/-- Integration-by-parts wealth identity for `optimalFeedbackStrategy`:
almost surely under `P`,
$$V_T^{\Phi_0, \hat{\phi}} = \int_{(0, T]} \hat{\Phi}_s (\mu - S_s)\,\mathrm{d}s
- \frac{1}{2\delta}\int_{(0, T]} \hat{\phi}_s^2\,\mathrm{d}s
+ (hW.\mathrm{localItoIntegral}\;\hat{\Phi})_T.$$ -/
theorem portfolioWealth_optimal_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) =ᵐ[P]
      fun ω ↦ (∫ s in Ioc 0 T,
          optimalSharePosition δ Φ₀ μ S₀ W T s ω * ouDrift μ S₀ W s ω ∂nnvolume) -
        (1 / (2 * δ)) *
          (∫ s in Ioc 0 T, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2 ∂nnvolume) +
        hW.localItoIntegral (optimalSharePosition δ Φ₀ μ S₀ W T) T ω := by
  let S := ouStockPrice μ S₀ W
  let Φh := optimalSharePosition δ Φ₀ μ S₀ W T
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  have hS_ito := isItoProcess_ouStockPrice hW hWc μ S₀
  have hΦ_ito := isItoProcess_optimalSharePosition hW hWc hδ Φ₀ μ S₀ T
  have hprod := isItoProcess_mul hΦ_ito hS_ito
  have h1_mul : (fun t ω ↦ Φh t ω * (1 : ℝ≥0 → Ω → ℝ) t ω + S t ω * (0 : ℝ≥0 → Ω → ℝ) t ω) =
      Φh := by ext t ω; simp
  rw [h1_mul] at hprod
  filter_upwards [hprod.eq_indist] with ω hω
  have hT := hω T
  simp only [Pi.zero_apply, add_zero, Pi.one_apply, mul_one,
    optimalSharePosition_zero, ouStockPrice_zero] at hT
  have hΦ_int : IntegrableOn (fun s ↦ φh s ω) (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)) T
  have hΦS_int : IntegrableOn (fun s ↦ Φh s ω * ouDrift μ S₀ W s ω) (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous ((continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)).mul
      (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω)))) T
  have hSφ_int : IntegrableOn (fun s ↦ S s ω * φh s ω) (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous ((continuous_ouStockPrice μ S₀ (hWc ω)).mul
      (continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω))) T
  have hsplit : (∫ s in Ioc 0 T, (Φh s ω * ouDrift μ S₀ W s ω +
      S s ω * (if s ≤ T then φh s ω else 0)) ∂nnvolume) =
      (∫ s in Ioc 0 T, Φh s ω * ouDrift μ S₀ W s ω ∂nnvolume) +
        (∫ s in Ioc 0 T, S s ω * φh s ω ∂nnvolume) := by
    have hcongr : (∫ s in Ioc 0 T, (Φh s ω * ouDrift μ S₀ W s ω +
        S s ω * (if s ≤ T then φh s ω else 0)) ∂nnvolume) =
        ∫ s in Ioc 0 T, (Φh s ω * ouDrift μ S₀ W s ω + S s ω * φh s ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [ite_eq_left hs.2]
    rw [hcongr, integral_add hΦS_int hSφ_int]
  have hΦT : Φh T ω = Φ₀ + ∫ s in Ioc 0 T, φh s ω ∂nnvolume := by
    simpa only [sharePosition_apply] using
      optimalSharePosition_eq_sharePosition (T := T) (t := T) hδ Φ₀ μ S₀ le_rfl (hWc ω)
  have hwealth_rw : portfolioWealth δ Φ₀ S φh T ω =
      (Φh T ω * S T ω - Φ₀ * S₀) - (∫ s in Ioc 0 T, S s ω * φh s ω ∂nnvolume) -
        (1 / (2 * δ)) * (∫ s in Ioc 0 T, (φh s ω) ^ 2 ∂nnvolume) := by
    have heq_sub : (∫ s in Ioc 0 T, φh s ω * (S T ω - S s ω) ∂nnvolume) =
        (∫ s in Ioc 0 T, φh s ω ∂nnvolume) * S T ω - ∫ s in Ioc 0 T, S s ω * φh s ω ∂nnvolume := by
      have h1 : (fun s : ℝ≥0 ↦ φh s ω * (S T ω - S s ω)) =
          fun s ↦ φh s ω * S T ω - S s ω * φh s ω := by ext s; ring
      rw [h1, integral_sub (hΦ_int.mul_const (S T ω)) hSφ_int, integral_mul_const]
    rw [portfolioWealth_apply, show S 0 ω = S₀ from ouStockPrice_zero μ S₀ W ω,
      heq_sub, hΦT]
    ring
  rw [hwealth_rw, hT, hsplit]
  ring

/-- Exact Riccati–Itô factorization of the exponent `-V_T^{Φ₀, φ̂}`:
almost surely under `P`,
$$-V_T^{\Phi_0, \hat{\phi}} = -C_0 + \bigl(\hat{G} \bullet W\bigr)_T
- \frac{1}{2}\langle \hat{G} \bullet W\rangle_T.$$ -/
theorem riccatiQuadForm_ito_factorization {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    (fun ω ↦ -portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) =ᵐ[P]
      fun ω ↦ -optimalCertaintyEquivalent δ Φ₀ μ S₀ T +
        hW.localItoIntegral (dualDensityDrift δ Φ₀ μ S₀ W T) T ω -
        (1 / 2 : ℝ) * itoQuadVar (dualDensityDrift δ Φ₀ μ S₀ W T) T ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := .of_forall hWc
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  let S := ouStockPrice μ S₀ W
  let Y := ouDrift μ S₀ W
  let Φh := optimalSharePosition δ Φ₀ μ S₀ W T
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let Gh := dualDensityDrift δ Φ₀ μ S₀ W T
  have hS_ito := isItoProcess_ouStockPrice hW hWc μ S₀
  have hY_ito : IsItoProcess ℱ W P Y (-Y) (-1) := by
    have hconst := IsItoProcess.const hW hc (ξ := fun _ ↦ μ) stronglyMeasurable_const
    have hsub := isItoProcess_sub hconst hS_ito
    have hX : (fun _ : ℝ≥0 ↦ fun _ : Ω ↦ μ) - S = Y := by
      ext t ω; simp only [Pi.sub_apply, Y, S, ouDrift_apply]
    have hμ : (0 : ℝ≥0 → Ω → ℝ) - Y = -Y := by ext t ω; simp
    have hσ : (0 : ℝ≥0 → Ω → ℝ) - 1 = -1 := by ext t ω; simp
    rwa [hX, hμ, hσ] at hsub
  have hYs_ito := hY_ito.stoppedProcess (isStoppingTime_const ℱ T)
  let Ys := stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0))
  have hYs_eq (t : ℝ≥0) (ω : Ω) : Ys t ω = Y (min t T) ω := by
    dsimp only [Ys]
    rcases le_total t T with ht | ht
    · rw [min_eq_left ht]; exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr ht)
    · rw [min_eq_right ht]; exact stoppedProcess_eq_of_ge (WithTop.coe_le_coe.mpr ht)
  have hΦ_ito := isItoProcess_optimalSharePosition hW hWc hδ Φ₀ μ S₀ T
  let p11' : ℝ → ℝ := fun u ↦ -2 * riccatiP11 δ u - riccatiP11 δ u ^ 2 + δ * riccatiP12 δ u ^ 2
  let p12' : ℝ → ℝ := fun u ↦
    -(1 + riccatiP11 δ u) * (riccatiP12 δ u - 1) + δ * riccatiP12 δ u * riccatiP22 δ u
  let p22' : ℝ → ℝ := fun u ↦ δ * riccatiP22 δ u ^ 2 - (riccatiP12 δ u - 1) ^ 2
  have hp11_ito : IsItoProcess ℱ W P
      (fun t _ ↦ (1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))
      (fun t _ ↦ if t ≤ T then -((1 / 2 : ℝ) * p11' ((T : ℝ) - (t : ℝ))) else 0) 0 :=
    isItoProcess_det_cut hW hc T ((contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.const_mul _)
      ((((((contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.const_mul (-2)).sub
        ((contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.pow 2)).add
        (((contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.pow 2).const_mul δ))).const_mul _)
      (fun u hu ↦ (riccati_ode_P11 hδ hu).const_mul (1 / 2 : ℝ))
  have hp12_ito : IsItoProcess ℱ W P
      (fun t _ ↦ riccatiP12 δ ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))
      (fun t _ ↦ if t ≤ T then -p12' ((T : ℝ) - (t : ℝ)) else 0) 0 :=
    isItoProcess_det_cut hW hc T (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn
      (((((continuousOn_const.add (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn).neg).mul
        ((contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.sub continuousOn_const)).add
        (((contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.const_mul δ).mul
          (contDiffOn_riccatiP22 hδ (n := 0)).continuousOn)))
      (fun u hu ↦ riccati_ode_P12 hδ hu)
  have hp22_ito : IsItoProcess ℱ W P
      (fun t _ ↦ (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))
      (fun t _ ↦ if t ≤ T then -((1 / 2 : ℝ) * p22' ((T : ℝ) - (t : ℝ))) else 0) 0 :=
    isItoProcess_det_cut hW hc T ((contDiffOn_riccatiP22 hδ (n := 0)).continuousOn.const_mul _)
      (((((contDiffOn_riccatiP22 hδ (n := 0)).continuousOn.pow 2).const_mul δ).sub
        (((contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.sub continuousOn_const).pow 2)).const_mul
          _)
      (fun u hu ↦ (riccati_ode_P22 hδ hu).const_mul (1 / 2 : ℝ))
  have hQ_ito :=
    ((isItoProcess_mul hp11_ito (isItoProcess_sq hYs_ito)).add
      (isItoProcess_mul hp12_ito (isItoProcess_mul hYs_ito hΦ_ito))).add
      (isItoProcess_mul hp22_ito (isItoProcess_sq hΦ_ito))
  have hGh_loc := locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T
  have hΦ_loc : LocallyBrownianIntegrable ℱ P Φh :=
    locallyBrownianIntegrable_of_continuous
      (stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW_adp hWc T)
      (fun ω ↦ continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω))
  have hY_adp : StronglyAdapted ℱ Y := fun s ↦ stronglyMeasurable_const.sub
    (stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc s)
  have hY_pred : IsStronglyPredictable ℱ Y := hY_adp.isStronglyPredictable_of_continuous fun ω ↦
    continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  have hφ_pred : IsStronglyPredictable ℱ φh :=
    (stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW_adp hWc
      T).isStronglyPredictable_of_continuous fun ω ↦
        continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
  have hp11_pred : IsStronglyPredictable ℱ
      (fun t _ ↦ riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ)))) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦
      (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
        (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
        fun _ ↦ le_max_left 0 _
  let μQ₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (1 / 2 : ℝ) * riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) - Φh t ω * Y t ω +
      (1 / (2 * δ)) * (φh t ω) ^ 2 + (1 / 2 : ℝ) * (Gh t ω) ^ 2
  let μQ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then μQ₀ t ω else 0
  let σQ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then -(Gh t ω + Φh t ω) else 0
  have hμQ₀_pred : IsStronglyPredictable ℱ μQ₀ :=
    (((hp11_pred.const_mul (1 / 2 : ℝ)).sub (hΦ_loc.isStronglyPredictable.mul hY_pred)).add
      ((hφ_pred.pow 2).const_mul (1 / (2 * δ)))).add
      ((hGh_loc.isStronglyPredictable.pow 2).const_mul (1 / 2 : ℝ))
  have hμQ_pred : IsStronglyPredictable ℱ μQ := isStronglyPredictable_ite_le_const T hμQ₀_pred
  have hσQ_pred : IsStronglyPredictable ℱ σQ :=
    isStronglyPredictable_ite_le_const T
      (hGh_loc.isStronglyPredictable.add hΦ_loc.isStronglyPredictable).neg
  have hQ_clean := isItoProcess_congr hQ_ito hμQ_pred hσQ_pred
    (.of_forall fun ω t ↦ by
      simp only [Pi.add_apply, Pi.zero_apply, zero_mul, add_zero, mul_zero,
        WithTop.coe_le_coe]
      dsimp only [μQ, μQ₀]
      by_cases ht : t ≤ T
      · have hmin : min t T = t := min_eq_left ht
        have hmax : max 0 ((T : ℝ) - (t : ℝ)) = (T : ℝ) - (t : ℝ) :=
          max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))
        have hYst : stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0)) t ω = Y t ω :=
          (hYs_eq t ω).trans (by rw [hmin])
        have hφt : optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω =
            δ * (riccatiP12 δ ((T : ℝ) - (t : ℝ)) * ouDrift μ S₀ W t ω +
              riccatiP22 δ ((T : ℝ) - (t : ℝ)) * optimalSharePosition δ Φ₀ μ S₀ W T t ω) := by
          rw [optimalFeedbackStrategy_apply, ite_eq_left ht, ← ouDrift_apply μ S₀ W t ω]
        have hGht : dualDensityDrift δ Φ₀ μ S₀ W T t ω =
            riccatiP11 δ ((T : ℝ) - (t : ℝ)) * ouDrift μ S₀ W t ω +
              (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) *
                optimalSharePosition δ Φ₀ μ S₀ W T t ω := by
          rw [dualDensityDrift_apply, ite_eq_left ht, ← ouDrift_apply μ S₀ W t ω]
        simp only [ht, ↓reduceIte, Pi.neg_apply, Pi.one_apply]
        dsimp only [p11', p12', p22', Φh, φh, Gh, Y]
        rw [hmin, hmax, hYst, hφt, hGht]
        field_simp [hδ.ne']
        ring
      · simp only [ht, ↓reduceIte]; ring)
    (.of_forall fun ω t ↦ by
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply, Pi.one_apply, mul_zero, add_zero,
        WithTop.coe_le_coe]
      dsimp only [σQ]
      by_cases ht : t ≤ T
      · have hmin : min t T = t := min_eq_left ht
        have hYst : stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0)) t ω = Y t ω :=
          (hYs_eq t ω).trans (by rw [hmin])
        have hGht : Gh t ω = riccatiP11 δ ((T : ℝ) - (t : ℝ)) * Y t ω +
            (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) * Φh t ω := by
          change dualDensityDrift δ Φ₀ μ S₀ W T t ω = _
          rw [dualDensityDrift_apply, ite_eq_left ht, ← ouDrift_apply μ S₀ W t ω]
        simp only [ht, ↓reduceIte]
        rw [hmin, hYst, hGht]
        dsimp only [Φh, Gh, Y]
        ring
      · simp only [ht, ↓reduceIte]; ring)
  have hstop : hW.localItoIntegral σQ ≡ᵐ[P]
      stoppedProcess (hW.localItoIntegral (-(Gh + Φh))) (fun _ ↦ (T : WithTop ℝ≥0)) := by
    have hite := hW.localItoIntegral_ite_le_indist hc (hGh_loc.add hΦ_loc).neg
      (isStoppingTime_const ℱ T)
    refine Indistinguishable.trans ?_ hite
    refine hW.localItoIntegral_congr_indist hc hQ_clean.locallyBrownianIntegrable_diff
      ((hGh_loc.add hΦ_loc).neg.ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        dsimp only [σQ]; simp only [WithTop.coe_le_coe, Pi.neg_apply]; rfl
  have hσ_T : hW.localItoIntegral σQ T =ᵐ[P]
      fun ω ↦ -(hW.localItoIntegral Gh T ω + hW.localItoIntegral Φh T ω) := by
    filter_upwards [hstop.ae_eq_eval T,
      (hW.localItoIntegral_neg_indist hc (hGh_loc.add hΦ_loc)).ae_eq_eval T,
      (hW.localItoIntegral_add_indist hc hGh_loc hΦ_loc).ae_eq_eval T] with ω hs hneg hadd
    have hst : stoppedProcess (hW.localItoIntegral (-(Gh + Φh)))
        (fun _ ↦ (T : WithTop ℝ≥0)) T ω = hW.localItoIntegral (-(Gh + Φh)) T ω :=
      stoppedProcess_eq_of_le le_rfl
    have heq1 : -(Gh + Φh) = -fun t ω ↦ dualDensityDrift δ Φ₀ μ S₀ W T t ω + Φh t ω := rfl
    rw [hs, hst, heq1, hneg, Pi.neg_apply]
    change -(hW.localItoIntegral (dualDensityDrift δ Φ₀ μ S₀ W T + Φh) T ω) = _
    rw [hadd, Pi.add_apply]
    rfl
  filter_upwards [hQ_clean.eq_indist, hσ_T,
    portfolioWealth_optimal_ae_eq hW hWc hδ Φ₀ μ S₀ T] with ω hQω hσTω hVω
  have hQT := hQω T
  have hQ_at_T :
      ((1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Ys T ω) ^ 2 +
        riccatiP12 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Ys T ω * Φh T ω)) +
        (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Φh T ω) ^ 2 = 0 := by
    rw [min_self, sub_self, riccatiP11_zero hδ.le, riccatiP12_zero, riccatiP22_zero]
    ring
  have hQ_at_0 :
      ((1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Ys 0 ω) ^ 2 +
        riccatiP12 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Ys 0 ω * Φh 0 ω)) +
        (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Φh 0 ω) ^ 2 =
      riccatiQuadForm δ T (μ - S₀) Φ₀ := by
    have h0T : (0 : ℝ≥0) ≤ T := bot_le
    rw [min_eq_left h0T, NNReal.coe_zero, sub_zero, hYs_eq 0 ω, min_eq_left h0T]
    have hY0 : Y 0 ω = μ - S₀ := by
      change ouDrift μ S₀ W 0 ω = _; rw [ouDrift_apply, ouStockPrice_zero]
    have hΦ0 : Φh 0 ω = Φ₀ := optimalSharePosition_zero δ Φ₀ μ S₀ W T ω
    rw [hY0, hΦ0, riccatiQuadForm_apply]
    ring
  have hK_cont : Continuous fun s : ℝ≥0 ↦
      hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) :=
    (continuousOn_hedgingValueKernel hδ).comp_continuous
      (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
      fun _ ↦ le_max_left 0 _
  have hΦ_cont : Continuous fun s : ℝ≥0 ↦ Φh s ω :=
    continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)
  have hY_cont : Continuous fun s : ℝ≥0 ↦ Y s ω :=
    continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  have hφ_cont : Continuous fun s : ℝ≥0 ↦ φh s ω :=
    continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
  have hGh_cont : Continuous fun s : ℝ≥0 ↦
      riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * Y s ω +
        (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) * Φh s ω := by
    have hp11 : Continuous fun s : ℝ≥0 ↦ riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
      (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
        (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
        fun _ ↦ le_max_left 0 _
    have hp12 : Continuous fun s : ℝ≥0 ↦ riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
      (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
        (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
        fun _ ↦ le_max_left 0 _
    exact (hp11.mul hY_cont).add ((hp12.sub continuous_const).mul hΦ_cont)
  have hI₁ : IntegrableOn
      (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))))
      (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (continuous_const.mul hK_cont) T
  have hI₂ : IntegrableOn (fun s : ℝ≥0 ↦ Φh s ω * Y s ω) (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (hΦ_cont.mul hY_cont) T
  have hI₃ : IntegrableOn (fun s : ℝ≥0 ↦ (1 / (2 * δ)) * (φh s ω) ^ 2) (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (continuous_const.mul (hφ_cont.pow 2)) T
  have hI₄ : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * (Gh s ω) ^ 2) (Ioc 0 T) nnvolume := by
    have hcont_mul : Continuous fun s : ℝ≥0 ↦
        (1 / 2 : ℝ) * (riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * Y s ω +
          (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) * Φh s ω) ^ 2 :=
      continuous_const.mul (hGh_cont.pow 2)
    refine (integrableOn_Ioc_of_continuous hcont_mul T).congr_fun ?_ measurableSet_Ioc
    intro s hs
    have hmax : max 0 ((T : ℝ) - (s : ℝ)) = (T : ℝ) - (s : ℝ) :=
      max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))
    dsimp only [Gh]
    rw [dualDensityDrift_apply, ite_eq_left hs.2, hmax, ← ouDrift_apply μ S₀ W s ω]
  have hV_int : (∫ s in Ioc 0 T, hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) ∂nnvolume) =
      ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t := by
    have hcongr : (∫ s in Ioc 0 T, hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) ∂nnvolume) =
        ∫ s in Ioc 0 T, hedgingValueKernel δ ((T : ℝ) - (s : ℝ)) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
    rw [hcongr, setIntegral_Ioc_nnvolume_eq_intervalIntegral_real T
      (fun u ↦ hedgingValueKernel δ ((T : ℝ) - u)),
      intervalIntegral.integral_comp_sub_left (f := hedgingValueKernel δ) (T : ℝ)]
    simp
  have hμ_int : (∫ s in Ioc 0 T, μQ s ω ∂nnvolume) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t) -
        (∫ s in Ioc 0 T, Φh s ω * Y s ω ∂nnvolume) +
        (1 / (2 * δ)) * (∫ s in Ioc 0 T, (φh s ω) ^ 2 ∂nnvolume) +
        (1 / 2 : ℝ) * itoQuadVar Gh T ω := by
    have hcongr : (∫ s in Ioc 0 T, μQ s ω ∂nnvolume) =
        ∫ s in Ioc 0 T, ((1 / 2 : ℝ) * hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) -
          Φh s ω * Y s ω + (1 / (2 * δ)) * (φh s ω) ^ 2 + (1 / 2 : ℝ) * (Gh s ω) ^ 2)
          ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [μQ, μQ₀]; rw [riccatiP11_apply, ite_eq_left hs.2]
    have hI12 : IntegrableOn
        (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) -
          Φh s ω * Y s ω) (Ioc 0 T) nnvolume := hI₁.sub hI₂
    have hI123 : IntegrableOn
        (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) -
          Φh s ω * Y s ω + (1 / (2 * δ)) * (φh s ω) ^ 2) (Ioc 0 T) nnvolume := hI12.add hI₃
    rw [hcongr, integral_add hI123 hI₄, integral_add hI12 hI₃, integral_sub hI₁ hI₂,
      integral_const_mul, integral_const_mul, integral_const_mul, hV_int, itoQuadVar_apply]
  change ((1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Ys T ω) ^ 2 +
      riccatiP12 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Ys T ω * Φh T ω)) +
      (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Φh T ω) ^ 2 =
    ((1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Ys 0 ω) ^ 2 +
      riccatiP12 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Ys 0 ω * Φh 0 ω)) +
      (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Φh 0 ω) ^ 2 +
    (∫ s in Ioc 0 T, μQ s ω ∂nnvolume) + hW.localItoIntegral σQ T ω at hQT
  rw [hQ_at_T, hQ_at_0, hμ_int, hσTω] at hQT
  rw [optimalCertaintyEquivalent_apply]
  linarith [hVω]

/-- Exact exponential Riccati–Itô factorization:
almost surely under `P`,
$$\exp\bigl(-V_T^{\Phi_0, \hat{\phi}}\bigr)
= \exp(-C_0)\,\mathcal{E}(\hat{G} \bullet W)_T.$$ -/
theorem exp_neg_portfolioWealth_optimal_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    (fun ω ↦ Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω)) =ᵐ[P]
      fun ω ↦ Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T) *
        hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω := by
  filter_upwards [riccatiQuadForm_ito_factorization hW hWc hδ Φ₀ μ S₀ T] with ω hω
  rw [hω, hW.stochasticExp_apply, ← Real.exp_add]
  congr 1; ring

/-- Uniform small-step subinterval Novikov integrability for the dual density drift
`dualDensityDrift δ Φ₀ μ S₀ W T`: there exists `Δ > 0` such that on every subinterval
`(a, b] ⊆ (0, T]` with `b - a ≤ Δ`, `exp ((1 / 2) * ∫ s in Ioc a b, (Gh s ω)^2)`
is `P`-integrable. -/
theorem novikov_dualDensityDrift_subinterval {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ a b : ℝ≥0, a ≤ b → b ≤ T → (b : ℝ) - (a : ℝ) ≤ Δ →
      Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
        ∫ s in Ioc a b, (dualDensityDrift δ Φ₀ μ S₀ W T s ω) ^ 2 ∂nnvolume)) P := by
  obtain ⟨ε, hε_pos, hint_S⟩ := (exists_integrable_exp_mul_sup_sq_ouStockPrice hW hWc μ S₀ T).2
  obtain ⟨C₃, C₄, hC₃_nn, hC₄_nn, hlin⟩ :=
    exists_linear_bound_dualDensityDrift (W := W) hδ Φ₀ μ S₀ T
  let Δ : ℝ := ε / (C₄ ^ 2 + 1)
  have hΔ_pos : 0 < Δ := div_pos hε_pos (by positivity)
  refine ⟨Δ, hΔ_pos, fun a b hab _ hba_le ↦ ?_⟩
  have hGh_loc := locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  let Gh := dualDensityDrift δ Φ₀ μ S₀ W T
  have hGh_cont (ω : Ω) : Continuous fun t : ℝ≥0 ↦
      riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) * ouDrift μ S₀ W t ω +
        (riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) - 1) *
          optimalSharePosition δ Φ₀ μ S₀ W T t ω := by
    have hp11 : Continuous fun t : ℝ≥0 ↦ riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) :=
      (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
        (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
        fun _ ↦ le_max_left 0 _
    have hp12 : Continuous fun t : ℝ≥0 ↦ riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) :=
      (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
        (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
        fun _ ↦ le_max_left 0 _
    exact (hp11.mul (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω)))).add
      ((hp12.sub continuous_const).mul (continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)))
  have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      ∫ s in Ioc a b, (Gh s ω) ^ 2 ∂nnvolume)) P := by
    let g : Ω → ℝ := fun ω ↦ itoQuadVar Gh b ω - itoQuadVar Gh a ω
    have hdiff : (fun ω ↦ ∫ s in Ioc a b, (Gh s ω) ^ 2 ∂nnvolume) = g := by
      ext ω; dsimp only [g]
      rw [itoQuadVar_apply, itoQuadVar_apply]
      have hsq_b : IntegrableOn (fun s ↦ (Gh s ω) ^ 2) (Ioc 0 b) nnvolume := by
        have hint0 := integrableOn_Ioc_of_continuous ((hGh_cont ω).pow 2) b
        refine (hint0.indicator (measurableSet_Iic (a := T))).congr_fun ?_ measurableSet_Ioc
        intro s _
        by_cases hs : s ≤ T
        · have hmax : max 0 ((T : ℝ) - (s : ℝ)) = (T : ℝ) - (s : ℝ) :=
            max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))
          rw [indicator_of_mem hs]; dsimp only [Pi.pow_apply, Gh]
          rw [dualDensityDrift_apply, ite_eq_left hs, ← ouDrift_apply, hmax]
        · rw [indicator_of_notMem hs]; dsimp only [Gh]
          rw [dualDensityDrift_apply, ite_eq_right hs]; ring
      have h0a : (0 : ℝ≥0) ≤ a := bot_le
      have hun : Ioc 0 a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc h0a hab
      rw [← hun, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hsq_b.mono_set (Ioc_subset_Ioc_right hab))
        (hsq_b.mono_set (Ioc_subset_Ioc_left h0a))]
      exact (add_sub_cancel_left _ _).symm
    have hsm_g : StronglyMeasurable g := by
      have hqb := ((isStronglyPredictable_itoQuadVar hGh_loc.isStronglyPredictable).stronglyAdapted
        b).mono (ℱ.le b)
      have hqa := ((isStronglyPredictable_itoQuadVar hGh_loc.isStronglyPredictable).stronglyAdapted
        a).mono (ℱ.le a)
      exact hqb.sub hqa
    simp_rw [congrFun hdiff]
    exact (Real.continuous_exp.comp_stronglyMeasurable (hsm_g.const_mul _)).aestronglyMeasurable
  refine (hint_S.const_mul (Real.exp (Δ * C₃ ^ 2))).mono' haesm (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hSc := continuous_ouStockPrice μ S₀ (hWc ω)
  let M : ℝ := pathSupSq (ouStockPrice μ S₀ W) T ω
  have hM_nn : 0 ≤ M := pathSupSq_nonneg T hSc
  have hpt_le (s : ℝ≥0) : (Gh s ω) ^ 2 ≤ 2 * C₃ ^ 2 + 2 * C₄ ^ 2 * M := by
    have h1 := hlin s (hWc ω)
    have hsq : (Gh s ω) ^ 2 ≤ (C₃ + C₄ * Real.sqrt M) ^ 2 := by
      rw [← sq_abs (Gh s ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2 : (C₃ + C₄ * Real.sqrt M) ^ 2 ≤ 2 * C₃ ^ 2 + 2 * (C₄ * Real.sqrt M) ^ 2 := by
      nlinarith [sq_nonneg (C₃ - C₄ * Real.sqrt M)]
    calc (Gh s ω) ^ 2 ≤ 2 * C₃ ^ 2 + 2 * (C₄ * Real.sqrt M) ^ 2 := hsq.trans h2
      _ = 2 * C₃ ^ 2 + 2 * C₄ ^ 2 * M := by rw [mul_pow, Real.sq_sqrt hM_nn]; ring
  have hGh_int : IntegrableOn (fun s ↦ (Gh s ω) ^ 2) (Ioc a b) nnvolume := by
    have hint0 := integrableOn_Ioc_of_continuous ((hGh_cont ω).pow 2) b
    refine ((hint0.indicator (measurableSet_Iic (a := T))).congr_fun ?_
      measurableSet_Ioc).mono_set (Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ a))
    intro s _
    by_cases hs : s ≤ T
    · have hmax : max 0 ((T : ℝ) - (s : ℝ)) = (T : ℝ) - (s : ℝ) :=
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))
      rw [indicator_of_mem hs]; dsimp only [Pi.pow_apply, Gh]
      rw [dualDensityDrift_apply, ite_eq_left hs, ← ouDrift_apply, hmax]
    · rw [indicator_of_notMem hs]; dsimp only [Gh]
      rw [dualDensityDrift_apply, ite_eq_right hs]; ring
  have hint_bnd : (∫ s in Ioc a b, (Gh s ω) ^ 2 ∂nnvolume) ≤
      ((b : ℝ) - (a : ℝ)) * (2 * C₃ ^ 2 + 2 * C₄ ^ 2 * M) := by
    have hconst := integrableOn_const (μ := nnvolume) (s := Ioc a b)
      (C := 2 * C₃ ^ 2 + 2 * C₄ ^ 2 * M) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    calc ∫ s in Ioc a b, (Gh s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc a b, (2 * C₃ ^ 2 + 2 * C₄ ^ 2 * M) ∂nnvolume :=
          setIntegral_mono_on hGh_int hconst measurableSet_Ioc fun s _ ↦ hpt_le s
      _ = ((b : ℝ) - (a : ℝ)) * (2 * C₃ ^ 2 + 2 * C₄ ^ 2 * M) := by
          rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
            NNReal.coe_sub hab, smul_eq_mul]
  have hΔC4 : Δ * C₄ ^ 2 ≤ ε := by
    dsimp only [Δ]
    have hpos : (0 : ℝ) < C₄ ^ 2 + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [hε_pos]
  calc (1 / 2 : ℝ) * ∫ s in Ioc a b, (Gh s ω) ^ 2 ∂nnvolume
      ≤ (1 / 2 : ℝ) * (((b : ℝ) - (a : ℝ)) * (2 * C₃ ^ 2 + 2 * C₄ ^ 2 * M)) :=
        mul_le_mul_of_nonneg_left hint_bnd (by positivity)
    _ ≤ (1 / 2 : ℝ) * (Δ * (2 * C₃ ^ 2 + 2 * C₄ ^ 2 * M)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hba_le (by positivity)) (by positivity)
    _ = Δ * C₃ ^ 2 + (Δ * C₄ ^ 2) * M := by ring
    _ ≤ Δ * C₃ ^ 2 + ε * M := by gcongr

/-- Global horizon-stopped Novikov martingale property of the dual density process
`t ↦ hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) (min t T)` (`0 < δ`). -/
theorem martingale_stochasticExp_dualDensityDrift_min {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    Martingale (fun t ↦ hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) (min t T)) ℱ P := by
  obtain ⟨Δ, hΔ_pos, hstep⟩ := novikov_dualDensityDrift_subinterval hW hWc hδ Φ₀ μ S₀ T
  exact martingale_stochasticExp_min_of_subinterval_novikov hW (.of_forall hWc)
    (locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T) hΔ_pos hstep

/-- Unit normalization `∫ hW.stochasticExp (dualDensityDrift ...) T dP = 1` (`0 < δ`). -/
theorem integral_stochasticExp_dualDensityDrift_eq_one {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    ∫ ω, hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω ∂P = 1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmart := martingale_stochasticExp_dualDensityDrift_min hW hWc hδ Φ₀ μ S₀ T
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := .of_forall hWc
  have hGh := locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T
  have h1 := hmart.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
  simp only [setIntegral_univ, min_self, min_eq_left (zero_le (a := T))] at h1
  rw [← h1, integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hGh)]
  simp

/-- Integrability and exact expectation of `exp (-V_T^{Φ₀, φ̂})` under `P`:
$$\mathbb{E}_P\bigl[\exp(-V_T^{\Phi_0, \hat{\phi}})\bigr] = \exp(-C_0).$$ -/
theorem integral_exp_neg_portfolioWealth_optimal {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω)) P ∧
      ∫ ω, Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) ∂P =
        Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T) := by
  have hmart := martingale_stochasticExp_dualDensityDrift_min hW hWc hδ Φ₀ μ S₀ T
  have hZ_int : Integrable (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T) P := by
    simpa only [min_self] using hmart.integrable T
  have hae := exp_neg_portfolioWealth_optimal_ae_eq hW hWc hδ Φ₀ μ S₀ T
  refine ⟨(hZ_int.const_mul _).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul,
    integral_stochasticExp_dualDensityDrift_eq_one hW hWc hδ Φ₀ μ S₀ T, mul_one]

/-- Exact expected exponential utility of `optimalFeedbackStrategy` for general initial holding
$\Phi_0$:
$$\mathbb{E}_P\bigl[-\exp(-V_T^{\Phi_0, \hat{\phi}})\bigr] = -\exp(-C_0).$$ -/
theorem expectedExpUtility_optimalFeedbackStrategy {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) =
      -Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T) := by
  simp only [expectedExpUtility_apply, expUtility_apply, neg_mul, one_mul, integral_neg]
  rw [(integral_exp_neg_portfolioWealth_optimal hW hWc hδ Φ₀ μ S₀ T).2]

/-- Exact expected exponential utility of `optimalFeedbackStrategy` at zero initial shares
$\Phi_0 = 0$, matching `\eqref{value}`:
$$\mathbb{E}_P\bigl[-\exp(-V_T^{0, \hat{\phi}})\bigr]
= -\exp\!\left(-\frac{1}{2}\mathcal{V}(\delta, T)(\mu - S_0)^2
- \frac{1}{2}\int_0^T \mathcal{V}(\delta, t)\,\mathrm{d}t\right).$$ -/
theorem expectedExpUtility_optimalFeedbackStrategy_zero {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (μ S₀ : ℝ) (T : ℝ≥0) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ 0 μ S₀ W T) T ω) =
      -Real.exp (-(1 / 2 : ℝ) * hedgingValueKernel δ T * (μ - S₀) ^ 2 -
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t) := by
  rw [expectedExpUtility_optimalFeedbackStrategy hW hWc hδ 0 μ S₀ T,
    optimalCertaintyEquivalent_zero]
  congr 2; ring

end RiccatiItoFactorization

end Papers.arxiv_2509_25472

end
