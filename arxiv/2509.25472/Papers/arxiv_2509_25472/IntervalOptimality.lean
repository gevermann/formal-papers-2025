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

public import Papers.arxiv_2509_25472.PrimalOptimality

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

/-!
# Interval Wealth Decomposition and Dynamic Programming Optimality

This module proves the interval dynamic-programming results from Section 2 (lines 428–478) of
`arxiv.tex`:

1. Almost-sure wealth decomposition `V_T^{Φ₀, φ} - V_{t₀}^{Φ₀, φ} = V_{[t₀, T]}^{Φ_{t₀}, φ}`
   for every admissible optional strategy `φ ∈ 𝒜` (`t₀ ≤ T`).
2. Exponential Riccati–Itô factorization on `[t₀, T]` for `optimalFeedbackStrategy`.
3. Unconditional extended-nonnegative (`∫⁻`) and conditional (`P[· | ℱ t₀]`)
   dynamic-programming inequalities showing that replacing `optimalFeedbackStrategy` by any
   admissible continuation `φ` on `[t₀, T]` cannot strictly improve conditional expected
   exponential utility given `ℱ t₀`.

## Main declarations

* `portfolioWealth_sub_eq_intervalPortfolioWealth_of_isAdmissibleStrategy`
  (in `Papers.«arxiv-2509.25472»`): pathwise almost-sure wealth additivity for optional admissible
  strategies.
* `Papers.«arxiv-2509.25472».exp_neg_intervalPortfolioWealth_optimal`: Riccati–Itô exponential
  factorization of interval wealth on `[t₀, T]`.
* `Papers.«arxiv-2509.25472».setLintegral_exp_neg_portfolioWealth_optimal_le_glued`,
  `Papers.«arxiv-2509.25472».condExp_exp_neg_portfolioWealth_optimal_le_glued`: unconditional and
  conditional dynamic-programming optimality of `optimalFeedbackStrategy` on `[t₀, T]`.

## Source correspondence

* Section 2, lines 428–478 of `arxiv.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### Interval Wealth Identity, Factorization, and Conditional Optimality on $[t_0, T]$ -/

section IntervalWealth

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma stronglyMeasurable_uncurry_opt {ℱ : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyOptional ℱ φ) :
    StronglyMeasurable (Function.uncurry φ) :=
  ((ℱ.stronglyMeasurable_progressive_iff).mpr hφ.isStronglyProgressive_nnreal).mono
    ℱ.progressive_le_prod

/-- Almost-sure dynamic-programming wealth decomposition on $[t_0, T]$ for any admissible
strategy `φ ∈ 𝒜` (`t₀ ≤ T`):
$$V_T^{\Phi_0,\phi} - V_{t_0}^{\Phi_0,\phi} = V_{[t_0, T]}^{\Phi_{t_0},\phi}.$$ -/
theorem portfolioWealth_sub_eq_intervalPortfolioWealth_of_isAdmissibleStrategy
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (δ Φ₀ μ S₀ : ℝ)
    {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T) {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) :
    (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ T ω -
        portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ t₀ ω) =ᵐ[P]
      fun ω ↦ intervalPortfolioWealth δ (sharePosition Φ₀ φ t₀ ω)
        (ouStockPrice μ S₀ W) φ t₀ T ω := by
  have hφ_sm := stronglyMeasurable_uncurry_opt hφ.1
  filter_upwards [hφ.2] with ω hsq
  have hφ_meas : AEStronglyMeasurable (fun t : ℝ≥0 ↦ φ t ω) (nnvolume.restrict (Ioc 0 T)) :=
    (hφ_sm.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact portfolioWealth_sub_eq_intervalPortfolioWealth δ Φ₀ ht₀
    (continuous_ouStockPrice μ S₀ (hWc ω)) hφ_meas hsq

private lemma setIntegral_Ioc_sub {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T) {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Ioc 0 T) nnvolume) :
    (∫ s in Ioc 0 T, f s ∂nnvolume) - (∫ s in Ioc 0 t₀, f s ∂nnvolume) =
      ∫ s in Ioc t₀ T, f s ∂nnvolume := by
  have hun : Ioc 0 t₀ ∪ Ioc t₀ T = Ioc 0 T := Ioc_union_Ioc_eq_Ioc bot_le ht₀
  rw [← hun, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right ht₀))
    (hf.mono_set (Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ t₀)))]
  ring

private lemma continuous_riccatiP11_cut_local {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun u : ℝ ↦ riccatiP11 δ (max 0 ((T : ℝ) - u)) :=
  (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP12_cut_local {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun u : ℝ ↦ riccatiP12 δ (max 0 ((T : ℝ) - u)) :=
  (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

/-- Exponential Riccati–Itô factorization for interval portfolio wealth on $[t_0, T]$ (`t₀ ≤ T`):
almost surely under `P`,
$$\exp\bigl(-V_{[t_0, T]}^{\hat{\Phi}_{t_0}, \hat{\phi}}\bigr)
  = \exp\Bigl(-q(\delta, T - t_0, \mu - S_{t_0}, \hat{\Phi}_{t_0})
    - \frac{1}{2}\int_0^{T - t_0} \mathcal{V}(\delta, u)\,\mathrm{d}u\Bigr)
    \frac{\mathcal{E}(\hat{G} \bullet W)_T}{\mathcal{E}(\hat{G} \bullet W)_{t_0}}.$$ -/
theorem exp_neg_intervalPortfolioWealth_optimal {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T) :
    (fun ω ↦ Real.exp (-intervalPortfolioWealth δ
        (optimalSharePosition δ Φ₀ μ S₀ W T t₀ ω) (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) t₀ T ω)) =ᵐ[P]
      fun ω ↦ Real.exp (-(riccatiQuadForm δ ((T : ℝ) - (t₀ : ℝ))
          (μ - ouStockPrice μ S₀ W t₀ ω) (optimalSharePosition δ Φ₀ μ S₀ W T t₀ ω) +
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..((T : ℝ) - (t₀ : ℝ)), hedgingValueKernel δ u)) *
        (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω /
          hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) t₀ ω) := by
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
    have hsub := isItoProcess_sub
      (IsItoProcess.const hW hc (ξ := fun _ ↦ μ) stronglyMeasurable_const) hS_ito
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
        (((contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.sub
          continuousOn_const).pow 2)).const_mul _)
      (fun u hu ↦ (riccati_ode_P22 hδ hu).const_mul (1 / 2 : ℝ))
  have hQ_ito := ((isItoProcess_mul hp11_ito (isItoProcess_sq hYs_ito)).add
    (isItoProcess_mul hp12_ito (isItoProcess_mul hYs_ito hΦ_ito))).add
    (isItoProcess_mul hp22_ito (isItoProcess_sq hΦ_ito))
  have hGh_loc := locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T
  have hΦ_loc : LocallyBrownianIntegrable ℱ P Φh :=
    locallyBrownianIntegrable_of_continuous
      (stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW_adp hWc T)
      (fun ω ↦ continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω))
  have hY_adp : StronglyAdapted ℱ Y := fun s ↦
    stronglyMeasurable_const.sub (stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc s)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    StronglyAdapted.isStronglyPredictable_of_continuous hY_adp fun ω ↦
      continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  have hφ_pred : IsStronglyPredictable ℱ φh :=
    (stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW_adp hWc
      T).isStronglyPredictable_of_continuous fun ω ↦
        continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
  have hp11_pred : IsStronglyPredictable ℱ
      (fun t _ ↦ riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ)))) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦
      (continuous_riccatiP11_cut_local hδ T).comp NNReal.continuous_coe
  let μQ₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (1 / 2 : ℝ) * riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) - Φh t ω * Y t ω +
      (1 / (2 * δ)) * (φh t ω) ^ 2 + (1 / 2 : ℝ) * (Gh t ω) ^ 2
  let μQ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then μQ₀ t ω else 0
  let σQ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then -(Gh t ω + Φh t ω) else 0
  have hμQ_pred : IsStronglyPredictable ℱ μQ := isStronglyPredictable_ite_le_const T
    ((((hp11_pred.const_mul (1 / 2 : ℝ)).sub (hΦ_loc.isStronglyPredictable.mul hY_pred)).add
      ((hφ_pred.pow 2).const_mul (1 / (2 * δ)))).add
      ((hGh_loc.isStronglyPredictable.pow 2).const_mul (1 / 2 : ℝ)))
  have hσQ_pred : IsStronglyPredictable ℱ σQ := isStronglyPredictable_ite_le_const T
    (hGh_loc.isStronglyPredictable.add hΦ_loc.isStronglyPredictable).neg
  have hQ_clean := isItoProcess_congr hQ_ito hμQ_pred hσQ_pred
    (.of_forall fun ω t ↦ by
      simp only [Pi.add_apply, Pi.zero_apply, zero_mul, add_zero, mul_zero, WithTop.coe_le_coe]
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
        rw [hmin, hmax, hYst, hφt, hGht]; field_simp [hδ.ne']; ring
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
        simp only [ht, ↓reduceIte]; rw [hmin, hYst, hGht]; dsimp only [Φh, Gh, Y]; ring
      · simp only [ht, ↓reduceIte]; ring)
  have hstop : hW.localItoIntegral σQ ≡ᵐ[P]
      stoppedProcess (hW.localItoIntegral (-(Gh + Φh))) (fun _ ↦ (T : WithTop ℝ≥0)) :=
    (hW.localItoIntegral_congr_indist hc hQ_clean.locallyBrownianIntegrable_diff
      ((hGh_loc.add hΦ_loc).neg.ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        dsimp only [σQ]; simp only [WithTop.coe_le_coe, Pi.neg_apply]; rfl).trans
      (hW.localItoIntegral_ite_le_indist hc (hGh_loc.add hΦ_loc).neg (isStoppingTime_const ℱ T))
  have hprod := isItoProcess_mul hΦ_ito hS_ito
  have h1_mul : (fun t ω ↦ Φh t ω * (1 : ℝ≥0 → Ω → ℝ) t ω + S t ω * (0 : ℝ≥0 → Ω → ℝ) t ω) =
      Φh := by ext t ω; simp
  rw [h1_mul] at hprod
  filter_upwards [hQ_clean.eq_indist, hstop,
    hW.localItoIntegral_neg_indist hc (hGh_loc.add hΦ_loc),
    hW.localItoIntegral_add_indist hc hGh_loc hΦ_loc,
    hprod.eq_indist] with ω hQω hsω hnegω haddω hPω
  have hσ_at (t : ℝ≥0) (ht : t ≤ T) : hW.localItoIntegral σQ t ω =
      -(hW.localItoIntegral Gh t ω + hW.localItoIntegral Φh t ω) := by
    have hst : stoppedProcess (hW.localItoIntegral (-(Gh + Φh)))
        (fun _ ↦ (T : WithTop ℝ≥0)) t ω = hW.localItoIntegral (-(Gh + Φh)) t ω :=
      stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr ht)
    have heq1 : -(Gh + Φh) = -fun t ω ↦ dualDensityDrift δ Φ₀ μ S₀ W T t ω + Φh t ω := rfl
    rw [hsω t, hst, heq1, hnegω t, Pi.neg_apply]
    change -(hW.localItoIntegral (dualDensityDrift δ Φ₀ μ S₀ W T + Φh) t ω) = _
    rw [haddω t, Pi.add_apply]; rfl
  have hΦ_cont : Continuous fun s : ℝ≥0 ↦ Φh s ω :=
    continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)
  have hY_cont : Continuous fun s : ℝ≥0 ↦ Y s ω :=
    continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  have hφ_cont : Continuous fun s : ℝ≥0 ↦ φh s ω :=
    continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
  have hS_cont : Continuous fun s : ℝ≥0 ↦ S s ω := continuous_ouStockPrice μ S₀ (hWc ω)
  have hp11_cont : Continuous fun s : ℝ≥0 ↦ riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
    (continuous_riccatiP11_cut_local hδ T).comp NNReal.continuous_coe
  have hp12_cont : Continuous fun s : ℝ≥0 ↦ riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
    (continuous_riccatiP12_cut_local hδ T).comp NNReal.continuous_coe
  have hK_cont : Continuous fun s : ℝ≥0 ↦ hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) :=
    (continuousOn_hedgingValueKernel hδ).comp_continuous
      (continuous_const.max (continuous_const.sub NNReal.continuous_coe)) fun _ ↦ le_max_left 0 _
  have hGh_cont : Continuous fun s : ℝ≥0 ↦
      riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * Y s ω +
        (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) * Φh s ω :=
    (hp11_cont.mul hY_cont).add ((hp12_cont.sub continuous_const).mul hΦ_cont)
  have hI₁ : IntegrableOn
      (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))))
      (Ioc t₀ T) nnvolume :=
    (integrableOn_Ioc_of_continuous (continuous_const.mul hK_cont) T).mono_set
      (Ioc_subset_Ioc_left bot_le)
  have hI₂ : IntegrableOn (fun s : ℝ≥0 ↦ Φh s ω * Y s ω) (Ioc t₀ T) nnvolume :=
    (integrableOn_Ioc_of_continuous (hΦ_cont.mul hY_cont) T).mono_set (Ioc_subset_Ioc_left bot_le)
  have hI₃ : IntegrableOn (fun s : ℝ≥0 ↦ (1 / (2 * δ)) * (φh s ω) ^ 2) (Ioc t₀ T) nnvolume :=
    (integrableOn_Ioc_of_continuous (continuous_const.mul (hφ_cont.pow 2)) T).mono_set
      (Ioc_subset_Ioc_left bot_le)
  have hGh_sq_T : IntegrableOn (fun s ↦ (Gh s ω) ^ 2) (Ioc 0 T) nnvolume := by
    refine (integrableOn_Ioc_of_continuous (hGh_cont.pow 2) T).congr_fun ?_ measurableSet_Ioc
    intro s hs
    have hmax : max 0 ((T : ℝ) - (s : ℝ)) = (T : ℝ) - (s : ℝ) :=
      max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))
    dsimp only [Pi.pow_apply, Gh]
    rw [dualDensityDrift_apply, ite_eq_left hs.2, hmax, ← ouDrift_apply]
  have hI₄ : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * (Gh s ω) ^ 2) (Ioc t₀ T) nnvolume :=
    (hGh_sq_T.mono_set (Ioc_subset_Ioc_left bot_le)).const_mul (1 / 2 : ℝ)
  have hμQ_on_T : IntegrableOn (fun s ↦ μQ s ω) (Ioc 0 T) nnvolume := by
    have hcont_all : Continuous fun s : ℝ≥0 ↦
        (1 / 2 : ℝ) * riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) - Φh s ω * Y s ω +
          (1 / (2 * δ)) * (φh s ω) ^ 2 +
          (1 / 2 : ℝ) * (riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * Y s ω +
            (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) * Φh s ω) ^ 2 :=
      (((continuous_const.mul hp11_cont).sub (hΦ_cont.mul hY_cont)).add
        (continuous_const.mul (hφ_cont.pow 2))).add (continuous_const.mul (hGh_cont.pow 2))
    exact (integrableOn_Ioc_of_continuous hcont_all T).congr_fun (fun s hs ↦ by
      have hmax : max 0 ((T : ℝ) - (s : ℝ)) = (T : ℝ) - (s : ℝ) :=
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))
      dsimp only [μQ, μQ₀, Gh]
      rw [ite_eq_left hs.2, dualDensityDrift_apply, ite_eq_left hs.2, ← ouDrift_apply μ S₀ W s ω,
        hmax]) measurableSet_Ioc
  have hK_int : (∫ s in Ioc t₀ T, hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) ∂nnvolume) =
      ∫ u in (0 : ℝ)..((T : ℝ) - (t₀ : ℝ)), hedgingValueKernel δ u := by
    have hK0 : IntegrableOn (fun s : ℝ≥0 ↦ hedgingValueKernel δ ((T : ℝ) - (s : ℝ)))
        (Ioc 0 T) nnvolume :=
      (integrableOn_Ioc_of_continuous hK_cont T).congr_fun (fun s hs ↦ by
        dsimp only; rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))])
        measurableSet_Ioc
    have hcongr : (∫ s in Ioc t₀ T, hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) ∂nnvolume) =
        ∫ s in Ioc t₀ T, hedgingValueKernel δ ((T : ℝ) - (s : ℝ)) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
    rw [hcongr, ← setIntegral_Ioc_sub ht₀ hK0,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral_real T
        (fun u ↦ hedgingValueKernel δ ((T : ℝ) - u)),
      setIntegral_Ioc_nnvolume_eq_intervalIntegral_real t₀
        (fun u ↦ hedgingValueKernel δ ((T : ℝ) - u)),
      intervalIntegral.integral_comp_sub_left (f := hedgingValueKernel δ) (T : ℝ),
      intervalIntegral.integral_comp_sub_left (f := hedgingValueKernel δ) (T : ℝ),
      sub_zero, sub_self]
    have hsub_sub : Icc ((T : ℝ) - (t₀ : ℝ)) (T : ℝ) ⊆ Ici 0 := fun x hx ↦
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀)).trans hx.1
    have hK_int_0 : IntervalIntegrable (hedgingValueKernel δ) volume 0 ((T : ℝ) - (t₀ : ℝ)) :=
      ((continuousOn_hedgingValueKernel hδ).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀))
    have hK_int_sub : IntervalIntegrable (hedgingValueKernel δ) volume
        ((T : ℝ) - (t₀ : ℝ)) (T : ℝ) :=
      ((continuousOn_hedgingValueKernel hδ).mono hsub_sub).intervalIntegrable_of_Icc
        (sub_le_self (T : ℝ) t₀.coe_nonneg)
    rw [← intervalIntegral.integral_add_adjacent_intervals hK_int_0 hK_int_sub]
    ring
  have hqv_diff : (∫ s in Ioc t₀ T, (Gh s ω) ^ 2 ∂nnvolume) =
      itoQuadVar Gh T ω - itoQuadVar Gh t₀ ω := by
    rw [itoQuadVar_apply, itoQuadVar_apply, setIntegral_Ioc_sub ht₀ hGh_sq_T]
  have hμQ_int : (∫ s in Ioc t₀ T, μQ s ω ∂nnvolume) =
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..((T : ℝ) - (t₀ : ℝ)), hedgingValueKernel δ u) -
        (∫ s in Ioc t₀ T, Φh s ω * Y s ω ∂nnvolume) +
        (1 / (2 * δ)) * (∫ s in Ioc t₀ T, (φh s ω) ^ 2 ∂nnvolume) +
        (1 / 2 : ℝ) * (itoQuadVar Gh T ω - itoQuadVar Gh t₀ ω) := by
    have hcongr : (∫ s in Ioc t₀ T, μQ s ω ∂nnvolume) =
        ∫ s in Ioc t₀ T, ((1 / 2 : ℝ) * hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) -
          Φh s ω * Y s ω + (1 / (2 * δ)) * (φh s ω) ^ 2 + (1 / 2 : ℝ) * (Gh s ω) ^ 2)
          ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [μQ, μQ₀]; rw [riccatiP11_apply, ite_eq_left hs.2]
    have hI12 : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) *
        hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) - Φh s ω * Y s ω)
        (Ioc t₀ T) nnvolume := hI₁.sub hI₂
    have hI123 : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) *
        hedgingValueKernel δ (max 0 ((T : ℝ) - (s : ℝ))) - Φh s ω * Y s ω +
        (1 / (2 * δ)) * (φh s ω) ^ 2) (Ioc t₀ T) nnvolume := hI12.add hI₃
    rw [hcongr, integral_add hI123 hI₄, integral_add hI12 hI₃, integral_sub hI₁ hI₂,
      integral_const_mul, integral_const_mul, integral_const_mul, hK_int, hqv_diff]
  have hQT := hQω T
  have hQt0 := hQω t₀
  simp only [Pi.add_apply] at hQT hQt0
  have hQ_at_T :
      (1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Ys T ω) ^ 2 +
        riccatiP12 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Ys T ω * Φh T ω) +
        (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Φh T ω) ^ 2 = 0 := by
    rw [min_self, sub_self, riccatiP11_zero hδ.le, riccatiP12_zero, riccatiP22_zero]; ring
  have hQ_at_t0 :
      (1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min t₀ T : ℝ≥0) : ℝ)) * (Ys t₀ ω) ^ 2 +
        riccatiP12 δ ((T : ℝ) - ((min t₀ T : ℝ≥0) : ℝ)) * (Ys t₀ ω * Φh t₀ ω) +
        (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min t₀ T : ℝ≥0) : ℝ)) * (Φh t₀ ω) ^ 2 =
      riccatiQuadForm δ ((T : ℝ) - (t₀ : ℝ)) (μ - S t₀ ω) (Φh t₀ ω) := by
    rw [min_eq_left ht₀, hYs_eq t₀ ω, min_eq_left ht₀, riccatiQuadForm_apply]
    have hYt0 : Y t₀ ω = μ - S t₀ ω := rfl
    rw [hYt0]; ring
  dsimp only [Ys, Φh] at hQ_at_T hQ_at_t0
  rw [hQ_at_T, hσ_at T le_rfl] at hQT
  rw [hQ_at_t0, hσ_at t₀ ht₀] at hQt0
  have hΦ_diff : Φh T ω = Φh t₀ ω + ∫ s in Ioc t₀ T, φh s ω ∂nnvolume := by
    have hT_eq := optimalSharePosition_eq_sharePosition hδ Φ₀ μ S₀ (T := T) (t := T) le_rfl (hWc ω)
    have ht0_eq := optimalSharePosition_eq_sharePosition hδ Φ₀ μ S₀ (T := T) (t := t₀) ht₀ (hWc ω)
    have hφ_on := integrableOn_Ioc_of_continuous hφ_cont T
    dsimp only [Φh, φh]
    rw [hT_eq, ht0_eq, sharePosition_apply, sharePosition_apply, ← setIntegral_Ioc_sub ht₀ hφ_on]
    ring
  have hSφ_on : IntegrableOn (fun s ↦ S s ω * φh s ω) (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (hS_cont.mul hφ_cont) T
  have hΦY_on : IntegrableOn (fun s ↦ Φh s ω * Y s ω) (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (hΦ_cont.mul hY_cont) T
  have hP_on : IntegrableOn (fun s ↦ Φh s ω * Y s ω + S s ω * (if s ≤ T then φh s ω else 0))
      (Ioc 0 T) nnvolume :=
    (hΦY_on.add hSφ_on).congr_fun
      (fun s hs ↦ by simp only [Pi.add_apply, ite_eq_left hs.2]) measurableSet_Ioc
  have hP_T := hPω T
  have hP_t0 := hPω t₀
  simp only [Pi.zero_apply, add_zero, Pi.one_apply, mul_one] at hP_T hP_t0
  have hP_congr : (∫ s in Ioc t₀ T,
      (Φh s ω * Y s ω + S s ω * (if s ≤ T then φh s ω else 0)) ∂nnvolume) =
      ∫ s in Ioc t₀ T, (Φh s ω * Y s ω + S s ω * φh s ω) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [ite_eq_left hs.2]
  have hP_sub : (∫ s in Ioc 0 T, (Φh s ω * Y s ω + S s ω * (if s ≤ T then φh s ω else 0))
      ∂nnvolume) - (∫ s in Ioc 0 t₀, (Φh s ω * Y s ω + S s ω * (if s ≤ T then φh s ω else 0))
      ∂nnvolume) =
      (∫ s in Ioc t₀ T, Φh s ω * Y s ω ∂nnvolume) +
        (∫ s in Ioc t₀ T, S s ω * φh s ω ∂nnvolume) := by
    rw [setIntegral_Ioc_sub ht₀ hP_on, hP_congr,
      integral_add (hΦY_on.mono_set (Ioc_subset_Ioc_left bot_le))
        (hSφ_on.mono_set (Ioc_subset_Ioc_left bot_le))]
  have hwealth_int : intervalPortfolioWealth δ (Φh t₀ ω) S φh t₀ T ω =
      (Φh T ω * S T ω - Φh t₀ ω * S t₀ ω) - (∫ s in Ioc t₀ T, S s ω * φh s ω ∂nnvolume) -
        (1 / (2 * δ)) * (∫ s in Ioc t₀ T, (φh s ω) ^ 2 ∂nnvolume) := by
    have hφ_sub : IntegrableOn (fun s ↦ φh s ω) (Ioc t₀ T) nnvolume :=
      (integrableOn_Ioc_of_continuous hφ_cont T).mono_set (Ioc_subset_Ioc_left bot_le)
    have heq_sub : (∫ s in Ioc t₀ T, φh s ω * (S T ω - S s ω) ∂nnvolume) =
        (∫ s in Ioc t₀ T, φh s ω ∂nnvolume) * S T ω -
          ∫ s in Ioc t₀ T, S s ω * φh s ω ∂nnvolume := by
      have h1 : (fun s : ℝ≥0 ↦ φh s ω * (S T ω - S s ω)) =
          fun s ↦ φh s ω * S T ω - S s ω * φh s ω := by ext s; ring
      rw [h1, integral_sub (hφ_sub.mul_const (S T ω))
        (hSφ_on.mono_set (Ioc_subset_Ioc_left bot_le)), integral_mul_const]
    rw [intervalPortfolioWealth_apply, heq_sub, hΦ_diff]; ring
  have hμQ_diff := setIntegral_Ioc_sub ht₀ hμQ_on_T
  have hexp_eq : -intervalPortfolioWealth δ (Φh t₀ ω) S φh t₀ T ω =
      -(riccatiQuadForm δ ((T : ℝ) - (t₀ : ℝ)) (μ - S t₀ ω) (Φh t₀ ω) +
          (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..((T : ℝ) - (t₀ : ℝ)), hedgingValueKernel δ u) +
        ((hW.localItoIntegral Gh T ω - (1 / 2 : ℝ) * itoQuadVar Gh T ω) -
          (hW.localItoIntegral Gh t₀ ω - (1 / 2 : ℝ) * itoQuadVar Gh t₀ ω)) := by
    dsimp only [Φh, S, φh, Gh] at hP_T hP_t0 hP_sub hμQ_diff hμQ_int hQT hQt0 hwealth_int ⊢
    linarith [hP_T, hP_t0, hP_sub, hμQ_diff, hμQ_int, hQT, hQt0, hwealth_int]
  rw [hexp_eq, Real.exp_add, Real.exp_sub, hW.stochasticExp_apply, hW.stochasticExp_apply]

/-- Unconditional extended-nonnegative conditional dynamic-programming inequality on `[t₀, T]`:
for any `t₀, T : ℝ≥0`, any `A` with `MeasurableSet[ℱ t₀] A`, and any admissible `φ ∈ 𝒜`, gluing
`φ` after time `t₀` to `optimalFeedbackStrategy` before `t₀` cannot beat
`optimalFeedbackStrategy` on `A`. -/
theorem setLintegral_exp_neg_portfolioWealth_optimal_le_glued {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {t₀ T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ}
    (hφ : IsAdmissibleStrategy ℱ P T φ) {A : Set Ω} (hA : MeasurableSet[ℱ t₀] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω)) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (fun t ω' ↦ if t < t₀ then optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω' else φ t ω')
        T ω)) ∂P := by
  classical
  let S := ouStockPrice μ S₀ W
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let φ_g : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t < t₀ then φh t ω else φ t ω
  let φ_A : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t < t₀ then φh t ω else if ω ∈ A then φ t ω else φh t ω
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hφh_adm : IsAdmissibleStrategy ℱ P T φh :=
    isAdmissibleStrategy_optimalFeedbackStrategy hδ Φ₀ μ S₀ P hW_adp hWc T
  have hφ_g_adm : IsAdmissibleStrategy ℱ P T φ_g := hφh_adm.glue hφ
  let τA : Ω → WithTop ℝ≥0 := fun ω ↦ if ω ∈ A then (t₀ : WithTop ℝ≥0) else ⊤
  have hτA : IsStoppingTime ℱ τA := fun t ↦ by
    by_cases ht : t₀ ≤ t
    · have heq : {ω | τA ω ≤ t} = A := by
        ext ω
        simp only [Set.mem_ofPred_eq, τA]
        split_ifs with hω
        · exact iff_of_true (WithTop.coe_le_coe.mpr ht) hω
        · exact iff_of_false (WithTop.not_top_le_coe t) hω
      exact heq ▸ ℱ.mono ht A hA
    · have heq : {ω | τA ω ≤ t} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, τA]
        split_ifs with hω
        · exact mt WithTop.coe_le_coe.mp ht
        · exact WithTop.not_top_le_coe t
      exact heq ▸ @MeasurableSet.empty _ (ℱ t)
  have hIci_A := hτA.measurableSet_optional_stochasticIntervalIci
  have hIio := (isStoppingTime_const ℱ t₀).measurableSet_optional_stochasticIntervalIio
  have hIci := (isStoppingTime_const ℱ t₀).measurableSet_optional_stochasticIntervalIci
  have hφ_A_opt : IsStronglyOptional ℱ φ_A := by
    have hsm_φh := isStronglyOptional_iff.mp hφh_adm.1
    have hsm_φg := isStronglyOptional_iff.mp hφ_g_adm.1
    have hsm_base : StronglyMeasurable[ℱ.optional]
        ((stochasticIntervalIio (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))).indicator
          (Function.uncurry φh) +
          (stochasticIntervalIci τA).indicator (Function.uncurry φ_g) +
          (stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) \
            stochasticIntervalIci τA).indicator (Function.uncurry φh)) :=
      ((hsm_φh.indicator hIio).add (hsm_φg.indicator hIci_A)).add
        (hsm_φh.indicator (hIci.diff hIci_A))
    have heq : Function.uncurry φ_A =
        (stochasticIntervalIio (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))).indicator
          (Function.uncurry φh) +
          (stochasticIntervalIci τA).indicator (Function.uncurry φ_g) +
          (stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) \
            stochasticIntervalIci τA).indicator (Function.uncurry φh) := by
      ext ⟨t, ω⟩
      simp only [Function.uncurry_apply_pair, Pi.add_apply, φ_A, φ_g]
      by_cases ht : t < t₀
      · have h1 : (t, ω) ∈ stochasticIntervalIio (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) :=
          WithTop.coe_lt_coe.mpr ht
        have h2 : (t, ω) ∉ stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) :=
          fun h ↦ ht.not_ge (WithTop.coe_le_coe.mp h)
        have h3 : (t, ω) ∉ stochasticIntervalIci τA := by
          simp only [mem_stochasticIntervalIci, τA]
          split_ifs
          · exact fun h ↦ ht.not_ge (WithTop.coe_le_coe.mp h)
          · exact WithTop.not_top_le_coe t
        have h23 : (t, ω) ∉ stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) \
            stochasticIntervalIci τA := fun h ↦ h2 h.1
        rw [ite_eq_left ht, indicator_of_mem h1, indicator_of_notMem h3,
          indicator_of_notMem h23]; simp
      · have hge : t₀ ≤ t := le_of_not_gt ht
        have h1 : (t, ω) ∉ stochasticIntervalIio (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) :=
          fun h ↦ ht (WithTop.coe_lt_coe.mp h)
        have h2 : (t, ω) ∈ stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) :=
          WithTop.coe_le_coe.mpr hge
        by_cases hω : ω ∈ A
        · have h3 : (t, ω) ∈ stochasticIntervalIci τA := by
            simp only [mem_stochasticIntervalIci, τA, ite_eq_left hω, WithTop.coe_le_coe]
            exact hge
          have h23 : (t, ω) ∉ stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) \
              stochasticIntervalIci τA := fun h ↦ h.2 h3
          rw [ite_eq_right ht, ite_eq_left hω, indicator_of_notMem h1, indicator_of_mem h3,
            indicator_of_notMem h23]; simp [ht]
        · have h3 : (t, ω) ∉ stochasticIntervalIci τA := by
            simp only [mem_stochasticIntervalIci, τA, ite_eq_right hω]
            exact WithTop.not_top_le_coe t
          have h23 : (t, ω) ∈ stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) \
              stochasticIntervalIci τA := ⟨h2, h3⟩
          rw [ite_eq_right ht, ite_eq_right hω, indicator_of_notMem h1, indicator_of_notMem h3,
            indicator_of_mem h23]; simp
    exact isStronglyOptional_iff.mpr (heq ▸ hsm_base)
  have hφ_A_adm : IsAdmissibleStrategy ℱ P T φ_A := by
    refine ⟨hφ_A_opt, ?_⟩
    filter_upwards [hφ.2, hφh_adm.2] with ω h1 h2
    have hmeas : AEStronglyMeasurable (fun t ↦ φ_A t ω) (nnvolume.restrict (Ioc 0 T)) :=
      ((stronglyMeasurable_uncurry_opt hφ_A_opt).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    refine (h1.add h2).mono' (hmeas.pow 2) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    dsimp only [φ_A]; split_ifs <;> linarith [sq_nonneg (φ t ω), sq_nonneg (φh t ω)]
  have hglob := ofReal_exp_neg_optimalCertaintyEquivalent_le_lintegral hW hWc hδ Φ₀ μ S₀ hφ_A_adm
  have hopt_int := integral_exp_neg_portfolioWealth_optimal hW hWc hδ Φ₀ μ S₀ T
  have hopt_lin : (∫⁻ ω, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ S φh T ω)) ∂P) =
      ENNReal.ofReal (Real.exp (-optimalCertaintyEquivalent δ Φ₀ μ S₀ T)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hopt_int.1 (.of_forall fun _ ↦ (Real.exp_pos _).le),
      hopt_int.2]
  rw [← hopt_lin] at hglob
  have hA_meas : MeasurableSet A := ℱ.le t₀ A hA
  have hsplit_opt : (∫⁻ ω, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ S φh T ω)) ∂P) =
      (∫⁻ ω in A, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ S φh T ω)) ∂P) +
        (∫⁻ ω in Aᶜ, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ S φh T ω)) ∂P) :=
    (lintegral_add_compl _ hA_meas).symm
  have hsplit_A : (∫⁻ ω, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ S φ_A T ω)) ∂P) =
      (∫⁻ ω in A, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ S φ_g T ω)) ∂P) +
        (∫⁻ ω in Aᶜ, ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ S φh T ω)) ∂P) := by
    rw [← lintegral_add_compl _ hA_meas]
    congr 1
    · refine lintegral_congr_ae ((ae_restrict_mem hA_meas).mono fun ω hω ↦ ?_)
      have heq_w (t : ℝ≥0) : φ_A t ω = φ_g t ω := by
        dsimp only [φ_A, φ_g]; by_cases ht : t < t₀ <;> simp [ht, hω]
      simp only [portfolioWealth_apply, heq_w]
    · refine lintegral_congr_ae ((ae_restrict_mem hA_meas.compl).mono fun ω hω ↦ ?_)
      rw [Set.mem_compl_iff] at hω
      have heq_w (t : ℝ≥0) : φ_A t ω = φh t ω := by
        dsimp only [φ_A]; by_cases ht : t < t₀ <;> simp [ht, hω]
      simp only [portfolioWealth_apply, heq_w]
  rw [hsplit_opt, hsplit_A] at hglob
  have hAc_lt : (∫⁻ ω in Aᶜ,
      ENNReal.ofReal (Real.exp (-portfolioWealth δ Φ₀ S φh T ω)) ∂P) < ∞ :=
    lt_of_le_of_lt
      ((lintegral_mono_set (subset_univ Aᶜ)).trans_eq (by rw [Measure.restrict_univ]))
      (hopt_lin ▸ ENNReal.ofReal_lt_top)
  exact (ENNReal.add_le_add_iff_right hAc_lt.ne).mp hglob

/-- Conditional dynamic-programming optimality on `[t₀, T]` (`t₀, T : ℝ≥0`): whenever `φ_glued`
(agreeing with `optimalFeedbackStrategy` before `t₀` and `φ` on `[t₀, T]`) satisfies
`exp (-V_T^{Φ₀, φ_glued}) ∈ L¹(P)`,
$$\mathbb{E}_P\bigl[\exp(-V_T^{\Phi_0,\hat{\phi}}) \mid \mathcal{F}_{t_0}\bigr]
  \le \mathbb{E}_P\bigl[\exp(-V_T^{\Phi_0,\phi_{\mathrm{glued}}}) \mid \mathcal{F}_{t_0}\bigr]$$
almost surely under `P`. -/
theorem condExp_exp_neg_portfolioWealth_optimal_le_glued {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {t₀ T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ}
    (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hint : Integrable (fun ω ↦ Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
      (fun t ω' ↦
        if t < t₀ then optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω' else φ t ω') T ω)) P) :
    P[fun ω ↦ Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) | ℱ t₀] ≤ᵐ[P]
      P[fun ω ↦ Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (fun t ω' ↦ if t < t₀ then optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω' else φ t ω')
        T ω) | ℱ t₀] := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S := ouStockPrice μ S₀ W
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let φ_g : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t < t₀ then φh t ω else φ t ω
  let f : Ω → ℝ := fun ω ↦ Real.exp (-portfolioWealth δ Φ₀ S φh T ω)
  let g : Ω → ℝ := fun ω ↦ Real.exp (-portfolioWealth δ Φ₀ S φ_g T ω)
  have hf_int : Integrable f P := (integral_exp_neg_portfolioWealth_optimal hW hWc hδ Φ₀ μ S₀ T).1
  have hce_f_sm : StronglyMeasurable[ℱ t₀] (P[f | ℱ t₀]) := stronglyMeasurable_condExp
  have hce_g_sm : StronglyMeasurable[ℱ t₀] (P[g | ℱ t₀]) := stronglyMeasurable_condExp
  have hce_f_int : Integrable (P[f | ℱ t₀]) (P.trim (ℱ.le t₀)) :=
    (integrable_condExp (m := ℱ t₀) (μ := P) (f := f)).trim (ℱ.le t₀) hce_f_sm
  have hce_g_int : Integrable (P[g | ℱ t₀]) (P.trim (ℱ.le t₀)) :=
    (integrable_condExp (m := ℱ t₀) (μ := P) (f := g)).trim (ℱ.le t₀) hce_g_sm
  refine ae_le_of_ae_le_trim (ae_le_of_forall_setIntegral_le hce_f_int hce_g_int fun A hA _ ↦ ?_)
  rw [← setIntegral_trim (ℱ.le t₀) hce_f_sm hA, ← setIntegral_trim (ℱ.le t₀) hce_g_sm hA,
    setIntegral_condExp (ℱ.le t₀) hf_int hA, setIntegral_condExp (ℱ.le t₀) hint hA]
  have hlin := setLintegral_exp_neg_portfolioWealth_optimal_le_glued hW hWc hδ Φ₀ μ S₀ hφ hA
  have h1 := ofReal_integral_eq_lintegral_ofReal (μ := P.restrict A) hf_int.integrableOn
    (.of_forall fun _ ↦ (Real.exp_pos _).le)
  have h2 := ofReal_integral_eq_lintegral_ofReal (μ := P.restrict A) hint.integrableOn
    (.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [← h1, ← h2] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (ℱ.le t₀ A hA) fun _ _ ↦
    (Real.exp_pos _).le)).mp hlin

end IntervalWealth

end Papers.arxiv_2509_25472

end
