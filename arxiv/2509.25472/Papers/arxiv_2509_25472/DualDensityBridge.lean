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

public import Papers.arxiv_2509_25472.DualOptimality
public import Papers.arxiv_2509_25472.DualSimpleApprox

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Dual Density Bridge and Bounded-Drift Girsanov Representation

Bridges `optimalDualMeasure` ($\hat{\mathbb{Q}}$) and bounded-drift `simpleDualMeasure`s relative
to `refMeasure` ($\hat{\mathbb{P}}$) for Lemma 2.1 (`\label{lem1}`) of `arXiv:2509.25472`.

## Main declarations

* `Papers.«arxiv-2509.25472».dualRefDrift`, `Papers.«arxiv-2509.25472».truncatedDualRefDrift`,
  `Papers.«arxiv-2509.25472».isItoProcess_ouCenteredPrice_stopped_girsanov`
* `Papers.«arxiv-2509.25472».exp_neg_portfolioWealth_add_ouLogDensity_ae_eq`,
  `Papers.«arxiv-2509.25472».llr_optimalDualMeasure_refMeasure_ae_eq`
* `Papers.«arxiv-2509.25472».brownianIntegrable_of_bdd_Ioc_gt`,
  `Papers.«arxiv-2509.25472».itoIntegral_refBrownian_ae_eq_simpleDualBrownian`,
  `Papers.«arxiv-2509.25472».llr_simpleDualMeasure_bounded_ae_eq`

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem1}`), lines 342–371 of
  `arxiv.tex`.
-/

public section

noncomputable section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Dual Drift Relative to `refMeasure`, Truncation, and `Qhat/R` Identification -/

section DualRefDriftAndIdentification

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Dual Girsanov drift relative to `refMeasure` (`\hat{G}_t + (\mu - S_t)` on `[0, T]` and `0`
on `(T, \infty)`). -/
def dualRefDrift (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ T then dualDensityDrift δ Φ₀ μ S₀ W T t ω + ouDrift μ S₀ W t ω else 0

/-- Unfolding equation for `dualRefDrift`. -/
theorem dualRefDrift_def (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    dualRefDrift δ Φ₀ μ S₀ W T = fun t ω ↦
      if t ≤ T then dualDensityDrift δ Φ₀ μ S₀ W T t ω + ouDrift μ S₀ W t ω else 0 := by rfl

/-- Pointwise evaluation rule for `dualRefDrift`. -/
@[simp, grind =]
theorem dualRefDrift_apply (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    dualRefDrift δ Φ₀ μ S₀ W T t ω =
      if t ≤ T then dualDensityDrift δ Φ₀ μ S₀ W T t ω + ouDrift μ S₀ W t ω else 0 := by rfl

/-- `[-K, K]`-truncated dual Girsanov drift relative to `refMeasure`. -/
def truncatedDualRefDrift (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (-K) (min K (dualRefDrift δ Φ₀ μ S₀ W T t ω))

/-- Unfolding equation for `truncatedDualRefDrift`. -/
theorem truncatedDualRefDrift_def (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℝ) :
    truncatedDualRefDrift δ Φ₀ μ S₀ W T K = fun t ω ↦
      max (-K) (min K (dualRefDrift δ Φ₀ μ S₀ W T t ω)) := by rfl

/-- Pointwise evaluation rule for `truncatedDualRefDrift`. -/
@[simp, grind =]
theorem truncatedDualRefDrift_apply (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    truncatedDualRefDrift δ Φ₀ μ S₀ W T K t ω =
      max (-K) (min K (dualRefDrift δ Φ₀ μ S₀ W T t ω)) := by rfl

/-- Strong `ℱ`-predictability of `dualRefDrift` (`0 < δ`). -/
theorem isStronglyPredictable_dualRefDrift {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (dualRefDrift δ Φ₀ μ S₀ W T) :=
  isStronglyPredictable_ite_le_const T
    ((locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T).isStronglyPredictable.add
      (locallyBrownianIntegrable_ouDrift hW hWc μ S₀).isStronglyPredictable)

/-- Strong `ℱ`-predictability of `truncatedDualRefDrift` (`0 < δ`). -/
theorem isStronglyPredictable_truncatedDualRefDrift {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) (K : ℝ) :
    IsStronglyPredictable ℱ (truncatedDualRefDrift δ Φ₀ μ S₀ W T K) :=
  (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
    (isStronglyPredictable_dualRefDrift hW hWc hδ Φ₀ μ S₀ T)

/-- Uniform bound and domination of `truncatedDualRefDrift` for `0 ≤ K`. -/
theorem abs_truncatedDualRefDrift_le {δ Φ₀ μ S₀ : ℝ} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {K : ℝ}
    (hK : 0 ≤ K) (t : ℝ≥0) (ω : Ω) :
    |truncatedDualRefDrift δ Φ₀ μ S₀ W T K t ω| ≤ K ∧
      |truncatedDualRefDrift δ Φ₀ μ S₀ W T K t ω| ≤ |dualRefDrift δ Φ₀ μ S₀ W T t ω| := by
  rw [truncatedDualRefDrift_apply]
  refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  set x := dualRefDrift δ Φ₀ μ S₀ W T t ω
  by_cases h1 : K ≤ x
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg hK,
      abs_of_nonneg (hK.trans h1)]; exact h1
  · push Not at h1; rw [min_eq_right h1.le]
    by_cases h2 : x ≤ -K
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · push Not at h2; rw [max_eq_right h2.le]

/-- `truncatedDualRefDrift` vanishes strictly after maturity `T` when `0 ≤ K`. -/
theorem truncatedDualRefDrift_eq_zero_of_gt {δ Φ₀ μ S₀ : ℝ} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {K : ℝ} (hK : 0 ≤ K) {t : ℝ≥0} (ht : T < t) (ω : Ω) :
    truncatedDualRefDrift δ Φ₀ μ S₀ W T K t ω = 0 := by
  rw [truncatedDualRefDrift_apply, dualRefDrift_apply, ite_eq_right (not_le_of_gt ht),
    min_eq_right hK, max_eq_right (neg_nonpos.mpr hK)]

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

/-- Stopped centered OU price `t ↦ ouCenteredPrice μ S₀ W (min t T)` is an `IsItoProcess` under
`(ℱ, simpleDualBrownian μ S₀ W T η, Q)` with drift `if t ≤ T then η t ω else 0` and diffusion
`if t ≤ T then 1 else 0`. -/
theorem isItoProcess_ouCenteredPrice_stopped_girsanov {ℱ : Filtration ℝ≥0 mΩ}
    {P Q : Measure Ω} {W η : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (hQP : Q ≪ P) (μ S₀ : ℝ) (T : ℝ≥0)
    (hWQ : IsFilteredPreBrownianReal ℱ (simpleDualBrownian μ S₀ W T η) Q)
    (hcWQ : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ simpleDualBrownian μ S₀ W T η t ω)
    (hη_pred : IsStronglyPredictable ℱ η)
    (hη_int : ∀ ω, IntegrableOn (fun s ↦ η s ω) (Ioc 0 T) nnvolume) :
    IsItoProcess ℱ (simpleDualBrownian μ S₀ W T η) Q
      (fun t ω ↦ ouCenteredPrice μ S₀ W (min t T) ω)
      (fun t ω ↦ if t ≤ T then η t ω else 0) (fun t _ ↦ if t ≤ T then (1 : ℝ) else 0) := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  let B := ouCenteredPrice μ S₀ W
  let WQ := simpleDualBrownian μ S₀ W T η
  have hBs_adp : StronglyAdapted ℱ (fun t ω ↦ B (min t T) ω) := fun t ↦
    (stronglyAdapted_ouCenteredPrice μ S₀ (fun s ↦ (hW.adapted s).stronglyMeasurable)
      hWc (min t T)).mono (ℱ.mono (min_le_left t T))
  have hBs_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B (min t T) ω := fun ω ↦
    (continuous_ouCenteredPrice μ S₀ (hWc ω)).comp (continuous_id.min continuous_const)
  have hμ_int : ∀ᵐ ω ∂Q, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ if s ≤ T then η s ω else 0) (Ioc 0 S) nnvolume :=
    .of_forall fun ω S ↦ ((hη_int ω).integrable_indicator measurableSet_Ioc).integrableOn.congr_fun
      (fun s hs ↦ by by_cases hsT : s ≤ T <;> simp [hsT, hs.1]) measurableSet_Ioc
  have h1_loc : LocallyBrownianIntegrable ℱ Q (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := Q)).mpr stronglyMeasurable_const
  have hσ_loc : LocallyBrownianIntegrable ℱ Q (fun t _ ↦ if t ≤ T then (1 : ℝ) else 0) := by
    simpa only [WithTop.coe_le_coe, Pi.one_apply] using h1_loc.ite_le (isStoppingTime_const ℱ T)
  have hstop : hWQ.localItoIntegral (fun t _ ↦ if t ≤ T then (1 : ℝ) else 0) ≡ᵐ[Q]
      stoppedProcess (hWQ.localItoIntegral 1) (fun _ ↦ (T : WithTop ℝ≥0)) :=
    (hWQ.localItoIntegral_congr_indist hcWQ hσ_loc
      (h1_loc.ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [WithTop.coe_le_coe, Pi.one_apply]).trans
      (hWQ.localItoIntegral_ite_le_indist hcWQ h1_loc (isStoppingTime_const ℱ T))
  refine ⟨hWQ, hcWQ, hBs_adp.isStronglyPredictable_of_continuous hBs_cont, .of_forall hBs_cont,
    isStronglyPredictable_ite_le_const T hη_pred, hμ_int, hσ_loc, ?_⟩
  filter_upwards [hstop, hWQ.localItoIntegral_one_indist hcWQ, hQP hW.eval_zero_ae_eq_zero]
    with ω hst h1ω hW0 t
  change W 0 ω = 0 at hW0
  have hmin_eq : (∫ s in Ioc 0 t, (if s ≤ T then η s ω else 0) ∂nnvolume) =
      ∫ s in Ioc 0 (min t T), η s ω ∂nnvolume := by
    rw [setIntegral_congr_fun measurableSet_Ioc (f := fun s ↦ if s ≤ T then η s ω else 0)
        (g := (Iic T).indicator fun u ↦ η u ω) fun s _ ↦ by by_cases hs : s ≤ T <;> simp [hs],
      setIntegral_indicator measurableSet_Iic,
      show Set.Ioc (0 : ℝ≥0) t ∩ Set.Iic T = Set.Ioc 0 (min t T) from by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]; tauto]
  have hito_t : hWQ.localItoIntegral (fun s _ ↦ if s ≤ T then (1 : ℝ) else 0) t ω =
      WQ (min t T) ω := by
    rw [hst t]
    rcases le_total t T with ht | ht
    · rw [min_eq_left ht, stoppedProcess_eq_of_le (u := hWQ.localItoIntegral 1)
        (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr ht), h1ω t]
    · rw [min_eq_right ht, stoppedProcess_eq_of_ge (u := hWQ.localItoIntegral 1)
        (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr ht)]
      exact h1ω T
  have hWQ_eval : WQ (min t T) ω =
      ouRefBrownian μ S₀ W T (min t T) ω - ∫ s in Ioc 0 (min t T), η s ω ∂nnvolume := by
    dsimp only [WQ]
    rw [simpleDualBrownian_apply, girsanovDrift_apply, min_eq_left (min_le_right t T)]
  have hBhat := ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) (min_le_right t T)
  have hB0 : B (min 0 T) ω = 0 := by
    rw [min_eq_left (zero_le (a := T))]; exact ouCenteredPrice_zero μ S₀ W ω
  change B (min t T) ω = B (min 0 T) ω +
      (∫ s in Ioc 0 t, (if s ≤ T then η s ω else 0) ∂nnvolume) +
      hWQ.localItoIntegral (fun s _ ↦ if s ≤ T then (1 : ℝ) else 0) t ω
  dsimp only [B] at hB0 ⊢
  rw [hB0, hmin_eq, hito_t, hWQ_eval, hBhat, hW0]; ring

private lemma isItoProcess_optimalSharePosition_girsanov {ℱ : Filtration ℝ≥0 mΩ}
    {W_Q W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q)
    (hcWQ : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ W_Q t ω)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (hW_adp : StronglyAdapted ℱ W)
    {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    IsItoProcess ℱ W_Q Q (optimalSharePosition δ Φ₀ μ S₀ W T)
      (fun t ω ↦ if t ≤ T then optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω else 0) 0 := by
  let Φh := optimalSharePosition δ Φ₀ μ S₀ W T
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  have hΦc := fun ω ↦ continuous_optimalSharePosition hδ Φ₀ μ S₀ (T := T) (hWc ω)
  have hφc := fun ω ↦ continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (T := T) (hWc ω)
  have hμ_int : ∀ᵐ ω ∂Q, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ if s ≤ T then φh s ω else 0) (Ioc 0 S) nnvolume :=
    .of_forall fun ω S ↦ (integrableOn_Ioc_of_continuous (hφc ω) S).congr_fun
      (fun s _ ↦ by dsimp only; split_ifs with h; exacts [rfl,
        optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W (lt_of_not_ge h) ω]) measurableSet_Ioc
  refine isItoProcess_of_integral hWQ hcWQ
    ((stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW_adp hWc
      T).isStronglyPredictable_of_continuous hΦc) (.of_forall hΦc)
    (isStronglyPredictable_ite_le_const T
      ((stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW_adp hWc
        T).isStronglyPredictable_of_continuous hφc)) hμ_int (.of_forall fun ω t ↦ ?_)
  dsimp only [Φh]
  rw [optimalSharePosition_zero, show (fun s : ℝ≥0 ↦ if s ≤ T then φh s ω else 0) = fun s ↦ φh s ω
    from funext fun s ↦ by split_ifs with h; exacts [rfl,
      (optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W (lt_of_not_ge h) ω).symm]]
  have hinter : (∫ s in Ioc 0 t, φh s ω ∂nnvolume) =
      ∫ s in Ioc 0 (min t T), φh s ω ∂nnvolume := by
    rcases le_total t T with htT | hTt
    · rw [min_eq_left htT]
    · rw [min_eq_right hTt]
      have ht := integrableOn_Ioc_of_continuous (hφc ω) t
      have hun : Ioc 0 T ∪ Ioc T t = Ioc 0 t :=
        Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ T) hTt
      rw [← hun, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (ht.mono_set (Ioc_subset_Ioc_right hTt))
          (ht.mono_set (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ T))),
        setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ∈ Ioc T t) ↦
          optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W hs.1 ω, add_zero]
  rw [hinter, optimalSharePosition_eq_min,
    optimalSharePosition_eq_sharePosition hδ Φ₀ μ S₀ (min_le_right t T) (hWc ω),
    sharePosition_apply]

/-- Identification of the `refMeasure`-stochastic exponential of `dualRefDrift` with
`exp (C₀ - V̂_T + X)` (`0 < δ`). -/
theorem exp_neg_portfolioWealth_add_ouLogDensity_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp
        (dualRefDrift δ Φ₀ μ S₀ W T) T =ᵐ[refMeasure hW μ S₀ T]
      fun ω ↦ Real.exp (optimalCertaintyEquivalent δ Φ₀ μ S₀ T -
        portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω +
        ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω) := by
  let R := refMeasure hW μ S₀ T
  let Bhat := ouRefBrownian μ S₀ W T
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hRP : R ≪ P := refMeasure_absolutelyContinuous hW μ S₀ T
  have hcBhat : ∀ ω, Continuous fun t : ℝ≥0 ↦ Bhat t ω :=
    fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ Bhat t ω := .of_forall hcBhat
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  let B := ouCenteredPrice μ S₀ W
  let Y := ouDrift μ S₀ W
  let Φh := optimalSharePosition δ Φ₀ μ S₀ W T
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let Gh := dualDensityDrift δ Φ₀ μ S₀ W T
  let Gref := dualRefDrift δ Φ₀ μ S₀ W T
  let Bs : ℝ≥0 → Ω → ℝ := fun t ω ↦ B (min t T) ω
  let Ys : ℝ≥0 → Ω → ℝ := fun t ω ↦ (μ - S₀) - Bs t ω
  let σB : ℝ≥0 → Ω → ℝ := fun t _ ↦ if t ≤ T then (1 : ℝ) else 0
  have hBhat_eq : simpleDualBrownian μ S₀ W T (0 : ℝ≥0 → Ω → ℝ) = Bhat := by
    rw [simpleDualBrownian_def, girsanovDrift_zero_drift]
  have hBs_ito : IsItoProcess ℱ Bhat R Bs 0 σB := by
    have h0 := isItoProcess_ouCenteredPrice_stopped_girsanov hW hWc hRP μ S₀ T (η := 0)
      (hBhat_eq ▸ hR_bm) (hBhat_eq ▸ hcR) stronglyMeasurable_const fun _ ↦ integrableOn_zero
    rwa [hBhat_eq, show (fun t (_ : Ω) ↦ if t ≤ T then (0 : ℝ≥0 → Ω → ℝ) t _ else 0) = 0 from by
      ext; simp] at h0
  have hYs_ito : IsItoProcess ℱ Bhat R Ys 0 (-σB) := by
    have hsub := isItoProcess_sub
      (IsItoProcess.const hR_bm hcR (ξ := fun _ ↦ μ - S₀) stronglyMeasurable_const) hBs_ito
    rwa [show (fun _ : ℝ≥0 ↦ fun _ : Ω ↦ μ - S₀) - Bs = Ys from by ext; simp [Ys],
      show (0 : ℝ≥0 → Ω → ℝ) - 0 = 0 from by ext; simp,
      show (0 : ℝ≥0 → Ω → ℝ) - σB = -σB from by ext; simp] at hsub
  have hΦ_ito := isItoProcess_optimalSharePosition_girsanov hR_bm hcR hWc hW_adp hδ Φ₀ μ S₀ T
  have hΦB_ito := isItoProcess_mul hΦ_ito hBs_ito
  have hp11_c := (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn
  have hp12_c := (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn
  have hp22_c := (contDiffOn_riccatiP22 hδ (n := 0)).continuousOn
  have hQ_ito :=
    ((isItoProcess_mul
        (isItoProcess_det_cut hR_bm hcR T (hp11_c.const_mul (1 / 2 : ℝ))
          ((((hp11_c.const_mul (-2)).sub (hp11_c.pow 2)).add
            ((hp12_c.pow 2).const_mul δ)).const_mul (1 / 2 : ℝ))
          (fun u hu ↦ (riccati_ode_P11 hδ hu).const_mul (1 / 2 : ℝ)))
        (isItoProcess_sq hYs_ito)).add
      (isItoProcess_mul
        (isItoProcess_det_cut hR_bm hcR T hp12_c
          (((continuousOn_const.add hp11_c).neg.mul (hp12_c.sub continuousOn_const)).add
            ((hp12_c.const_mul δ).mul hp22_c)) (fun u hu ↦ riccati_ode_P12 hδ hu))
        (isItoProcess_mul hYs_ito hΦ_ito))).add
    (isItoProcess_mul
      (isItoProcess_det_cut hR_bm hcR T (hp22_c.const_mul (1 / 2 : ℝ))
        ((((hp22_c.pow 2).const_mul δ).sub ((hp12_c.sub continuousOn_const).pow 2)).const_mul _)
        (fun u hu ↦ (riccati_ode_P22 hδ hu).const_mul (1 / 2 : ℝ)))
      (isItoProcess_sq hΦ_ito))
  have hGh_loc : LocallyBrownianIntegrable ℱ R Gh :=
    ⟨(locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T).isStronglyPredictable,
      hRP (locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T).ae_memLp⟩
  have hY_loc : LocallyBrownianIntegrable ℱ R Y :=
    ⟨(locallyBrownianIntegrable_ouDrift hW hWc μ S₀).isStronglyPredictable,
      hRP (locallyBrownianIntegrable_ouDrift hW hWc μ S₀).ae_memLp⟩
  have hΦ_loc : LocallyBrownianIntegrable ℱ R Φh :=
    locallyBrownianIntegrable_of_continuous
      (stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW_adp hWc T)
      fun ω ↦ continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)
  have hφ_pred : IsStronglyPredictable ℱ φh :=
    (stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW_adp hWc
      T).isStronglyPredictable_of_continuous fun ω ↦
        continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
  have hp11_pred : IsStronglyPredictable ℱ
      (fun t _ ↦ riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ)))) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ (continuous_riccatiP11_cut hδ T).comp NNReal.continuous_coe
  let μQ₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (1 / 2 : ℝ) * riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) +
      (1 / (2 * δ)) * (φh t ω) ^ 2 + (1 / 2 : ℝ) * (Gref t ω) ^ 2 - (1 / 2 : ℝ) * (Y t ω) ^ 2
  let μQ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then μQ₀ t ω else 0
  let σQ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then -(Gh t ω + Φh t ω) else 0
  have hφ2_pred : IsStronglyPredictable ℱ (fun t ω ↦ (φh t ω) ^ 2) := hφ_pred.pow 2
  have hG2_pred : IsStronglyPredictable ℱ (fun t ω ↦ (Gref t ω) ^ 2) :=
    (isStronglyPredictable_dualRefDrift hW hWc hδ Φ₀ μ S₀ T).pow 2
  have hY2_pred : IsStronglyPredictable ℱ (fun t ω ↦ (Y t ω) ^ 2) :=
    hY_loc.isStronglyPredictable.pow 2
  have hμQ_pred : IsStronglyPredictable ℱ μQ := isStronglyPredictable_ite_le_const T
    ((((hp11_pred.const_mul (1 / 2 : ℝ)).add (hφ2_pred.const_mul (1 / (2 * δ)))).add
      (hG2_pred.const_mul (1 / 2 : ℝ))).sub (hY2_pred.const_mul (1 / 2 : ℝ)))
  have hσQ_pred : IsStronglyPredictable ℱ σQ := isStronglyPredictable_ite_le_const T
    (hGh_loc.isStronglyPredictable.add hΦ_loc.isStronglyPredictable).neg
  have hQ_clean := isItoProcess_congr hQ_ito hμQ_pred hσQ_pred
    (.of_forall fun ω t ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.pow_apply,
        Pi.mul_apply, zero_mul, add_zero, mul_zero]
      dsimp only [μQ, μQ₀, σB, φh, Φh, Gh, Gref, Y]
      by_cases ht : t ≤ T
      · have hmin : min t T = t := min_eq_left ht
        have hmax : max 0 ((T : ℝ) - (t : ℝ)) = (T : ℝ) - (t : ℝ) :=
          max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))
        have hYst : Ys t ω = Y t ω := by
          dsimp only [Ys, Bs, Y, B]; rw [hmin, ouDrift_eq_sub_ouCenteredPrice]
        have hφt : optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω =
            δ * (riccatiP12 δ ((T : ℝ) - (t : ℝ)) * Y t ω +
              riccatiP22 δ ((T : ℝ) - (t : ℝ)) * optimalSharePosition δ Φ₀ μ S₀ W T t ω) := by
          dsimp only [Y]; rw [optimalFeedbackStrategy_apply, ite_eq_left ht, ← ouDrift_apply]
        have hGht : dualDensityDrift δ Φ₀ μ S₀ W T t ω =
            riccatiP11 δ ((T : ℝ) - (t : ℝ)) * Y t ω +
              (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) *
                optimalSharePosition δ Φ₀ μ S₀ W T t ω := by
          dsimp only [Y]; rw [dualDensityDrift_apply, ite_eq_left ht, ← ouDrift_apply]
        have hGreft : dualRefDrift δ Φ₀ μ S₀ W T t ω =
            dualDensityDrift δ Φ₀ μ S₀ W T t ω + Y t ω := by
          dsimp only [Y]; rw [dualRefDrift_apply, ite_eq_left ht]
        simp only [ht, ↓reduceIte]
        rw [hmin, hmax, hYst, hGreft, hφt, hGht]; dsimp only [Y]; field_simp [hδ.ne']; ring
      · simp only [ht, ↓reduceIte]; ring)
    (.of_forall fun ω t ↦ by
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply, mul_zero, add_zero]
      dsimp only [σQ, σB]
      by_cases ht : t ≤ T
      · have hmin : min t T = t := min_eq_left ht
        have hYst : Ys t ω = Y t ω := by
          dsimp only [Ys, Bs, Y, B]; rw [hmin, ouDrift_eq_sub_ouCenteredPrice]
        have hGht : Gh t ω = riccatiP11 δ ((T : ℝ) - (t : ℝ)) * Y t ω +
            (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) * Φh t ω := by
          dsimp only [Gh, Y]; rw [dualDensityDrift_apply, ite_eq_left ht, ← ouDrift_apply]
        simp only [ht, ↓reduceIte]; rw [hmin, hYst, hGht]; ring
      · simp only [ht, ↓reduceIte]; ring)
  have hY_cut_loc : LocallyBrownianIntegrable ℱ R (fun t ω ↦ if t ≤ T then Y t ω else 0) := by
    simpa only [Function.const_apply, WithTop.coe_le_coe] using
      hY_loc.ite_le (isStoppingTime_const ℱ T)
  have hGref_loc : LocallyBrownianIntegrable ℱ R Gref := by
    have heq : Gref = Gh + fun t ω ↦ if t ≤ T then Y t ω else 0 := by
      ext t ω; by_cases ht : t ≤ T <;> simp [Gref, Gh, Y, ht]
    exact heq ▸ hGh_loc.add hY_cut_loc
  have hstop_σQ : hR_bm.localItoIntegral σQ ≡ᵐ[R]
      stoppedProcess (hR_bm.localItoIntegral (-(Gh + Φh))) (fun _ ↦ (T : WithTop ℝ≥0)) :=
    (hR_bm.localItoIntegral_congr_indist hcR hQ_clean.locallyBrownianIntegrable_diff
      ((hGh_loc.add hΦ_loc).neg.ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [σQ, WithTop.coe_le_coe, Pi.neg_apply]).trans
      (hR_bm.localItoIntegral_ite_le_indist hcR (hGh_loc.add hΦ_loc).neg
        (isStoppingTime_const ℱ T))
  have hstop_Φ : hR_bm.localItoIntegral
        (fun t ω ↦ Φh t ω * σB t ω + Bs t ω * (0 : ℝ≥0 → Ω → ℝ) t ω) ≡ᵐ[R]
      stoppedProcess (hR_bm.localItoIntegral Φh) (fun _ ↦ (T : WithTop ℝ≥0)) :=
    (hR_bm.localItoIntegral_congr_indist hcR hΦB_ito.locallyBrownianIntegrable_diff
      (hΦ_loc.ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun s ↦ by
        dsimp only [σB]; simp only [Pi.zero_apply, mul_zero, add_zero, WithTop.coe_le_coe]
        by_cases hs : s ≤ T
        · rw [ite_eq_left hs, ite_eq_left hs, mul_one]
        · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]).trans
      (hR_bm.localItoIntegral_ite_le_indist hcR hΦ_loc (isStoppingTime_const ℱ T))
  have hlog_eq : hR_bm.localItoIntegral (fun t ω' ↦ μ - S₀ - Bhat t ω') T =ᵐ[R]
      hR_bm.localItoIntegral (fun t ω' ↦ if t ≤ T then Y t ω' else 0) T := by
    let Z_loc : LocallyBrownianIntegrable ℱ R (fun t ω' ↦ μ - S₀ - Bhat t ω') :=
      locallyBrownianIntegrable_of_continuous
        (fun t ↦ stronglyMeasurable_const.sub (hR_bm.adapted t).stronglyMeasurable)
        fun ω ↦ continuous_const.sub (hcBhat ω)
    filter_upwards [(hR_bm.localItoIntegral_sub_indist hcR Z_loc hY_cut_loc).ae_eq_eval T,
      hR_bm.localItoIntegral_eq_zero_on_event_ae hcR (Z_loc.sub hY_cut_loc) T,
      hRP hW.eval_zero_ae_eq_zero] with ω hd hz hW0
    have hzω := hz fun s hs ↦ by
      have hBs := ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) hs.2
      change μ - S₀ - Bhat s ω - (if s ≤ T then Y s ω else 0) = 0
      dsimp only [Bhat, Y] at hBs ⊢
      rw [ite_eq_left hs.2, hBs, hW0, add_zero, ouDrift_eq_sub_ouCenteredPrice]; ring
    have hd' : hR_bm.localItoIntegral _ T ω =
        hR_bm.localItoIntegral (fun t ω' ↦ μ - S₀ - Bhat t ω') T ω -
          hR_bm.localItoIntegral (fun t ω' ↦ if t ≤ T then Y t ω' else 0) T ω := hd
    linarith
  have hGref_split : hR_bm.localItoIntegral Gref T =ᵐ[R]
      fun ω ↦ hR_bm.localItoIntegral Gh T ω +
        hR_bm.localItoIntegral (fun t ω' ↦ if t ≤ T then Y t ω' else 0) T ω := by
    have hcongr := hR_bm.localItoIntegral_congr_indist hcR hGref_loc
      (hGh_loc.add hY_cut_loc).isStronglyPredictable
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun s ↦ by
        by_cases hs : s ≤ T <;> simp [Gref, Gh, Y, hs]
    filter_upwards [hcongr.ae_eq_eval T,
      (hR_bm.localItoIntegral_add_indist hcR hGh_loc hY_cut_loc).ae_eq_eval T] with ω h1 h2
    exact h1.trans h2
  have hBhat_Ioc : ∀ᵐ ω ∂R, ∀ s ∈ Ioc 0 T, Bhat s ω = B s ω := by
    filter_upwards [hRP hW.eval_zero_ae_eq_zero] with ω hW0 s hs
    exact (ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) hs.2).trans
      (by rw [hW0, add_zero])
  filter_upwards [hQ_clean.eq_indist, hΦB_ito.eq_indist, hstop_σQ.ae_eq_eval T,
    hstop_Φ.ae_eq_eval T, (hR_bm.localItoIntegral_neg_indist hcR (hGh_loc.add hΦ_loc)).ae_eq_eval T,
    (hR_bm.localItoIntegral_add_indist hcR hGh_loc hΦ_loc).ae_eq_eval T, hGref_split, hlog_eq,
    ouLogDensity_ae_eq_pathwise hR_bm hcBhat μ S₀ T,
    (ouRefBrownian_ae_eq_ouCenteredPrice_of_le hW hWc μ S₀ le_rfl).2, hBhat_Ioc]
    with ω hQω hΦBω hsQ hsΦ hneg hadd hGs hlog hX_Bhat hBT hBI
  have hQT := hQω T
  have hΦBT := hΦBω T
  have hQ_at_T :
      ((1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Ys T ω) ^ 2 +
        riccatiP12 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Ys T ω * Φh T ω)) +
        (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min T T : ℝ≥0) : ℝ)) * (Φh T ω) ^ 2 = 0 := by
    rw [min_self, sub_self, riccatiP11_zero hδ.le, riccatiP12_zero, riccatiP22_zero]; ring
  have hQ_at_0 :
      ((1 / 2 : ℝ) * riccatiP11 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Ys 0 ω) ^ 2 +
        riccatiP12 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Ys 0 ω * Φh 0 ω)) +
        (1 / 2 : ℝ) * riccatiP22 δ ((T : ℝ) - ((min 0 T : ℝ≥0) : ℝ)) * (Φh 0 ω) ^ 2 =
      riccatiQuadForm δ T (μ - S₀) Φ₀ := by
    dsimp only [Φh]
    rw [min_eq_left (zero_le (a := T)), NNReal.coe_zero, sub_zero,
      show Ys 0 ω = μ - S₀ from by
        dsimp only [Ys, Bs, B]; rw [min_eq_left (zero_le (a := T)), ouCenteredPrice_zero, sub_zero],
      optimalSharePosition_zero, riccatiQuadForm_apply]; ring
  have hφc := continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (T := T) (hWc ω)
  have hYc : Continuous fun s : ℝ≥0 ↦ Y s ω :=
    continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  let f₁ : ℝ≥0 → ℝ := fun s ↦ (1 / 2 : ℝ) * riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ)))
  let f₂ : ℝ≥0 → ℝ := fun s ↦ (1 / (2 * δ)) * (φh s ω) ^ 2
  let f₃ : ℝ≥0 → ℝ := fun s ↦ (1 / 2 : ℝ) * (Gref s ω) ^ 2
  let f₄ : ℝ≥0 → ℝ := fun s ↦ (1 / 2 : ℝ) * (Y s ω) ^ 2
  have hI3 : IntegrableOn f₃ (Ioc 0 T) nnvolume := by
    have hc : Continuous fun s : ℝ≥0 ↦
        (riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * Y s ω +
          (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) * Φh s ω) + Y s ω :=
      ((((continuous_riccatiP11_cut hδ T).comp NNReal.continuous_coe).mul hYc).add
        ((((continuous_riccatiP12_cut hδ T).comp NNReal.continuous_coe).sub
          continuous_const).mul (continuous_optimalSharePosition hδ Φ₀ μ S₀ (T := T) (hWc ω)))).add
        hYc
    have hcont3 : Continuous fun s : ℝ≥0 ↦ (1 / 2 : ℝ) *
        ((riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * Y s ω +
          (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) * Φh s ω) + Y s ω) ^ 2 :=
      continuous_const.mul (hc.pow 2)
    refine (integrableOn_Ioc_of_continuous hcont3 T).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioc
    dsimp only [f₃, Gref, Gh, Y]
    rw [dualRefDrift_apply, dualDensityDrift_apply, ite_eq_left hs.2, ite_eq_left hs.2,
      ← ouDrift_apply, max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
  have hV_int : (∫ s in Ioc 0 T, riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) ∂nnvolume) =
      ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [riccatiP11_apply, max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))],
      setIntegral_Ioc_nnvolume_eq_intervalIntegral_real T
        (fun u ↦ hedgingValueKernel δ ((T : ℝ) - u)),
      intervalIntegral.integral_comp_sub_left (f := hedgingValueKernel δ) (T : ℝ)]
    simp
  have hI1 : IntegrableOn f₁ (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (continuous_const.mul
      ((continuous_riccatiP11_cut hδ T).comp NNReal.continuous_coe)) T
  have hI2 : IntegrableOn f₂ (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (continuous_const.mul (hφc.pow 2)) T
  have hI4 : IntegrableOn f₄ (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_continuous (continuous_const.mul (hYc.pow 2)) T
  have hμQ_int : (∫ s in Ioc 0 T, μQ s ω ∂nnvolume) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t) +
        (1 / (2 * δ)) * (∫ s in Ioc 0 T, (φh s ω) ^ 2 ∂nnvolume) +
        (1 / 2 : ℝ) * itoQuadVar Gref T ω -
        (1 / 2 : ℝ) * ∫ s in Ioc 0 T, (Y s ω) ^ 2 ∂nnvolume := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_eq_left hs.2]
    have hI12 : IntegrableOn (fun s ↦ f₁ s + f₂ s) (Ioc 0 T) nnvolume := hI1.add hI2
    have hI123 : IntegrableOn (fun s ↦ f₁ s + f₂ s + f₃ s) (Ioc 0 T) nnvolume := hI12.add hI3
    rw [show (fun s ↦ μQ₀ s ω) = fun s ↦ (f₁ s + f₂ s + f₃ s) - f₄ s from rfl,
      integral_sub hI123 hI4, integral_add hI12 hI3, integral_add hI1 hI2]
    dsimp only [f₁, f₂, f₃, f₄]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hV_int, itoQuadVar_apply]
  have hσQ_eq : hR_bm.localItoIntegral σQ T ω =
      -(hR_bm.localItoIntegral Gh T ω + hR_bm.localItoIntegral Φh T ω) := by
    rw [hsQ, stoppedProcess_eq_of_le (u := hR_bm.localItoIntegral (-(Gh + Φh)))
      (τ := fun _ ↦ (T : WithTop ℝ≥0)) le_rfl]
    have heq1 : -(Gh + Φh) = -fun t ω ↦ Gh t ω + Φh t ω := rfl
    change hR_bm.localItoIntegral (-(Gh + Φh)) T ω = _
    rw [heq1, hneg, Pi.neg_apply]; change -(hR_bm.localItoIntegral (Gh + Φh) T ω) = _
    rw [hadd, Pi.add_apply]; rfl
  have hΦ_ito_eq : hR_bm.localItoIntegral
        (fun t ω ↦ Φh t ω * σB t ω + Bs t ω * (0 : ℝ≥0 → Ω → ℝ) t ω) T ω =
      hR_bm.localItoIntegral Φh T ω :=
    hsΦ.trans (stoppedProcess_eq_of_le (u := hR_bm.localItoIntegral Φh)
      (τ := fun _ ↦ (T : WithTop ℝ≥0)) le_rfl)
  have hV_eq : portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φh T ω =
      hR_bm.localItoIntegral Φh T ω -
        (1 / (2 * δ)) * (∫ s in Ioc 0 T, (φh s ω) ^ 2 ∂nnvolume) := by
    let S := ouStockPrice μ S₀ W
    have hΦT : Φh T ω = Φ₀ + ∫ s in Ioc 0 T, φh s ω ∂nnvolume := by
      simpa only [sharePosition_apply] using
        optimalSharePosition_eq_sharePosition (T := T) (t := T) hδ Φ₀ μ S₀ le_rfl (hWc ω)
    have hBφ : (∫ s in Ioc 0 T, φh s ω * (S T ω - S s ω) ∂nnvolume) =
        (∫ s in Ioc 0 T, φh s ω ∂nnvolume) * B T ω - ∫ s in Ioc 0 T, B s ω * φh s ω ∂nnvolume := by
      have h1_on : IntegrableOn (fun s ↦ φh s ω * B T ω) (Ioc 0 T) nnvolume :=
        (integrableOn_Ioc_of_continuous hφc T).mul_const (B T ω)
      have h2_on : IntegrableOn (fun s ↦ B s ω * φh s ω) (Ioc 0 T) nnvolume :=
        (integrableOn_Ioc_of_continuous ((continuous_ouCenteredPrice μ S₀ (hWc ω)).mul hφc)
          T).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioc
      rw [show (fun s : ℝ≥0 ↦ φh s ω * (S T ω - S s ω)) =
          fun s ↦ φh s ω * B T ω - B s ω * φh s ω from funext fun s ↦ by
            dsimp only [B, S]; rw [ouCenteredPrice_apply, ouCenteredPrice_apply]; ring,
        integral_sub h1_on h2_on, integral_mul_const]
    have hBφ_cancel : (∫ s in Ioc 0 T,
          ((Φh s ω * (0 : ℝ≥0 → Ω → ℝ) s ω + Bs s ω * (if s ≤ T then φh s ω else 0)) +
            (0 : ℝ≥0 → Ω → ℝ) s ω * σB s ω) ∂nnvolume) =
        ∫ s in Ioc 0 T, B s ω * φh s ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [Bs]; simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
        rw [min_eq_left hs.2, ite_eq_left hs.2]
    have hΦBT' : Φh T ω * B T ω =
        (∫ s in Ioc 0 T, B s ω * φh s ω ∂nnvolume) + hR_bm.localItoIntegral Φh T ω := by
      have h0 : Bs 0 ω = 0 := by
        dsimp only [Bs, B]; rw [min_eq_left (zero_le (a := T)), ouCenteredPrice_zero]
      have hT : Bs T ω = B T ω := by dsimp only [Bs]; rw [min_self]
      have hΦBT₀ : Φh T ω * Bs T ω = Φh 0 ω * Bs 0 ω + _ + _ := hΦBT
      rw [hT, h0, mul_zero, zero_add, hBφ_cancel, hΦ_ito_eq] at hΦBT₀
      exact hΦBT₀
    rw [portfolioWealth_apply, ouStockPrice_zero, (ouCenteredPrice_apply μ S₀ W T ω).symm, hBφ,
      show Φ₀ * B T ω +
          ((∫ s in Ioc 0 T, φh s ω ∂nnvolume) * B T ω - ∫ s in Ioc 0 T, B s ω * φh s ω ∂nnvolume) =
        (Φ₀ + ∫ s in Ioc 0 T, φh s ω ∂nnvolume) * B T ω -
          ∫ s in Ioc 0 T, B s ω * φh s ω ∂nnvolume by ring,
      ← hΦT, hΦBT']
    ring
  have hX_eq : hR_bm.localItoIntegral (fun t ω' ↦ if t ≤ T then Y t ω' else 0) T ω -
      (1 / 2 : ℝ) * (∫ s in Ioc 0 T, (Y s ω) ^ 2 ∂nnvolume) =
      ouLogDensityPathwise μ S₀ B T ω := by
    have hqv : (∫ s in Ioc 0 T, (μ - S₀ - Bhat s ω) ^ 2 ∂nnvolume) =
        ∫ s in Ioc 0 T, (Y s ω) ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [hBI s hs, ← ouDrift_eq_sub_ouCenteredPrice]
    have hqv' : (∫ s in Ioc 0 T, (μ - S₀ - Bhat s ω) ^ 2 ∂nnvolume) =
        ∫ s in Ioc 0 T, (μ - S₀ - B s ω) ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hBI s hs]
    rw [← hlog, ← hqv]; change ouLogDensity hR_bm μ S₀ T ω = _
    rw [hX_Bhat, ouLogDensityPathwise_apply, ouLogDensityPathwise_apply, hBT, hqv']
  simp only [Pi.add_apply] at hQT
  change _ = _ + (∫ s in Ioc 0 T, μQ s ω ∂nnvolume) + hR_bm.localItoIntegral σQ T ω at hQT
  rw [hQ_at_T, hQ_at_0, hμQ_int, hσQ_eq] at hQT
  change hR_bm.stochasticExp Gref T ω = _
  rw [hR_bm.stochasticExp_apply, hGs]; congr 1
  rw [optimalCertaintyEquivalent_apply, hV_eq]
  linarith [hQT, hX_eq]

/-- Log-likelihood ratio `llr (optimalDualMeasure ...) (refMeasure ...)` equals
`hR_bm.localItoIntegral dualRefDrift T - 1/2 * itoQuadVar dualRefDrift T` `refMeasure`-a.e.
(`0 < δ`). -/
theorem llr_optimalDualMeasure_refMeasure_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    llr (optimalDualMeasure δ Φ₀ μ S₀ hW T) (refMeasure hW μ S₀ T) =ᵐ[refMeasure hW μ S₀ T]
      fun ω ↦ (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.localItoIntegral
          (dualRefDrift δ Φ₀ μ S₀ W T) T ω -
        (1 / 2 : ℝ) * itoQuadVar (dualRefDrift δ Φ₀ μ S₀ W T) T ω := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let R := refMeasure hW μ S₀ T
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQhatP : Qhat ≪ P := optimalDualMeasure_absolutelyContinuous hW δ Φ₀ μ S₀ T
  have hQhatR : Qhat ≪ R := hQhatP.trans (absolutelyContinuous_refMeasure hW hWc μ S₀ T)
  have hRP : R ≪ P := refMeasure_absolutelyContinuous hW μ S₀ T
  have hRQhat : R ≪ Qhat := hRP.trans (absolutelyContinuous_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T)
  filter_upwards [hRQhat (TauCeti.llr_add_llr hQhatP hQhatR),
    hRP (llr_optimalDualMeasure_ae_eq hW hWc hδ Φ₀ μ S₀ T),
    (llr_refMeasure_ae_eq_ouLogDensityPathwise hW hWc μ S₀ T).1,
    exp_neg_portfolioWealth_add_ouLogDensity_ae_eq hW hWc hδ Φ₀ μ S₀ T] with ω hc h1 h2 h3
  have h4 := congrArg Real.log h3
  rw [hR_bm.stochasticExp_apply, Real.log_exp, Real.log_exp] at h4
  rw [← hc, Pi.add_apply, h1, h2, h4]

end DualRefDriftAndIdentification

/-! ### 2. Girsanov Itô-Integral Shift & `llr` under `simpleDualMeasure` for Bounded `H` -/

section BoundedGirsanovShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Any strongly predictable process bounded on `(0, T]` and vanishing for `s > T` is
`BrownianIntegrable ℱ M` for every finite measure `M`. -/
theorem brownianIntegrable_of_bdd_Ioc_gt {ℱ : Filtration ℝ≥0 mΩ} (M : Measure Ω)
    [IsFiniteMeasure M] {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    {K : ℝ} (hK0 : 0 ≤ K) (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K)
    (hH_gt : ∀ s > T, ∀ ω, H s ω = 0) :
    BrownianIntegrable ℱ M H := by
  refine ⟨hH_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hnull : ((timeMeasure S).prod M) (({0} : Set ℝ≥0) ×ˢ (univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
  refine MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun p hp ↦ ?_)
  have hp0 : 0 < p.1 := pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, trivial⟩
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
  rcases le_or_gt p.1 T with hpT | hTp
  · exact hH_bdd p.1 ⟨hp0, hpT⟩ p.2
  · rw [hH_gt p.1 hTp p.2, abs_zero]; exact hK0

/-- Local Brownian integrability under `refMeasure` for any strongly predictable process bounded
on `(0, T]` and vanishing after `T`. -/
theorem locallyBrownianIntegrable_of_bdd_Ioc_gt {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hK0 : 0 ≤ K)
    (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K) (hH_gt : ∀ s > T, ∀ ω, H s ω = 0) :
    LocallyBrownianIntegrable ℱ (refMeasure hW μ S₀ T) H :=
  have : IsProbabilityMeasure (refMeasure hW μ S₀ T) :=
    isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  (brownianIntegrable_of_bdd_Ioc_gt _ hH_pred hK0 hH_bdd hH_gt).locallyBrownianIntegrable

/-- Girsanov Itô-integral shift between `ouRefBrownian` (`R`) and `simpleDualBrownian` (`Q`) for
any strongly predictable integrand `H` bounded on `(0, T]` and vanishing after `T`:
`hR_bm.itoIntegral H T =ᵐ[Q] hWQ_bm.itoIntegral H T + itoQuadVar H T`. -/
theorem itoIntegral_refBrownian_ae_eq_simpleDualBrownian {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hK0 : 0 ≤ K)
    (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K) (hH_gt : ∀ s > T, ∀ ω, H s ω = 0) :
    let Q := simpleDualMeasure hW hWc μ S₀ T H
    let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T
      (locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hH_pred hK0 hH_bdd hH_gt)
      hH_bdd).2.2.2.2.2.1
    hR_bm.itoIntegral H T =ᵐ[Q] fun ω ↦ hWQ_bm.itoIntegral H T ω + itoQuadVar H T ω := by
  let R := refMeasure hW μ S₀ T
  let Q := simpleDualMeasure hW hWc μ S₀ T H
  let Bhat := ouRefBrownian μ S₀ W T
  let W_Q := simpleDualBrownian μ S₀ W T H
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hH_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hH_pred hK0 hH_bdd hH_gt
  obtain ⟨hQ_prob, hQR, _, _, _, hWQ_bm, hWQ_b⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hH_loc hH_bdd
  have hH_biR : BrownianIntegrable ℱ R H :=
    brownianIntegrable_of_bdd_Ioc_gt R hH_pred hK0 hH_bdd hH_gt
  have hH_biQ : BrownianIntegrable ℱ Q H :=
    brownianIntegrable_of_bdd_Ioc_gt Q hH_pred hK0 hH_bdd hH_gt
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ Bhat t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hcQ : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ W_Q t ω := hWQ_b.cont
  let μPQ : Measure Ω := R + Q
  have : IsFiniteMeasure μPQ := inferInstance
  let H₀ : ℝ≥0 → Ω → ℝ := fun s ω ↦ (if s ≤ T then H s ω else 0) - (if s ≤ 0 then H s ω else 0)
  have hH₀_pred : IsStronglyPredictable ℱ H₀ :=
    (isStronglyPredictable_ite_le_const T hH_pred).sub
      (isStronglyPredictable_ite_le_const 0 hH_pred)
  have hH₀_bdd : ∀ s ω, |H₀ s ω| ≤ K := fun s ω ↦ by
    dsimp only [H₀]
    rcases eq_or_lt_of_le (zero_le (a := s)) with rfl | hs0
    · simp only [zero_le, ↓reduceIte, sub_self, abs_zero]; exact hK0
    · rw [ite_eq_right (not_le_of_gt hs0), sub_zero]
      by_cases hsT : s ≤ T
      · rw [ite_eq_left hsT]; exact hH_bdd s ⟨hs0, hsT⟩ ω
      · rw [ite_eq_right hsT, abs_zero]; exact hK0
  obtain ⟨n, τ, a, hτ0, hτ, ha, ha_bdd, herr⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := μPQ) hH₀_pred hK0 hH₀_bdd
  let τ' (m j : ℕ) : ℝ≥0 := min (τ m j) T
  let a' (m j : ℕ) (ω : Ω) : ℝ := if τ m j ≤ T then a m j ω else 0
  let Hm (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleHolding (τ' m) (n m) (a' m)
  have hτ'0 (m : ℕ) : τ' m 0 = 0 := by dsimp [τ']; rw [hτ0 m, min_eq_left (zero_le (a := T))]
  have hτ' (m : ℕ) : MonotoneOn (τ' m) (Set.Iic (n m)) :=
    fun _ hi _ hj hij ↦ min_le_min_right T (hτ m hi hj hij)
  have hτ'n (m : ℕ) : τ' m (n m) ≤ T := min_le_right _ _
  have ha' (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ' m j)] (a' m j) := by
    by_cases hjt : τ m j ≤ T
    · have h1 : τ' m j = τ m j := min_eq_left hjt
      have h2 : a' m j = a m j := by ext ω; dsimp [a']; rw [ite_eq_left hjt]
      rw [h1, h2]; exact ha m j hj
    · have h2 : a' m j = 0 := by ext ω; dsimp [a']; rw [ite_eq_right hjt]
      rw [h2]; exact stronglyMeasurable_zero
  have ha'_bdd (m j : ℕ) (hj : j < n m) (ω : Ω) : |a' m j ω| ≤ K := by
    dsimp only [a']; split_ifs; exacts [ha_bdd m j hj ω, abs_zero.trans_le hK0]
  have ha'R (m j : ℕ) (hj : j < n m) : MemLp (a' m j) 2 R :=
    MemLp.of_bound ((ha' m j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha'_bdd m j hj ω)
  have ha'Q (m j : ℕ) (hj : j < n m) : MemLp (a' m j) 2 Q :=
    MemLp.of_bound ((ha' m j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha'_bdd m j hj ω)
  have hHm_eq (m : ℕ) {u : ℝ≥0} (hu0 : 0 < u) (ω : Ω) :
      Hm m u ω = if u ≤ T then simpleHolding (τ m) (n m) (a m) u ω else 0 := by
    have ha_eq : Hm m u ω = simpleHolding (τ' m) (n m) (a m) u ω := by
      simp only [Hm, simpleHolding_def, τ', a']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hjT : τ m j ≤ T
      · simp [hjT]
      · have hTj := le_of_not_ge hjT
        simp [hjT, min_eq_right hTj, min_eq_right (hTj.trans (hτ m (Finset.mem_range.mp hj).le
          (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_succ j)))]
    rw [ha_eq, show simpleHolding (τ' m) (n m) (a m) u ω =
      simpleHolding (fun j ↦ min (τ m j) T) (n m) (a m) u ω from rfl, simpleHolding_min_horizon]
    by_cases huT : u ≤ T <;> simp [Set.mem_Ioc, hu0, huT]
  have herr_PQ : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure T).prod μPQ)) atTop (𝓝 0) := by
    have hnull : ((timeMeasure T).prod μPQ) (({0} : Set ℝ≥0) ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr T) (fun _ ↦ bot_le)
      fun m ↦ eLpNorm_mono_ae ?_ (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull)
        fun p hp ↦ ?_)
    · have hHm_bi : BrownianIntegrable ℱ μPQ (Hm m) :=
        brownianIntegrable_simpleHolding (ha' m) fun j hj ↦
          MemLp.of_bound ((ha' m j hj).mono (ℱ.le _)).aestronglyMeasurable K
            (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha'_bdd m j hj ω)
      exact ((hHm_bi.memLp_timeMeasure T).sub
        ((brownianIntegrable_of_bdd_Ioc_gt μPQ hH_pred hK0 hH_bdd hH_gt).memLp_timeMeasure
          T)).aestronglyMeasurable
    · have hp0 : 0 < p.1 := pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, trivial⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hHm_eq m hp0 p.2]
      by_cases hpT : p.1 ≤ T
      · have hH_eq : H₀ p.1 p.2 = H p.1 p.2 := by
          dsimp only [H₀]; rw [ite_eq_left hpT, ite_eq_right (not_le_of_gt hp0), sub_zero]
        rw [ite_eq_left hpT, hH_eq]
      · rw [ite_eq_right hpT, hH_gt p.1 (lt_of_not_ge hpT) p.2, sub_self, abs_zero]
        exact abs_nonneg _
  have herr_R : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure T).prod R)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_PQ (fun _ ↦ bot_le)
      fun m ↦ eLpNorm_mono_measure _ (Measure.prod_mono le_rfl (Measure.le_add_right le_rfl))
  have herr_Q : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure T).prod Q)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_PQ (fun _ ↦ bot_le)
      fun m ↦ eLpNorm_mono_measure _ (Measure.prod_mono le_rfl (Measure.le_add_left le_rfl))
  have hsg_diff (m : ℕ) (ω : Ω) :
      simpleGains (τ' m) (n m) (a' m) Bhat T ω - simpleGains (τ' m) (n m) (a' m) W_Q T ω =
        itoCovariation (Hm m) H T ω := by
    have hH_on : IntegrableOn (fun s ↦ H s ω) (Ioc 0 T) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        ((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hH_bdd s hs ω)
    have hProd_on (j : ℕ) (_ : j < n m) :
        IntegrableOn (fun s ↦ (Ioc (τ' m j) (τ' m (j + 1))).indicator (fun _ ↦ a' m j ω) s *
          H s ω) (Ioc 0 T) nnvolume := by
      have h1 : IntegrableOn (fun s ↦ a' m j ω * H s ω) (Ioc 0 T) nnvolume := hH_on.const_mul _
      have heq : (fun s ↦ (Ioc (τ' m j) (τ' m (j + 1))).indicator (fun _ ↦ a' m j ω) s *
            H s ω) =
          (Ioc (τ' m j) (τ' m (j + 1))).indicator (fun s ↦ a' m j ω * H s ω) := by
        ext s; by_cases hs : s ∈ Ioc (τ' m j) (τ' m (j + 1)) <;> simp [hs]
      rw [heq]; exact h1.indicator measurableSet_Ioc
    rw [← simpleGains_sub_price, simpleGains_of_ge (hτ' m) (hτ'n m),
      simpleGains_apply_eq_sum (hτ' m) le_rfl]
    have hterm : ∀ j ∈ Finset.range (n m),
        a' m j ω * ((Bhat - W_Q) (τ' m (j + 1)) ω - (Bhat - W_Q) (τ' m j) ω) =
          ∫ s in Ioc 0 T, (Ioc (τ' m j) (τ' m (j + 1))).indicator (fun _ ↦ a' m j ω) s *
            H s ω ∂nnvolume := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have h1 : τ' m (j + 1) ≤ T := (hτ' m hj' Set.self_mem_Iic hj').trans (hτ'n m)
      have h2 : τ' m j ≤ T := (hτ' m hj'.le Set.self_mem_Iic hj'.le).trans (hτ'n m)
      have hjj : τ' m j ≤ τ' m (j + 1) := hτ' m hj'.le hj' (Nat.le_succ j)
      have h0j : 0 ≤ τ' m j := hτ'0 m ▸ hτ' m (Nat.zero_le _) hj'.le (Nat.zero_le j)
      have hun : Ioc 0 (τ' m j) ∪ Ioc (τ' m j) (τ' m (j + 1)) = Ioc 0 (τ' m (j + 1)) :=
        Ioc_union_Ioc_eq_Ioc h0j hjj
      have hsplit : (∫ s in Ioc 0 (τ' m (j + 1)), H s ω ∂nnvolume) =
          (∫ s in Ioc 0 (τ' m j), H s ω ∂nnvolume) +
            ∫ s in Ioc (τ' m j) (τ' m (j + 1)), H s ω ∂nnvolume := by
        rw [← hun]
        exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hH_on.mono_set (Ioc_subset_Ioc_right h2))
          (hH_on.mono_set (Ioc_subset_Ioc h0j h1))
      have hdiff_eq : (Bhat - W_Q) (τ' m (j + 1)) ω - (Bhat - W_Q) (τ' m j) ω =
          ∫ s in Ioc (τ' m j) (τ' m (j + 1)), H s ω ∂nnvolume := by
        simp only [Pi.sub_apply, W_Q, simpleDualBrownian_apply, girsanovDrift_apply,
          min_eq_left h1, min_eq_left h2]
        change (Bhat (τ' m (j + 1)) ω - (Bhat (τ' m (j + 1)) ω - _)) -
          (Bhat (τ' m j) ω - (Bhat (τ' m j) ω - _)) = _
        rw [hsplit]; ring
      have hsub : Ioc (τ' m j) (τ' m (j + 1)) ⊆ Ioc 0 T := Ioc_subset_Ioc h0j h1
      rw [hdiff_eq, ← integral_const_mul]
      calc ∫ s in Ioc (τ' m j) (τ' m (j + 1)), a' m j ω * H s ω ∂nnvolume
          = ∫ s in Ioc 0 T ∩ Ioc (τ' m j) (τ' m (j + 1)), a' m j ω * H s ω ∂nnvolume := by
              rw [Set.inter_eq_self_of_subset_right hsub]
        _ = ∫ s in Ioc 0 T, (Ioc (τ' m j) (τ' m (j + 1))).indicator
              (fun s ↦ a' m j ω * H s ω) s ∂nnvolume :=
            (setIntegral_indicator measurableSet_Ioc).symm
        _ = ∫ s in Ioc 0 T, (Ioc (τ' m j) (τ' m (j + 1))).indicator (fun _ ↦ a' m j ω) s *
              H s ω ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
              by_cases hs : s ∈ Ioc (τ' m j) (τ' m (j + 1)) <;> simp [hs]
    rw [Finset.sum_congr rfl hterm,
      ← integral_finsetSum _ (fun j hj ↦ hProd_on j (Finset.mem_range.mp hj)), itoCovariation_apply]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [Hm]; rw [simpleHolding_def, Finset.sum_mul]
  have hcov_L1 : Tendsto (fun m ↦ eLpNorm
      (fun ω ↦ itoCovariation (Hm m) H T ω - itoQuadVar H T ω) 1 Q) atTop (𝓝 0) := by
    have hHm_bi (m : ℕ) : BrownianIntegrable ℱ Q (Hm m) :=
      brownianIntegrable_simpleHolding (ha' m) (ha'Q m)
    have hupper : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure T).prod Q) *
        eLpNorm (Function.uncurry H) 2 ((timeMeasure T).prod Q)) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul herr_Q
        (Or.inr (hH_biQ.memLp_timeMeasure T).eLpNorm_ne_top) tendsto_const_nhds
        (Or.inr ENNReal.zero_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
      fun m ↦ ?_
    have hm1 : StronglyMeasurable (itoCovariation (Hm m) H T) :=
      ((isStronglyPredictable_itoCovariation (hHm_bi m).isStronglyPredictable
        hH_pred).stronglyAdapted T).mono (ℱ.le T)
    have hm2 : StronglyMeasurable (itoQuadVar H T) :=
      ((isStronglyPredictable_itoQuadVar hH_pred).stronglyAdapted T).mono (ℱ.le T)
    have hdiff_meas : AEStronglyMeasurable
        (fun ω ↦ itoCovariation (Hm m) H T ω - itoQuadVar H T ω) Q :=
      (hm1.sub hm2).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff_meas]
    have hae_HmH : ∀ᵐ ω ∂Q, Integrable (fun s ↦ Hm m s ω * H s ω) (timeMeasure T) :=
      ((hHm_bi m).memLp_timeMeasure T).integrable_mul (hH_biQ.memLp_timeMeasure T)
        |>.prod_left_ae
    have hae_HH : ∀ᵐ ω ∂Q, Integrable (fun s ↦ (H s ω) ^ 2) (timeMeasure T) :=
      (hH_biQ.memLp_timeMeasure T).integrable_sq.prod_left_ae
    have hm_sub : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 - H p.1 p.2)
        ((timeMeasure T).prod Q) :=
      (((hHm_bi m).memLp_timeMeasure T).sub (hH_biQ.memLp_timeMeasure T)).aestronglyMeasurable
    have hm_H : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) ((timeMeasure T).prod Q) :=
      (hH_biQ.memLp_timeMeasure T).aestronglyMeasurable
    have hstep1 : ∫⁻ ω, ‖itoCovariation (Hm m) H T ω - itoQuadVar H T ω‖ₑ ∂Q ≤
        ∫⁻ p : ℝ≥0 × Ω, ‖Hm m p.1 p.2 - H p.1 p.2‖ₑ * ‖H p.1 p.2‖ₑ
          ∂((timeMeasure T).prod Q) := by
      rw [lintegral_prod_symm (fun p : ℝ≥0 × Ω ↦ ‖Hm m p.1 p.2 - H p.1 p.2‖ₑ * ‖H p.1 p.2‖ₑ)
        (hm_sub.eNorm.mul hm_H.eNorm)]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_HmH, hae_HH] with ω hω1 hω2
      have h1 : itoCovariation (Hm m) H T ω = ∫ s, Hm m s ω * H s ω ∂(timeMeasure T) := by
        rw [itoCovariation_apply, timeMeasure_def, nnvolume_def]
      have h2 : itoQuadVar H T ω = ∫ s, (H s ω) ^ 2 ∂(timeMeasure T) := by
        rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]
      rw [h1, h2, ← integral_sub hω1 hω2]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun s ↦ ?_)
      rw [show Hm m s ω * H s ω - (H s ω) ^ 2 = (Hm m s ω - H s ω) * H s ω by ring, eNorm_mul]
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq ((timeMeasure T).prod Q)
      Real.HolderConjugate.two_two hm_sub.eNorm hm_H.eNorm
    refine hstep1.trans ?_
    change ∫⁻ p : ℝ≥0 × Ω, ‖Hm m p.1 p.2 - H p.1 p.2‖ₑ * ‖H p.1 p.2‖ₑ
        ∂((timeMeasure T).prod Q) ≤
      eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 - H p.1 p.2) 2 ((timeMeasure T).prod Q) *
        eLpNorm (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) 2 ((timeMeasure T).prod Q)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top hm_sub,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top hm_H]
    simpa only [ENNReal.toReal_ofNat, Pi.mul_apply,
      show (1 : ℝ) / (2 : ℝ) = (2 : ℝ)⁻¹ by norm_num] using hhol
  obtain ⟨φ₁, hφ₁, hφ₁_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((hR_bm.isBrownianItoIntegral_itoIntegral hcR hH_biR).tendsto_simpleGains
      T n τ' a' hτ' ha' ha'R herr_R)).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hφ₂_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (((hWQ_bm.isBrownianItoIntegral_itoIntegral hcQ hH_biQ).tendsto_simpleGains
      T n τ' a' hτ' ha' ha'Q herr_Q).comp hφ₁.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃, hφ₃_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    ((hcov_L1.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hQR hφ₁_ae, hφ₂_ae, hφ₃_ae] with ω hω₁ hω₂ hω₃
  have hL : Tendsto (fun k ↦ simpleGains (τ' (φ₁ (φ₂ (φ₃ k)))) (n (φ₁ (φ₂ (φ₃ k))))
      (a' (φ₁ (φ₂ (φ₃ k)))) Bhat T ω) atTop (𝓝 (hR_bm.itoIntegral H T ω)) :=
    hω₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hR := (hω₂.comp hφ₃.tendsto_atTop).add hω₃
  have heq : (fun k ↦ simpleGains (τ' (φ₁ (φ₂ (φ₃ k)))) (n (φ₁ (φ₂ (φ₃ k))))
      (a' (φ₁ (φ₂ (φ₃ k)))) Bhat T ω) =
      fun k ↦ simpleGains (τ' (φ₁ (φ₂ (φ₃ k)))) (n (φ₁ (φ₂ (φ₃ k))))
        (a' (φ₁ (φ₂ (φ₃ k)))) W_Q T ω + itoCovariation (Hm (φ₁ (φ₂ (φ₃ k)))) H T ω :=
    funext fun k ↦ by linarith [hsg_diff (φ₁ (φ₂ (φ₃ k))) ω]
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- Log-likelihood ratios under both `refMeasure` and `simpleDualMeasure`, plus finite KL
divergence `klDiv Q R ≠ ∞`, for any strongly predictable `H` bounded on `(0, T]` and vanishing
after `T`. -/
theorem llr_simpleDualMeasure_bounded_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hK0 : 0 ≤ K)
    (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K) (hH_gt : ∀ s > T, ∀ ω, H s ω = 0) :
    let R := refMeasure hW μ S₀ T
    let Q := simpleDualMeasure hW hWc μ S₀ T H
    let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T
      (locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hH_pred hK0 hH_bdd hH_gt)
      hH_bdd).2.2.2.2.2.1
    (llr Q R =ᵐ[R] fun ω ↦ hR_bm.itoIntegral H T ω - (1 / 2 : ℝ) * itoQuadVar H T ω) ∧
      (llr Q R =ᵐ[Q] fun ω ↦ hWQ_bm.itoIntegral H T ω + (1 / 2 : ℝ) * itoQuadVar H T ω) ∧
      klDiv Q R ≠ ∞ := by
  let R := refMeasure hW μ S₀ T
  let Q := simpleDualMeasure hW hWc μ S₀ T H
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hH_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hH_pred hK0 hH_bdd hH_gt
  obtain ⟨hQ_prob, hQR, _, _, _, hWQ_bm, hWQ_b⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hH_loc hH_bdd
  have hH_biR := brownianIntegrable_of_bdd_Ioc_gt R hH_pred hK0 hH_bdd hH_gt
  have hH_biQ := brownianIntegrable_of_bdd_Ioc_gt Q hH_pred hK0 hH_bdd hH_gt
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hlocR := (hR_bm.localItoIntegral_eq_itoIntegral_indist hcR hH_biR).ae_eq_eval T
  have hQ_eq : Q = R.withDensity (fun ω ↦ ENNReal.ofReal
      (Real.exp (hR_bm.itoIntegral H T ω - (1 / 2 : ℝ) * itoQuadVar H T ω))) := by
    dsimp only [Q, R]
    rw [simpleDualMeasure_def, girsanovMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [hlocR] with ω hω
    rw [hR_bm.stochasticExp_apply, hω]
  have hmeas_exp : Measurable fun ω ↦
      hR_bm.itoIntegral H T ω - (1 / 2 : ℝ) * itoQuadVar H T ω := by
    have hI := ((hR_bm.isBrownianItoIntegral_itoIntegral hcR
      hH_biR).isStronglyPredictable.stronglyAdapted T).mono (ℱ.le T)
    have hqv := ((isStronglyPredictable_itoQuadVar hH_pred).stronglyAdapted T).mono (ℱ.le T)
    exact (hI.sub (hqv.const_mul (1 / 2 : ℝ))).measurable
  have hllr_R : llr Q R =ᵐ[R]
      fun ω ↦ hR_bm.itoIntegral H T ω - (1 / 2 : ℝ) * itoQuadVar H T ω := by
    have hll := TauCeti.llr_withDensity_exp (R := R) hmeas_exp.aemeasurable
    rwa [← hQ_eq] at hll
  have hllr_Q : llr Q R =ᵐ[Q]
      fun ω ↦ hWQ_bm.itoIntegral H T ω + (1 / 2 : ℝ) * itoQuadVar H T ω := by
    filter_upwards [hQR hllr_R, itoIntegral_refBrownian_ae_eq_simpleDualBrownian hW hWc μ S₀ T
      hH_pred hK0 hH_bdd hH_gt] with ω h1 h2
    rw [h1, h2]; ring
  have hI_int : Integrable (hWQ_bm.itoIntegral H T) Q :=
    (hWQ_bm.memLp_itoIntegral hWQ_b.cont hH_biQ T).integrable one_le_two
  have hqv_int : Integrable (itoQuadVar H T) Q := by
    have hsm := ((isStronglyPredictable_itoQuadVar hH_pred).stronglyAdapted T).mono (ℱ.le T)
    refine Integrable.of_bound hsm.aestronglyMeasurable (K ^ 2 * (T : ℝ)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (itoQuadVar_nonneg H T ω), itoQuadVar_apply]
    have h1 : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Ioc 0 T) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        (((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable (K ^ 2)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd s hs ω) 2)
    calc ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 T, K ^ 2 ∂nnvolume :=
          setIntegral_mono_on h1
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s hs ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd s hs ω) 2
      _ = K ^ 2 * (T : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]
  have hllr_int : Integrable (llr Q R) Q :=
    (hI_int.add (hqv_int.const_mul (1 / 2 : ℝ))).congr hllr_Q.symm
  exact ⟨hllr_R, hllr_Q, klDiv_ne_top hQR hllr_int⟩

end BoundedGirsanovShift

end Papers.arxiv_2509_25472

end
