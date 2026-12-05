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

public import Papers.arxiv_2509_25472.OptimalDualMeasure

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Basic

/-!
# Conditional-Expectation Feedback Representation under the Optimal Dual Measure

This module proves that the explicit linear feedback strategy $\hat{\phi}_t$
(`optimalFeedbackStrategy`) satisfies the conditional-expectation representation
(`\eqref{portfolio}`)
$$\hat{\phi}_t = \delta\,\mathbb{E}_{\hat{\mathbb{Q}}}\bigl[B_T - B_t \mid \mathcal{F}_t\bigr]$$
almost surely under both $\hat{\mathbb{Q}}$ and $P$ for every $t \in [0, T]$. The proof lifts the
shifted price $B_t = S_t - S_0$ and optimal share process $\hat{\Phi}_t$ to Itô processes under the
$\hat{\mathbb{Q}}$-Brownian motion $W^{\hat{\mathbb{Q}}}$ (`optimalDualBrownian`), verifies via the
Riccati ODEs (`riccati_ode_P12`, `riccati_ode_P22`) that the auxiliary process
`optimalDualMartingale` $M_t = B_{t \wedge T} + P_{12}(T - t \wedge T) Y_{t \wedge T} +
P_{22}(T - t \wedge T)\hat{\Phi}_t$ has zero drift and bounded deterministic diffusion
$\sigma_M(t) = 1 - P_{12}(\delta, T - t)$, and concludes by the Brownian martingale property and
linearity of conditional expectation.

## Main declarations

* `Papers.«arxiv-2509.25472».optimalFeedbackDiffusion`: deterministic bounded diffusion
  coefficient $\sigma_M(t) = \mathbf{1}_{\{t \le T\}}\bigl(1 - P_{12}(\delta, T - t)\bigr)$.
* `Papers.«arxiv-2509.25472».optimalDualMartingale`: continuous
  $(\mathcal{F}_t, \hat{\mathbb{Q}})$-martingale interpolating from
  $M_t = B_t + \hat{\phi}_t / \delta$ ($t \le T$) to $M_T = B_T$.
* `Papers.«arxiv-2509.25472».isItoProcess_optimalDualMartingale_of_eta`,
  `Papers.«arxiv-2509.25472».isItoProcess_optimalDualMartingale`: general drift-shifted and
  $\hat{\mathbb{Q}}$-martingale Itô-process realizations of `optimalDualMartingale`.
* `Papers.«arxiv-2509.25472».condExp_ouCenteredPrice_optimalDualMeasure`,
  `Papers.«arxiv-2509.25472».optimalFeedbackStrategy_ae_eq_condExp_optimalDualMeasure`: exact
  conditional-expectation representation `\eqref{portfolio}` under both $\hat{\mathbb{Q}}$ and $P$.

## Source correspondence

* Equation `\eqref{portfolio}` (Section 2, lines 337–340) and its Riccati–Itô martingale proof
  for Theorem 1.1 (`\label{thm1.1}`) of `arxiv.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section FeedbackRepresentationDefs

variable {Ω : Type*}

private lemma continuous_riccatiP12_cut' {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun u : ℝ ↦ riccatiP12 δ (max 0 ((T : ℝ) - u)) :=
  (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP22_cut' {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun u : ℝ ↦ riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
  (contDiffOn_riccatiP22 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

/-- Deterministic diffusion coefficient $\sigma_M(t) = \mathbf{1}_{\{t \le T\}}
\bigl(1 - P_{12}(\delta, T - t)\bigr)$ of `optimalDualMartingale` under the optimal dual
Brownian motion $W^{\hat{\mathbb{Q}}}$. -/
def optimalFeedbackDiffusion (δ : ℝ) (T t : ℝ≥0) : ℝ :=
  if t ≤ T then 1 - riccatiP12 δ ((T : ℝ) - (t : ℝ)) else 0

/-- Unfolding equation for `optimalFeedbackDiffusion`. -/
theorem optimalFeedbackDiffusion_def (δ : ℝ) (T : ℝ≥0) :
    optimalFeedbackDiffusion δ T = fun t ↦
      if t ≤ T then 1 - riccatiP12 δ ((T : ℝ) - (t : ℝ)) else 0 := by rfl

/-- Pointwise evaluation rule for `optimalFeedbackDiffusion`. -/
@[simp, grind =]
theorem optimalFeedbackDiffusion_apply (δ : ℝ) (T t : ℝ≥0) :
    optimalFeedbackDiffusion δ T t =
      if t ≤ T then 1 - riccatiP12 δ ((T : ℝ) - (t : ℝ)) else 0 := by rfl

/-- Auxiliary $(\mathcal{F}_t, \hat{\mathbb{Q}})$-martingale
$$M_t = B_{t \wedge T} + P_{12}(\delta, T - t \wedge T)\bigl(\mu - S_0 - B_{t \wedge T}\bigr)
  + P_{22}(\delta, T - t \wedge T)\hat{\Phi}_t$$
satisfying $M_T = B_T$ and $\delta (M_t - B_t) = \hat{\phi}_t$ for all $t \le T$. -/
def optimalDualMartingale (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  let r : ℝ := (T : ℝ) - ((min t T : ℝ≥0) : ℝ)
  ouCenteredPrice μ S₀ W (min t T) ω +
    riccatiP12 δ r * ((μ - S₀) - ouCenteredPrice μ S₀ W (min t T) ω) +
    riccatiP22 δ r * optimalSharePosition δ Φ₀ μ S₀ W T t ω

/-- Unfolding equation for `optimalDualMartingale`. -/
theorem optimalDualMartingale_def (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    optimalDualMartingale δ Φ₀ μ S₀ W T = fun t ω ↦
      let r : ℝ := (T : ℝ) - ((min t T : ℝ≥0) : ℝ)
      ouCenteredPrice μ S₀ W (min t T) ω +
        riccatiP12 δ r * ((μ - S₀) - ouCenteredPrice μ S₀ W (min t T) ω) +
        riccatiP22 δ r * optimalSharePosition δ Φ₀ μ S₀ W T t ω := by rfl

/-- Pointwise evaluation rule for `optimalDualMartingale`. -/
@[simp, grind =]
theorem optimalDualMartingale_apply (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    optimalDualMartingale δ Φ₀ μ S₀ W T t ω =
      let r : ℝ := (T : ℝ) - ((min t T : ℝ≥0) : ℝ)
      ouCenteredPrice μ S₀ W (min t T) ω +
        riccatiP12 δ r * ((μ - S₀) - ouCenteredPrice μ S₀ W (min t T) ω) +
        riccatiP22 δ r * optimalSharePosition δ Φ₀ μ S₀ W T t ω := by rfl

/-- Terminal value identity `optimalDualMartingale δ Φ₀ μ S₀ W T T ω = ouCenteredPrice μ S₀ W T ω`.
-/
theorem optimalDualMartingale_at_maturity (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) :
    optimalDualMartingale δ Φ₀ μ S₀ W T T ω = ouCenteredPrice μ S₀ W T ω := by
  simp [optimalDualMartingale_apply]

/-- Initial value identity for `optimalDualMartingale` at `t = 0`. -/
theorem optimalDualMartingale_zero (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    optimalDualMartingale δ Φ₀ μ S₀ W T 0 ω =
      riccatiP12 δ (T : ℝ) * (μ - S₀) + riccatiP22 δ (T : ℝ) * Φ₀ := by
  simp [optimalDualMartingale_apply]

/-- Exact feedback relationship on `t ≤ T`:
`δ * (optimalDualMartingale δ Φ₀ μ S₀ W T t ω - ouCenteredPrice μ S₀ W t ω) =
  optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω`. -/
theorem mul_sub_optimalDualMartingale_eq {δ : ℝ} (Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    {T t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    δ * (optimalDualMartingale δ Φ₀ μ S₀ W T t ω - ouCenteredPrice μ S₀ W t ω) =
      optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω := by
  rw [optimalDualMartingale_apply, optimalFeedbackStrategy_apply, ite_eq_left ht, min_eq_left ht]
  have hY : (μ - S₀) - ouCenteredPrice μ S₀ W t ω = μ - ouStockPrice μ S₀ W t ω := by
    rw [ouCenteredPrice_apply]; ring
  rw [hY]
  ring

end FeedbackRepresentationDefs

section MartingaleAndCondExp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Measurability and `BrownianIntegrable` membership of `optimalFeedbackDiffusion δ T` on any
finite-measure filtered space (`0 < δ`). -/
theorem brownianIntegrable_optimalFeedbackDiffusion {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    [IsFiniteMeasure Q] {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    BrownianIntegrable ℱ Q (fun t _ ↦ optimalFeedbackDiffusion δ T t) := by
  have hcont_cut : Continuous fun t : ℝ≥0 ↦ 1 - riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) :=
    continuous_const.sub ((continuous_riccatiP12_cut' hδ T).comp NNReal.continuous_coe)
  have heq : optimalFeedbackDiffusion δ T =
      fun t : ℝ≥0 ↦ if t ≤ T then 1 - riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) else 0 := by
    ext t; rw [optimalFeedbackDiffusion_apply]
    split_ifs with h
    · rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    · rfl
  have hmeas : Measurable (optimalFeedbackDiffusion δ T) := by
    rw [heq]
    exact Measurable.ite measurableSet_Iic hcont_cut.measurable measurable_const
  refine brownianIntegrable_deterministic hmeas fun S ↦ ?_
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) S) hcont_cut.continuousOn
  have : IsFiniteMeasure (timeMeasure S) := by
    rw [timeMeasure_def, ← nnvolume_def]
    exact ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max C 0) ?_
  rw [timeMeasure_def, ← nnvolume_def]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
  rw [Real.norm_eq_abs, heq]
  dsimp only
  split_ifs with htT
  · have hct := hC t ⟨bot_le, ht.2⟩
    rw [Real.norm_eq_abs] at hct
    exact hct.trans (le_max_left C 0)
  · rw [abs_zero]
    exact le_max_right C 0

/-- General drift-shifted `IsItoProcess` realization of `optimalDualMartingale`: if under a
continuous filtered Brownian motion `(ℱ, W_Q, Q)` the stopped centered OU price `s ↦ B (min s T)`
is an `IsItoProcess` with drift `if s ≤ T then η s ω else 0` and diffusion `if s ≤ T then 1 else 0`,
then `optimalDualMartingale` is an `IsItoProcess` with drift
`if s ≤ T then (1 - P₁₂(T - s)) * (η s ω - (Gh s ω + Y s ω)) else 0` and deterministic diffusion
`optimalFeedbackDiffusion δ T`. -/
theorem isItoProcess_optimalDualMartingale_of_eta {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {W_Q W η : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q)
    (hcWQ : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ W_Q t ω)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (hW_adp : StronglyAdapted ℱ W)
    {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ) (T : ℝ≥0)
    (hη_pred : IsStronglyPredictable ℱ η)
    (hB_ito : IsItoProcess ℱ W_Q Q (fun t ω ↦ ouCenteredPrice μ S₀ W (min t T) ω)
      (fun t ω ↦ if t ≤ T then η t ω else 0) (fun t _ ↦ if t ≤ T then (1 : ℝ) else 0)) :
    IsItoProcess ℱ W_Q Q (optimalDualMartingale δ Φ₀ μ S₀ W T)
      (fun t ω ↦ if t ≤ T then
        optimalFeedbackDiffusion δ T t *
          (η t ω - (dualDensityDrift δ Φ₀ μ S₀ W T t ω + ouDrift μ S₀ W t ω)) else 0)
      (fun t _ ↦ optimalFeedbackDiffusion δ T t) := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  let B := ouCenteredPrice μ S₀ W
  let Y := ouDrift μ S₀ W
  let Φh := optimalSharePosition δ Φ₀ μ S₀ W T
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let Gh := dualDensityDrift δ Φ₀ μ S₀ W T
  let Bs : ℝ≥0 → Ω → ℝ := fun t ω ↦ B (min t T) ω
  let Ys : ℝ≥0 → Ω → ℝ := fun t ω ↦ (μ - S₀) - Bs t ω
  let μB : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then η t ω else 0
  let σB : ℝ≥0 → Ω → ℝ := fun t _ ↦ if t ≤ T then (1 : ℝ) else 0
  have hY_ito : IsItoProcess ℱ W_Q Q Ys (-μB) (-σB) := by
    have hconst := IsItoProcess.const hWQ hcWQ (ξ := fun _ ↦ μ - S₀) stronglyMeasurable_const
    have hsub := isItoProcess_sub hconst hB_ito
    have hX : (fun _ : ℝ≥0 ↦ fun _ : Ω ↦ μ - S₀) - Bs = Ys := by
      ext t ω; simp [Ys]
    have hμ : (0 : ℝ≥0 → Ω → ℝ) - μB = -μB := by ext t ω; simp
    have hσ : (0 : ℝ≥0 → Ω → ℝ) - σB = -σB := by ext t ω; simp
    rwa [hX, hμ, hσ] at hsub
  have hΦ_ito : IsItoProcess ℱ W_Q Q Φh (fun t ω ↦ if t ≤ T then φh t ω else 0) 0 := by
    have hΦ_adp := stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW_adp hWc T
    have hΦ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ Φh t ω := fun ω ↦
      continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)
    have hφ_adp := stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW_adp hWc T
    have hφ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ φh t ω := fun ω ↦
      continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
    have hφ_pred : IsStronglyPredictable ℱ φh := hφ_adp.isStronglyPredictable_of_continuous hφ_cont
    have hμ_pred : IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then φh t ω else 0) :=
      isStronglyPredictable_ite_le_const T hφ_pred
    have hμ_int : ∀ᵐ ω ∂Q, ∀ S : ℝ≥0,
        IntegrableOn (fun s ↦ if s ≤ T then φh s ω else 0) (Ioc 0 S) nnvolume :=
      .of_forall fun ω S ↦ by
        refine (integrableOn_Ioc_of_continuous (hφ_cont ω) S).congr_fun ?_ measurableSet_Ioc
        intro s _; dsimp only; split_ifs with h
        · rfl
        · exact optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W (lt_of_not_ge h) ω
    refine isItoProcess_of_integral hWQ hcWQ
      (hΦ_adp.isStronglyPredictable_of_continuous hΦ_cont) (.of_forall hΦ_cont) hμ_pred hμ_int
      (.of_forall fun ω t ↦ ?_)
    dsimp only [Φh]
    rw [optimalSharePosition_zero]
    have heq : (fun s : ℝ≥0 ↦ if s ≤ T then φh s ω else 0) = fun s ↦ φh s ω := by
      ext s; split_ifs with h
      · rfl
      · exact (optimalFeedbackStrategy_of_gt δ Φ₀ μ S₀ W (lt_of_not_ge h) ω).symm
    rw [heq]
    have hinter : (∫ s in Ioc 0 t, φh s ω ∂nnvolume) =
        ∫ s in Ioc 0 (min t T), φh s ω ∂nnvolume := by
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
  let p12' : ℝ → ℝ := fun u ↦
    -(1 + riccatiP11 δ u) * (riccatiP12 δ u - 1) + δ * riccatiP12 δ u * riccatiP22 δ u
  let p22' : ℝ → ℝ := fun u ↦ δ * riccatiP22 δ u ^ 2 - (riccatiP12 δ u - 1) ^ 2
  have hp12_ito : IsItoProcess ℱ W_Q Q
      (fun t _ ↦ riccatiP12 δ ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))
      (fun t _ ↦ if t ≤ T then -p12' ((T : ℝ) - (t : ℝ)) else 0) 0 :=
    isItoProcess_det_cut hWQ hcWQ T (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn
      (((((continuousOn_const.add (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn).neg).mul
        ((contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.sub continuousOn_const)).add
        (((contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.const_mul δ).mul
          (contDiffOn_riccatiP22 hδ (n := 0)).continuousOn)))
      (fun u hu ↦ riccati_ode_P12 hδ hu)
  have hp22_ito : IsItoProcess ℱ W_Q Q
      (fun t _ ↦ riccatiP22 δ ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))
      (fun t _ ↦ if t ≤ T then -p22' ((T : ℝ) - (t : ℝ)) else 0) 0 :=
    isItoProcess_det_cut hWQ hcWQ T (contDiffOn_riccatiP22 hδ (n := 0)).continuousOn
      ((((contDiffOn_riccatiP22 hδ (n := 0)).continuousOn.pow 2).const_mul δ).sub
        (((contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.sub continuousOn_const).pow 2))
      (fun u hu ↦ riccati_ode_P22 hδ hu)
  have hM_ito := (hB_ito.add (isItoProcess_mul hp12_ito hY_ito)).add
    (isItoProcess_mul hp22_ito hΦ_ito)
  have hM_eq : (Bs + fun t ω ↦ riccatiP12 δ ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)) * Ys t ω) +
      (fun t ω ↦ riccatiP22 δ ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)) * Φh t ω) =
      optimalDualMartingale δ Φ₀ μ S₀ W T := by
    ext t ω; rfl
  rw [hM_eq] at hM_ito
  let σM : ℝ≥0 → Ω → ℝ := fun t _ ↦ optimalFeedbackDiffusion δ T t
  let μM : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if t ≤ T then optimalFeedbackDiffusion δ T t * (η t ω - (Gh t ω + Y t ω)) else 0
  have hσM_pred : IsStronglyPredictable ℱ σM :=
    (brownianIntegrable_optimalFeedbackDiffusion (Q := Q) hδ T).isStronglyPredictable
  have hGh_pred : IsStronglyPredictable ℱ Gh := by
    have hS_adp := stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc
    have hΦ_adp := stronglyAdapted_optimalSharePosition hδ Φ₀ μ S₀ hW_adp hWc T
    have hGh₀_adp : StronglyAdapted ℱ (fun t ω ↦
        riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) * (μ - ouStockPrice μ S₀ W t ω) +
          (riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) - 1) * Φh t ω) := fun t ↦
      (stronglyMeasurable_const.mul (stronglyMeasurable_const.sub (hS_adp t))).add
        (stronglyMeasurable_const.mul (hΦ_adp t))
    have hGh₀_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦
        riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) * (μ - ouStockPrice μ S₀ W t ω) +
          (riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) - 1) * Φh t ω := fun ω ↦ by
      have hp11 : Continuous fun t : ℝ≥0 ↦ riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) :=
        (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
          (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
          fun _ ↦ le_max_left 0 _
      exact (hp11.mul (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω)))).add
        ((((continuous_riccatiP12_cut' hδ T).comp NNReal.continuous_coe).sub continuous_const).mul
          (continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)))
    have hGh_eq : Gh = fun t ω ↦ if t ≤ T then
        riccatiP11 δ (max 0 ((T : ℝ) - (t : ℝ))) * (μ - ouStockPrice μ S₀ W t ω) +
          (riccatiP12 δ (max 0 ((T : ℝ) - (t : ℝ))) - 1) * Φh t ω else 0 := by
      ext t ω; dsimp only [Gh]; rw [dualDensityDrift_apply]
      split_ifs with ht
      · rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]
      · rfl
    rw [hGh_eq]
    exact isStronglyPredictable_ite_le_const T
      (hGh₀_adp.isStronglyPredictable_of_continuous hGh₀_cont)
  have hY_adp : StronglyAdapted ℱ Y := fun s ↦
    stronglyMeasurable_const.sub (stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc s)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    hY_adp.isStronglyPredictable_of_continuous fun ω ↦
      continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  have hμM_pred : IsStronglyPredictable ℱ μM :=
    isStronglyPredictable_ite_le_const T (hσM_pred.mul (hη_pred.sub (hGh_pred.add hY_pred)))
  refine isItoProcess_congr hM_ito hμM_pred hσM_pred (.of_forall fun ω t ↦ ?_)
    (.of_forall fun ω t ↦ ?_)
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zero_mul, add_zero, mul_zero]
    dsimp only [μM, μB]
    by_cases ht : t ≤ T
    · have hmin : min t T = t := min_eq_left ht
      have hYt : Ys t ω = Y t ω := by
        dsimp only [Ys, Bs, Y, B]
        rw [hmin, ouDrift_eq_sub_ouCenteredPrice]
      have hφt : φh t ω = δ * (riccatiP12 δ ((T : ℝ) - (t : ℝ)) * Y t ω +
          riccatiP22 δ ((T : ℝ) - (t : ℝ)) * Φh t ω) := by
        dsimp only [φh, Y]
        rw [optimalFeedbackStrategy_apply, ite_eq_left ht, ← ouDrift_apply μ S₀ W t ω]
      have hGht : dualDensityDrift δ Φ₀ μ S₀ W T t ω =
          riccatiP11 δ ((T : ℝ) - (t : ℝ)) * Y t ω +
            (riccatiP12 δ ((T : ℝ) - (t : ℝ)) - 1) * Φh t ω := by
        dsimp only [Y]
        rw [dualDensityDrift_apply, ite_eq_left ht, ← ouDrift_apply μ S₀ W t ω]
      have hdiff_eq : optimalFeedbackDiffusion δ T t = 1 - riccatiP12 δ ((T : ℝ) - (t : ℝ)) := by
        rw [optimalFeedbackDiffusion_apply, ite_eq_left ht]
      simp only [ht, ↓reduceIte]
      dsimp only [p12', p22']
      rw [hmin, hYt, hφt, hGht, hdiff_eq]
      dsimp only [Y]
      ring
    · simp only [ht, ↓reduceIte]; ring
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, mul_zero, add_zero]
    dsimp only [σM, σB]
    by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte, optimalFeedbackDiffusion_apply, min_eq_left ht]; ring
    · simp only [ht, ↓reduceIte, optimalFeedbackDiffusion_apply]; ring

/-- Stopped centered Ornstein–Uhlenbeck price `t ↦ ouCenteredPrice μ S₀ W (min t T)` is an
`IsItoProcess` under `(ℱ, optimalDualBrownian, optimalDualMeasure)` (`0 < δ`). -/
theorem isItoProcess_ouCenteredPrice_stopped_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    IsItoProcess ℱ (optimalDualBrownian δ Φ₀ μ S₀ W T) (optimalDualMeasure δ Φ₀ μ S₀ hW T)
      (fun t ω ↦ ouCenteredPrice μ S₀ W (min t T) ω)
      (fun t ω ↦ if t ≤ T then
        dualDensityDrift δ Φ₀ μ S₀ W T t ω + ouDrift μ S₀ W t ω else 0)
      (fun t _ ↦ if t ≤ T then (1 : ℝ) else 0) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let WQ := optimalDualBrownian δ Φ₀ μ S₀ W T
  let B := ouCenteredPrice μ S₀ W
  let Y := ouDrift μ S₀ W
  let Gh := dualDensityDrift δ Φ₀ μ S₀ W T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQhat_ac : Qhat ≪ P := optimalDualMeasure_absolutelyContinuous hW δ Φ₀ μ S₀ T
  have hWQ_bm := (isFilteredPreBrownianReal_optimalDualBrownian hW hWc hδ Φ₀ μ S₀ T).1
  have hcWQ : ∀ᵐ ω ∂Qhat, Continuous fun t : ℝ≥0 ↦ WQ t ω :=
    .of_forall fun ω ↦ continuous_optimalDualBrownian hδ Φ₀ μ S₀ T (hWc ω)
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hB_adp := stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc
  have hBs_adp : StronglyAdapted ℱ (fun t ω ↦ B (min t T) ω) :=
    fun t ↦ (hB_adp (min t T)).mono (ℱ.mono (min_le_left t T))
  have hBs_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B (min t T) ω := fun ω ↦
    (continuous_ouCenteredPrice μ S₀ (hWc ω)).comp (continuous_id.min continuous_const)
  have hGh_loc : LocallyBrownianIntegrable ℱ P Gh :=
    locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T
  have hY_adp : StronglyAdapted ℱ Y := fun s ↦
    stronglyMeasurable_const.sub (stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc s)
  have hY_cont : ∀ ω, Continuous fun s : ℝ≥0 ↦ Y s ω := fun ω ↦
    continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  have hY_pred : IsStronglyPredictable ℱ Y := hY_adp.isStronglyPredictable_of_continuous hY_cont
  have hμ_pred : IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then Gh t ω + Y t ω else 0) :=
    isStronglyPredictable_ite_le_const T (hGh_loc.isStronglyPredictable.add hY_pred)
  have hσ_loc : LocallyBrownianIntegrable ℱ Qhat (fun t _ ↦ if t ≤ T then (1 : ℝ) else 0) := by
    have h1 : LocallyBrownianIntegrable ℱ Qhat (1 : ℝ≥0 → Ω → ℝ) :=
      (locallyBrownianIntegrable_const_iff (P := Qhat)).mpr stronglyMeasurable_const
    refine (h1.ite_le (isStoppingTime_const ℱ T)).congr
      (isStronglyPredictable_ite_le_const T stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ .of_forall fun _ ↦ by
        simp only [WithTop.coe_le_coe, Pi.one_apply])
  have hμ_int : ∀ᵐ ω ∂Qhat, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ if s ≤ T then Gh s ω + Y s ω else 0) (Ioc 0 S) nnvolume := by
    refine .of_forall fun ω S ↦ ?_
    have hGh_on : IntegrableOn (fun s ↦ Gh s ω) (Ioc 0 S) nnvolume := by
      have hp11 : Continuous fun s : ℝ≥0 ↦ riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
        (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
          (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
          fun _ ↦ le_max_left 0 _
      have hp12 : Continuous fun s : ℝ≥0 ↦ riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
        (continuous_riccatiP12_cut' hδ T).comp NNReal.continuous_coe
      have hcont : Continuous fun s : ℝ≥0 ↦
          riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * Y s ω +
            (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) *
              optimalSharePosition δ Φ₀ μ S₀ W T s ω :=
        (hp11.mul (hY_cont ω)).add
          ((hp12.sub continuous_const).mul (continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)))
      refine ((integrableOn_Ioc_of_continuous hcont S).indicator
        (measurableSet_Iic (a := T))).congr_fun ?_ measurableSet_Ioc
      intro s _
      by_cases hs : s ≤ T
      · rw [indicator_of_mem hs]
        dsimp only [Gh, Y]
        rw [dualDensityDrift_apply, ite_eq_left hs, ← ouDrift_apply,
          max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))]
      · rw [indicator_of_notMem hs]; dsimp only [Gh]; rw [dualDensityDrift_apply, ite_eq_right hs]
    have hY_on : IntegrableOn (fun s ↦ Y s ω) (Ioc 0 S) nnvolume :=
      integrableOn_Ioc_of_continuous (hY_cont ω) S
    exact ((hGh_on.add hY_on).indicator (measurableSet_Iic (a := T))).congr_fun
      (fun s _ ↦ by by_cases hs : s ≤ T <;> simp [hs]) measurableSet_Ioc
  refine ⟨hWQ_bm, hcWQ, hBs_adp.isStronglyPredictable_of_continuous hBs_cont, .of_forall hBs_cont,
    hμ_pred, hμ_int, hσ_loc, ?_⟩
  have h1_loc : LocallyBrownianIntegrable ℱ Qhat (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := Qhat)).mpr stronglyMeasurable_const
  have hstop : hWQ_bm.localItoIntegral (fun t _ ↦ if t ≤ T then (1 : ℝ) else 0) ≡ᵐ[Qhat]
      stoppedProcess (hWQ_bm.localItoIntegral 1) (fun _ ↦ (T : WithTop ℝ≥0)) := by
    refine Indistinguishable.trans ?_
      (hWQ_bm.localItoIntegral_ite_le_indist hcWQ h1_loc (isStoppingTime_const ℱ T))
    exact hWQ_bm.localItoIntegral_congr_indist hcWQ hσ_loc
      (h1_loc.ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [WithTop.coe_le_coe, Pi.one_apply]
  have hW0_Q : W 0 =ᵐ[Qhat] 0 := hQhat_ac hW.eval_zero_ae_eq_zero
  filter_upwards [hstop, (hWQ_bm.localItoIntegral_one_indist hcWQ), hW0_Q]
    with ω hst h1ω hW0 t
  change W 0 ω = 0 at hW0
  have hmin_eq : (∫ s in Ioc 0 t, (if s ≤ T then Gh s ω + Y s ω else 0) ∂nnvolume) =
      (∫ s in Ioc 0 (min t T), Gh s ω ∂nnvolume) +
        (∫ s in Ioc 0 (min t T), Y s ω ∂nnvolume) := by
    have hcongr : (∫ s in Ioc 0 t, (if s ≤ T then Gh s ω + Y s ω else 0) ∂nnvolume) =
        ∫ s in Ioc 0 t, (Iic T).indicator (fun u ↦ Gh u ω + Y u ω) s ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by by_cases hs : s ≤ T <;> simp [hs]
    have hinter : Ioc (0 : ℝ≥0) t ∩ Iic T = Ioc 0 (min t T) := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]; tauto
    have hGh_on : IntegrableOn (fun s ↦ Gh s ω) (Ioc 0 (min t T)) nnvolume := by
      have hp11 : Continuous fun s : ℝ≥0 ↦ riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
        (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
          (continuous_const.max (continuous_const.sub NNReal.continuous_coe))
          fun _ ↦ le_max_left 0 _
      have hp12 : Continuous fun s : ℝ≥0 ↦ riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
        (continuous_riccatiP12_cut' hδ T).comp NNReal.continuous_coe
      have hcont : Continuous fun s : ℝ≥0 ↦
          riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * Y s ω +
            (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) *
              optimalSharePosition δ Φ₀ μ S₀ W T s ω :=
        (hp11.mul (hY_cont ω)).add
          ((hp12.sub continuous_const).mul (continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)))
      refine (integrableOn_Ioc_of_continuous hcont (min t T)).congr_fun ?_ measurableSet_Ioc
      intro s hs
      have hsT : s ≤ T := hs.2.trans (min_le_right t T)
      dsimp only [Gh, Y]
      rw [dualDensityDrift_apply, ite_eq_left hsT, ← ouDrift_apply,
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT))]
    have hY_on : IntegrableOn (fun s ↦ Y s ω) (Ioc 0 (min t T)) nnvolume :=
      integrableOn_Ioc_of_continuous (hY_cont ω) (min t T)
    rw [hcongr, setIntegral_indicator measurableSet_Iic, hinter, integral_add hGh_on hY_on]
  have hito_t : hWQ_bm.localItoIntegral (fun s _ ↦ if s ≤ T then (1 : ℝ) else 0) t ω =
      WQ (min t T) ω := by
    rw [hst t]
    rcases le_total t T with ht | ht
    · have hle : (t : WithTop ℝ≥0) ≤ (fun _ ↦ (T : WithTop ℝ≥0)) ω := WithTop.coe_le_coe.mpr ht
      rw [min_eq_left ht]
      exact (stoppedProcess_eq_of_le (u := hWQ_bm.localItoIntegral 1)
        (τ := fun _ ↦ (T : WithTop ℝ≥0)) hle).trans (h1ω t)
    · have hge : (fun _ ↦ (T : WithTop ℝ≥0)) ω ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr ht
      rw [min_eq_right ht]
      exact (stoppedProcess_eq_of_ge (u := hWQ_bm.localItoIntegral 1)
        (τ := fun _ ↦ (T : WithTop ℝ≥0)) hge).trans (by
          change hWQ_bm.localItoIntegral 1 (WithTop.untopD _ (T : WithTop ℝ≥0)) ω = WQ T ω
          rw [WithTop.untopD_coe]
          exact h1ω T)
  have hWQ_eval : WQ (min t T) ω =
      W (min t T) ω - ∫ s in Ioc 0 (min t T), Gh s ω ∂nnvolume := by
    dsimp only [WQ]
    rw [optimalDualBrownian_apply, girsanovDrift_apply, min_eq_left (min_le_right t T)]
  have hB_int := ouCenteredPrice_eq_integral μ S₀ (hWc ω) (min t T)
  have hY_int : (∫ s in Ioc 0 (min t T), Y s ω ∂nnvolume) =
      ∫ s in Ioc 0 (min t T), (μ - S₀ - B s ω) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ouDrift_eq_sub_ouCenteredPrice μ S₀ W s ω
  have hB0 : B (min 0 T) ω = 0 := by
    rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)]; exact ouCenteredPrice_zero μ S₀ W ω
  change B (min t T) ω = B (min 0 T) ω +
      (∫ s in Ioc 0 t, (if s ≤ T then Gh s ω + Y s ω else 0) ∂nnvolume) +
      hWQ_bm.localItoIntegral (fun s _ ↦ if s ≤ T then (1 : ℝ) else 0) t ω
  dsimp only [B] at hB0 ⊢
  rw [hB0, hmin_eq, hito_t, hWQ_eval, hY_int, hB_int, hW0]
  ring

/-- `optimalDualMartingale` is a zero-drift `IsItoProcess` under `(ℱ, optimalDualBrownian,
optimalDualMeasure)` with deterministic diffusion `optimalFeedbackDiffusion` (`0 < δ`). -/
theorem isItoProcess_optimalDualMartingale {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    IsItoProcess ℱ (optimalDualBrownian δ Φ₀ μ S₀ W T) (optimalDualMeasure δ Φ₀ μ S₀ hW T)
      (optimalDualMartingale δ Φ₀ μ S₀ W T) 0 (fun t _ ↦ optimalFeedbackDiffusion δ T t) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let WQ := optimalDualBrownian δ Φ₀ μ S₀ W T
  let Gh := dualDensityDrift δ Φ₀ μ S₀ W T
  let Y := ouDrift μ S₀ W
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hWQ_bm := (isFilteredPreBrownianReal_optimalDualBrownian hW hWc hδ Φ₀ μ S₀ T).1
  have hcWQ : ∀ᵐ ω ∂Qhat, Continuous fun t : ℝ≥0 ↦ WQ t ω :=
    .of_forall fun ω ↦ continuous_optimalDualBrownian hδ Φ₀ μ S₀ T (hWc ω)
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hGh_loc : LocallyBrownianIntegrable ℱ P Gh :=
    locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T
  have hY_adp : StronglyAdapted ℱ Y := fun s ↦
    stronglyMeasurable_const.sub (stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc s)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    hY_adp.isStronglyPredictable_of_continuous fun ω ↦
      continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  have hB_ito := isItoProcess_ouCenteredPrice_stopped_optimalDual hW hWc hδ Φ₀ μ S₀ T
  have hM := isItoProcess_optimalDualMartingale_of_eta hWQ_bm hcWQ hWc hW_adp hδ Φ₀ μ S₀ T
    (hGh_loc.isStronglyPredictable.add hY_pred) hB_ito
  have hσ_pred : IsStronglyPredictable ℱ (fun t _ ↦ optimalFeedbackDiffusion δ T t) :=
    (brownianIntegrable_optimalFeedbackDiffusion (Q := Qhat) hδ T).isStronglyPredictable
  exact isItoProcess_congr hM stronglyMeasurable_const hσ_pred
    (.of_forall fun ω t ↦ by dsimp only [Gh, Y]; by_cases ht : t ≤ T <;> simp [ht])
    (.of_forall fun ω t ↦ rfl)

/-- Under `optimalDualMeasure`, `optimalDualMartingale` equals its initial value plus the Itô
integral of `optimalFeedbackDiffusion` with respect to `optimalDualBrownian`, and forms an
`(ℱ, optimalDualMeasure)`-martingale (`0 < δ`). -/
theorem optimalDualMartingale_ae_eq_itoIntegral {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    optimalDualMartingale δ Φ₀ μ S₀ W T ≡ᵐ[optimalDualMeasure δ Φ₀ μ S₀ hW T]
        (fun t ω ↦ optimalDualMartingale δ Φ₀ μ S₀ W T 0 ω +
          (isFilteredPreBrownianReal_optimalDualBrownian hW hWc hδ Φ₀ μ S₀ T).1.itoIntegral
            (fun s _ ↦ optimalFeedbackDiffusion δ T s) t ω) ∧
      Martingale (optimalDualMartingale δ Φ₀ μ S₀ W T) ℱ (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let hWQ := (isFilteredPreBrownianReal_optimalDualBrownian hW hWc hδ Φ₀ μ S₀ T).1
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hcWQ : ∀ᵐ ω ∂Qhat, Continuous fun t : ℝ≥0 ↦ optimalDualBrownian δ Φ₀ μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_optimalDualBrownian hδ Φ₀ μ S₀ T (hWc ω)
  have hM_ito := isItoProcess_optimalDualMartingale hW hWc hδ Φ₀ μ S₀ T
  have hσ_bi := brownianIntegrable_optimalFeedbackDiffusion (ℱ := ℱ) (Q := Qhat) hδ T
  have hind : optimalDualMartingale δ Φ₀ μ S₀ W T ≡ᵐ[Qhat] fun t ω ↦
      optimalDualMartingale δ Φ₀ μ S₀ W T 0 ω +
        hWQ.itoIntegral (fun s _ ↦ optimalFeedbackDiffusion δ T s) t ω := by
    filter_upwards [hM_ito.eq_indist,
      hWQ.localItoIntegral_eq_itoIntegral_indist hcWQ hσ_bi] with ω hMω hIω t
    simpa [Pi.zero_apply] using (hMω t).trans (congrArg _ (hIω t))
  refine ⟨hind, ?_⟩
  let c₀ : ℝ := riccatiP12 δ (T : ℝ) * (μ - S₀) + riccatiP22 δ (T : ℝ) * Φ₀
  have hc₀ (ω : Ω) : optimalDualMartingale δ Φ₀ μ S₀ W T 0 ω = c₀ :=
    optimalDualMartingale_zero δ Φ₀ μ S₀ W T ω
  have hI_mart := hWQ.martingale_itoIntegral hcWQ hσ_bi
  refine ⟨hM_ito.stronglyAdapted_X, fun s t hst ↦ ?_⟩
  have hI_ce := hI_mart.condExp_ae_eq hst
  have hce1 : Qhat[optimalDualMartingale δ Φ₀ μ S₀ W T t | ℱ s] =ᵐ[Qhat]
      Qhat[fun ω ↦ c₀ + hWQ.itoIntegral (fun u _ ↦ optimalFeedbackDiffusion δ T u) t ω | ℱ s] :=
    condExp_congr_ae (by
      filter_upwards [hind.ae_eq_eval t] with ω hω
      rw [hω, hc₀ ω])
  have hce2 : Qhat[fun ω ↦ c₀ +
        hWQ.itoIntegral (fun u _ ↦ optimalFeedbackDiffusion δ T u) t ω | ℱ s] =ᵐ[Qhat]
      Qhat[fun _ ↦ c₀ | ℱ s] +
        Qhat[hWQ.itoIntegral (fun u _ ↦ optimalFeedbackDiffusion δ T u) t | ℱ s] :=
    condExp_add (m := ℱ s) (integrable_const (μ := Qhat) c₀)
      ((hWQ.memLp_itoIntegral hcWQ hσ_bi t).integrable one_le_two)
  filter_upwards [hce1, hce2, hI_ce, hind.ae_eq_eval s] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, condExp_const (ℱ.le s) c₀, h3, h4, hc₀ ω]

/-- Conditional expectation of the terminal centered price `ouCenteredPrice μ S₀ W T` under
`optimalDualMeasure` equals `optimalDualMartingale δ Φ₀ μ S₀ W T t` (`t ≤ T`, `0 < δ`). -/
theorem condExp_ouCenteredPrice_optimalDualMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T t : ℝ≥0} (ht : t ≤ T) :
    (optimalDualMeasure δ Φ₀ μ S₀ hW T)[ouCenteredPrice μ S₀ W T | ℱ t] =ᵐ[
        optimalDualMeasure δ Φ₀ μ S₀ hW T]
      optimalDualMartingale δ Φ₀ μ S₀ W T t := by
  have hmart := (optimalDualMartingale_ae_eq_itoIntegral hW hWc hδ Φ₀ μ S₀ T).2
  have heq_T : optimalDualMartingale δ Φ₀ μ S₀ W T T = ouCenteredPrice μ S₀ W T := by
    ext ω; exact optimalDualMartingale_at_maturity δ Φ₀ μ S₀ W T ω
  simpa only [heq_T] using hmart.condExp_ae_eq ht

/-- Equation `\eqref{portfolio}` under both $\hat{\mathbb{Q}}$ and $P$: for every $t \in [0, T]$
and $\delta > 0$,
$$\hat{\phi}_t = \delta\,\mathbb{E}_{\hat{\mathbb{Q}}}[B_T - B_t \mid \mathcal{F}_t]$$
almost surely under $\hat{\mathbb{Q}}$ and $P$. -/
theorem optimalFeedbackStrategy_ae_eq_condExp_optimalDualMeasure {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T t : ℝ≥0} (ht : t ≤ T) :
    (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t =ᵐ[optimalDualMeasure δ Φ₀ μ S₀ hW T]
        fun ω ↦ δ * (optimalDualMeasure δ Φ₀ μ S₀ hW T)[
          fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ∧
      (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t =ᵐ[P]
        fun ω ↦ δ * (optimalDualMeasure δ Φ₀ μ S₀ hW T)[
          fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hBT_int : Integrable (ouCenteredPrice μ S₀ W T) Qhat :=
    (memLp_ouCenteredPrice_optimalDual hW hWc hδ Φ₀ μ S₀ le_rfl).integrable one_le_two
  have hBt_int : Integrable (ouCenteredPrice μ S₀ W t) Qhat :=
    (memLp_ouCenteredPrice_optimalDual hW hWc hδ Φ₀ μ S₀ ht).integrable one_le_two
  have hBt_sm : StronglyMeasurable[ℱ t] (ouCenteredPrice μ S₀ W t) :=
    stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc t
  have hsub := condExp_sub (m := ℱ t) hBT_int hBt_int
  have hself := condExp_of_stronglyMeasurable (ℱ.le t) hBt_sm hBt_int
  have hceT := condExp_ouCenteredPrice_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ ht
  have hae_Q : optimalFeedbackStrategy δ Φ₀ μ S₀ W T t =ᵐ[Qhat]
      fun ω ↦ δ * Qhat[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' -
        ouCenteredPrice μ S₀ W t ω' | ℱ t] ω := by
    filter_upwards [hsub, hceT] with ω hsubω hceω
    change _ = δ * Qhat[ouCenteredPrice μ S₀ W T - ouCenteredPrice μ S₀ W t | ℱ t] ω
    rw [hsubω, Pi.sub_apply, hself, hceω, mul_sub_optimalDualMartingale_eq Φ₀ μ S₀ W ht ω]
  exact ⟨hae_Q, (absolutelyContinuous_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T).ae_eq hae_Q⟩

end MartingaleAndCondExp

end Papers.arxiv_2509_25472

end
