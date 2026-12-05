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

public import Papers.arxiv_2509_25472.RiccatiFactorization

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous

/-!
# Optimal Dual Measure and Grönwall Moment Bounds

This module constructs the optimal dual probability measure $\hat{\mathbb{Q}} \sim P$ associated
with the Riccati–Girsanov drift $\hat{G}$ (`optimalDualMeasure`), verifies that the shifted
process `optimalDualBrownian` is a continuous $(\mathcal{F}_t, \hat{\mathbb{Q}})$-Brownian motion,
and proves pathwise Grönwall and finite exponential-square supremum moment bounds under
$\hat{\mathbb{Q}}$ in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2509.25472».optimalDualMeasure`, `Papers.«arxiv-2509.25472».optimalDualBrownian`:
  the optimal dual Girsanov probability measure $\hat{\mathbb{Q}}$ and its
  $\hat{\mathbb{Q}}$-Brownian motion $W^{\hat{\mathbb{Q}}}$.
* `Papers.«arxiv-2509.25472».exists_linear_bound_optimalFeedbackStrategy`,
  `Papers.«arxiv-2509.25472».exists_quad_bound_portfolioWealth_optimal`,
  `Papers.«arxiv-2509.25472».exists_quad_bound_ouLogDensityPathwise`: pathwise growth estimates
  in terms of `pathSupSq (ouCenteredPrice μ S₀ W) T`.
* `Papers.«arxiv-2509.25472».exists_gronwall_bound_pathSupSq_optimalDual`,
  `Papers.«arxiv-2509.25472».exists_integrable_exp_mul_sup_sq_ouCenteredPrice_optimalDual`:
  Grönwall estimate and finite exponential-square supremum moments under $\hat{\mathbb{Q}}$.

## Source correspondence

* Optimal dual measure $\hat{\mathbb{Q}}$, its Brownian driver $W^{\hat{\mathbb{Q}}}$, and
  quadratic moment bounds supporting Section 2 of `arxiv.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section OptimalDualSetup

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma continuous_riccatiP11_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun u : ℝ ↦ riccatiP11 δ (max 0 ((T : ℝ) - u)) :=
  (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP12_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun u : ℝ ↦ riccatiP12 δ (max 0 ((T : ℝ) - u)) :=
  (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP22_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun u : ℝ ↦ riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
  (contDiffOn_riccatiP22 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

/-- Optimal dual Girsanov probability measure $\hat{\mathbb{Q}}$ solving the dual problem
`\eqref{duality}`: $\mathrm{d}\hat{\mathbb{Q}}/\mathrm{d}P = \mathcal{E}(\hat{G}\bullet W)_T$. -/
def optimalDualMeasure (δ Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) : Measure Ω :=
  girsanovMeasure P (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T)) T

/-- Unfolding equation for `optimalDualMeasure`. -/
theorem optimalDualMeasure_def (δ Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) :
    optimalDualMeasure δ Φ₀ μ S₀ hW T =
      girsanovMeasure P (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T)) T := by rfl

/-- Evaluation formula for `optimalDualMeasure` on measurable sets. -/
@[simp, grind =]
theorem optimalDualMeasure_apply (δ Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet A) :
    optimalDualMeasure δ Φ₀ μ S₀ hW T A =
      ∫⁻ ω in A, ENNReal.ofReal (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω) ∂P :=
  girsanovMeasure_apply P _ T hA

/-- `optimalDualMeasure` is a probability measure (`0 < δ`). -/
theorem isProbabilityMeasure_optimalDualMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    IsProbabilityMeasure (optimalDualMeasure δ Φ₀ μ S₀ hW T) :=
  (hW.isFilteredPreBrownianReal_girsanovDrift (.of_forall hWc)
    (locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T)
    (martingale_stochasticExp_dualDensityDrift_min hW hWc hδ Φ₀ μ S₀ T)).1

/-- $\hat{\mathbb{Q}} \ll P$. -/
theorem optimalDualMeasure_absolutelyContinuous {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (δ Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    optimalDualMeasure δ Φ₀ μ S₀ hW T ≪ P :=
  girsanovMeasure_absolutelyContinuous P _ T

/-- $P \ll \hat{\mathbb{Q}}$ (`0 < δ`). -/
theorem absolutelyContinuous_optimalDualMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    P ≪ optimalDualMeasure δ Φ₀ μ S₀ hW T :=
  (hW.isFilteredPreBrownianReal_girsanovDrift (.of_forall hWc)
    (locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T)
    (martingale_stochasticExp_dualDensityDrift_min hW hWc hδ Φ₀ μ S₀ T)).2.2.1

/-- Girsanov-compensated Brownian motion $W^{\hat{\mathbb{Q}}}_t = W_t - \int_0^{t\wedge T}
\hat{G}_s\,\mathrm{d}s$. -/
def optimalDualBrownian (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  girsanovDrift W (dualDensityDrift δ Φ₀ μ S₀ W T) T t ω

/-- Unfolding equation for `optimalDualBrownian`. -/
theorem optimalDualBrownian_def (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    optimalDualBrownian δ Φ₀ μ S₀ W T =
      girsanovDrift W (dualDensityDrift δ Φ₀ μ S₀ W T) T := by rfl

/-- Pointwise evaluation rule for `optimalDualBrownian`. -/
@[simp, grind =]
theorem optimalDualBrownian_apply (δ Φ₀ μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    optimalDualBrownian δ Φ₀ μ S₀ W T t ω =
      girsanovDrift W (dualDensityDrift δ Φ₀ μ S₀ W T) T t ω := by rfl

/-- Sample-path continuity of `optimalDualBrownian` for every continuous trajectory of `W`
(`0 < δ`). -/
theorem continuous_optimalDualBrownian {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) {ω : Ω} (hWc : Continuous fun s : ℝ≥0 ↦ W s ω) :
    Continuous fun t : ℝ≥0 ↦ optimalDualBrownian δ Φ₀ μ S₀ W T t ω := by
  let g_fn : ℝ → ℝ := fun u ↦
    riccatiP11 δ (max 0 ((T : ℝ) - u)) * (μ - ouStockPrice μ S₀ W u.toNNReal ω) +
      (riccatiP12 δ (max 0 ((T : ℝ) - u)) - 1) *
        optimalSharePosition δ Φ₀ μ S₀ W T u.toNNReal ω
  have hp11 := continuous_riccatiP11_cut hδ T
  have hp12 := continuous_riccatiP12_cut hδ T
  have hg_cont : Continuous g_fn :=
    (hp11.mul (continuous_const.sub
      ((continuous_ouStockPrice μ S₀ hWc).comp continuous_real_toNNReal))).add
      ((hp12.sub continuous_const).mul
        ((continuous_optimalSharePosition hδ Φ₀ μ S₀ hWc).comp continuous_real_toNNReal))
  have hprim : Continuous fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g_fn u :=
    continuous_iff_continuousAt.mpr fun x ↦
      (intervalIntegral.integral_hasStrictDerivAt_right (hg_cont.intervalIntegrable 0 x)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x))
        hg_cont.continuousAt).hasDerivAt.continuousAt
  have heq : (fun t : ℝ≥0 ↦ optimalDualBrownian δ Φ₀ μ S₀ W T t ω) =
      fun t : ℝ≥0 ↦ W t ω - ∫ u in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), g_fn u := by
    ext t
    rw [optimalDualBrownian_apply, girsanovDrift_apply]
    congr 1
    have hcongr : (∫ s in Ioc 0 (min t T), dualDensityDrift δ Φ₀ μ S₀ W T s ω ∂nnvolume) =
        ∫ s in Ioc 0 (min t T), g_fn (s : ℝ) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hsT : s ≤ T := hs.2.trans (min_le_right t T)
        have hmax : max 0 ((T : ℝ) - (s : ℝ)) = (T : ℝ) - (s : ℝ) :=
          max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT))
        dsimp only [g_fn]
        rw [dualDensityDrift_apply, ite_eq_left hsT, hmax, Real.toNNReal_coe]
    rw [hcongr, setIntegral_Ioc_nnvolume_eq_intervalIntegral_real]
  rw [heq]
  exact hWc.sub (hprim.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

/-- Under `(ℱ, optimalDualMeasure ...)`, `optimalDualBrownian` is a continuous filtered Brownian
motion (`0 < δ`). -/
theorem isFilteredPreBrownianReal_optimalDualBrownian {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    IsFilteredPreBrownianReal ℱ (optimalDualBrownian δ Φ₀ μ S₀ W T)
        (optimalDualMeasure δ Φ₀ μ S₀ hW T) ∧
      IsBrownianReal (optimalDualBrownian δ Φ₀ μ S₀ W T)
        (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  have hmart := martingale_stochasticExp_dualDensityDrift_min hW hWc hδ Φ₀ μ S₀ T
  have hGh := locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T
  exact ⟨(hW.isFilteredPreBrownianReal_girsanovDrift (.of_forall hWc) hGh hmart).2.2.2,
    hW.isBrownianReal_girsanovDrift (.of_forall hWc) hGh hmart⟩

end OptimalDualSetup

/-! ### 1. Pathwise Growth Estimates and Exponential Moments under $\hat{\mathbb{Q}}$ -/

section DualMomentBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Pathwise linear growth bound for `optimalFeedbackStrategy` in terms of
`pathSupSq (ouCenteredPrice μ S₀ W) T` (`0 < δ`). -/
theorem exists_linear_bound_optimalFeedbackStrategy {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (t : ℝ≥0) {ω : Ω},
      (Continuous fun s : ℝ≥0 ↦ W s ω) →
      |optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω| ≤
        K₁ + K₂ * Real.sqrt (pathSupSq (ouCenteredPrice μ S₀ W) T ω) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hΦ⟩ := exists_linear_bound_optimalSharePosition (W := W) hδ Φ₀ μ S₀ T
  obtain ⟨M₁₂, hM₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    (continuous_riccatiP12_cut hδ T).continuousOn
  obtain ⟨M₂₂, hM₂₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    (continuous_riccatiP22_cut hδ T).continuousOn
  let K₁₂ : ℝ := max M₁₂ 0
  let K₂₂ : ℝ := max M₂₂ 0
  have hK₁₂ : 0 ≤ K₁₂ := le_max_right _ _
  have hK₂₂ : 0 ≤ K₂₂ := le_max_right _ _
  refine ⟨δ * (K₁₂ * |μ - S₀| + K₂₂ * (C₁ + C₂ * |S₀|)),
      δ * (K₁₂ + K₂₂ * C₂), by positivity, by positivity, fun t {ω} hWc ↦ ?_⟩
  rw [optimalFeedbackStrategy_apply]
  split_ifs with ht
  · have hBc := continuous_ouCenteredPrice μ S₀ hWc
    let M_B := Real.sqrt (pathSupSq (ouCenteredPrice μ S₀ W) T ω)
    have hBt_le : |ouCenteredPrice μ S₀ W t ω| ≤ M_B := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq ht hBc)
    have htT : (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hmax : max 0 ((T : ℝ) - (t : ℝ)) = (T : ℝ) - (t : ℝ) :=
      max_eq_right (sub_nonneg.mpr htT.2)
    have hp12 : |riccatiP12 δ ((T : ℝ) - (t : ℝ))| ≤ K₁₂ := by
      rw [← hmax]; exact (hM₁₂ (t : ℝ) htT).trans (le_max_left _ _)
    have hp22 : |riccatiP22 δ ((T : ℝ) - (t : ℝ))| ≤ K₂₂ := by
      rw [← hmax]; exact (hM₂₂ (t : ℝ) htT).trans (le_max_left _ _)
    have hY_eq : μ - ouStockPrice μ S₀ W t ω = (μ - S₀) - ouCenteredPrice μ S₀ W t ω := by
      rw [ouCenteredPrice_apply]; ring
    have hY_le : |μ - ouStockPrice μ S₀ W t ω| ≤ |μ - S₀| + M_B := by
      rw [hY_eq]; exact (abs_sub _ _).trans (add_le_add le_rfl hBt_le)
    have hΦ_le : |optimalSharePosition δ Φ₀ μ S₀ W T t ω| ≤ (C₁ + C₂ * |S₀|) + C₂ * M_B := by
      have hSc := continuous_ouStockPrice μ S₀ hWc
      have hM_nn : 0 ≤ M_B := Real.sqrt_nonneg _
      have hS_sup : pathSupSq (ouStockPrice μ S₀ W) T ω ≤ (|S₀| + M_B) ^ 2 := by
        rw [pathSupSq_apply]
        refine csSup_le ⟨(ouStockPrice μ S₀ W 0 ω) ^ 2, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        have hBs : |ouCenteredPrice μ S₀ W s ω| ≤ M_B := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq hs.2 hBc)
        have hSs : |ouStockPrice μ S₀ W s ω| ≤ |S₀| + M_B := by
          rw [show ouStockPrice μ S₀ W s ω = S₀ + ouCenteredPrice μ S₀ W s ω by
            rw [ouCenteredPrice_apply]; ring]
          exact (abs_add_le _ _).trans (add_le_add le_rfl hBs)
        dsimp only
        rw [← sq_abs (ouStockPrice μ S₀ W s ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hSs 2
      have hsqrt : Real.sqrt (pathSupSq (ouStockPrice μ S₀ W) T ω) ≤ |S₀| + M_B :=
        (Real.sqrt_le_sqrt hS_sup).trans_eq (Real.sqrt_sq (by positivity))
      have h1 := hΦ t hWc
      have h2 := mul_le_mul_of_nonneg_left hsqrt hC₂
      linarith
    rw [abs_mul, abs_of_pos hδ]
    calc δ * |riccatiP12 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
            riccatiP22 δ ((T : ℝ) - (t : ℝ)) * optimalSharePosition δ Φ₀ μ S₀ W T t ω|
        ≤ δ * ((K₁₂ * |μ - S₀| + K₂₂ * (C₁ + C₂ * |S₀|)) + (K₁₂ + K₂₂ * C₂) * M_B) := by
          refine mul_le_mul_of_nonneg_left ?_ hδ.le
          calc |riccatiP12 δ ((T : ℝ) - (t : ℝ)) * (μ - ouStockPrice μ S₀ W t ω) +
                  riccatiP22 δ ((T : ℝ) - (t : ℝ)) * optimalSharePosition δ Φ₀ μ S₀ W T t ω|
              ≤ |riccatiP12 δ ((T : ℝ) - (t : ℝ))| * |μ - ouStockPrice μ S₀ W t ω| +
                  |riccatiP22 δ ((T : ℝ) - (t : ℝ))| *
                    |optimalSharePosition δ Φ₀ μ S₀ W T t ω| := by
                refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
            _ ≤ K₁₂ * (|μ - S₀| + M_B) + K₂₂ * ((C₁ + C₂ * |S₀|) + C₂ * M_B) :=
                add_le_add (mul_le_mul hp12 hY_le (abs_nonneg _) hK₁₂)
                  (mul_le_mul hp22 hΦ_le (abs_nonneg _) hK₂₂)
            _ = (K₁₂ * |μ - S₀| + K₂₂ * (C₁ + C₂ * |S₀|)) + (K₁₂ + K₂₂ * C₂) * M_B := by ring
      _ = δ * (K₁₂ * |μ - S₀| + K₂₂ * (C₁ + C₂ * |S₀|)) + δ * (K₁₂ + K₂₂ * C₂) * M_B := by ring
  · rw [abs_zero]; positivity

/-- Pathwise quadratic supremum bound on `portfolioWealth δ Φ₀ S φ̂ T` (`0 < δ`). -/
theorem exists_quad_bound_portfolioWealth_optimal {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) :
    ∃ A₁ A₂ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ ∀ {ω : Ω}, (Continuous fun s : ℝ≥0 ↦ W s ω) →
      |portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
          (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω| ≤
        A₁ + A₂ * pathSupSq (ouCenteredPrice μ S₀ W) T ω := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hφ⟩ := exists_linear_bound_optimalFeedbackStrategy (W := W) hδ Φ₀ μ S₀ T
  let A₁ : ℝ := |Φ₀| ^ 2 / 2 + (T : ℝ) * (2 + 1 / (2 * δ)) * (2 * K₁ ^ 2)
  let A₂ : ℝ := 1 / 2 + (T : ℝ) * (2 + (2 + 1 / (2 * δ)) * (2 * K₂ ^ 2))
  refine ⟨A₁, A₂, by positivity, by positivity, fun {ω} hWc ↦ ?_⟩
  have hBc := continuous_ouCenteredPrice μ S₀ hWc
  have hφc := continuous_optimalFeedbackStrategy (W := W) hδ Φ₀ μ S₀ (T := T) hWc
  let M : ℝ := pathSupSq (ouCenteredPrice μ S₀ W) T ω
  have hM_nn : 0 ≤ M := pathSupSq_nonneg T hBc
  have hB_diff (s : ℝ≥0) (hs : s ≤ T) :
      |ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W s ω| ≤ 2 * Real.sqrt M := by
    have hBT : |ouCenteredPrice μ S₀ W T ω| ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq le_rfl hBc)
    have hBs : |ouCenteredPrice μ S₀ W s ω| ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq hs hBc)
    exact (abs_sub _ _).trans (by linarith)
  have hφ_sq (s : ℝ≥0) :
      (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2 ≤ 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M := by
    have h1 := hφ s hWc
    have h2 : (K₁ + K₂ * Real.sqrt M) ^ 2 ≤ 2 * K₁ ^ 2 + 2 * (K₂ * Real.sqrt M) ^ 2 := by
      nlinarith [sq_nonneg (K₁ - K₂ * Real.sqrt M)]
    calc (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2
        = |optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω| ^ 2 := (sq_abs _).symm
      _ ≤ (K₁ + K₂ * Real.sqrt M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ 2 * K₁ ^ 2 + 2 * (K₂ * Real.sqrt M) ^ 2 := h2
      _ = 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M := by rw [mul_pow, Real.sq_sqrt hM_nn]; ring
  have hint_φsq : (∫ s in Ioc 0 T, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2 ∂nnvolume) ≤
      (T : ℝ) * (2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M) := by
    have h1 : IntegrableOn (fun s ↦ (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2)
        (Ioc 0 T) nnvolume := integrableOn_Ioc_of_continuous (hφc.pow 2) T
    have hcst := integrableOn_const (μ := nnvolume) (s := Ioc 0 T)
      (C := 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    calc ∫ s in Ioc 0 T, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 T, (2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M) ∂nnvolume :=
          setIntegral_mono_on h1 hcst measurableSet_Ioc fun s _ ↦ hφ_sq s
      _ = (T : ℝ) * (2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M) := by
          rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
            smul_eq_mul]
  have hint_cross : |∫ s in Ioc 0 T, optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω *
        (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W s ω) ∂nnvolume| ≤
      (T : ℝ) * (2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M + 2 * M) := by
    have hS_diff (s : ℝ≥0) :
        ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W s ω =
          ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W s ω := by
      rw [ouCenteredPrice_apply, ouCenteredPrice_apply]; ring
    have hcont : Continuous fun s : ℝ≥0 ↦ optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω *
        (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W s ω) :=
      hφc.mul (continuous_const.sub (continuous_ouStockPrice μ S₀ hWc))
    have h1 : IntegrableOn (fun s ↦ |optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω *
        (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W s ω)|) (Ioc 0 T) nnvolume :=
      integrableOn_Ioc_of_continuous hcont.abs T
    have hcst := integrableOn_const (μ := nnvolume) (s := Ioc 0 T)
      (C := 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M + 2 * M)
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    calc |∫ s in Ioc 0 T, optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω *
            (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W s ω) ∂nnvolume|
        ≤ ∫ s in Ioc 0 T, |optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω *
            (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W s ω)| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc 0 T, (2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M + 2 * M) ∂nnvolume := by
          refine setIntegral_mono_on h1 hcst measurableSet_Ioc fun s hs ↦ ?_
          rw [abs_mul, hS_diff s]
          have hd := hB_diff s hs.2
          have hsq1 : (ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W s ω) ^ 2 ≤ 4 * M := by
            have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
            rw [sq_abs] at h
            calc (ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W s ω) ^ 2
                ≤ (2 * Real.sqrt M) ^ 2 := h
              _ = 4 * M := by rw [mul_pow, Real.sq_sqrt hM_nn]; ring
          have hy : |optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω| *
              |ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W s ω| ≤
              (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2 +
                (ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W s ω) ^ 2 / 2 := by
            nlinarith [sq_nonneg (|optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω| -
              |ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W s ω| / 2),
              sq_abs (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω),
              sq_abs (ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W s ω)]
          linarith [hφ_sq s]
      _ = (T : ℝ) * (2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M + 2 * M) := by
          rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
            smul_eq_mul]
  have hST : ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W 0 ω = ouCenteredPrice μ S₀ W T ω := by
    rw [ouStockPrice_zero, ouCenteredPrice_apply]
  have hΦ₀_term : |Φ₀ * (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W 0 ω)| ≤
      |Φ₀| ^ 2 / 2 + M / 2 := by
    rw [hST, abs_mul]
    have hsq : (ouCenteredPrice μ S₀ W T ω) ^ 2 ≤ M := sq_le_pathSupSq le_rfl hBc
    nlinarith [sq_nonneg (|Φ₀| - |ouCenteredPrice μ S₀ W T ω|),
      sq_abs (ouCenteredPrice μ S₀ W T ω)]
  have hint_pos : 0 ≤ ∫ s in Ioc 0 T, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2 ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rw [portfolioWealth_apply]
  have htri1 := abs_sub
    (Φ₀ * (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W 0 ω) +
      ∫ t in Ioc 0 T, optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω *
        (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W t ω) ∂nnvolume)
    ((1 / (2 * δ)) * ∫ t in Ioc 0 T, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω) ^ 2 ∂nnvolume)
  have htri2 := abs_add_le
    (Φ₀ * (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W 0 ω))
    (∫ t in Ioc 0 T, optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω *
      (ouStockPrice μ S₀ W T ω - ouStockPrice μ S₀ W t ω) ∂nnvolume)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * δ)),
    abs_of_nonneg hint_pos] at htri1
  have hdiv : (1 / (2 * δ)) *
      (∫ s in Ioc 0 T, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T s ω) ^ 2 ∂nnvolume) ≤
      (1 / (2 * δ)) * ((T : ℝ) * (2 * K₁ ^ 2 + 2 * K₂ ^ 2 * M)) :=
    mul_le_mul_of_nonneg_left hint_φsq (by positivity)
  dsimp only [A₁, A₂]
  linarith

/-- Pathwise quadratic supremum bound on `ouLogDensityPathwise μ S₀ B T`. -/
theorem exists_quad_bound_ouLogDensityPathwise (μ S₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ {ω : Ω}, (Continuous fun s : ℝ≥0 ↦ B s ω) →
      |ouLogDensityPathwise μ S₀ B T ω| ≤ B₁ + B₂ * pathSupSq B T ω := by
  let B₁ : ℝ := (T : ℝ) / 2 + (μ - S₀) ^ 2 / 2 + (T : ℝ) * (μ - S₀) ^ 2
  let B₂ : ℝ := 1 + (T : ℝ)
  refine ⟨B₁, B₂, by positivity, by positivity, fun {ω} hBc ↦ ?_⟩
  let M : ℝ := pathSupSq B T ω
  have hM_nn : 0 ≤ M := pathSupSq_nonneg T hBc
  have hBT_sq : (B T ω) ^ 2 ≤ M := sq_le_pathSupSq le_rfl hBc
  have hlin : |((μ - S₀) * B T ω)| ≤ (μ - S₀) ^ 2 / 2 + M / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|μ - S₀| - |B T ω|), sq_abs (μ - S₀), sq_abs (B T ω)]
  have hint_nonneg : 0 ≤ ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hint_le : (∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume) ≤
      (T : ℝ) * (2 * (μ - S₀) ^ 2 + 2 * M) := by
    have h1 : IntegrableOn (fun t ↦ (μ - S₀ - B t ω) ^ 2) (Ioc 0 T) nnvolume :=
      integrableOn_Ioc_of_continuous ((continuous_const.sub hBc).pow 2) T
    have hcst := integrableOn_const (μ := nnvolume) (s := Ioc 0 T)
      (C := 2 * (μ - S₀) ^ 2 + 2 * M) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    calc ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 T, (2 * (μ - S₀) ^ 2 + 2 * M) ∂nnvolume := by
          refine setIntegral_mono_on h1 hcst measurableSet_Ioc fun t ht ↦ ?_
          have hBt : (B t ω) ^ 2 ≤ M := sq_le_pathSupSq ht.2 hBc
          nlinarith [sq_nonneg (μ - S₀ + B t ω)]
      _ = (T : ℝ) * (2 * (μ - S₀) ^ 2 + 2 * M) := by
          rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
            smul_eq_mul]
  rw [ouLogDensityPathwise_apply]
  have h1 := abs_sub ((T : ℝ) / 2 + (μ - S₀) * B T ω - (B T ω) ^ 2 / 2)
    ((1 / 2 : ℝ) * ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume)
  have h2 := abs_sub ((T : ℝ) / 2 + (μ - S₀) * B T ω) ((B T ω) ^ 2 / 2)
  have h3 := abs_add_le ((T : ℝ) / 2) ((μ - S₀) * B T ω)
  rw [abs_of_nonneg (div_nonneg T.coe_nonneg zero_le_two)] at h3
  rw [abs_of_nonneg (div_nonneg (sq_nonneg (B T ω)) zero_le_two)] at h2
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hint_nonneg)] at h1
  dsimp only [B₁, B₂]
  linarith

/-- Pathwise Grönwall bound relating `pathSupSq (ouCenteredPrice μ S₀ W) T` to
`pathSupSq (optimalDualBrownian δ Φ₀ μ S₀ W T) T` (`0 < δ`). -/
theorem exists_gronwall_bound_pathSupSq_optimalDual {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧ ∀ {ω : Ω}, (Continuous fun s : ℝ≥0 ↦ W s ω) →
      pathSupSq (ouCenteredPrice μ S₀ W) T ω ≤
        G₁ + G₂ * pathSupSq (optimalDualBrownian δ Φ₀ μ S₀ W T) T ω := by
  obtain ⟨M₁₁, hM₁₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    (continuous_riccatiP11_cut hδ T).continuousOn
  obtain ⟨M₁₂, hM₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    (continuous_riccatiP12_cut hδ T).continuousOn
  obtain ⟨M₂₂, hM₂₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    (continuous_riccatiP22_cut hδ T).continuousOn
  let K₁₁ : ℝ := max M₁₁ 0
  let K₁₂ : ℝ := max M₁₂ 0
  let K₂₂ : ℝ := max M₂₂ 0
  let E : ℝ := Real.exp (δ * K₂₂ * (T : ℝ))
  let CΦ₀ : ℝ := E * (|Φ₀| + E * δ * K₁₂ * (T : ℝ) * |μ - S₀|)
  let CΦ₁ : ℝ := E ^ 2 * δ * K₁₂
  let C₀ : ℝ := (K₁₁ + 1) * |μ - S₀| + (K₁₂ + 1) * CΦ₀
  let K : ℝ := K₁₁ + 1 + (K₁₂ + 1) * CΦ₁ * (T : ℝ)
  have hK₁₁ : 0 ≤ K₁₁ := le_max_right _ _
  have hK₁₂ : 0 ≤ K₁₂ := le_max_right _ _
  have hK₂₂ : 0 ≤ K₂₂ := le_max_right _ _
  have hE_pos : 0 < E := Real.exp_pos _
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let G₁ : ℝ := 2 * (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀)) ^ 2
  let G₂ : ℝ := 8 * (Real.exp (K * (T : ℝ))) ^ 2
  refine ⟨G₁, G₂, by positivity, by positivity, fun {ω} hWc ↦ ?_⟩
  have hBc := continuous_ouCenteredPrice μ S₀ hWc
  let WQ := optimalDualBrownian δ Φ₀ μ S₀ W T
  let B := ouCenteredPrice μ S₀ W
  have hp11_le (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (T : ℝ)) :
      |riccatiP11 δ (max 0 ((T : ℝ) - u))| ≤ K₁₁ :=
    (hM₁₁ u hu).trans (le_max_left _ _)
  have hp12_le (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (T : ℝ)) :
      |riccatiP12 δ (max 0 ((T : ℝ) - u))| ≤ K₁₂ :=
    (hM₁₂ u hu).trans (le_max_left _ _)
  have hp22_le (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (T : ℝ)) :
      |riccatiP22 δ (max 0 ((T : ℝ) - u))| ≤ K₂₂ :=
    (hM₂₂ u hu).trans (le_max_left _ _)
  have hexp22_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      Real.exp (∫ u in a..b, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))) ≤ E := by
    refine Real.exp_le_exp.mpr ?_
    have hcont : Continuous fun u : ℝ ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
      continuous_const.mul (continuous_riccatiP22_cut hδ T)
    calc ∫ u in a..b, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))
        ≤ |∫ u in a..b, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))| := le_abs_self _
      _ ≤ ∫ u in a..b, |δ * riccatiP22 δ (max 0 ((T : ℝ) - u))| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in a..b, (δ * K₂₂) := by
          refine intervalIntegral.integral_mono_on hab (hcont.abs.intervalIntegrable a b)
            intervalIntegrable_const fun u hu ↦ ?_
          rw [abs_mul, abs_of_pos hδ]
          exact mul_le_mul_of_nonneg_left (hp22_le u ⟨ha.trans hu.1, hu.2.trans hb⟩) hδ.le
      _ = (b - a) * (δ * K₂₂) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (T : ℝ) * (δ * K₂₂) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ * K₂₂ * (T : ℝ) := by ring
  have hΦ_bound {s : ℝ≥0} (hs : s ≤ T) :
      |optimalSharePosition δ Φ₀ μ S₀ W T s ω| ≤
        CΦ₀ + CΦ₁ * ∫ u in (0 : ℝ)..(s : ℝ), |B u.toNNReal ω| := by
    let r : ℝ := (s : ℝ)
    have hr0 : 0 ≤ r := s.coe_nonneg
    have hrT : r ≤ T := NNReal.coe_le_coe.mpr hs
    have hmin : ((min s T : ℝ≥0) : ℝ) = r := by rw [min_eq_left hs]
    have hI0 : Real.exp (∫ u in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - u)) ≤ E := by
      have hcongr : (∫ u in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - u)) =
          ∫ u in (0 : ℝ)..r, δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hr0] at hu
          rw [max_eq_right (sub_nonneg.mpr (hu.2.trans hrT))]
      rw [hcongr]
      exact hexp22_le 0 r le_rfl hr0 hrT
    let g : ℝ → ℝ := fun u ↦
      Real.exp (-∫ v in (0 : ℝ)..u, δ * riccatiP22 δ ((T : ℝ) - v)) *
        (δ * riccatiP12 δ ((T : ℝ) - u) * (μ - ouStockPrice μ S₀ W u.toNNReal ω))
    let g₁ : ℝ → ℝ := fun u ↦
      Real.exp (-∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v))) *
        (δ * riccatiP12 δ (max 0 ((T : ℝ) - u)) * ((μ - S₀) - B u.toNNReal ω))
    have hg_eq : ∀ u ∈ uIcc 0 r, g u = g₁ u := fun u hu ↦ by
      rw [Set.uIcc_of_le hr0] at hu
      have huT : max 0 ((T : ℝ) - u) = (T : ℝ) - u :=
        max_eq_right (sub_nonneg.mpr (hu.2.trans hrT))
      have hv_eq : (∫ v in (0 : ℝ)..u, δ * riccatiP22 δ ((T : ℝ) - v)) =
          ∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v)) :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [Set.uIcc_of_le hu.1] at hv
          rw [max_eq_right (sub_nonneg.mpr (hv.2.trans (hu.2.trans hrT)))]
      have hY : μ - ouStockPrice μ S₀ W u.toNNReal ω = (μ - S₀) - B u.toNNReal ω := by
        simp only [B, ouCenteredPrice_apply]; ring
      dsimp only [g, g₁]
      rw [hv_eq, huT, hY]
    have hg₁_cont : Continuous g₁ := by
      have hp22 : Continuous fun u : ℝ ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
        continuous_const.mul (continuous_riccatiP22_cut hδ T)
      have hp12 : Continuous fun u : ℝ ↦ δ * riccatiP12 δ (max 0 ((T : ℝ) - u)) :=
        continuous_const.mul (continuous_riccatiP12_cut hδ T)
      have hprim : Continuous fun u : ℝ ↦
          ∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v)) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (intervalIntegral.integral_hasStrictDerivAt_right (hp22.intervalIntegrable 0 u)
            (hp22.stronglyMeasurableAtFilter volume (𝓝 u))
            hp22.continuousAt).hasDerivAt.continuousAt
      exact (Real.continuous_exp.comp hprim.neg).mul
        (hp12.mul (continuous_const.sub (hBc.comp continuous_real_toNNReal)))
    have hg_bound : |∫ u in (0 : ℝ)..r, g u| ≤
        E * δ * K₁₂ * (T : ℝ) * |μ - S₀| + E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω| := by
      rw [intervalIntegral.integral_congr hg_eq]
      calc |∫ u in (0 : ℝ)..r, g₁ u|
          ≤ ∫ u in (0 : ℝ)..r, |g₁ u| := intervalIntegral.abs_integral_le_integral_abs hr0
        _ ≤ ∫ u in (0 : ℝ)..r, (E * δ * K₁₂ * (|μ - S₀| + |B u.toNNReal ω|)) := by
            refine intervalIntegral.integral_mono_on hr0 (hg₁_cont.abs.intervalIntegrable 0 r)
              ((continuous_const.mul (continuous_const.add
                ((hBc.comp continuous_real_toNNReal).abs))).intervalIntegrable 0 r)
              fun u hu ↦ ?_
            have huT : u ≤ T := hu.2.trans hrT
            have hexp_neg : Real.exp
                (-∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v))) ≤ E := by
              have hexp_rev : Real.exp
                  (∫ v in u..0, δ * riccatiP22 δ (max 0 ((T : ℝ) - v))) ≤ E := by
                have hcont : Continuous fun v : ℝ ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - v)) :=
                  continuous_const.mul (continuous_riccatiP22_cut hδ T)
                refine Real.exp_le_exp.mpr ?_
                calc ∫ v in u..0, δ * riccatiP22 δ (max 0 ((T : ℝ) - v))
                    ≤ |∫ v in u..0, δ * riccatiP22 δ (max 0 ((T : ℝ) - v))| := le_abs_self _
                  _ = |∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v))| := by
                      rw [intervalIntegral.integral_symm, abs_neg]
                  _ ≤ ∫ v in (0 : ℝ)..u, |δ * riccatiP22 δ (max 0 ((T : ℝ) - v))| :=
                      intervalIntegral.abs_integral_le_integral_abs hu.1
                  _ ≤ ∫ _ in (0 : ℝ)..u, (δ * K₂₂) := by
                      refine intervalIntegral.integral_mono_on hu.1
                        (hcont.abs.intervalIntegrable 0 u) intervalIntegrable_const fun v hv ↦ ?_
                      rw [abs_mul, abs_of_pos hδ]
                      exact mul_le_mul_of_nonneg_left
                        (hp22_le v ⟨hv.1, hv.2.trans huT⟩) hδ.le
                  _ = u * (δ * K₂₂) := by
                      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                  _ ≤ (T : ℝ) * (δ * K₂₂) :=
                      mul_le_mul_of_nonneg_right huT (mul_nonneg hδ.le hK₂₂)
                  _ = δ * K₂₂ * (T : ℝ) := by ring
              rw [intervalIntegral.integral_symm 0 u] at hexp_rev
              exact hexp_rev
            have hp12u : |δ * riccatiP12 δ (max 0 ((T : ℝ) - u))| ≤ δ * K₁₂ := by
              rw [abs_mul, abs_of_pos hδ]
              exact mul_le_mul_of_nonneg_left (hp12_le u ⟨hu.1, huT⟩) hδ.le
            have hY : |(μ - S₀) - B u.toNNReal ω| ≤ |μ - S₀| + |B u.toNNReal ω| := abs_sub _ _
            dsimp only [g₁]
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 := mul_le_mul hexp_neg hp12u (abs_nonneg _) hE_pos.le
            have h2 := mul_le_mul h1 hY (abs_nonneg _) (mul_nonneg hE_pos.le (by positivity))
            simpa only [mul_assoc] using h2
        _ = E * δ * K₁₂ * r * |μ - S₀| +
              E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω| := by
            have heq : (fun u : ℝ ↦ E * δ * K₁₂ * (|μ - S₀| + |B u.toNNReal ω|)) =
                fun u ↦ E * δ * K₁₂ * |μ - S₀| + E * δ * K₁₂ * |B u.toNNReal ω| := by
              ext u; ring
            rw [heq]
            have hint2 : IntervalIntegrable
                (fun u ↦ E * δ * K₁₂ * |B u.toNNReal ω|) volume 0 r :=
              (continuous_const.mul (hBc.comp continuous_real_toNNReal).abs).intervalIntegrable
                0 r
            have hadd : (∫ u in (0 : ℝ)..r,
                  E * δ * K₁₂ * |μ - S₀| + E * δ * K₁₂ * |B u.toNNReal ω|) =
                (∫ _ in (0 : ℝ)..r, E * δ * K₁₂ * |μ - S₀|) +
                  ∫ u in (0 : ℝ)..r, E * δ * K₁₂ * |B u.toNNReal ω| :=
              intervalIntegral.integral_add intervalIntegrable_const hint2
            rw [hadd, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
              intervalIntegral.integral_const_mul]
            ring
        _ ≤ E * δ * K₁₂ * (T : ℝ) * |μ - S₀| +
              E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω| := by gcongr
    rw [optimalSharePosition_apply, hmin, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h_inner : |Φ₀ + ∫ u in (0 : ℝ)..r, g u| ≤
        |Φ₀| + (E * δ * K₁₂ * (T : ℝ) * |μ - S₀| +
          E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl hg_bound)
    calc Real.exp (∫ u in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - u)) *
            |Φ₀ + ∫ u in (0 : ℝ)..r, g u|
        ≤ E * (|Φ₀| + (E * δ * K₁₂ * (T : ℝ) * |μ - S₀| +
            E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω|)) :=
          mul_le_mul hI0 h_inner (abs_nonneg _) hE_pos.le
      _ = CΦ₀ + CΦ₁ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω| := by
          dsimp only [CΦ₀, CΦ₁]; ring
  have hWQ_diff (t : ℝ≥0) (ht : t ≤ T) :
      B t ω = (WQ t ω - WQ 0 ω) +
        ∫ s in Ioc 0 t, (dualDensityDrift δ Φ₀ μ S₀ W T s ω + (μ - S₀) - B s ω) ∂nnvolume := by
    have hBeq := ouCenteredPrice_eq_integral μ S₀ hWc t
    have hW_eq : W t ω - W 0 ω = (WQ t ω - WQ 0 ω) +
        ∫ s in Ioc 0 t, dualDensityDrift δ Φ₀ μ S₀ W T s ω ∂nnvolume := by
      dsimp only [WQ]
      rw [optimalDualBrownian_apply, girsanovDrift_apply, optimalDualBrownian_apply,
        girsanovDrift_zero, min_eq_left ht]
      ring
    have h1 : IntegrableOn (fun s ↦ dualDensityDrift δ Φ₀ μ S₀ W T s ω) (Ioc 0 t) nnvolume := by
      have hcont : Continuous fun s : ℝ≥0 ↦
          riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * (μ - ouStockPrice μ S₀ W s ω) +
            (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) *
              optimalSharePosition δ Φ₀ μ S₀ W T s ω :=
        (((continuous_riccatiP11_cut hδ T).comp NNReal.continuous_coe).mul
          (continuous_const.sub (continuous_ouStockPrice μ S₀ hWc))).add
          ((((continuous_riccatiP12_cut hδ T).comp NNReal.continuous_coe).sub continuous_const).mul
            (continuous_optimalSharePosition hδ Φ₀ μ S₀ hWc))
      refine (integrableOn_Ioc_of_continuous hcont t).congr_fun ?_ measurableSet_Ioc
      intro s hs
      have hsT : s ≤ T := hs.2.trans ht
      have hmax : max 0 ((T : ℝ) - (s : ℝ)) = (T : ℝ) - (s : ℝ) :=
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT))
      dsimp only
      rw [dualDensityDrift_apply, ite_eq_left hsT, hmax]
    have h2 : IntegrableOn (fun s ↦ (μ - S₀) - B s ω) (Ioc 0 t) nnvolume :=
      integrableOn_Ioc_of_continuous (continuous_const.sub hBc) t
    have hsub1 : (fun s ↦ dualDensityDrift δ Φ₀ μ S₀ W T s ω + (μ - S₀) - B s ω) =
        fun s ↦ dualDensityDrift δ Φ₀ μ S₀ W T s ω + ((μ - S₀) - B s ω) := by ext s; ring
    rw [hsub1, integral_add h1 h2]
    change B t ω = _
    linarith
  have hWQc : Continuous fun s : ℝ≥0 ↦ WQ s ω :=
    continuous_optimalDualBrownian hδ Φ₀ μ S₀ T hWc
  let MW : ℝ := Real.sqrt (pathSupSq WQ T ω)
  have hMW_nn : 0 ≤ MW := Real.sqrt_nonneg _
  have hMW_sq : MW ^ 2 = pathSupSq WQ T ω := Real.sq_sqrt (pathSupSq_nonneg T hWQc)
  let A : ℝ := 2 * MW + (T : ℝ) * C₀
  have hA_nn : 0 ≤ A := by positivity
  let I : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, |B u.toNNReal ω|
  have hB_abs_cont : Continuous fun u : ℝ ↦ |B u.toNNReal ω| :=
    (hBc.comp continuous_real_toNNReal).abs
  have hI_deriv (x : ℝ) : HasDerivAt I (|B x.toNNReal ω|) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hB_abs_cont.intervalIntegrable 0 x)
      (hB_abs_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hB_abs_cont.continuousAt).hasDerivAt
  have hI_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I x :=
    intervalIntegral.integral_nonneg hx fun _ _ ↦ abs_nonneg _
  have hI_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : I a ≤ I b := by
    have heq : I b = I a + ∫ u in a..b, |B u.toNNReal ω| :=
      (intervalIntegral.integral_add_adjacent_intervals (hB_abs_cont.intervalIntegrable 0 a)
        (hB_abs_cont.intervalIntegrable a b)).symm
    rw [heq]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hab
      (f := fun u : ℝ ↦ |B u.toNNReal ω|) (fun _ _ ↦ abs_nonneg _)]
  have hB_le_gron (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (T : ℝ)) : |B x.toNNReal ω| ≤ A + K * I x := by
    let t := x.toNNReal
    have ht_eq : (t : ℝ) = x := Real.coe_toNNReal x hx.1
    have htT : t ≤ T := by rw [← NNReal.coe_le_coe, ht_eq]; exact hx.2
    have hWQ_diff_bd : |WQ t ω - WQ 0 ω| ≤ 2 * MW := by
      have h1 : |WQ t ω| ≤ MW := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq htT hWQc)
      have h0 : |WQ 0 ω| ≤ MW := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq bot_le hWQc)
      exact (abs_sub _ _).trans (by linarith)
    have hintegrand (s : ℝ) (hs : s ∈ uIcc 0 x) :
        |dualDensityDrift δ Φ₀ μ S₀ W T s.toNNReal ω + (μ - S₀) - B s.toNNReal ω| ≤
          C₀ + (K₁₁ + 1) * |B s.toNNReal ω| + (K₁₂ + 1) * CΦ₁ * I x := by
      rw [Set.uIcc_of_le hx.1] at hs
      have hsT_nn : s.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2.trans hx.2
      have hΦs := hΦ_bound hsT_nn
      have hmax : max 0 ((T : ℝ) - ((s.toNNReal : ℝ≥0) : ℝ)) =
          (T : ℝ) - ((s.toNNReal : ℝ≥0) : ℝ) :=
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT_nn))
      have hs_mem : ((s.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) :=
        ⟨s.toNNReal.coe_nonneg, NNReal.coe_le_coe.mpr hsT_nn⟩
      have hp11s : |riccatiP11 δ ((T : ℝ) - (s.toNNReal : ℝ))| ≤ K₁₁ := by
        rw [← hmax]; exact hp11_le _ hs_mem
      have hp12s : |riccatiP12 δ ((T : ℝ) - (s.toNNReal : ℝ)) - 1| ≤ K₁₂ + 1 := by
        have h12 : |riccatiP12 δ ((T : ℝ) - (s.toNNReal : ℝ))| ≤ K₁₂ := by
          rw [← hmax]; exact hp12_le _ hs_mem
        calc |riccatiP12 δ ((T : ℝ) - (s.toNNReal : ℝ)) - 1|
            ≤ |riccatiP12 δ ((T : ℝ) - (s.toNNReal : ℝ))| + |(1 : ℝ)| := abs_sub _ _
          _ ≤ K₁₂ + 1 := by rw [abs_one]; linarith
      have hYs : |μ - ouStockPrice μ S₀ W s.toNNReal ω| ≤ |μ - S₀| + |B s.toNNReal ω| := by
        rw [show μ - ouStockPrice μ S₀ W s.toNNReal ω = (μ - S₀) - B s.toNNReal ω by
          simp only [B, ouCenteredPrice_apply]; ring]
        exact abs_sub _ _
      have hGhs : |dualDensityDrift δ Φ₀ μ S₀ W T s.toNNReal ω| ≤
          K₁₁ * (|μ - S₀| + |B s.toNNReal ω|) +
            (K₁₂ + 1) * (CΦ₀ + CΦ₁ * I s) := by
        rw [dualDensityDrift_apply, ite_eq_left hsT_nn]
        have h1 := abs_add_le
          (riccatiP11 δ ((T : ℝ) - (s.toNNReal : ℝ)) * (μ - ouStockPrice μ S₀ W s.toNNReal ω))
          ((riccatiP12 δ ((T : ℝ) - (s.toNNReal : ℝ)) - 1) *
            optimalSharePosition δ Φ₀ μ S₀ W T s.toNNReal ω)
        rw [abs_mul, abs_mul] at h1
        refine h1.trans (add_le_add
          (mul_le_mul hp11s hYs (abs_nonneg _) hK₁₁)
          (mul_le_mul hp12s ?_ (abs_nonneg _) (by positivity)))
        simpa only [I, Real.coe_toNNReal s hs.1] using hΦs
      rw [mul_add, mul_add] at hGhs
      rw [show (K₁₂ + 1) * (CΦ₁ * I s) = (K₁₂ + 1) * CΦ₁ * I s by ring] at hGhs
      have hIs_le : I s ≤ I x := hI_mono hs.1 hs.2
      have htri := abs_add_le
        (dualDensityDrift δ Φ₀ μ S₀ W T s.toNNReal ω) ((μ - S₀) - B s.toNNReal ω)
      rw [← add_sub_assoc] at htri
      have htri2 := abs_sub (μ - S₀) (B s.toNNReal ω)
      have hmul_le : (K₁₂ + 1) * CΦ₁ * I s ≤ (K₁₂ + 1) * CΦ₁ * I x :=
        mul_le_mul_of_nonneg_left hIs_le (by positivity)
      dsimp only [C₀]
      linarith
    let dr_cont : ℝ → ℝ := fun u ↦
      (riccatiP11 δ (max 0 ((T : ℝ) - u)) * (μ - ouStockPrice μ S₀ W u.toNNReal ω) +
        (riccatiP12 δ (max 0 ((T : ℝ) - u)) - 1) *
          optimalSharePosition δ Φ₀ μ S₀ W T u.toNNReal ω) +
        (μ - S₀) - B u.toNNReal ω
    have hdr_cont : Continuous dr_cont :=
      ((((continuous_riccatiP11_cut hδ T).mul (continuous_const.sub
          ((continuous_ouStockPrice μ S₀ hWc).comp continuous_real_toNNReal))).add
        (((continuous_riccatiP12_cut hδ T).sub continuous_const).mul
          ((continuous_optimalSharePosition hδ Φ₀ μ S₀ hWc).comp
            continuous_real_toNNReal))).add continuous_const).sub
        (hBc.comp continuous_real_toNNReal)
    have hdr_eq : ∀ s ∈ uIcc 0 x,
        dualDensityDrift δ Φ₀ μ S₀ W T s.toNNReal ω + (μ - S₀) - B s.toNNReal ω = dr_cont s := by
      intro s hs
      rw [Set.uIcc_of_le hx.1] at hs
      have hsT : s.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2.trans hx.2
      have hmax : max 0 ((T : ℝ) - s) = (T : ℝ) - (s.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal s hs.1, max_eq_right (sub_nonneg.mpr (hs.2.trans hx.2))]
      dsimp only [dr_cont]
      rw [dualDensityDrift_apply, ite_eq_left hsT, hmax]
    have hint_B_eq : (∫ s in Ioc 0 t,
          (dualDensityDrift δ Φ₀ μ S₀ W T s ω + (μ - S₀) - B s ω) ∂nnvolume) =
        ∫ s in (0 : ℝ)..x, dr_cont s := by
      have hcongr_nn : (∫ s in Ioc 0 t,
            (dualDensityDrift δ Φ₀ μ S₀ W T s ω + (μ - S₀) - B s ω) ∂nnvolume) =
          ∫ s in Ioc 0 t, dr_cont (s : ℝ) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          have h := hdr_eq (s : ℝ) (by
            rw [Set.uIcc_of_le hx.1]
            exact ⟨s.coe_nonneg, (NNReal.coe_le_coe.mpr hs.2).trans ht_eq.le⟩)
          simpa only [Real.toNNReal_coe] using h
      rw [hcongr_nn, setIntegral_Ioc_nnvolume_eq_intervalIntegral_real, ht_eq]
    have hint_dr_abs : |∫ s in (0 : ℝ)..x, dr_cont s| ≤ (T : ℝ) * C₀ + K * I x := by
      let c_hi : ℝ := C₀ + (K₁₂ + 1) * CΦ₁ * I x
      have hint2 : IntervalIntegrable (fun s ↦ (K₁₁ + 1) * |B s.toNNReal ω|) volume 0 x :=
        (continuous_const.mul hB_abs_cont).intervalIntegrable 0 x
      calc |∫ s in (0 : ℝ)..x, dr_cont s|
          ≤ ∫ s in (0 : ℝ)..x, |dr_cont s| := intervalIntegral.abs_integral_le_integral_abs hx.1
        _ ≤ ∫ s in (0 : ℝ)..x, (c_hi + (K₁₁ + 1) * |B s.toNNReal ω|) := by
            refine intervalIntegral.integral_mono_on hx.1 (hdr_cont.abs.intervalIntegrable 0 x)
              (intervalIntegrable_const.add hint2) fun s hs ↦ ?_
            have hs' : s ∈ uIcc 0 x := uIcc_of_le hx.1 ▸ hs
            rw [← hdr_eq s hs']
            simpa only [c_hi] using (hintegrand s hs').trans_eq (by ring)
        _ = x * c_hi + (K₁₁ + 1) * I x := by
            have hadd : (∫ s in (0 : ℝ)..x, c_hi + (K₁₁ + 1) * |B s.toNNReal ω|) =
                (∫ _ in (0 : ℝ)..x, c_hi) + ∫ s in (0 : ℝ)..x, (K₁₁ + 1) * |B s.toNNReal ω| :=
              intervalIntegral.integral_add intervalIntegrable_const hint2
            rw [hadd, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
              intervalIntegral.integral_const_mul]
        _ = x * C₀ + ((K₁₁ + 1) + x * (K₁₂ + 1) * CΦ₁) * I x := by dsimp only [c_hi]; ring
        _ ≤ (T : ℝ) * C₀ + K * I x := by
            have hIx := hI_nn hx.1
            have h1 : x * C₀ ≤ (T : ℝ) * C₀ :=
              mul_le_mul_of_nonneg_right hx.2 (by dsimp [C₀]; positivity)
            have hnonneg : 0 ≤ (K₁₂ + 1) * CΦ₁ := by dsimp [CΦ₁]; positivity
            have hmul := mul_le_mul_of_nonneg_left hx.2 hnonneg
            have h2 : (K₁₁ + 1) + x * (K₁₂ + 1) * CΦ₁ ≤ K := by dsimp only [K]; linarith
            exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 hIx)
    have hBt_eq := hWQ_diff t htT
    rw [hint_B_eq] at hBt_eq
    have hBt_abs : |B x.toNNReal ω| ≤ |WQ t ω - WQ 0 ω| + |∫ s in (0 : ℝ)..x, dr_cont s| := by
      dsimp only [t] at hBt_eq
      rw [hBt_eq]
      exact abs_add_le _ _
    dsimp only [A]
    linarith
  have hI_cont : ContinuousOn I (Icc (0 : ℝ) (T : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hI_deriv x).continuousAt).continuousOn
  have hI_within : ∀ x ∈ Ico (0 : ℝ) (T : ℝ),
      HasDerivWithinAt I (|B x.toNNReal ω|) (Ici x) x := fun x _ ↦
    (hI_deriv x).hasDerivWithinAt
  have hI_zero : ‖I 0‖ ≤ 0 := by simp [I]
  have hI_gron : ∀ x ∈ Icc (0 : ℝ) (T : ℝ), ‖I x‖ ≤ gronwallBound 0 K A (x - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le hI_cont hI_within hI_zero fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg (hI_nn hx.1)]
      exact (hB_le_gron x ⟨hx.1, hx.2.le⟩).trans_eq (add_comm _ _)
  have hB_sq {t : ℝ≥0} (ht : t ∈ Icc 0 T) : (B t ω) ^ 2 ≤ G₁ + G₂ * pathSupSq WQ T ω := by
    let x : ℝ := (t : ℝ)
    have hx : x ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
    have hIx_le : I x ≤ (A / K) * (Real.exp (K * (T : ℝ)) - 1) := by
      have hg := hI_gron x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hI_nn hx.1), sub_zero,
        gronwallBound_of_K_ne_0 hK_pos.ne'] at hg
      dsimp only at hg
      rw [zero_mul, zero_add] at hg
      refine hg.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hA_nn hK_pos.le))
      exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hK_pos.le)) 1
    have hBt_abs : |B t ω| ≤ A * Real.exp (K * (T : ℝ)) := by
      have h1 := hB_le_gron x hx
      rw [show x.toNNReal = t from Real.toNNReal_coe] at h1
      have h2 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIx_le hK_pos.le))
      refine h2.trans_eq ?_
      field_simp [hK_pos.ne']
      ring
    have hBt_split : |B t ω| ≤
        Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀) + 2 * Real.exp (K * (T : ℝ)) * MW := by
      refine hBt_abs.trans_eq ?_; dsimp only [A]; ring
    have hsq : (B t ω) ^ 2 ≤
        (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀) + 2 * Real.exp (K * (T : ℝ)) * MW) ^ 2 := by
      rw [← sq_abs (B t ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hBt_split 2
    have h2ab :
        (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀) + 2 * Real.exp (K * (T : ℝ)) * MW) ^ 2 ≤
          2 * (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀)) ^ 2 +
            2 * (2 * Real.exp (K * (T : ℝ)) * MW) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀) -
        2 * Real.exp (K * (T : ℝ)) * MW)]
    refine (hsq.trans h2ab).trans_eq ?_
    dsimp only [G₁, G₂]
    rw [← hMW_sq]
    ring
  rw [pathSupSq_apply]
  exact csSup_le ⟨(B 0 ω) ^ 2, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hB_sq ht

/-- `pathSupSq Y T` is `Q`-almost-everywhere measurable whenever `Y t` is `AEMeasurable` for all
`t` and `Y` has `Q`-almost-surely continuous sample paths. -/
theorem aemeasurable_pathSupSq {Y : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hY_meas : ∀ t, AEMeasurable (Y t) Q) (T : ℝ≥0)
    (hYc : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ Y t ω) :
    AEMeasurable (pathSupSq Y T) Q := by
  have hrc : ∀ᵐ ω ∂Q, ∀ t < T, ContinuousWithinAt (fun u ↦ (Y u ω) ^ 2) (Ioi t) t :=
    hYc.mono fun ω hω t _ ↦ (hω.pow 2).continuousWithinAt
  have hae_enn := MeasureTheory.aemeasurable_iSup_le_ofReal
    (X := fun t ω ↦ (Y t ω) ^ 2) (fun t ↦ (hY_meas t).pow_const 2) (T := T) hrc
  refine hae_enn.ennreal_toReal.congr ?_
  filter_upwards [hYc] with ω hω
  obtain ⟨t_max, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T)) ((hω.pow 2).continuousOn)
  have hsup_eq : pathSupSq Y T ω = (Y t_max ω) ^ 2 := by
    rw [pathSupSq_apply]
    refine le_antisymm (csSup_le ⟨(Y 0 ω) ^ 2, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ ?_)
      (le_csSup (isCompact_Icc.image (hω.pow 2)).bddAbove ⟨t_max, ht_mem, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩; exact ht_max ht
  have hiSup_eq : (⨆ t ≤ T, ENNReal.ofReal ((Y t ω) ^ 2)) =
      ENNReal.ofReal ((Y t_max ω) ^ 2) := by
    refine le_antisymm
      (iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal (ht_max ⟨bot_le, ht⟩))
      (le_iSup₂_of_le t_max ht_mem.2 le_rfl)
  rw [hiSup_eq, hsup_eq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Finite positive exponential-square supremum moment of `ouCenteredPrice μ S₀ W` under the
optimal dual measure `optimalDualMeasure δ Φ₀ μ S₀ hW T` (`0 < δ`). -/
theorem exists_integrable_exp_mul_sup_sq_ouCenteredPrice_optimalDual
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧
      Integrable (fun ω ↦ Real.exp (ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω))
        (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  obtain ⟨_, hWQ_bm⟩ := isFilteredPreBrownianReal_optimalDualBrownian hW hWc hδ Φ₀ μ S₀ T
  obtain ⟨ε₁, hε₁, hint_WQ⟩ := exists_integrable_exp_mul_sup_sq_brownian hWQ_bm T
  obtain ⟨G₁, G₂, hG₁, hG₂, hgron⟩ :=
    exists_gronwall_bound_pathSupSq_optimalDual (W := W) hδ Φ₀ μ S₀ T
  let ε : ℝ := ε₁ / (G₂ + 1)
  have hε_pos : 0 < ε := div_pos hε₁ (by positivity)
  have hB_adp := stronglyAdapted_ouCenteredPrice μ S₀
    (fun t ↦ (hW.adapted t).stronglyMeasurable) hWc
  have haesm : AEStronglyMeasurable
      (fun ω ↦ Real.exp (ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω)) Qhat :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      (aemeasurable_pathSupSq (fun t ↦ ((hB_adp t).mono (ℱ.le t)).aemeasurable) T
        (.of_forall fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω)))).aestronglyMeasurable
  refine ⟨ε, hε_pos, (hint_WQ.const_mul (Real.exp (ε * G₁))).mono' haesm (.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul : ε * G₂ ≤ ε₁ := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hε₁, hG₂]
  have hWQ_nn : 0 ≤ pathSupSq (optimalDualBrownian δ Φ₀ μ S₀ W T) T ω :=
    pathSupSq_nonneg T (continuous_optimalDualBrownian hδ Φ₀ μ S₀ T (hWc ω))
  calc ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω
      ≤ ε * (G₁ + G₂ * pathSupSq (optimalDualBrownian δ Φ₀ μ S₀ W T) T ω) :=
        mul_le_mul_of_nonneg_left (hgron (hWc ω)) hε_pos.le
    _ = ε * G₁ + (ε * G₂) * pathSupSq (optimalDualBrownian δ Φ₀ μ S₀ W T) T ω := by ring
    _ ≤ ε * G₁ + ε₁ * pathSupSq (optimalDualBrownian δ Φ₀ μ S₀ W T) T ω := by gcongr

/-- Integrability of `pathSupSq (ouCenteredPrice μ S₀ W) T` under `optimalDualMeasure` (`0 < δ`). -/
theorem integrable_pathSupSq_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    Integrable (pathSupSq (ouCenteredPrice μ S₀ W) T)
      (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  obtain ⟨ε, hε, hexp⟩ :=
    exists_integrable_exp_mul_sup_sq_ouCenteredPrice_optimalDual hW hWc hδ Φ₀ μ S₀ T
  have hB_adp := stronglyAdapted_ouCenteredPrice μ S₀
    (fun t ↦ (hW.adapted t).stronglyMeasurable) hWc
  have haesm : AEStronglyMeasurable (pathSupSq (ouCenteredPrice μ S₀ W) T) Qhat :=
    (aemeasurable_pathSupSq (fun t ↦ ((hB_adp t).mono (ℱ.le t)).aemeasurable) T
      (.of_forall fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω))).aestronglyMeasurable
  refine (hexp.const_mul ε⁻¹).mono' haesm (.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ pathSupSq (ouCenteredPrice μ S₀ W) T ω :=
    pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hlin : ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω ≤
      Real.exp (ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω) := by
    linarith [Real.add_one_le_exp (ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω)]
  calc pathSupSq (ouCenteredPrice μ S₀ W) T ω
      = ε⁻¹ * (ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω) := by
        field_simp [hε.ne']
    _ ≤ ε⁻¹ * Real.exp (ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω) :=
        mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hε.le)

/-- `L²` membership of `ouCenteredPrice μ S₀ W t` under `optimalDualMeasure` for `t ≤ T`. -/
theorem memLp_ouCenteredPrice_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T t : ℝ≥0} (ht : t ≤ T) :
    MemLp (ouCenteredPrice μ S₀ W t) 2 (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  have hsup := integrable_pathSupSq_optimalDual hW hWc hδ Φ₀ μ S₀ T
  have hB_sm : StronglyMeasurable (ouCenteredPrice μ S₀ W t) :=
    (stronglyAdapted_ouCenteredPrice μ S₀ (fun s ↦ (hW.adapted s).stronglyMeasurable) hWc t).mono
      (ℱ.le t)
  refine (memLp_two_iff_integrable_sq hB_sm.aestronglyMeasurable).mpr ?_
  refine hsup.mono' (hB_sm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_pathSupSq ht (continuous_ouCenteredPrice μ S₀ (hWc ω))

/-- `optimalDualMeasure`-integrability of optimal terminal portfolio wealth (`0 < δ`). -/
theorem integrable_portfolioWealth_optimal_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω)
      (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have : IsProbabilityMeasure (optimalDualMeasure δ Φ₀ μ S₀ hW T) :=
    isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  obtain ⟨A₁, A₂, _, _, hbnd⟩ :=
    exists_quad_bound_portfolioWealth_optimal (W := W) hδ Φ₀ μ S₀ T
  have hsup := integrable_pathSupSq_optimalDual hW hWc hδ Φ₀ μ S₀ T
  have hV_int_Q := integrable_const A₁ |>.add (hsup.const_mul A₂)
  have hZ_ae := exp_neg_portfolioWealth_optimal_ae_eq hW hWc hδ Φ₀ μ S₀ T
  have hV_aem : AEStronglyMeasurable (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
      (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) Qhat := by
    have hV_eq : (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) =ᵐ[Qhat]
        fun ω ↦ optimalCertaintyEquivalent δ Φ₀ μ S₀ T -
          Real.log (hW.stochasticExp (dualDensityDrift δ Φ₀ μ S₀ W T) T ω) := by
      filter_upwards [(optimalDualMeasure_absolutelyContinuous hW δ Φ₀ μ S₀ T) hZ_ae] with ω hω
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
  exact hV_int_Q.mono' hV_aem (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hbnd (hWc ω))

/-- $\mathcal{F}_T$-measurability of `ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T`. -/
theorem measurable_ouLogDensityPathwise (μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (T : ℝ≥0) :
    Measurable[ℱ T] (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) := by
  have hB_adp : StronglyAdapted ℱ (ouCenteredPrice μ S₀ W) :=
    stronglyAdapted_ouCenteredPrice μ S₀ (fun t ↦ (hW.adapted t).stronglyMeasurable) hWc
  have hH_loc := locallyBrownianIntegrable_ouDrift hW hWc μ S₀
  have hqv_eq : (fun ω ↦ ∫ t in Ioc 0 T,
      (μ - S₀ - ouCenteredPrice μ S₀ W t ω) ^ 2 ∂nnvolume) =
      itoQuadVar (ouDrift μ S₀ W) T := by
    ext ω; rw [itoQuadVar_apply]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [ouDrift_eq_sub_ouCenteredPrice]
  have hqv_meas : Measurable[ℱ T] (itoQuadVar (ouDrift μ S₀ W) T) :=
    ((isStronglyPredictable_itoQuadVar hH_loc.isStronglyPredictable).stronglyAdapted T).measurable
  have hBT_meas : Measurable[ℱ T] (ouCenteredPrice μ S₀ W T) := (hB_adp T).measurable
  have hfun : ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T = fun ω ↦
      (T : ℝ) / 2 + (μ - S₀) * ouCenteredPrice μ S₀ W T ω -
        (ouCenteredPrice μ S₀ W T ω) ^ 2 / 2 -
        (1 / 2 : ℝ) * itoQuadVar (ouDrift μ S₀ W) T ω := by
    ext ω; rw [ouLogDensityPathwise_apply, ← hqv_eq]
  rw [hfun]
  exact (((measurable_const.add (measurable_const.mul hBT_meas)).sub
    ((hBT_meas.pow_const 2).div_const 2)).sub (measurable_const.mul hqv_meas))

/-- `optimalDualMeasure`-integrability of the Hitsuda log-density `ouLogDensityPathwise`
(`0 < δ`). -/
theorem integrable_ouLogDensityPathwise_optimalDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    Integrable (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T)
      (optimalDualMeasure δ Φ₀ μ S₀ hW T) := by
  have : IsProbabilityMeasure (optimalDualMeasure δ Φ₀ μ S₀ hW T) :=
    isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  obtain ⟨B₁, B₂, _, _, hbnd⟩ :=
    exists_quad_bound_ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T
  have hsup := integrable_pathSupSq_optimalDual hW hWc hδ Φ₀ μ S₀ T
  have hX_sm : StronglyMeasurable (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) :=
    ((measurable_ouLogDensityPathwise μ S₀ hW hWc T).mono (ℱ.le T) le_rfl).stronglyMeasurable
  exact ((integrable_const B₁).add (hsup.const_mul B₂)).mono' hX_sm.aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hbnd (continuous_ouCenteredPrice μ S₀ (hWc ω)))

end DualMomentBounds

end Papers.arxiv_2509_25472

end
