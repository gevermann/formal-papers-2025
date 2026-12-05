module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Planar.Correlated
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale
public import TauCeti.Probability.BrownianMotion.Filtered

import Papers.arxiv_2501_02396.SpacetimeIto
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.StochasticInterval

/-!
# Two-Factor Complex Exponential Martingales for Hobson Girsanov (Section 5 Support)

This module establishes the technical stochastic-calculus lemmas underlying the two-factor Girsanov
theorem (`Papers.«arxiv-2501.02396».hobsonMeasure_girsanov_brownian`) in Section 5 of Yuri
Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure in the exponential
Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`):

1. **Driver congruence and complex martingale splitting**:
   `localItoIntegral_congr_driver_indist`, `stochasticExp_congr_driver_indist`,
   `girsanovDrift_congr_driver_indist`, `martingale_complex_of_re_im`, and
   `martingale_re_of_complex`.
2. **Two-factor complex exponential martingale**
   (`martingale_stochasticExp_mul_levyComplexExp_of_bdd`,
   `martingale_stochasticExp_mul_levyComplexExp_of_itoQuadVar_le`):
   for orthogonal filtered Brownian motions `(B, B_tilde)` and predictable integrands `(H, G)`
   with uniformly bounded quadratic variation `itoQuadVar H t ≤ M`, `itoQuadVar G t ≤ M`, the
   two-factor product
   $$\mathcal{E}(H \bullet B)_t \mathcal{E}(G \bullet \tilde{B})_t
     \exp(i\theta_1 (B_t - \int_0^t H_s\,ds) + \tfrac{1}{2}\theta_1^2 t)
     \exp(i\theta_2 (\tilde{B}_t - \int_0^t G_s\,ds) + \tfrac{1}{2}\theta_2^2 t)$$
   is a complex `(ℱ, P)`-martingale for all `θ₁, θ₂ : ℝ`.
3. **Convergence and stopping lemmas (`tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral`,
   `setIntegral_ite_le_const`, `itoQuadVar_ite_le_min_le`)**:
   Scheffé-type `L¹` set-integral convergence for complex sequences dominated by equal-integral
   nonnegative bounds.

## Main declarations

* `Papers.«arxiv-2501.02396».stochasticExp_congr_driver_indist`
* `Papers.«arxiv-2501.02396».girsanovDrift_congr_driver_indist`
* `Papers.«arxiv-2501.02396».martingale_re_of_complex`
* `Papers.«arxiv-2501.02396».martingale_stochasticExp_mul_levyComplexExp_of_itoQuadVar_le`
* `Papers.«arxiv-2501.02396».tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral`
* `Papers.«arxiv-2501.02396».setIntegral_ite_le_const`
* `Papers.«arxiv-2501.02396».itoQuadVar_ite_le_min_le`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Indistinguishability, Spacetime Itô Composition, and Complex Martingales -/

private lemma indist_of_ae_continuous_forall_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (hcX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hcY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (hae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = Y t ω) : X ≡ᵐ[P] Y := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [hcX, hcY, (ae_ball_iff hD_count).mpr fun d _ ↦ hae d] with ω hX hY hd t
  exact ((isClosed_eq hX hY).closure_subset_iff.mpr hd) (hD_dense t)

/-- Congruence of the local Brownian Itô integral under `P`-indistinguishable Brownian drivers. -/
theorem localItoIntegral_congr_driver_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W W' H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hW' : IsFilteredPreBrownianReal ℱ W' P) (hc' : ∀ᵐ ω ∂P, Continuous (W' · ω))
    (hWW' : W ≡ᵐ[P] W') (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral H ≡ᵐ[P] hW'.localItoIntegral H := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  refine indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  have h1 := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
    (hτ_loc.isStoppingTime n) (hτ_bi n)
  have h2 := itoIntegral_congr_driver_indist hW hW' hc hc' hWW' (hτ_bi n)
  have h3 := (hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc' hH
    (hτ_loc.isStoppingTime n) (hτ_bi n)).symm
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3 t ht
  have hs1 := hω1 t; rw [stoppedProcess_eq_of_le ht] at hs1
  have hs3 := hω3 t; rw [stoppedProcess_eq_of_le ht] at hs3
  rw [hs1, hω2 t, ← hs3]

/-- Congruence of the Doléans–Dade stochastic exponential under indistinguishable drivers. -/
theorem stochasticExp_congr_driver_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W W' H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hW' : IsFilteredPreBrownianReal ℱ W' P) (hc' : ∀ᵐ ω ∂P, Continuous (W' · ω))
    (hWW' : W ≡ᵐ[P] W') (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.stochasticExp H ≡ᵐ[P] hW'.stochasticExp H := by
  filter_upwards [localItoIntegral_congr_driver_indist hW hc hW' hc' hWW' hH] with ω hω t
  simp only [IsFilteredPreBrownianReal.stochasticExp_apply, hω t]

/-- Congruence of `girsanovDrift` under `P`-indistinguishable Brownian drivers. -/
theorem girsanovDrift_congr_driver_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W W' : ℝ≥0 → Ω → ℝ} (hWW' : W ≡ᵐ[P] W')
    (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    girsanovDrift W H T ≡ᵐ[P] girsanovDrift W' H T :=
  hWW'.mono fun _ hω t ↦ by simp only [girsanovDrift_apply, hω t]

private lemma isStronglyPredictable_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H K : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω * K t ω) :=
  StronglyMeasurable.mul hH hK

private lemma isStronglyPredictable_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) (n : ℕ) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω ^ n) :=
  StronglyMeasurable.pow hH n

private lemma contDiff_fderiv_dir {f : ℝ × ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1) f)
    (v : ℝ × ℝ) : ContDiff ℝ m (fun p ↦ fderiv ℝ f p v) :=
  (hf.fderiv_right (m := m) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_partial_time {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry fun t y ↦ deriv (fun r ↦ f r y) t) := by
  have heq : (Function.uncurry fun t y ↦ deriv (fun r ↦ f r y) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨t, y⟩
    have hcurve := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) y t)
    exact ((((hf.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt.comp
      t hcurve).hasDerivAt).deriv
  rw [heq]; exact contDiff_fderiv_dir (m := 1) hf (1, 0)

private lemma contDiff_partial_space {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry fun t y ↦ deriv (f t) y) := by
  have heq : (Function.uncurry fun t y ↦ deriv (f t) y) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨t, y⟩
    have hcurve := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    exact ((((hf.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt.comp
      y hcurve).hasDerivAt).deriv
  rw [heq]; exact contDiff_fderiv_dir (m := 1) hf (0, 1)

private lemma continuous_partial_space2 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry fun t y ↦ deriv (deriv (f t)) y) := by
  have h1 := contDiff_partial_space hf
  have heq : (Function.uncurry fun t y ↦ deriv (deriv (f t)) y) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fun t y ↦ deriv (f t) y) p (0, 1) := by
    ext ⟨t, y⟩
    have hcurve := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    exact ((((h1.differentiable one_ne_zero).differentiableAt (x := (t, y))).hasFDerivAt.comp
      y hcurve).hasDerivAt).deriv
  rw [heq]; exact (contDiff_fderiv_dir (m := 0) h1 (0, 1)).continuous

private lemma continuousOn_bound_Ioc {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g))
    {Y : ℝ≥0 → ℝ} (hY : Continuous Y) (T : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc 0 T, |g (s : ℝ) (Y s)| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg.comp (NNReal.continuous_coe.prodMk hY)).continuousOn (s := Icc 0 T))
  refine ⟨max B 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have hb : |(Function.uncurry g ∘ fun (x : ℝ≥0) ↦ ((x : ℝ), Y x)) s| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB s ⟨zero_le, hs.2⟩
  exact hb.trans (le_max_left _ _)

private lemma isItoProcess_spacetime_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y μ σ : ℝ≥0 → Ω → ℝ}
    (hY : IsItoProcess ℱ W P Y μ σ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    IsItoProcess ℱ W P (fun t ω ↦ f (t : ℝ) (Y t ω))
      (fun t ω ↦ deriv (fun r ↦ f r (Y t ω)) (t : ℝ) +
        deriv (f (t : ℝ)) (Y t ω) * μ t ω +
        (1 / 2) * deriv (deriv (f (t : ℝ))) (Y t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv (f (t : ℝ)) (Y t ω) * σ t ω) := by
  let hW := hY.isFilteredPreBrownian
  have hft_cont : Continuous (Function.uncurry fun t y ↦ deriv (fun r ↦ f r y) t) :=
    (contDiff_partial_time hf).continuous
  have hfy_cont : Continuous (Function.uncurry fun t y ↦ deriv (f t) y) :=
    (contDiff_partial_space hf).continuous
  have hfyy_cont : Continuous (Function.uncurry fun t y ↦ deriv (deriv (f t)) y) :=
    continuous_partial_space2 hf
  have hty_pred : IsStronglyPredictable ℱ (fun s ω ↦ ((s : ℝ), Y s ω)) :=
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) fun _ ↦ NNReal.continuous_coe).prodMk
      hY.isStronglyPredictable_X
  have hft_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (fun r ↦ f r (Y s ω)) (s : ℝ)) :=
    hft_cont.comp_stronglyMeasurable hty_pred
  have hfy_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (f (s : ℝ)) (Y s ω)) :=
    hfy_cont.comp_stronglyMeasurable hty_pred
  have hfyy_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (deriv (f (s : ℝ))) (Y s ω)) :=
    hfyy_cont.comp_stronglyMeasurable hty_pred
  have hdiff_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv (f (s : ℝ)) (Y s ω) * σ s ω) := by
    refine ⟨isStronglyPredictable_mul hfy_pred
      hY.locallyBrownianIntegrable_diff.isStronglyPredictable, ?_⟩
    filter_upwards [hY.ae_continuous_X, hY.locallyBrownianIntegrable_diff.ae_memLp] with
      ω hcY hm T
    obtain ⟨B, hB0, hB⟩ := continuousOn_bound_Ioc hfy_cont hcY T
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
    refine (hm'.const_mul B).mono
      ((((isStronglyPredictable_mul hfy_pred
        hY.locallyBrownianIntegrable_diff.isStronglyPredictable).mono
        ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
        ).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_right (hB s hs) (abs_nonneg _)
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦
      deriv (fun r ↦ f r (Y s ω)) (s : ℝ) + deriv (f (s : ℝ)) (Y s ω) * μ s ω +
      (1 / 2) * deriv (deriv (f (s : ℝ))) (Y s ω) * (σ s ω) ^ 2) (Ioc 0 T) nnvolume := by
    filter_upwards [hY.ae_continuous_X, hY.ae_integrableOn_drift,
      hY.locallyBrownianIntegrable_diff.ae_integrableOn_sq] with ω hcY hμ hσ T
    have h1 : IntegrableOn (fun s : ℝ≥0 ↦ deriv (fun r ↦ f r (Y s ω)) (s : ℝ)) (Ioc 0 T)
        nnvolume :=
      ((hft_cont.comp (NNReal.continuous_coe.prodMk hcY)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioc
    obtain ⟨B₁, _, hB₁⟩ := continuousOn_bound_Ioc hfy_cont hcY T
    have h2 : IntegrableOn (fun s : ℝ≥0 ↦ deriv (f (s : ℝ)) (Y s ω) * μ s ω) (Ioc 0 T)
        nnvolume :=
      ((hμ T).norm.const_mul B₁).mono'
        (((hfy_cont.comp (NNReal.continuous_coe.prodMk hcY)).measurable.aestronglyMeasurable).mul
          (hμ T).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hB₁ s hs) (abs_nonneg _))
    obtain ⟨B₂, _, hB₂⟩ := continuousOn_bound_Ioc hfyy_cont hcY T
    have h3 : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2) * deriv (deriv (f (s : ℝ))) (Y s ω) *
        (σ s ω) ^ 2) (Ioc 0 T) nnvolume :=
      ((hσ T).const_mul ((1 / 2) * B₂)).mono'
        (((((hfyy_cont.comp (NNReal.continuous_coe.prodMk hcY)).measurable.const_mul
          (1 / 2)).aestronglyMeasurable).mul (hσ T).aestronglyMeasurable))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg (σ s ω)), mul_assoc, mul_assoc (1 / 2 : ℝ) B₂]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hB₂ s hs) (sq_nonneg _)) (by norm_num))
    exact (h1.add h2).add h3
  have hcLHS : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ f (t : ℝ) (Y t ω)) :=
    hY.ae_continuous_X.mono fun _ hcY ↦ hf.continuous.comp (NNReal.continuous_coe.prodMk hcY)
  have hcRHS : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ f 0 (Y 0 ω) +
      (∫ s in Ioc 0 t, (deriv (fun r ↦ f r (Y s ω)) (s : ℝ) +
        deriv (f (s : ℝ)) (Y s ω) * μ s ω +
        (1 / 2) * deriv (deriv (f (s : ℝ))) (Y s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ deriv (f (s : ℝ)) (Y s ω') * σ s ω') t ω) := by
    filter_upwards [hdrift_int, hW.ae_continuous_localItoIntegral hY.ae_continuous_W hdiff_loc]
      with ω hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI
  refine ⟨hW, hY.ae_continuous_W, hf.continuous.comp_stronglyMeasurable hty_pred, hcLHS,
    hft_pred.add (isStronglyPredictable_mul hfy_pred hY.stronglyPredictable_drift) |>.add
      (isStronglyPredictable_mul (hfyy_pred.const_mul (1 / 2))
        (isStronglyPredictable_pow hY.locallyBrownianIntegrable_diff.isStronglyPredictable 2)),
    hdrift_int, hdiff_loc, indist_of_ae_continuous_forall_ae_eq hcLHS hcRHS fun t ↦ ?_⟩
  filter_upwards [ito_formula_spacetime_ae_eq hY hf t] with ω hω
  simp only [NNReal.coe_zero]
  linarith [hω]

private lemma deriv_sq (x : ℝ) : deriv (fun y : ℝ ↦ y ^ 2) x = 2 * x := by
  simp [pow_one, mul_comm]

private lemma deriv2_sq (x : ℝ) : deriv (deriv (fun y : ℝ ↦ y ^ 2)) x = 2 := by
  rw [show deriv (fun y : ℝ ↦ y ^ 2) = fun y : ℝ ↦ 2 * y from funext deriv_sq]; simp

private lemma isItoProcess_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (c : ℝ) (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hd1 : deriv (fun x : ℝ ↦ c * x) = fun _ ↦ c := by
    ext x; rw [((hasDerivAt_id' x).const_mul c).deriv, mul_one]
  have hd2 : deriv (deriv (fun x : ℝ ↦ c * x)) = fun _ ↦ (0 : ℝ) := by
    rw [hd1]; ext x; exact deriv_const x c
  have hcomp := hX.comp_contDiff ((contDiff_const (c := c)).mul contDiff_id)
  simp only [id_eq] at hcomp
  rw [show (fun t ω ↦ deriv (fun x : ℝ ↦ c * x) (X t ω) * μ t ω +
        (1 / 2) * deriv (deriv (fun x : ℝ ↦ c * x)) (X t ω) * σ t ω ^ 2) = fun t ω ↦ c * μ t ω by
      ext t ω; rw [hd2, hd1]; ring,
    show (fun t ω ↦ deriv (fun x : ℝ ↦ c * x) (X t ω) * σ t ω) = fun t ω ↦ c * σ t ω by
      ext t ω; rw [hd1]] at hcomp
  exact hcomp

private lemma isItoProcess_mul_of_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {U μU σU V μV σV : ℝ≥0 → Ω → ℝ}
    (hU : IsItoProcess ℱ W P U μU σU) (hV : IsItoProcess ℱ W P V μV σV) :
    IsItoProcess ℱ W P (fun t ω ↦ U t ω * V t ω)
      (fun t ω ↦ U t ω * μV t ω + V t ω * μU t ω + σU t ω * σV t ω)
      (fun t ω ↦ U t ω * σV t ω + V t ω * σU t ω) := by
  have hsq_cd : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hhalf := isItoProcess_const_mul (1 / 2 : ℝ) (((hU.add hV).comp_contDiff hsq_cd).add
    ((isItoProcess_const_mul (-1 : ℝ) (hU.comp_contDiff hsq_cd)).add
      (isItoProcess_const_mul (-1 : ℝ) (hV.comp_contDiff hsq_cd))))
  dsimp only [Pi.add_apply] at hhalf
  rw [show (fun t ω ↦ (1 / 2 : ℝ) * (((U t ω + V t ω) ^ 2) +
        ((-1 : ℝ) * (U t ω) ^ 2 + (-1 : ℝ) * (V t ω) ^ 2))) = fun t ω ↦ U t ω * V t ω by
      ext t ω; ring,
    show (fun t ω ↦ (1 / 2 : ℝ) *
        ((deriv (fun x : ℝ ↦ x ^ 2) (U t ω + V t ω) * (μU t ω + μV t ω) +
          (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (U t ω + V t ω) * (σU t ω + σV t ω) ^ 2) +
        ((-1 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) (U t ω) * μU t ω +
            (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (U t ω) * σU t ω ^ 2) +
          (-1 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) (V t ω) * μV t ω +
            (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (V t ω) * σV t ω ^ 2)))) =
        fun t ω ↦ U t ω * μV t ω + V t ω * μU t ω + σU t ω * σV t ω by
      ext t ω; simp only [deriv2_sq, deriv_sq]; ring,
    show (fun t ω ↦ (1 / 2 : ℝ) *
        ((deriv (fun x : ℝ ↦ x ^ 2) (U t ω + V t ω) * (σU t ω + σV t ω)) +
        ((-1 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) (U t ω) * σU t ω) +
          (-1 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) (V t ω) * σV t ω)))) =
        fun t ω ↦ U t ω * σV t ω + V t ω * σU t ω by
      ext t ω; simp only [deriv_sq]; ring] at hhalf
  exact hhalf

private lemma brownianIntegrable_of_sq_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) {C : ℝ≥0 → ℝ}
    (hint : ∀ s : ℝ≥0, Integrable (fun ω ↦ (H s ω) ^ 2) P)
    (hbdd : ∀ R : ℝ≥0, ∀ s ≤ R, ∫ ω, (H s ω) ^ 2 ∂P ≤ C R) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH, fun R ↦ ?_⟩
  have haesm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure R).prod P) :=
    (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [timeMeasure_def, ← nnvolume_def] at haesm
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  refine (memLp_two_iff_integrable_sq haesm).mpr
    ((integrable_prod_iff (haesm.pow 2)).mpr ⟨.of_forall hint, ?_⟩)
  refine (integrableOn_const (C := C R) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
    ((hH.mono ℱ.predictable_le_prod).pow 2).norm.integral_prod_right.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  simp only [Pi.pow_apply, Function.uncurry_apply_pair, Real.norm_eq_abs, abs_sq]
  rw [abs_of_nonneg (integral_nonneg fun ω ↦ sq_nonneg (H s ω))]; exact hbdd R s hs.2

private lemma martingale_complex_of_re_im {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℂ}
    (hre : Martingale (fun t ω ↦ (Z t ω).re) ℱ P)
    (him : Martingale (fun t ω ↦ (Z t ω).im) ℱ P) :
    Martingale Z ℱ P := by
  have hadp : StronglyAdapted ℱ Z := fun t ↦ by
    have h1 := Complex.continuous_ofReal.comp_stronglyMeasurable (hre.stronglyAdapted t)
    have h2 := Complex.continuous_ofReal.comp_stronglyMeasurable (him.stronglyAdapted t)
    have hZ_eq : Z t = fun x ↦ ((Z t x).re : ℂ) + ((Z t x).im : ℂ) * Complex.I :=
      funext fun x ↦ (Complex.re_add_im (Z t x)).symm
    rw [hZ_eq]; exact h1.add (h2.mul_const Complex.I)
  have hint (t : ℝ≥0) : Integrable (Z t) P := by
    have h1 := (Complex.ofRealCLM.integrable_comp (hre.integrable t))
    have h2 := ((Complex.ofRealCLM.integrable_comp (him.integrable t)).mul_const Complex.I)
    have hZ_eq : Z t = fun x ↦ ((Z t x).re : ℂ) + ((Z t x).im : ℂ) * Complex.I :=
      funext fun x ↦ (Complex.re_add_im (Z t x)).symm
    rw [hZ_eq]; exact h1.add h2
  refine ⟨hadp, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun _ _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_)
    (hadp s).aestronglyMeasurable).symm⟩
  apply Complex.ext
  · change (Complex.reCLM (∫ ω in A, Z s ω ∂P)) = (Complex.reCLM (∫ ω in A, Z t ω ∂P))
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint s).integrableOn,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint t).integrableOn]
    exact hre.setIntegral_eq hst hA
  · change (Complex.imCLM (∫ ω in A, Z s ω ∂P)) = (Complex.imCLM (∫ ω in A, Z t ω ∂P))
    rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hint s).integrableOn,
      ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hint t).integrableOn]
    exact him.setIntegral_eq hst hA

/-- The real part of a complex `(ℱ, P)`-martingale is a real `(ℱ, P)`-martingale. -/
theorem martingale_re_of_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℂ}
    (hZ : Martingale Z ℱ P) : Martingale (fun t ω ↦ (Z t ω).re) ℱ P := by
  have hadp : StronglyAdapted ℱ (fun t ω ↦ (Z t ω).re) := fun t ↦
    Complex.continuous_re.comp_stronglyMeasurable (hZ.stronglyAdapted t)
  refine ⟨hadp, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (Complex.reCLM.integrable_comp (hZ.integrable t))
    (fun _ _ _ ↦ (Complex.reCLM.integrable_comp (hZ.integrable s)).integrableOn)
    (fun A hA _ ↦ ?_) (hadp s).aestronglyMeasurable).symm⟩
  change ∫ ω in A, Complex.reCLM (Z s ω) ∂P = ∫ ω in A, Complex.reCLM (Z t ω) ∂P
  rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM (hZ.integrable s).integrableOn,
    ContinuousLinearMap.integral_comp_comm Complex.reCLM (hZ.integrable t).integrableOn,
    hZ.setIntegral_eq hst hA]

/-! ### 2. Complex Exponential Martingale for Bounded and Bounded-QV Pairs -/

private lemma levyComplexExp_eq_re_add_im {Ω : Type*} (θ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    levyComplexExp θ X t ω =
      ((Real.exp ((1 / 2) * θ ^ 2 * (t : ℝ)) * Real.cos (θ * X t ω) : ℝ) : ℂ) +
      ((Real.exp ((1 / 2) * θ ^ 2 * (t : ℝ)) * Real.sin (θ * X t ω) : ℝ) : ℂ) * Complex.I := by
  rw [levyComplexExp_apply]
  have heq : Complex.I * (θ : ℂ) * (X t ω : ℂ) + (1 / 2 : ℂ) * (θ : ℂ) ^ 2 * (t : ℂ) =
      ((1 / 2 * θ ^ 2 * (t : ℝ) : ℝ) : ℂ) + ((θ * X t ω : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma stochasticExp_mul_exp_cos_phase {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B H : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hBp : IsStronglyPredictable ℱ B) (hHp : IsStronglyPredictable ℱ H)
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ t ω, |H t ω| ≤ K) (θ φ : ℝ) :
    let U := hB.stochasticExp H
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume
    let f : ℝ → ℝ → ℝ := fun t x ↦ Real.exp ((1 / 2) * θ ^ 2 * t) * Real.cos (θ * x + φ)
    ∃ Kφ : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P Kφ ∧
      (fun t ω ↦ U t ω * f (t : ℝ) (X t ω)) ≡ᵐ[P]
        (fun t ω ↦ Real.cos φ + hB.itoIntegral Kφ t ω) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let U := hB.stochasticExp H
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_of_isStronglyPredictable_bdd hHp K hHb
  have hH_loc := hH_bi.locallyBrownianIntegrable
  have hU_ito : IsItoProcess ℱ B P U 0 (fun t ω ↦ U t ω * H t ω) := by
    refine ⟨hB, hcB, hB.isStronglyPredictable_stochasticExp hHp,
      hB.ae_continuous_stochasticExp hcB hH_loc, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero,
      hB.locallyBrownianIntegrable_stochasticExp_mul hcB hH_loc, ?_⟩
    filter_upwards [hB.stochasticExp_eq_one_add_localItoIntegral_indist hcB hH_loc,
      hB.stochasticExp_zero_time_ae_eq hcB hH_loc] with ω h1 h0 t
    have h0' : U 0 ω = 1 := h0
    dsimp only [U] at h0' ⊢
    rw [h1 t, h0']
    simp only [Pi.zero_apply, integral_zero, add_zero]
  have hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω) := by
    filter_upwards [hcB, hH_loc.ae_integrableOn] with ω hBc hi
    exact hBc.sub (continuous_integral_Ioc_of_forall_integrable hi)
  have hX_ito : IsItoProcess ℱ B P X (-H) 1 := by
    refine ⟨hB, hcB, hBp.sub (isStronglyPredictable_integral_Ioc hHp), hX_cont, hHp.neg,
      hH_loc.ae_integrableOn.mono fun ω hi T ↦ (hi T).neg,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
        |>.locallyBrownianIntegrable, ?_⟩
    filter_upwards [hB.eval_zero_ae_eq_zero, hB.localItoIntegral_one_indist hcB,
      hH_loc.ae_integrableOn] with ω h0 h1 hi t
    have hX0 : X 0 ω = 0 := by simp [X, h0]
    simp only [X, hX0, zero_add, Pi.neg_apply, integral_neg, h1 t]; ring
  let f : ℝ → ℝ → ℝ := fun t x ↦ Real.exp ((1 / 2) * θ ^ 2 * t) * Real.cos (θ * x + φ)
  let g : ℝ → ℝ → ℝ := fun t x ↦ Real.exp ((1 / 2) * θ ^ 2 * t) * Real.sin (θ * x + φ)
  have hf_cd : ContDiff ℝ 2 (Function.uncurry f) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_snd).add contDiff_const))
  have hf_dt (t x : ℝ) : deriv (fun r ↦ f r x) t = (1 / 2) * θ ^ 2 * f t x := by
    have h := (((hasDerivAt_id' t).const_mul ((1 / 2) * θ ^ 2)).exp).mul_const
      (Real.cos (θ * x + φ))
    rw [h.deriv]; dsimp only [f]; ring
  have hf_dx (t : ℝ) : deriv (f t) = fun x ↦ -θ * g t x := by
    ext x
    have h := ((((hasDerivAt_id' x).const_mul θ).add_const φ).cos).const_mul
      (Real.exp ((1 / 2) * θ ^ 2 * t))
    rw [h.deriv]; dsimp only [g]; ring
  have hf_dxx (t x : ℝ) : deriv (deriv (f t)) x = -(θ ^ 2) * f t x := by
    rw [hf_dx t]
    have h := (((((hasDerivAt_id' x).const_mul θ).add_const φ).sin).const_mul
      (Real.exp ((1 / 2) * θ ^ 2 * t))).const_mul (-θ)
    rw [h.deriv]; dsimp only [f]; ring
  have hp := isItoProcess_mul_of_isItoProcess hU_ito (isItoProcess_spacetime_comp hX_ito hf_cd)
  let Kφ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    U t ω * (-θ * g (t : ℝ) (X t ω)) + f (t : ℝ) (X t ω) * (U t ω * H t ω)
  have hK_eq : (fun t ω ↦ U t ω * (deriv (f (t : ℝ)) (X t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) +
      f (t : ℝ) (X t ω) * (U t ω * H t ω)) = Kφ := by
    ext t ω; simp [Kφ, hf_dx]
  have hqv_s (s : ℝ≥0) : ∀ᵐ ω ∂P, itoQuadVar H s ω ≤ K ^ 2 * (s : ℝ) := by
    filter_upwards [hH_loc.ae_integrableOn_sq] with ω hsq
    rw [itoQuadVar_apply]
    calc ∫ r in Ioc 0 s, (H r ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 s, (K ^ 2 : ℝ) ∂nnvolume :=
          setIntegral_mono_on (hsq s)
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun r _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb r ω) 2
      _ = K ^ 2 * (s : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
            tsub_zero, mul_comm]
  have hU_bdd := hB.martingale_stochasticExp_of_bdd hcB hHp hK0 hHb
  have hU_sq_int (s : ℝ≥0) : Integrable (fun ω ↦ (U s ω) ^ 2) P :=
    (by simpa only [ENNReal.ofReal_ofNat] using (hB.memLp_stochasticExp_of_itoQuadVar_le hcB
      hH_loc (hqv_s s) (p := 2) one_le_two).1 : MemLp (U s) 2 P).integrable_sq
  have hK_le (s : ℝ≥0) (ω : Ω) :
      |Kφ s ω| ≤ Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ)) * (|θ| + K) * U s ω := by
    have hf_abs {u : ℝ} (hs : |u| ≤ 1) :
        |Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ)) * u| ≤ Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hs
    have h1 := hf_abs (Real.abs_cos_le_one (θ * X s ω + φ))
    have h2 := hf_abs (Real.abs_sin_le_one (θ * X s ω + φ))
    have hUn : 0 ≤ U s ω := hB.stochasticExp_nonneg H s ω
    calc |Kφ s ω|
        ≤ |U s ω * (-θ * g (s : ℝ) (X s ω))| + |f (s : ℝ) (X s ω) * (U s ω * H s ω)| :=
          abs_add_le _ _
      _ = U s ω * (|θ| * |g (s : ℝ) (X s ω)|) + |f (s : ℝ) (X s ω)| * (U s ω * |H s ω|) := by
          simp only [abs_mul, abs_neg, abs_of_nonneg hUn]
      _ ≤ U s ω * (|θ| * Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ))) +
            Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ)) * (U s ω * K) := by
          gcongr; exact hHb s ω
      _ = Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ)) * (|θ| + K) * U s ω := by ring
  have hK_loc : LocallyBrownianIntegrable ℱ P Kφ := hK_eq ▸ hp.locallyBrownianIntegrable_diff
  have hK_bi : BrownianIntegrable ℱ P Kφ := by
    refine brownianIntegrable_of_sq_integral_le hK_loc.isStronglyPredictable
      (C := fun R ↦ (Real.exp ((1 / 2) * θ ^ 2 * (R : ℝ)) * (|θ| + K)) ^ 2 *
        Real.exp (K ^ 2 * (R : ℝ))) (fun s ↦ ?_) (fun R s hs ↦ ?_)
    · exact ((hU_sq_int s).const_mul ((Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ)) *
        (|θ| + K)) ^ 2)).mono'
        (((hK_loc.isStronglyPredictable.stronglyAdapted s).mono
          (ℱ.le s)).aestronglyMeasurable.pow 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hK_le s ω) 2).trans_eq (by ring))
    · have hcR : Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ)) * (|θ| + K) ≤
          Real.exp ((1 / 2) * θ ^ 2 * (R : ℝ)) * (|θ| + K) := by gcongr
      have hsq_le (ω : Ω) : (Kφ s ω) ^ 2 ≤
          (Real.exp ((1 / 2) * θ ^ 2 * (R : ℝ)) * (|θ| + K)) ^ 2 * (U s ω) ^ 2 := by
        rw [← sq_abs]
        calc |Kφ s ω| ^ 2
            ≤ (Real.exp ((1 / 2) * θ ^ 2 * (s : ℝ)) * (|θ| + K) * U s ω) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hK_le s ω) 2
          _ ≤ (Real.exp ((1 / 2) * θ ^ 2 * (R : ℝ)) * (|θ| + K) * U s ω) ^ 2 := by
              refine pow_le_pow_left₀
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg θ) hK0))
                  (hB.stochasticExp_nonneg H s ω)) ?_ 2
              exact mul_le_mul_of_nonneg_right hcR (hB.stochasticExp_nonneg H s ω)
          _ = _ := by ring
      calc ∫ ω, (Kφ s ω) ^ 2 ∂P
          ≤ ∫ ω, (Real.exp ((1 / 2) * θ ^ 2 * (R : ℝ)) * (|θ| + K)) ^ 2 * (U s ω) ^ 2 ∂P :=
            integral_mono (((hU_sq_int s).const_mul _).mono'
              (((hK_loc.isStronglyPredictable.stronglyAdapted s).mono
                (ℱ.le s)).aestronglyMeasurable.pow 2) (.of_forall fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_le ω))
              ((hU_sq_int s).const_mul _) hsq_le
        _ = (Real.exp ((1 / 2) * θ ^ 2 * (R : ℝ)) * (|θ| + K)) ^ 2 * ∫ ω, (U s ω) ^ 2 ∂P :=
            integral_const_mul _ _
        _ ≤ (Real.exp ((1 / 2) * θ ^ 2 * (R : ℝ)) * (|θ| + K)) ^ 2 *
              Real.exp (K ^ 2 * (R : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ((hU_bdd.2.2 s).trans (Real.exp_le_exp.mpr ?_))
              (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (sq_nonneg K)
  have hd_zero : ∀ s ω, U s ω * (deriv (fun r ↦ f r (X s ω)) (s : ℝ) +
      deriv (f (s : ℝ)) (X s ω) * (-H) s ω +
      (1 / 2) * deriv (deriv (f (s : ℝ))) (X s ω) * ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2) +
      f (s : ℝ) (X s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
      U s ω * H s ω * (deriv (f (s : ℝ)) (X s ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) = 0 := by
    intro s ω
    rw [hf_dt, hf_dxx, hf_dx]
    simp only [Pi.neg_apply, Pi.one_apply, Pi.zero_apply]
    ring
  refine ⟨Kφ, hK_bi, ?_⟩
  filter_upwards [hp.eq_indist, hB.stochasticExp_zero_time_ae_eq hcB hH_loc,
    hB.eval_zero_ae_eq_zero, (hB.localItoIntegral_eq_itoIntegral_indist hcB hK_bi)] with
    ω h1 hU0 hB0 hloc t
  have hX0 : X 0 ω = 0 := by simp [X, hB0]
  have h1t := h1 t
  simp_rw [hd_zero, integral_zero] at h1t
  change U t ω * f (t : ℝ) (X t ω) =
    U 0 ω * f 0 (X 0 ω) + 0 +
      hB.localItoIntegral (fun t ω' ↦
        U t ω' * (deriv (f (t : ℝ)) (X t ω') * (1 : ℝ≥0 → Ω → ℝ) t ω') +
        f (t : ℝ) (X t ω') * (U t ω' * H t ω')) t ω at h1t
  rw [hK_eq] at h1t
  have hf0 : f 0 (X 0 ω) = Real.cos φ := by simp [f, hX0]
  have hU0' : U 0 ω = 1 := hU0
  rw [h1t, hf0, hU0', hloc t]; ring

private lemma stochasticExp_mul_levyComplexExp_re_im {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B H : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hBp : IsStronglyPredictable ℱ B) (hHp : IsStronglyPredictable ℱ H)
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ t ω, |H t ω| ≤ K) (θ : ℝ) :
    let U := hB.stochasticExp H
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume
    ∃ K₁ K₂ : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P K₁ ∧ BrownianIntegrable ℱ P K₂ ∧
      (fun t ω ↦ U t ω * (levyComplexExp θ X t ω).re) ≡ᵐ[P] (fun t ω ↦ 1 + hB.itoIntegral K₁ t ω) ∧
      (fun t ω ↦ U t ω * (levyComplexExp θ X t ω).im) ≡ᵐ[P] hB.itoIntegral K₂ := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume
  obtain ⟨K₁, hK1, hre⟩ := stochasticExp_mul_exp_cos_phase hB hcB hBp hHp hK0 hHb θ 0
  obtain ⟨K₂, hK2, him⟩ :=
    stochasticExp_mul_exp_cos_phase hB hcB hBp hHp hK0 hHb θ (-Real.pi / 2)
  refine ⟨K₁, K₂, hK1, hK2, ?_, ?_⟩
  · filter_upwards [hre] with ω hω t
    have hc : (levyComplexExp θ X t ω).re =
        Real.exp ((1 / 2) * θ ^ 2 * (t : ℝ)) * Real.cos (θ * X t ω + 0) := by
      rw [levyComplexExp_eq_re_add_im, add_zero]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hc, hω t, Real.cos_zero]
  · filter_upwards [him] with ω hω t
    have hcos_shift : Real.cos (θ * X t ω + -Real.pi / 2) = Real.sin (θ * X t ω) := by
      rw [show θ * X t ω + -Real.pi / 2 = θ * X t ω - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two]
    have hs : (levyComplexExp θ X t ω).im =
        Real.exp ((1 / 2) * θ ^ 2 * (t : ℝ)) * Real.cos (θ * X t ω + -Real.pi / 2) := by
      rw [levyComplexExp_eq_re_add_im, hcos_shift]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hcos0 : Real.cos (-Real.pi / 2) = 0 := by
      rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    rw [hs, hω t, hcos0, zero_add]

private lemma martingale_stochasticExp_mul_levyComplexExp_of_bdd {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    (hBp : IsStronglyPredictable ℱ B) (hBtp : IsStronglyPredictable ℱ B_tilde)
    {H G : ℝ≥0 → Ω → ℝ} (hHp : IsStronglyPredictable ℱ H) (hGp : IsStronglyPredictable ℱ G)
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ t ω, |H t ω| ≤ K) (hGb : ∀ t ω, |G t ω| ≤ K)
    (θ₁ θ₂ : ℝ) :
    let hB := hBBt.isFilteredPreBrownianReal_fst
    let hBt := hBBt.isFilteredPreBrownianReal_snd
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ B_tilde t ω - ∫ s in Ioc 0 t, G s ω ∂nnvolume
    Martingale (fun t ω ↦
      (hB.stochasticExp H t ω * hBt.stochasticExp G t ω : ℂ) *
        levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω) ℱ P := by
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  have hcB := hBBt.ae_continuous_fst; have hcBt := hBBt.ae_continuous_snd
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ B_tilde t ω - ∫ s in Ioc 0 t, G s ω ∂nnvolume
  obtain ⟨K₁₁, K₁₂, hK11, hK12, hre1, him1⟩ :=
    stochasticExp_mul_levyComplexExp_re_im hB hcB hBp hHp hK0 hHb θ₁
  obtain ⟨K₂₁, K₂₂, hK21, hK22, hre2, him2⟩ :=
    stochasticExp_mul_levyComplexExp_re_im hBt hcBt hBtp hGp hK0 hGb θ₂
  have hadp_prod : StronglyAdapted ℱ (fun t ω ↦
      (hB.stochasticExp H t ω * hBt.stochasticExp G t ω : ℂ) *
        levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω) := fun t ↦ by
    have hU := Complex.continuous_ofReal.comp_stronglyMeasurable
      (hB.stronglyAdapted_stochasticExp hHp t)
    have hV := Complex.continuous_ofReal.comp_stronglyMeasurable
      (hBt.stronglyAdapted_stochasticExp hGp t)
    have hX_adp : Adapted ℱ X := fun u ↦ (hB.adapted u).sub
      (((isStronglyPredictable_integral_Ioc hHp).stronglyAdapted u).measurable)
    have hY_adp : Adapted ℱ Y := fun u ↦ (hBt.adapted u).sub
      (((isStronglyPredictable_integral_Ioc hGp).stronglyAdapted u).measurable)
    exact ((hU.mul hV).mul (hX_adp.stronglyAdapted_levyComplexExp θ₁ t)).mul
      (hY_adp.stronglyAdapted_levyComplexExp θ₂ t)
  have hM_re : Martingale (fun t ω ↦
      ((hB.stochasticExp H t ω * hBt.stochasticExp G t ω : ℂ) *
        levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω).re) ℱ P := by
    have hmart_sum :=
      (((((martingale_const ℱ P (1 : ℝ)).add (hB.martingale_itoIntegral hcB hK11)).add
        (hBt.martingale_itoIntegral hcBt hK21)).add
        (hBBt.martingale_itoIntegral_mul_of_zero hK11 hK21)).sub
        (hBBt.martingale_itoIntegral_mul_of_zero hK12 hK22))
    refine hmart_sum.congr (fun t ↦ Complex.continuous_re.comp_stronglyMeasurable (hadp_prod t))
      fun t ↦ ?_
    filter_upwards [hre1.ae_eq_eval t, him1.ae_eq_eval t,
      hre2.ae_eq_eval t, him2.ae_eq_eval t] with ω r1 i1 r2 i2
    have hmul : (hB.stochasticExp H t ω * hBt.stochasticExp G t ω : ℂ) *
        levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω =
        ((hB.stochasticExp H t ω : ℂ) * levyComplexExp θ₁ X t ω) *
        ((hBt.stochasticExp G t ω : ℂ) * levyComplexExp θ₂ Y t ω) := by
      ring
    have hexp1 : ((hB.stochasticExp H t ω : ℂ) * levyComplexExp θ₁ X t ω).re =
        1 + hB.itoIntegral K₁₁ t ω := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact r1
    have himp1 : ((hB.stochasticExp H t ω : ℂ) * levyComplexExp θ₁ X t ω).im =
        hB.itoIntegral K₁₂ t ω := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; exact i1
    have hexp2 : ((hBt.stochasticExp G t ω : ℂ) * levyComplexExp θ₂ Y t ω).re =
        1 + hBt.itoIntegral K₂₁ t ω := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact r2
    have himp2 : ((hBt.stochasticExp G t ω : ℂ) * levyComplexExp θ₂ Y t ω).im =
        hBt.itoIntegral K₂₂ t ω := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; exact i2
    rw [hmul, Complex.mul_re, hexp1, himp1, hexp2, himp2]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hM_im : Martingale (fun t ω ↦
      ((hB.stochasticExp H t ω * hBt.stochasticExp G t ω : ℂ) *
        levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω).im) ℱ P := by
    have hmart_sum :=
      ((((hBt.martingale_itoIntegral hcBt hK22).add (hB.martingale_itoIntegral hcB hK12)).add
        (hBBt.martingale_itoIntegral_mul_of_zero hK11 hK22)).add
        (hBBt.martingale_itoIntegral_mul_of_zero hK12 hK21))
    refine hmart_sum.congr (fun t ↦ Complex.continuous_im.comp_stronglyMeasurable (hadp_prod t))
      fun t ↦ ?_
    filter_upwards [hre1.ae_eq_eval t, him1.ae_eq_eval t,
      hre2.ae_eq_eval t, him2.ae_eq_eval t] with ω r1 i1 r2 i2
    have hmul : (hB.stochasticExp H t ω * hBt.stochasticExp G t ω : ℂ) *
        levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω =
        ((hB.stochasticExp H t ω : ℂ) * levyComplexExp θ₁ X t ω) *
        ((hBt.stochasticExp G t ω : ℂ) * levyComplexExp θ₂ Y t ω) := by
      ring
    have hexp1 : ((hB.stochasticExp H t ω : ℂ) * levyComplexExp θ₁ X t ω).re =
        1 + hB.itoIntegral K₁₁ t ω := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact r1
    have himp1 : ((hB.stochasticExp H t ω : ℂ) * levyComplexExp θ₁ X t ω).im =
        hB.itoIntegral K₁₂ t ω := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; exact i1
    have hexp2 : ((hBt.stochasticExp G t ω : ℂ) * levyComplexExp θ₂ Y t ω).re =
        1 + hBt.itoIntegral K₂₁ t ω := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact r2
    have himp2 : ((hBt.stochasticExp G t ω : ℂ) * levyComplexExp θ₂ Y t ω).im =
        hBt.itoIntegral K₂₂ t ω := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; exact i2
    rw [hmul, Complex.mul_im, hexp1, himp1, hexp2, himp2]
    simp only [Pi.add_apply]
    ring
  exact martingale_complex_of_re_im hM_re hM_im

private lemma tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ ∫ s in Ioc 0 t, Hm m s ω ∂nnvolume) atTop
      (fun ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) := by
  have h1_pred : IsStronglyPredictable ℱ (1 : ℝ≥0 → Ω → ℝ) :=
    show StronglyMeasurable[ℱ.predictable] (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) from
      stronglyMeasurable_const
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨h1_pred, .of_forall fun _ S ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const 1⟩
  have hL1_prod : Tendsto (fun m ↦ eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 1
      ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hfin : ((timeMeasure t).prod P) univ ≠ ∞ := measure_ne_top _ _
    have hupper : Tendsto (fun m ↦
        eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          ((timeMeasure t).prod P univ) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (ENNReal.Tendsto.mul_const hL2 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
      fun m ↦ ?_
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (timeMeasure t).prod P) (p := 1)
      (q := 2) (by norm_num) (((hHm_bi m).memLp_timeMeasure t).sub
        (hH_bi.memLp_timeMeasure t)).aestronglyMeasurable
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat] using hle
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_prod (fun _ ↦ bot_le)
      fun m ↦ ?_)
  have hd := ((hHm_bi m).memLp_timeMeasure t).sub (hH_bi.memLp_timeMeasure t)
  have hsm_I (G : ℝ≥0 → Ω → ℝ) (hG : IsStronglyPredictable ℱ G) :
      AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, G s ω ∂nnvolume) P := by
    have heq : (fun ω ↦ ∫ s in Ioc 0 t, G s ω ∂nnvolume) =
        itoCovariation G (1 : ℝ≥0 → Ω → ℝ) t := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (((isStronglyPredictable_itoCovariation hG h1_pred).stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm ((hsm_I (Hm m) (hHm_bi m).isStronglyPredictable).sub
      (hsm_I H hH_bi.isStronglyPredictable)),
    eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable,
    lintegral_prod_symm _ hd.aestronglyMeasurable.eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [(hHm_bi m).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
    hH_bi.locallyBrownianIntegrable.ae_integrableOn_mul h1_loc] with ω h1 h2
  have h1' : IntegrableOn (fun s ↦ Hm m s ω) (Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h1 t
  have h2' : IntegrableOn (fun s ↦ H s ω) (Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h2 t
  rw [Pi.sub_apply, ← integral_sub h1' h2', timeMeasure_def, ← nnvolume_def]
  exact eNorm_integral_le_lintegral_eNorm _

private lemma exists_subseq_stochasticExp_and_drift_tendsto_ae {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hL2 : ∀ u, Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure u).prod P)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (u : ℝ≥0) :
    ∃ α : ℕ → ℕ, StrictMono α ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ hW.stochasticExp (Hm (φ (α k))) u ω) atTop
        (𝓝 (hW.stochasticExp H u ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ r in Ioc 0 u, Hm (φ (α k)) r ω ∂nnvolume) atTop
        (𝓝 (∫ r in Ioc 0 u, H r ω ∂nnvolume))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hI_meas : TendstoInMeasure P (fun m ↦ hW.itoIntegral (Hm m) u) atTop (hW.itoIntegral H u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) <| (hL2 u).congr fun m ↦ by
      rw [show Function.uncurry (Hm m) - Function.uncurry H = Function.uncurry (Hm m - H) from rfl,
        ← hW.eLpNorm_itoIntegral_eq hc ((hHm_bi m).sub hH_bi) u]
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hW.itoIntegral_sub_indist hc (hHm_bi m) hH_bi).ae_eq_eval u] with ω hω
      exact hω
  have hQ_meas : TendstoInMeasure P (fun m ω ↦ itoQuadVar (Hm m) u ω) atTop
      (fun ω ↦ itoQuadVar H u ω) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun m ↦ (hHm_bi m).memLp_timeMeasure u) (hH_bi.memLp_timeMeasure u) (hL2 u)
  have hD_meas : TendstoInMeasure P (fun m ω ↦ ∫ r in Ioc 0 u, Hm m r ω ∂nnvolume) atTop
      (fun ω ↦ ∫ r in Ioc 0 u, H r ω ∂nnvolume) :=
    tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm hHm_bi hH_bi (hL2 u)
  obtain ⟨α₁, hα₁, hI⟩ := (hI_meas.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨α₂, hα₂, hQ⟩ :=
    ((hQ_meas.comp hφ.tendsto_atTop).comp hα₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨α₃, hα₃, hD⟩ :=
    (((hD_meas.comp hφ.tendsto_atTop).comp hα₁.tendsto_atTop).comp
      hα₂.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨α₁ ∘ α₂ ∘ α₃, hα₁.comp (hα₂.comp hα₃), ?_, hD⟩
  filter_upwards [hI, hQ, (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval u,
    ae_all_iff.mpr fun k ↦
      (hW.localItoIntegral_eq_itoIntegral_indist hc (hHm_bi (φ (α₁ (α₂ (α₃ k)))))).ae_eq_eval u]
    with ω hIω hQω hHeq hkeq
  rw [hW.stochasticExp_apply, hHeq]
  have hI' := hIω.comp (hα₂.comp hα₃).tendsto_atTop
  have hQ' := hQω.comp hα₃.tendsto_atTop
  refine ((Real.continuous_exp.tendsto _).comp (hI'.sub (tendsto_const_nhds.mul hQ'))).congr
    fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hW.stochasticExp_apply, hkeq k]

/-- Two-factor complex exponential `(ℱ, P)`-martingale under uniform quadratic-variation bounds
`itoQuadVar H u ≤ M` and `itoQuadVar G u ≤ M`. -/
theorem martingale_stochasticExp_mul_levyComplexExp_of_itoQuadVar_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    (hBp : IsStronglyPredictable ℱ B) (hBtp : IsStronglyPredictable ℱ B_tilde)
    {H G : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H)
    (hG : LocallyBrownianIntegrable ℱ P G) {M : ℝ}
    (hQH : ∀ u, ∀ᵐ ω ∂P, itoQuadVar H u ω ≤ M) (hQG : ∀ u, ∀ᵐ ω ∂P, itoQuadVar G u ω ≤ M)
    (θ₁ θ₂ : ℝ) :
    let hB := hBBt.isFilteredPreBrownianReal_fst
    let hBt := hBBt.isFilteredPreBrownianReal_snd
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ B_tilde t ω - ∫ s in Ioc 0 t, G s ω ∂nnvolume
    Martingale (fun t ω ↦
      (hB.stochasticExp H t ω * hBt.stochasticExp G t ω : ℂ) *
        levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω) ℱ P := by
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  have hcB := hBBt.ae_continuous_fst; have hcBt := hBBt.ae_continuous_snd
  obtain ⟨hH_bi, hHc_pred, hHc_bi, hHc_abs, hHc_conv⟩ :=
    brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le hH hQH
  obtain ⟨hG_bi, hGc_pred, hGc_bi, hGc_abs, hGc_conv⟩ :=
    brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le hG hQG
  let Hc : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ max (-(k : ℝ)) (min (k : ℝ) (H t ω))
  let Gc : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ max (-(k : ℝ)) (min (k : ℝ) (G t ω))
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, H s ω ∂nnvolume
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ B_tilde t ω - ∫ s in Ioc 0 t, G s ω ∂nnvolume
  let Xk (k : ℕ) : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in Ioc 0 t, Hc k s ω ∂nnvolume
  let Yk (k : ℕ) : ℝ≥0 → Ω → ℝ := fun t ω ↦ B_tilde t ω - ∫ s in Ioc 0 t, Gc k s ω ∂nnvolume
  let Mk (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℂ :=
    (hB.stochasticExp (Hc k) t ω * hBt.stochasticExp (Gc k) t ω : ℂ) *
      levyComplexExp θ₁ (Xk k) t ω * levyComplexExp θ₂ (Yk k) t ω
  let Mt (t : ℝ≥0) (ω : Ω) : ℂ :=
    (hB.stochasticExp H t ω * hBt.stochasticExp G t ω : ℂ) *
      levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω
  have hMk_mart (k : ℕ) : Martingale (Mk k) ℱ P :=
    martingale_stochasticExp_mul_levyComplexExp_of_bdd hBBt hBp hBtp (hHc_pred k) (hGc_pred k)
      (Nat.cast_nonneg k) (fun s ω ↦ (hHc_abs k s ω).1) (fun s ω ↦ (hGc_abs k s ω).1) θ₁ θ₂
  have hqv_le {F : ℝ≥0 → Ω → ℝ} {Fc : ℕ → ℝ≥0 → Ω → ℝ} (hF : LocallyBrownianIntegrable ℱ P F)
      (hFc_pred : ∀ k, IsStronglyPredictable ℱ (Fc k))
      (hFc_abs : ∀ k s ω, |Fc k s ω| ≤ |F s ω|) (hQF : ∀ u, ∀ᵐ ω ∂P, itoQuadVar F u ω ≤ M)
      (k : ℕ) (u : ℝ≥0) : ∀ᵐ ω ∂P, itoQuadVar (Fc k) u ω ≤ M := by
    filter_upwards [hF.ae_integrableOn_sq, hQF u] with ω hsq hqM
    refine le_trans ?_ hqM; rw [itoQuadVar_apply, itoQuadVar_apply]
    exact setIntegral_mono_on ((hsq u).mono'
      ((((hFc_pred k).pow 2).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (hFc_abs k s ω)))
      (hsq u) measurableSet_Ioc fun s _ ↦ sq_le_sq.mpr (hFc_abs k s ω)
  have h4_int {W F : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
      (hcW : ∀ᵐ ω ∂P, Continuous (W · ω)) (hF_loc : LocallyBrownianIntegrable ℱ P F)
      {u : ℝ≥0} (hQF : ∀ᵐ ω ∂P, itoQuadVar F u ω ≤ M) :
      Integrable (fun ω ↦ hW.stochasticExp F u ω ^ 4) P ∧
        ∫ ω, hW.stochasticExp F u ω ^ 4 ∂P ≤ Real.exp (6 * M) := by
    have h4 := hW.memLp_stochasticExp_of_itoQuadVar_le hcW hF_loc hQF (p := 4) (by norm_num)
    have hpow : (fun ω ↦ hW.stochasticExp F u ω ^ (4 : ℝ)) =
        fun ω ↦ hW.stochasticExp F u ω ^ 4 := by
      ext ω; exact Real.rpow_natCast _ 4
    have hint : Integrable (fun ω ↦ hW.stochasticExp F u ω ^ 4) P := by
      refine (h4.1.integrable_norm_rpow (by norm_num) (by norm_num)).congr (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hW.stochasticExp_nonneg _ _ _),
        ENNReal.toReal_ofReal (by norm_num)]
      exact Real.rpow_natCast _ 4
    refine ⟨hint, ?_⟩
    rw [← hpow]
    simpa only [show (4 : ℝ) * (4 - 1) / 2 = 6 by norm_num] using h4.2
  have hL2_bound (k : ℕ) (u : ℝ≥0) :
      ∫⁻ ω, ‖Mk k u ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal ((Real.exp (θ₁ ^ 2 * (u : ℝ) / 2) *
          Real.exp (θ₂ ^ 2 * (u : ℝ) / 2)) ^ 2 * Real.exp (6 * M)) := by
    let C : ℝ := Real.exp (θ₁ ^ 2 * (u : ℝ) / 2) * Real.exp (θ₂ ^ 2 * (u : ℝ) / 2)
    have hU4 := h4_int hB hcB (hHc_bi k).locallyBrownianIntegrable
      (hqv_le hH hHc_pred (fun j s ω ↦ (hHc_abs j s ω).2) hQH k u)
    have hV4 := h4_int hBt hcBt (hGc_bi k).locallyBrownianIntegrable
      (hqv_le hG hGc_pred (fun j s ω ↦ (hGc_abs j s ω).2) hQG k u)
    have hpt (ω : Ω) : ‖Mk k u ω‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C ^ 2 * ((1 / 2 : ℝ) *
        (hB.stochasticExp (Hc k) u ω ^ 4 + hBt.stochasticExp (Gc k) u ω ^ 4))) := by
      have hU_nn := hB.stochasticExp_nonneg (Hc k) u ω
      have hV_nn := hBt.stochasticExp_nonneg (Gc k) u ω
      have hnorm : ‖Mk k u ω‖ = hB.stochasticExp (Hc k) u ω * hBt.stochasticExp (Gc k) u ω * C := by
        dsimp only [Mk, C]
        rw [norm_mul, norm_mul, norm_levyComplexExp, norm_levyComplexExp, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hU_nn hV_nn)]
        ring
      rw [ENNReal.rpow_two, ← eNorm_pow, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, norm_pow, hnorm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hamgm : (hB.stochasticExp (Hc k) u ω * hBt.stochasticExp (Gc k) u ω) ^ 2 ≤
          (1 / 2 : ℝ) * (hB.stochasticExp (Hc k) u ω ^ 4 +
            hBt.stochasticExp (Gc k) u ω ^ 4) := by
        nlinarith [sq_nonneg (hB.stochasticExp (Hc k) u ω ^ 2 -
          hBt.stochasticExp (Gc k) u ω ^ 2)]
      calc (hB.stochasticExp (Hc k) u ω * hBt.stochasticExp (Gc k) u ω * C) ^ 2
          = C ^ 2 * (hB.stochasticExp (Hc k) u ω * hBt.stochasticExp (Gc k) u ω) ^ 2 := by ring
        _ ≤ C ^ 2 * ((1 / 2 : ℝ) * (hB.stochasticExp (Hc k) u ω ^ 4 +
              hBt.stochasticExp (Gc k) u ω ^ 4)) := by gcongr
    have hsum4_le : ∫ ω, C ^ 2 * ((1 / 2 : ℝ) * (hB.stochasticExp (Hc k) u ω ^ 4 +
        hBt.stochasticExp (Gc k) u ω ^ 4)) ∂P ≤ C ^ 2 * Real.exp (6 * M) := by
      rw [integral_const_mul, integral_const_mul, integral_add hU4.1 hV4.1]
      have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
      nlinarith [hU4.2, hV4.2]
    have hsum4_nn : ∀ ω, 0 ≤ C ^ 2 * ((1 / 2 : ℝ) * (hB.stochasticExp (Hc k) u ω ^ 4 +
        hBt.stochasticExp (Gc k) u ω ^ 4)) := fun ω ↦
      mul_nonneg (sq_nonneg C) (mul_nonneg (by norm_num) (add_nonneg
        (pow_nonneg (hB.stochasticExp_nonneg _ _ _) 4)
        (pow_nonneg (hBt.stochasticExp_nonneg _ _ _) 4)))
    calc ∫⁻ ω, ‖Mk k u ω‖ₑ ^ (2 : ℝ) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (C ^ 2 * ((1 / 2 : ℝ) * (hB.stochasticExp (Hc k) u ω ^ 4 +
            hBt.stochasticExp (Gc k) u ω ^ 4))) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (∫ ω, C ^ 2 * ((1 / 2 : ℝ) * (hB.stochasticExp (Hc k) u ω ^ 4 +
            hBt.stochasticExp (Gc k) u ω ^ 4)) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (((hU4.1.add hV4.1).const_mul _).const_mul _)
            (.of_forall hsum4_nn)).symm
      _ ≤ ENNReal.ofReal (C ^ 2 * Real.exp (6 * M)) := ENNReal.ofReal_le_ofReal hsum4_le
  have hadp_Mt : StronglyAdapted ℱ Mt := fun t ↦ by
    have hU := Complex.continuous_ofReal.comp_stronglyMeasurable
      (hB.stronglyAdapted_stochasticExp hH.isStronglyPredictable t)
    have hV := Complex.continuous_ofReal.comp_stronglyMeasurable
      (hBt.stronglyAdapted_stochasticExp hG.isStronglyPredictable t)
    have hX_adp : Adapted ℱ X := fun u ↦ (hB.adapted u).sub
      (((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted u).measurable)
    have hY_adp : Adapted ℱ Y := fun u ↦ (hBt.adapted u).sub
      (((isStronglyPredictable_integral_Ioc hG.isStronglyPredictable).stronglyAdapted u).measurable)
    exact ((hU.mul hV).mul (hX_adp.stronglyAdapted_levyComplexExp θ₁ t)).mul
      (hY_adp.stronglyAdapted_levyComplexExp θ₂ t)
  have hMk_aesm (k : ℕ) (u : ℝ≥0) : AEStronglyMeasurable (Mk k u) P :=
    ((hMk_mart k).stronglyAdapted u).mono (ℱ.le u) |>.aestronglyMeasurable
  have hpair (s t : ℝ≥0) (hst : s ≤ t) :
      Integrable (Mt t) P ∧
      (∀ A, MeasurableSet[ℱ s] A → ∫ ω in A, Mt t ω ∂P = ∫ ω in A, Mt s ω ∂P) := by
    obtain ⟨α₁, hα₁, hUs, hDs⟩ := exists_subseq_stochasticExp_and_drift_tendsto_ae hB hcB
      hHc_bi hH_bi hHc_conv strictMono_id s
    obtain ⟨α₂, hα₂, hUt, hDt⟩ := exists_subseq_stochasticExp_and_drift_tendsto_ae hB hcB
      hHc_bi hH_bi hHc_conv hα₁ t
    let ψ₁ := α₁ ∘ α₂
    have hψ₁ : StrictMono ψ₁ := hα₁.comp hα₂
    obtain ⟨α₃, hα₃, hVs, hGs⟩ := exists_subseq_stochasticExp_and_drift_tendsto_ae hBt hcBt
      hGc_bi hG_bi hGc_conv hψ₁ s
    obtain ⟨α₄, hα₄, hVt, hGt⟩ := exists_subseq_stochasticExp_and_drift_tendsto_ae hBt hcBt
      hGc_bi hG_bi hGc_conv (hψ₁.comp hα₃) t
    let ψ := ψ₁ ∘ α₃ ∘ α₄
    have hlim_of (u : ℝ≥0)
        (hU : ∀ᵐ ω ∂P, Tendsto (fun k ↦ hB.stochasticExp (Hc (ψ k)) u ω) atTop
          (𝓝 (hB.stochasticExp H u ω)))
        (hD : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ r in Ioc 0 u, Hc (ψ k) r ω ∂nnvolume) atTop
          (𝓝 (∫ r in Ioc 0 u, H r ω ∂nnvolume)))
        (hV : ∀ᵐ ω ∂P, Tendsto (fun k ↦ hBt.stochasticExp (Gc (ψ k)) u ω) atTop
          (𝓝 (hBt.stochasticExp G u ω)))
        (hG' : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ r in Ioc 0 u, Gc (ψ k) r ω ∂nnvolume) atTop
          (𝓝 (∫ r in Ioc 0 u, G r ω ∂nnvolume))) :
        ∀ᵐ ω ∂P, Tendsto (fun k ↦ Mk (ψ k) u ω) atTop (𝓝 (Mt u ω)) := by
      filter_upwards [hU, hD, hV, hG'] with ω hUω hDω hVω hGω
      have hE1 : Tendsto (fun k ↦ levyComplexExp θ₁ (Xk (ψ k)) u ω) atTop
          (𝓝 (levyComplexExp θ₁ X u ω)) := by
        simp_rw [levyComplexExp_apply]
        exact (Complex.continuous_exp.tendsto _).comp
          ((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
            (tendsto_const_nhds.sub hDω))).add tendsto_const_nhds)
      have hE2 : Tendsto (fun k ↦ levyComplexExp θ₂ (Yk (ψ k)) u ω) atTop
          (𝓝 (levyComplexExp θ₂ Y u ω)) := by
        simp_rw [levyComplexExp_apply]
        exact (Complex.continuous_exp.tendsto _).comp
          ((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
            (tendsto_const_nhds.sub hGω))).add tendsto_const_nhds)
      exact ((((Complex.continuous_ofReal.tendsto _).comp hUω).mul
        ((Complex.continuous_ofReal.tendsto _).comp hVω)).mul hE1).mul hE2
    have hlim_s := hlim_of s
      (hUs.mono fun _ h ↦ h.comp (hα₂.comp (hα₃.comp hα₄)).tendsto_atTop)
      (hDs.mono fun _ h ↦ h.comp (hα₂.comp (hα₃.comp hα₄)).tendsto_atTop)
      (hVs.mono fun _ h ↦ h.comp hα₄.tendsto_atTop)
      (hGs.mono fun _ h ↦ h.comp hα₄.tendsto_atTop)
    have hlim_t := hlim_of t
      (hUt.mono fun _ h ↦ h.comp (hα₃.comp hα₄).tendsto_atTop)
      (hDt.mono fun _ h ↦ h.comp (hα₃.comp hα₄).tendsto_atTop)
      hVt hGt
    obtain ⟨ht_int, _, ht_set⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (E := ℂ)
      one_lt_two ENNReal.ofReal_ne_top (fun k ↦ hMk_aesm (ψ k) t)
      (fun k ↦ hL2_bound (ψ k) t) hlim_t
    obtain ⟨_, _, hs_set⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (E := ℂ)
      one_lt_two ENNReal.ofReal_ne_top (fun k ↦ hMk_aesm (ψ k) s)
      (fun k ↦ hL2_bound (ψ k) s) hlim_s
    refine ⟨ht_int, fun A hA ↦ tendsto_nhds_unique (ht_set A) ((hs_set A).congr fun k ↦ ?_)⟩
    exact (hMk_mart (ψ k)).setIntegral_eq hst hA
  refine ⟨hadp_Mt, fun s t hst ↦ ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hpair t t le_rfl).1
    (fun A _ _ ↦ (hpair s s le_rfl).1.integrableOn)
    (fun A hA _ ↦ ((hpair s t hst).2 A hA).symm)
    (hadp_Mt s).aestronglyMeasurable).symm

/-! ### 3. Scheffé Set-Integral Convergence and Stopping Helpers -/

/-- Scheffé-type set-integral convergence for complex-valued sequences dominated by nonnegative
functions converging a.e. with equal integrals. -/
theorem tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ℕ → Ω → ℂ} {g : Ω → ℂ}
    {u : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hf_sm : ∀ n, AEStronglyMeasurable (f n) P) (hg_sm : AEStronglyMeasurable g P)
    (hu_int : ∀ n, Integrable (u n) P) (hv_int : Integrable v P)
    (hu_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ u n ω) (hv_nn : ∀ᵐ ω ∂P, 0 ≤ v ω)
    (hf_le : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ u n ω) (hg_le : ∀ᵐ ω ∂P, ‖g ω‖ ≤ v ω)
    (hf_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hu_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (v ω)))
    (hu_eq : ∀ n, ∫ ω, u n ω ∂P = ∫ ω, v ω ∂P) (A : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in A, f n ω ∂P) atTop (𝓝 (∫ ω in A, g ω ∂P)) := by
  have hf_int (n : ℕ) : Integrable (f n) P := (hu_int n).mono' (hf_sm n) (hf_le n)
  have hg_int : Integrable g P := hv_int.mono' hg_sm hg_le
  have hdiff_int (n : ℕ) : Integrable (fun ω ↦ ‖f n ω - g ω‖) P := ((hf_int n).sub hg_int).norm
  have hdom_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ u n ω + v ω - ‖f n ω - g ω‖ := by
    filter_upwards [hf_le n, hg_le] with ω h1 h2
    linarith [norm_sub_le (f n ω) (g ω)]
  have hfatou : ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P) atTop := by
    calc ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae, hu_ae] with ω hfω huω
          have hpt : Tendsto (fun n ↦ ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖)) atTop
              (𝓝 (ENNReal.ofReal (2 * v ω))) := by
            have h1 : Tendsto (fun n ↦ u n ω + v ω - ‖f n ω - g ω‖) atTop (𝓝 (2 * v ω)) := by
              have h2 := (huω.add (tendsto_const_nhds (x := v ω))).sub
                ((hfω.sub (tendsto_const_nhds (x := g ω))).norm)
              simpa only [sub_self, norm_zero, sub_zero, two_mul] using h2
            exact (ENNReal.continuous_ofReal.tendsto _).comp h1
          exact hpt.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦
            ENNReal.measurable_ofReal.comp_aemeasurable
              (((hu_int n).aestronglyMeasurable.add hv_int.aestronglyMeasurable).sub
                (hdiff_int n).aestronglyMeasurable).aemeasurable
  have hreal_liminf : ∀ n, ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P =
      ENNReal.ofReal (2 * ∫ ω, v ω ∂P - ∫ ω, ‖f n ω - g ω‖ ∂P) := fun n ↦ by
    have huv : Integrable (fun ω ↦ u n ω + v ω) P := (hu_int n).add hv_int
    have hdom : Integrable (fun ω ↦ u n ω + v ω - ‖f n ω - g ω‖) P := huv.sub (hdiff_int n)
    rw [← ofReal_integral_eq_lintegral_ofReal hdom (hdom_nn n),
      integral_sub huv (hdiff_int n), integral_add (hu_int n) hv_int, hu_eq n, two_mul]
  have hL1_zero : Tendsto (fun n ↦ ∫ ω, ‖f n ω - g ω‖ ∂P) atTop (𝓝 0) := by
    have hv0 : 0 ≤ ∫ ω, v ω ∂P := integral_nonneg_of_ae hv_nn
    rcases eq_or_lt_of_le hv0 with h0 | hpos
    · have hv_zero : v =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hv_nn hv_int).mp h0.symm
      have hu_zero (n : ℕ) : u n =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hu_nn n) (hu_int n)).mp ((hu_eq n).trans h0.symm)
      refine tendsto_const_nhds.congr fun n ↦ (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hv_zero, hu_zero n, hf_le n, hg_le] with ω hvz huz hfn hgn
      rw [Pi.zero_apply] at hvz huz
      have h1 : f n ω = 0 := norm_le_zero_iff.mp (huz ▸ hfn)
      have h2 : g ω = 0 := norm_le_zero_iff.mp (hvz ▸ hgn)
      simp [h1, h2]
    rw [Metric.tendsto_nhds]; intro ε hε
    have hlt : ENNReal.ofReal (2 * ∫ ω, v ω ∂P - ε) < ENNReal.ofReal (2 * ∫ ω, v ω ∂P) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have h2v_eq : ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P = ENNReal.ofReal (2 * ∫ ω, v ω ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hv_int.const_mul 2)
        (hv_nn.mono fun ω h ↦ show (0 : ℝ) ≤ 2 * v ω by linarith), integral_const_mul]
    rw [h2v_eq] at hfatou
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hfatou)] with n hn
    rw [hreal_liminf n] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_contra hge; push Not at hge
    exact hn.not_ge (ENNReal.ofReal_le_ofReal (by linarith))
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hL1_zero.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, ← integral_sub (hf_int n).integrableOn hg_int.integrableOn]
  calc ‖∫ ω in A, (f n ω - g ω) ∂P‖
      ≤ ∫ ω in A, ‖f n ω - g ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖f n ω - g ω‖ ∂P :=
        setIntegral_le_integral (hdiff_int n) (.of_forall fun _ ↦ norm_nonneg _)
    _ < ε := hn

/-- Truncating an integrand at horizon `T` turns `∫ r in Ioc 0 u, ...` into
`∫ r in Ioc 0 (min u T)`. -/
theorem setIntegral_ite_le_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (T u : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫ r in Ioc 0 u, (if r ≤ T then H r ω else 0) ∂nnvolume) =
      ∫ r in Ioc 0 (min u T), H r ω ∂nnvolume := by
  filter_upwards [hH.ae_integrableOn] with ω hint
  rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := min u T)) (min_le_left u T),
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hint (min u T)).congr_fun
        (fun r hr ↦ (ite_eq_left (hr.2.trans (min_le_right u T))).symm) measurableSet_Ioc)
      ((integrableOn_zero (μ := nnvolume) (s := Ioc (min u T) u)).congr_fun
        (fun r hr ↦ (ite_eq_right fun hrT ↦ hr.1.not_ge (le_min hr.2 hrT)).symm)
        measurableSet_Ioc)]
  have h1 : ∫ r in Ioc 0 (min u T), (if r ≤ T then H r ω else 0) ∂nnvolume =
      ∫ r in Ioc 0 (min u T), H r ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ite_eq_left (hr.2.trans (min_le_right u T))
  have h2 : ∫ r in Ioc (min u T) u, (if r ≤ T then H r ω else 0) ∂nnvolume = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦
      ite_eq_right fun hrT ↦ hr.1.not_ge (le_min hr.2 hrT)
  rw [h1, h2, add_zero]

/-- Monotonicity of quadratic variation under truncation by the minimum of two stopping times. -/
theorem itoQuadVar_ite_le_min_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) {τ₁ τ₂ : Ω → WithTop ℝ≥0}
    (hτ₁ : IsStoppingTime ℱ τ₁) (hτ₂ : IsStoppingTime ℱ τ₂) {M : ℝ}
    (hM : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      itoQuadVar (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ₁ ω' then H t ω' else 0) u ω ≤ M) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      itoQuadVar (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ (τ₁ ⊓ τ₂) ω' then H t ω' else 0) u ω ≤ M := by
  have h1 := hH.ite_le hτ₁
  have h2 := hH.ite_le (hτ₁.min hτ₂)
  filter_upwards [h1.ae_integrableOn_sq, h2.ae_integrableOn_sq, hM] with ω hsq1 hsq2 hMω u
  refine le_trans ?_ (hMω u)
  rw [itoQuadVar_apply, itoQuadVar_apply]
  exact setIntegral_mono_on (hsq2 u) (hsq1 u) measurableSet_Ioc fun s _ ↦ by
    by_cases hs : (s : WithTop ℝ≥0) ≤ (τ₁ ⊓ τ₂) ω
    · rw [ite_eq_left hs, ite_eq_left (hs.trans inf_le_left)]
    · rw [ite_eq_right hs, zero_pow two_ne_zero]; exact sq_nonneg _

end Papers.arxiv_2501_02396
end
