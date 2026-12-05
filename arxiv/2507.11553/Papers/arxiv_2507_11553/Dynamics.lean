module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Firouzi, "Stochastic Dynamics of
   Ripple XRP for Cross-Border Settlement Optimization", arXiv:2507.11553 (v1),
   https://arxiv.org/abs/2507.11553v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11553.Defs
public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.StochasticCalculus.ControlledSDE
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.Process.MarkovChain
public import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Pricing, Volatility, and Regime-Switching Dynamics for XRP

Formalization of jump-diffusion pricing, Heston variance dynamics, and two-state HMM regime
switching under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `isStrongBrownianSDESolution_gbm_drift`, `integral_compoundPoissonJump`,
  `integral_jumpProduct`, `integral_jumpDiffusionPrice`, and `poisson_jump_count_prob`:
  strong `L²` SDE characterization and jump-diffusion expectations.
* `hasDerivAt_hestonExpectedVariance`, `tendsto_hestonExpectedVariance_atTop`, and
  `integral_hestonVarianceSDE_eq`: Heston ODE, mean reversion, and SDE first moment.
* `isStochasticMatrix_regimeTransitionMatrix`, `regimeStationaryPMF`,
  `invariant_toKernel_regimeStationaryPMF`, `markovChainLaw_regimeStationary_map_eval`,
  `map_eq_regimeReturnMixtureMeasure`, `integral_regimeReturnMixtureMeasure`, and
  `calibrated_regimeTransitionMatrix_properties`: HMM chain invariance and return mixtures.
* `exists_nondegenerate_xrp_dynamics_witness`: non-vacuity witness on Wiener path space.

## Source correspondence

* `sn-article.tex` (`arXiv:2507.11553v1`, `\section` `\label{sec3}`):
  * Section 3.1 (`\eqref{eq:xrp-jump}`, `\eqref{eq:xrp-solution}`): jump-diffusion price
    dynamics, Poisson jump probabilities, and conditional/unconditional expectations.
  * Section 3.2: Heston expected variance and variance SDE first moment.
  * Section 3.3 and Appendix A: two-state HMM transition matrix, stationary
    law invariance, regime-switching prices, return mixtures, and calibrated parameters.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real TauCeti TauCeti.Probability
open scoped Topology NNReal ENNReal Matrix

namespace Papers.arxiv_2507_11553

/-! ### Jump-Diffusion Dynamics for XRP Pricing -/

/-- If every realized jump multiplier `Y i` (`i < N`) is positive, then `jumpProduct Y N > 0`. -/
theorem jumpProduct_pos {Y : ℕ → ℝ} {N : ℕ} (hY : ∀ i < N, 0 < Y i) : 0 < jumpProduct Y N :=
  jumpProduct_def Y N ▸ Finset.prod_pos fun i hi ↦ hY i (Finset.mem_range.mp hi)

/-- With zero jump intensity and `N t ω = 0`, `jumpDiffusionPrice` agrees with GBM. -/
theorem jumpDiffusionPrice_eq_gbm_of_zero_jumps {Ω : Type*} (P₀ μ σ κ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hN : N t ω = 0) :
    jumpDiffusionPrice P₀ μ σ 0 κ W N Y t ω =
      TauCeti.Probability.geometricBrownianMotion P₀ μ σ W t ω := by
  simp [jumpDiffusionPrice_def, hN]

/-- When `N t ~ poissonMeasure 0`, `jumpDiffusionPrice` agrees almost surely with GBM. -/
theorem ae_jumpDiffusionPrice_eq_gbm_of_poisson_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (P₀ μ σ κ : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (Y : ℕ → Ω → ℝ) (t : ℝ≥0) (hN : HasLaw (N t) (poissonMeasure 0) P) :
    ∀ᵐ ω ∂P, jumpDiffusionPrice P₀ μ σ 0 κ W N Y t ω =
      TauCeti.Probability.geometricBrownianMotion P₀ μ σ W t ω := by
  have h0 : P {ω | N t ω ≠ 0} = 0 := by
    rw [show {ω | N t ω ≠ 0} = N t ⁻¹' ({0}ᶜ) from rfl,
      ← Measure.map_apply_of_aemeasurable hN.aemeasurable (measurableSet_singleton 0).compl,
      hN.map_eq, TauCeti.Probability.poissonMeasure_zero, Measure.dirac_apply]
    simp
  rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) h0
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact fun hNω ↦ hω (jumpDiffusionPrice_eq_gbm_of_zero_jumps P₀ μ σ κ W N Y t ω hNω)

/-- With `P₀ > 0` and `Y i ω > 0` for `i < N t ω`, `jumpDiffusionPrice` is strictly positive. -/
theorem jumpDiffusionPrice_pos {Ω : Type*} {P₀ : ℝ} (hP₀ : 0 < P₀) (μ σ lam κ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hY : ∀ i < N t ω, 0 < Y i ω) :
    0 < jumpDiffusionPrice P₀ μ σ lam κ W N Y t ω :=
  mul_pos (TauCeti.Probability.geometricBrownianMotion_pos hP₀ _ σ W t ω) (jumpProduct_pos hY)

/-- At `t = 0`, when `W 0 ω = 0` and `N 0 ω = 0`, `jumpDiffusionPrice` equals `P₀`. -/
theorem jumpDiffusionPrice_zero_time {Ω : Type*} (P₀ μ σ lam κ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) (hW : W 0 ω = 0) (hN : N 0 ω = 0) :
    jumpDiffusionPrice P₀ μ σ lam κ W N Y 0 ω = P₀ := by
  simp [jumpDiffusionPrice_def, TauCeti.Probability.geometricBrownianMotion_def, hW, hN]

/-- Multiplicative jump increment when the jump count increases from `N` to `N + 1`. -/
theorem jumpDiffusionPrice_jump_step (G : ℝ) (Y : ℕ → ℝ) (N : ℕ) :
    G * jumpProduct Y (N + 1) =
      G * jumpProduct Y N + (G * jumpProduct Y N) * (Y N - 1) := by rw [jumpProduct_succ]; ring

private theorem isStronglyPredictable_gbm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hWp : IsStronglyPredictable ℱ W)
    (P₀ a σ : ℝ) :
    IsStronglyPredictable ℱ (TauCeti.Probability.geometricBrownianMotion P₀ a σ W) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [show TauCeti.Probability.geometricBrownianMotion P₀ a σ W =
      fun (t : ℝ≥0) ω ↦ P₀ * Real.exp ((a - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω) from
    funext₂ fun t ω ↦ TauCeti.Probability.geometricBrownianMotion_def P₀ a σ W t ω]
  exact (measurable_const.mul (Real.continuous_exp.measurable.comp
    ((measurable_const.mul (NNReal.continuous_coe.measurable.comp
      ℱ.measurable_fst_predictable)).add (measurable_const.mul hWp.measurable)))).stronglyMeasurable

private theorem brownianIntegrable_gbm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W) (P₀ a σ : ℝ) :
    BrownianIntegrable ℱ P (TauCeti.Probability.geometricBrownianMotion P₀ a σ W) := by
  set G := TauCeti.Probability.geometricBrownianMotion P₀ a σ W
  have hG_pred := isStronglyPredictable_gbm hWp P₀ a σ
  refine ⟨hG_pred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← TauCeti.Probability.timeMeasure_def]
  have hmeas : AEStronglyMeasurable (Function.uncurry G)
      ((TauCeti.Probability.timeMeasure T).prod P) :=
    (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  let k : ℝ := 2 * a + 2 * (2 - 1) * σ ^ 2 / 2
  let C : ℝ := P₀ ^ 2 * Real.exp (|k| * (T : ℝ))
  have hbound : ∀ᵐ t ∂(TauCeti.Probability.timeMeasure T),
      (∫⁻ ω, ‖G t ω‖ₑ ^ (2 : ℝ) ∂P) ≤ ENNReal.ofReal C := by
    rw [TauCeti.Probability.timeMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have hmem := hW.toIsPreBrownianReal.memLp_geometricBrownianMotion P₀ a σ t
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hsq : ∫⁻ ω, ‖G t ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, G t ω ^ 2 ∂P) := by
      rw [show (fun ω ↦ ‖G t ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (G t ω ^ 2) from
          funext fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
              sq_abs],
        ← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    rw [hsq, show (∫ ω, G t ω ^ 2 ∂P) = ∫ ω, G t ω ^ (2 : ℝ) ∂P by simp_rw [Real.rpow_two],
      hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion P₀ a σ 2 t]
    simp only [Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self k) t.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) (abs_nonneg k)))) (sq_nonneg P₀))
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt <|
    calc ∫⁻ p, ‖Function.uncurry G p‖ₑ ^ (2 : ℝ) ∂((TauCeti.Probability.timeMeasure T).prod P)
        = ∫⁻ t, (∫⁻ ω, ‖G t ω‖ₑ ^ (2 : ℝ) ∂P) ∂(TauCeti.Probability.timeMeasure T) :=
          lintegral_prod _ (hmeas.eNorm.pow_const 2)
      _ ≤ ∫⁻ _, ENNReal.ofReal C ∂(TauCeti.Probability.timeMeasure T) := lintegral_mono_ae hbound
      _ = ENNReal.ofReal C * (T : ℝ≥0) := by
          rw [lintegral_const, TauCeti.Probability.timeMeasure_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)

/-- With drift `μ + lam * κ` and volatility `σ`, `geometricBrownianMotion P₀ (μ + lam * κ) σ W`
solves the strong `L²` Brownian SDE with initial value `P₀`. -/
theorem isStrongBrownianSDESolution_gbm_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (P₀ μ σ lam κ : ℝ) :
    ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ P₀)
      (fun _ _ x ↦ (μ + lam * κ) * x) (fun _ _ x ↦ σ * x)
      (TauCeti.Probability.geometricBrownianMotion P₀ (μ + lam * κ) σ W) := by
  set a : ℝ := μ + lam * κ
  set G := TauCeti.Probability.geometricBrownianMotion P₀ a σ W
  have hG_bi := brownianIntegrable_gbm hW hWp P₀ a σ
  have hG_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ G t ω) := hc.mono fun ω hω ↦ by
    rw [show (fun (t : ℝ≥0) ↦ G t ω) =
        fun (t : ℝ≥0) ↦ P₀ * Real.exp ((a - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω) from
      funext fun t ↦ TauCeti.Probability.geometricBrownianMotion_def P₀ a σ W t ω]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hω)))
  rw [ProbabilityTheory.isStrongBrownianSDESolution_iff, ProbabilityTheory.isBrownianItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const P₀, hG_bi.const_mul a, hG_bi.const_mul σ,
    hW.adapted.stronglyAdapted_geometricBrownianMotion P₀ a σ, hG_cont, fun t ↦ ?_⟩
  let X : ℝ≥0 → Ω → ℝ := fun s ω ↦ (a - σ ^ 2 / 2) * (s : ℝ) + σ * W s ω
  let f : ℝ → ℝ := fun x ↦ P₀ * Real.exp x
  have hf : ContDiff ℝ 2 f := contDiff_const.mul Real.contDiff_exp
  have hX_ad : Adapted ℱ X := fun s ↦ measurable_const.add (measurable_const.mul (hW.adapted s))
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω) :=
    hc.mono fun _ hω ↦ (continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hω)
  have hσ_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ σ) :=
    ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const σ⟩).locallyBrownianIntegrable
  have hW0 : W 0 =ᵐ[P] 0 := by
    have hlaw := hW.toIsPreBrownianReal.hasLaw_eval 0
    rw [Filter.EventuallyEq, ae_iff, show {ω | ¬ W 0 ω = (0 : Ω → ℝ) ω} = W 0 ⁻¹' ({0}ᶜ) from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0).compl,
      hlaw.map_eq, gaussianReal_zero_var, Measure.dirac_apply]
    simp
  have hloc_one : hW.localItoIntegral (fun _ _ ↦ σ) ≡ᵐ[P] fun s ω ↦ σ * W s ω := by
    have h1 := hW.localItoIntegral_const_mul_indist hc σ ((brownianIntegrable_const_iff (P :=
      P)).mpr ⟨stronglyMeasurable_const, memLp_const (1 : ℝ)⟩).locallyBrownianIntegrable
    filter_upwards [h1, hW.localItoIntegral_one_indist hc] with ω hω1 hω2 s
    rw [show hW.localItoIntegral (fun _ _ ↦ σ) s ω =
        hW.localItoIntegral (fun _ _ ↦ σ * 1) s ω from by simp only [mul_one], hω1 s]
    exact congrArg (σ * ·) (hω2 s)
  have hX_decomp : ∀ᵐ ω ∂P, ∀ s ≤ t, X s ω = X 0 ω + hW.localItoIntegral (fun _ _ ↦ σ) s ω +
      ∫ _ in Set.Iic s, (a - σ ^ 2 / 2) ∂nnvolume := by
    filter_upwards [hW0, hloc_one] with ω hW0ω hlocω s _
    have hW0' : W 0 ω = 0 := hW0ω
    simp only [X, NNReal.coe_zero, mul_zero, hW0', add_zero, zero_add, hlocω s, integral_const,
      measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, nnvolume_Iic,
      ENNReal.coe_toReal, smul_eq_mul]; ring
  have hito := hW.ito_formula_contDiff hc hf hX_ad hX_cont hσ_loc
    (Filter.Eventually.of_forall fun _ ↦ integrableOn_const
      (hs := by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top)) hX_decomp
  have hderiv : ∀ x, deriv f x = f x := fun x ↦ by simp [f]
  have hderiv2 : ∀ x, deriv (deriv f) x = f x := fun x ↦ by rw [funext hderiv, hderiv]
  have hG_f : ∀ s ω, G s ω = f (X s ω) := fun s ω ↦
    TauCeti.Probability.geometricBrownianMotion_def P₀ a σ W s ω
  have hcongr := hW.localItoIntegral_congr_indist hc
    (locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont hσ_loc)
    (hG_bi.const_mul σ).isStronglyPredictable fun _ ↦ hX_cont.mono fun _ hcω ↦
      Filter.Eventually.of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous hcω s, hderiv, ← hG_f s]; ring
  have hito_eq := hW.localItoIntegral_eq_itoIntegral_indist hc (hG_bi.const_mul σ)
  have hG0 := hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero P₀ a σ
  have hIic : nnvolume.restrict (Set.Iic t) = TauCeti.Probability.timeMeasure t := by
    rw [show Set.Iic t = {0} ∪ Set.Ioc 0 t from by ext x; by_cases hx : x = 0 <;> simp [hx],
      Measure.restrict_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioc,
      Measure.restrict_eq_zero.mpr (by simp), zero_add, TauCeti.Probability.timeMeasure_def,
      nnvolume_def]
  filter_upwards [hito, hcongr, hito_eq, hG0] with ω hitoω hcongrω hito_eqω hG0ω
  have hstep := hitoω t le_rfl; have hG0' : G 0 ω = P₀ := hG0ω
  rw [← hG_f t ω, ← hG_f 0 ω, hG0', hcongrω t, hito_eqω t] at hstep
  rw [show ∫ s in Set.Iic t,
        (deriv f (X s ω) * (a - σ ^ 2 / 2) + (1 / 2) * deriv (deriv f) (X s ω) * σ ^ 2) ∂nnvolume =
        ∫ s, a * G s ω ∂(TauCeti.Probability.timeMeasure t) from by
      rw [← hIic]; refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      rw [hderiv, hderiv2, ← hG_f s ω]; ring] at hstep
  linarith

private theorem integrable_of_hasLaw_logNormal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} {μ_J : ℝ} {v_J : ℝ≥0}
    (hZ : HasLaw Z (TauCeti.Probability.logNormalMeasure μ_J v_J) P) : Integrable Z P :=
  (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mp (hZ.map_eq ▸
    (by simpa using TauCeti.Probability.integrable_pow_logNormalMeasure μ_J v_J 1 :
      Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.logNormalMeasure μ_J v_J)))

private theorem integral_eq_of_hasLaw_logNormal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} {μ_J : ℝ} {v_J : ℝ≥0}
    (hZ : HasLaw Z (TauCeti.Probability.logNormalMeasure μ_J v_J) P) :
    ∫ ω, Z ω ∂P = Real.exp (μ_J + (v_J : ℝ) / 2) := by
  rw [(integral_map (f := fun x : ℝ ↦ x) hZ.aemeasurable aestronglyMeasurable_id).symm, hZ.map_eq,
    TauCeti.Probability.integral_id_logNormalMeasure]

/-- If `Z ~ logNormalMeasure μ_J v_J`, then `E[Z - 1] = exp(μ_J + v_J / 2) - 1`. -/
theorem expected_logNormal_jump_excess {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {μ_J : ℝ} {v_J : ℝ≥0}
    (hZ : HasLaw Z (TauCeti.Probability.logNormalMeasure μ_J v_J) P) :
    ∫ ω, (Z ω - 1) ∂P = Real.exp (μ_J + (v_J : ℝ) / 2) - 1 := by
  rw [integral_sub (integrable_of_hasLaw_logNormal hZ) (integrable_const 1), integral_const,
    probReal_univ, one_smul, integral_eq_of_hasLaw_logNormal hZ]

/-- For `n` log-normal jumps `Y i`, `E[∑_{i < n} (Y i - 1)] = n * (exp(μ_J + v_J / 2) - 1)`. -/
theorem integral_compoundPoissonJump_fixed_jumps {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (μ_J : ℝ) (v_J : ℝ≥0) (n : ℕ) (Y : ℕ → Ω → ℝ)
    (hY : ∀ i < n, HasLaw (Y i) (TauCeti.Probability.logNormalMeasure μ_J v_J) P) :
    ∫ ω, compoundPoissonJump (fun i ↦ Y i ω) n ∂P =
      (n : ℝ) * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1) := by
  simp_rw [compoundPoissonJump_def]
  rw [integral_finsetSum (f := fun i ω ↦ Y i ω - 1) _ fun i hi ↦
      (integrable_of_hasLaw_logNormal (hY i (Finset.mem_range.mp hi))).sub (integrable_const 1),
    Finset.sum_congr rfl fun i hi ↦ expected_logNormal_jump_excess (hY i (Finset.mem_range.mp hi)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem measurable_compoundPoissonJump (n : ℕ) :
    Measurable (fun f : ℕ → ℝ ↦ compoundPoissonJump f n) := by
  simp_rw [compoundPoissonJump_def]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).sub measurable_const

private theorem integral_poisson_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : Ω → ℕ} {r : ℝ≥0} (hN : HasLaw N (poissonMeasure r) P) {F : ℕ → Ω → ℝ}
    (hF_int : ∀ n, Integrable (F n) P)
    (hindep : ∀ n, IndepFun (fun ω ↦ ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (N ω)) (F n) P)
    {bound : ℕ → ℝ} (hbound_nn : ∀ n, 0 ≤ bound n) (hF_le : ∀ n, ∫ ω, ‖F n ω‖ ∂P ≤ bound n)
    (hsum : Summable (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial * bound n)) :
    ∫ ω, F (N ω) ω ∂P =
      ∑' n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial * ∫ ω, F n ω ∂P := by
  let ind : ℕ → Ω → ℝ := fun n ω ↦ ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (N ω)
  have hind_nn (n : ℕ) (ω : Ω) : 0 ≤ ind n ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hind_le (n : ℕ) (ω : Ω) : ind n ω ≤ 1 := by
    dsimp only [ind]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hind_meas (n : ℕ) : AEStronglyMeasurable (ind n) P :=
    ((measurable_const.indicator (measurableSet_singleton n)).comp_aemeasurable
      hN.aemeasurable).aestronglyMeasurable
  have hint_ind (n : ℕ) : ∫ ω, ind n ω ∂P = Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial := by
    rw [← integral_map hN.aemeasurable
      (measurable_const.indicator (measurableSet_singleton n)).aestronglyMeasurable,
      hN.map_eq, integral_indicator_const 1 (measurableSet_singleton n), smul_eq_mul, mul_one,
      ProbabilityTheory.poissonMeasure_real_singleton]
  have htsum_ne_top : ∑' n : ℕ, ∫⁻ ω, ‖ind n ω * F n ω‖ₑ ∂P ≠ ∞ := by
    have hterm_le : ∀ n : ℕ, ∫⁻ ω, ‖ind n ω * F n ω‖ₑ ∂P ≤
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial * bound n) := fun n ↦ by
      have hprod_int : Integrable (fun ω ↦ ind n ω * ‖F n ω‖) P :=
        (hF_int n).norm.mono ((hind_meas n).mul (hF_int n).norm.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hind_nn n ω) (norm_nonneg _)),
              norm_norm]
            exact mul_le_of_le_one_left (norm_nonneg _) (hind_le n ω))
      rw [show (fun ω ↦ ‖ind n ω * F n ω‖ₑ) = fun ω ↦ ENNReal.ofReal (ind n ω * ‖F n ω‖) from
          funext fun ω ↦ by
            rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hind_nn n ω),
              Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, ← ENNReal.ofReal_mul (hind_nn n ω)],
        ← ofReal_integral_eq_lintegral_ofReal hprod_int
          (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (hind_nn n ω) (norm_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hind_norm : IndepFun (ind n) (fun ω ↦ ‖F n ω‖) P :=
        (hindep n).comp measurable_id measurable_norm
      rw [hind_norm.integral_fun_mul_eq_mul_integral (hind_meas n)
        (hF_int n).norm.aestronglyMeasurable, hint_ind n]
      exact mul_le_mul_of_nonneg_left (hF_le n) (by positivity)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (by positivity) (hbound_nn n)) hsum]
    exact ENNReal.ofReal_ne_top
  rw [show (fun ω ↦ F (N ω) ω) = fun ω ↦ ∑' n : ℕ, ind n ω * F n ω from funext fun ω ↦ by
      rw [show (fun n : ℕ ↦ ind n ω * F n ω) = fun n ↦ if n = N ω then F (N ω) ω else 0 from
        funext fun n ↦ by by_cases h : n = N ω <;> simp [ind, h, eq_comm], tsum_ite_eq],
    integral_tsum (f := fun n ω ↦ ind n ω * F n ω)
      (fun n ↦ (hind_meas n).mul (hF_int n).aestronglyMeasurable) htsum_ne_top]
  exact tsum_congr fun n ↦ by
    rw [(hindep n).integral_fun_mul_eq_mul_integral (hind_meas n) (hF_int n).aestronglyMeasurable,
      hint_ind n]

/-- For `N t ~ poissonMeasure (lam * t)` independent of `Y`, `E[J_t] = lam * t * κ`. -/
theorem integral_compoundPoissonJump {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (lam : ℝ≥0) (μ_J : ℝ) (v_J : ℝ≥0)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (t : ℝ≥0)
    (hN : HasLaw (N t) (poissonMeasure (lam * t)) P)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.logNormalMeasure μ_J v_J) P)
    (hindep : IndepFun (N t) (fun ω i ↦ Y i ω) P) :
    ∫ ω, compoundPoissonJump (fun i ↦ Y i ω) (N t ω) ∂P =
      (lam : ℝ) * (t : ℝ) * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1) := by
  set r : ℝ≥0 := lam * t
  let J : ℕ → Ω → ℝ := fun n ω ↦ compoundPoissonJump (fun i ↦ Y i ω) n
  have hJ_int (n : ℕ) : Integrable (J n) P := by
    simp_rw [J, compoundPoissonJump_def]
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_of_hasLaw_logNormal (hY i)).sub (integrable_const 1)
  let M : ℝ := (∫ x, ‖x‖ ∂(TauCeti.Probability.logNormalMeasure μ_J v_J)) + 1
  have hJnorm (n : ℕ) : ∫ ω, ‖J n ω‖ ∂P ≤ (n : ℝ) * M := by
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range n, (‖Y i ω‖ + 1)) P :=
      integrable_finsetSum _ fun i _ ↦
        (integrable_of_hasLaw_logNormal (hY i)).norm.add (integrable_const 1)
    calc ∫ ω, ‖J n ω‖ ∂P ≤ ∫ ω, ∑ i ∈ Finset.range n, (‖Y i ω‖ + 1) ∂P :=
          integral_mono (hJ_int n).norm hsum_int fun ω ↦ by
            dsimp only [J]; rw [compoundPoissonJump_def]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
              (norm_sub_le (Y i ω) 1).trans (by norm_num))
      _ = ∑ i ∈ Finset.range n, ∫ ω, (‖Y i ω‖ + 1) ∂P :=
          integral_finsetSum _ fun i _ ↦
            (integrable_of_hasLaw_logNormal (hY i)).norm.add (integrable_const 1)
      _ = (n : ℝ) * M := by
          rw [Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_add (integrable_of_hasLaw_logNormal (hY i)).norm (integrable_const 1),
              (integral_map (f := fun x : ℝ ↦ ‖x‖) (hY i).aemeasurable
                continuous_norm.aestronglyMeasurable).symm, (hY i).map_eq, integral_const,
              probReal_univ, smul_eq_mul, mul_one], Finset.sum_const, Finset.card_range,
                nsmul_eq_mul]
  have hsum_nat :
      Summable (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial * (n : ℝ)) := by
    have h : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
    simpa [Real.norm_natCast] using ProbabilityTheory.integrable_poissonMeasure_iff.mp h
  rw [show (fun ω ↦ compoundPoissonJump (fun i ↦ Y i ω) (N t ω)) = fun ω ↦ J (N t ω) ω from rfl,
    integral_poisson_decomp hN hJ_int (fun n ↦ hindep.comp
      (measurable_const.indicator (measurableSet_singleton n)) (measurable_compoundPoissonJump n))
      (fun _ ↦ by positivity) hJnorm (by simpa [mul_assoc] using hsum_nat.mul_right M)]
  simp_rw [J, integral_compoundPoissonJump_fixed_jumps μ_J v_J _ Y fun _ _ ↦ hY _, ← mul_assoc]
  rw [tsum_mul_right, show ∑' n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial * (n : ℝ) = r
      from by
    simpa [smul_eq_mul] using (ProbabilityTheory.integral_poissonMeasure r
      (fun n : ℕ ↦ (n : ℝ))).symm.trans (TauCeti.Probability.integral_natCast_poissonMeasure r),
    NNReal.coe_mul]

/-- Under `N ~ poissonMeasure r`, the zero-jump probability is `P(N = 0) = exp(-r)`. -/
theorem poisson_jump_count_zero_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : Ω → ℕ} {r : ℝ≥0} (hN : HasLaw N (poissonMeasure r) P) :
    P.real {ω | N ω = 0} = Real.exp (-(r : ℝ)) := by
  rw [measureReal_def, show {ω | N ω = 0} = N ⁻¹' {0} from rfl,
    ← Measure.map_apply_of_aemeasurable hN.aemeasurable (measurableSet_singleton 0), hN.map_eq,
    ← measureReal_def, TauCeti.Probability.poissonMeasure_real_singleton_zero]

/-- Under `N ~ poissonMeasure r`, `P(N = n) = exp(-r) * r ^ n / n!`. -/
theorem poisson_jump_count_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : Ω → ℕ} {r : ℝ≥0} (hN : HasLaw N (poissonMeasure r) P) (n : ℕ) :
    P.real {ω | N ω = n} = Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial := by
  rw [measureReal_def, show {ω | N ω = n} = N ⁻¹' {n} from rfl,
    ← Measure.map_apply_of_aemeasurable hN.aemeasurable (measurableSet_singleton n), hN.map_eq,
    ← measureReal_def, ProbabilityTheory.poissonMeasure_real_singleton]

/-- Expectation of `G_t * jumpProduct Y n` for `n` independent log-normal jumps and
geometric Brownian motion `G_t` with drift `μ + lam * (exp(μ_J + v_J / 2) - 1)`. -/
theorem integral_jumpDiffusionPrice_fixed_jumps {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (P₀ μ σ lam : ℝ) (μ_J : ℝ) (v_J : ℝ≥0)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (t : ℝ≥0) (n : ℕ) (Y : ℕ → Ω → ℝ)
    (hY : ∀ i < n, HasLaw (Y i) (TauCeti.Probability.logNormalMeasure μ_J v_J) P)
    (hindep : iIndepFun
      (fun o : Option (Fin n) ↦
        Option.elim o
          (TauCeti.Probability.geometricBrownianMotion P₀
            (μ + lam * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1)) σ W t)
          (fun i : Fin n ↦ Y i)) P) :
    ∫ ω, TauCeti.Probability.geometricBrownianMotion P₀
          (μ + lam * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1)) σ W t ω *
        jumpProduct (fun i ↦ Y i ω) n ∂P =
      P₀ * Real.exp ((μ + lam * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1)) * (t : ℝ)) *
        (Real.exp (μ_J + (v_J : ℝ) / 2)) ^ n := by
  set κ := Real.exp (μ_J + (v_J : ℝ) / 2) - 1
  set G := TauCeti.Probability.geometricBrownianMotion P₀ (μ + lam * κ) σ W t
  let X : Option (Fin n) → Ω → ℝ := fun o ↦ Option.elim o G (fun i : Fin n ↦ Y i)
  have hX_meas : ∀ o : Option (Fin n), AEStronglyMeasurable (X o) P := fun o ↦ match o with
    | none => (hW.integrable_geometricBrownianMotion P₀ (μ + lam * κ) σ t).aestronglyMeasurable
    | some i => (hY i.1 i.2).aemeasurable.aestronglyMeasurable
  rw [show (fun ω ↦ G ω * jumpProduct (fun i ↦ Y i ω) n) = fun ω ↦ ∏ o : Option (Fin n), X o ω
      from funext fun ω ↦ by
        rw [Fintype.prod_option, jumpProduct_def]; simp only [X, Option.elim_none, Option.elim_some]
        congr 1; exact (Fin.prod_univ_eq_prod_range (fun i ↦ Y i ω) n).symm,
    hindep.integral_fun_prod_eq_prod_integral hX_meas, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some]
  rw [hW.integral_geometricBrownianMotion P₀ (μ + lam * κ) σ t,
    Finset.prod_congr rfl fun i _ ↦ integral_eq_of_hasLaw_logNormal (hY i.1 i.2),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem measurable_jumpProduct (n : ℕ) :
    Measurable (fun f : ℕ → ℝ ↦ jumpProduct f n) := by
  simp_rw [jumpProduct_def]; exact Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i

private theorem integrable_jumpProduct_fixed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (μ_J : ℝ) (v_J : ℝ≥0) (Y : ℕ → Ω → ℝ)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.logNormalMeasure μ_J v_J) P)
    (hY_indep : iIndepFun Y P) (n : ℕ) :
    Integrable (fun ω ↦ jumpProduct (fun i ↦ Y i ω) n) P := by
  induction n with
  | zero => have := hY_indep.isProbabilityMeasure; simp [jumpProduct_zero]
  | succ n ih =>
    have ih' : Integrable (∏ j ∈ Finset.range n, Y j) P := by
      convert ih using 1; ext ω; simp [Finset.prod_apply, jumpProduct_def]
    rw [show (fun ω ↦ jumpProduct (fun i ↦ Y i ω) (n + 1)) =
        (∏ i ∈ Finset.range n, Y i) * Y n by ext ω; simp [jumpProduct_succ, jumpProduct_def]]
    exact (hY_indep.indepFun_prod_range_succ₀ (fun i ↦ (hY i).aemeasurable) n).integrable_mul
      ih' (integrable_of_hasLaw_logNormal (hY n))

/-- For `N_count ~ poissonMeasure r` independent of i.i.d. log-normal `Y i`,
`E[jumpProduct Y N_count] = exp(r * (exp(μ_J + v_J / 2) - 1))`. -/
theorem integral_jumpProduct {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (r : ℝ≥0) (μ_J : ℝ) (v_J : ℝ≥0)
    (N_count : Ω → ℕ) (Y : ℕ → Ω → ℝ) (hN : HasLaw N_count (poissonMeasure r) P)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.logNormalMeasure μ_J v_J) P)
    (hY_indep : iIndepFun Y P) (hindep : IndepFun N_count (fun ω i ↦ Y i ω) P) :
    ∫ ω, jumpProduct (fun i ↦ Y i ω) (N_count ω) ∂P =
      Real.exp ((r : ℝ) * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1)) := by
  set z : ℝ := Real.exp (μ_J + (v_J : ℝ) / 2)
  let M : ℕ → Ω → ℝ := fun n ω ↦ jumpProduct (fun i ↦ Y i ω) n
  have hM_int_val (n : ℕ) : ∫ ω, M n ω ∂P = z ^ n := by
    rw [show (fun ω ↦ M n ω) = fun ω ↦ ∏ i : Fin n, Y i.1 ω from
        funext fun ω ↦ (Fin.prod_univ_eq_prod_range (fun i ↦ Y i ω) n).symm,
      (hY_indep.precomp Fin.val_injective).integral_fun_prod_eq_prod_integral
        fun i ↦ (hY i.1).aemeasurable.aestronglyMeasurable,
      Finset.prod_congr rfl fun i _ ↦ integral_eq_of_hasLaw_logNormal (hY i.1),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hY_pos : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 < Y i ω := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (hY i).aemeasurable (by rw [(hY i).map_eq]; exact ae_pos_logNormalMeasure μ_J v_J)
  have hM_norm_val (n : ℕ) : ∫ ω, ‖M n ω‖ ∂P = z ^ n := by
    rw [integral_congr_ae (hY_pos.mono fun ω hω ↦ Real.norm_of_nonneg
      (jumpProduct_pos fun i _ ↦ hω i).le), hM_int_val n]
  have hhasSum := TauCeti.Probability.hasSum_pow_poissonMeasure r z
  rw [show (fun ω ↦ jumpProduct (fun i ↦ Y i ω) (N_count ω)) = fun ω ↦ M (N_count ω) ω from rfl,
    integral_poisson_decomp hN (integrable_jumpProduct_fixed μ_J v_J Y hY hY_indep)
      (fun n ↦ hindep.comp (measurable_const.indicator (measurableSet_singleton n))
        (measurable_jumpProduct n))
      (fun _ ↦ by positivity) (fun n ↦ (hM_norm_val n).le) hhasSum.summable,
    tsum_congr fun n ↦ by rw [hM_int_val n], hhasSum.tsum_eq, mul_comm (z - 1)]

/-- Unconditional mean spot price `E[jumpDiffusionPrice] = P₀ * exp((μ + 2 * lam * κ) * t)`
under `κ = exp(μ_J + v_J / 2) - 1` and the stated independence hypotheses. -/
theorem integral_jumpDiffusionPrice {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (P₀ μ σ : ℝ) (lam : ℝ≥0) (κ μ_J : ℝ) (v_J : ℝ≥0)
    (hκ : κ = Real.exp (μ_J + (v_J : ℝ) / 2) - 1)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (t : ℝ≥0) (hN : HasLaw (N t) (poissonMeasure (lam * t)) P)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.logNormalMeasure μ_J v_J) P)
    (hY_indep : iIndepFun Y P) (hindep_NY : IndepFun (N t) (fun ω i ↦ Y i ω) P)
    (hindep_WJ : IndepFun (W t) (fun ω ↦ jumpProduct (fun i ↦ Y i ω) (N t ω)) P) :
    ∫ ω, jumpDiffusionPrice P₀ μ σ lam κ W N Y t ω ∂P =
      P₀ * Real.exp ((μ + 2 * (lam : ℝ) * κ) * (t : ℝ)) := by
  simp_rw [jumpDiffusionPrice_def]
  set G : Ω → ℝ := TauCeti.Probability.geometricBrownianMotion P₀ (μ + (lam : ℝ) * κ) σ W t
  set JP : Ω → ℝ := fun ω ↦ jumpProduct (fun i ↦ Y i ω) (N t ω)
  have hindep_GJ : IndepFun G JP P := by
    rw [show G = (fun w : ℝ ↦ P₀ * Real.exp ((μ + (lam : ℝ) * κ - σ ^ 2 / 2) * (t : ℝ) + σ * w)) ∘
      W t from funext fun ω ↦ TauCeti.Probability.geometricBrownianMotion_def P₀ _ σ W t ω]
    exact hindep_WJ.comp (by fun_prop) measurable_id
  have hJP_meas : AEStronglyMeasurable JP P :=
    ((measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) ↦ jumpProduct p.2 p.1)
        measurable_jumpProduct).comp_aemeasurable (hN.aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr fun i ↦ (hY i).aemeasurable))).aestronglyMeasurable
  rw [hindep_GJ.integral_fun_mul_eq_mul_integral
      (hW.integrable_geometricBrownianMotion P₀ (μ + (lam : ℝ) * κ) σ t).aestronglyMeasurable
      hJP_meas,
    hW.integral_geometricBrownianMotion P₀ (μ + (lam : ℝ) * κ) σ t,
    integral_jumpProduct (lam * t) μ_J v_J (N t) Y hN hY hY_indep hindep_NY,
    ← hκ, NNReal.coe_mul, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-! ### Stochastic Volatility with Heston Dynamics -/

/-- At `t = 0`, `hestonExpectedVariance ω θ σ₀Sq 0` equals `σ₀Sq`. -/
@[simp] theorem hestonExpectedVariance_zero (ω θ σ₀Sq : ℝ) :
    hestonExpectedVariance ω θ σ₀Sq 0 = σ₀Sq := by
  simp only [hestonExpectedVariance_def, mul_zero, Real.exp_zero, mul_one]; ring

/-- When `σ₀Sq = ω`, `hestonExpectedVariance ω θ ω t` stays constant at `ω`. -/
@[simp] theorem hestonExpectedVariance_self (ω θ t : ℝ) : hestonExpectedVariance ω θ ω t = ω := by
  simp only [hestonExpectedVariance_def, sub_self, zero_mul, add_zero]

/-- The Heston expected variance satisfies `(d/dt) v(t) = θ * (ω - v(t))`. -/
theorem hasDerivAt_hestonExpectedVariance (ω θ σ₀Sq t : ℝ) :
    HasDerivAt (hestonExpectedVariance ω θ σ₀Sq)
      (θ * (ω - hestonExpectedVariance ω θ σ₀Sq t)) t :=
  (((Real.hasDerivAt_exp (-θ * t)).comp t ((hasDerivAt_id t).const_mul (-θ))).const_mul
    (σ₀Sq - ω) |>.const_add ω).congr_deriv (by simp only [hestonExpectedVariance_def]; ring)

/-- For `ω > 0`, `θ > 0`, `σ₀Sq ≥ 0`, and `t > 0`, `hestonExpectedVariance ω θ σ₀Sq t > 0`. -/
theorem hestonExpectedVariance_pos {ω θ σ₀Sq t : ℝ} (hω : 0 < ω) (hθ : 0 < θ)
    (hσ₀ : 0 ≤ σ₀Sq) (ht : 0 < t) : 0 < hestonExpectedVariance ω θ σ₀Sq t := by
  rw [hestonExpectedVariance_def]
  have := Real.exp_lt_one_iff.mpr (by nlinarith : -θ * t < 0)
  have := Real.exp_pos (-θ * t); nlinarith

/-- As `t → ∞` with `θ > 0`, `hestonExpectedVariance ω θ σ₀Sq t → ω`. -/
theorem tendsto_hestonExpectedVariance_atTop {ω θ σ₀Sq : ℝ} (hθ : 0 < θ) :
    Tendsto (hestonExpectedVariance ω θ σ₀Sq) atTop (𝓝 ω) := by
  rw [show hestonExpectedVariance ω θ σ₀Sq = fun t ↦ ω + (σ₀Sq - ω) * Real.exp (-θ * t) from
    funext (hestonExpectedVariance_def ω θ σ₀Sq),
    show (𝓝 ω : Filter ℝ) = 𝓝 (ω + (σ₀Sq - ω) * 0) by simp]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ) tendsto_id)))

/-- First moment of the Heston variance SDE: `E[V t] = hestonExpectedVariance ω θ σ₀Sq t`. -/
theorem integral_hestonVarianceSDE_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsFilteredPreBrownianReal ℱ Z P) (hc : ∀ᵐ x ∂P, Continuous (fun t ↦ Z t x))
    (ω θ σ₀Sq ξ : ℝ) (V : ℝ≥0 → Ω → ℝ)
    (hV : ProbabilityTheory.IsStrongBrownianSDESolution hZ (fun _ ↦ σ₀Sq)
      (fun _ _ v ↦ θ * (ω - v)) (fun _ _ v ↦ ξ * √v) V) (t : ℝ≥0) :
    ∫ x, V t x ∂P = hestonExpectedVariance ω θ σ₀Sq t := by
  have h0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have h1 : IsBrownianItoProcess hZ (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ))
      (fun _ _ ↦ (1 : ℝ)) := by
    rw [ProbabilityTheory.isBrownianItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const 1, h0, h0, fun _ ↦ stronglyMeasurable_const,
      Filter.Eventually.of_forall fun _ ↦ continuous_const, fun s ↦ ?_⟩
    filter_upwards [(hZ.itoIntegral_zero_indist hc).ae_eq_eval s] with ω hω
    have hzero : hZ.itoIntegral (fun _ _ ↦ (0 : ℝ)) s ω = 0 := hω
    simp [hzero]
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r ↦ Real.exp (θ * r)) (θ * Real.exp (θ * s)) (Set.Icc (0 : ℝ) t) s :=
    fun s _ ↦ ((((hasDerivAt_id' s).const_mul θ).exp).congr_deriv (by ring)).hasDerivWithinAt
  have hf' : ContinuousOn (fun s ↦ θ * Real.exp (θ * s)) (Set.Icc (0 : ℝ) t) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hibp := hV.isBrownianItoProcess.integral_mul_det_eq hc h1 t hf hf'
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, integral_const, probReal_univ,
    smul_eq_mul, add_zero] at hibp
  have hsec (u : ℝ≥0) : ∫ x, θ * (ω - V u x) ∂P = θ * ω - θ * ∫ x, V u x ∂P := by
    rw [show (fun x ↦ θ * (ω - V u x)) = fun x ↦ θ * ω - θ * V u x by ext x; ring,
      integral_sub (integrable_const _) (((hV.memLp hc u).integrable one_le_two).const_mul θ),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s : ℝ ↦ θ * ω * Real.exp (θ * s))
      (fun s _ ↦ by simp only [zero_add]; rw [hsec s.toNNReal]; ring),
    ← intervalIntegral.integral_of_le t.coe_nonneg] at hibp
  rw [show ∫ s in (0 : ℝ)..t, θ * ω * Real.exp (θ * s) = ω * Real.exp (θ * (t : ℝ)) - ω from by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ ω * Real.exp (θ * r)) (θ * ω * Real.exp (θ * s)) s :=
      fun s _ ↦ ((((hasDerivAt_id' s).const_mul θ).exp).const_mul ω).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t)]
    simp] at hibp
  rw [hestonExpectedVariance_def, neg_mul, Real.exp_neg]
  have hlin : Real.exp (θ * (t : ℝ)) * ∫ x, V t x ∂P =
      Real.exp (θ * (t : ℝ)) * ω + (σ₀Sq - ω) := by linarith
  field_simp [(Real.exp_pos (θ * (t : ℝ))).ne']; linarith

/-! ### Regime Switching via Hidden Markov Models -/

/-- When `0 ≤ p₁₂ ≤ 1` and `0 ≤ p₂₁ ≤ 1`, `regimeTransitionMatrix p₁₂ p₂₁` is stochastic. -/
theorem isStochasticMatrix_regimeTransitionMatrix {p₁₂ p₂₁ : ℝ}
    (hp₁₂₀ : 0 ≤ p₁₂) (hp₁₂₁ : p₁₂ ≤ 1) (hp₂₁₀ : 0 ≤ p₂₁) (hp₂₁₁ : p₂₁ ≤ 1) :
    ProbabilityTheory.IsStochasticMatrix (regimeTransitionMatrix p₁₂ p₂₁) :=
  (ProbabilityTheory.isStochasticMatrix_iff _).mpr
    ⟨fun r₁ r₂ ↦ by cases r₁ <;> cases r₂ <;> simp <;> linarith,
      fun r₁ ↦ by rw [sum_regime]; cases r₁ <;> simp⟩

/-- Each entry of `regimeStationaryDist` is nonnegative when `0 ≤ p₁₂` and `0 ≤ p₂₁`. -/
theorem regimeStationaryDist_nonneg {p₁₂ p₂₁ : ℝ} (hp₁₂ : 0 ≤ p₁₂) (hp₂₁ : 0 ≤ p₂₁)
    (r : Regime) : 0 ≤ regimeStationaryDist p₁₂ p₂₁ r := by
  cases r <;> simp only [regimeStationaryDist_stable, regimeStationaryDist_volatile] <;> positivity

/-- The stationary distribution probabilities sum to `1` whenever `p₁₂ + p₂₁ ≠ 0`. -/
theorem regimeStationaryDist_sum_one {p₁₂ p₂₁ : ℝ} (hsum : p₁₂ + p₂₁ ≠ 0) :
    ∑ r : Regime, regimeStationaryDist p₁₂ p₂₁ r = 1 := by
  rw [sum_regime, regimeStationaryDist_stable, regimeStationaryDist_volatile,
    ← add_div, add_comm p₂₁ p₁₂, div_self hsum]

/-- Invariance of `regimeStationaryDist` under `regimeTransitionMatrix` (`π Π = π`). -/
theorem regimeStationaryDist_vecMul_eq {p₁₂ p₂₁ : ℝ} (hsum : p₁₂ + p₂₁ ≠ 0) :
    Matrix.vecMul (regimeStationaryDist p₁₂ p₂₁) (regimeTransitionMatrix p₁₂ p₂₁) =
      regimeStationaryDist p₁₂ p₂₁ := by
  ext r; simp only [Matrix.vecMul, dotProduct, sum_regime]
  cases r <;> simp only [regimeStationaryDist_stable, regimeStationaryDist_volatile,
    regimeTransitionMatrix_stable_stable, regimeTransitionMatrix_stable_volatile,
    regimeTransitionMatrix_volatile_stable, regimeTransitionMatrix_volatile_volatile] <;>
    · field_simp; ring

/-- Row-stochastic `ℝ≥0` matrix packaging `regimeTransitionMatrix p₁₂ p₂₁`. -/
def regimeRowStochasticMatrix {p₁₂ p₂₁ : ℝ}
    (hp₁₂₀ : 0 ≤ p₁₂) (hp₁₂₁ : p₁₂ ≤ 1) (hp₂₁₀ : 0 ≤ p₂₁) (hp₂₁₁ : p₂₁ ≤ 1) :
    Matrix.rowStochastic ℝ≥0 Regime :=
  ⟨Matrix.of fun r₁ r₂ ↦ ⟨regimeTransitionMatrix p₁₂ p₂₁ r₁ r₂,
    (isStochasticMatrix_regimeTransitionMatrix hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁).nonneg r₁ r₂⟩, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun r₁ ↦ NNReal.eq ?_⟩
    push_cast; exact (isStochasticMatrix_regimeTransitionMatrix hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁).row_sum r₁⟩

/-- Entry evaluation lemma for `regimeRowStochasticMatrix`. -/
@[simp] theorem regimeRowStochasticMatrix_apply {p₁₂ p₂₁ : ℝ}
    (hp₁₂₀ : 0 ≤ p₁₂) (hp₁₂₁ : p₁₂ ≤ 1) (hp₂₁₀ : 0 ≤ p₂₁) (hp₂₁₁ : p₂₁ ≤ 1) (r₁ r₂ : Regime) :
    ((regimeRowStochasticMatrix hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁).val r₁ r₂ : ℝ) =
      regimeTransitionMatrix p₁₂ p₂₁ r₁ r₂ := by rfl

/-- Stationary `PMF Regime` associated with `regimeStationaryDist p₁₂ p₂₁`. -/
def regimeStationaryPMF {p₁₂ p₂₁ : ℝ}
    (hp₁₂₀ : 0 ≤ p₁₂) (_hp₁₂₁ : p₁₂ ≤ 1) (hp₂₁₀ : 0 ≤ p₂₁) (_hp₂₁₁ : p₂₁ ≤ 1)
    (hsum : 0 < p₁₂ + p₂₁) : PMF Regime :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (regimeStationaryDist p₁₂ p₂₁ r)) (by
    rw [sum_regime, ← ENNReal.ofReal_add (regimeStationaryDist_nonneg hp₁₂₀ hp₂₁₀ .stable)
      (regimeStationaryDist_nonneg hp₁₂₀ hp₂₁₀ .volatile),
      ← sum_regime, regimeStationaryDist_sum_one hsum.ne', ENNReal.ofReal_one])

/-- Evaluation of `regimeStationaryPMF` as an extended nonnegative real. -/
@[simp] theorem regimeStationaryPMF_apply {p₁₂ p₂₁ : ℝ}
    (hp₁₂₀ : 0 ≤ p₁₂) (hp₁₂₁ : p₁₂ ≤ 1) (hp₂₁₀ : 0 ≤ p₂₁) (hp₂₁₁ : p₂₁ ≤ 1)
    (hsum : 0 < p₁₂ + p₂₁) (r : Regime) :
    regimeStationaryPMF hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁ hsum r =
      ENNReal.ofReal (regimeStationaryDist p₁₂ p₂₁ r) := by rfl

/-- Markov kernel invariance of `regimeStationaryPMF.toMeasure` for `regimeRowStochasticMatrix`. -/
theorem invariant_toKernel_regimeStationaryPMF {p₁₂ p₂₁ : ℝ}
    (hp₁₂₀ : 0 ≤ p₁₂) (hp₁₂₁ : p₁₂ ≤ 1) (hp₂₁₀ : 0 ≤ p₂₁) (hp₂₁₁ : p₂₁ ≤ 1)
    (hsum : 0 < p₁₂ + p₂₁) :
    (Matrix.rowStochastic.toKernel
      (regimeRowStochasticMatrix hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁)).Invariant
      (regimeStationaryPMF hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁ hsum).toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext r; push_cast
  have hreal := congrFun (regimeStationaryDist_vecMul_eq hsum.ne') r
  simp only [Matrix.vecMul, dotProduct] at hreal ⊢; push_cast
  simp_rw [regimeStationaryPMF_apply,
    ENNReal.toReal_ofReal (regimeStationaryDist_nonneg hp₁₂₀ hp₂₁₀ _),
      regimeRowStochasticMatrix_apply]
  exact hreal

/-- Every time-`n` marginal of `markovChainLaw` starting at `regimeStationaryPMF` is invariant. -/
theorem markovChainLaw_regimeStationary_map_eval {p₁₂ p₂₁ : ℝ}
    (hp₁₂₀ : 0 ≤ p₁₂) (hp₁₂₁ : p₁₂ ≤ 1) (hp₂₁₀ : 0 ≤ p₂₁) (hp₂₁₁ : p₂₁ ≤ 1)
    (hsum : 0 < p₁₂ + p₂₁) (n : ℕ) :
    (TauCeti.Probability.markovChainLaw
      (regimeStationaryPMF hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁ hsum).toMeasure
      (Matrix.rowStochastic.toKernel
        (regimeRowStochasticMatrix hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁))).map (fun w ↦ w n) =
      (regimeStationaryPMF hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁ hsum).toMeasure := by
  set κ := Matrix.rowStochastic.toKernel (regimeRowStochasticMatrix hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁)
  set μ := (regimeStationaryPMF hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁ hsum).toMeasure
  induction n with
  | zero => exact TauCeti.Probability.markovChainLaw_map_eval_zero (ν := μ) (κ := κ)
  | succ n ih =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ (ν := μ) (κ := κ) n, ih]
    exact invariant_toKernel_regimeStationaryPMF hp₁₂₀ hp₁₂₁ hp₂₁₀ hp₂₁₁ hsum

/-- When `R t ω = r`, `regimeJumpDiffusionPrice` specializes to regime-`r` parameters. -/
theorem regimeJumpDiffusionPrice_const_regime {Ω : Type*} (P₀ : ℝ) (μ σ lam κ : Regime → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (R : ℝ≥0 → Ω → Regime)
    (t : ℝ≥0) (ω : Ω) (r : Regime) (hR : R t ω = r) :
    regimeJumpDiffusionPrice P₀ μ σ lam κ W N Y R t ω =
      jumpDiffusionPrice P₀ (μ r) (σ r) (lam r) (κ r) W N Y t ω :=
  regimeJumpDiffusionPrice_def P₀ μ σ lam κ W N Y R t ω ▸ hR ▸ rfl

/-- Positivity of `regimeJumpDiffusionPrice` for `P₀ > 0` and positive active jump multipliers. -/
theorem regimeJumpDiffusionPrice_pos {Ω : Type*} {P₀ : ℝ} (hP₀ : 0 < P₀)
    (μ σ lam κ : Regime → ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (R : ℝ≥0 → Ω → Regime) (t : ℝ≥0) (ω : Ω) (hY : ∀ i < N t ω, 0 < Y i ω) :
    0 < regimeJumpDiffusionPrice P₀ μ σ lam κ W N Y R t ω :=
  regimeJumpDiffusionPrice_def P₀ μ σ lam κ W N Y R t ω ▸
    jumpDiffusionPrice_pos hP₀ _ _ _ _ W N Y t ω hY

/-- Marginal law of `ret` as `regimeReturnMixtureMeasure` from conditional regime laws. -/
theorem map_eq_regimeReturnMixtureMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {R : Ω → Regime} {ret : Ω → ℝ} (hR : Measurable R) (hret : Measurable ret)
    (w : Regime → ℝ≥0) (μ_r : Regime → ℝ) (v_r : Regime → ℝ≥0)
    (hcond : ∀ r : Regime,
      (P.restrict {ω | R ω = r}).map ret = (w r : ℝ≥0∞) • gaussianReal (μ_r r) (v_r r)) :
    P.map ret = regimeReturnMixtureMeasure w μ_r v_r := by
  have hs : MeasurableSet {ω | R ω = .stable} := (measurableSet_singleton Regime.stable).preimage hR
  have hsc : {ω | R ω = .stable}ᶜ = {ω | R ω = .volatile} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; cases R ω <;> simp
  rw [← Measure.restrict_add_restrict_compl (μ := P) hs, Measure.map_add _ _ hret, hsc,
    hcond .stable, hcond .volatile, regimeReturnMixtureMeasure_def]

/-- Mean of `regimeReturnMixtureMeasure w μ_r v_r` as a `w`-weighted sum of `μ_r`. -/
theorem integral_regimeReturnMixtureMeasure (w : Regime → ℝ≥0) (μ_r : Regime → ℝ)
    (v_r : Regime → ℝ≥0) :
    ∫ x, x ∂(regimeReturnMixtureMeasure w μ_r v_r) =
      (w .stable : ℝ) * μ_r .stable + (w .volatile : ℝ) * μ_r .volatile := by
  have hi : ∀ r : Regime,
    Integrable (fun x : ℝ ↦ x) ((w r : ℝ≥0∞) • gaussianReal (μ_r r) (v_r r)) :=
    fun r ↦ ((memLp_id_gaussianReal 1).integrable le_rfl).smul_measure ENNReal.coe_ne_top
  rw [regimeReturnMixtureMeasure_def, integral_add_measure (hi .stable) (hi .volatile),
    integral_smul_measure, integral_smul_measure, integral_id_gaussianReal,
    integral_id_gaussianReal, ENNReal.coe_toReal, ENNReal.coe_toReal, smul_eq_mul, smul_eq_mul]

/-- When the regime weights sum to `1`, `regimeReturnMixtureMeasure` is a probability measure. -/
theorem isProbabilityMeasure_regimeReturnMixtureMeasure {w : Regime → ℝ≥0}
    (hw : w .stable + w .volatile = 1) (μ_r : Regime → ℝ) (v_r : Regime → ℝ≥0) :
    IsProbabilityMeasure (regimeReturnMixtureMeasure w μ_r v_r) where
  measure_univ := by
    simp only [regimeReturnMixtureMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact_mod_cast hw

/-- Stochasticity and stationary distribution `(2 / 3, 1 / 3)` at `(6 / 100, 12 / 100)`. -/
theorem calibrated_regimeTransitionMatrix_properties :
    ProbabilityTheory.IsStochasticMatrix (regimeTransitionMatrix (6 / 100) (12 / 100)) ∧
      regimeStationaryDist (6 / 100) (12 / 100) .stable = 2 / 3 ∧
      regimeStationaryDist (6 / 100) (12 / 100) .volatile = 1 / 3 :=
  ⟨isStochasticMatrix_regimeTransitionMatrix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), by norm_num [regimeStationaryDist_stable],
    by norm_num [regimeStationaryDist_volatile]⟩

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate model witness on Wiener path space with natural filtration. -/
theorem exists_nondegenerate_xrp_dynamics_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (W : ℝ≥0 → Ω → ℝ)
      (P₀ μ σ lam μ_J : ℝ) (v_J : ℝ≥0) (ω θ ξ p₁₂ p₂₁ : ℝ),
      Nontrivial Ω ∧ IsPreBrownianReal W P ∧
      0 < P₀ ∧ 0 < σ ∧ 0 < lam ∧ 0 < v_J ∧ 0 < ω ∧ 0 < θ ∧ 0 < ξ ∧
      isFellerCondition ω θ ξ ∧ p₁₂ = 6 / 100 ∧ p₂₁ = 12 / 100 ∧
      ProbabilityTheory.IsStochasticMatrix (regimeTransitionMatrix p₁₂ p₂₁) ∧
      0 < ∫ x, TauCeti.Probability.geometricBrownianMotion P₀
        (μ + lam * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1)) σ W 1 x ∂P ∧
      ∃ (ℱ : Filtration ℝ≥0 mΩ) (hW_filt : IsFilteredPreBrownianReal ℱ W P),
        (∀ᵐ x ∂P, Continuous (fun t ↦ W t x)) ∧
        ProbabilityTheory.IsStrongBrownianSDESolution hW_filt (fun _ ↦ P₀)
          (fun _ _ x ↦ (μ + lam * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1)) * x)
          (fun _ _ x ↦ σ * x)
          (TauCeti.Probability.geometricBrownianMotion P₀
            (μ + lam * (Real.exp (μ_J + (v_J : ℝ) / 2) - 1)) σ W) := by
  let ℱ := Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hW_filt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hW_cont : ∀ᵐ x ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t x) :=
    Filter.Eventually.of_forall continuous_gluedWienerProcess
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    gluedWienerProcess, 1, 0, 1, 1, 0, 1, 1, 1, 1, 6 / 100, 12 / 100,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    isPreBrownianReal_gluedWienerProcess, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, by rw [isFellerCondition_def]; norm_num, rfl, rfl,
    isStochasticMatrix_regimeTransitionMatrix (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), by
      rw [isPreBrownianReal_gluedWienerProcess.integral_geometricBrownianMotion]
      exact mul_pos zero_lt_one (Real.exp_pos _),
    ℱ, hW_filt, hW_cont, isStrongBrownianSDESolution_gbm_drift hW_filt
      (StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (hW_filt.adapted t).stronglyMeasurable) continuous_gluedWienerProcess)
      hW_cont 1 0 1 1 (Real.exp (0 + (1 : ℝ≥0) / 2) - 1)⟩

end Papers.arxiv_2507_11553
