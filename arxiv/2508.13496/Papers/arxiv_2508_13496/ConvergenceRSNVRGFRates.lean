module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13496.ConvergenceRSNVRGF
public import Papers.arxiv_2508_13496.ConvergenceRSNVRGFMSE
public import Papers.arxiv_2508_13496.Estimators
public import Papers.arxiv_2508_13496.Smoothing
public import Papers.arxiv_2508_13496.TechnicalLemmas

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# `RS-NVRGF` Convergence Rates, Sample Complexity, and Joint Non-Vacuity

Formalizes Theorem 3 expectation convergence (`rsnvrgf_expectation_convergence`), single-run
high-probability convergence (`rsnvrgf_single_run_high_prob`, `rsnvrgf_const_prob_convergence`),
the logarithmic multi-run booster with `Õ(d^{3/2} δ⁻¹ ε⁻³)` sample complexity and Goldstein
stationarity (`rsnvrgf_boosted_high_prob_sample_complexity`), and the joint intended-domain
non-vacuity witness (`nonvacuityObj`, `nonvacuity_joint_witness`) of Xia, Lin, and Deng
(`arXiv:2508.13496`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti TauCeti.Probability Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Theorem 3 Convergence Rates and Sample Complexity -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 3 (Expectation Guarantee)**: With `K_scale = 1` (`η_k = C(x_k) / √T`), every
iterate satisfies `𝔼 [f_δ(x_k) - f_star] ≤ 2 Δ` and `𝔼 [∑_{k < T} η_k ‖∇f_δ(x_k)‖] ≤ 2 Δ`. -/
theorem rsnvrgf_expectation_convergence (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ f_star : ℝ} {T q : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hmod_pos : ∀ z, 0 < α z + β z δ)
    (hf_lb : ∀ z, f_star ≤ ballSmoothedFun δ f z) {x₀ : E}
    (hx₀ : ballSmoothedFun δ f x₀ - f_star < Δ) :
    let d := Module.finrank ℝ E; let B := rsnvrgfCheckpointBatch d δ T α β
    let b := rsnvrgfMiniBatch q d; let η := rsnvrgfStepSize c δ Δ T 1 α β
    let x := rsnvrgfIter f δ q b B η x₀
    (∀ n ≤ T, ∫ ω, (ballSmoothedFun δ f (x n ω) - f_star) ∂sphereStreamMeasure E ≤ 2 * Δ) ∧
      ∫ ω, (∑ k ∈ Finset.range T, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖)
        ∂sphereStreamMeasure E ≤ 2 * Δ := by
  dsimp only; have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  have hΔ : 0 < Δ := by linarith [hf_lb x₀]
  set d := Module.finrank ℝ E; set B := rsnvrgfCheckpointBatch d δ T α β
  set b := rsnvrgfMiniBatch q d; set η := rsnvrgfStepSize c δ Δ T 1 α β
  set x := rsnvrgfIter f δ q b B η x₀
  have hη_bds := rsnvrgfStepSize_bounds h1 hf hc hδ hΔ hT le_rfl hmod_pos
  have hf_cont := (contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ).continuous
  have hgrad_cont := continuous_gradient_ballSmoothedFun hf hδ
  obtain ⟨hD_int, hD_le⟩ := rsnvrgf_drift_integral_le h1 hf hc hδ hΔ hT hq le_rfl hmod_pos x₀
  refine ⟨fun n hnT ↦ ?_, ?_⟩
  · have hmono := integral_mono
      ((integrable_continuous_iter h1 hf hc hδ hΔ hT le_rfl hmod_pos x₀ hf_cont n
        (q := q) (b := b)).sub (integrable_const f_star))
      ((integrable_const (Δ + Δ / (3 * 1 ^ 2))).add hD_int) fun ω ↦ by
        have htel := rsnvrgf_pointwise_telescoping h1 hf hc hδ hΔ hT le_rfl hmod_pos x₀ hnT ω
          (q := q) (b := b) (B := B)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n,
            η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖ :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη_bds _).1 (norm_nonneg _)
        dsimp only [Pi.add_apply, Pi.sub_apply]; linarith [hx₀]
    dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
    rw [integral_add (integrable_const _) hD_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hmono; linarith
  · have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range T,
        η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) (sphereStreamMeasure E) :=
      integrable_finsetSum _ fun k _ ↦ integrable_continuous_iter h1 hf hc hδ hΔ hT le_rfl
        hmod_pos x₀ ((continuous_rsnvrgfStepSize h1 hf hc hδ hΔ.le hmod_pos
          (T := T) (K_scale := 1)).mul hgrad_cont.norm) k (q := q) (b := b)
    have hmono := integral_mono hsum_int ((integrable_const (Δ + Δ / (3 * 1 ^ 2))).add hD_int)
      fun ω ↦ by
        have htel := rsnvrgf_pointwise_telescoping h1 hf hc hδ hΔ hT le_rfl hmod_pos x₀ le_rfl ω
          (q := q) (b := b) (B := B)
        have hflb := hf_lb (x T ω)
        dsimp only [Pi.add_apply]; linarith
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_const _) hD_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hmono; linarith

/-- **Theorem 3 (Single-Run High-Probability Guarantee, `K_scale = max 1 (1 / (2 p))`)**:
With probability at least `1 - p`, every iterate stays in the `2 Δ`-sublevel set and the weighted
gradient average satisfies `∑ η_k ‖∇f_δ(x_k)‖ / ∑ η_k ≤ 2 Δ K_scale / (C_path √T)`. -/
theorem rsnvrgf_single_run_high_prob (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ f_star p : ℝ} {T q : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1)
    (hmod_pos : ∀ z, 0 < α z + β z δ) (hf_lb : ∀ z, f_star ≤ ballSmoothedFun δ f z) {x₀ : E}
    (hx₀ : ballSmoothedFun δ f x₀ - f_star < Δ) :
    let d := Module.finrank ℝ E; let B := rsnvrgfCheckpointBatch d δ T α β
    let b := rsnvrgfMiniBatch q d; let K_scale := max 1 (1 / (2 * p))
    let η := rsnvrgfStepSize c δ Δ T K_scale α β; let x := rsnvrgfIter f δ q b B η x₀
    let Good : Set (SphereStreamSpace E) := {ω |
      (∀ n ≤ T, ballSmoothedFun δ f (x n ω) - f_star ≤ 2 * Δ) ∧
      let C_path := (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, rsnvrgfStepFactor c δ Δ T α β (x k ω)
      (∑ k ∈ Finset.range T, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) /
        (∑ k ∈ Finset.range T, η (x k ω)) ≤ 2 * Δ * K_scale / (C_path * Real.sqrt T)}
    MeasurableSet Good ∧ 1 - p ≤ (sphereStreamMeasure E).real Good := by
  dsimp only; have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  have hΔ : 0 < Δ := by linarith [hf_lb x₀]
  set d := Module.finrank ℝ E; set B := rsnvrgfCheckpointBatch d δ T α β
  set b := rsnvrgfMiniBatch q d; set K_scale := max 1 (1 / (2 * p))
  have hK1 : 1 ≤ K_scale := le_max_left _ _; have hKp : 1 / (2 * p) ≤ K_scale := le_max_right _ _
  set η := rsnvrgfStepSize c δ Δ T K_scale α β; set x := rsnvrgfIter f δ q b B η x₀
  set m := rsnvrgfEst f δ q b B η x₀
  set D : SphereStreamSpace E → ℝ := fun ω ↦
    ∑ k ∈ Finset.range T, 2 * η (x k ω) * ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖
  have hη_bds := rsnvrgfStepSize_bounds h1 hf hc hδ hΔ hT hK1 hmod_pos
  have hη_meas : Measurable η :=
    (continuous_rsnvrgfStepSize h1 hf hc hδ hΔ.le hmod_pos).measurable
  have hgrad_cont := continuous_gradient_ballSmoothedFun hf hδ
  have hf_cont := (contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ).continuous
  have hx_meas (k : ℕ) : Measurable (x k) :=
    (measurable_rsnvrgfState hf.locallyLipschitz.continuous δ q b
      (measurable_rsnvrgfCheckpointBatch hf d hδ T) hη_meas x₀ k).1.mono
      ((sphereStreamFiltration E).le k) le_rfl
  have hC_meas : Measurable (rsnvrgfStepFactor c δ Δ T α β) :=
    (continuous_rsnvrgfStepFactor hf h1 hc hδ hΔ.le hmod_pos).measurable
  set Good : Set (SphereStreamSpace E) := {ω |
    (∀ n ≤ T, ballSmoothedFun δ f (x n ω) - f_star ≤ 2 * Δ) ∧
    let C_path := (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, rsnvrgfStepFactor c δ Δ T α β (x k ω)
    (∑ k ∈ Finset.range T, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) /
      (∑ k ∈ Finset.range T, η (x k ω)) ≤ 2 * Δ * K_scale / (C_path * Real.sqrt T)}
  have hGood_meas : MeasurableSet Good := by
    have h1_meas : MeasurableSet {ω | ∀ n ≤ T, ballSmoothedFun δ f (x n ω) - f_star ≤ 2 * Δ} := by
      rw [show {ω | ∀ n ≤ T, ballSmoothedFun δ f (x n ω) - f_star ≤ 2 * Δ} =
        ⋂ n ∈ Finset.Iic T, {ω | ballSmoothedFun δ f (x n ω) - f_star ≤ 2 * Δ} by ext; simp]
      exact Finset.measurableSet_biInter _ fun n _ ↦ measurableSet_le
        ((hf_cont.measurable.comp (hx_meas n)).sub measurable_const) measurable_const
    exact h1_meas.inter (measurableSet_le ((Finset.measurable_sum _ fun k _ ↦
      (hη_meas.comp (hx_meas k)).mul (hgrad_cont.measurable.comp (hx_meas k)).norm).div
      (Finset.measurable_sum _ fun k _ ↦ hη_meas.comp (hx_meas k))) (measurable_const.div
      (((Finset.measurable_sum _ fun k _ ↦ hC_meas.comp (hx_meas k)).const_mul _).mul
        measurable_const)))
  obtain ⟨hD_int, hD_le⟩ := rsnvrgf_drift_integral_le h1 hf hc hδ hΔ hT hq hK1 hmod_pos x₀
  have hmarkov : (sphereStreamMeasure E).real {ω | 2 * Δ / 3 ≤ D ω} ≤ p := by
    have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg zero_le_two (hη_bds _).1) (norm_nonneg _)) hD_int (2 * Δ / 3)
    have hK_bound : Δ / (3 * K_scale) ≤ (2 * Δ / 3) * p := by
      have h1' : 1 ≤ 2 * p * K_scale := by have := (div_le_iff₀ (by positivity)).1 hKp; linarith
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [hD_le, show 0 < 2 * Δ / 3 by positivity]
  have hsub : {ω | 2 * Δ / 3 ≤ D ω}ᶜ ⊆ Good := fun ω hω ↦ by
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hω
    have hKsq : Δ / (3 * K_scale ^ 2) ≤ Δ / 3 :=
      div_le_div_of_nonneg_left hΔ.le (by norm_num) (by nlinarith)
    refine ⟨fun n hnT ↦ ?_, ?_⟩
    · have htel := rsnvrgf_pointwise_telescoping h1 hf hc hδ hΔ hT hK1 hmod_pos x₀ hnT ω
        (q := q) (b := b) (B := B)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n,
          η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖ :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη_bds _).1 (norm_nonneg _)
      change ballSmoothedFun δ f (x n ω) + _ ≤ ballSmoothedFun δ f x₀ + D ω + _ at htel; linarith
    · have htel := rsnvrgf_pointwise_telescoping h1 hf hc hδ hΔ hT hK1 hmod_pos x₀ le_rfl ω
        (q := q) (b := b) (B := B)
      change ballSmoothedFun δ f (x T ω) + _ ≤ ballSmoothedFun δ f x₀ + D ω + _ at htel
      have hnum_le : ∑ k ∈ Finset.range T,
          η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤ 2 * Δ := by
        linarith [hf_lb (x T ω)]
      have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.2 (by omega)
      have hden_eq : ∑ k ∈ Finset.range T, η (x k ω) = ((T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
          rsnvrgfStepFactor c δ Δ T α β (x k ω)) * Real.sqrt T / K_scale := by
        simp only [η, rsnvrgfStepSize_apply, div_eq_mul_inv, ← Finset.sum_mul]
        field_simp [hT_pos.ne']; rw [Real.sq_sqrt hT_pos.le]
      have hCp_pos : 0 < (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
          rsnvrgfStepFactor c δ Δ T α β (x k ω) :=
        mul_pos (inv_pos.2 hT_pos) (Finset.sum_pos (fun k _ ↦
          rsnvrgfStepFactor_pos hf h1 hc hδ hΔ hT hmod_pos (x k ω))
          ⟨0, Finset.mem_range.2 (by omega)⟩)
      rw [hden_eq, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le (by positivity))
        (by positivity)
  have hadd := measureReal_add_measureReal_compl (μ := sphereStreamMeasure E) hGood_meas
  have hcompl : (sphereStreamMeasure E).real Goodᶜ ≤ p :=
    (measureReal_mono (compl_subset_compl.2 hsub) (measure_ne_top _ _)).trans
      (by simpa [compl_compl] using hmarkov)
  rw [probReal_univ] at hadd; exact ⟨hGood_meas, by linarith⟩

/-- **Theorem 3 (Constant-Probability `1 / 2` Specialization, `K_scale = 1`)**. -/
theorem rsnvrgf_const_prob_convergence (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ f_star : ℝ} {T q : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hmod_pos : ∀ z, 0 < α z + β z δ)
    (hf_lb : ∀ z, f_star ≤ ballSmoothedFun δ f z) {x₀ : E}
    (hx₀ : ballSmoothedFun δ f x₀ - f_star < Δ) :
    let d := Module.finrank ℝ E; let B := rsnvrgfCheckpointBatch d δ T α β
    let b := rsnvrgfMiniBatch q d; let η := rsnvrgfStepSize c δ Δ T 1 α β
    let x := rsnvrgfIter f δ q b B η x₀
    let Good : Set (SphereStreamSpace E) := {ω |
      (∀ n ≤ T, ballSmoothedFun δ f (x n ω) - f_star ≤ 2 * Δ) ∧
      let C_path := (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, rsnvrgfStepFactor c δ Δ T α β (x k ω)
      (∑ k ∈ Finset.range T, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) /
        (∑ k ∈ Finset.range T, η (x k ω)) ≤ 2 * Δ / (C_path * Real.sqrt T)}
    MeasurableSet Good ∧ (1 / 2 : ℝ) ≤ (sphereStreamMeasure E).real Good := by
  have h := rsnvrgf_single_run_high_prob h1 hf hc hδ hT hq (p := 1 / 2)
    (by norm_num) (by norm_num) hmod_pos hf_lb hx₀
  have hmax : max (1 : ℝ) (1 / (2 * (1 / 2))) = 1 := by norm_num
  simpa only [hmax, mul_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h

/-- Dimension- and radius-independent constant `c₀` for `rsnvrgfSublevelStepLowerBound`. -/
def rsnvrgfScaledConst (c Δ M : ℝ) : ℝ :=
  min Δ (min (Δ / (24 * M)) (min (1 / M) (Real.sqrt (2 * Δ / (3 * c * M)))))

@[simp] theorem rsnvrgfScaledConst_apply (c Δ M : ℝ) : rsnvrgfScaledConst c Δ M =
    min Δ (min (Δ / (24 * M)) (min (1 / M) (Real.sqrt (2 * Δ / (3 * c * M))))) := by rfl

theorem rsnvrgfScaledConst_pos {c Δ M : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hM : 0 < M) :
    0 < rsnvrgfScaledConst c Δ M :=
  lt_min hΔ (lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))))

/-- Maximum subgradient growth modulus `+ 1` on `{z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ}`. -/
def rsnvrgfSublevelMaxMod (f : E → ℝ) (δ f_star Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) : ℝ :=
  sSup ((fun z : E ↦ α z + β z (max (2 * δ) (Δ + δ)) + 1) ''
    {z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ})

@[simp] theorem rsnvrgfSublevelMaxMod_apply (f : E → ℝ) (δ f_star Δ : ℝ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : rsnvrgfSublevelMaxMod f δ f_star Δ α β = sSup ((fun z : E ↦
      α z + β z (max (2 * δ) (Δ + δ)) + 1) '' {z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ}) := by
  rfl

/-- Uniform `Θ(d^{-1/4} δ^{1/2})` step-factor lower bound on the `2 * Δ`-sublevel set. -/
def rsnvrgfSublevelStepLowerBound (f : E → ℝ) (c δ f_star Δ : ℝ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : ℝ :=
  let d := (Module.finrank ℝ E : ℝ); let M := rsnvrgfSublevelMaxMod f δ f_star Δ α β
  let ℓ_max := c * Real.sqrt d * M / δ
  min (Δ * Real.sqrt δ / d ^ (1 / 4 : ℝ)) (min (Δ / (24 * M))
    (min (Real.sqrt δ / (d ^ (1 / 4 : ℝ) * M)) (Real.sqrt (2 * Δ / (3 * ℓ_max)))))

@[simp] theorem rsnvrgfSublevelStepLowerBound_apply (f : E → ℝ) (c δ f_star Δ : ℝ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : rsnvrgfSublevelStepLowerBound f c δ f_star Δ α β =
      let d := (Module.finrank ℝ E : ℝ); let M := rsnvrgfSublevelMaxMod f δ f_star Δ α β
      let ℓ_max := c * Real.sqrt d * M / δ
      min (Δ * Real.sqrt δ / d ^ (1 / 4 : ℝ)) (min (Δ / (24 * M))
        (min (Real.sqrt δ / (d ^ (1 / 4 : ℝ) * M)) (Real.sqrt (2 * Δ / (3 * ℓ_max))))) := by rfl

/-- Explicit `d^{-1/4} δ^{1/2}` lower bound on `rsnvrgfSublevelStepLowerBound`. -/
theorem rsnvrgfScaledConst_le_rsnvrgfSublevelStepLowerBound (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} {c δ f_star Δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hΔ : 0 < Δ) (hM : 0 < rsnvrgfSublevelMaxMod f δ f_star Δ α β) :
    let M := rsnvrgfSublevelMaxMod f δ f_star Δ α β
    (rsnvrgfScaledConst c Δ M / max 1 (Real.sqrt δ)) *
        ((Module.finrank ℝ E : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) ≤
      rsnvrgfSublevelStepLowerBound f c δ f_star Δ α β := by
  dsimp only; set d : ℝ := (Module.finrank ℝ E : ℝ)
  set M := rsnvrgfSublevelMaxMod f δ f_star Δ α β
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h1; have hd_pos : 0 < d := by linarith
  have hsqrt_d_pos := Real.sqrt_pos.2 hd_pos; have hsqrt_δ_pos := Real.sqrt_pos.2 hδ
  have hd4_pos : 0 < d ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hδ_ratio := (div_le_one (by positivity : 0 < max 1 (Real.sqrt δ))).2 (le_max_right _ _)
  have hd_le1 : d ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
  have hd_neg : d ^ (-(1 / 4 : ℝ)) = (d ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hd_pos.le _
  have hc0_div := div_le_self (rsnvrgfScaledConst_pos hc hΔ hM).le (le_max_left 1 (Real.sqrt δ))
  rw [rsnvrgfSublevelStepLowerBound_apply]; dsimp only
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · exact (mul_le_mul_of_nonneg_right (hc0_div.trans (min_le_left _ _)) (by positivity)).trans_eq
      (by rw [hd_neg]; ring)
  · have hmul : d ^ (-(1 / 4 : ℝ)) * (Real.sqrt δ / max 1 (Real.sqrt δ)) ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) hδ_ratio).trans hd_le1
    have hle : rsnvrgfScaledConst c Δ M ≤ Δ / (24 * M) :=
      (min_le_right _ _).trans (min_le_left _ _)
    rw [show (rsnvrgfScaledConst c Δ M / max 1 (Real.sqrt δ)) *
        (d ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) =
      rsnvrgfScaledConst c Δ M * (d ^ (-(1 / 4 : ℝ)) * (Real.sqrt δ / max 1 (Real.sqrt δ))) by
        ring]
    exact (mul_le_mul hle hmul (by positivity) (by positivity)).trans_eq (mul_one _)
  · exact (mul_le_mul_of_nonneg_right (hc0_div.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))) (by positivity)).trans_eq
      (by rw [hd_neg]; ring)
  · have hsqrt_eq : Real.sqrt (2 * Δ / (3 * c * M)) * (d ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) =
        Real.sqrt (2 * Δ / (3 * (c * Real.sqrt d * M / δ))) := by
      have hd_pow : d ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt d))⁻¹ := by
        rw [Real.rpow_neg hd_pos.le, show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
          Real.rpow_mul hd_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      rw [hd_pow, show (Real.sqrt (Real.sqrt d))⁻¹ * Real.sqrt δ = Real.sqrt (δ / Real.sqrt d) by
        rw [Real.sqrt_div hδ.le]; ring, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hc.ne', hM.ne', hsqrt_d_pos.ne', hδ.ne']
    exact (mul_le_mul_of_nonneg_right (hc0_div.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) (by positivity)).trans_eq hsqrt_eq

/-- Uniform positive lower bound on `rsnvrgfStepFactor` and `O(d M^2)` upper bound on
`estimatorSigmaSq` across `{z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ}`. -/
theorem rsnvrgf_sublevel_stepFactor_and_sigma_bounds (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ f_star : ℝ} {x₀ : E}
    (hf : HasSubgradGrowth f α β) (hmod_pos : ∀ z, 0 < α z + β z δ)
    (hlev : IsLevelBounded (ballSmoothedFun δ f)) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hΔ_init : ballSmoothedFun δ f x₀ - f_star ≤ Δ) :
    0 < rsnvrgfSublevelMaxMod f δ f_star Δ α β ∧
      0 < rsnvrgfSublevelStepLowerBound f c δ f_star Δ α β ∧
      ∀ {T : ℕ}, 1 ≤ T → ∀ ⦃z : E⦄, ballSmoothedFun δ f z ≤ f_star + 2 * Δ →
        rsnvrgfSublevelStepLowerBound f c δ f_star Δ α β ≤ rsnvrgfStepFactor c δ Δ T α β z ∧
          estimatorSigmaSq (Module.finrank ℝ E) δ α β z ≤
            16 * Real.sqrt (2 * Real.pi) * (Module.finrank ℝ E : ℝ) *
              (rsnvrgfSublevelMaxMod f δ f_star Δ α β) ^ 2 := by
  set Q : Set E := {z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ}
  have hQ_cpt : IsCompact Q := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ).continuous continuous_const)
    (isLevelBounded_iff.1 hlev _)
  let g_max (z : E) := α z + β z (max (2 * δ) (Δ + δ)) + 1
  have hR_nn : 0 ≤ max (2 * δ) (Δ + δ) := le_trans (by positivity) (le_max_left _ _)
  have hcpt_max : IsCompact (g_max '' Q) := hQ_cpt.image
    ((hf.continuous_alpha.add (hf.continuousOn_beta.comp_continuous
      (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hR_nn⟩)).add continuous_const)
  set M := rsnvrgfSublevelMaxMod f δ f_star Δ α β
  have hM_ge (z : E) (hz : z ∈ Q) : g_max z ≤ M := by
    rw [show M = sSup (g_max '' Q) from rsnvrgfSublevelMaxMod_apply f δ f_star Δ α β]
    exact le_csSup hcpt_max.bddAbove ⟨z, hz, rfl⟩
  have hx₀_ge : 1 ≤ g_max x₀ := by
    dsimp [g_max]; linarith [hf.alpha_nonneg x₀, hf.beta_nonneg x₀ hR_nn]
  have hM_pos : 0 < M :=
    lt_of_lt_of_le zero_lt_one (hx₀_ge.trans (hM_ge x₀ (by rw [mem_ofPred_eq]; linarith)))
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 (by omega)
  have hCQ_pos : 0 < rsnvrgfSublevelStepLowerBound f c δ f_star Δ α β := by
    rw [rsnvrgfSublevelStepLowerBound_apply]; dsimp only
    exact lt_min (by positivity) (lt_min (div_pos hΔ_pos (by positivity))
      (lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))))
  refine ⟨hM_pos, hCQ_pos, fun {T} hT z hzQ ↦ ?_⟩
  have hz_max_le := hM_ge z hzQ; dsimp only [g_max] at hz_max_le
  have hc1_le_M : α z + β z δ + 1 ≤ M := by
    linarith [hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 hR_nn)
      (by linarith [le_max_left (2 * δ) (Δ + δ)])]
  have hc2_le_M : α z + β z (2 * δ) ≤ M := by
    linarith [hf.monotoneOn_beta z (mem_Ici.2 (by positivity)) (mem_Ici.2 hR_nn)
      (le_max_left _ _)]
  set r₁ := Δ / ((α z + β z δ + 1) * Real.sqrt (1 : ℕ))
  have hr₁_nn : 0 ≤ r₁ := by dsimp [r₁]; have := hmod_pos z; positivity
  have hr₁_le_Δ : r₁ ≤ Δ := by
    dsimp [r₁]; rw [Nat.cast_one, Real.sqrt_one, mul_one]
    exact div_le_self hΔ_pos.le (by linarith [hmod_pos z])
  have hcr₁_le_M : α z + β z (δ + r₁) ≤ M := by
    linarith [hf.monotoneOn_beta z (mem_Ici.2 (add_nonneg hδ.le hr₁_nn)) (mem_Ici.2 hR_nn)
      (by linarith [le_max_right (2 * δ) (Δ + δ)])]
  have hmod_r₁_pos : 0 < α z + β z (δ + r₁) := by
    linarith [hmod_pos z, hf.monotoneOn_beta z (mem_Ici.2 hδ.le)
      (mem_Ici.2 (add_nonneg hδ.le hr₁_nn)) (by linarith)]
  have hℓ_pos : 0 < localSmoothness c δ α β z r₁ := by
    rw [localSmoothness_def]
    have : 0 < 2 * α z + β z δ + β z (r₁ + δ) := by
      linarith [hmod_pos z, hf.alpha_nonneg z, hf.beta_nonneg z (add_nonneg hr₁_nn hδ.le)]
    positivity
  have hℓ_le_max : localSmoothness c δ α β z r₁ ≤ c * Real.sqrt (Module.finrank ℝ E) * M / δ := by
    rw [localSmoothness_def]
    have hsum : 2 * α z + β z δ + β z (r₁ + δ) ≤ 2 * M := by rw [add_comm r₁ δ]; linarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
      (by positivity)).trans_eq (by field_simp [hδ.ne'])
  have hstep1 : rsnvrgfSublevelStepLowerBound f c δ f_star Δ α β ≤
      rsnvrgfStepFactor c δ Δ 1 α β z := by
    rw [rsnvrgfSublevelStepLowerBound_apply, rsnvrgfStepFactor_def]; dsimp only
    exact min_le_min le_rfl (min_le_min (div_le_div_of_nonneg_left hΔ_pos.le
        (by linarith [hmod_pos z]) (by linarith))
      (min_le_min (div_le_div_of_nonneg_left (Real.sqrt_nonneg δ) (by positivity)
          (mul_le_mul_of_nonneg_left hcr₁_le_M (by positivity)))
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hℓ_le_max (by norm_num))))))
  refine ⟨hstep1.trans (rsnvrgfStepFactor_one_le hf hc hδ hΔ_pos hT hmod_pos z), ?_⟩
  rw [estimatorSigmaSq_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (hf.alpha_nonneg z)
    (hf.beta_nonneg z (by positivity))) hc2_le_M 2) (by positivity)

/-- **Theorem 3 (Logarithmic `1 - p` Booster, Sample Complexity, and Goldstein Stationarity)**:
For an `(ε, p)`-independent `C_comp > 0` and `R = max 1 ⌈log(1/p)/log 2⌉` runs, the stopped
budget is `Õ(d^{3/2} δ⁻¹ ε⁻³ log(1/p))`, and w.p. `≥ 1 - p` some run succeeds in `Q` with
unstopped `2 * rsnvrgfRunBatches ≤ cap`. -/
theorem rsnvrgf_boosted_high_prob_sample_complexity (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ f_star : ℝ} (hlev : IsLevelBounded (ballSmoothedFun δ f))
    (hc : 1 ≤ c) (hδ : 0 < δ) (hmod_pos : ∀ z, 0 < α z + β z δ)
    (hf_lb : ∀ z, f_star ≤ ballSmoothedFun δ f z) {x₀ : E}
    (hx₀ : ballSmoothedFun δ f x₀ - f_star < Δ) :
    ∃ C_comp > 0, ∀ {ε p : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 → p ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ T q R : ℕ, 1 ≤ T ∧ 1 ≤ q ∧ 1 ≤ R ∧ (R : ℝ) ≤ 1 + Real.log (1 / p) / Real.log 2 ∧
        let d := Module.finrank ℝ E; let B := rsnvrgfCheckpointBatch d δ T α β
        let b := rsnvrgfMiniBatch q d; let η := rsnvrgfStepSize c δ Δ T 1 α β
        let x := rsnvrgfIter f δ q b B η x₀
        let μ_multi := Measure.infinitePi (fun _ : ℕ ↦ sphereStreamMeasure E)
        let cap := C_comp * (max 1 (Real.sqrt δ)) ^ 4 * (d : ℝ) ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 3
        (∀ Ω : ℕ → SphereStreamSpace E,
          2 * ((∑ r ∈ Finset.range R,
            rsnvrgfStoppedRunBatches f δ f_star Δ q b B η x₀ T (Ω r) : ℕ) : ℝ) ≤
            cap * (1 + Real.log (1 / p) / Real.log 2)) ∧
        (1 - p : ℝ) ≤ μ_multi.real {Ω : ℕ → SphereStreamSpace E |
          ∃ r < R, (∀ n ≤ T, ballSmoothedFun δ f (x n (Ω r)) - f_star ≤ 2 * Δ) ∧
            (∃ k < T, ‖gradient (ballSmoothedFun δ f) (x k (Ω r))‖ ≤ ε ∧
              IsApproxGoldsteinStationary f δ ε (x k (Ω r))) ∧
            rsnvrgfStoppedRunBatches f δ f_star Δ q b B η x₀ T (Ω r) =
              rsnvrgfRunBatches f δ q b B η x₀ T (Ω r) ∧
            2 * (rsnvrgfRunBatches f δ q b B η x₀ T (Ω r) : ℝ) ≤ cap} := by
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  have hΔ : 0 < Δ := by linarith [hf_lb x₀]
  obtain ⟨hM_pos, hCQ_pos, hQ_bounds⟩ :=
    rsnvrgf_sublevel_stepFactor_and_sigma_bounds h1 hf hmod_pos hlev hc hδ hΔ hx₀.le
  set M := rsnvrgfSublevelMaxMod f δ f_star Δ α β
  set C_Q := rsnvrgfSublevelStepLowerBound f c δ f_star Δ α β
  set d : ℕ := Module.finrank ℝ E; set dr : ℝ := (d : ℝ)
  have hd1 : (1 : ℝ) ≤ dr := Nat.one_le_cast.2 h1; have hd_pos : 0 < dr := by linarith
  set c₀ := rsnvrgfScaledConst c Δ M
  have hc₀_pos : 0 < c₀ := rsnvrgfScaledConst_pos (zero_lt_one.trans_le hc) hΔ hM_pos
  set A : ℝ := 1152 * Real.sqrt (2 * Real.pi) * M ^ 2; set C_T : ℝ := (2 * Δ / c₀) ^ 2 + 1
  set C_comp : ℝ := 2 * (A * C_T ^ 2 + A * C_T + C_T + 1 + 144 * C_T)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hCT_pos : 0 < C_T := by dsimp [C_T]; positivity
  refine ⟨C_comp, by dsimp [C_comp]; positivity, fun {ε p} hε hp ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε1 : ε ≤ 1 := hε.2
  set T : ℕ := max 1 (Nat.ceil ((2 * Δ / (C_Q * ε)) ^ 2))
  set q : ℕ := max 1 (Nat.ceil ε⁻¹); set R : ℕ := max 1 (Nat.ceil (Real.log (1 / p) / Real.log 2))
  have hT1 : 1 ≤ T := le_max_left _ _; have hq1 : 1 ≤ q := le_max_left _ _
  have hR1 : 1 ≤ R := le_max_left _ _
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.2 hT1; have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.2 hq1
  have hT_eps : 2 * Δ / (C_Q * Real.sqrt T) ≤ ε := by
    have hsqrt : 2 * Δ / (C_Q * ε) ≤ Real.sqrt T := (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
    rw [div_le_iff₀ (by positivity)] at hsqrt ⊢; nlinarith
  have hlog_nn : 0 ≤ Real.log (1 / p) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (one_le_one_div hp.1 hp.2.le)) (Real.log_nonneg one_le_two)
  have hR_le : (R : ℝ) ≤ 1 + Real.log (1 / p) / Real.log 2 := by
    dsimp [R]; push_cast
    exact max_le (by linarith) ((Nat.ceil_lt_add_one hlog_nn).le.trans_eq (by ring))
  set s_δ : ℝ := max 1 (Real.sqrt δ); set U : ℝ := s_δ * dr ^ (1 / 4 : ℝ) * (Real.sqrt δ)⁻¹ * ε⁻¹
  have hsqrt_δ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsδ_ge1 : (1 : ℝ) ≤ s_δ := le_max_left _ _
  have hd_q1 : 1 ≤ dr ^ (1 / 4 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
  have hε_inv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
  have hU_ge1 : 1 ≤ U := by
    have hsδ_ratio : 1 ≤ s_δ * (Real.sqrt δ)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hsqrt_δ_pos]; exact le_max_right _ _
    have h12 : 1 ≤ s_δ * (Real.sqrt δ)⁻¹ * dr ^ (1 / 4 : ℝ) :=
      (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul hsδ_ratio hd_q1 zero_le_one (by positivity))
    exact (one_mul (1 : ℝ)).symm.trans_le
      ((mul_le_mul h12 hε_inv1 zero_le_one (by positivity)).trans_eq (by dsimp [U]; ring))
  have hCQ_lb := rsnvrgfScaledConst_le_rsnvrgfSublevelStepLowerBound h1 (zero_lt_one.trans_le hc)
    hδ hΔ hM_pos
  have hK_eq : (c₀ / s_δ) * (dr ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) * U = c₀ * ε⁻¹ := by
    have hd_mul : dr ^ (-(1 / 4 : ℝ)) * dr ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hd_pos]; norm_num
    rw [show (c₀ / s_δ) * (dr ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) * U = c₀ * (s_δ⁻¹ * s_δ) *
      (dr ^ (-(1 / 4 : ℝ)) * dr ^ (1 / 4 : ℝ)) * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * ε⁻¹ by
        dsimp [U]; ring, inv_mul_cancel₀ (by linarith), hd_mul, mul_inv_cancel₀ hsqrt_δ_pos.ne']
    ring
  have hK_le : 2 * Δ / (C_Q * ε) ≤ (2 * Δ / c₀) * U := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hCQ_lb hε0.le)).trans_eq ?_
    rw [div_eq_iff (by positivity), show (2 * Δ / c₀) * U * ((c₀ / s_δ) *
      (dr ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) * ε) = ((c₀ / s_δ) *
      (dr ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) * U) * (2 * Δ / c₀) * ε by ring, hK_eq]
    field_simp [hc₀_pos.ne', hε0.ne']
  have hT_le : (T : ℝ) ≤ C_T * U ^ 2 := by
    have hT_ceil : (T : ℝ) ≤ (2 * Δ / (C_Q * ε)) ^ 2 + 1 := by
      dsimp [T]; push_cast
      exact max_le (le_add_of_nonneg_left (sq_nonneg _)) (Nat.ceil_lt_add_one (sq_nonneg _)).le
    exact (hT_ceil.trans (add_le_add (pow_le_pow_left₀ (by positivity) hK_le 2)
      (one_le_pow₀ (n := 2) hU_ge1))).trans_eq (by dsimp [C_T]; ring)
  set cap : ℝ := C_comp * s_δ ^ 4 * dr ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 3
  set P : ℝ := s_δ ^ 4 * dr ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 3
  have hs2_le : s_δ ^ 2 ≤ s_δ ^ 4 * δ⁻¹ := by
    have h1_le : 1 ≤ s_δ ^ 2 * δ⁻¹ := (one_le_div hδ).2
      ((Real.sq_sqrt hδ.le).symm.trans_le (pow_le_pow_left₀ hsqrt_δ_pos.le (le_max_right 1 _) 2))
      |>.trans_eq (div_eq_mul_inv _ _)
    exact (mul_one (s_δ ^ 2)).symm.trans_le
      ((mul_le_mul_of_nonneg_left h1_le (by positivity)).trans_eq (by ring))
  have h1_le_P : 1 ≤ P := by
    have hs4 : 1 ≤ s_δ ^ 4 * δ⁻¹ := (one_le_pow₀ hsδ_ge1).trans hs2_le
    have hpe : 1 ≤ dr ^ (3 / 2 : ℝ) * ε⁻¹ ^ 3 := (one_mul (1 : ℝ)).symm.trans_le
      (mul_le_mul (Real.one_le_rpow hd1 (by norm_num)) (one_le_pow₀ hε_inv1) zero_le_one
        (by positivity))
    dsimp [P]; nlinarith
  have hd_q2 : (dr ^ (1 / 4 : ℝ)) ^ 2 = dr ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hs24 : s_δ ^ 2 ≤ s_δ ^ 4 := pow_le_pow_right₀ hsδ_ge1 (by norm_num)
  have hε23 : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 3 := pow_le_pow_right₀ hε_inv1 (by norm_num)
  have hd13 : dr ^ (1 / 2 : ℝ) ≤ dr ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hU4_eq : U ^ 4 * ε * Real.sqrt dr * δ = P := by
    have hd4 : (dr ^ (1 / 4 : ℝ)) ^ 4 = dr := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    have hd32 : dr * Real.sqrt dr = dr ^ (3 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one dr]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; norm_num
    have hδ_inv : ((Real.sqrt δ)⁻¹) ^ 4 * δ = δ⁻¹ := by
      rw [show ((Real.sqrt δ)⁻¹) ^ 4 * δ = (((Real.sqrt δ) ^ 2)⁻¹) ^ 2 * δ by ring,
        Real.sq_sqrt hδ.le]; field_simp [hδ.ne']
    rw [show U ^ 4 * ε * Real.sqrt dr * δ = s_δ ^ 4 * (dr ^ (1 / 4 : ℝ)) ^ 4 * Real.sqrt dr *
      (((Real.sqrt δ)⁻¹) ^ 4 * δ) * (ε⁻¹ ^ 4 * ε) by dsimp [U]; ring, hd4, hδ_inv,
      mul_assoc (s_δ ^ 4) dr (Real.sqrt dr), hd32,
      show ε⁻¹ ^ 4 * ε = ε⁻¹ ^ 3 by field_simp [hε0.ne']]
  have hU2_le : U ^ 2 ≤ P := by
    rw [show U ^ 2 = s_δ ^ 2 * dr ^ (1 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 2 by
      dsimp [U]; rw [mul_pow, mul_pow, mul_pow, hd_q2, inv_pow, Real.sq_sqrt hδ.le]]
    dsimp [P]; gcongr
  have hU2dδ_le : U ^ 2 * Real.sqrt dr * δ ≤ P := by
    have hd_half : dr ^ (1 / 2 : ℝ) * Real.sqrt dr = dr := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; norm_num
    have hd13' : dr ≤ dr ^ (3 / 2 : ℝ) :=
      (Real.rpow_one dr).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
    rw [show U ^ 2 * Real.sqrt dr * δ = s_δ ^ 2 * ((dr ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt dr) *
        (((Real.sqrt δ) ^ 2)⁻¹ * δ) * ε⁻¹ ^ 2 by dsimp [U]; ring, hd_q2, hd_half,
      Real.sq_sqrt hδ.le, inv_mul_cancel₀ hδ.ne', mul_one]
    exact ((mul_le_mul (mul_le_mul hs2_le hd13' (by positivity) (by positivity)) hε23
      (by positivity) (by positivity))).trans_eq (by dsimp [P]; ring)
  have hU2ed_le : U ^ 2 * ε⁻¹ * dr ≤ P := by
    have hd32 : dr ^ (1 / 2 : ℝ) * dr = dr ^ (3 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one dr]; rw [← Real.rpow_add hd_pos]; norm_num
    rw [show U ^ 2 * ε⁻¹ * dr = s_δ ^ 2 * ((dr ^ (1 / 4 : ℝ)) ^ 2 * dr) *
        (((Real.sqrt δ) ^ 2)⁻¹) * (ε⁻¹ ^ 2 * ε⁻¹) by dsimp [U]; ring, hd_q2, hd32,
      Real.sq_sqrt hδ.le, show ε⁻¹ ^ 2 * ε⁻¹ = ε⁻¹ ^ 3 by ring]
    dsimp [P]; gcongr
  set B_max : ℕ := Nat.ceil (A * (T : ℝ) * Real.sqrt dr * δ)
  set B := rsnvrgfCheckpointBatch d δ T α β; set b := rsnvrgfMiniBatch q d
  set η := rsnvrgfStepSize c δ Δ T 1 α β; set x := rsnvrgfIter f δ q b B η x₀
  have hB_sub (z : E) (hz : ballSmoothedFun δ f z ≤ f_star + 2 * Δ) : B z ≤ B_max := by
    dsimp only [B, B_max]; rw [rsnvrgfCheckpointBatch_apply]; refine Nat.ceil_mono ?_
    have hmul : 72 * estimatorSigmaSq d δ α β z * (T : ℝ) * δ ≤ A * (T : ℝ) * dr * δ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hQ_bounds hT1 hz).2 (by norm_num)) (Nat.cast_nonneg T)) hδ.le).trans_eq
        (by dsimp [A]; ring)
    refine (div_le_div_of_nonneg_right hmul (Real.sqrt_nonneg dr)).trans_eq ?_
    field_simp [(Real.sqrt_pos.2 hd_pos).ne']; rw [Real.sq_sqrt hd_pos.le]
  have hrun_cap : 2 * (((T / q + 1) * B_max + T * b : ℕ) : ℝ) ≤ cap := by
    have hBmax_le : (B_max : ℝ) ≤ A * (T : ℝ) * Real.sqrt dr * δ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hTq_le : ((T / q + 1 : ℕ) : ℝ) ≤ (T : ℝ) * ε + 1 := by
      push_cast
      have hdiv : ((T / q : ℕ) : ℝ) ≤ (T : ℝ) / (q : ℝ) :=
        (le_div_iff₀ hq_pos).2 (by exact_mod_cast Nat.div_mul_le_self T q)
      have hq_ge : ε⁻¹ ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
      linarith [(div_le_div_of_nonneg_left (Nat.cast_nonneg T) (by positivity) hq_ge).trans_eq
        (div_inv_eq_mul _ _)]
    have hq_le : (q : ℝ) ≤ 2 * ε⁻¹ := by
      dsimp [q]; push_cast
      exact max_le (by linarith) ((Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith))
    have hTsq : (T : ℝ) ^ 2 ≤ C_T ^ 2 * U ^ 4 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 2).trans_eq (by ring)
    have ht1 : (T : ℝ) * ε * (A * (T : ℝ) * Real.sqrt dr * δ) ≤ A * C_T ^ 2 * P := by
      calc (T : ℝ) * ε * (A * (T : ℝ) * Real.sqrt dr * δ)
          = A * (T : ℝ) ^ 2 * ε * Real.sqrt dr * δ := by ring
        _ ≤ A * (C_T ^ 2 * U ^ 4) * ε * Real.sqrt dr * δ := by gcongr
        _ = A * C_T ^ 2 * P := by rw [← hU4_eq]; ring
    have ht2 : 1 * (A * (T : ℝ) * Real.sqrt dr * δ) ≤ A * C_T * P := by
      calc 1 * (A * (T : ℝ) * Real.sqrt dr * δ)
          ≤ A * (C_T * U ^ 2) * Real.sqrt dr * δ := by rw [one_mul]; gcongr
        _ ≤ A * C_T * P := by
          rw [show A * (C_T * U ^ 2) * Real.sqrt dr * δ =
            A * C_T * (U ^ 2 * Real.sqrt dr * δ) by ring]; gcongr
    have ht3 : (T : ℝ) * ε * 1 ≤ C_T * P := by
      rw [mul_one]
      exact (mul_le_mul (hT_le.trans (mul_le_mul_of_nonneg_left hU2_le hCT_pos.le))
        hε1 hε0.le (by positivity)).trans_eq (mul_one _)
    have hb_eq : (b : ℝ) = 72 * (q : ℝ) * dr := by
      rw [show b = rsnvrgfMiniBatch q d from rfl, rsnvrgfMiniBatch_def]; push_cast; ring
    have ht5 : (T : ℝ) * (b : ℝ) ≤ 144 * C_T * P := by
      calc (T : ℝ) * (b : ℝ) = (T : ℝ) * (72 * (q : ℝ) * dr) := by rw [hb_eq]
        _ ≤ (C_T * U ^ 2) * (72 * (2 * ε⁻¹) * dr) := by gcongr
        _ ≤ 144 * C_T * P :=
          (mul_le_mul_of_nonneg_left hU2ed_le (by positivity)).trans_eq' (by ring)
    have hm : ((T / q + 1 : ℕ) : ℝ) * (B_max : ℝ) ≤
        ((T : ℝ) * ε + 1) * (A * (T : ℝ) * Real.sqrt dr * δ + 1) := by gcongr
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    linarith [show cap = 2 * ((A * C_T ^ 2 * P + A * C_T * P + C_T * P + P) + 144 * C_T * P) by
      dsimp [cap, C_comp, P]; ring]
  refine ⟨T, q, R, hT1, hq1, hR1, hR_le, fun Ω ↦ ?_, ?_⟩
  · have hsum_le : ((∑ r ∈ Finset.range R,
        rsnvrgfStoppedRunBatches f δ f_star Δ q b B η x₀ T (Ω r) : ℕ) : ℝ) ≤
        (R : ℝ) * (((T / q + 1) * B_max + T * b : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine (Finset.sum_le_sum fun r _ ↦ Nat.cast_le.2
        (rsnvrgfStoppedRunBatches_le_of_sublevel_bound q b η x₀ T hB_sub (Ω r))).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact ((mul_le_mul_of_nonneg_left hsum_le zero_le_two).trans_eq (by ring)).trans
      ((mul_le_mul hR_le hrun_cap (by positivity) (by linarith [hlog_nn])).trans_eq (by ring))
  · obtain ⟨hGood_meas, hGood_half⟩ :=
      rsnvrgf_const_prob_convergence h1 hf hc hδ hT1 hq1 hmod_pos hf_lb hx₀
    set Good : Set (SphereStreamSpace E) := {ω |
      (∀ n ≤ T, ballSmoothedFun δ f (x n ω) - f_star ≤ 2 * Δ) ∧
      let C_path := (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, rsnvrgfStepFactor c δ Δ T α β (x k ω)
      (∑ k ∈ Finset.range T, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) /
        (∑ k ∈ Finset.range T, η (x k ω)) ≤ 2 * Δ / (C_path * Real.sqrt T)}
    set μ_multi := Measure.infinitePi (fun _ : ℕ ↦ sphereStreamMeasure E)
    let Succ (ω : SphereStreamSpace E) : Prop :=
      (∀ n ≤ T, ballSmoothedFun δ f (x n ω) - f_star ≤ 2 * Δ) ∧
      (∃ k < T, ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤ ε ∧
        IsApproxGoldsteinStationary f δ ε (x k ω)) ∧
      rsnvrgfStoppedRunBatches f δ f_star Δ q b B η x₀ T ω =
        rsnvrgfRunBatches f δ q b B η x₀ T ω ∧
      2 * (rsnvrgfRunBatches f δ q b B η x₀ T ω : ℝ) ≤ cap
    have hGood_imp : ∀ ω ∈ Good, Succ ω := by
      intro ω ⟨hsubQ, havg⟩
      have hC_ge : C_Q ≤
          (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, rsnvrgfStepFactor c δ Δ T α β (x k ω) := by
        have hsum : ∑ _k ∈ Finset.range T, C_Q ≤
            ∑ k ∈ Finset.range T, rsnvrgfStepFactor c δ Δ T α β (x k ω) :=
          Finset.sum_le_sum fun k hk ↦
            (hQ_bounds hT1 (by linarith [hsubQ k (Finset.mem_range.1 hk).le])).1
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
        exact (le_inv_mul_iff₀ hT_pos).2 (by linarith)
      have havg_eps : (∑ k ∈ Finset.range T,
          η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) /
          (∑ k ∈ Finset.range T, η (x k ω)) ≤ ε :=
        havg.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg T))).trans hT_eps)
      have hη_pos (k : ℕ) : 0 < η (x k ω) := by
        dsimp only [η]; rw [rsnvrgfStepSize_apply]
        exact div_pos (rsnvrgfStepFactor_pos hf h1 hc hδ hΔ hT1 hmod_pos _) (by positivity)
      have hden_pos : 0 < ∑ k ∈ Finset.range T, η (x k ω) :=
        Finset.sum_pos (fun k _ ↦ hη_pos k) ⟨0, Finset.mem_range.2 (by omega)⟩
      obtain ⟨k, hkT, hk_grad⟩ : ∃ k ∈ Finset.range T,
          ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤ ε := by
        by_contra hall; push Not at hall
        have hgt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩
          fun k hk ↦ mul_lt_mul_of_pos_left (hall k hk) (hη_pos k)
        rw [← Finset.sum_mul] at hgt; linarith [(div_le_iff₀ hden_pos).1 havg_eps]
      have hstop_eq := rsnvrgfStoppedRunBatches_eq_of_sublevel (f := f) (δ := δ)
        (f_star := f_star) (Δ := Δ) (q := q) (b := b) (B := B) (η := η) (x₀ := x₀) (T := T)
        (ω := ω) hsubQ
      have hnat := rsnvrgfStoppedRunBatches_le_of_sublevel_bound q b η x₀ T hB_sub ω
      rw [hstop_eq] at hnat
      exact ⟨hsubQ, ⟨k, Finset.mem_range.1 hkT, hk_grad,
        isApproxGoldsteinStationary_of_norm_gradient_ballSmoothedFun_le hf hδ hk_grad⟩,
        hstop_eq, (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hnat) zero_le_two).trans hrun_cap⟩
    set F_all : Set (ℕ → SphereStreamSpace E) := Set.pi (Finset.range R : Set ℕ) (fun _ ↦ Goodᶜ)
    have hcompl_le : (sphereStreamMeasure E).real Goodᶜ ≤ 1 / 2 := by
      have := measureReal_add_measureReal_compl (μ := sphereStreamMeasure E) hGood_meas
      rw [probReal_univ] at this; linarith
    have hFall_prob : μ_multi.real F_all ≤ (1 / 2 : ℝ) ^ R := by
      rw [measureReal_def, Measure.infinitePi_pi (fun _ : ℕ ↦ sphereStreamMeasure E)
          (s := Finset.range R) (t := fun _ ↦ Goodᶜ) (fun _ _ ↦ hGood_meas.compl),
        ENNReal.toReal_prod, show (1 / 2 : ℝ) ^ R = ∏ _r ∈ Finset.range R, (1 / 2 : ℝ) by simp]
      simp_rw [← measureReal_def]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦ hcompl_le
    have hpow_le_p : (1 / 2 : ℝ) ^ R ≤ p := by
      have hexp := Real.exp_le_exp.2 ((div_le_iff₀ (Real.log_pos one_lt_two)).1
        (show Real.log (1 / p) / Real.log 2 ≤ R from
          (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
      rw [Real.exp_log (one_div_pos.2 hp.1), Real.exp_nat_mul, Real.exp_log zero_lt_two] at hexp
      simpa [one_div, inv_pow] using inv_anti₀ (one_div_pos.2 hp.1) hexp
    have hsub_compl : F_allᶜ ⊆ {Ω | ∃ r < R, Succ (Ω r)} := fun Ω hΩ ↦ by
      rw [mem_compl_iff] at hΩ; dsimp [F_all, Set.pi] at hΩ; push Not at hΩ
      obtain ⟨r, hr, hrGood⟩ := hΩ
      exact ⟨r, Finset.mem_range.1 hr, hGood_imp (Ω r) (by by_contra h; exact hrGood h)⟩
    have huniv : (1 : ℝ) ≤ μ_multi.real {Ω | ∃ r < R, Succ (Ω r)} + μ_multi.real F_all :=
      probReal_univ.symm.trans_le <| (compl_union_self F_all) ▸ (measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_mono hsub_compl (measure_ne_top μ_multi _)) _)
    linarith

end Convergence

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Joint intended-domain witness `f(x) = 2 cos(x₀) + |x₁| + (1 / 2) ‖x‖^2` on `E2`. -/
def nonvacuityObj (x : E2) : ℝ := 2 * Real.cos (x.ofLp 0) + |x.ofLp 1| + (1 / 2) * ‖x‖ ^ 2

private lemma norm_smul_single_E2 (i : Fin 2) (a : ℝ) :
    ‖a • EuclideanSpace.single i (1 : ℝ)‖ = |a| := by
  rw [norm_smul, norm_single_E2 i, abs_one, mul_one, Real.norm_eq_abs]

private lemma not_differentiableAt_abs_zero_real : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro ⟨f', hf'⟩
  have h1 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0)
    (hf'.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0))
    ((hasDerivWithinAt_id (0 : ℝ) _).congr (fun _ ht ↦ abs_of_nonneg ht) abs_zero)
  have h2 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic 0)
    (hf'.hasDerivAt.hasDerivWithinAt (s := Set.Iic 0))
    ((hasDerivWithinAt_id (0 : ℝ) _).neg.congr (fun _ ht ↦ abs_of_nonpos ht) (by simp))
  linarith

private lemma not_differentiable_nonvacuityObj : ¬ Differentiable ℝ nonvacuityObj := by
  intro hd
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ nonvacuityObj (t • EuclideanSpace.single 1 1)) 0 :=
    (hd _).comp 0 ((hasDerivAt_id (0 : ℝ)).smul_const _).differentiableAt
  rw [show (fun t : ℝ ↦ nonvacuityObj (t • EuclideanSpace.single 1 (1 : ℝ))) =
    fun t : ℝ ↦ |t| + (2 + (1 / 2) * t ^ 2) by
      ext t; simp [nonvacuityObj, norm_smul_single_E2, sq_abs]; ring] at hcomp
  have habs := hcomp.sub (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ 2 + (1 / 2) * t ^ 2) 0)
  rw [show (fun t : ℝ ↦ |t| + (2 + (1 / 2) * t ^ 2)) - (fun t : ℝ ↦ 2 + (1 / 2) * t ^ 2) =
    fun t : ℝ ↦ |t| by ext t; simp] at habs
  exact not_differentiableAt_abs_zero_real habs

private lemma not_convexOn_nonvacuityObj : ¬ ConvexOn ℝ Set.univ nonvacuityObj := by
  intro hconv; let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have hineq := hconv.2 (mem_univ ((Real.pi / 2) • e₀)) (mem_univ (-(Real.pi / 2) • e₀))
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [show (1 / 2 : ℝ) • ((Real.pi / 2) • e₀) + (1 / 2 : ℝ) • (-(Real.pi / 2) • e₀) = 0 by
    module] at hineq
  simp [nonvacuityObj, e₀, norm_smul_single_E2, sq_abs, Real.cos_pi_div_two] at hineq
  have hpi := Real.pi_lt_four; have hpi0 := Real.pi_pos; nlinarith

private lemma not_lipschitzWith_nonvacuityObj (K : NNReal) : ¬ LipschitzWith K nonvacuityObj := by
  intro hlip; let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have hd := hlip.dist_le_mul (((K : ℝ) + 5) • e₀) (((K : ℝ) + 6) • e₀)
  rw [Real.dist_eq, dist_eq_norm,
    show (((K : ℝ) + 5) • e₀ - ((K : ℝ) + 6) • e₀) = (-1 : ℝ) • e₀ by module,
    norm_smul_single_E2, abs_neg, abs_one, mul_one, abs_sub_comm] at hd
  have hle := (le_abs_self _).trans hd
  simp [nonvacuityObj, e₀, norm_smul_single_E2, sq_abs] at hle
  linarith [(abs_le.1 (Real.abs_cos_le_one ((K : ℝ) + 6))).1,
    (abs_le.1 (Real.abs_cos_le_one ((K : ℝ) + 5))).2, K.coe_nonneg]

private lemma hasSubgradGrowth_nonvacuityObj :
    HasSubgradGrowth nonvacuityObj (fun x : E2 ↦ 3 + ‖x‖) (fun _ r ↦ r) := by
  have hcoord (i : Fin 2) (x y : E2) : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hcos_lip : LipschitzWith 2 (fun x : E2 ↦ 2 * Real.cos (x.ofLp 0)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, show 2 * Real.cos (x.ofLp 0) - 2 * Real.cos (y.ofLp 0) =
        2 * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) by ring, abs_mul, abs_of_pos two_pos,
        dist_eq_norm]
      have hc := Real.lipschitzWith_cos.dist_le_mul (x.ofLp 0) (y.ofLp 0)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hc; push_cast; linarith [hcoord 0 x y]
  have habs_lip : LipschitzWith 1 (fun x : E2 ↦ |x.ofLp 1|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, abs_le]
      exact ⟨by linarith [abs_sub_abs_le_abs_sub (y.ofLp 1) (x.ofLp 1),
        abs_sub_comm (y.ofLp 1) (x.ofLp 1), hcoord 1 x y],
        (abs_sub_abs_le_abs_sub _ _).trans (hcoord 1 x y)⟩
  convert ((hasSubgradGrowth_of_lipschitzWith hcos_lip).add (hasSubgradGrowth_of_lipschitzWith
    habs_lip)).add hasSubgradGrowth_halfNormSqE2 using 1
  exacts [funext fun _ ↦ rfl, funext fun _ ↦ by norm_num, funext fun _ ↦ funext fun _ ↦ by simp]

/-- **Joint Intended-Domain Non-Vacuity Witness**: `nonvacuityObj` on `E2` is nonsmooth,
nonconvex, and non-globally-Lipschitz while achieving `(1, 1 / 2)`-stationarity w.p. `≥ 3 / 4`. -/
theorem nonvacuity_joint_witness :
    let α : E2 → ℝ := fun x ↦ 3 + ‖x‖; let β : E2 → ℝ → ℝ := fun _ r ↦ r
    ¬ Differentiable ℝ nonvacuityObj ∧ ¬ ConvexOn ℝ Set.univ nonvacuityObj ∧
      (∀ K : NNReal, ¬ LipschitzWith K nonvacuityObj) ∧ HasSubgradGrowth nonvacuityObj α β ∧
      (∀ x : E2, 0 < α x + β x 1) ∧ IsLevelBounded (ballSmoothedFun 1 nonvacuityObj) ∧
      (∀ z : E2, (-2 : ℝ) ≤ ballSmoothedFun 1 nonvacuityObj z) ∧
      ∃ T q R : ℕ, 1 ≤ T ∧ 1 ≤ q ∧ 1 ≤ R ∧
        let d := Module.finrank ℝ E2; let B := rsnvrgfCheckpointBatch d 1 T α β
        let b := rsnvrgfMiniBatch q d; let η := rsnvrgfStepSize 1 1 9 T 1 α β
        let x := rsnvrgfIter nonvacuityObj 1 q b B η 0
        let μ_multi := Measure.infinitePi (fun _ : ℕ ↦ sphereStreamMeasure E2)
        (3 / 4 : ℝ) ≤ μ_multi.real {Ω : ℕ → SphereStreamSpace E2 |
          ∃ r < R, ∃ k < T, IsApproxGoldsteinStationary nonvacuityObj 1 (1 / 2) (x k (Ω r))} := by
  dsimp only
  have hlb_pt (z : E2) : (-2 : ℝ) + (1 / 2) * ‖z‖ ^ 2 ≤ nonvacuityObj z := by
    dsimp [nonvacuityObj]; linarith [Real.neg_one_le_cos (z.ofLp 0), abs_nonneg (z.ofLp 1)]
  have hlev : IsLevelBounded (ballSmoothedFun 1 nonvacuityObj) :=
    isLevelBounded_ballSmoothedFun_of_error_bound
      hasSubgradGrowth_nonvacuityObj.locallyLipschitz.continuous zero_le_one
      (Set.singleton_nonempty (0 : E2)) Bornology.isBounded_singleton (f_star := -2) (σ := 1 / 2)
      (p := 2) (by norm_num) (by norm_num) fun z ↦ by
        rw [Metric.infDist_singleton, dist_zero_right, Real.rpow_two]; exact hlb_pt z
  have hlb_sm (z : E2) : (-2 : ℝ) ≤ ballSmoothedFun 1 nonvacuityObj z := by
    have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E2)) zero_le_one
    have hc : Continuous (fun u : E2 ↦ nonvacuityObj (z + (1 : ℝ) • u)) :=
      hasSubgradGrowth_nonvacuityObj.locallyLipschitz.continuous.comp (by fun_prop)
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn hc.continuousOn
    rw [ballSmoothedFun_def, ← show (∫ _ : E2, (-2 : ℝ) ∂uniformBallMeasure (0 : E2) 1) = -2
      by simp]
    refine integral_mono (integrable_const _) (Integrable.of_bound hc.aestronglyMeasurable M <| by
      filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E2) 1] with u hu; exact hM u hu)
      fun u ↦ by linarith [hlb_pt (z + (1 : ℝ) • u), sq_nonneg ‖z + (1 : ℝ) • u‖]
  have hx0_gap : ballSmoothedFun 1 nonvacuityObj 0 - (-2 : ℝ) < 9 := by
    have habs := abs_ballSmoothedFun_sub_le_of_hasSubgradGrowth
      hasSubgradGrowth_nonvacuityObj zero_le_one (0 : E2)
    rw [show nonvacuityObj 0 = 2 by simp [nonvacuityObj], norm_zero, add_zero, one_mul] at habs
    linarith [(abs_le.1 habs).2]
  obtain ⟨_, _, hsc⟩ := rsnvrgf_boosted_high_prob_sample_complexity
    (by simp : 1 ≤ Module.finrank ℝ E2) hasSubgradGrowth_nonvacuityObj (c := 1) (δ := 1) (Δ := 9)
    (f_star := -2) hlev le_rfl one_pos (fun x ↦ by linarith [norm_nonneg x]) hlb_sm hx0_gap
  obtain ⟨T, q, R, hT1, hq1, hR1, _, _, hprob⟩ := hsc (ε := 1 / 2) (p := 1 / 4)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have := isProbabilityMeasure_sphereStreamMeasure (E := E2) (by simp)
  refine ⟨not_differentiable_nonvacuityObj, not_convexOn_nonvacuityObj,
    not_lipschitzWith_nonvacuityObj, hasSubgradGrowth_nonvacuityObj,
    fun x ↦ by linarith [norm_nonneg x], hlev, hlb_sm, ⟨T, q, R, hT1, hq1, hR1, ?_⟩⟩
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num]
  exact hprob.trans (measureReal_mono (fun _ ⟨r, hr, _, ⟨k, hk, _, h⟩, _, _⟩ ↦ ⟨r, hr, k, hk, h⟩)
    (measure_ne_top _ _))

end NonVacuity
end Papers.arxiv_2508_13496
end
