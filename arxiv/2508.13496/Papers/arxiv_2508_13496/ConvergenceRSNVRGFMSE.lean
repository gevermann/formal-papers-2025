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
public import Papers.arxiv_2508_13496.Estimators
public import Papers.arxiv_2508_13496.Smoothing
public import Papers.arxiv_2508_13496.TechnicalLemmas

import Mathlib.MeasureTheory.Function.Holder
import Papers.arxiv_2508_13496.StormVariance

/-!
# Periodic STORM MSE, First-Moment Error, and Telescoping Drift Bounds (`RS-NVRGF`)

Formalizes the periodic STORM variance recursion (`rsnvrgf_mse_le`, `rsnvrgf_l1_error_le`),
pathwise descent telescoping (`rsnvrgf_pointwise_telescoping`), and accumulated drift integral
bound (`rsnvrgf_drift_integral_le`) for repaired `RS-NVRGF` in Xia, Lin, and Deng
(`arXiv:2508.13496`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Periodic STORM MSE, L1 Error, and Telescoping Drift Bounds -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_rsnvrgfIter_sub_succ_le (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ)
    {η : E → ℝ} (hη : ∀ z, 0 ≤ η z) (x₀ : E) (k : ℕ) (ω : SphereStreamSpace E) :
    ‖rsnvrgfIter f δ q b B η x₀ (k + 1) ω - rsnvrgfIter f δ q b B η x₀ k ω‖ ≤
      η (rsnvrgfIter f δ q b B η x₀ k ω) := by
  rw [rsnvrgfIter_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hη _)]
  have hn : ‖NormedSpace.normalize (rsnvrgfEst f δ q b B η x₀ k ω)‖ ≤ 1 := by
    by_cases hz : rsnvrgfEst f δ q b B η x₀ k ω = 0 <;> simp [hz, NormedSpace.norm_normalize]
  exact (mul_le_mul_of_nonneg_left hn (hη _)).trans_eq (mul_one _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_rsnvrgfIter_le_of_bound (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ)
    {η : E → ℝ} (hη0 : ∀ z, 0 ≤ η z) {M : ℝ} (hηM : ∀ z, η z ≤ M) (x₀ : E)
    (k : ℕ) (ω : SphereStreamSpace E) :
    ‖rsnvrgfIter f δ q b B η x₀ k ω‖ ≤ ‖x₀‖ + (k : ℝ) * M := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := (norm_rsnvrgfIter_sub_succ_le f δ q b B hη0 x₀ m ω).trans (hηM _)
    calc ‖rsnvrgfIter f δ q b B η x₀ (m + 1) ω‖
        = ‖(rsnvrgfIter f δ q b B η x₀ (m + 1) ω - rsnvrgfIter f δ q b B η x₀ m ω) +
            rsnvrgfIter f δ q b B η x₀ m ω‖ := by congr 1; abel
      _ ≤ ‖rsnvrgfIter f δ q b B η x₀ (m + 1) ω - rsnvrgfIter f δ q b B η x₀ m ω‖ +
            ‖rsnvrgfIter f δ q b B η x₀ m ω‖ := norm_add_le _ _
      _ ≤ M + (‖x₀‖ + (m : ℝ) * M) := add_le_add hstep ih
      _ = ‖x₀‖ + ((m + 1 : ℕ) : ℝ) * M := by push_cast; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of the state-dependent variance proxy `estimatorSigmaSq`. -/
theorem continuous_estimatorSigmaSq {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (estimatorSigmaSq d δ α β) := by
  rw [show estimatorSigmaSq d δ α β =
      fun x ↦ 16 * Real.sqrt (2 * Real.pi) * (d : ℝ) * (α x + β x (2 * δ)) ^ 2 from
    funext (estimatorSigmaSq_def d δ α β)]
  have hβ2 : Continuous (fun z : E ↦ β z (2 * δ)) :=
    hf.continuousOn_beta.comp_continuous (continuous_id.prodMk (continuous_const (y := 2 * δ)))
      fun _ ↦ ⟨trivial, mul_nonneg zero_le_two hδ.le⟩
  exact continuous_const.mul ((hf.continuous_alpha.add hβ2).pow 2)

omit [FiniteDimensional ℝ E] in
/-- Measurability of the checkpoint batch-size function `rsnvrgfCheckpointBatch`. -/
theorem measurable_rsnvrgfCheckpointBatch {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    Measurable (rsnvrgfCheckpointBatch d δ T α β) := by
  rw [rsnvrgfCheckpointBatch_def]
  have hcont : Continuous (fun z : E ↦ 72 * estimatorSigmaSq d δ α β z * T * δ / Real.sqrt d) :=
    (((continuous_const.mul (continuous_estimatorSigmaSq hf d hδ)).mul continuous_const).mul
      continuous_const).div_const _
  exact (Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h).comp hcont.measurable

/-- Continuity of the gradient of the ball-smoothed objective `ballSmoothedFun δ f`. -/
theorem continuous_gradient_ballSmoothedFun {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (gradient (ballSmoothedFun δ f)) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ).continuous_fderiv one_ne_zero)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform nonnegativity and `Δ / 24` upper bound for the scaled `RS-NVRGF` step size. -/
theorem rsnvrgfStepSize_bounds (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hK : 1 ≤ K_scale) (hmod_pos : ∀ z, 0 < α z + β z δ) (z : E) :
    0 ≤ rsnvrgfStepSize c δ Δ T K_scale α β z ∧
      rsnvrgfStepSize c δ Δ T K_scale α β z ≤ Δ / 24 := by
  rw [rsnvrgfStepSize_apply]
  have hpos := rsnvrgfStepFactor_pos hf h1 hc hδ hΔ hT hmod_pos z
  have hsqrtT : 1 ≤ Real.sqrt T := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg T), one_pow]; exact_mod_cast hT
  exact ⟨div_nonneg hpos.le (by positivity),
    (div_le_div_of_nonneg_left hpos.le zero_lt_one (by nlinarith)).trans
      (by simpa using rsnvrgfStepFactor_le_div_24 hf c hδ hΔ.le T z)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of the scaled state-dependent step size `rsnvrgfStepSize`. -/
theorem continuous_rsnvrgfStepSize (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    (hmod_pos : ∀ z, 0 < α z + β z δ) :
    Continuous (rsnvrgfStepSize c δ Δ T K_scale α β) := by
  rw [show rsnvrgfStepSize c δ Δ T K_scale α β =
      fun x ↦ rsnvrgfStepFactor c δ Δ T α β x / (K_scale * Real.sqrt T) from
    funext (rsnvrgfStepSize_apply c δ Δ T K_scale α β)]
  exact (continuous_rsnvrgfStepFactor hf h1 hc hδ hΔ hmod_pos).div_const _

/-- Integrability of any continuous scalar observable evaluated along `rsnvrgfIter`. -/
theorem integrable_continuous_iter (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T q b : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hK : 1 ≤ K_scale) (hmod_pos : ∀ z, 0 < α z + β z δ) (x₀ : E)
    {g : E → ℝ} (hg : Continuous g) (n : ℕ) :
    Integrable (fun ω ↦ g (rsnvrgfIter f δ q b
      (rsnvrgfCheckpointBatch (Module.finrank ℝ E) δ T α β)
      (rsnvrgfStepSize c δ Δ T K_scale α β) x₀ n ω)) (sphereStreamMeasure E) := by
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  have hη_bds := rsnvrgfStepSize_bounds h1 hf hc hδ hΔ hT hK hmod_pos
  have hxn := (measurable_rsnvrgfState hf.locallyLipschitz.continuous δ q b
    (measurable_rsnvrgfCheckpointBatch hf (Module.finrank ℝ E) hδ T)
    (continuous_rsnvrgfStepSize h1 hf hc hδ hΔ.le hmod_pos (T := T) (K_scale := K_scale)).measurable
    x₀ n).1.mono ((sphereStreamFiltration E).le n) le_rfl
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : E) (‖x₀‖ + (n : ℝ) * (Δ / 24))).exists_bound_of_continuousOn
      hg.continuousOn
  refine Integrable.of_bound (hg.measurable.comp hxn).aestronglyMeasurable M (.of_forall fun ω ↦ ?_)
  refine hM _ ?_; rw [mem_closedBall, dist_zero_right]
  exact norm_rsnvrgfIter_le_of_bound _ _ _ _ _ (fun z ↦ (hη_bds z).1)
    (fun z ↦ (hη_bds z).2) x₀ n ω

private lemma rsnvrgf_checkpoint_mse_le (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T q b : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hK : 1 ≤ K_scale) (hmod_pos : ∀ z, 0 < α z + β z δ) (x₀ : E)
    {k₀ : ℕ} (hk₀ : k₀ % q = 0) :
    let B := rsnvrgfCheckpointBatch (Module.finrank ℝ E) δ T α β
    let η := rsnvrgfStepSize c δ Δ T K_scale α β
    MemLp (fun ω ↦ rsnvrgfEst f δ q b B η x₀ k₀ ω -
        gradient (ballSmoothedFun δ f) (rsnvrgfIter f δ q b B η x₀ k₀ ω)) 2
        (sphereStreamMeasure E) ∧
      ∫ ω, ‖rsnvrgfEst f δ q b B η x₀ k₀ ω -
            gradient (ballSmoothedFun δ f) (rsnvrgfIter f δ q b B η x₀ k₀ ω)‖ ^ 2
          ∂sphereStreamMeasure E ≤
        Real.sqrt (Module.finrank ℝ E) / (72 * (T : ℝ) * δ) := by
  dsimp only
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  set d : ℕ := Module.finrank ℝ E; set B := rsnvrgfCheckpointBatch d δ T α β
  set η := rsnvrgfStepSize c δ Δ T K_scale α β
  set x := rsnvrgfIter f δ q b B η x₀; set m := rsnvrgfEst f δ q b B η x₀
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hη_bds := rsnvrgfStepSize_bounds h1 hf hc hδ hΔ hT hK hmod_pos
  have hB_meas : Measurable B := measurable_rsnvrgfCheckpointBatch hf d hδ T
  have hη_meas : Measurable η :=
    (continuous_rsnvrgfStepSize h1 hf hc hδ hΔ.le hmod_pos).measurable
  have hmeas_k₀ :=
    measurable_rsnvrgfState hf.locallyLipschitz.continuous δ q b hB_meas hη_meas x₀ k₀
  have hgrad_cont := continuous_gradient_ballSmoothedFun hf hδ
  have hmk₀_eq (ω : SphereStreamSpace E) : m k₀ ω =
      batchTwoPointEstimator f δ (x k₀ ω) (fun j : Fin (B (x k₀ ω)) ↦ ω k₀ j.1) := by
    cases k₀ with
    | zero =>
      dsimp only [m, x]; rw [rsnvrgfEst_zero]
      generalize hx0 : rsnvrgfIter f δ q b B η x₀ 0 ω = z
      rw [rsnvrgfIter_zero] at hx0; subst hx0; rfl
    | succ s => exact rsnvrgfEst_succ_of_mod_eq_zero f δ b B η x₀ hk₀ ω
  set R₀ : ℝ := ‖x₀‖ + (k₀ : ℝ) * (Δ / 24); have hR₀_nn : 0 ≤ R₀ := by dsimp [R₀]; positivity
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) R₀).exists_bound_of_continuousOn
    (hf.continuous_alpha.add (hf.continuousOn_beta.comp_continuous
      (continuous_id.prodMk (continuous_const (y := δ))) fun _ ↦ ⟨trivial, hδ.le⟩)).continuousOn
  dsimp only [Pi.add_apply, comp_apply, uncurry_apply_pair, id_eq] at hM₀
  have he_sm : StronglyMeasurable (fun ω ↦ m k₀ ω - gradient (ballSmoothedFun δ f) (x k₀ ω)) :=
    ((hmeas_k₀.2.mono ((sphereStreamFiltration E).le (k₀ + 1)) le_rfl).sub
      (hgrad_cont.measurable.comp
        (hmeas_k₀.1.mono ((sphereStreamFiltration E).le k₀) le_rfl))).stronglyMeasurable
  have he_lp : MemLp (fun ω ↦ m k₀ ω - gradient (ballSmoothedFun δ f) (x k₀ ω)) 2
      (sphereStreamMeasure E) := by
    refine MemLp.of_bound he_sm.aestronglyMeasurable (((d : ℝ) + 1) * max M₀ 0)
      (.of_forall fun ω ↦ ?_)
    have hx_mem : x k₀ ω ∈ closedBall (0 : E) R₀ := by
      rw [mem_closedBall, dist_zero_right]
      exact norm_rsnvrgfIter_le_of_bound _ _ _ _ _ (fun z ↦ (hη_bds z).1)
        (fun z ↦ (hη_bds z).2) x₀ k₀ ω
    have hmod_le : α (x k₀ ω) + β (x k₀ ω) δ ≤ max M₀ 0 :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ (x k₀ ω) hx_mem)).trans
        (le_max_left _ _)
    rw [hmk₀_eq ω]
    have h1_est := (norm_batchTwoPointEstimator_le hf hδ (x k₀ ω)
      (fun j : Fin (B (x k₀ ω)) ↦ ω k₀ j.1)).trans
      (mul_le_mul_of_nonneg_left hmod_le (Nat.cast_nonneg d))
    have hgrad_le := (norm_gradient_ballSmoothedFun_le hf hδ (x k₀ ω)).trans hmod_le
    exact (norm_sub_le _ _).trans (by nlinarith)
  refine ⟨he_lp, ?_⟩
  let Φ : E × SphereRow E → ℝ := fun p ↦
    ‖batchTwoPointEstimator f δ p.1 (fun j : Fin (B p.1) ↦ p.2 j.1) -
      gradient (ballSmoothedFun δ f) p.1‖ ^ 2
  have hΦ_meas : Measurable Φ := measurable_dep_nat (hB_meas.comp measurable_fst) fun n ↦
    (((measurable_batchTwoPointEstimator_fixed le_rfl hf.locallyLipschitz.continuous δ n
      measurable_fst measurable_snd).sub
      (hgrad_cont.measurable.comp measurable_fst)).norm).pow_const 2
  have hΦ_eq (ω : SphereStreamSpace E) :
      ‖m k₀ ω - gradient (ballSmoothedFun δ f) (x k₀ ω)‖ ^ 2 = Φ (x k₀ ω, ω k₀) := by
    dsimp [Φ]; rw [hmk₀_eq ω]
  have hfrz := condExp_indep_eq_integral ((sphereStreamFiltration E).le k₀) hmeas_k₀.1
    (measurable_pi_apply k₀) (indep_sphereStreamFiltration_row h1 k₀)
    hΦ_meas.stronglyMeasurable (by simpa only [hΦ_eq] using he_lp.norm.integrable_sq)
  simp_rw [hΦ_eq]
  rw [← integral_condExp ((sphereStreamFiltration E).le k₀), integral_congr_ae hfrz]
  have hpt (z : E) :
      ∫ r : SphereRow E, Φ (z, r) ∂(sphereStreamMeasure E).map (fun ω ↦ ω k₀) ≤
        Real.sqrt d / (72 * (T : ℝ) * δ) := by
    rw [map_sphereStream_row h1 k₀]
    have hf_cont := hf.locallyLipschitz.continuous
    have hψ_cont : Continuous (fun S : Fin (B z) → sphere (0 : E) 1 ↦
        ‖batchTwoPointEstimator f δ z S - gradient (ballSmoothedFun δ f) z‖ ^ 2) := by
      simp_rw [batchTwoPointEstimator_def, twoPointEstimator_def]; fun_prop
    have hmap := integral_map (μ := sphereRowMeasure E)
      (Measurable.of_eval fun j : Fin (B z) ↦ measurable_pi_apply j.1).aemeasurable
      hψ_cont.aestronglyMeasurable
    rw [map_sphereRowMeasure_batch h1 (B z)] at hmap
    change ∫ r : SphereRow E, _ ∂sphereRowMeasure E ≤ _; rw [← hmap]
    have hσ_pos : 0 < estimatorSigmaSq d δ α β z := by
      rw [estimatorSigmaSq_def]
      have := hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity))
        (by linarith : δ ≤ 2 * δ)
      have : 0 < α z + β z (2 * δ) := by linarith [hmod_pos z]
      positivity
    have hB_pos : 0 < B z := by
      dsimp only [B]; rw [rsnvrgfCheckpointBatch_apply]; exact Nat.ceil_pos.2 (by positivity)
    refine (integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_sigmaSq h1 hf hδ hB_pos z).trans
      ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.2 hB_pos) (by positivity)]
    have hmul : 72 * estimatorSigmaSq d δ α β z * (T : ℝ) * δ ≤ (B z : ℝ) * Real.sqrt d :=
      (div_le_iff₀ (by positivity)).1 (by
        dsimp only [B]; rw [rsnvrgfCheckpointBatch_apply]; exact Nat.le_ceil _)
    nlinarith [Real.sqrt_nonneg d]
  exact (integral_mono_ae (integrable_condExp.congr hfrz) (integrable_const _)
    (.of_forall fun ω ↦ hpt (x k₀ ω))).trans_eq (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma storm_step_variance_bound (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T q : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hK : 1 ≤ K_scale) (hmod_pos : ∀ z, 0 < α z + β z δ) (z : E) :
    let d := Module.finrank ℝ E
    let b := rsnvrgfMiniBatch q d
    let η := rsnvrgfStepSize c δ Δ T K_scale α β z
    η ^ 2 * ((d : ℝ) ^ 2 / ((b : ℝ) * δ ^ 2)) * (α z + β z (δ + η)) ^ 2 ≤
      Real.sqrt d / (72 * (q : ℝ) * (T : ℝ) * δ) := by
  dsimp only
  set d : ℕ := Module.finrank ℝ E; set η : ℝ := rsnvrgfStepSize c δ Δ T K_scale α β z
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT_pos
  have hd4_pos : 0 < (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hη0 : 0 ≤ η := (rsnvrgfStepSize_bounds h1 hf hc hδ hΔ hT hK hmod_pos z).1
  set c1 : ℝ := α z + β z δ; set r : ℝ := Δ / ((c1 + 1) * Real.sqrt T)
  have hc1_pos : 0 < c1 := hmod_pos z; have hr_pos : 0 < r := by positivity
  have hC_le_r : rsnvrgfStepFactor c δ Δ T α β z ≤ Δ / (c1 + 1) := by
    rw [rsnvrgfStepFactor_def]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left hΔ.le (by linarith : 0 < c1 + 1)
        (by linarith : c1 + 1 ≤ 24 * (c1 + 1)))
  have hη_le_r : η ≤ r := by
    dsimp only [η, r]; rw [rsnvrgfStepSize_apply]
    calc rsnvrgfStepFactor c δ Δ T α β z / (K_scale * Real.sqrt T)
        ≤ rsnvrgfStepFactor c δ Δ T α β z / (1 * Real.sqrt T) :=
          div_le_div_of_nonneg_left (rsnvrgfStepFactor_pos hf h1 hc hδ hΔ hT hmod_pos z).le
            (by positivity) (by nlinarith)
      _ ≤ (Δ / (c1 + 1)) / (1 * Real.sqrt T) := div_le_div_of_nonneg_right hC_le_r (by positivity)
      _ = Δ / ((c1 + 1) * Real.sqrt T) := by field_simp [hsqrtT_pos.ne']
  have hβ_le := hf.monotoneOn_beta z (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))
    (by linarith : δ + η ≤ δ + r)
  have hmod_r_pos : 0 < α z + β z (δ + r) := by
    have := hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity))
      (by linarith : δ ≤ δ + r)
    linarith
  have hC_b3 : rsnvrgfStepFactor c δ Δ T α β z ≤
      Real.sqrt δ / ((d : ℝ) ^ (1 / 4 : ℝ) * (α z + β z (δ + r))) := by
    rw [rsnvrgfStepFactor_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_prod :
      η * (α z + β z (δ + η)) ≤ Real.sqrt δ / ((d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt T) := by
    have h1' :
        η ≤ (Real.sqrt δ / ((d : ℝ) ^ (1 / 4 : ℝ) * (α z + β z (δ + r)))) / Real.sqrt T := by
      dsimp only [η]; rw [rsnvrgfStepSize_apply]
      calc rsnvrgfStepFactor c δ Δ T α β z / (K_scale * Real.sqrt T)
          ≤ rsnvrgfStepFactor c δ Δ T α β z / (1 * Real.sqrt T) :=
            div_le_div_of_nonneg_left (rsnvrgfStepFactor_pos hf h1 hc hδ hΔ hT hmod_pos z).le
              (by positivity) (by nlinarith)
        _ ≤ (Real.sqrt δ / ((d : ℝ) ^ (1 / 4 : ℝ) * (α z + β z (δ + r)))) / (1 * Real.sqrt T) :=
            div_le_div_of_nonneg_right hC_b3 (by positivity)
        _ = (Real.sqrt δ / ((d : ℝ) ^ (1 / 4 : ℝ) * (α z + β z (δ + r)))) / Real.sqrt T := by
            rw [one_mul]
    refine (mul_le_mul h1' (add_le_add_right hβ_le (α z))
      (add_nonneg (hf.alpha_nonneg z) (hf.beta_nonneg z (by positivity)))
      (by positivity)).trans_eq ?_
    field_simp [hd4_pos.ne', hmod_r_pos.ne', hsqrtT_pos.ne']
  have hd4_sq : ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt d := by
    rw [sq, ← Real.rpow_add hd_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hβ_nn : 0 ≤ β z (δ + η) := hf.beta_nonneg z (add_nonneg hδ.le hη0)
  have hsq : η ^ 2 * (α z + β z (δ + η)) ^ 2 ≤ δ / (Real.sqrt d * (T : ℝ)) := by
    have h := pow_le_pow_left₀ (mul_nonneg hη0 (add_nonneg (hf.alpha_nonneg z) hβ_nn)) hη_prod 2
    rwa [mul_pow, div_pow, mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hT_pos.le, hd4_sq] at h
  refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ (d : ℝ) ^ 2 / ((rsnvrgfMiniBatch q d : ℝ) * δ ^ 2) by positivity)).trans_eq ?_)
  rw [rsnvrgfMiniBatch_def]; push_cast
  have hsqrtd_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
  field_simp [hd_pos.ne', hq_pos.ne', hT_pos.ne', hδ.ne', hsqrtd_ne]
  rw [Real.sq_sqrt hd_pos.le]

/-- **Periodic STORM Mean-Squared Error Bound (`lem:sum_theta_b`)**:
`𝔼 ‖e_k‖ ^ 2 ≤ √d / (36 T δ)`. -/
theorem rsnvrgf_mse_le (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T q : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hK : 1 ≤ K_scale)
    (hmod_pos : ∀ z, 0 < α z + β z δ) (x₀ : E) (k : ℕ) :
    let d := Module.finrank ℝ E
    let B := rsnvrgfCheckpointBatch d δ T α β
    let b := rsnvrgfMiniBatch q d
    let η := rsnvrgfStepSize c δ Δ T K_scale α β
    MemLp (fun ω ↦ rsnvrgfEst f δ q b B η x₀ k ω -
        gradient (ballSmoothedFun δ f) (rsnvrgfIter f δ q b B η x₀ k ω)) 2
        (sphereStreamMeasure E) ∧
      ∫ ω, ‖rsnvrgfEst f δ q b B η x₀ k ω -
            gradient (ballSmoothedFun δ f) (rsnvrgfIter f δ q b B η x₀ k ω)‖ ^ 2
          ∂sphereStreamMeasure E ≤
        Real.sqrt d / (36 * (T : ℝ) * δ) := by
  dsimp only
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  set d : ℕ := Module.finrank ℝ E; set B := rsnvrgfCheckpointBatch d δ T α β
  set b := rsnvrgfMiniBatch q d; set η := rsnvrgfStepSize c δ Δ T K_scale α β
  set x := rsnvrgfIter f δ q b B η x₀; set m := rsnvrgfEst f δ q b B η x₀
  let e : ℕ → SphereStreamSpace E → E := fun s ω ↦ m s ω - gradient (ballSmoothedFun δ f) (x s ω)
  let ξ : ℕ → SphereStreamSpace E → E := fun s ω ↦
    stormBatchIncrement f δ (x s ω) (x (s - 1) ω) (fun j : Fin b ↦ ω s j.1)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hb_pos : 0 < b := by
    dsimp only [b]; rw [rsnvrgfMiniBatch_def]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hq) h1
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hB_meas : Measurable B := measurable_rsnvrgfCheckpointBatch hf d hδ T
  have hη_cont : Continuous η := continuous_rsnvrgfStepSize h1 hf hc hδ hΔ.le hmod_pos
  have hη_meas : Measurable η := hη_cont.measurable
  have hgrad_cont := continuous_gradient_ballSmoothedFun hf hδ
  have hη_bds := rsnvrgfStepSize_bounds h1 hf hc hδ hΔ hT hK hmod_pos
  set k₀ : ℕ := (k / q) * q
  have hk₀_le : k₀ ≤ k := Nat.div_mul_le_self k q
  have hk₀_mod : k₀ % q = 0 := Nat.mul_mod_left (k / q) q
  have hk_sub : k - k₀ < q := by
    have hdiv := Nat.div_add_mod k q; have hmul : q * (k / q) = k₀ := Nat.mul_comm q (k / q)
    rw [show k - k₀ = k % q by omega]; exact Nat.mod_lt k (by omega)
  obtain ⟨he0_lp, he0_var⟩ :=
    rsnvrgf_checkpoint_mse_le h1 hf hc hδ hΔ hT hK hmod_pos x₀ hk₀_mod (b := b)
  have hind : ∀ t, k₀ ≤ t → t ≤ k →
      MemLp (e t) 2 (sphereStreamMeasure E) ∧
        ∫ ω, ‖e t ω‖ ^ 2 ∂sphereStreamMeasure E ≤
          Real.sqrt d / (72 * (T : ℝ) * δ) +
            ((t - k₀ : ℕ) : ℝ) * (Real.sqrt d / (72 * (q : ℝ) * (T : ℝ) * δ)) := by
    intro t hkt htk
    induction t, hkt using Nat.le_induction with
    | base => dsimp only [e, m, x, b, B, η, d]; simpa using And.intro he0_lp he0_var
    | succ s hks ih =>
      obtain ⟨hes_lp, hes_var⟩ := ih (Nat.le_of_succ_le htk)
      have hs_nmod : (s + 1) % q ≠ 0 := fun hmod ↦ by
        obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hmod; dsimp only [k₀] at hks
        have hmod_lt : k % q < q := Nat.mod_lt k (by omega)
        have hdiv : q * (k / q) + k % q = k := Nat.div_add_mod k q
        have h1' : k < (k / q + 1) * q := by nlinarith
        have h2' : a ≤ k / q := by nlinarith [Nat.mul_comm q a]
        nlinarith [Nat.mul_comm q a]
      have hrec (ω : SphereStreamSpace E) : e (s + 1) ω = e s ω + ξ (s + 1) ω := by
        dsimp only [e, ξ, m, x]
        rw [Nat.add_sub_cancel, rsnvrgfEst_succ_of_mod_ne_zero f δ b B η x₀ hs_nmod ω,
          stormBatchIncrement_def, batchTwoPointEstimator_def, batchTwoPointEstimator_def,
          Finset.sum_sub_distrib, smul_sub]
        abel
      have hmeas_s :=
        measurable_rsnvrgfState hf.locallyLipschitz.continuous δ q b hB_meas hη_meas x₀ s
      have hmeas_s1 :=
        measurable_rsnvrgfState hf.locallyLipschitz.continuous δ q b hB_meas hη_meas x₀ (s + 1)
      have hxs_s : Measurable[sphereStreamFiltration E (s + 1)] (x s) :=
        hmeas_s.1.mono ((sphereStreamFiltration E).mono (Nat.le_succ s)) le_rfl
      let S : SphereStreamSpace E → (Fin b → sphere (0 : E) 1) := fun ω j ↦ ω (s + 1) j.1
      have hg_meas : Measurable (fun r : SphereRow E ↦ fun j : Fin b ↦ r j.1) :=
        measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1
      have hS_law : (sphereStreamMeasure E).map S = uniformSphereBatchMeasure E b := by
        change (sphereStreamMeasure E).map
          ((fun r : SphereRow E ↦ fun j : Fin b ↦ r j.1) ∘ (fun ω ↦ ω (s + 1))) = _
        rw [← Measure.map_map hg_meas (measurable_pi_apply (s + 1)),
          map_sphereStream_row h1 (s + 1), map_sphereRowMeasure_batch h1 b]
      set Rs : ℝ := ‖x₀‖ + (s : ℝ) * (Δ / 24); have hRs_nn : 0 ≤ Rs := by dsimp [Rs]; positivity
      obtain ⟨Ms, hMs⟩ := (isCompact_closedBall (0 : E) Rs).exists_bound_of_continuousOn
        (hf.continuous_alpha.add (hf.continuousOn_beta.comp_continuous
          (continuous_id.prodMk (continuous_const (y := δ + Δ / 24)))
          fun _ ↦ ⟨trivial, show 0 ≤ δ + Δ / 24 by positivity⟩)).continuousOn
      dsimp only [Pi.add_apply, comp_apply, uncurry_apply_pair, id_eq] at hMs
      have hmod_int : Integrable ((Set.univ : Set (SphereStreamSpace E)).indicator
          (fun ω ↦ (η (x s ω)) ^ 2 * (α (x s ω) + β (x s ω) (δ + η (x s ω))) ^ 2))
          (sphereStreamMeasure E) := by
        simp only [Set.indicator_univ]
        have hxs0 := hmeas_s.1.mono ((sphereStreamFiltration E).le s) le_rfl
        have hβ_cont : Continuous (fun z : E ↦ β z (δ + η z)) :=
          hf.continuousOn_beta.comp_continuous (continuous_id.prodMk (continuous_const.add hη_cont))
            fun z ↦ ⟨trivial, add_nonneg hδ.le (hη_bds z).1⟩
        have hprod_meas : Measurable (fun ω ↦
            (η (x s ω)) ^ 2 * (α (x s ω) + β (x s ω) (δ + η (x s ω))) ^ 2) :=
          ((hη_meas.comp hxs0).pow_const 2).mul
            (((hf.continuous_alpha.measurable.comp hxs0).add
              (hβ_cont.measurable.comp hxs0)).pow_const 2)
        refine Integrable.of_bound hprod_meas.aestronglyMeasurable
          ((Δ / 24) ^ 2 * (max Ms 0) ^ 2) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hx_mem : x s ω ∈ closedBall (0 : E) Rs := by
          rw [mem_closedBall, dist_zero_right]
          exact norm_rsnvrgfIter_le_of_bound _ _ _ _ _ (fun z ↦ (hη_bds z).1)
            (fun z ↦ (hη_bds z).2) x₀ s ω
        have hβ := hf.monotoneOn_beta (x s ω)
          (mem_Ici.2 (add_nonneg hδ.le (hη_bds (x s ω)).1))
          (mem_Ici.2 (add_nonneg hδ.le (div_nonneg hΔ.le (by norm_num))))
          (add_le_add_right (hη_bds (x s ω)).2 δ)
        have hMs_le : α (x s ω) + β (x s ω) (δ + Δ / 24) ≤ Ms :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMs (x s ω) hx_mem)
        have hmod_le : α (x s ω) + β (x s ω) (δ + η (x s ω)) ≤ max Ms 0 :=
          (add_le_add_right hβ _).trans (hMs_le.trans (le_max_left _ _))
        exact mul_le_mul (pow_le_pow_left₀ (hη_bds (x s ω)).1 (hη_bds (x s ω)).2 2)
          (pow_le_pow_left₀
            (add_nonneg (hf.alpha_nonneg _)
              (hf.beta_nonneg _ (add_nonneg hδ.le (hη_bds _).1)))
            hmod_le 2) (sq_nonneg _) (sq_nonneg _)
      obtain ⟨hξ_lp, _, _, horth, hξ_sq⟩ := storm_stopped_increment_orthog_and_sq_le
        ((sphereStreamFiltration E).le (s + 1)) hf hδ hb_pos
        (e_prev := e s) (x_curr := x (s + 1)) (x_prev := x s) (ξ := ξ (s + 1))
        (η := fun ω ↦ η (x s ω))
        (hmeas_s.2.sub (hgrad_cont.measurable.comp hxs_s)).stronglyMeasurable hes_lp
        hmeas_s1.1.stronglyMeasurable hxs_s.stronglyMeasurable MeasurableSet.univ
        (hg_meas.comp (measurable_pi_apply (s + 1)))
        (indep_of_indep_of_le_right (indep_sphereStreamFiltration_row h1 (s + 1))
          ((MeasurableSpace.comap_comp
            (g := fun ω : SphereStreamSpace E ↦ ω (s + 1))
            (f := fun r : SphereRow E ↦ fun j : Fin b ↦ r j.1)).symm.le.trans
            (MeasurableSpace.comap_mono hg_meas.comap_le)))
        hS_law
        (.of_forall fun ω ↦ by
          dsimp only [ξ, S]; rw [Set.indicator_univ, Nat.add_sub_cancel]; rfl)
        (.of_forall fun ω _ ↦ (hη_bds _).1)
        (.of_forall fun ω _ ↦
          norm_rsnvrgfIter_sub_succ_le f δ q b B (fun z ↦ (hη_bds z).1) x₀ s ω) hmod_int
      have hξ_step : ∫ ω, ‖ξ (s + 1) ω‖ ^ 2 ∂sphereStreamMeasure E ≤
          Real.sqrt d / (72 * (q : ℝ) * (T : ℝ) * δ) := by
        refine hξ_sq.trans ?_; rw [← integral_const_mul]
        refine (integral_mono_ae (hmod_int.const_mul _)
          (integrable_const (Real.sqrt d / (72 * (q : ℝ) * (T : ℝ) * δ)))
          (.of_forall fun ω ↦ ?_)).trans_eq (by simp)
        simp only [Set.indicator_univ]
        exact (le_of_eq (by ring)).trans
          (storm_step_variance_bound h1 hf hc hδ hΔ hT hq hK hmod_pos (x s ω))
      refine ⟨by rw [show e (s + 1) = e s + ξ (s + 1) from funext hrec]; exact hes_lp.add hξ_lp, ?_⟩
      have hin : Integrable (fun ω ↦ 2 * ⟪e s ω, ξ (s + 1) ω⟫) (sphereStreamMeasure E) :=
        (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hes_lp hξ_lp)).const_mul 2
      simp_rw [show ∀ ω, ‖e (s + 1) ω‖ ^ 2 = (‖e s ω‖ ^ 2 + 2 * ⟪e s ω, ξ (s + 1) ω⟫) +
        ‖ξ (s + 1) ω‖ ^ 2 from fun ω ↦ by rw [hrec ω]; exact norm_add_sq_real _ _]
      have hsum_int1 : Integrable (fun ω ↦ ‖e s ω‖ ^ 2 + 2 * ⟪e s ω, ξ (s + 1) ω⟫)
          (sphereStreamMeasure E) := hes_lp.norm.integrable_sq.add hin
      rw [integral_add hsum_int1 hξ_lp.norm.integrable_sq,
        integral_add (f := fun ω ↦ ‖e s ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪e s ω, ξ (s + 1) ω⟫)
          hes_lp.norm.integrable_sq hin,
        integral_const_mul, horth, mul_zero, add_zero,
        show s + 1 - k₀ = (s - k₀) + 1 by omega, Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨hek_lp, hek_var⟩ := hind k hk₀_le le_rfl
  refine ⟨hek_lp, hek_var.trans ?_⟩
  have hkq_le : ((k - k₀ : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk_sub.le
  calc Real.sqrt d / (72 * (T : ℝ) * δ) +
          ((k - k₀ : ℕ) : ℝ) * (Real.sqrt d / (72 * (q : ℝ) * (T : ℝ) * δ))
      ≤ Real.sqrt d / (72 * (T : ℝ) * δ) +
          (q : ℝ) * (Real.sqrt d / (72 * (q : ℝ) * (T : ℝ) * δ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hkq_le (by positivity)) _
    _ = Real.sqrt d / (36 * (T : ℝ) * δ) := by field_simp [hq_pos.ne', hT_pos.ne', hδ.ne']; ring

/-- First-moment estimation error bound `𝔼 ‖m_k - ∇f_δ(x_k)‖ ≤ d^{1/4} / (6 √(T δ))`. -/
theorem rsnvrgf_l1_error_le (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T q : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hK : 1 ≤ K_scale)
    (hmod_pos : ∀ z, 0 < α z + β z δ) (x₀ : E) (k : ℕ) :
    let d := Module.finrank ℝ E
    let B := rsnvrgfCheckpointBatch d δ T α β
    let b := rsnvrgfMiniBatch q d
    let η := rsnvrgfStepSize c δ Δ T K_scale α β
    ∫ ω, ‖rsnvrgfEst f δ q b B η x₀ k ω -
          gradient (ballSmoothedFun δ f) (rsnvrgfIter f δ q b B η x₀ k ω)‖
        ∂sphereStreamMeasure E ≤
      (d : ℝ) ^ (1 / 4 : ℝ) / (6 * Real.sqrt ((T : ℝ) * δ)) := by
  dsimp only
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  set d : ℕ := Module.finrank ℝ E
  obtain ⟨he_lp, hmse⟩ := rsnvrgf_mse_le h1 hf hc hδ hΔ hT hq hK hmod_pos x₀ k
  set g : SphereStreamSpace E → ℝ := fun ω ↦
    ‖rsnvrgfEst f δ q (rsnvrgfMiniBatch q d) (rsnvrgfCheckpointBatch d δ T α β)
        (rsnvrgfStepSize c δ Δ T K_scale α β) x₀ k ω -
      gradient (ballSmoothedFun δ f)
        (rsnvrgfIter f δ q (rsnvrgfMiniBatch q d) (rsnvrgfCheckpointBatch d δ T α β)
          (rsnvrgfStepSize c δ Δ T K_scale α β) x₀ k ω)‖
  set m1 : ℝ := ∫ ω, g ω ∂sphereStreamMeasure E
  have hg_lp : MemLp g 2 (sphereStreamMeasure E) := he_lp.norm
  have hvar_nn : 0 ≤ ∫ ω, (g ω - m1) ^ 2 ∂sphereStreamMeasure E :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp_eq : ∫ ω, (g ω - m1) ^ 2 ∂sphereStreamMeasure E =
      (∫ ω, g ω ^ 2 ∂sphereStreamMeasure E) - m1 ^ 2 := by
    have hsub_int : Integrable (fun ω ↦ g ω ^ 2 - 2 * m1 * g ω) (sphereStreamMeasure E) :=
      hg_lp.integrable_sq.sub ((hg_lp.integrable one_le_two).const_mul _)
    simp_rw [show ∀ ω, (g ω - m1) ^ 2 = (g ω ^ 2 - 2 * m1 * g ω) + m1 ^ 2 from fun _ ↦ by ring]
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hg_lp.integrable_sq ((hg_lp.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, g ω ^ 2 ∂sphereStreamMeasure E) - 2 * m1 * m1 + m1 ^ 2 = _; ring
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hd4_sq : ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt d := by
    rw [sq, ← Real.rpow_add hd_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hrhs_sq : ((d : ℝ) ^ (1 / 4 : ℝ) / (6 * Real.sqrt ((T : ℝ) * δ))) ^ 2 =
      Real.sqrt d / (36 * (T : ℝ) * δ) := by
    rw [div_pow, mul_pow, hd4_sq, Real.sq_sqrt (by positivity)]; ring
  have hm1_sq : m1 ^ 2 ≤ ((d : ℝ) ^ (1 / 4 : ℝ) / (6 * Real.sqrt ((T : ℝ) * δ))) ^ 2 := by
    rw [hrhs_sq]; linarith [hmse]
  have hm1_nn : 0 ≤ m1 := integral_nonneg fun _ ↦ norm_nonneg _
  nlinarith [show 0 ≤ (d : ℝ) ^ (1 / 4 : ℝ) / (6 * Real.sqrt ((T : ℝ) * δ)) by positivity]

/-- Pathwise descent telescoping inequality for `RS-NVRGF` across `n ≤ T` steps. -/
theorem rsnvrgf_pointwise_telescoping (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T q b : ℕ} {B : E → ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hK : 1 ≤ K_scale) (hmod_pos : ∀ z, 0 < α z + β z δ) (x₀ : E)
    {n : ℕ} (hnT : n ≤ T) (ω : SphereStreamSpace E) :
    let η := rsnvrgfStepSize c δ Δ T K_scale α β
    let x := rsnvrgfIter f δ q b B η x₀
    let m := rsnvrgfEst f δ q b B η x₀
    ballSmoothedFun δ f (x n ω) +
        ∑ k ∈ Finset.range n, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤
      ballSmoothedFun δ f x₀ +
        (∑ k ∈ Finset.range T, 2 * η (x k ω) *
          ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖) +
        Δ / (3 * K_scale ^ 2) := by
  dsimp only
  set η := rsnvrgfStepSize c δ Δ T K_scale α β
  set x := rsnvrgfIter f δ q b B η x₀; set m := rsnvrgfEst f δ q b B η x₀
  have hη_bds := rsnvrgfStepSize_bounds h1 hf hc hδ hΔ hT hK hmod_pos
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT_pos
  have hone_step (k : ℕ) :
      ballSmoothedFun δ f (x (k + 1) ω) +
          η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤
        ballSmoothedFun δ f (x k ω) +
          2 * η (x k ω) * ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖ +
          Δ / (3 * K_scale ^ 2 * (T : ℝ)) := by
    set zk := x k ω; set gk := gradient (ballSmoothedFun δ f) zk
    have hdesc := ballSmoothedFun_le_descent hf hc hδ zk (x (k + 1) ω)
    have hdiff_x : x (k + 1) ω - zk = -(η zk • NormedSpace.normalize (m k ω)) := by
      dsimp only [x, zk]; rw [rsnvrgfIter_succ]; abel
    have hinner : ⟪gk, x (k + 1) ω - zk⟫ ≤ -η zk * ‖gk‖ + 2 * η zk * ‖m k ω - gk‖ := by
      rw [hdiff_x, inner_neg_right, real_inner_smul_right]
      have hh := huber_inner_normalize_ge_all gk (m k ω)
      rw [norm_sub_rev] at hh; nlinarith [(hη_bds zk).1]
    have hstep_norm : ‖x (k + 1) ω - zk‖ ≤ η zk :=
      norm_rsnvrgfIter_sub_succ_le f δ q b B (fun z ↦ (hη_bds z).1) x₀ k ω
    set r : ℝ := Δ / ((α zk + β zk δ + 1) * Real.sqrt T)
    have hr_nn : 0 ≤ r := by have := hmod_pos zk; positivity
    have hC_le_r : rsnvrgfStepFactor c δ Δ T α β zk ≤ Δ / (α zk + β zk δ + 1) := by
      rw [rsnvrgfStepFactor_def]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_left hΔ.le (by have := hmod_pos zk; positivity)
          (by have := hmod_pos zk; linarith))
    have hη_le_r : η zk ≤ r := by
      dsimp only [η, r]; rw [rsnvrgfStepSize_apply]
      calc rsnvrgfStepFactor c δ Δ T α β zk / (K_scale * Real.sqrt T)
          ≤ rsnvrgfStepFactor c δ Δ T α β zk / (1 * Real.sqrt T) :=
            div_le_div_of_nonneg_left (rsnvrgfStepFactor_pos hf h1 hc hδ hΔ hT hmod_pos zk).le
              (by positivity) (by nlinarith)
        _ ≤ (Δ / (α zk + β zk δ + 1)) / (1 * Real.sqrt T) :=
            div_le_div_of_nonneg_right hC_le_r (by positivity)
        _ = Δ / ((α zk + β zk δ + 1) * Real.sqrt T) := by field_simp [hsqrtT_pos.ne']
    set ℓ : ℝ := localSmoothness c δ α β zk r
    have hℓ_pos : 0 < ℓ := by
      dsimp only [ℓ]; rw [localSmoothness_def]
      have : 0 < 2 * α zk + β zk δ + β zk (r + δ) := by
        linarith [hmod_pos zk, hf.alpha_nonneg zk, hf.beta_nonneg zk (by positivity : 0 ≤ r + δ)]
      positivity
    have hL_mono := monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ zk
      (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 hr_nn) (hstep_norm.trans hη_le_r)
    have hquad_le : localSmoothness c δ α β zk ‖x (k + 1) ω - zk‖ / 2 *
        ‖x (k + 1) ω - zk‖ ^ 2 ≤ (ℓ / 2) * (η zk) ^ 2 :=
      mul_le_mul (div_le_div_of_nonneg_right hL_mono zero_le_two)
        (pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2) (sq_nonneg _) (by positivity)
    have hC_ub : rsnvrgfStepFactor c δ Δ T α β zk ≤ Real.sqrt (2 * Δ / (3 * ℓ)) := by
      rw [rsnvrgfStepFactor_def]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hC_sq : (rsnvrgfStepFactor c δ Δ T α β zk) ^ 2 ≤ 2 * Δ / (3 * ℓ) := by
      have h := pow_le_pow_left₀ (rsnvrgfStepFactor_pos hf h1 hc hδ hΔ hT hmod_pos zk).le hC_ub 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have hη_quad : (ℓ / 2) * (η zk) ^ 2 ≤ Δ / (3 * K_scale ^ 2 * (T : ℝ)) := by
      dsimp only [η]; rw [rsnvrgfStepSize_apply, div_pow, mul_pow, Real.sq_sqrt hT_pos.le]
      calc (ℓ / 2) * (rsnvrgfStepFactor c δ Δ T α β zk ^ 2 / (K_scale ^ 2 * (T : ℝ)))
          ≤ (ℓ / 2) * ((2 * Δ / (3 * ℓ)) / (K_scale ^ 2 * (T : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC_sq (by positivity))
              (by positivity)
        _ = Δ / (3 * K_scale ^ 2 * (T : ℝ)) := by field_simp [hℓ_pos.ne', hT_pos.ne']
    linarith
  have hsum_rec (j : ℕ) : ballSmoothedFun δ f (x j ω) +
      ∑ k ∈ Finset.range j, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤
      ballSmoothedFun δ f x₀ +
        (∑ k ∈ Finset.range j, 2 * η (x k ω) * ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖) +
        (j : ℝ) * (Δ / (3 * K_scale ^ 2 * (T : ℝ))) := by
    induction j with
    | zero => simp [x]
    | succ s ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have h1' := hone_step s; linarith
  refine (hsum_rec n).trans ?_
  have hpart :
      ∑ k ∈ Finset.range n, 2 * η (x k ω) * ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖ ≤
      ∑ k ∈ Finset.range T, 2 * η (x k ω) * ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnT)
      fun k _ _ ↦ mul_nonneg (mul_nonneg zero_le_two (hη_bds _).1) (norm_nonneg _)
  have hn_le : (n : ℝ) * (Δ / (3 * K_scale ^ 2 * (T : ℝ))) ≤ Δ / (3 * K_scale ^ 2) := by
    calc (n : ℝ) * (Δ / (3 * K_scale ^ 2 * (T : ℝ)))
        ≤ (T : ℝ) * (Δ / (3 * K_scale ^ 2 * (T : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnT) (by positivity)
      _ = Δ / (3 * K_scale ^ 2) := by field_simp [hT_pos.ne']
  linarith

/-- Expectation bound `𝔼 [∑_{k < T} 2 η_k ‖m_k - ∇f_δ(x_k)‖] ≤ Δ / (3 K_scale)` on the
accumulated STORM estimation error drift. -/
theorem rsnvrgf_drift_integral_le (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ K_scale : ℝ} {T q : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hK : 1 ≤ K_scale) (hmod_pos : ∀ z, 0 < α z + β z δ) (x₀ : E) :
    let d := Module.finrank ℝ E
    let B := rsnvrgfCheckpointBatch d δ T α β
    let b := rsnvrgfMiniBatch q d
    let η := rsnvrgfStepSize c δ Δ T K_scale α β
    let D : SphereStreamSpace E → ℝ := fun ω ↦
      ∑ k ∈ Finset.range T, 2 * η (rsnvrgfIter f δ q b B η x₀ k ω) *
        ‖rsnvrgfEst f δ q b B η x₀ k ω -
          gradient (ballSmoothedFun δ f) (rsnvrgfIter f δ q b B η x₀ k ω)‖
    Integrable D (sphereStreamMeasure E) ∧
      ∫ ω, D ω ∂sphereStreamMeasure E ≤ Δ / (3 * K_scale) := by
  dsimp only
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  set d : ℕ := Module.finrank ℝ E; set B := rsnvrgfCheckpointBatch d δ T α β
  set b := rsnvrgfMiniBatch q d; set η := rsnvrgfStepSize c δ Δ T K_scale α β
  set x := rsnvrgfIter f δ q b B η x₀; set m := rsnvrgfEst f δ q b B η x₀
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hd4_pos : 0 < (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT_pos
  have hη_bds := rsnvrgfStepSize_bounds h1 hf hc hδ hΔ hT hK hmod_pos
  have hη_meas : Measurable η :=
    (continuous_rsnvrgfStepSize h1 hf hc hδ hΔ.le hmod_pos).measurable
  have hgrad_cont := continuous_gradient_ballSmoothedFun hf hδ
  have hη_ub (z : E) : 2 * η z ≤
      2 * Δ * Real.sqrt δ / ((d : ℝ) ^ (1 / 4 : ℝ) * K_scale * Real.sqrt T) := by
    dsimp only [η]; rw [rsnvrgfStepSize_apply]
    calc 2 * (rsnvrgfStepFactor c δ Δ T α β z / (K_scale * Real.sqrt T))
        ≤ 2 * ((Δ * Real.sqrt δ / (d : ℝ) ^ (1 / 4 : ℝ)) / (K_scale * Real.sqrt T)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
            zero_le_two
          rw [rsnvrgfStepFactor_def]
          exact min_le_left _ _
      _ = 2 * Δ * Real.sqrt δ / ((d : ℝ) ^ (1 / 4 : ℝ) * K_scale * Real.sqrt T) := by ring
  have hterm_int (k : ℕ) : Integrable (fun ω ↦ 2 * η (x k ω) *
      ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖) (sphereStreamMeasure E) := by
    obtain ⟨he_lp, _⟩ := rsnvrgf_mse_le h1 hf hc hδ hΔ hT hq hK hmod_pos x₀ k
    have hmeas_k := measurable_rsnvrgfState hf.locallyLipschitz.continuous δ q b
      (measurable_rsnvrgfCheckpointBatch hf d hδ T) hη_meas x₀ k
    have hxk0 := hmeas_k.1.mono ((sphereStreamFiltration E).le k) le_rfl
    have hmk0 := hmeas_k.2.mono ((sphereStreamFiltration E).le (k + 1)) le_rfl
    have hsm : StronglyMeasurable (fun ω ↦ 2 * η (x k ω) *
        ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖) :=
      ((measurable_const.mul (hη_meas.comp hxk0)).mul
        ((hmk0.sub (hgrad_cont.measurable.comp hxk0)).norm)).stronglyMeasurable
    refine Integrable.mono' ((he_lp.integrable one_le_two).norm.const_mul (2 * (Δ / 24)))
      hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (hη_bds _).1) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hη_bds _).2 zero_le_two) (norm_nonneg _)
  refine ⟨integrable_finsetSum _ fun k _ ↦ hterm_int k, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ hterm_int k]
  have hstep (k : ℕ) : ∫ ω, 2 * η (x k ω) * ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖
        ∂sphereStreamMeasure E ≤ Δ / (3 * K_scale * (T : ℝ)) := by
    obtain ⟨he_lp, _⟩ := rsnvrgf_mse_le h1 hf hc hδ hΔ hT hq hK hmod_pos x₀ k
    have hl1 := rsnvrgf_l1_error_le h1 hf hc hδ hΔ hT hq hK hmod_pos x₀ k
    set C0 : ℝ := 2 * Δ * Real.sqrt δ / ((d : ℝ) ^ (1 / 4 : ℝ) * K_scale * Real.sqrt T)
    have hmono := integral_mono (hterm_int k) ((he_lp.integrable one_le_two).norm.const_mul C0)
      fun ω ↦ mul_le_mul_of_nonneg_right (hη_ub (x k ω)) (norm_nonneg _)
    rw [integral_const_mul] at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_left hl1 (by positivity)).trans_eq ?_)
    dsimp [C0]; rw [Real.sqrt_mul hT_pos.le, show Module.finrank ℝ E = d from rfl]
    have hsqrtd_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
    have hK_ne : K_scale ≠ 0 := by linarith
    field_simp [hd4_pos.ne', hK_ne, hsqrtT_pos.ne', hsqrtd_ne]
    rw [Real.sq_sqrt hT_pos.le]; ring
  calc ∑ k ∈ Finset.range T, ∫ ω, 2 * η (x k ω) *
          ‖m k ω - gradient (ballSmoothedFun δ f) (x k ω)‖ ∂sphereStreamMeasure E
      ≤ ∑ _k ∈ Finset.range T, (Δ / (3 * K_scale * (T : ℝ))) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (T : ℝ) * (Δ / (3 * K_scale * (T : ℝ))) := by simp
    _ = Δ / (3 * K_scale) := by field_simp [hT_pos.ne']

end Convergence

end Papers.arxiv_2508_13496

end
