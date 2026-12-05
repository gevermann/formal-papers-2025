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

public import Papers.arxiv_2508_13496.ConvergenceRSNGF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# High-Probability Convergence and Sample Complexity of `RS-NGF`

Formalizes the unconditional high-probability convergence theorem (`rsngf_high_prob_convergence`)
and `Õ(d^{3/2} δ⁻¹ ε⁻⁴)` Goldstein-stationarity sample complexity (`thm:result_nsgd`, Appendix D.4)
of Algorithm 2 (`RS-NGF`) in Xia, Lin, and Deng (`arXiv:2508.13496`) under standard Lean axioms.

## Main declarations

* `rsngf_high_prob_sublevel_and_sum_le`, `rsngf_high_prob_weighted_grad_le_of_le_stepSize`,
  `rsngf_high_prob_convergence`: Freedman-martingale sublevel invariance and weighted gradient norm
  convergence of `RS-NGF` with equality step size `rsngfStepSize` and literal `rsngfBatchSize`.
* `rsngfScaledConst`, `rsngfSublevelStepLowerBound`, `rsngfSublevelBatchBound`: compact-sublevel
  bounds exhibiting explicit `d^{-1/4} δ^{1/2}` step-factor scaling and `O(T d^{1/2} δ)` batches.
* `rsngf_goldstein_stationary_sample_complexity`, `exists_rsngf_complexity_horizon`,
  `rsngf_exists_horizon_sample_complexity`: high-probability `(δ, ε)`-approximate Goldstein
  stationarity and combined `Õ(d^{3/2} δ⁻¹ ε⁻⁴)` evaluation complexity guarantee.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti TauCeti.Probability Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Unconditional High-Probability Convergence of `RS-NGF` -/

section MainConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- High-probability sublevel invariance and cumulative weighted gradient bound under any
measurable nonnegative step-size schedule `η` bounded above by `rsngfStepSize`. -/
theorem rsngf_high_prob_sublevel_and_sum_le (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ}
    {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ f_star p : ℝ} {x₀ : E} (hf : HasSubgradGrowth f α β)
    (hmod_pos : ∀ z, 0 < α z + β z δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ ballSmoothedFun δ f z)
    (hΔ_init : ballSmoothedFun δ f x₀ - f_star ≤ Δ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) {η : E → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ z, 0 ≤ η z)
    (hη_le : ∀ z, η z ≤ rsngfStepSize c δ Δ p T α β z) :
    let B := rsngfBatchSize c δ Δ T α β; let x := rsngfIter f δ B η x₀
    1 - p ≤ (sphereStreamMeasure E).real {ω |
      (∀ k < T, ballSmoothedFun δ f (x k ω) - f_star ≤ 2 * Δ) ∧
      ∑ k ∈ Finset.range T, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤ 2 * Δ} := by
  dsimp only; have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  set B := rsngfBatchSize c δ Δ T α β; set x := rsngfIter f δ B η x₀
  set fδ := ballSmoothedFun δ f; set μ := sphereStreamMeasure E; set ℱ := sphereStreamFiltration E
  rcases eq_or_lt_of_le hT with hT1 | hT2
  · subst hT1
    have hall : ∀ ω : SphereStreamSpace E, (∀ k < 1, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        ∑ k ∈ Finset.range 1, η (x k ω) * ‖gradient fδ (x k ω)‖ ≤ 2 * Δ := fun ω ↦ by
      have h2_le : (2 : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) / p := by
        rw [Nat.cast_one, mul_one, le_div_iff₀ hp.1]; linarith [hp.2]
      have hlog2p : (1 / 2 : ℝ) < Real.log (2 * ((1 : ℕ) : ℝ) / p) := by
        linarith [Real.log_le_log zero_lt_two h2_le, Real.log_two_gt_d9]
      have hη0_c1 := eta_mul_c1_le hΔ_pos hp le_rfl hη_le (hmod_pos x₀)
      rw [Nat.cast_one, Real.sqrt_one, mul_one] at hη0_c1
      have hη0_le : η x₀ * (α x₀ + β x₀ δ) ≤ Δ / 6 := hη0_c1.trans <|
        div_le_div_of_nonneg_left hΔ_pos.le (by positivity) (by linarith)
      refine ⟨fun k hk ↦ by interval_cases k; rw [show x 0 ω = x₀ by simp [x]]; linarith, ?_⟩
      rw [Finset.sum_range_one, show x 0 ω = x₀ by simp [x]]
      linarith [mul_le_mul_of_nonneg_left (norm_gradient_ballSmoothedFun_le hf hδ x₀) (hη_nn x₀)]
    have huniv : {ω | (∀ k < 1, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        ∑ k ∈ Finset.range 1, η (x k ω) * ‖gradient fδ (x k ω)‖ ≤ 2 * Δ} = Set.univ :=
      eq_univ_of_forall hall
    rw [huniv, probReal_univ]; linarith [hp.1]
  set L_p := Real.log (2 * (T : ℝ) / p)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hLp_gt := four_thirds_lt_log_two_mul_div hp hT2; have hLp_pos : 0 < L_p := by linarith
  have hB_meas := measurable_rsngfBatchSize hf h1 hc hδ hΔ_pos.le hT hmod_pos
  let Φ (q : E × SphereRow E) := -η q.1 * (rsngfInnerSample f δ B q - rsngfMeanInner f δ B q.1)
  have hΦ_meas : Measurable Φ := (hη_meas.neg.comp measurable_fst).mul
    ((measurable_rsngfInnerSample hf hδ hB_meas).sub
      ((measurable_rsngfMeanInner h1 hf hδ hB_meas).comp measurable_fst))
  let X (i : ℕ) (ω : SphereStreamSpace E) : ℝ := match i with | 0 => 0 | s + 1 => Φ (x s ω, ω s)
  set c_max := Δ / (8 * L_p); set b := Δ / 5; set G := Δ ^ 2 / (192 * L_p)
  have h6sqrtT : (8 : ℝ) ≤ 6 * Real.sqrt T := by
    have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt T := Real.sqrt_le_sqrt (Nat.ofNat_le_cast.2 hT2)
    have hsq : (8 : ℝ) ^ 2 ≤ (6 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hΦ_le_cmax (z : E) (r : SphereRow E) : |Φ (z, r)| ≤ c_max := by
    have h1_abs := (abs_inner_normalize_le (gradient fδ z)
      (batchTwoPointEstimator f δ z (fun j : Fin (B z) ↦ r j.1))).trans
      (norm_gradient_ballSmoothedFun_le hf hδ z)
    have h2_abs := (abs_rsngfMeanInner_le h1 f δ B z).trans
      (norm_gradient_ballSmoothedFun_le hf hδ z)
    have hΦ_abs : |Φ (z, r)| ≤ 2 * (η z * (α z + β z δ)) := by
      dsimp [Φ]; rw [rsngfInnerSample_apply, abs_mul, abs_neg, abs_of_nonneg (hη_nn z)]
      exact (mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (show _ ≤ 2 * (α z + β z δ) by linarith)) (hη_nn z)).trans_eq (by ring)
    exact (hΦ_abs.trans (mul_le_mul_of_nonneg_left
      (eta_mul_c1_le hΔ_pos hp hT hη_le (hmod_pos z)) zero_le_two)).trans <|
      (show 2 * (Δ / (12 * L_p * Real.sqrt T)) = Δ / ((6 * Real.sqrt T) * L_p) by ring).trans_le
        (div_le_div_of_nonneg_left hΔ_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right h6sqrtT hLp_pos.le))
  have hx_meas (s : ℕ) := measurable_rsngfIter hf.locallyLipschitz.continuous δ hB_meas hη_meas x₀ s
  have hX_meas (s : ℕ) : StronglyMeasurable[ℱ (s + 1)] (X (s + 1)) :=
    (hΦ_meas.comp (((hx_meas s).mono (ℱ.mono (Nat.le_succ s)) le_rfl).prodMk
      (measurable_sphereStream_row s))).stronglyMeasurable
  have hX_bdd (s : ℕ) (ω : SphereStreamSpace E) : |X (s + 1) ω| ≤ c_max := hΦ_le_cmax (x s ω) (ω s)
  have hX_mds (s : ℕ) : μ[X (s + 1) | ℱ s] =ᵐ[μ] 0 := by
    filter_upwards [condExp_row_comp_ae h1 (hx_meas s) hΦ_meas hΦ_le_cmax] with ω hω
    simp only [Pi.zero_apply]; rw [hω]
    set z := x s ω; have h1_int := integrable_row_inner_normalize h1 hf hδ B z
    dsimp [Φ]; rw [integral_const_mul, integral_sub h1_int (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, ← rsngfMeanInner_apply f δ B (x s ω)]
    change -η z * (rsngfMeanInner f δ B z - rsngfMeanInner f δ B z) = 0; simp
  have hX_cond_sq (s : ℕ) :
      ∀ᵐ ω ∂μ, μ[fun ω' ↦ (X (s + 1) ω') ^ 2 | ℱ s] ω ≤ Δ ^ 2 / (192 * L_p * T) := by
    let Φ2 (q : E × SphereRow E) := (Φ q) ^ 2
    filter_upwards [condExp_row_comp_ae h1 (hx_meas s) ((continuous_pow 2).measurable.comp hΦ_meas)
      (M := c_max ^ 2) fun z r ↦ (abs_of_nonneg (sq_nonneg _)).trans_le
        ((sq_abs (Φ (z, r))).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hΦ_le_cmax z r) 2))]
      with ω hω
    rw [show μ[fun ω' ↦ (X (s + 1) ω') ^ 2 | ℱ s] ω = ∫ r, Φ2 (x s ω, r) ∂sphereRowMeasure E
      from hω]
    set z := x s ω; let u (r : SphereRow E) := rsngfInnerSample f δ B (z, r)
    have hu_int : Integrable u (sphereRowMeasure E) := integrable_row_inner_normalize h1 hf hδ B z
    have hu_sq (r : SphereRow E) : (u r) ^ 2 ≤ (α z + β z δ) ^ 2 := by
      dsimp only [u]; rw [rsngfInnerSample_apply]
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_inner_normalize_le _ _).trans (norm_gradient_ballSmoothedFun_le hf hδ z)) 2)
    have hu2_int : Integrable (fun r ↦ (u r) ^ 2) (sphereRowMeasure E) :=
      Integrable.of_bound (hu_int.aestronglyMeasurable.pow 2) ((α z + β z δ) ^ 2)
        (.of_forall fun r ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hu_sq r))
    have hvar_u : ∫ r, (u r - rsngfMeanInner f δ B z) ^ 2 ∂sphereRowMeasure E ≤
        (α z + β z δ) ^ 2 := by
      rw [rsngfMeanInner_apply]
      exact (sq_integral_and_centered_sq_le hu_int hu2_int).2.trans
        ((integral_mono hu2_int (integrable_const _) hu_sq).trans_eq
          (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
    have hΦ2_int : ∫ r, Φ2 (z, r) ∂sphereRowMeasure E ≤ (η z * (α z + β z δ)) ^ 2 := by
      rw [show (fun r ↦ Φ2 (z, r)) = fun r ↦ (η z) ^ 2 * (u r - rsngfMeanInner f δ B z) ^ 2 by
        ext r; dsimp [Φ2, Φ, u]; ring, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hvar_u (sq_nonneg _)).trans_eq (by ring)
    exact (hΦ2_int.trans (pow_le_pow_left₀ (mul_nonneg (hη_nn z) (hmod_pos z).le)
      (eta_mul_c1_le hΔ_pos hp hT hη_le (hmod_pos z)) 2)).trans <|
      (show (Δ / (12 * L_p * Real.sqrt T)) ^ 2 = Δ ^ 2 / (144 * L_p ^ 2 * T) by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hT_pos.le]; ring).trans_le
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith) hT_pos.le))
  have hpqv_ae : ∀ᵐ ω ∂μ,
      MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range T))).2
      fun s _ ↦ hX_cond_sq s] with ω hω
    rw [predictableQuadVariation_martingalePartialSum_eq, ← sum_range_succ_eq_sum_Icc]
    refine (Finset.sum_le_sum fun s hs ↦ by simpa using hω s hs).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [G]
    field_simp [hT_pos.ne', hLp_pos.ne']
  set E_bad : Set (SphereStreamSpace E) := {ω | ∃ m ≤ T, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|}
  have htail_le : μ.real E_bad ≤ p := by
    let N_pqv := {ω | ¬ MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G}
    have hN_null : μ N_pqv = 0 := by simpa [N_pqv, ae_iff] using hpqv_ae
    have hsub_bad : E_bad ⊆ {ω | (∃ m ≤ T, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
        MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G} ∪ N_pqv :=
      fun ω hω ↦ if hq :
          MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G
        then Or.inl ⟨hω, hq⟩ else Or.inr hq
    have hfreed := martingaleDiff_freedman_bound (n := T) (ℱ := ℱ) (μ := μ) (X := X)
      (c := c_max) (b := b) (G := G) (fun k _ ↦ hX_meas k) (fun k _ ↦ hX_mds k)
      (by dsimp [c_max]; positivity) (fun k _ ↦ .of_forall (hX_bdd k))
      (by dsimp [b]; positivity) (by dsimp [G]; positivity)
    have hexp_le : -b ^ 2 / (2 * G + 2 * c_max * b / 3) ≤ -L_p := by
      rw [show -b ^ 2 / (2 * G + 2 * c_max * b / 3) = -(96 / 65 : ℝ) * L_p by
        dsimp [G, c_max, b]; field_simp [hΔ_pos.ne', hLp_pos.ne']; ring]; linarith
    have h2Tp : 0 < 2 * (T : ℝ) / p := div_pos (by positivity) hp.1
    calc μ.real E_bad
        ≤ μ.real _ + μ.real N_pqv := (measureReal_mono hsub_bad).trans (measureReal_union_le _ _)
      _ = μ.real _ := by simp [Measure.real, hN_null]
      _ ≤ 2 * Real.exp (-L_p) :=
          hfreed.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) zero_le_two)
      _ = p / T := by dsimp [L_p]; rw [Real.exp_neg, Real.exp_log h2Tp]
                      field_simp [hp.1.ne', hT_pos.ne']
      _ ≤ p := div_le_self hp.1.le (Nat.one_le_cast.2 hT)
  have hgood_sub : E_badᶜ ⊆ {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
      ∑ k ∈ Finset.range T, η (x k ω) * ‖gradient fδ (x k ω)‖ ≤ 2 * Δ} := by
    intro ω hω; rw [mem_compl_iff, mem_ofPred_eq] at hω; push Not at hω
    have hstep_ineq (s : ℕ) : (fδ (x (s + 1) ω) - fδ (x s ω)) +
        η (x s ω) * ‖gradient fδ (x s ω)‖ ≤ X (s + 1) ω + (127 / 160 : ℝ) * Δ / T := by
      set z := x s ω; set g_s := batchTwoPointEstimator f δ z (fun j : Fin (B z) ↦ ω s j.1)
      have hdesc := ballSmoothedFun_le_descent hf hc hδ z (x (s + 1) ω)
      have hdx_eq : x (s + 1) ω - z = -(η z • NormedSpace.normalize g_s) := by
        dsimp [x, z, g_s]; rw [rsngfIter_succ, sub_sub_cancel_left]
      have hdx_le : ‖x (s + 1) ω - z‖ ≤ η z := by
        rw [hdx_eq, norm_neg, norm_smul, Real.norm_of_nonneg (hη_nn z)]
        exact (mul_le_mul_of_nonneg_left (norm_normalize_le_one _) (hη_nn z)).trans_eq (mul_one _)
      have hin_eq : ⟪gradient fδ z, x (s + 1) ω - z⟫ = -η z * ‖gradient fδ z‖ + X (s + 1) ω +
          η z * (‖gradient fδ z‖ - rsngfMeanInner f δ B z) := by
        rw [hdx_eq, inner_neg_right, real_inner_smul_right]
        dsimp [X, Φ, z, g_s]; rw [rsngfInnerSample_apply]; ring
      have hmono := monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ z
        (norm_nonneg _) (hη_nn z) hdx_le
      have hquad_le : localSmoothness c δ α β z ‖x (s + 1) ω - z‖ / 2 * ‖x (s + 1) ω - z‖ ^ 2 ≤
          (3 / 32 : ℝ) * Δ / T := by
        rw [show localSmoothness c δ α β z ‖x (s + 1) ω - z‖ / 2 * ‖x (s + 1) ω - z‖ ^ 2 =
          (‖x (s + 1) ω - z‖ ^ 2 * localSmoothness c δ α β z ‖x (s + 1) ω - z‖) / 2 by ring]
        exact (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdx_le 2)
          hmono (localSmoothness_nonneg hf (zero_le_one.trans hc) hδ (norm_nonneg _) z)
          (sq_nonneg _)) zero_le_two).trans
          (rsngf_step_smooth_le hf h1 hc hδ hΔ_pos hp hT2 hη_nn hη_le (hmod_pos z))
      have hbias : η z * (‖gradient fδ z‖ - rsngfMeanInner f δ B z) ≤ (7 / 10 : ℝ) * Δ / T :=
        rsngf_step_bias_le h1 hf hc hδ hΔ_pos hp hT2 hη_nn hη_le (hmod_pos z)
      have hfrac : (3 / 32 : ℝ) * Δ / T + (7 / 10 : ℝ) * Δ / T = (127 / 160 : ℝ) * Δ / T := by ring
      dsimp only [fδ, z] at hdesc hin_eq hquad_le hbias ⊢; linarith
    have htele (m : ℕ) (hm : m ≤ T) :
        (fδ (x m ω) - fδ x₀) + ∑ s ∈ Finset.range m, η (x s ω) * ‖gradient fδ (x s ω)‖ ≤ Δ := by
      have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.range m) ↦ hstep_ineq s
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun s ↦ fδ (x s ω)),
        show x 0 ω = x₀ by simp [x], Finset.sum_add_distrib,
        sum_range_succ_eq_sum_Icc (fun i ↦ X i ω) m, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hsum
      have hm_le : (m : ℝ) * ((127 / 160 : ℝ) * Δ / T) ≤ (127 / 160 : ℝ) * Δ :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) (by positivity)).trans_eq
          (mul_div_cancel₀ _ hT_pos.ne')
      have hmart : ∑ i ∈ Finset.Icc 1 m, X i ω ≤ Δ / 5 := (le_abs_self _).trans (hω m hm).le
      linarith
    refine ⟨fun k hk ↦ ?_, by linarith [htele T le_rfl, hf_low (x T ω)]⟩
    linarith [htele k hk.le, Finset.sum_nonneg fun s (_ : s ∈ Finset.range k) ↦
      mul_nonneg (hη_nn (x s ω)) (norm_nonneg (gradient fδ (x s ω)))]
  have huniv : (1 : ℝ) ≤ μ.real E_bad + μ.real E_badᶜ :=
    probReal_univ.symm.trans_le <| (union_compl_self E_bad) ▸ measureReal_union_le E_bad E_badᶜ
  exact (by linarith : 1 - p ≤ μ.real E_badᶜ).trans (measureReal_mono hgood_sub)

/-- Weighted gradient bound `2 * Δ / ∑ η(x_k)` under any positive measurable `η ≤ rsngfStepSize`. -/
theorem rsngf_high_prob_weighted_grad_le_of_le_stepSize (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ f_star p : ℝ} {x₀ : E}
    (hf : HasSubgradGrowth f α β) (hmod_pos : ∀ z, 0 < α z + β z δ) (hc : 1 ≤ c) (hδ : 0 < δ)
    (hΔ_pos : 0 < Δ) (hf_low : ∀ z, f_star ≤ ballSmoothedFun δ f z)
    (hΔ_init : ballSmoothedFun δ f x₀ - f_star ≤ Δ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) {η : E → ℝ} (hη_meas : Measurable η) (hη_pos : ∀ z, 0 < η z)
    (hη_le : ∀ z, η z ≤ rsngfStepSize c δ Δ p T α β z) :
    let B := rsngfBatchSize c δ Δ T α β; let x := rsngfIter f δ B η x₀
    1 - p ≤ (sphereStreamMeasure E).real {ω |
      (∀ k < T, ballSmoothedFun δ f (x k ω) - f_star ≤ 2 * Δ) ∧
      (∑ k ∈ Finset.range T, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) /
        (∑ k ∈ Finset.range T, η (x k ω)) ≤ 2 * Δ / (∑ k ∈ Finset.range T, η (x k ω))} := by
  dsimp only; have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  refine (rsngf_high_prob_sublevel_and_sum_le h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init hp hT
    hη_meas (fun z ↦ (hη_pos z).le) hη_le).trans
    (measureReal_mono fun ω ⟨hsub, hsum⟩ ↦ ⟨hsub, div_le_div_of_nonneg_right hsum
      (Finset.sum_pos (fun _ _ ↦ hη_pos _) (Finset.nonempty_range_iff.2 (by omega))).le⟩)

/-- Unconditional high-probability convergence of `RS-NGF` with equality step size `rsngfStepSize`
and literal batch size `rsngfBatchSize`. -/
theorem rsngf_high_prob_convergence (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ}
    {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ f_star p : ℝ} {x₀ : E} (hf : HasSubgradGrowth f α β)
    (hmod_pos : ∀ z, 0 < α z + β z δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ ballSmoothedFun δ f z)
    (hΔ_init : ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} (hT : 1 ≤ T) :
    let B := rsngfBatchSize c δ Δ T α β; let η := rsngfStepSize c δ Δ p T α β
    let x := rsngfIter f δ B η x₀
    let C_step := fun k ω ↦ rsngfStepFactor c δ Δ T α β (x k ω)
    let η_step := fun k ω ↦ η (x k ω)
    let C_path := fun ω ↦ (∑ k ∈ Finset.range T, C_step k ω) / (T : ℝ)
    1 - p ≤ (sphereStreamMeasure E).real {ω |
      (∀ k < T, ballSmoothedFun δ f (x k ω) - f_star ≤ 2 * Δ) ∧
      (∑ k ∈ Finset.range T, η_step k ω * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) /
        (∑ k ∈ Finset.range T, η_step k ω) ≤
        2 * Δ * Real.log (2 * T / p) / (C_path ω * Real.sqrt T)} := by
  dsimp only; have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  set B := rsngfBatchSize c δ Δ T α β; set η := rsngfStepSize c δ Δ p T α β
  set x := rsngfIter f δ B η x₀
  have hη_meas := measurable_rsngfStepSize hf h1 p hc hδ hΔ_pos.le hT hmod_pos
  have hη_pos (z : E) : 0 < η z := rsngfStepSize_pos hf h1 hc hδ hΔ_pos hp hT (hmod_pos z)
  refine (rsngf_high_prob_weighted_grad_le_of_le_stepSize h1 hf hmod_pos hc hδ hΔ_pos hf_low
    hΔ_init hp hT hη_meas hη_pos fun _ ↦ le_rfl).trans
    (measureReal_mono fun ω ⟨hsub, hgrad⟩ ↦ ⟨hsub, hgrad.trans_eq ?_⟩)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT_pos
  have hlog_pos := log_two_mul_div_pos hp hT
  have hsum_C_pos : 0 < ∑ k ∈ Finset.range T, rsngfStepFactor c δ Δ T α β (x k ω) :=
    Finset.sum_pos (fun _ _ ↦ rsngfStepFactor_pos hf h1 hc hδ hΔ_pos T (hmod_pos _))
      (Finset.nonempty_range_iff.2 (by omega))
  have hsum_η : ∑ k ∈ Finset.range T, η (x k ω) =
      (∑ k ∈ Finset.range T, rsngfStepFactor c δ Δ T α β (x k ω)) /
        (Real.log (2 * T / p) * Real.sqrt T) := by
    simp_rw [η, rsngfStepSize_apply, ← Finset.sum_div]
  rw [hsum_η]; field_simp [hlog_pos.ne', hsqrtT_pos.ne', hT_pos.ne', hsum_C_pos.ne']
  rw [Real.sq_sqrt hT_pos.le]

end MainConvergence

/-! ### 2. Level-Bounded Sample Complexity and `(δ, ε)`-Goldstein Stationarity -/

section SampleComplexity

/-- Dimension- and smoothing-radius-independent constant `c₀(c, Δ, M)` such that
`(c₀ / max 1 √δ) * (d ^ (-1/4) * √δ) ≤ rsngfSublevelStepLowerBound`. -/
def rsngfScaledConst (c Δ M : ℝ) : ℝ :=
  min (Δ / (12 * (M + 1))) (min (Real.sqrt (Δ / (3 * c * M))) (2 * Δ / Real.sqrt (c * M)))

/-- Pointwise evaluation formula for `rsngfScaledConst`. -/
@[simp] theorem rsngfScaledConst_apply (c Δ M : ℝ) :
    rsngfScaledConst c Δ M =
      min (Δ / (12 * (M + 1)))
        (min (Real.sqrt (Δ / (3 * c * M))) (2 * Δ / Real.sqrt (c * M))) := by rfl

/-- Strict positivity of `rsngfScaledConst`. -/
theorem rsngfScaledConst_pos {c Δ M : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hM : 0 < M) :
    0 < rsngfScaledConst c Δ M := by
  rw [rsngfScaledConst_apply]
  exact lt_min (by positivity) (lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Minimum of `α z + β z δ` over the `2 * Δ`-sublevel set of `ballSmoothedFun δ f`. -/
def rsngfSublevelMinMod (f : E → ℝ) (δ f_star Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) : ℝ :=
  sInf ((fun z : E ↦ α z + β z δ) '' {z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ})

/-- Pointwise evaluation formula for `rsngfSublevelMinMod`. -/
@[simp] theorem rsngfSublevelMinMod_apply (f : E → ℝ) (δ f_star Δ : ℝ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : rsngfSublevelMinMod f δ f_star Δ α β =
      sInf ((fun z : E ↦ α z + β z δ) '' {z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ}) := by rfl

/-- Maximum of `α z + β z (max (2 * δ) (Δ + δ))` over the `2 * Δ`-sublevel set of `f_δ`. -/
def rsngfSublevelMaxMod (f : E → ℝ) (δ f_star Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) : ℝ :=
  sSup ((fun z : E ↦ α z + β z (max (2 * δ) (Δ + δ))) ''
    {z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ})

/-- Pointwise evaluation formula for `rsngfSublevelMaxMod`. -/
@[simp] theorem rsngfSublevelMaxMod_apply (f : E → ℝ) (δ f_star Δ : ℝ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : rsngfSublevelMaxMod f δ f_star Δ α β =
      sSup ((fun z : E ↦ α z + β z (max (2 * δ) (Δ + δ))) ''
        {z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ}) := by rfl

/-- Uniform `Θ(d^{-1/4} δ^{1/2})` step-factor lower bound on the `2 * Δ`-sublevel set. -/
def rsngfSublevelStepLowerBound (f : E → ℝ) (c δ f_star Δ : ℝ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : ℝ :=
  let M := rsngfSublevelMaxMod f δ f_star Δ α β
  let ℓ_max := c * Real.sqrt (Module.finrank ℝ E) * M / δ
  min (Δ / (12 * (M + 1))) (min (Real.sqrt (Δ / (3 * ℓ_max))) (2 * Δ / Real.sqrt ℓ_max))

/-- Pointwise evaluation formula for `rsngfSublevelStepLowerBound`. -/
@[simp] theorem rsngfSublevelStepLowerBound_apply (f : E → ℝ) (c δ f_star Δ : ℝ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : rsngfSublevelStepLowerBound f c δ f_star Δ α β =
      let M := rsngfSublevelMaxMod f δ f_star Δ α β
      let ℓ_max := c * Real.sqrt (Module.finrank ℝ E) * M / δ
      min (Δ / (12 * (M + 1)))
        (min (Real.sqrt (Δ / (3 * ℓ_max))) (2 * Δ / Real.sqrt ℓ_max)) := by rfl

/-- Uniform `O(T * d^{1/2} * δ)` mini-batch upper bound on the `2 * Δ`-sublevel set. -/
def rsngfSublevelBatchBound (f : E → ℝ) (c δ f_star Δ : ℝ) (T : ℕ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : ℕ :=
  let m := rsngfSublevelMinMod f δ f_star Δ α β; let M := rsngfSublevelMaxMod f δ f_star Δ α β
  Nat.ceil (32 * Real.sqrt (2 * Real.pi) * (M ^ 2 / (c * m)) *
    (T : ℝ) * Real.sqrt (Module.finrank ℝ E) * δ)

/-- Pointwise evaluation formula for `rsngfSublevelBatchBound`. -/
@[simp] theorem rsngfSublevelBatchBound_apply (f : E → ℝ) (c δ f_star Δ : ℝ) (T : ℕ) (α : E → ℝ)
    (β : E → ℝ → ℝ) : rsngfSublevelBatchBound f c δ f_star Δ T α β =
      let m := rsngfSublevelMinMod f δ f_star Δ α β; let M := rsngfSublevelMaxMod f δ f_star Δ α β
      Nat.ceil (32 * Real.sqrt (2 * Real.pi) * (M ^ 2 / (c * m)) *
        (T : ℝ) * Real.sqrt (Module.finrank ℝ E) * δ) := by rfl

/-- Explicit `d^{-1/4} δ^{1/2}` lower bound on `rsngfSublevelStepLowerBound` for all `1 ≤ d`
and `0 < δ`. -/
theorem rsngfScaledConst_le_rsngfSublevelStepLowerBound (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} {c δ f_star Δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hΔ : 0 < Δ) (hM : 0 < rsngfSublevelMaxMod f δ f_star Δ α β) :
    let M := rsngfSublevelMaxMod f δ f_star Δ α β
    (rsngfScaledConst c Δ M / max 1 (Real.sqrt δ)) *
        ((Module.finrank ℝ E : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) ≤
      rsngfSublevelStepLowerBound f c δ f_star Δ α β := by
  dsimp only; set d : ℝ := (Module.finrank ℝ E : ℝ); set M := rsngfSublevelMaxMod f δ f_star Δ α β
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h1; have hd_pos : 0 < d := by linarith
  have hsqrt_d_pos := Real.sqrt_pos.2 hd_pos; have hsqrt_δ_pos := Real.sqrt_pos.2 hδ
  have hmax_ge1 : (1 : ℝ) ≤ max 1 (Real.sqrt δ) := le_max_left _ _
  have hδ_ratio := (div_le_one (by linarith : 0 < max 1 (Real.sqrt δ))).2 (le_max_right _ _)
  have hd_le1 : d ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
  have hd_pow : d ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt d))⁻¹ := by
    rw [Real.rpow_neg hd_pos.le, show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
      Real.rpow_mul hd_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hc0_div := div_le_self (rsngfScaledConst_pos hc hΔ hM).le hmax_ge1
  rw [rsngfSublevelStepLowerBound_apply]; dsimp only
  refine le_min ?_ (le_min ?_ ?_)
  · have hmul : d ^ (-(1 / 4 : ℝ)) * (Real.sqrt δ / max 1 (Real.sqrt δ)) ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) hδ_ratio).trans hd_le1
    calc (rsngfScaledConst c Δ M / max 1 (Real.sqrt δ)) * (d ^ (-(1 / 4 : ℝ)) * Real.sqrt δ)
        = rsngfScaledConst c Δ M * (d ^ (-(1 / 4 : ℝ)) * (Real.sqrt δ / max 1 (Real.sqrt δ))) := by
          ring
      _ ≤ (Δ / (12 * (M + 1))) * 1 :=
          mul_le_mul (min_le_left _ _) hmul (by positivity) (by positivity)
      _ = Δ / (12 * (M + 1)) := mul_one _
  · have hsqrt_eq : Real.sqrt (Δ / (3 * c * M)) * (d ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) =
        Real.sqrt (Δ / (3 * (c * Real.sqrt d * M / δ))) := by
      rw [hd_pow, show (Real.sqrt (Real.sqrt d))⁻¹ * Real.sqrt δ = Real.sqrt (δ / Real.sqrt d) by
        rw [Real.sqrt_div hδ.le]; ring, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hc.ne', hM.ne', hsqrt_d_pos.ne', hδ.ne']
    exact (mul_le_mul_of_nonneg_right
      (hc0_div.trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)).trans_eq
      hsqrt_eq
  · have hsqrt_eq : (2 * Δ / Real.sqrt (c * M)) * (d ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) =
        2 * Δ / Real.sqrt (c * Real.sqrt d * M / δ) := by
      conv_rhs => rw [Real.sqrt_div (by positivity),
        show c * Real.sqrt d * M = (c * M) * Real.sqrt d by ring, Real.sqrt_mul (by positivity)]
      rw [hd_pow]
      field_simp [(Real.sqrt_pos.2 (mul_pos hc hM)).ne',
        (Real.sqrt_pos.2 hsqrt_d_pos).ne', hsqrt_δ_pos.ne']
    exact (mul_le_mul_of_nonneg_right
      (hc0_div.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)).trans_eq
      hsqrt_eq

/-- Real upper bound on `rsngfSublevelBatchBound` via `Nat.ceil_lt_add_one`. -/
theorem rsngfSublevelBatchBound_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    {c δ f_star Δ : ℝ} (T : ℕ) (hc : 0 < c) (hδ : 0 < δ)
    (hm : 0 < rsngfSublevelMinMod f δ f_star Δ α β) :
    let m := rsngfSublevelMinMod f δ f_star Δ α β; let M := rsngfSublevelMaxMod f δ f_star Δ α β
    (rsngfSublevelBatchBound f c δ f_star Δ T α β : ℝ) ≤
      32 * Real.sqrt (2 * Real.pi) * (M ^ 2 / (c * m)) *
        (T : ℝ) * Real.sqrt (Module.finrank ℝ E) * δ + 1 := by
  dsimp only; rw [rsngfSublevelBatchBound_apply]; exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Uniform positive lower bound on `rsngfStepFactor` and `O(T * d^{1/2} * δ)` upper bound on
`rsngfBatchSize` across the `2 * Δ`-sublevel set under `IsLevelBounded (ballSmoothedFun δ f)`. -/
theorem rsngf_sublevel_stepFactor_and_batchSize_bounds (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ f_star : ℝ} {x₀ : E}
    (hf : HasSubgradGrowth f α β) (hmod_pos : ∀ z, 0 < α z + β z δ)
    (hlev : IsLevelBounded (ballSmoothedFun δ f)) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hΔ_init : ballSmoothedFun δ f x₀ - f_star ≤ Δ) :
    0 < rsngfSublevelMinMod f δ f_star Δ α β ∧ 0 < rsngfSublevelMaxMod f δ f_star Δ α β ∧
      0 < rsngfSublevelStepLowerBound f c δ f_star Δ α β ∧
      ∀ {T : ℕ}, 1 ≤ T → ∀ ⦃z : E⦄, ballSmoothedFun δ f z ≤ f_star + 2 * Δ →
        rsngfSublevelStepLowerBound f c δ f_star Δ α β ≤ rsngfStepFactor c δ Δ T α β z ∧
          rsngfBatchSize c δ Δ T α β z ≤ rsngfSublevelBatchBound f c δ f_star Δ T α β := by
  set Q : Set E := {z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ}
  have hx₀Q : x₀ ∈ Q := by rw [mem_ofPred_eq]; linarith
  have hQ_cpt : IsCompact Q := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ).continuous continuous_const)
    (isLevelBounded_iff.1 hlev _)
  let g_min (z : E) := α z + β z δ; let g_max (z : E) := α z + β z (max (2 * δ) (Δ + δ))
  have hR_nn : 0 ≤ max (2 * δ) (Δ + δ) := le_trans (by positivity) (le_max_left _ _)
  have hcpt_min : IsCompact (g_min '' Q) := hQ_cpt.image <| hf.continuous_alpha.add
    (hf.continuousOn_beta.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, hδ.le⟩)
  have hcpt_max : IsCompact (g_max '' Q) := hQ_cpt.image <| hf.continuous_alpha.add
    (hf.continuousOn_beta.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, hR_nn⟩)
  set m := rsngfSublevelMinMod f δ f_star Δ α β; set M := rsngfSublevelMaxMod f δ f_star Δ α β
  obtain ⟨z_min, _, hz_min⟩ : m ∈ g_min '' Q := by
    rw [show m = sInf (g_min '' Q) from rsngfSublevelMinMod_apply f δ f_star Δ α β]
    exact hcpt_min.sInf_mem ⟨g_min x₀, x₀, hx₀Q, rfl⟩
  have hm_pos : 0 < m := hz_min ▸ hmod_pos z_min
  have hm_le (z : E) (hz : z ∈ Q) : m ≤ α z + β z δ := by
    rw [show m = sInf (g_min '' Q) from rsngfSublevelMinMod_apply f δ f_star Δ α β]
    exact csInf_le hcpt_min.bddBelow ⟨z, hz, rfl⟩
  have hM_ge (z : E) (hz : z ∈ Q) : g_max z ≤ M := by
    rw [show M = sSup (g_max '' Q) from rsngfSublevelMaxMod_apply f δ f_star Δ α β]
    exact le_csSup hcpt_max.bddAbove ⟨z, hz, rfl⟩
  have hg_min_le_max (z : E) : g_min z ≤ g_max z := add_le_add_right
    (hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 hR_nn)
      (le_trans (by linarith) (le_max_left _ _))) _
  have hM_pos : 0 < M :=
    hm_pos.trans_le ((hm_le x₀ hx₀Q).trans ((hg_min_le_max x₀).trans (hM_ge x₀ hx₀Q)))
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 (by omega)
  have hsqrt_d_pos : 0 < Real.sqrt (Module.finrank ℝ E) := Real.sqrt_pos.2 hd_pos
  set ℓ_max := c * Real.sqrt (Module.finrank ℝ E) * M / δ
  have hℓ_max_pos : 0 < ℓ_max := by dsimp [ℓ_max]; positivity
  have hCQ_pos : 0 < rsngfSublevelStepLowerBound f c δ f_star Δ α β := by
    rw [rsngfSublevelStepLowerBound_apply]; dsimp only
    exact lt_min (div_pos hΔ_pos (by linarith))
      (lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity))
  refine ⟨hm_pos, hM_pos, hCQ_pos, fun {T} hT z hzQ ↦ ?_⟩
  have hz_min_le := hm_le z hzQ; have hz_max_le := hM_ge z hzQ
  have hc1_le_M : α z + β z δ ≤ M := (hg_min_le_max z).trans hz_max_le
  have hc2_le_M : α z + β z (2 * δ) ≤ M := (add_le_add_right
    (hf.monotoneOn_beta z (mem_Ici.2 (by positivity)) (mem_Ici.2 hR_nn) (le_max_left _ _))
    _).trans hz_max_le
  set r := Δ / ((α z + β z δ + 1) * Real.sqrt T)
  have hsqrtT_ge1 : (1 : ℝ) ≤ Real.sqrt T := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hT)
  have hr_nn : 0 ≤ r :=
    div_nonneg hΔ_pos.le (mul_nonneg (by linarith [hmod_pos z]) (Real.sqrt_nonneg _))
  have hr_le_Δ : r ≤ Δ := div_le_self hΔ_pos.le (by nlinarith [hmod_pos z])
  have hcr_le_M : α z + β z (r + δ) ≤ M := (add_le_add_right
    (hf.monotoneOn_beta z (mem_Ici.2 (add_nonneg hr_nn hδ.le)) (mem_Ici.2 hR_nn)
      (le_trans (by linarith) (le_max_right _ _))) _).trans hz_max_le
  set ℓ := localSmoothness c δ α β z r
  have hℓ_pos := rsngfSmooth_pos hf h1 (zero_lt_one.trans_le hc) hδ hr_nn (hmod_pos z)
  have hℓ_le_max : ℓ ≤ ℓ_max := by
    dsimp [ℓ, ℓ_max]; rw [localSmoothness_def]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : 2 * α z + β z δ + β z (r + δ) ≤ 2 * M) (by positivity))
      (by positivity)).trans_eq (by field_simp [hδ.ne'])
  have hℓ_ge_min : c * Real.sqrt (Module.finrank ℝ E) * m / (2 * δ) ≤ ℓ := by
    dsimp [ℓ]; rw [localSmoothness_def]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [hf.alpha_nonneg z, hf.beta_nonneg z (add_nonneg hr_nn hδ.le)]) (by positivity))
      (by positivity)
  refine ⟨?_, ?_⟩
  · rw [rsngfSublevelStepLowerBound_apply, rsngfStepFactor_apply]; dsimp only
    exact min_le_min (div_le_div_of_nonneg_left hΔ_pos.le (by linarith [hmod_pos z]) (by linarith))
      (min_le_min (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hΔ_pos.le (by positivity)
          (by linarith)))
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hℓ_pos)
          (Real.sqrt_le_sqrt hℓ_le_max)))
  · rw [rsngfBatchSize_apply, rsngfSublevelBatchBound_apply]; dsimp only; refine Nat.ceil_mono ?_
    have hσ_le : estimatorSigmaSq (Module.finrank ℝ E) δ α β z ≤
        16 * Real.sqrt (2 * Real.pi) * (Module.finrank ℝ E : ℝ) * M ^ 2 := by
      rw [estimatorSigmaSq_def]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg (hf.alpha_nonneg z) (hf.beta_nonneg z (by positivity))) hc2_le_M 2)
        (by positivity)
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hσ_le (Nat.cast_nonneg T))
      (by positivity) hℓ_ge_min).trans_eq (by
        dsimp only [m, M] at hm_pos ⊢
        field_simp [(zero_lt_one.trans_le hc).ne', hm_pos.ne', hsqrt_d_pos.ne', hδ.ne']
        rw [Real.sq_sqrt hd_pos.le]; ring)

/-- Level-bounded high-probability `(δ, ε)`-Goldstein stationarity and `2 * T * B_Q` sample bound
whenever `2 * Δ * log(2 * T / p) / (C_Q * √T) ≤ ε`. -/
theorem rsngf_goldstein_stationary_sample_complexity (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ f_star p ε : ℝ} {x₀ : E}
    (hf : HasSubgradGrowth f α β) (hmod_pos : ∀ z, 0 < α z + β z δ)
    (hlev : IsLevelBounded (ballSmoothedFun δ f)) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ ballSmoothedFun δ f z)
    (hΔ_init : ballSmoothedFun δ f x₀ - f_star ≤ Δ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) (hT_eps : 2 * Δ * Real.log (2 * T / p) /
      (rsngfSublevelStepLowerBound f c δ f_star Δ α β * Real.sqrt T) ≤ ε) :
    let B := rsngfBatchSize c δ Δ T α β; let η := rsngfStepSize c δ Δ p T α β
    let x := rsngfIter f δ B η x₀; let B_Q := rsngfSublevelBatchBound f c δ f_star Δ T α β
    1 - p ≤ (sphereStreamMeasure E).real {ω |
      (∀ k < T, ballSmoothedFun δ f (x k ω) ≤ f_star + 2 * Δ) ∧
      (∃ k < T, (∀ j < T, ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤
          ‖gradient (ballSmoothedFun δ f) (x j ω)‖) ∧
        ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤ ε ∧
        IsApproxGoldsteinStationary f δ ε (x k ω)) ∧
      (∀ k < T, (∀ j < T, ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤
          ‖gradient (ballSmoothedFun δ f) (x j ω)‖) →
        IsApproxGoldsteinStationary f δ ε (x k ω)) ∧
      2 * ∑ k ∈ Finset.range T, B (x k ω) ≤ 2 * T * B_Q} := by
  dsimp only; have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  obtain ⟨_, _, hCQ_pos, hQ_bounds⟩ :=
    rsngf_sublevel_stepFactor_and_batchSize_bounds h1 hf hmod_pos hlev hc hδ hΔ_pos hΔ_init
  set B := rsngfBatchSize c δ Δ T α β; set η := rsngfStepSize c δ Δ p T α β
  set x := rsngfIter f δ B η x₀; set C_Q := rsngfSublevelStepLowerBound f c δ f_star Δ α β
  set B_Q := rsngfSublevelBatchBound f c δ f_star Δ T α β
  refine (rsngf_high_prob_convergence h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init hp hT).trans
    (measureReal_mono fun ω ⟨hsub, havg⟩ ↦ ?_)
  have hmemQ (k : ℕ) (hk : k < T) : ballSmoothedFun δ f (x k ω) ≤ f_star + 2 * Δ := by
    linarith [hsub k hk]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT_pos
  have := log_two_mul_div_pos hp hT
  have hC_path_ge : C_Q ≤ (∑ k ∈ Finset.range T, rsngfStepFactor c δ Δ T α β (x k ω)) / (T : ℝ) :=
    (le_div_iff₀ hT_pos).2 <| (show C_Q * (T : ℝ) = ∑ _k ∈ Finset.range T, C_Q by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]).trans_le
      (Finset.sum_le_sum fun k hk ↦ (hQ_bounds hT (hmemQ k (Finset.mem_range.1 hk))).1)
  have havg_eps : (∑ k ∈ Finset.range T, η (x k ω) * ‖gradient (ballSmoothedFun δ f) (x k ω)‖) /
      (∑ k ∈ Finset.range T, η (x k ω)) ≤ ε :=
    havg.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hC_path_ge hsqrtT_pos.le)).trans hT_eps)
  have hsum_η_pos : 0 < ∑ k ∈ Finset.range T, η (x k ω) :=
    Finset.sum_pos (fun _ _ ↦ rsngfStepSize_pos hf h1 hc hδ hΔ_pos hp hT (hmod_pos _))
      (Finset.nonempty_range_iff.2 (by omega))
  have hmin_grad {k : ℕ} (_ : k < T) (hmin : ∀ j < T,
      ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤ ‖gradient (ballSmoothedFun δ f) (x j ω)‖) :
      ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤ ε :=
    le_of_mul_le_mul_right (a0 := hsum_η_pos) <| by
      rw [mul_comm _ (∑ j ∈ Finset.range T, η (x j ω)), Finset.sum_mul]
      exact (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmin j (Finset.mem_range.1 hj))
        (rsngfStepSize_pos hf h1 hc hδ hΔ_pos hp hT (hmod_pos _)).le).trans
        ((div_le_iff₀ hsum_η_pos).1 havg_eps)
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image (Finset.range T)
    (fun k ↦ ‖gradient (ballSmoothedFun δ f) (x k ω)‖) (Finset.nonempty_range_iff.2 (by omega))
  have hk₀_lt := Finset.mem_range.1 hk₀_mem
  have hk₀_min' : ∀ j < T,
      ‖gradient (ballSmoothedFun δ f) (x k₀ ω)‖ ≤ ‖gradient (ballSmoothedFun δ f) (x j ω)‖ :=
    fun j hj ↦ hk₀_min j (Finset.mem_range.2 hj)
  have hk₀_eps := hmin_grad hk₀_lt hk₀_min'
  have hle : ∑ k ∈ Finset.range T, B (x k ω) ≤ T * B_Q :=
    (Finset.sum_le_sum fun k hk ↦ (hQ_bounds hT (hmemQ k (Finset.mem_range.1 hk))).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  exact ⟨hmemQ, ⟨k₀, hk₀_lt, hk₀_min', hk₀_eps,
    isApproxGoldsteinStationary_of_norm_gradient_ballSmoothedFun_le hf hδ hk₀_eps⟩,
    fun k hk hmin ↦ isApproxGoldsteinStationary_of_norm_gradient_ballSmoothedFun_le hf hδ
      (hmin_grad hk hmin), by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle⟩

/-- Explicit `Õ(d^{1/2} δ^{-1} ε^{-2})` horizon threshold `T₀` achieving accuracy `ε`. -/
theorem exists_rsngf_complexity_horizon {Δ C_Q p ε : ℝ} (hΔ : 0 < Δ) (hCQ : 0 < C_Q)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    let K := 2 * Δ / (C_Q * ε)
    let T₀ := max 1 (Nat.ceil ((2 * K * (Real.log (2 / p) + 2 * max 0 (Real.log (4 * K)))) ^ 2))
    1 ≤ T₀ ∧ ∀ ⦃T : ℕ⦄, T₀ ≤ T →
      2 * Δ * Real.log (2 * T / p) / (C_Q * Real.sqrt T) ≤ ε := by
  dsimp only; set K := 2 * Δ / (C_Q * ε); have hK_pos : 0 < K := by dsimp [K]; positivity
  set L_K := Real.log (2 / p) + 2 * max 0 (Real.log (4 * K))
  have hLK_pos : 0 < L_K := by
    have h1lt : 1 < 2 / p := (one_lt_div hp.1).2 (by linarith [hp.2])
    dsimp [L_K]; linarith [Real.log_pos h1lt, le_max_left (0 : ℝ) (Real.log (4 * K))]
  refine ⟨le_max_left 1 _, fun {T} hTT₀ ↦ ?_⟩
  have hT1 : 1 ≤ T := (le_max_left 1 _).trans hTT₀
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  set x := Real.sqrt T; have hx_pos : 0 < x := Real.sqrt_pos.2 hT_pos
  have hx_ge : 2 * K * L_K ≤ x := (Real.sqrt_sq (by positivity)).symm.trans_le <|
    Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right 1 _).trans hTT₀)))
  have h4K_pos : 0 < 4 * K := mul_pos (by norm_num) hK_pos
  have hu_pos : 0 < x / (4 * K) := div_pos hx_pos h4K_pos
  have hdecomp : 2 * (T : ℝ) / p = (2 / p) * ((4 * K) ^ 2 * (x / (4 * K)) ^ 2) := by
    dsimp [x]; field_simp [hp.1.ne', hK_pos.ne']; rw [Real.sq_sqrt hT_pos.le]
  have hlog_eq : Real.log (2 * (T : ℝ) / p) =
      Real.log (2 / p) + 2 * Real.log (4 * K) + 2 * Real.log (x / (4 * K)) := by
    rw [hdecomp, Real.log_mul (div_pos two_pos hp.1).ne'
        (mul_ne_zero (pow_ne_zero 2 h4K_pos.ne') (pow_ne_zero 2 hu_pos.ne')),
      Real.log_mul (pow_ne_zero 2 h4K_pos.ne') (pow_ne_zero 2 hu_pos.ne'),
      Real.log_pow, Real.log_pow]; ring
  have hlog_u : Real.log (x / (4 * K)) ≤ x / (4 * K) :=
    (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have h2u : 2 * (x / (4 * K)) = x / (2 * K) := by ring
  have hlog_le : Real.log (2 * (T : ℝ) / p) ≤ L_K + x / (2 * K) := by
    rw [hlog_eq]; dsimp [L_K]; linarith [le_max_right (0 : ℝ) (Real.log (4 * K))]
  have hK_log : K * Real.log (2 * (T : ℝ) / p) ≤ x := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hK_pos.le
    have hsimp : K * (L_K + x / (2 * K)) = K * L_K + x / 2 := by field_simp [hK_pos.ne']
    linarith
  rw [div_le_iff₀ (by positivity), show 2 * Δ * Real.log (2 * (T : ℝ) / p) =
    (C_Q * ε) * (K * Real.log (2 * (T : ℝ) / p)) by dsimp [K]; field_simp [hCQ.ne', hε.ne']]
  exact (mul_le_mul_of_nonneg_left hK_log (by positivity)).trans_eq (by dsimp [x]; ring)

/-- Combined `Õ(d^{3/2} δ⁻¹ ε⁻⁴)` sample complexity theorem (`thm:result_nsgd`):
under `IsLevelBounded (ballSmoothedFun δ f)`, there exists an `(ε, p)`-independent sublevel
constant `C_comp > 0` such that for all `ε ∈ (0, 1]` and `p ∈ (0, 1)`, there exists an explicit
horizon `T ≥ 1` achieving `(δ, ε)`-approximate Goldstein stationarity with probability `≥ 1 - p`
using `2 * ∑ k < T, B (x k ω) ≤ C_comp * (max 1 √δ)⁴ * d^{3/2} * δ⁻¹ * ε⁻⁴ * log_factor⁴`
function evaluations (where `max 1 √δ = 1` for `δ ≤ 1`). -/
theorem rsngf_exists_horizon_sample_complexity (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ f_star : ℝ} {x₀ : E}
    (hf : HasSubgradGrowth f α β) (hmod_pos : ∀ z, 0 < α z + β z δ)
    (hlev : IsLevelBounded (ballSmoothedFun δ f)) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ ballSmoothedFun δ f z)
    (hΔ_init : ballSmoothedFun δ f x₀ - f_star ≤ Δ) :
    ∃ C_comp > 0, ∀ {ε p : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 → p ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ T : ℕ, 1 ≤ T ∧
        let B := rsngfBatchSize c δ Δ T α β
        let η := rsngfStepSize c δ Δ p T α β
        let x := rsngfIter f δ B η x₀
        1 - p ≤ (sphereStreamMeasure E).real {ω |
          (∀ k < T, ballSmoothedFun δ f (x k ω) ≤ f_star + 2 * Δ) ∧
          (∃ k < T, (∀ j < T, ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤
              ‖gradient (ballSmoothedFun δ f) (x j ω)‖) ∧
            ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤ ε ∧
            IsApproxGoldsteinStationary f δ ε (x k ω)) ∧
          (∀ k < T, (∀ j < T, ‖gradient (ballSmoothedFun δ f) (x k ω)‖ ≤
              ‖gradient (ballSmoothedFun δ f) (x j ω)‖) →
            IsApproxGoldsteinStationary f δ ε (x k ω)) ∧
          ((2 * ∑ k ∈ Finset.range T, B (x k ω) : ℕ) : ℝ) ≤
            C_comp * (max 1 (Real.sqrt δ)) ^ 4 * (Module.finrank ℝ E : ℝ) ^ (3 / 2 : ℝ) *
              δ⁻¹ * ε⁻¹ ^ 4 * (1 + Real.log (2 / p) + max 0 (Real.log
                (max 1 (Real.sqrt δ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) *
                  (Real.sqrt δ)⁻¹ * ε⁻¹))) ^ 4} := by
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  obtain ⟨hm_pos, hM_pos, hCQ_pos, _⟩ :=
    rsngf_sublevel_stepFactor_and_batchSize_bounds h1 hf hmod_pos hlev hc hδ hΔ_pos hΔ_init
  set m := rsngfSublevelMinMod f δ f_star Δ α β; set M := rsngfSublevelMaxMod f δ f_star Δ α β
  set C_Q := rsngfSublevelStepLowerBound f c δ f_star Δ α β
  set d : ℝ := (Module.finrank ℝ E : ℝ); set c₀ := rsngfScaledConst c Δ M
  have hc₀_pos : 0 < c₀ := rsngfScaledConst_pos (zero_lt_one.trans_le hc) hΔ_pos hM_pos
  set A : ℝ := 32 * Real.sqrt (2 * Real.pi) * (M ^ 2 / (c * m))
  set C_L : ℝ := 2 + 2 * max 0 (Real.log (8 * Δ / c₀))
  set C_T : ℝ := (4 * Δ / c₀) * C_L
  set C_comp : ℝ := 2 * A * (C_T ^ 2 + 1) ^ 2 + 2 * (C_T ^ 2 + 1)
  refine ⟨C_comp, by dsimp [C_comp]; positivity, fun {ε p} hε hp ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1; have hε_le1 : ε ≤ 1 := hε.2
  set K := 2 * Δ / (C_Q * ε); set L_K := Real.log (2 / p) + 2 * max 0 (Real.log (4 * K))
  set T : ℕ := max 1 (Nat.ceil ((2 * K * L_K) ^ 2))
  obtain ⟨hT1, hT_eps⟩ := exists_rsngf_complexity_horizon hΔ_pos hCQ_pos hp hε_pos
  set s_δ : ℝ := max 1 (Real.sqrt δ); set U : ℝ := s_δ * d ^ (1 / 4 : ℝ) * (Real.sqrt δ)⁻¹ * ε⁻¹
  set Λ : ℝ := 1 + Real.log (2 / p) + max 0 (Real.log U)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h1; have hd_pos : 0 < d := by linarith
  have hsqrt_δ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsδ_ge1 : (1 : ℝ) ≤ s_δ := le_max_left _ _
  have hsδ_ratio : 1 ≤ s_δ * (Real.sqrt δ)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hsqrt_δ_pos]; exact le_max_right _ _
  have hd_q1 : 1 ≤ d ^ (1 / 4 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
  have hε_inv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).2 hε_le1
  have hU_ge1 : 1 ≤ U := by
    have h12 : 1 ≤ s_δ * (Real.sqrt δ)⁻¹ * d ^ (1 / 4 : ℝ) := (one_mul (1 : ℝ)).symm.trans_le
      (mul_le_mul hsδ_ratio hd_q1 zero_le_one (by positivity))
    rw [show U = s_δ * (Real.sqrt δ)⁻¹ * d ^ (1 / 4 : ℝ) * ε⁻¹ by dsimp [U]; ring]
    exact (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h12 hε_inv1 zero_le_one (by positivity))
  have hlog2p_pos : 0 < Real.log (2 / p) := Real.log_pos ((one_lt_div hp.1).2 (by linarith [hp.2]))
  have hΛ_ge1 : 1 ≤ Λ := by dsimp [Λ]; linarith [le_max_left (0 : ℝ) (Real.log U)]
  have hCQ_lb :=
    rsngfScaledConst_le_rsngfSublevelStepLowerBound h1 (zero_lt_one.trans_le hc) hδ hΔ_pos hM_pos
  have hK_eq_prod : (c₀ / s_δ) * (d ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) * U = c₀ * ε⁻¹ := by
    have hd_mul : d ^ (-(1 / 4 : ℝ)) * d ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hd_pos]; norm_num
    calc (c₀ / s_δ) * (d ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) * U
        = c₀ * (s_δ⁻¹ * s_δ) * (d ^ (-(1 / 4 : ℝ)) * d ^ (1 / 4 : ℝ)) *
            (Real.sqrt δ * (Real.sqrt δ)⁻¹) * ε⁻¹ := by dsimp [U]; ring
      _ = c₀ * ε⁻¹ := by
          rw [inv_mul_cancel₀ (by linarith), hd_mul, mul_inv_cancel₀ hsqrt_δ_pos.ne']; ring
  have hK_le : K ≤ (2 * Δ / c₀) * U := by
    dsimp [K]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hCQ_lb hε_pos.le)).trans_eq ?_
    rw [div_eq_iff (by positivity)]
    calc 2 * Δ = (2 * Δ / c₀) * (c₀ * ε⁻¹ * ε) := by field_simp [hc₀_pos.ne', hε_pos.ne']
      _ = (2 * Δ / c₀) * U * ((c₀ / s_δ) * (d ^ (-(1 / 4 : ℝ)) * Real.sqrt δ) * ε) := by
          rw [← hK_eq_prod]; ring
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hlog4K_le :
      max 0 (Real.log (4 * K)) ≤ max 0 (Real.log (8 * Δ / c₀)) + max 0 (Real.log U) := by
    have h4K : 4 * K ≤ (8 * Δ / c₀) * U := by
      linarith [hK_le, show 4 * ((2 * Δ / c₀) * U) = (8 * Δ / c₀) * U by ring]
    have hlog_mono : Real.log (4 * K) ≤ Real.log (8 * Δ / c₀) + Real.log U :=
      (Real.log_le_log (by positivity) h4K).trans_eq (Real.log_mul (by positivity) (by positivity))
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (hlog_mono.trans (add_le_add (le_max_right 0 _) (le_max_right 0 _)))
  have hLK_le : L_K ≤ C_L * Λ := by
    have h2' := le_mul_of_one_le_right
      (mul_nonneg zero_le_two (le_max_left 0 (Real.log (8 * Δ / c₀)))) hΛ_ge1
    dsimp [L_K, C_L, Λ] at h2' ⊢; linarith [hlog2p_pos, le_max_left (0 : ℝ) (Real.log U)]
  have hLK_nn : 0 ≤ L_K := by dsimp [L_K]; positivity
  have h2KL_le : 2 * K * L_K ≤ C_T * U * Λ :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hK_le zero_le_two) hLK_le hLK_nn
      (by positivity)).trans_eq (by dsimp [C_T]; ring)
  have hT_le : (T : ℝ) ≤ (C_T ^ 2 + 1) * U ^ 2 * Λ ^ 2 := by
    have hT_ceil : (T : ℝ) ≤ (2 * K * L_K) ^ 2 + 1 := by
      dsimp [T]; push_cast
      exact max_le (le_add_of_nonneg_left (sq_nonneg _)) (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hK_pos.le) hLK_nn) h2KL_le 2
    have h1_le : 1 ≤ U ^ 2 * Λ ^ 2 := (one_mul (1 : ℝ)).symm.trans_le
      (mul_le_mul (one_le_pow₀ (n := 2) hU_ge1) (one_le_pow₀ (n := 2) hΛ_ge1) zero_le_one
        (by positivity))
    exact (hT_ceil.trans (add_le_add hsq h1_le)).trans_eq (by ring)
  have hU4_eq : U ^ 4 * Real.sqrt d * δ = s_δ ^ 4 * d ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 := by
    have hd_q4 : (d ^ (1 / 4 : ℝ)) ^ 4 = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    have hd_32 : d * Real.sqrt d = d ^ (3 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one d]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; norm_num
    have hδ_inv : ((Real.sqrt δ)⁻¹) ^ 4 * δ = δ⁻¹ := by
      rw [show ((Real.sqrt δ)⁻¹) ^ 4 * δ = (((Real.sqrt δ) ^ 2)⁻¹) ^ 2 * δ by ring,
        Real.sq_sqrt hδ.le]; field_simp [hδ.ne']
    calc U ^ 4 * Real.sqrt d * δ
        = s_δ ^ 4 * (d ^ (1 / 4 : ℝ)) ^ 4 * Real.sqrt d *
            (((Real.sqrt δ)⁻¹) ^ 4 * δ) * ε⁻¹ ^ 4 := by dsimp [U]; ring
      _ = s_δ ^ 4 * d ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 := by rw [hd_q4, hδ_inv, ← hd_32]; ring
  have hU2_le : U ^ 2 * Λ ^ 2 ≤ s_δ ^ 4 * d ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 * Λ ^ 4 := by
    have hd_q2 : (d ^ (1 / 4 : ℝ)) ^ 2 = d ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    rw [show U ^ 2 = s_δ ^ 2 * d ^ (1 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 2 by
      dsimp [U]; rw [mul_pow, mul_pow, mul_pow, hd_q2, inv_pow, Real.sq_sqrt hδ.le]]
    have hs24 := pow_le_pow_right₀ hsδ_ge1 (show 2 ≤ 4 by norm_num)
    have hd13 := Real.rpow_le_rpow_of_exponent_le hd1 (show (1 / 2 : ℝ) ≤ 3 / 2 by norm_num)
    have hε24 := pow_le_pow_right₀ hε_inv1 (show 2 ≤ 4 by norm_num)
    have hΛ24 := pow_le_pow_right₀ hΛ_ge1 (show 2 ≤ 4 by norm_num)
    gcongr
  refine ⟨T, hT1, (rsngf_goldstein_stationary_sample_complexity h1 hf hmod_pos hlev hc hδ hΔ_pos
    hf_low hΔ_init hp hT1 (hT_eps le_rfl)).trans (measureReal_mono fun ω ⟨hsub, hmin, hall, hB⟩ ↦
    ⟨hsub, hmin, hall, ?_⟩)⟩
  set B_Q := rsngfSublevelBatchBound f c δ f_star Δ T α β
  have hBQ_le := rsngfSublevelBatchBound_le T (zero_lt_one.trans_le hc) hδ hm_pos
  have hTsq : (T : ℝ) ^ 2 ≤ (C_T ^ 2 + 1) ^ 2 * U ^ 4 * Λ ^ 4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 2).trans_eq (by ring)
  have hterm1 : 2 * A * (T : ℝ) ^ 2 * Real.sqrt d * δ ≤
      2 * A * (C_T ^ 2 + 1) ^ 2 * (s_δ ^ 4 * d ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4) * Λ ^ 4 :=
    (by gcongr : 2 * A * (T : ℝ) ^ 2 * Real.sqrt d * δ ≤
      2 * A * ((C_T ^ 2 + 1) ^ 2 * U ^ 4 * Λ ^ 4) * Real.sqrt d * δ).trans_eq
      (by rw [show 2 * A * ((C_T ^ 2 + 1) ^ 2 * U ^ 4 * Λ ^ 4) * Real.sqrt d * δ =
        2 * A * (C_T ^ 2 + 1) ^ 2 * (U ^ 4 * Real.sqrt d * δ) * Λ ^ 4 by ring, hU4_eq])
  have hterm2 : 2 * (T : ℝ) ≤
      2 * (C_T ^ 2 + 1) * (s_δ ^ 4 * d ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 * Λ ^ 4) :=
    (mul_le_mul_of_nonneg_left hT_le zero_le_two).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_left hU2_le (by positivity))
  refine ((Nat.cast_le (α := ℝ)).2 hB).trans ?_
  calc ((2 * T * B_Q : ℕ) : ℝ) = 2 * (T : ℝ) * (B_Q : ℝ) := by push_cast; ring
    _ ≤ 2 * (T : ℝ) * (A * (T : ℝ) * Real.sqrt d * δ + 1) :=
        mul_le_mul_of_nonneg_left hBQ_le (by positivity)
    _ = 2 * A * (T : ℝ) ^ 2 * Real.sqrt d * δ + 2 * (T : ℝ) := by ring
    _ ≤ C_comp * s_δ ^ 4 * d ^ (3 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 * Λ ^ 4 :=
        (add_le_add hterm1 hterm2).trans_eq (by dsimp [C_comp]; ring)

end SampleComplexity
end Papers.arxiv_2508_13496
end
