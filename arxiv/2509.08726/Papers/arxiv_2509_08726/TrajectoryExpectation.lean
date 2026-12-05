module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, "Decentralized Stochastic Nonconvex Optimization
under the $(L_0,L_1)$-Smoothness", arXiv:2509.08726, https://arxiv.org/abs/2509.08726,
DOI: 10.1145/3770855.3817843. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_08726.TrajectoryMeasurability

/-!
# Expected Descent and Gradient-Tracker Recursions (Lemmas 7 and 9)

Formalization of the expected stochastic gradient error along trajectories and Lemmas 7 and 9
in expectation from Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, *Decentralized Stochastic
Nonconvex Optimization under the $(L_0,L_1)$-Smoothness* (`arXiv:2509.08726`,
`sample-sigconf.tex`):

- **Trajectory stochastic gradient error**:
  `Papers.arxiv_2509_08726.integral_norm_dnsgdTrajectory_grad_noise_le`.
- **Lemma 7**:
  `Papers.arxiv_2509_08726.lem_descent_mean_2`.
- **Lemma 9**:
  `Papers.arxiv_2509_08726.lem_recursion_V`.

## Main declarations

- `Papers.arxiv_2509_08726.integral_norm_dnsgdTrajectory_grad_noise_le`
- `Papers.arxiv_2509_08726.lem_descent_mean_2`
- `Papers.arxiv_2509_08726.lem_recursion_V`

## Source correspondence

`sample-sigconf.tex`:
- `\label{lem:descent-mean-2}` (lines 436--445, 949--1036): `lem_descent_mean_2`.
- `\label{lem:recursion-V}` (lines 468--486, 1078--1201): `lem_recursion_V`.

## Appendix E constants

In `sample-sigconf.tex` Appendix E (lines 1153--1154), applying `(a + b + c)² ≤ 3 (a² + b² + c²)`
yields `M₂ = 3 (ρ + 1) L_f + 3 ρ L_f L₁ η` and `M₃ = 3 ρ L₁ (L₁ η + 1) + 3 L₁`, which are
formalized here to match the Lyapunov analysis in Appendix F (lines 1230--1246).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2509_08726

section TrajectoryExpectations

variable {Ω ι E Ξ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable [MeasurableSpace Ξ]

/-- **Expected stochastic gradient L¹ error along trajectory:** at any
step `s : ℕ`, `𝔼[‖G^s - ∇ f(X^s)‖] ≤ √m σ / √b`. -/
theorem integral_norm_dnsgdTrajectory_grad_noise_le [IsProbabilityMeasure P]
    {D : ι → Measure Ξ}
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ σ : ℝ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ]
    (horacle : IsStochasticGradOracle D f gradF σ)
    {η : ℝ} (hη : 0 ≤ η) (h2L₁η : 2 * L₁ * η ≤ 1)
    (K_hat K : ℕ) {b : ℕ} (hb : 0 < b)
    (hρ : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K < 1)
    (hρ_le : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K ≤
      1 / (1 + (Fintype.card ι : ℝ) * η * L₁))
    (x₀ : E) {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ) (s : ℕ) :
    let traj := fun ω ↦ dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
    (∫ ω, ‖(traj ω).2.2 - gradVec f (traj ω).1‖ ∂P) ≤
      Real.sqrt (Fintype.card ι) * σ / Real.sqrt b := by
  intro traj
  have int_s := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hρ hρ_le x₀ hproc s
  let X_fn : Ω → (Fin s → ι → Fin b → Ξ) := fun ω r i k ↦ ξ r.1 i k ω
  let Y_fn : Ω → (ι → Fin b → Ξ) := fun ω i k ↦ ξ s i k ω
  have hXY : IndepFun X_fn Y_fn P := indepFun_prevSamples_currSample hproc s
  have hmX : Measurable X_fn :=
    Measurable.of_eval fun r : Fin s ↦ Measurable.of_eval fun i ↦
      Measurable.of_eval fun k ↦ hproc.meas r.1 i k
  have hmY : Measurable Y_fn :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ hproc.meas s i k
  have hm_st_pi : Measurable (fun hist : Fin s → ι → Fin b → Ξ ↦
      (stateOfPrev W hW gradF x₀ η K_hat K b s hist).ofLp) :=
    measurable_stateOfPrev_pi W hW horacle.meas_gradF x₀ η K_hat K b s
  have hm_gradVec_pi : Measurable (fun x : ι → E ↦ (gradVec f (WithLp.toLp 2 x)).ofLp) :=
    Measurable.of_eval fun i : ι ↦ (measurable_gradient_local (f i)).comp (measurable_pi_apply i)
  let Φ : (Fin s → ι → Fin b → Ξ) → (ι → Fin b → Ξ) → ℝ := fun hist nxt ↦
    ‖dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b s hist) b nxt -
      gradVec f (stateOfPrev W hW gradF x₀ η K_hat K b s hist)‖
  have hΦ : Measurable (Function.uncurry Φ) :=
    measurable_norm_toLp_pi.comp
      (((measurable_dnsgdBatchGrad_pi horacle.meas_gradF b).comp
        ((hm_st_pi.comp measurable_fst).prodMk measurable_snd)).sub
        (hm_gradVec_pi.comp (hm_st_pi.comp measurable_fst)))
  have hrew : (fun ω ↦ ‖(traj ω).2.2 - gradVec f (traj ω).1‖) =
      fun ω ↦ Φ (X_fn ω) (Y_fn ω) := by
    ext ω
    dsimp only [traj, Φ, X_fn, Y_fn]
    rw [dnsgdTrajectory_fst_eq_stateOfPrev]
    cases s with
    | zero => rfl
    | succ s =>
      rw [dnsgdTrajectory_succ, stateOfPrev_succ]
      dsimp only
      rw [dnsgdTrajectory_eq_trajOfPrefix]
  rw [hrew]
  calc (∫ ω, Φ (X_fn ω) (Y_fn ω) ∂P)
      ≤ ∫ _ω, Real.sqrt (Fintype.card ι) * σ / Real.sqrt b ∂P := by
        refine integral_comp_indep_le hXY hmX hmY hΦ (by rw [← hrew]; exact int_s.2.2.2.2.2)
          measurable_const
          (show Integrable (fun _ : Ω ↦ Real.sqrt (Fintype.card ι) * σ / Real.sqrt b) P from
            integrable_const _) fun hist ↦ ?_
        have hind_s : iIndepFun (fun p : ι × Fin b ↦ ξ s p.1 p.2) P :=
          hproc.indep.precomp (g := fun p : ι × Fin b ↦ (s, p.1, p.2))
            (fun p₁ p₂ h ↦ by
              have h1 := Prod.mk.inj h
              have h2 := Prod.mk.inj h1.2
              exact Prod.ext h2.1 h2.2)
        exact integral_norm_batchGrad_sub_gradVec_le horacle hb
          (fun i k ↦ hproc.meas s i k) (fun i k ↦ hproc.law s i k) hind_s
          (stateOfPrev W hW gradF x₀ η K_hat K b s hist)
    _ = Real.sqrt (Fintype.card ι) * σ / Real.sqrt b := by
        rw [integral_const, probReal_univ, one_smul]

/-- **Lemma 7:** expected one-step descent of the global
objective along the DNSGD trajectory. -/
theorem lem_descent_mean_2 [IsProbabilityMeasure P]
    {D : ι → Measure Ξ}
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ σ : ℝ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ]
    (horacle : IsStochasticGradOracle D f gradF σ)
    {η : ℝ} (hη : 0 ≤ η) (h2L₁η : 2 * L₁ * η ≤ 1)
    (K_hat K : ℕ) {b : ℕ} (hb : 0 < b)
    (hρ : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K < 1)
    (hρ_le : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K ≤
      1 / (1 + (Fintype.card ι : ℝ) * η * L₁))
    (x₀ : E) {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ) (t : ℕ) :
    let traj := fun s ω ↦ dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
    let xbar := fun s ω ↦ TauCeti.finiteMean ℝ (traj s ω).1
    let vbar := fun s ω ↦ TauCeti.finiteMean ℝ (traj s ω).2.1
    let Lf := L₀ + L₁ * ζ
    let M₀ := Real.sqrt (2 * (L₀ ^ 2 + L₁ ^ 2 * ζ ^ 2))
    let M₁ := Real.sqrt 2 * L₁
    (∫ ω, globalObj f (xbar (t + 1) ω) ∂P) ≤
      (∫ ω, globalObj f (xbar t ω) ∂P) -
        η * (1 - η * L₁ / 2) * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P) +
        (2 * Real.sqrt 2 * η / Real.sqrt (Fintype.card ι)) *
          (∫ ω, (M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
            ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
        (η / Real.sqrt (Fintype.card ι)) *
          (∫ ω, ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ ∂P) +
        2 * η * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) +
        η ^ 2 * Lf / 2 := by
  intro traj xbar vbar Lf M₀ M₁
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  have int_t := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hρ hρ_le x₀ hproc t
  have int_t1 := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hρ hρ_le x₀ hproc (t + 1)
  have hprod_int : Integrable (fun ω ↦
      (M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
        ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖) P := by
    let C_x : ℝ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K *
      (Fintype.card ι : ℝ) * η /
      (1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K)
    have h1ρ : 0 < 1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K := sub_pos.2 hρ
    have hρ_nn : 0 ≤ gossipContractionFactor (Matrix.hermitianSpectralGap hW) K :=
      gossipContractionFactor_nonneg
        (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
    have hCx_nn : 0 ≤ C_x := by positivity
    have hdom : Integrable (fun ω ↦
        (M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x) P :=
      ((integrable_const _).add (int_t.2.1.const_mul _)).mul_const _
    refine hdom.mono' ((aestronglyMeasurable_const.add
      (int_t.2.1.aestronglyMeasurable.const_mul _)).mul int_t.2.2.1.aestronglyMeasurable) ?_
    filter_upwards with ω
    have hM_nn : 0 ≤ M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖ := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hρ _ t) hM_nn
  have hvbar_err : (∫ ω, ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ ∂P) ≤
      Real.sqrt (2 / (Fintype.card ι : ℝ)) *
        (∫ ω, (M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
          ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
        σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) := by
    have hv_eq_g : ∀ ω, vbar t ω = TauCeti.finiteMean ℝ (traj t ω).2.2 :=
      fun ω ↦ dnsgdTrajectory_mean_tracker_eq_mean_grad G hW gradF x₀ η K_hat K b _ t
    let X_fn : Ω → (Fin t → ι → Fin b → Ξ) := fun ω r i k ↦ ξ r.1 i k ω
    let Y_fn : Ω → (ι → Fin b → Ξ) := fun ω i k ↦ ξ t i k ω
    have hXY : IndepFun X_fn Y_fn P := indepFun_prevSamples_currSample hproc t
    have hmX : Measurable X_fn :=
      Measurable.of_eval fun r : Fin t ↦ Measurable.of_eval fun i ↦
        Measurable.of_eval fun k ↦ hproc.meas r.1 i k
    have hmY : Measurable Y_fn :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ hproc.meas t i k
    have hm_st_pi : Measurable (fun hist : Fin t → ι → Fin b → Ξ ↦
        (stateOfPrev W hW gradF x₀ η K_hat K b t hist).ofLp) :=
      measurable_stateOfPrev_pi W hW horacle.meas_gradF x₀ η K_hat K b t
    have hm_mean_st : Measurable (fun hist : Fin t → ι → Fin b → Ξ ↦
        TauCeti.finiteMean ℝ (stateOfPrev W hW gradF x₀ η K_hat K b t hist)) := by
      have heq : (fun hist : Fin t → ι → Fin b → Ξ ↦
          TauCeti.finiteMean ℝ (stateOfPrev W hW gradF x₀ η K_hat K b t hist)) =
          fun hist ↦ (Fintype.card ι : ℝ)⁻¹ •
            ∑ i : ι, (stateOfPrev W hW gradF x₀ η K_hat K b t hist).ofLp i := by
        ext hist; exact TauCeti.finiteMean_eq_inv_smul_sum _
      rw [heq]
      exact measurable_const.smul
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hm_st_pi)
    let Φ : (Fin t → ι → Fin b → Ξ) → (ι → Fin b → Ξ) → ℝ := fun hist nxt ↦
      ‖gradient (globalObj f)
          (TauCeti.finiteMean ℝ (stateOfPrev W hW gradF x₀ η K_hat K b t hist)) -
        TauCeti.finiteMean ℝ
          (dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b t hist) b nxt)‖
    let Ψ : (Fin t → ι → Fin b → Ξ) → ℝ := fun hist ↦
      Real.sqrt (2 / (Fintype.card ι : ℝ)) *
        ((M₀ + M₁ * ‖gradient (globalObj f)
            (TauCeti.finiteMean ℝ (stateOfPrev W hW gradF x₀ η K_hat K b t hist))‖) *
          ‖stateOfPrev W hW gradF x₀ η K_hat K b t hist -
            WithLp.toLp 2 (fun _ ↦
              TauCeti.finiteMean ℝ (stateOfPrev W hW gradF x₀ η K_hat K b t hist))‖) +
        σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ))
    have hΨ_meas : Measurable Ψ := by
      have hdiff_pi : Measurable (fun hist : Fin t → ι → Fin b → Ξ ↦
          (stateOfPrev W hW gradF x₀ η K_hat K b t hist).ofLp -
            fun _ : ι ↦ TauCeti.finiteMean ℝ (stateOfPrev W hW gradF x₀ η K_hat K b t hist)) :=
        hm_st_pi.sub (Measurable.of_eval fun _ ↦ hm_mean_st)
      exact (measurable_const.mul
        ((measurable_const.add
          (measurable_const.mul
            ((measurable_gradient_local (globalObj f)).comp hm_mean_st).norm)).mul
          (measurable_norm_toLp_pi.comp hdiff_pi))).add measurable_const
    have hΦ : Measurable (Function.uncurry Φ) := by
      have hm_b : Measurable (fun p : (Fin t → ι → Fin b → Ξ) × (ι → Fin b → Ξ) ↦
          TauCeti.finiteMean ℝ
            (dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b t p.1) b p.2)) := by
        have heq : (fun p : (Fin t → ι → Fin b → Ξ) × (ι → Fin b → Ξ) ↦
            TauCeti.finiteMean ℝ
              (dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b t p.1) b p.2)) =
            fun p ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι,
              (dnsgdBatchGrad gradF
                (stateOfPrev W hW gradF x₀ η K_hat K b t p.1) b p.2).ofLp i := by
          ext p; exact TauCeti.finiteMean_eq_inv_smul_sum _
        rw [heq]
        exact measurable_const.smul (Finset.measurable_sum _ fun i _ ↦
          (measurable_pi_apply i).comp
            ((measurable_dnsgdBatchGrad_pi horacle.meas_gradF b).comp
              ((hm_st_pi.comp measurable_fst).prodMk measurable_snd)))
      exact (((measurable_gradient_local (globalObj f)).comp
        (hm_mean_st.comp measurable_fst)).sub hm_b).norm
    have hΦ_eq : (fun ω ↦ ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖) =
        fun ω ↦ Φ (X_fn ω) (Y_fn ω) := by
      ext ω
      rw [hv_eq_g ω]
      dsimp only [xbar, traj, Φ, X_fn, Y_fn]
      rw [dnsgdTrajectory_fst_eq_stateOfPrev]
      cases t with
      | zero => rfl
      | succ t =>
        rw [dnsgdTrajectory_succ, stateOfPrev_succ]
        dsimp only
        rw [dnsgdTrajectory_eq_trajOfPrefix]
    have hΨ_eq : (fun ω ↦ Ψ (X_fn ω)) = fun ω ↦
        Real.sqrt (2 / (Fintype.card ι : ℝ)) *
          ((M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
            ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖) +
          σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) := by
      ext ω
      dsimp only [Ψ, X_fn, xbar, traj]
      rw [dnsgdTrajectory_fst_eq_stateOfPrev]
    have hΦ_int : Integrable (fun ω ↦ Φ (X_fn ω) (Y_fn ω)) P := by
      have hm_l1 : AEStronglyMeasurable (fun ω ↦ Φ (X_fn ω) (Y_fn ω)) P :=
        (hΦ.comp (hmX.prodMk hmY)).aestronglyMeasurable
      let C_x : ℝ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K *
        (Fintype.card ι : ℝ) * η /
        (1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K)
      have h1ρ : 0 < 1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K := sub_pos.2 hρ
      have hρ_nn : 0 ≤ gossipContractionFactor (Matrix.hermitianSpectralGap hW) K :=
        gossipContractionFactor_nonneg
          (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
      have hCx_nn : 0 ≤ C_x := by positivity
      have hLf_nn : 0 ≤ Lf := hglob.nonneg_left
      have hdom : Integrable (fun ω ↦
          (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x +
            (1 / Real.sqrt (Fintype.card ι)) *
              ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖) P :=
        (((integrable_const _).add (int_t.2.1.const_mul _)).mul_const _).add
          (int_t.2.2.2.2.2.const_mul _)
      refine hdom.mono' hm_l1 ?_
      filter_upwards with ω
      rw [← congrFun hΦ_eq ω, Real.norm_of_nonneg (norm_nonneg _), hv_eq_g ω]
      have hsplit1 : gradient (globalObj f) (xbar t ω) - TauCeti.finiteMean ℝ (traj t ω).2.2 =
          TauCeti.finiteMean ℝ
            (fun i : ι ↦ gradient (f i) (xbar t ω) - gradient (f i) ((traj t ω).1 i)) +
          TauCeti.finiteMean ℝ
            (fun i : ι ↦ gradient (f i) ((traj t ω).1 i) - (traj t ω).2.2 i) := by
        rw [gradient_globalObj (fun i ↦ (hf i).differentiable.differentiableAt),
          TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
          TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
        simp only [Finset.sum_sub_distrib, smul_sub]
        abel
      have hterm1 : ‖TauCeti.finiteMean ℝ
          (fun i : ι ↦ gradient (f i) (xbar t ω) - gradient (f i) ((traj t ω).1 i))‖ ≤
          (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x := by
        have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
        rw [TauCeti.finiteMean_eq_inv_smul_sum, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 hcard_pos.le)]
        have hcoord : ∀ i : ι,
            ‖gradient (f i) (xbar t ω) - gradient (f i) ((traj t ω).1 i)‖ ≤
              (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x := by
          intro i
          have hrad_i : L₁ * ‖xbar t ω - (traj t ω).1 i‖ ≤ 1 := by
            rw [norm_sub_rev]
            exact norm_dnsgdTrajectory_x_coord_sub_mean_le_inv G hW gradF x₀ hη hL₁_nn
              K_hat K b hρ_le _ t i
          have hdiss : ‖gradient (f i) (xbar t ω)‖ ≤
              ζ + ‖gradient (globalObj f) (xbar t ω)‖ := by
            have htri : ‖gradient (f i) (xbar t ω)‖ ≤
                ‖gradient (f i) (xbar t ω) - gradient (globalObj f) (xbar t ω)‖ +
                  ‖gradient (globalObj f) (xbar t ω)‖ := by
              simpa [sub_add_cancel] using
                norm_add_le (gradient (f i) (xbar t ω) - gradient (globalObj f) (xbar t ω))
                  (gradient (globalObj f) (xbar t ω))
            linarith
              [HasBoundedGradDissimilarity.norm_gradient_sub_le (f := f) (ζ := ζ) i (xbar t ω)]
          have hxi_le : ‖xbar t ω - (traj t ω).1 i‖ ≤ C_x := by
            rw [norm_sub_rev]
            exact (PiLp.norm_apply_le ((traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)) i).trans
              (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hρ _ t)
          calc ‖gradient (f i) (xbar t ω) - gradient (f i) ((traj t ω).1 i)‖
              ≤ (L₀ + L₁ * ‖gradient (f i) (xbar t ω)‖) * ‖xbar t ω - (traj t ω).1 i‖ :=
                (hf i).norm_gradient_sub_le hrad_i
            _ ≤ (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x := by
                have hc1 : L₀ + L₁ * ‖gradient (f i) (xbar t ω)‖ ≤
                    Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖ := by
                  dsimp only [Lf]
                  nlinarith
                exact mul_le_mul hc1 hxi_le (norm_nonneg _) (by positivity)
        calc (Fintype.card ι : ℝ)⁻¹ *
              ‖∑ i : ι, (gradient (f i) (xbar t ω) - gradient (f i) ((traj t ω).1 i))‖
            ≤ (Fintype.card ι : ℝ)⁻¹ *
                ∑ i : ι, ‖gradient (f i) (xbar t ω) - gradient (f i) ((traj t ω).1 i)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hcard_pos.le)
          _ ≤ (Fintype.card ι : ℝ)⁻¹ *
                ∑ _i : ι, (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i)
                (inv_nonneg.2 hcard_pos.le)
          _ = (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hcard_pos.ne', one_mul]
      have hterm2 : ‖TauCeti.finiteMean ℝ
          (fun i : ι ↦ gradient (f i) ((traj t ω).1 i) - (traj t ω).2.2 i)‖ ≤
          (1 / Real.sqrt (Fintype.card ι)) * ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ := by
        have hrew2 : (fun i : ι ↦ ‖gradient (f i) ((traj t ω).1 i) - (traj t ω).2.2 i‖) =
            fun i : ι ↦ ‖((traj t ω).2.2 - gradVec f (traj t ω).1).ofLp i‖ := by
          ext i
          change ‖gradient (f i) ((traj t ω).1.ofLp i) - (traj t ω).2.2.ofLp i‖ =
            ‖(traj t ω).2.2.ofLp i - gradient (f i) ((traj t ω).1.ofLp i)‖
          exact norm_sub_rev _ _
        have hmean_tri : ‖TauCeti.finiteMean ℝ
            (fun i : ι ↦ gradient (f i) ((traj t ω).1 i) - (traj t ω).2.2 i)‖ ≤
            TauCeti.finiteMean ℝ
              (fun i : ι ↦ ‖gradient (f i) ((traj t ω).1 i) - (traj t ω).2.2 i‖) := by
          rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
            smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
        calc ‖TauCeti.finiteMean ℝ
                (fun i : ι ↦ gradient (f i) ((traj t ω).1 i) - (traj t ω).2.2 i)‖
            ≤ TauCeti.finiteMean ℝ
                (fun i : ι ↦ ‖gradient (f i) ((traj t ω).1 i) - (traj t ω).2.2 i‖) := hmean_tri
          _ = TauCeti.finiteMean ℝ
                (fun i : ι ↦ ‖((traj t ω).2.2 - gradVec f (traj t ω).1).ofLp i‖) := by
              rw [hrew2]
          _ ≤ ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ / Real.sqrt (Fintype.card ι) :=
              finiteMean_norm_le_div_sqrt_card_piLp _
          _ = (1 / Real.sqrt (Fintype.card ι)) * ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ := by
              ring
      calc ‖gradient (globalObj f) (xbar t ω) - TauCeti.finiteMean ℝ (traj t ω).2.2‖
          ≤ ‖TauCeti.finiteMean ℝ
                (fun i : ι ↦ gradient (f i) (xbar t ω) - gradient (f i) ((traj t ω).1 i))‖ +
              ‖TauCeti.finiteMean ℝ
                (fun i : ι ↦ gradient (f i) ((traj t ω).1 i) - (traj t ω).2.2 i)‖ := by
            rw [hsplit1]; exact norm_add_le _ _
        _ ≤ (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x +
              (1 / Real.sqrt (Fintype.card ι)) * ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ :=
            add_le_add hterm1 hterm2
    have hΨ_int : Integrable (fun ω ↦ Ψ (X_fn ω)) P := by
      rw [hΨ_eq]
      exact (hprod_int.const_mul _).add (integrable_const _)
    rw [hΦ_eq]
    calc (∫ ω, Φ (X_fn ω) (Y_fn ω) ∂P)
        ≤ ∫ ω, Ψ (X_fn ω) ∂P := by
          rcases isEmpty_or_nonempty Ω with hE | hNE
          · exfalso
            have h0 : P = 0 := Measure.eq_zero_of_isEmpty P
            have h1 := measure_univ (μ := P)
            rw [h0] at h1
            simp at h1
          · refine integral_comp_indep_le hXY hmX hmY hΦ hΦ_int hΨ_meas hΨ_int fun hist ↦ ?_
            have hind_t : iIndepFun (fun p : ι × Fin b ↦ ξ t p.1 p.2) P :=
              hproc.indep.precomp (g := fun p : ι × Fin b ↦ (t, p.1, p.2))
                (fun p₁ p₂ h ↦ by
                  have h1 := Prod.mk.inj h
                  have h2 := Prod.mk.inj h1.2
                  exact Prod.ext h2.1 h2.2)
            have hstate_eq : stateOfPrev W hW gradF x₀ η K_hat K b t hist =
                (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ if h : r < t then hist ⟨r, h⟩ i k
                    else ξ r i k (Classical.arbitrary Ω)) t).1 := by
              rw [dnsgdTrajectory_fst_eq_stateOfPrev]
              congr 1
              ext r i k
              simp [r.2]
            dsimp only [Φ, Ψ, Y_fn, M₀, M₁]
            simpa only [mul_assoc] using integral_norm_mean_batchGrad_sub_gradient_le
              hf (ζ := ζ) horacle hb
              (fun i k ↦ hproc.meas t i k) (fun i k ↦ hproc.law t i k) hind_t
              (stateOfPrev W hW gradF x₀ η K_hat K b t hist)
              (fun i ↦ by
                rw [hstate_eq]
                exact norm_dnsgdTrajectory_x_coord_sub_mean_le_inv G hW gradF x₀ hη hL₁_nn
                  K_hat K b hρ_le _ t i)
      _ = Real.sqrt (2 / (Fintype.card ι : ℝ)) *
            (∫ ω, (M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
              ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
            σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) := by
          rw [hΨ_eq, integral_add (hprod_int.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
  have h_err_int : Integrable (fun ω ↦ ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖) P := by
    have hm_err : AEStronglyMeasurable
        (fun ω ↦ ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖) P := by
      have hm_t_pi : Measurable (fun ω ↦
          let tr := traj t ω
          (tr.1.ofLp, tr.2.1.ofLp, tr.2.2.ofLp)) := by
        have heq : (fun ω ↦
            let tr := traj t ω
            (tr.1.ofLp, tr.2.1.ofLp, tr.2.2.ofLp)) =
            fun ω ↦
              let tr := trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r i k ↦ ξ r.1 i k ω)
              (tr.1.ofLp, tr.2.1.ofLp, tr.2.2.ofLp) := by
          funext ω
          dsimp only [traj]
          rw [dnsgdTrajectory_eq_trajOfPrefix W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) t]
        rw [heq]
        exact (measurable_trajOfPrefix_pi W hW horacle.meas_gradF x₀ η K_hat K b t).comp
          (Measurable.of_eval fun r : Fin (t + 1) ↦ Measurable.of_eval fun i ↦
            Measurable.of_eval fun k ↦ hproc.meas r.1 i k)
      have hm_mean_fn : ∀ (Y : Ω → ι → E), Measurable Y →
          Measurable (fun ω ↦ TauCeti.finiteMean ℝ (Y ω)) := fun Y hY ↦ by
        have heq : (fun ω ↦ TauCeti.finiteMean ℝ (Y ω)) =
            fun ω ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, Y ω i := by
          ext ω; exact TauCeti.finiteMean_eq_inv_smul_sum _
        rw [heq]
        exact measurable_const.smul
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hY)
      exact (((measurable_gradient_local (globalObj f)).comp
        (hm_mean_fn _ (measurable_fst.comp hm_t_pi))).sub
        (hm_mean_fn _
          (measurable_fst.comp (measurable_snd.comp hm_t_pi)))).norm.aestronglyMeasurable
    have hdom_err : Integrable (fun ω ↦
        ‖gradient (globalObj f) (xbar t ω)‖ +
          ((Fintype.card ι : ℝ)⁻¹ *
            ((Fintype.card ι : ℝ) *
              (‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ +
                (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
                  (gossipContractionFactor (Matrix.hermitianSpectralGap hW) K *
                    (Fintype.card ι : ℝ) * η /
                    (1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K)) +
                (ζ + ‖gradient (globalObj f) (xbar t ω)‖))))) P :=
      int_t.2.1.add (((int_t.2.2.2.2.2.add
        (((integrable_const _).add (int_t.2.1.const_mul _)).mul_const _)).add
        ((integrable_const _).add int_t.2.1)).const_mul _ |>.const_mul _)
    refine hdom_err.mono' hm_err ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have htri : ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ ≤
        ‖gradient (globalObj f) (xbar t ω)‖ + ‖vbar t ω‖ := norm_sub_le _ _
    have hv_eq : vbar t ω = TauCeti.finiteMean ℝ (traj t ω).2.2 :=
      dnsgdTrajectory_mean_tracker_eq_mean_grad G hW gradF x₀ η K_hat K b _ t
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hv_bd : ‖vbar t ω‖ ≤
        (Fintype.card ι : ℝ)⁻¹ *
          ((Fintype.card ι : ℝ) *
            (‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ +
              (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
                (gossipContractionFactor (Matrix.hermitianSpectralGap hW) K *
                  (Fintype.card ι : ℝ) * η /
                  (1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K)) +
              (ζ + ‖gradient (globalObj f) (xbar t ω)‖))) := by
      rw [hv_eq, TauCeti.finiteMean_eq_inv_smul_sum, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 hcard_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hcard_pos.le)
      calc ‖∑ i : ι, (traj t ω).2.2 i‖
          ≤ ∑ i : ι, ‖(traj t ω).2.2 i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : ι, (‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ +
              (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
                (gossipContractionFactor (Matrix.hermitianSpectralGap hW) K *
                  (Fintype.card ι : ℝ) * η /
                  (1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K)) +
              (ζ + ‖gradient (globalObj f) (xbar t ω)‖)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : ‖(traj t ω).2.2 i‖ ≤
                ‖(traj t ω).2.2 i - gradient (f i) ((traj t ω).1 i)‖ +
                ‖gradient (f i) ((traj t ω).1 i) - gradient (f i) (xbar t ω)‖ +
                ‖gradient (f i) (xbar t ω)‖ := by
              have heq : (traj t ω).2.2.ofLp i =
                  ((traj t ω).2.2.ofLp i - gradient (f i) ((traj t ω).1.ofLp i)) +
                  ((gradient (f i) ((traj t ω).1.ofLp i) - gradient (f i) (xbar t ω)) +
                    gradient (f i) (xbar t ω)) := by abel
              have htri1 := norm_add_le
                ((traj t ω).2.2.ofLp i - gradient (f i) ((traj t ω).1.ofLp i))
                ((gradient (f i) ((traj t ω).1.ofLp i) - gradient (f i) (xbar t ω)) +
                  gradient (f i) (xbar t ω))
              rw [← heq] at htri1
              have htri2 := norm_add_le
                (gradient (f i) ((traj t ω).1.ofLp i) - gradient (f i) (xbar t ω))
                (gradient (f i) (xbar t ω))
              linarith [htri1, htri2]
            have h1a : ‖(traj t ω).2.2 i - gradient (f i) ((traj t ω).1 i)‖ ≤
                ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ :=
              PiLp.norm_apply_le ((traj t ω).2.2 - gradVec f (traj t ω).1) i
            have h1b : ‖gradient (f i) ((traj t ω).1 i) - gradient (f i) (xbar t ω)‖ ≤
                (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
                  (gossipContractionFactor (Matrix.hermitianSpectralGap hW) K *
                    (Fintype.card ι : ℝ) * η /
                    (1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K)) := by
              rw [norm_sub_rev]
              have hrad_i : L₁ * ‖xbar t ω - (traj t ω).1 i‖ ≤ 1 := by
                rw [norm_sub_rev]
                exact norm_dnsgdTrajectory_x_coord_sub_mean_le_inv G hW gradF x₀ hη hL₁_nn
                  K_hat K b hρ_le _ t i
              have hdiss : ‖gradient (f i) (xbar t ω)‖ ≤
                  ζ + ‖gradient (globalObj f) (xbar t ω)‖ := by
                have ht : ‖gradient (f i) (xbar t ω)‖ ≤
                    ‖gradient (f i) (xbar t ω) - gradient (globalObj f) (xbar t ω)‖ +
                      ‖gradient (globalObj f) (xbar t ω)‖ := by
                  simpa [sub_add_cancel] using
                    norm_add_le (gradient (f i) (xbar t ω) - gradient (globalObj f) (xbar t ω))
                      (gradient (globalObj f) (xbar t ω))
                linarith [HasBoundedGradDissimilarity.norm_gradient_sub_le
                  (f := f) (ζ := ζ) i (xbar t ω)]
              have hxi : ‖xbar t ω - (traj t ω).1 i‖ ≤
                  gossipContractionFactor (Matrix.hermitianSpectralGap hW) K *
                    (Fintype.card ι : ℝ) * η /
                    (1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K) := by
                rw [norm_sub_rev]
                exact (PiLp.norm_apply_le ((traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)) i).trans
                  (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hρ _ t)
              calc ‖gradient (f i) (xbar t ω) - gradient (f i) ((traj t ω).1 i)‖
                  ≤ (L₀ + L₁ * ‖gradient (f i) (xbar t ω)‖) *
                      ‖xbar t ω - (traj t ω).1 i‖ := (hf i).norm_gradient_sub_le hrad_i
                _ ≤ _ := by
                    have h1ρ : 0 < 1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K :=
                      sub_pos.2 hρ
                    have hρ_nn : 0 ≤ gossipContractionFactor (Matrix.hermitianSpectralGap hW) K :=
                      gossipContractionFactor_nonneg
                        (spectralGap_pos_of_networkMixing G hW).le
                        (spectralGap_le_one_of_networkMixing G hW) K
                    have hLf_nn : 0 ≤ Lf := hglob.nonneg_left
                    have hc : L₀ + L₁ * ‖gradient (f i) (xbar t ω)‖ ≤
                        Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖ := by
                      dsimp only [Lf]; nlinarith
                    exact mul_le_mul hc hxi (norm_nonneg _) (by positivity)
            have h1c : ‖gradient (f i) (xbar t ω)‖ ≤
                ζ + ‖gradient (globalObj f) (xbar t ω)‖ := by
              have ht : ‖gradient (f i) (xbar t ω)‖ ≤
                  ‖gradient (f i) (xbar t ω) - gradient (globalObj f) (xbar t ω)‖ +
                    ‖gradient (globalObj f) (xbar t ω)‖ := by
                simpa [sub_add_cancel] using
                  norm_add_le (gradient (f i) (xbar t ω) - gradient (globalObj f) (xbar t ω))
                    (gradient (globalObj f) (xbar t ω))
              linarith [HasBoundedGradDissimilarity.norm_gradient_sub_le
                (f := f) (ζ := ζ) i (xbar t ω)]
            linarith
        _ = (Fintype.card ι : ℝ) *
              (‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ +
                (Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
                  (gossipContractionFactor (Matrix.hermitianSpectralGap hW) K *
                    (Fintype.card ι : ℝ) * η /
                    (1 - gossipContractionFactor (Matrix.hermitianSpectralGap hW) K)) +
                (ζ + ‖gradient (globalObj f) (xbar t ω)‖)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hrhs_int : Integrable (fun ω ↦
      2 * η * ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ -
        η * (1 - η * L₁ / 2) * ‖gradient (globalObj f) (xbar t ω)‖ +
        (η / Real.sqrt (Fintype.card ι)) *
          ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ +
        η ^ 2 * Lf / 2) P :=
    (((h_err_int.const_mul _).sub (int_t.2.1.const_mul _)).add
      (int_t.2.2.2.1.const_mul _)).add (integrable_const _)
  have hint_step : (∫ ω, globalObj f (xbar (t + 1) ω) ∂P) -
      (∫ ω, globalObj f (xbar t ω) ∂P) ≤
      2 * η * (∫ ω, ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ ∂P) -
        η * (1 - η * L₁ / 2) * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P) +
        (η / Real.sqrt (Fintype.card ι)) *
          (∫ ω, ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ ∂P) +
        η ^ 2 * Lf / 2 := by
    rw [← integral_sub int_t1.1 int_t.1]
    calc (∫ ω, (globalObj f (xbar (t + 1) ω) - globalObj f (xbar t ω)) ∂P)
        ≤ ∫ ω, (2 * η * ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ -
            η * (1 - η * L₁ / 2) * ‖gradient (globalObj f) (xbar t ω)‖ +
            (η / Real.sqrt (Fintype.card ι)) *
              ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ +
            η ^ 2 * Lf / 2) ∂P :=
          integral_mono (int_t1.1.sub int_t.1) hrhs_int fun ω ↦
            globalObj_dnsgdTrajectory_mean_succ_le G hW hf (ζ := ζ) gradF x₀ hη h2L₁η
              K_hat K b _ t
      _ = 2 * η * (∫ ω, ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ ∂P) -
            η * (1 - η * L₁ / 2) * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P) +
            (η / Real.sqrt (Fintype.card ι)) *
              (∫ ω, ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ ∂P) +
            η ^ 2 * Lf / 2 := by
          have ha1 : Integrable (fun ω ↦
              2 * η * ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ -
                η * (1 - η * L₁ / 2) * ‖gradient (globalObj f) (xbar t ω)‖) P :=
            (h_err_int.const_mul _).sub (int_t.2.1.const_mul _)
          have ha2 : Integrable (fun ω ↦
              (2 * η * ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ -
                η * (1 - η * L₁ / 2) * ‖gradient (globalObj f) (xbar t ω)‖) +
              (η / Real.sqrt (Fintype.card ι)) *
                ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖) P :=
            ha1.add (int_t.2.2.2.1.const_mul _)
          have ha3 : Integrable (fun _ : Ω ↦ η ^ 2 * Lf / 2) P := integrable_const _
          rw [integral_add ha2 ha3,
            integral_add ha1 (int_t.2.2.2.1.const_mul _),
            integral_sub (h_err_int.const_mul _) (int_t.2.1.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const, probReal_univ, one_smul]
  have hmul_err : 2 * η * (∫ ω, ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ ∂P) ≤
      (2 * Real.sqrt 2 * η / Real.sqrt (Fintype.card ι)) *
        (∫ ω, (M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
          ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
      2 * η * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) := by
    have hsqrt_div : 2 * η * Real.sqrt (2 / (Fintype.card ι : ℝ)) =
        2 * Real.sqrt 2 * η / Real.sqrt (Fintype.card ι) := by
      rw [Real.sqrt_div (by positivity)]
      ring
    calc 2 * η * (∫ ω, ‖gradient (globalObj f) (xbar t ω) - vbar t ω‖ ∂P)
        ≤ 2 * η * (Real.sqrt (2 / (Fintype.card ι : ℝ)) *
            (∫ ω, (M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
              ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
            σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hvbar_err (by positivity)
      _ = (2 * Real.sqrt 2 * η / Real.sqrt (Fintype.card ι)) *
            (∫ ω, (M₀ + M₁ * ‖gradient (globalObj f) (xbar t ω)‖) *
              ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
          2 * η * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) := by
          rw [mul_add, ← mul_assoc, hsqrt_div]
          ring
  linarith

/-- **Lemma 9:** expected one-step gradient-tracker consensus
recursion along the DNSGD trajectory. -/
theorem lem_recursion_V [IsProbabilityMeasure P]
    {D : ι → Measure Ξ}
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ σ : ℝ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ]
    (horacle : IsStochasticGradOracle D f gradF σ)
    {η : ℝ} (hη : 0 ≤ η) (h2L₁η : 2 * L₁ * η ≤ 1)
    (K_hat K : ℕ) {b : ℕ} (hb : 0 < b)
    (hρ : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K < 1)
    (hρ_le : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K ≤
      1 / (1 + (Fintype.card ι : ℝ) * η * L₁))
    (x₀ : E) {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ) (t : ℕ) :
    let traj := fun s ω ↦ dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
    let xbar := fun s ω ↦ TauCeti.finiteMean ℝ (traj s ω).1
    let vbar := fun s ω ↦ TauCeti.finiteMean ℝ (traj s ω).2.1
    let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
    let Lf := L₀ + L₁ * ζ
    let M₂ := 3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η
    let M₃ := 3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁
    (∫ ω, ‖(traj (t + 1) ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar (t + 1) ω)‖ ∂P) ≤
      ρ * ((∫ ω, ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ ∂P) +
        (∫ ω, (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
          ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
        (M₂ + M₃ * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P)) *
          ((Fintype.card ι : ℝ) * η) +
        2 * Real.sqrt (Fintype.card ι) * σ / Real.sqrt b) := by
  intro traj xbar vbar ρ Lf M₂ M₃
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  have hLf_nn : 0 ≤ Lf := hglob.nonneg_left
  have hL₁η : L₁ * η ≤ 1 := by nlinarith
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ
  have int_t := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hρ hρ_le x₀ hproc t
  have int_t1 := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hρ hρ_le x₀ hproc (t + 1)
  have hprod_int : Integrable (fun ω ↦
      (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
        ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖) P := by
    let C_x : ℝ := ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)
    have hCx_nn : 0 ≤ C_x := by positivity
    have hdom : Integrable (fun ω ↦
        (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) * C_x) P :=
      ((integrable_const _).add (int_t.2.1.const_mul _)).mul_const _
    refine hdom.mono' ((aestronglyMeasurable_const.add
      (int_t.2.1.aestronglyMeasurable.const_mul _)).mul int_t.2.2.1.aestronglyMeasurable) ?_
    filter_upwards with ω
    have hM_nn : 0 ≤ M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖ := by
      have : 0 ≤ M₂ := by positivity
      have : 0 ≤ M₃ := by positivity
      positivity
    rw [Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hρ _ t) hM_nn
  have hlin_int : Integrable (fun ω ↦
      (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) * ((Fintype.card ι : ℝ) * η)) P :=
    ((integrable_const _).add (int_t.2.1.const_mul _)).mul_const _
  have hrhs_int : Integrable (fun ω ↦
      ρ * (‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ +
        (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
          ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ +
        (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) * ((Fintype.card ι : ℝ) * η) +
        ‖(traj (t + 1) ω).2.2 - gradVec f (traj (t + 1) ω).1‖ +
        ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖)) P :=
    ((((int_t.2.2.2.1.add hprod_int).add hlin_int).add int_t1.2.2.2.2.2).add
      int_t.2.2.2.2.2).const_mul ρ
  have hnoise_t1 := integral_norm_dnsgdTrajectory_grad_noise_le G hW hf (ζ := ζ) horacle
    hη h2L₁η K_hat K hb hρ hρ_le x₀ hproc (t + 1)
  have hnoise_t := integral_norm_dnsgdTrajectory_grad_noise_le G hW hf (ζ := ζ) horacle
    hη h2L₁η K_hat K hb hρ hρ_le x₀ hproc t
  have hlin_eq : (∫ ω, (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
      ((Fintype.card ι : ℝ) * η) ∂P) =
      (M₂ + M₃ * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P)) *
        ((Fintype.card ι : ℝ) * η) := by
    rw [integral_mul_const,
      integral_add (integrable_const _) (int_t.2.1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  calc (∫ ω, ‖(traj (t + 1) ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar (t + 1) ω)‖ ∂P)
      ≤ ∫ ω, ρ * (‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ +
          (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
            ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ +
          (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) * ((Fintype.card ι : ℝ) * η) +
          ‖(traj (t + 1) ω).2.2 - gradVec f (traj (t + 1) ω).1‖ +
          ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖) ∂P := by
        refine integral_mono int_t1.2.2.2.1 hrhs_int fun ω ↦ ?_
        have hstep := norm_dnsgdTrajectory_v_consensus_succ_le G hW hf (ζ := ζ) gradF x₀
          hη hL₁η K_hat K b hρ_le (fun r i k ↦ ξ r i k ω) t
        have hring : (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
            (‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ + (Fintype.card ι : ℝ) * η) =
            (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
              ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ +
            (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) * ((Fintype.card ι : ℝ) * η) := by
          ring
        linarith [hstep, hring]
    _ = ρ * ((∫ ω, ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ ∂P) +
          (∫ ω, (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
            ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
          (M₂ + M₃ * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P)) *
            ((Fintype.card ι : ℝ) * η) +
          (∫ ω, ‖(traj (t + 1) ω).2.2 - gradVec f (traj (t + 1) ω).1‖ ∂P) +
          (∫ ω, ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ ∂P)) := by
        have hi1 : Integrable (fun ω ↦
            ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ +
            (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
              ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖) P :=
          int_t.2.2.2.1.add hprod_int
        have hi2 : Integrable (fun ω ↦
            (‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ +
            (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
              ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖) +
            (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) * ((Fintype.card ι : ℝ) * η)) P :=
          hi1.add hlin_int
        have hi3 : Integrable (fun ω ↦
            ((‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ +
            (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
              ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖) +
            (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) * ((Fintype.card ι : ℝ) * η)) +
            ‖(traj (t + 1) ω).2.2 - gradVec f (traj (t + 1) ω).1‖) P :=
          hi2.add int_t1.2.2.2.2.2
        have hi4 : Integrable (fun ω ↦
            ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖) P := int_t.2.2.2.2.2
        rw [integral_const_mul,
          integral_add hi3 hi4,
          integral_add hi2 int_t1.2.2.2.2.2,
          integral_add hi1 hlin_int,
          integral_add int_t.2.2.2.1 hprod_int,
          hlin_eq]
    _ ≤ ρ * ((∫ ω, ‖(traj t ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar t ω)‖ ∂P) +
          (∫ ω, (M₂ + M₃ * ‖gradient (globalObj f) (xbar t ω)‖) *
            ‖(traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)‖ ∂P) +
          (M₂ + M₃ * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P)) *
            ((Fintype.card ι : ℝ) * η) +
          2 * Real.sqrt (Fintype.card ι) * σ / Real.sqrt b) := by
        have h2n : (∫ ω, ‖(traj (t + 1) ω).2.2 - gradVec f (traj (t + 1) ω).1‖ ∂P) +
            (∫ ω, ‖(traj t ω).2.2 - gradVec f (traj t ω).1‖ ∂P) ≤
            2 * Real.sqrt (Fintype.card ι) * σ / Real.sqrt b := by
          have : Real.sqrt (Fintype.card ι) * σ / Real.sqrt b +
              Real.sqrt (Fintype.card ι) * σ / Real.sqrt b =
              2 * Real.sqrt (Fintype.card ι) * σ / Real.sqrt b := by ring
          linarith [hnoise_t1, hnoise_t]
        exact mul_le_mul_of_nonneg_left (by linarith) hρ_nn

end TrajectoryExpectations

end Papers.arxiv_2509_08726
