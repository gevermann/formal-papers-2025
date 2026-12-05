module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2503_14447.ScoreEquicontinuity

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Univariate Scale and Shape MDPDE Asymptotic Normality

This module establishes the unconditional asymptotic normality (Section 2, `W1.1416` and `W1.1417`)
of the univariate scale MDPDE $\hat{\alpha}_{n,\tau}$ (known shape $\beta_0$) and the univariate
shape MDPDE $\hat{\beta}_{n,\tau}$ (known scale $\alpha_0$).

## Main declarations

- **Univariate scale & shape MDPDE asymptotic normality (Section 2)**:
  `tendstoInDistribution_mdpdeAlpha_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_mdpdeAlphaOn`,
  `tendstoInDistribution_mdpdeBeta_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_mdpdeBetaOn`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  lines 316–328, displays `\label{W1.1416}` and `\label{W1.1417}`): asymptotic normality of the
  univariate log-logistic MDPDEs $\hat{\alpha}_{n,\tau}$ and $\hat{\beta}_{n,\tau}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix NNReal

/-! ### Univariate Scale & Shape MDPDE Asymptotic Normality (Section 2, `W1.1416` & `W1.1417`) -/

private lemma hasFDerivAt_llPopScoreAlpha_slice {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ) :
    HasFDerivAt (fun α : ℝ ↦ llPopScoreAlpha τ α₀ β₀ α β₀)
      ((-J11 τ α₀ β₀) • ContinuousLinearMap.id ℝ ℝ) α₀ := by
  obtain ⟨r₀, hr₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpop_fderiv, _, hpop_at_self⟩ :=
    exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ !₂[α, β₀]
  have hemb_deriv : HasFDerivAt emb
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (!₂[(1 : ℝ), 0])) α₀ := by
    have hpi : HasFDerivAt (fun α (i : Fin 2) ↦ ![α, β₀] i)
        (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0]) α₀ :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [hasFDerivAt_id α₀, hasFDerivAt_const _ _]
    refine (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv :
      (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp α₀ hpi).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro x; ext i; fin_cases i <;> simp
  have hfd := ((llEProj 0).hasFDerivAt.comp !₂[α₀, β₀]
    (hpop_at_self ▸ hpop_fderiv !₂[α₀, β₀] (Metric.mem_closedBall_self hr₀.le))).comp α₀ hemb_deriv
  have hfun : (fun α : ℝ ↦ llPopScoreAlpha τ α₀ β₀ α β₀) =
      ((llEProj 0) ∘ llPopScore τ α₀ β₀) ∘ emb := by
    funext α; simp [emb]
  rw [hfun]
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro x; simp [JMat_def, Matrix.vecHead, mul_comm]

private lemma hasFDerivAt_llPopScoreBeta_slice {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ) :
    HasFDerivAt (fun β : ℝ ↦ llPopScoreBeta τ α₀ β₀ α₀ β)
      ((-J22 τ α₀ β₀) • ContinuousLinearMap.id ℝ ℝ) β₀ := by
  obtain ⟨r₀, hr₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpop_fderiv, _, hpop_at_self⟩ :=
    exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun β ↦ !₂[α₀, β]
  have hemb_deriv : HasFDerivAt emb
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (!₂[(0 : ℝ), 1])) β₀ := by
    have hpi : HasFDerivAt (fun β (i : Fin 2) ↦ ![α₀, β] i)
        (ContinuousLinearMap.pi ![0, ContinuousLinearMap.id ℝ ℝ]) β₀ :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [hasFDerivAt_const _ _, hasFDerivAt_id β₀]
    refine (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv :
      (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp β₀ hpi).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro x; ext i; fin_cases i <;> simp
  have hfd := ((llEProj 1).hasFDerivAt.comp !₂[α₀, β₀]
    (hpop_at_self ▸ hpop_fderiv !₂[α₀, β₀] (Metric.mem_closedBall_self hr₀.le))).comp β₀ hemb_deriv
  have hfun : (fun β : ℝ ↦ llPopScoreBeta τ α₀ β₀ α₀ β) =
      ((llEProj 1) ∘ llPopScore τ α₀ β₀) ∘ emb := by
    funext β; simp [emb]
  rw [hfun]
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro x; simp [JMat_def, Matrix.vecHead, mul_comm]

private def realMulCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun := (c * ·)
  invFun := (c⁻¹ * ·)
  map_add' := mul_add c
  map_smul' r x := by simp [mul_left_comm]
  left_inv := inv_mul_cancel_left₀ hc
  right_inv := mul_inv_cancel_left₀ hc
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma realMulCLE_coe (c : ℝ) (hc : c ≠ 0) :
    (realMulCLE c hc : ℝ →L[ℝ] ℝ) = c • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext; intro x; simp [realMulCLE]

private lemma realMulCLE_symm_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    (realMulCLE c hc).symm x = c⁻¹ * x := rfl

/-- **Univariate Scale MDPDE Asymptotic Normality (Section 2, eq. `W1.1416`, line 320)**:
for known shape $\beta_0$ and any a.e.-measurable compact-domain maximizer $\hat{\alpha}_{n,\tau}$
on `Kα ∈ 𝓝 α₀`,
`√n * (α_hat n - α₀) →_d N(0, (J_τ^{11})⁻¹ K_τ^{11} (J_τ^{11})⁻¹)`. -/
theorem tendstoInDistribution_mdpdeAlpha_of_isEmpiricalMaximizerOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {Kα : Set ℝ} (hK : IsCompact Kα) (hKpos : Kα ⊆ Set.Ioi 0) (hKint : Kα ∈ 𝓝 α₀)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {α_hat : ℕ → Ω → ℝ} (hα_meas : ∀ n, AEMeasurable (α_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn Kα
        (fun α ↦ llEmpiricalDPDObjective τ α β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
        (α_hat n ω))
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (⟨(J11 τ α₀ β₀)⁻¹ * K11 τ α₀ β₀ * (J11 τ α₀ β₀)⁻¹,
      by have := J11_pos hα₀ hβ₀ hτ (dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom)
         have := K11_pos hα₀ hβ₀ hτ hmom; positivity⟩ : ℝ≥0)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (α_hat n ω - α₀))
      atTop W (fun _ ↦ P) P' := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : α₀ ∈ Kα := mem_of_mem_nhds hKint
  have hae_conv := ae_tendsto_mdpdeAlpha_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom1 hK hKpos hmem₀
    hindep hX hmax
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖α_hat n ω - α₀‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_ae_tendsto hα_meas hae_conv hδ
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ !₂[α, β₀]
  have hemb_cont : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const])
  have hemb_norm : ∀ a : ℝ, ‖emb a - !₂[α₀, β₀]‖ = ‖a - α₀‖ := fun a ↦ by
    rw [EuclideanSpace.norm_eq]; simp [emb, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have hcons2 : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖emb (α_hat n ω) - !₂[α₀, β₀]‖})
      atTop (𝓝 0) := fun δ hδ ↦ by simpa only [hemb_norm] using hcons δ hδ
  have heq_cont : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε * ((√(n : ℝ))⁻¹ + ‖α_hat n ω - α₀‖) ≤
      ‖(dpdScoreAvgAlpha τ (α_hat n ω) β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScoreAlpha τ α₀ β₀ (α_hat n ω) β₀) -
        (dpdScoreAvgAlpha τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScoreAlpha τ α₀ β₀ α₀ β₀)‖}) atTop (𝓝 0) := fun ε hε ↦ by
    have h2 := tendsto_dpdScoreAvgVec_equicontinuity hα₀ hβ₀ hτ hmom1 hindep hX hcons2 hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) h2
    have hle : ‖(dpdScoreAvgAlpha τ (α_hat n ω) β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScoreAlpha τ α₀ β₀ (α_hat n ω) β₀) -
        (dpdScoreAvgAlpha τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScoreAlpha τ α₀ β₀ α₀ β₀)‖ ≤
        ‖(dpdScoreAvgVec τ (emb (α_hat n ω) 0) (emb (α_hat n ω) 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ (emb (α_hat n ω))) -
        (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ !₂[α₀, β₀])‖ := by
      simpa [emb] using PiLp.norm_apply_le
        ((dpdScoreAvgVec τ (emb (α_hat n ω) 0) (emb (α_hat n ω) 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ (emb (α_hat n ω))) -
        (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ !₂[α₀, β₀])) 0
    simp only [Set.mem_ofPred_eq, hemb_norm] at hω ⊢; exact hω.trans hle
  obtain ⟨r₀, hr₀, _, _, hBdom, _⟩ := exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom1
  have hZ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖√(n : ℝ) •
      dpdScoreAvgAlpha τ (α_hat n ω) β₀ (fun i : Fin n ↦ X (i : ℕ) ω)‖}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨U, hUK, hUopen, hα₀U⟩ := mem_nhds_iff.mp hKint
    let V := U ∩ Metric.ball α₀ r₀
    have hV_nhds : V ∈ 𝓝 α₀ :=
      (hUopen.inter Metric.isOpen_ball).mem_nhds ⟨hα₀U, Metric.mem_ball_self hr₀⟩
    let S : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ)) := fun n ↦
      {p | p.1 ∈ Metric.ball !₂[α₀, β₀] r₀ ∧ ∀ i : Fin n, 0 < p.2 i}
    let Y : ℕ → Ω → ℝ := fun n ω ↦
      ((S n).indicator (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2)
        (emb (α_hat n ω), fun i : Fin n ↦ X (i : ℕ) ω)) 0
    have hY_meas : ∀ n, AEMeasurable (Y n) P := fun n ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp_aemeasurable
        (aemeasurable_guarded_score_vec hτ hBdom hX
          (hemb_cont.measurable.comp_aemeasurable (hα_meas n)))
    have hY_ae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Y n ω = 0 := by
      filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX, hae_conv, hmax] with ω hpos hconv hm
      filter_upwards [eventually_gt_atTop 0, hconv.eventually hV_nhds, hm] with n hn hαV hmn
      have hball2 : emb (α_hat n ω) ∈ Metric.ball !₂[α₀, β₀] r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, hemb_norm]
        simpa [Metric.mem_ball, dist_eq_norm] using hαV.2
      have hα_pos : 0 < α_hat n ω := hKpos hmn.1
      have hloc : IsLocalMax (fun a ↦ llEmpiricalDPDObjective τ a β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
          (α_hat n ω) := by
        filter_upwards [mem_of_superset (hUopen.mem_nhds hαV.1) hUK] with a ha
        exact hmn.2 a ha
      have hd := hloc.hasDerivAt_eq_zero
        (hasDerivAt_llEmpiricalDPDObjective_alpha hn hα_pos hβ₀ hτ hmom1 (fun i ↦ hpos i))
      have h0 : dpdScoreAvgAlpha τ (α_hat n ω) β₀ (fun i : Fin n ↦ X (i : ℕ) ω) = 0 := by
        have := (mul_eq_zero.mp hd).resolve_left (by linarith : (1 : ℝ) + τ ≠ 0)
        simpa [dpdScoreAvgAlpha_def, dpdScoreAlpha_def, llRawScoreAlpha_def] using this
      have hmemS : (emb (α_hat n ω), fun i : Fin n ↦ X (i : ℕ) ω) ∈ S n :=
        ⟨hball2, fun i ↦ hpos _⟩
      dsimp only [Y]
      rw [Set.indicator_of_mem hmemS]; simp [emb, h0]
    have hY_lim := tendsto_measureReal_of_ae_eventually_eq_zero hY_meas hY_ae hε
    let G : Set Ω := {ω | ∀ k : ℕ, 0 < X k ω}
    have hGc : P Gᶜ = 0 := ae_iff.mp (ae_all_pos_of_hasLaw_logLogistic hX)
    refine tendsto_measureReal_le_union_ae hGc
      (B := fun n ↦ {ω | r₀ ≤ ‖α_hat n ω - α₀‖} ∪ {ω | ε ≤ ‖Y n ω‖})
      (Eventually.of_forall fun n ω ⟨hω, hpos⟩ ↦ ?_) ?_
    · by_cases hball : r₀ ≤ ‖α_hat n ω - α₀‖
      · exact Or.inl hball
      · right
        have hmem2 : (emb (α_hat n ω), fun i : Fin n ↦ X (i : ℕ) ω) ∈ S n :=
          ⟨by rw [Metric.mem_ball, dist_eq_norm, hemb_norm]; exact lt_of_not_ge hball,
           fun i ↦ hpos _⟩
        have hYeq : Y n ω = √(n : ℝ) •
            dpdScoreAvgAlpha τ (α_hat n ω) β₀ (fun i : Fin n ↦ X (i : ℕ) ω) := by
          dsimp only [Y]
          rw [Set.indicator_of_mem hmem2]
          simp [dpdScoreAvgVec_def, emb]
        simpa only [Set.mem_ofPred_eq, hYeq] using hω
    · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_union_le _ _)
        (by simpa using (hcons r₀ hr₀).add hY_lim)
  have hJ11 := J11_pos hα₀ hβ₀ hτ hmom1
  have hK11 := K11_pos hα₀ hβ₀ hτ hmom
  let vK : ℝ≥0 := ⟨K11 τ α₀ β₀, hK11.le⟩
  let vLim : ℝ≥0 := ⟨(J11 τ α₀ β₀)⁻¹ * K11 τ α₀ β₀ * (J11 τ α₀ β₀)⁻¹, by positivity⟩
  let V : ℝ ≃L[ℝ] ℝ := realMulCLE (-J11 τ α₀ β₀) (neg_ne_zero.mpr hJ11.ne')
  have hΨ0 : llPopScoreAlpha τ α₀ β₀ α₀ β₀ = 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (llPopScore_self hα₀ hβ₀ hτ hmom1)
    simpa using this
  have hΨ_deriv : HasFDerivAt (fun α : ℝ ↦ llPopScoreAlpha τ α₀ β₀ α β₀) (V : ℝ →L[ℝ] ℝ) α₀ := by
    rw [realMulCLE_coe]; exact hasFDerivAt_llPopScoreAlpha_slice hα₀ hβ₀ hτ hmom1
  have hZlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 vK) (gaussianReal 0 vK) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_mul_dpdScoreAvgAlpha hα₀ hβ₀ hτ hmom hindep hX hZlaw
  have hbah := tendstoInDistribution_of_zEstimator_bahadur (V := V) (r := fun n : ℕ ↦ √(n : ℝ))
    (Ψ := fun α ↦ llPopScoreAlpha τ α₀ β₀ α β₀) (θ₀ := α₀)
    (Ψ_est := fun n ω α ↦ dpdScoreAvgAlpha τ α β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
    (θ_hat := α_hat) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hΨ0 hΨ_deriv hα_meas hcons hZ heq_cont (by simpa [smul_eq_mul] using hCLT)
  have hmap : (gaussianReal 0 vK).map (fun x : ℝ ↦ -V.symm (id x)) = gaussianReal 0 vLim := by
    have hfun : (fun x : ℝ ↦ -V.symm (id x)) = fun x : ℝ ↦ (J11 τ α₀ β₀)⁻¹ * x := by
      ext x; simp [V, realMulCLE_symm_apply]
    rw [hfun, gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.coe_injective
    let s1 : ℝ≥0 := ⟨(J11 τ α₀ β₀)⁻¹ ^ 2, sq_nonneg _⟩
    change ((s1 * vK : ℝ≥0) : ℝ) = (vLim : ℝ)
    rw [NNReal.coe_mul]
    exact show ((J11 τ α₀ β₀)⁻¹ : ℝ) ^ 2 * K11 τ α₀ β₀ =
      (J11 τ α₀ β₀)⁻¹ * K11 τ α₀ β₀ * (J11 τ α₀ β₀)⁻¹ by ring
  simpa [smul_eq_mul] using
    tendstoInDistribution_congr_law hbah (by fun_prop) hW.aemeasurable (hmap.trans hW.map_eq.symm)

/-- **Asymptotic Normality of the Concrete 1D Scale MDPDE `mdpdeAlphaOn`** (Section 2, eq.
`W1.1416`). -/
theorem tendstoInDistribution_mdpdeAlphaOn {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {Kα : Set ℝ} (hK : IsCompact Kα) (hKpos : Kα ⊆ Set.Ioi 0) (hKint : Kα ∈ 𝓝 α₀)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (⟨(J11 τ α₀ β₀)⁻¹ * K11 τ α₀ β₀ * (J11 τ α₀ β₀)⁻¹,
      by have := J11_pos hα₀ hβ₀ hτ (dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom)
         have := K11_pos hα₀ hβ₀ hτ hmom; positivity⟩ : ℝ≥0)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (mdpdeAlphaOn τ β₀ Kα (fun i : Fin n ↦ X (i : ℕ) ω) - α₀))
      atTop W (fun _ ↦ P) P' := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : α₀ ∈ Kα := mem_of_mem_nhds hKint
  refine tendstoInDistribution_mdpdeAlpha_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKpos hKint
    hindep hX (fun n ↦ (measurable_mdpdeAlphaOn hβ₀ hτ hmom1 ⟨_, hmem₀⟩ hK hKpos
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦
    isEmpiricalMaximizerOn_mdpdeAlphaOn hβ₀ hτ hmom1 ⟨_, hmem₀⟩ hK hKpos (fun i ↦ hpos i)

/-- **Univariate Shape MDPDE Asymptotic Normality (Section 2, eq. `W1.1417`, line 326)**:
for known scale $\alpha_0$ and any a.e.-measurable compact-domain maximizer $\hat{\beta}_{n,\tau}$
on `Kβ ∈ 𝓝 β₀`,
`√n * (β_hat n - β₀) →_d N(0, (J_τ^{22})⁻¹ K_τ^{22} (J_τ^{22})⁻¹)`. -/
theorem tendstoInDistribution_mdpdeBeta_of_isEmpiricalMaximizerOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {Kβ : Set ℝ} (hK : IsCompact Kβ)
    (hKdom : ∀ β ∈ Kβ, 0 < β ∧ dpdMomentCondition β τ ∧ 0 < β₀ + τ * (β - 1))
    (hKint : Kβ ∈ 𝓝 β₀)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {β_hat : ℕ → Ω → ℝ} (hβ_meas : ∀ n, AEMeasurable (β_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn Kβ
        (fun β ↦ llEmpiricalDPDObjective τ α₀ β (fun i : Fin n ↦ X (i : ℕ) ω))
        (β_hat n ω))
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (⟨(J22 τ α₀ β₀)⁻¹ * K22 τ α₀ β₀ * (J22 τ α₀ β₀)⁻¹,
      by have := J22_pos hα₀ hβ₀ hτ (dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom)
         have := K22_pos hα₀ hβ₀ hτ hmom; positivity⟩ : ℝ≥0)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (β_hat n ω - β₀))
      atTop W (fun _ ↦ P) P' := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : β₀ ∈ Kβ := mem_of_mem_nhds hKint
  have hae_conv := ae_tendsto_mdpdeBeta_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hK hKdom hmem₀
    hindep hX hmax
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖β_hat n ω - β₀‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_ae_tendsto hβ_meas hae_conv hδ
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun β ↦ !₂[α₀, β]
  have hemb_cont : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id])
  have hemb_norm : ∀ b : ℝ, ‖emb b - !₂[α₀, β₀]‖ = ‖b - β₀‖ := fun b ↦ by
    rw [EuclideanSpace.norm_eq]; simp [emb, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have hcons2 : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖emb (β_hat n ω) - !₂[α₀, β₀]‖})
      atTop (𝓝 0) := fun δ hδ ↦ by simpa only [hemb_norm] using hcons δ hδ
  have heq_cont : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε * ((√(n : ℝ))⁻¹ + ‖β_hat n ω - β₀‖) ≤
      ‖(dpdScoreAvgBeta τ α₀ (β_hat n ω) (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScoreBeta τ α₀ β₀ α₀ (β_hat n ω)) -
        (dpdScoreAvgBeta τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScoreBeta τ α₀ β₀ α₀ β₀)‖}) atTop (𝓝 0) := fun ε hε ↦ by
    have h2 := tendsto_dpdScoreAvgVec_equicontinuity hα₀ hβ₀ hτ hmom1 hindep hX hcons2 hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) h2
    have hle : ‖(dpdScoreAvgBeta τ α₀ (β_hat n ω) (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScoreBeta τ α₀ β₀ α₀ (β_hat n ω)) -
        (dpdScoreAvgBeta τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScoreBeta τ α₀ β₀ α₀ β₀)‖ ≤
        ‖(dpdScoreAvgVec τ (emb (β_hat n ω) 0) (emb (β_hat n ω) 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ (emb (β_hat n ω))) -
        (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ !₂[α₀, β₀])‖ := by
      simpa [emb] using PiLp.norm_apply_le
        ((dpdScoreAvgVec τ (emb (β_hat n ω) 0) (emb (β_hat n ω) 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ (emb (β_hat n ω))) -
        (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ !₂[α₀, β₀])) 1
    simp only [Set.mem_ofPred_eq, hemb_norm] at hω ⊢; exact hω.trans hle
  obtain ⟨r₀, hr₀, _, _, hBdom, _⟩ := exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom1
  have hZ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖√(n : ℝ) •
      dpdScoreAvgBeta τ α₀ (β_hat n ω) (fun i : Fin n ↦ X (i : ℕ) ω)‖}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨U, hUK, hUopen, hβ₀U⟩ := mem_nhds_iff.mp hKint
    let V := U ∩ Metric.ball β₀ r₀
    have hV_nhds : V ∈ 𝓝 β₀ :=
      (hUopen.inter Metric.isOpen_ball).mem_nhds ⟨hβ₀U, Metric.mem_ball_self hr₀⟩
    let S : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ)) := fun n ↦
      {p | p.1 ∈ Metric.ball !₂[α₀, β₀] r₀ ∧ ∀ i : Fin n, 0 < p.2 i}
    let Y : ℕ → Ω → ℝ := fun n ω ↦
      ((S n).indicator (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2)
        (emb (β_hat n ω), fun i : Fin n ↦ X (i : ℕ) ω)) 1
    have hY_meas : ∀ n, AEMeasurable (Y n) P := fun n ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp_aemeasurable
        (aemeasurable_guarded_score_vec hτ hBdom hX
          (hemb_cont.measurable.comp_aemeasurable (hβ_meas n)))
    have hY_ae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Y n ω = 0 := by
      filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX, hae_conv, hmax] with ω hpos hconv hm
      filter_upwards [eventually_gt_atTop 0, hconv.eventually hV_nhds, hm] with n hn hβV hmn
      have hball2 : emb (β_hat n ω) ∈ Metric.ball !₂[α₀, β₀] r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, hemb_norm]
        simpa [Metric.mem_ball, dist_eq_norm] using hβV.2
      have hdom := hKdom (β_hat n ω) hmn.1
      have hloc : IsLocalMax (fun b ↦ llEmpiricalDPDObjective τ α₀ b (fun i : Fin n ↦ X (i : ℕ) ω))
          (β_hat n ω) := by
        filter_upwards [mem_of_superset (hUopen.mem_nhds hβV.1) hUK] with b hb
        exact hmn.2 b hb
      have hd := hloc.hasDerivAt_eq_zero
        (hasDerivAt_llEmpiricalDPDObjective_beta hn hα₀ hdom.1 hτ hdom.2.1 (fun i : Fin n ↦ hpos i))
      have h0 : dpdScoreAvgBeta τ α₀ (β_hat n ω) (fun i : Fin n ↦ X (i : ℕ) ω) = 0 := by
        have := (mul_eq_zero.mp hd).resolve_left (by linarith : (1 : ℝ) + τ ≠ 0)
        simpa [dpdScoreAvgBeta_def, dpdScoreBeta_def, llRawScoreBeta_def] using this
      have hmemS : (emb (β_hat n ω), fun i : Fin n ↦ X (i : ℕ) ω) ∈ S n :=
        ⟨hball2, fun i ↦ hpos _⟩
      dsimp only [Y]
      rw [Set.indicator_of_mem hmemS]; simp [emb, h0]
    have hY_lim := tendsto_measureReal_of_ae_eventually_eq_zero hY_meas hY_ae hε
    let G : Set Ω := {ω | ∀ k : ℕ, 0 < X k ω}
    have hGc : P Gᶜ = 0 := ae_iff.mp (ae_all_pos_of_hasLaw_logLogistic hX)
    refine tendsto_measureReal_le_union_ae hGc
      (B := fun n ↦ {ω | r₀ ≤ ‖β_hat n ω - β₀‖} ∪ {ω | ε ≤ ‖Y n ω‖})
      (Eventually.of_forall fun n ω ⟨hω, hpos⟩ ↦ ?_) ?_
    · by_cases hball : r₀ ≤ ‖β_hat n ω - β₀‖
      · exact Or.inl hball
      · right
        have hmem2 : (emb (β_hat n ω), fun i : Fin n ↦ X (i : ℕ) ω) ∈ S n :=
          ⟨by rw [Metric.mem_ball, dist_eq_norm, hemb_norm]; exact lt_of_not_ge hball,
           fun i ↦ hpos _⟩
        have hYeq : Y n ω = √(n : ℝ) •
            dpdScoreAvgBeta τ α₀ (β_hat n ω) (fun i : Fin n ↦ X (i : ℕ) ω) := by
          dsimp only [Y]
          rw [Set.indicator_of_mem hmem2]
          simp [dpdScoreAvgVec_def, emb]
        simpa only [Set.mem_ofPred_eq, hYeq] using hω
    · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_union_le _ _)
        (by simpa using (hcons r₀ hr₀).add hY_lim)
  have hJ22 := J22_pos hα₀ hβ₀ hτ hmom1
  have hK22 := K22_pos hα₀ hβ₀ hτ hmom
  let vK : ℝ≥0 := ⟨K22 τ α₀ β₀, hK22.le⟩
  let vLim : ℝ≥0 := ⟨(J22 τ α₀ β₀)⁻¹ * K22 τ α₀ β₀ * (J22 τ α₀ β₀)⁻¹, by positivity⟩
  let V : ℝ ≃L[ℝ] ℝ := realMulCLE (-J22 τ α₀ β₀) (neg_ne_zero.mpr hJ22.ne')
  have hΨ0 : llPopScoreBeta τ α₀ β₀ α₀ β₀ = 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (llPopScore_self hα₀ hβ₀ hτ hmom1)
    simpa using this
  have hΨ_deriv : HasFDerivAt (fun β : ℝ ↦ llPopScoreBeta τ α₀ β₀ α₀ β) (V : ℝ →L[ℝ] ℝ) β₀ := by
    rw [realMulCLE_coe]; exact hasFDerivAt_llPopScoreBeta_slice hα₀ hβ₀ hτ hmom1
  have hZlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 vK) (gaussianReal 0 vK) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_mul_dpdScoreAvgBeta hα₀ hβ₀ hτ hmom hindep hX hZlaw
  have hbah := tendstoInDistribution_of_zEstimator_bahadur (V := V) (r := fun n : ℕ ↦ √(n : ℝ))
    (Ψ := fun β ↦ llPopScoreBeta τ α₀ β₀ α₀ β) (θ₀ := β₀)
    (Ψ_est := fun n ω β ↦ dpdScoreAvgBeta τ α₀ β (fun i : Fin n ↦ X (i : ℕ) ω))
    (θ_hat := β_hat) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hΨ0 hΨ_deriv hβ_meas hcons hZ heq_cont (by simpa [smul_eq_mul] using hCLT)
  have hmap : (gaussianReal 0 vK).map (fun x : ℝ ↦ -V.symm (id x)) = gaussianReal 0 vLim := by
    have hfun : (fun x : ℝ ↦ -V.symm (id x)) = fun x : ℝ ↦ (J22 τ α₀ β₀)⁻¹ * x := by
      ext x; simp [V, realMulCLE_symm_apply]
    rw [hfun, gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.coe_injective
    let s1 : ℝ≥0 := ⟨(J22 τ α₀ β₀)⁻¹ ^ 2, sq_nonneg _⟩
    change ((s1 * vK : ℝ≥0) : ℝ) = (vLim : ℝ)
    rw [NNReal.coe_mul]
    exact show ((J22 τ α₀ β₀)⁻¹ : ℝ) ^ 2 * K22 τ α₀ β₀ =
      (J22 τ α₀ β₀)⁻¹ * K22 τ α₀ β₀ * (J22 τ α₀ β₀)⁻¹ by ring
  simpa [smul_eq_mul] using
    tendstoInDistribution_congr_law hbah (by fun_prop) hW.aemeasurable (hmap.trans hW.map_eq.symm)

/-- **Asymptotic Normality of the Concrete 1D Shape MDPDE `mdpdeBetaOn`** (Section 2, eq.
`W1.1417`). -/
theorem tendstoInDistribution_mdpdeBetaOn {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {Kβ : Set ℝ} (hK : IsCompact Kβ)
    (hKdom : ∀ β ∈ Kβ, 0 < β ∧ dpdMomentCondition β τ ∧ 0 < β₀ + τ * (β - 1))
    (hKint : Kβ ∈ 𝓝 β₀)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (⟨(J22 τ α₀ β₀)⁻¹ * K22 τ α₀ β₀ * (J22 τ α₀ β₀)⁻¹,
      by have := J22_pos hα₀ hβ₀ hτ (dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom)
         have := K22_pos hα₀ hβ₀ hτ hmom; positivity⟩ : ℝ≥0)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (mdpdeBetaOn τ α₀ Kβ (fun i : Fin n ↦ X (i : ℕ) ω) - β₀))
      atTop W (fun _ ↦ P) P' := by
  have hmem₀ : β₀ ∈ Kβ := mem_of_mem_nhds hKint
  refine tendstoInDistribution_mdpdeBeta_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom hKint
    hindep hX (fun n ↦ (measurable_mdpdeBetaOn hα₀ hτ ⟨_, hmem₀⟩ hK
      (fun β hβ ↦ ⟨(hKdom β hβ).1, (hKdom β hβ).2.1⟩) (fun i ↦ hX_meas (i : ℕ))).aemeasurable)
      ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeBetaOn hα₀ hτ ⟨_, hmem₀⟩ hK
    (fun β hβ ↦ ⟨(hKdom β hβ).1, (hKdom β hβ).2.1⟩) (fun i ↦ hpos i)

end Papers.arxiv_2503_14447

end
