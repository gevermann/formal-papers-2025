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

import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Joint 2D MDPDE Bahadur Representation and Asymptotic Normality

This module derives the interior Fermat score-vanishing condition for unconstrained empirical
maximizers and establishes the unconditional Bahadur representation, Huber sandwich asymptotic
normality, and marginal coordinate asymptotic normalities for the joint two-parameter MDPDE
$(\hat{\alpha}_{n,\tau}, \hat{\beta}_{n,\tau})$.

## Main declarations

- **Joint 2D MDPDE Bahadur representation & asymptotic normality**:
  `tendsto_bahadur_mdpdeJoint_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_mdpdeJointOn`, `tendstoInDistribution_mdpdeJoint_coord0`,
  `tendstoInDistribution_mdpdeJoint_coord1`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  lines 207–241, displays `\label{J}` and `\label{W1.1421}`): asymptotic normality of the
  bivariate log-logistic MDPDE with Huber sandwich covariance $\Sigma_\tau(\alpha_0, \beta_0)$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix NNReal

/-! ### 1. Interior Fermat Score Vanishing & Joint 2D MDPDE Asymptotic Normality -/

private lemma dpdScoreAvgVec_eq_zero_of_interior_maximizer {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ}
    (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin 2))} {X : Fin n → ℝ} (hX : ∀ i, 0 < X i)
    {θ : EuclideanSpace ℝ (Fin 2)} (hKint : K ∈ 𝓝 θ)
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hmom : dpdMomentCondition (θ 1) τ)
    (hmax : IsEmpiricalMaximizerOn K
      (fun p ↦ llEmpiricalDPDObjective τ (p 0) (p 1) X) θ) :
    dpdScoreAvgVec τ (θ 0) (θ 1) X = 0 := by
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hmaxA : IsLocalMax (fun a ↦ llEmpiricalDPDObjective τ a (θ 1) X) (θ 0) := by
    let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun a ↦ !₂[a, θ 1]
    have hemb : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const])
    have hemb_at : emb (θ 0) = θ := by ext i; fin_cases i <;> rfl
    have hpre : emb ⁻¹' K ∈ 𝓝 (θ 0) := hemb.continuousAt.preimage_mem_nhds (hemb_at.symm ▸ hKint)
    filter_upwards [hpre] with a ha
    simpa [emb] using hmax.2 (emb a) ha
  have hmaxB : IsLocalMax (fun b ↦ llEmpiricalDPDObjective τ (θ 0) b X) (θ 1) := by
    let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun b ↦ !₂[θ 0, b]
    have hemb : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id])
    have hemb_at : emb (θ 1) = θ := by ext i; fin_cases i <;> rfl
    have hpre : emb ⁻¹' K ∈ 𝓝 (θ 1) := hemb.continuousAt.preimage_mem_nhds (hemb_at.symm ▸ hKint)
    filter_upwards [hpre] with b hb
    simpa [emb] using hmax.2 (emb b) hb
  have hdA := hmaxA.hasDerivAt_eq_zero
    (hasDerivAt_llEmpiricalDPDObjective_alpha hn hθ0 hθ1 hτ hmom hX)
  have hdB := hmaxB.hasDerivAt_eq_zero
    (hasDerivAt_llEmpiricalDPDObjective_beta hn hθ0 hθ1 hτ hmom hX)
  have h0 : dpdScoreAvgAlpha τ (θ 0) (θ 1) X = 0 := by
    have := (mul_eq_zero.mp hdA).resolve_left h1τ
    simpa [dpdScoreAvgAlpha_def, dpdScoreAlpha_def, llRawScoreAlpha_def] using this
  have h1 : dpdScoreAvgBeta τ (θ 0) (θ 1) X = 0 := by
    have := (mul_eq_zero.mp hdB).resolve_left h1τ
    simpa [dpdScoreAvgBeta_def, dpdScoreBeta_def, llRawScoreBeta_def] using this
  ext i; fin_cases i <;> simp [dpdScoreAvgVec_def, h0, h1]

private lemma tendsto_sqrt_smul_score_zero_of_interior_maximizer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ}
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hae_conv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 !₂[α₀, β₀]))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖√(n : ℝ) •
      dpdScoreAvgVec τ (θ_hat n ω 0) (θ_hat n ω 1) (fun i : Fin n ↦ X (i : ℕ) ω)‖})
      atTop (𝓝 0) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  obtain ⟨r₀, hr₀, _, _, hBdom, _⟩ := exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom
  obtain ⟨U, hUK, hUopen, hθ₀U⟩ := mem_nhds_iff.mp hKint
  let V := U ∩ Metric.ball θ₀ r₀
  have hVopen : IsOpen V := hUopen.inter Metric.isOpen_ball
  have hV_nhds : V ∈ 𝓝 θ₀ := hVopen.mem_nhds ⟨hθ₀U, Metric.mem_ball_self hr₀⟩
  let S : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ)) := fun n ↦
    {p | p.1 ∈ Metric.ball θ₀ r₀ ∧ ∀ i : Fin n, 0 < p.2 i}
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    (S n).indicator (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2)
      (θ_hat n ω, fun i : Fin n ↦ X (i : ℕ) ω)
  have hY_meas : ∀ n, AEMeasurable (Y n) P := fun n ↦
    aemeasurable_guarded_score_vec hτ hBdom hX (hθ_meas n)
  have hY_ae_zero : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Y n ω = 0 := by
    filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX, hae_conv, hmax] with ω hpos hconv hm
    filter_upwards [eventually_gt_atTop 0, hconv.eventually hV_nhds, hm] with n hn hθV hmn
    have hθB : θ_hat n ω ∈ Metric.closedBall θ₀ r₀ := Metric.ball_subset_closedBall hθV.2
    have hdom := hBdom (θ_hat n ω) hθB
    have hK_nhds_θ : K ∈ 𝓝 (θ_hat n ω) := mem_of_superset (hUopen.mem_nhds hθV.1) hUK
    have hmemS : (θ_hat n ω, fun i : Fin n ↦ X (i : ℕ) ω) ∈ S n :=
      ⟨hθV.2, fun i ↦ hpos _⟩
    dsimp only [Y]
    rw [Set.indicator_of_mem hmemS,
      dpdScoreAvgVec_eq_zero_of_interior_maximizer hτ hn (fun i ↦ hpos i) hK_nhds_θ
        hdom.1 hdom.2.1 hdom.2.2.1 hmn, smul_zero]
  have hY_lim := tendsto_measureReal_of_ae_eventually_eq_zero hY_meas hY_ae_zero hε
  have hcons := tendsto_measureReal_norm_sub_ge_of_ae_tendsto hθ_meas hae_conv hr₀
  let G : Set Ω := {ω | ∀ k : ℕ, 0 < X k ω}
  have hGc : P Gᶜ = 0 := ae_iff.mp (ae_all_pos_of_hasLaw_logLogistic hX)
  refine tendsto_measureReal_le_union_ae hGc
    (B := fun n ↦ {ω | r₀ ≤ ‖θ_hat n ω - θ₀‖} ∪ {ω | ε ≤ ‖Y n ω‖})
    (Eventually.of_forall fun n ω ⟨hω, hpos⟩ ↦ ?_) ?_
  · by_cases hball : r₀ ≤ ‖θ_hat n ω - θ₀‖
    · exact Or.inl hball
    · right
      have hmem : (θ_hat n ω, fun i : Fin n ↦ X (i : ℕ) ω) ∈ S n :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_not_ge hball, fun i ↦ hpos _⟩
      have hYeq : Y n ω = √(n : ℝ) •
          dpdScoreAvgVec τ (θ_hat n ω 0) (θ_hat n ω 1) (fun i : Fin n ↦ X (i : ℕ) ω) := by
        dsimp only [Y]; rw [Set.indicator_of_mem hmem]
      simpa only [Set.mem_ofPred_eq, hYeq] using hω
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_union_le _ _) (by simpa using hcons.add hY_lim)

private lemma matrix_inv_neg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hA])

/-- **Joint 2D MDPDE Bahadur Representation**: any a.e.-measurable compact-domain empirical
maximizer `θ_hat n` with `K ∈ 𝓝 !₂[α₀, β₀]` satisfies
`√n • (θ_hat n - θ₀) - J_τ(α₀, β₀)⁻¹ (√n • U_{n,τ}(α₀, β₀)) →_P 0`. -/
theorem tendsto_bahadur_mdpdeJoint_of_isEmpiricalMaximizerOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      ‖√(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]) -
        (JMat τ α₀ β₀)⁻¹.toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖})
      atTop (𝓝 0) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : θ₀ ∈ K := mem_of_mem_nhds hKint
  have hae_conv := ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hK hKdom hmem₀
    hindep hX hmax
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_ae_tendsto hθ_meas hae_conv hδ
  have hZ : ∀ δ > 0, Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖√(n : ℝ) •
      dpdScoreAvgVec τ (θ_hat n ω 0) (θ_hat n ω 1) (fun i : Fin n ↦ X (i : ℕ) ω)‖})
      atTop (𝓝 0) := fun _ hδ ↦
    tendsto_sqrt_smul_score_zero_of_interior_maximizer hα₀ hβ₀ hτ hmom1 hKint hX hθ_meas
      hae_conv hmax hδ
  obtain ⟨r₀, hr₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpop_fderiv, _, hpop_at_self⟩ :=
    exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom1
  have hJpd := posDef_JMat hα₀ hβ₀ hτ hmom1
  have hJunit : IsUnit (JMat τ α₀ β₀).det := isUnit_iff_ne_zero.mpr hJpd.det_pos.ne'
  have hV_ne : (-JMat τ α₀ β₀).det ≠ 0 := by
    rw [Matrix.det_neg, Fintype.card_fin]; norm_num
    exact hJpd.det_pos.ne'
  let V : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-JMat τ α₀ β₀).toEuclideanCLE hV_ne
  have hΨ_deriv : HasFDerivAt (llPopScore τ α₀ β₀) (V : _ →L[ℝ] _) θ₀ := by
    rw [Matrix.coe_toEuclideanCLE, ← hpop_at_self]
    exact hpop_fderiv θ₀ (Metric.mem_closedBall_self hr₀.le)
  have hZlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) (multivariateGaussian 0 (KMat τ α₀ β₀)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec hα₀ hβ₀ hτ hmom hindep hX hZlaw
  have hbah := tendsto_bahadur_representation_of_zEstimator
    (r := fun n : ℕ ↦ √(n : ℝ)) (Ψ := llPopScore τ α₀ β₀) (V := V) (θ₀ := θ₀)
    (Ψ_est := fun n ω θ ↦ dpdScoreAvgVec τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
    (θ_hat := θ_hat)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (llPopScore_self hα₀ hβ₀ hτ hmom1) hΨ_deriv hcons hZ
    (fun _ hδ ↦ tendsto_dpdScoreAvgVec_equicontinuity hα₀ hβ₀ hτ hmom1 hindep hX hcons hδ)
    hCLT hε
  refine hbah.congr fun n ↦ ?_
  congr 1; ext ω
  have hsymm : V.symm (√(n : ℝ) • dpdScoreAvgVec τ (θ₀ 0) (θ₀ 1) (fun i : Fin n ↦ X (i : ℕ) ω)) =
      -((JMat τ α₀ β₀)⁻¹.toEuclideanLin
        (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))) := by
    change V.symm (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)) = _
    ext i; simp [V, matrix_inv_neg hJunit]
  have heq_norm : ‖√(n : ℝ) • (θ_hat n ω - θ₀) +
        V.symm (√(n : ℝ) • dpdScoreAvgVec τ (θ₀ 0) (θ₀ 1) (fun i : Fin n ↦ X (i : ℕ) ω))‖ =
      ‖√(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]) -
        (JMat τ α₀ β₀)⁻¹.toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖ :=
    congrArg norm (by rw [hsymm, ← sub_eq_add_neg])
  simp only [Set.mem_ofPred_eq]
  exact eq_iff_iff.mp (congrArg (ε ≤ ·) heq_norm)

/-- **Joint 2D MDPDE Asymptotic Normality (Section 2)**: any a.e.-measurable compact-domain
empirical maximizer `θ_hat n` with `K ∈ 𝓝 !₂[α₀, β₀]` satisfies
`√n • (θ_hat n - !₂[α₀, β₀]) →_d N(0, Σ_τ(α₀, β₀))`. -/
theorem tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {W : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (sigmaMat τ α₀ β₀)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]))
      atTop W (fun _ ↦ P) P' := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : θ₀ ∈ K := mem_of_mem_nhds hKint
  have hae_conv := ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hK hKdom hmem₀
    hindep hX hmax
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_ae_tendsto hθ_meas hae_conv hδ
  have hZ : ∀ δ > 0, Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖√(n : ℝ) •
      dpdScoreAvgVec τ (θ_hat n ω 0) (θ_hat n ω 1) (fun i : Fin n ↦ X (i : ℕ) ω)‖})
      atTop (𝓝 0) := fun _ hδ ↦
    tendsto_sqrt_smul_score_zero_of_interior_maximizer hα₀ hβ₀ hτ hmom1 hKint hX hθ_meas
      hae_conv hmax hδ
  obtain ⟨r₀, hr₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpop_fderiv, _, hpop_at_self⟩ :=
    exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom1
  have hJpd := posDef_JMat hα₀ hβ₀ hτ hmom1
  have hJunit : IsUnit (JMat τ α₀ β₀).det := isUnit_iff_ne_zero.mpr hJpd.det_pos.ne'
  have hV_unit : IsUnit (-JMat τ α₀ β₀).det := by
    rw [Matrix.det_neg, Fintype.card_fin]; norm_num
    exact hJpd.det_pos.ne'
  have hKpsd := (posDef_KMat hα₀ hβ₀ hτ hmom).posSemidef
  have hZlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) (multivariateGaussian 0 (KMat τ α₀ β₀)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec hα₀ hβ₀ hτ hmom hindep hX hZlaw
  have hcov_eq : (-JMat τ α₀ β₀)⁻¹ * KMat τ α₀ β₀ * (-JMat τ α₀ β₀)⁻¹ᵀ = sigmaMat τ α₀ β₀ := by
    rw [matrix_inv_neg hJunit, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, (isSymm_JMat τ α₀ β₀).inv.eq, sigmaMat_def]
  exact tendstoInDistribution_huber_sandwich_multivariateGaussian
    (V := -JMat τ α₀ β₀) (S := KMat τ α₀ β₀) (r := fun n : ℕ ↦ √(n : ℝ))
    (Ψ := llPopScore τ α₀ β₀) (θ₀ := θ₀)
    (Ψ_est := fun n ω θ ↦ dpdScoreAvgVec τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
    (θ_hat := θ_hat) hV_unit hKpsd
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (llPopScore_self hα₀ hβ₀ hτ hmom1)
    (hpop_at_self ▸ hpop_fderiv θ₀ (Metric.mem_closedBall_self hr₀.le))
    hθ_meas hcons hZ
    (fun _ hδ ↦ tendsto_dpdScoreAvgVec_equicontinuity hα₀ hβ₀ hτ hmom1 hindep hX hcons hδ)
    hCLT hZlaw (hcov_eq.symm ▸ hW)

/-- **Asymptotic Normality of the Concrete Joint MDPDE `mdpdeJointOn`** under standard Lean axioms.
-/
theorem tendstoInDistribution_mdpdeJointOn {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (sigmaMat τ α₀ β₀)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω) - !₂[α₀, β₀]))
      atTop W (fun _ ↦ P) P' := by
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  refine tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom hKint
    hindep hX (fun n ↦ (measurable_mdpdeJointOn hτ ⟨_, hmem₀⟩ hK
      (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩)
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeJointOn hτ ⟨_, hmem₀⟩ hK
    (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩) (fun i ↦ hpos i)

/-- Marginal asymptotic normality of the first coordinate `√n * (θ_hat n 0 - α₀)` of any consistent
interior joint MDPDE, with asymptotic variance `(sigmaMat τ α₀ β₀) 0 0`. -/
theorem tendstoInDistribution_mdpdeJoint_coord0 {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (⟨sigmaMat τ α₀ β₀ 0 0,
      ((posDef_sigmaMat hα₀ hβ₀ hτ hmom).posSemidef.diag_nonneg)⟩ : ℝ≥0)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω 0 - α₀))
      atTop W (fun _ ↦ P) P' := by
  have hS := (posDef_sigmaMat hα₀ hβ₀ hτ hmom).posSemidef
  have h2 := tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom
    hKint hindep hX hθ_meas hmax
    (W := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hproj := h2.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hmap := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := 0)).map_eq
  have hnn : (sigmaMat τ α₀ β₀ 0 0).toNNReal =
      (⟨sigmaMat τ α₀ β₀ 0 0, hS.diag_nonneg⟩ : ℝ≥0) := by
    ext; exact Real.coe_toNNReal _ hS.diag_nonneg
  have hzero : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = (0 : ℝ) := rfl
  have heq : (multivariateGaussian 0 (sigmaMat τ α₀ β₀)).map
      ((fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ∘ id) = P'.map W := by
    calc (multivariateGaussian 0 (sigmaMat τ α₀ β₀)).map
          ((fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ∘ id)
        = gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) 0)
            (sigmaMat τ α₀ β₀ 0 0).toNNReal := hmap
      _ = gaussianReal 0 (⟨sigmaMat τ α₀ β₀ 0 0, hS.diag_nonneg⟩ : ℝ≥0) := by
          rw [hzero, hnn]
      _ = P'.map W := hW.map_eq.symm
  simpa [Function.comp_def] using
    tendstoInDistribution_congr_law hproj (by fun_prop) hW.aemeasurable heq

/-- Marginal asymptotic normality of the second coordinate `√n * (θ_hat n 1 - β₀)` of any
consistent interior joint MDPDE, with asymptotic variance `(sigmaMat τ α₀ β₀) 1 1`. -/
theorem tendstoInDistribution_mdpdeJoint_coord1 {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (⟨sigmaMat τ α₀ β₀ 1 1,
      ((posDef_sigmaMat hα₀ hβ₀ hτ hmom).posSemidef.diag_nonneg)⟩ : ℝ≥0)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω 1 - β₀))
      atTop W (fun _ ↦ P) P' := by
  have hS := (posDef_sigmaMat hα₀ hβ₀ hτ hmom).posSemidef
  have h2 := tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom
    hKint hindep hX hθ_meas hmax
    (W := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hproj := h2.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hmap := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := 1)).map_eq
  have hnn : (sigmaMat τ α₀ β₀ 1 1).toNNReal =
      (⟨sigmaMat τ α₀ β₀ 1 1, hS.diag_nonneg⟩ : ℝ≥0) := by
    ext; exact Real.coe_toNNReal _ hS.diag_nonneg
  have hzero : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = (0 : ℝ) := rfl
  have heq : (multivariateGaussian 0 (sigmaMat τ α₀ β₀)).map
      ((fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ id) = P'.map W := by
    calc (multivariateGaussian 0 (sigmaMat τ α₀ β₀)).map
          ((fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ id)
        = gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) 1)
            (sigmaMat τ α₀ β₀ 1 1).toNNReal := hmap
      _ = gaussianReal 0 (⟨sigmaMat τ α₀ β₀ 1 1, hS.diag_nonneg⟩ : ℝ≥0) := by
          rw [hzero, hnn]
      _ = P'.map W := hW.map_eq.symm
  simpa [Function.comp_def] using
    tendstoInDistribution_congr_law hproj (by fun_prop) hW.aemeasurable heq

end Papers.arxiv_2503_14447

end
