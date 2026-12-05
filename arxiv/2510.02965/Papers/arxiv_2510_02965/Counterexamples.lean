module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endrit Dosti, Sergiy A. Vorobyov,
   Themistoklis Charalambous, "Estimating Sequences with Memory for Minimizing Convex Non-smooth
   Composite Functions", arXiv:2510.02965, https://arxiv.org/abs/2510.02965. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02965.Algorithm
public import Papers.arxiv_2510_02965.ElasticNet

/-!
# Counterexamples for Section IV Convergence Claims

This module formalizes the three `Fin 1` counterexamples demonstrating sharp boundary conditions
in Section IV (`\label{conv_analysis_t_1}`, `\label{th3}`, lines 424–485) of Dosti, Vorobyov,
and Charalambous (`arXiv:2510.02965v1`) in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.02965».counterexample_thm3_positive_memory`:
  `Fin 1` counterexample with positive memory weights `β_{1,2} = 1` satisfying the memory budget
  `\eqref{psi_bound_}` where the unguarded memory inequality fails at `k = 2`.
* `Papers.«arxiv-2510.02965».counterexample_sfgm_etaD_lt_one_alpha_gt_one`:
  `Fin 1` counterexample with non-monotone backtracking (`etaD = 1 / 16`) where `L_1 < μ_{\hat{f}}`
  yields `α_1 = 2 > 1` and `λ_2 = -1 / 2 < 0`.
* `Papers.«arxiv-2510.02965».counterexample_thm4_underestimated_L0`:
  `Fin 1` counterexample with `L₀ = 1 < L_{\hat{f}} = 4` showing that replacing `L_{\max}` by
  `L_k` and `L₀` in the published Theorem 4 denominator makes the inequality fail at `k = 1`.

## Source correspondence

* Theorem 3 (`\label{conv_analysis_t_1}`, lines 428–435, 793–797 of `SFGMCompositeObjective.tex`,
  `arXiv:2510.02965v1`): `counterexample_thm3_positive_memory`,
  `counterexample_sfgm_etaD_lt_one_alpha_gt_one`.
* Theorem 4 (`\label{th3}`, `\eqref{FGM_conv_eq_66_}`, lines 461–477):
  `counterexample_thm4_underestimated_L0`.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2510_02965

private lemma acceptsStep_of_hasLipschitzGrad_ce {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_fHat τ L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat fHat gradFHat) (hLL : L_fHat ≤ L)
    (y : EuclideanSpace ℝ (Fin n)) :
    AcceptsStep fHat gHat gradFHat τ L y :=
  (acceptsStep_iff).2 (compositeObjective_le_compositeModel hf hLL _ _)

private lemma compositeGradMap_zero_g_sq_ce {n : ℕ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ L : ℝ} (hL : 0 < L) (y : EuclideanSpace ℝ (Fin n)) :
    compositeGradMap gradFHat (0 : EuclideanSpace ℝ (Fin n) → ℝ) τ L y =
      y - (1 / L) • gradFHat y := by
  have h0 : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ((τ * (0 : EuclideanSpace ℝ (Fin n) → ℝ) z : ℝ) : EReal)) = 0 := by
    ext z
    simp
  rw [compositeGradMap_def, h0, TauCeti.proxGradStep_zero_regularizer,
    Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le)]

private lemma hasFDerivAt_shift_norm_sq {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - c‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (x - c))) x := by
  have hbase := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)
  have hcomp := (hbase.comp x ((hasFDerivAt_id x).sub_const c)).const_mul (2 : ℝ)
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (2 : ℝ) * ((fun x ↦ ‖x‖ ^ 2 / 2) ∘ (fun x ↦ id x - c)) y) =
      fun z ↦ ‖z - c‖ ^ 2 := by
    ext z
    simp [Function.comp_apply]
    ring
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, id_eq]

/-- `Fin 1` counterexample with positive memory weights `β_{1,2} = 1`: all standing smoothness,
strong convexity, convexity, optimality, and memory-budget hypotheses
(`∑ β_{j,k} γ_j ≤ min(γ_k, μ)`) hold, yet the unguarded memory inequality with
`- (1 - λ_2) ψ_2(x*)` is strictly smaller than the actual suboptimality gap `F(x_2) - F(x*) ≥ 0`
at `k = 2`. -/
theorem counterexample_thm3_positive_memory :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let fHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2
    let gradFHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (2 : ℝ) • (x - e₀)
    let gHat : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let τ : ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin 1) := e₀
    let cfg : AlgorithmConfig 1 :=
      { fHat := fHat, gHat := gHat, gradFHat := gradFHat, τ := τ, x₀ := 0, L₀ := 2,
        muFHat := 1, γ₀ := 0, etaU := 2, etaD := 1,
        β := fun j k ↦ if j = 1 ∧ k = 2 then 1 else 0 }
    TauCeti.HasLipschitzGrad 2 cfg.fHat cfg.gradFHat ∧
      StrongConvexOn Set.univ cfg.muFHat cfg.fHat ∧
      ConvexOn ℝ Set.univ cfg.gHat ∧
      IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar ∧
      (∀ k, memoryWeightSum cfg.β (sfgmGamma cfg) k ≤ min (sfgmGamma cfg k) cfg.muFHat) ∧
      estLambda (sfgmAlpha cfg) 2 *
          (compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
            compositeObjective cfg.fHat cfg.gHat cfg.τ xStar +
            cfg.γ₀ / 2 * ‖cfg.x₀ - xStar‖ ^ 2) -
          (1 - estLambda (sfgmAlpha cfg) 2) *
            memoryPsi cfg.β (sfgmGamma cfg) (sfgmV cfg) 2 xStar <
        compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg 2) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set fHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2
  set gradFHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (2 : ℝ) • (x - e₀)
  set cfg : AlgorithmConfig 1 :=
    { fHat := fHat, gHat := 0, gradFHat := gradFHat, τ := 1, x₀ := 0, L₀ := 2,
      muFHat := 1, γ₀ := 0, etaU := 2, etaD := 1,
      β := fun j k ↦ if j = 1 ∧ k = 2 then 1 else 0 }
  have hsmooth : TauCeti.HasLipschitzGrad 2 cfg.fHat cfg.gradFHat := by
    refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · exact hasFDerivAt_shift_norm_sq e₀ x
    · rw [show cfg.gradFHat x - cfg.gradFHat y = (2 : ℝ) • (x - y) by simp [cfg, gradFHat]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hstrong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set u := x - e₀
    set v := y - e₀
    have hshift : (a • x + b • y) - e₀ = a • u + b • v := by
      calc (a • x + b • y) - e₀
          = (a • x + b • y) - (a + b) • e₀ := by rw [hab, one_smul]
        _ = a • (x - e₀) + b • (y - e₀) := by module
    have hxy : x - y = u - v := by dsimp only [u, v]; abel
    have hid : ‖a • u + b • v‖ ^ 2 =
        a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
      rw [norm_add_sq_real (a • u) (b • v), norm_sub_sq_real u v, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow, eq_sub_of_add_eq hab]
      ring
    simp only [cfg, fHat, smul_eq_mul]
    have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    rw [hshift, hid, ← hxy]
    linarith
  have hg_conv : ConvexOn ℝ Set.univ cfg.gHat := convexOn_const 0 convex_univ
  have hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ e₀ := by
    rw [isMinOn_univ_iff]
    intro x
    simp [cfg, fHat, compositeObjective_def]
  have hL₀ : 0 < cfg.L₀ := by norm_num [cfg]
  have hηu : 1 < cfg.etaU := by norm_num [cfg]
  have hηd : 0 < cfg.etaD := by norm_num [cfg]
  have haccL0 : sfgmAcceptedLip cfg 0 = 2 := by
    have h0 := sfgmAcceptedLip_eq_of_acceptsStep_zero (k := 0) hsmooth hL₀ hηu hηd ?_
    · rw [h0, sfgmLip_zero]
      norm_num [cfg]
    · rw [sfgmLip_zero, show cfg.etaD * cfg.L₀ = 2 by norm_num [cfg]]
      exact acceptsStep_of_hasLipschitzGrad_ce hsmooth le_rfl _
  have hα0 : sfgmAlpha cfg 0 = 1 / 2 := by
    rw [sfgmAlpha_eq_stepAlpha, sfgmGamma_zero, sigmaCurv_zero, haccL0, stepAlpha_def]
    simp only [cfg]
    have hs : Real.sqrt ((1 - 0 : ℝ) ^ 2 + 4 * 2 * 0) = 1 := by norm_num
    rw [hs]
    norm_num
  have hγ1 : sfgmGamma cfg 1 = 1 / 2 := by
    rw [sfgmGamma_succ_eq_stepGamma, hα0, sfgmGamma_zero, sigmaCurv_zero, stepGamma_def]
    norm_num [cfg]
  have haccL1 : sfgmAcceptedLip cfg 1 = 2 := by
    have h1 := sfgmAcceptedLip_eq_of_acceptsStep_zero (k := 1) hsmooth hL₀ hηu hηd ?_
    · rw [h1, sfgmLip_succ, haccL0]
      norm_num [cfg]
    · rw [sfgmLip_succ, haccL0]
      change AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ (1 * 2) _
      rw [one_mul]
      exact acceptsStep_of_hasLipschitzGrad_ce hsmooth le_rfl _
  have hσ1 : sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) 1 = 1 := sigmaCurv_one _ _ _
  have hα1 : sfgmAlpha cfg 1 = (1 + Real.sqrt 17) / 8 := by
    rw [sfgmAlpha_eq_stepAlpha, haccL1, hγ1, hσ1, stepAlpha_def]
    have h17 : (1 - 1 / 2 : ℝ) ^ 2 + 4 * 2 * (1 / 2) = 17 / 4 := by norm_num
    rw [h17, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hsqrt17_gt : 4 < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hsqrt17_lt : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hα1_gt : 5 / 8 < sfgmAlpha cfg 1 := by linarith
  have hα1_lt : sfgmAlpha cfg 1 < 3 / 4 := by linarith
  have hγ2_gt : 1 / 2 < sfgmGamma cfg 2 := by
    rw [sfgmGamma_succ_eq_stepGamma, hγ1, hσ1, stepGamma_def]
    simp only [cfg]
    linarith
  have hmem_sum : ∀ k, memoryWeightSum cfg.β (sfgmGamma cfg) k = if k = 2 then 1 / 2 else 0 := by
    intro k
    rw [memoryWeightSum_def]
    split_ifs with hk
    · subst hk
      rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hγ1]
      simp [cfg]
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [cfg, hk]
  have hγ_nn : ∀ k, 0 ≤ sfgmGamma cfg k := by
    intro k
    rw [sfgmGamma_eq_scheduleGamma]
    exact scheduleGamma_nonneg (by norm_num [cfg]) (fun j ↦ sfgmAcceptedLip_pos hL₀ hηu hηd j) k
  have hmem_budget : ∀ k,
      memoryWeightSum cfg.β (sfgmGamma cfg) k ≤ min (sfgmGamma cfg k) cfg.muFHat := by
    intro k
    rw [hmem_sum k]
    split_ifs with hk
    · subst hk
      exact le_min hγ2_gt.le (by norm_num [cfg])
    · exact le_min (hγ_nn k) (by norm_num [cfg])
  have hy0 : sfgmY cfg 0 = 0 := by
    rw [sfgmY_eq_couplingY, sfgmX_zero, sfgmV_zero, sfgmGamma_zero, hγ1, hα0,
      memoryWeightSum_zero, memoryVec_zero, couplingY_def]
    simp [cfg]
  have hr0 : reducedCompositeGrad cfg.gradFHat cfg.gHat cfg.τ (sfgmAcceptedLip cfg 0)
      (sfgmY cfg 0) = (-2 : ℝ) • e₀ := by
    rw [reducedCompositeGrad_def, haccL0, hy0]
    change (2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) -
      compositeGradMap cfg.gradFHat (0 : EuclideanSpace ℝ (Fin 1) → ℝ) 1 2 0) = (-2 : ℝ) • e₀
    rw [compositeGradMap_zero_g_sq_ce (by norm_num)]
    simp only [cfg, gradFHat, zero_sub, sub_neg_eq_add, smul_neg, smul_smul]
    norm_num
  have hv1 : sfgmV cfg 1 = (2 : ℝ) • e₀ := by
    rw [sfgmV_succ_eq_stepCenter, hα0, sfgmGamma_zero, hγ1, hy0, sfgmV_zero,
      show reducedCompositeGrad cfg.gradFHat cfg.gHat cfg.τ (sfgmAcceptedLip cfg 0) 0 =
        (-2 : ℝ) • e₀ by simpa [hy0] using hr0,
      memoryVec_zero, stepCenter_def]
    simp only [cfg]
    module
  have hψ2 : memoryPsi cfg.β (sfgmGamma cfg) (sfgmV cfg) 2 e₀ = 1 / 4 := by
    rw [memoryPsi_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hγ1, hv1]
    have hnorm : ‖e₀ - (2 : ℝ) • e₀‖ ^ 2 = 1 := by
      rw [show e₀ - (2 : ℝ) • e₀ = -e₀ by module, norm_neg]
      simp [e₀]
    rw [hnorm]
    simp [cfg]
    norm_num
  have hlam2_lt : estLambda (sfgmAlpha cfg) 2 < 3 / 16 := by
    rw [estLambda_succ, estLambda_succ, estLambda_zero, hα0]
    linarith
  have hlam2_pos : 0 < estLambda (sfgmAlpha cfg) 2 := by
    rw [estLambda_succ, estLambda_succ, estLambda_zero, hα0]
    linarith
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hinit_gap : compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
      compositeObjective cfg.fHat cfg.gHat cfg.τ e₀ + cfg.γ₀ / 2 * ‖cfg.x₀ - e₀‖ ^ 2 = 1 := by
    simp [cfg, fHat, compositeObjective_def, he0_norm]
  have hF2_nonneg : 0 ≤ compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg 2) -
      compositeObjective cfg.fHat cfg.gHat cfg.τ e₀ :=
    sub_nonneg.2 (isMinOn_univ_iff.1 hmin _)
  have hgap_neg : estLambda (sfgmAlpha cfg) 2 *
      (compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
        compositeObjective cfg.fHat cfg.gHat cfg.τ e₀ + cfg.γ₀ / 2 * ‖cfg.x₀ - e₀‖ ^ 2) -
      (1 - estLambda (sfgmAlpha cfg) 2) *
        memoryPsi cfg.β (sfgmGamma cfg) (sfgmV cfg) 2 e₀ < 0 := by
    rw [hinit_gap, hψ2]
    linarith
  exact ⟨hsmooth, hstrong, hg_conv, hmin, hmem_budget, hgap_neg.trans_le hF2_nonneg⟩

private lemma compositeGradMap_half_norm_sq_l1 {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin 1)) :
    compositeGradMap (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (fun z ↦ |z 0|) τ L y =
      EuclideanSpace.single 0 (Real.softThreshold (τ / L) (y 0 - 1 / L * y 0)) := by
  have hl1 : (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0|) = l1Regularizer 1 := by
    ext z
    rw [l1Regularizer_eq_sum_abs, Fin.sum_univ_one]
  ext j
  fin_cases j
  rw [hl1, compositeGradMap_eq_proxMap _ (convexOn_l1Regularizer 1) hτ hL y,
    proxMap_l1Regularizer_apply 1 (div_pos hτ hL)]
  simp

/-- `Fin 1` counterexample for non-monotone backtracking (`etaD < 1`): when `etaD = 1 / 16`
allows the accepted Lipschitz estimate `sfgmAcceptedLip cfg 1 = 1 / 4 < muFHat = 1`, step `1`
produces `sfgmAlpha cfg 1 = 2 > 1` and `estLambda (sfgmAlpha cfg) 2 = -1 / 2 < 0`, causing
`estLambda (sfgmAlpha cfg) 2 * (F(x₀) - F(x*) + γ₀ / 2 ‖x₀ - x*‖²) < F(x₂) - F(x*)`. -/
theorem counterexample_sfgm_etaD_lt_one_alpha_gt_one :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let fHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let gradFHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let gHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
    let τ : ℝ := 7 / 5
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let cfg : AlgorithmConfig 1 :=
      { fHat := fHat, gHat := gHat, gradFHat := gradFHat, τ := τ, x₀ := e₀, L₀ := 64,
        muFHat := 1, γ₀ := 1, etaU := 2, etaD := 1 / 16, β := 0 }
    TauCeti.HasLipschitzGrad 1 cfg.fHat cfg.gradFHat ∧
      StrongConvexOn Set.univ cfg.muFHat cfg.fHat ∧
      ConvexOn ℝ Set.univ cfg.gHat ∧
      IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar ∧
      0 < cfg.L₀ ∧
      cfg.γ₀ ∈ Set.Icc 0 cfg.muFHat ∧
      1 < cfg.etaU ∧
      cfg.etaD ∈ Set.Ioo 0 1 ∧
      sfgmY cfg 1 = 0 ∧
      sfgmAcceptedLip cfg 1 = 1 / 4 ∧
      sfgmAlpha cfg 1 = 2 ∧
      estLambda (sfgmAlpha cfg) 2 = -1 / 2 ∧
      estLambda (sfgmAlpha cfg) 2 *
          (compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
            compositeObjective cfg.fHat cfg.gHat cfg.τ xStar +
            cfg.γ₀ / 2 * ‖cfg.x₀ - xStar‖ ^ 2) <
        compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg 2) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set cfg : AlgorithmConfig 1 :=
    { fHat := fun x ↦ ‖x‖ ^ 2 / 2, gHat := fun x ↦ |x 0|, gradFHat := id,
      τ := 7 / 5, x₀ := e₀, L₀ := 64, muFHat := 1, γ₀ := 1,
      etaU := 2, etaD := 1 / 16, β := 0 }
  have hsmooth : TauCeti.HasLipschitzGrad 1 cfg.fHat cfg.gradFHat :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  have hstrong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat := by
    have hq := strongConvexOn_canonicalPhi (n := 1) 0 (fun _ ↦ 1) 0 0 0
    have heq : canonicalPhi (n := 1) 0 (fun _ ↦ 1) 0 0 0 = cfg.fHat := by
      ext x
      simp [cfg]
      ring
    have hc : (1 : ℝ) - memoryWeightSum 0 (fun _ ↦ 1) 0 = cfg.muFHat := by simp [cfg]
    rwa [heq, hc] at hq
  have hg_conv : ConvexOn ℝ Set.univ cfg.gHat := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [cfg, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro x
    change ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 / 2 + (7 / 5 : ℝ) * |0| ≤
      ‖x‖ ^ 2 / 2 + (7 / 5 : ℝ) * |x 0|
    rw [norm_zero, abs_zero]
    have hnn : 0 ≤ ‖x‖ ^ 2 / 2 + (7 / 5 : ℝ) * |x 0| := by positivity
    linarith
  have hL₀ : 0 < cfg.L₀ := by norm_num [cfg]
  have hηu : 1 < cfg.etaU := by norm_num [cfg]
  have hηd : 0 < cfg.etaD := by norm_num [cfg]
  have he0_0 : e₀ 0 = 1 := by simp [e₀]
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have htrialY0 : sfgmTrialY cfg (sfgmX cfg 0) (sfgmV cfg 0) (sfgmGamma cfg 0) (sfgmLip cfg 0)
      (memoryWeightSum cfg.β (sfgmGamma cfg) 0) (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) 0) 0 =
      e₀ := by
    rw [sfgmTrialY_def, sfgmX_zero, sfgmV_zero, sfgmGamma_zero, sfgmLip_zero,
      memoryWeightSum_zero, memoryVec_zero, trialLip_zero]
    have hα_t : stepAlpha (cfg.etaD * cfg.L₀) cfg.γ₀ (cfg.muFHat + 0) = 1 / 2 := by
      rw [stepAlpha_def]
      simp only [cfg]
      have hs : Real.sqrt ((1 + 0 - 1 : ℝ) ^ 2 + 4 * (1 / 16 * 64) * 1) = 4 := by
        rw [show (1 + 0 - 1 : ℝ) ^ 2 + 4 * (1 / 16 * 64) * 1 = 4 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [hs]
      norm_num
    have hγ_t : stepGamma (1 / 2 : ℝ) cfg.γ₀ (cfg.muFHat + 0) = 1 := by
      rw [stepGamma_def]
      norm_num [cfg]
    dsimp +zetaHave
    rw [hα_t, hγ_t, couplingY_def]
    simp only [cfg, add_zero, mul_zero]
    module
  have haccL0 : sfgmAcceptedLip cfg 0 = 4 := by
    have hacc0 : sfgmAcceptedLip cfg 0 = cfg.etaD * sfgmLip cfg 0 := by
      refine sfgmAcceptedLip_eq_of_acceptsStep_zero hsmooth hL₀ hηu hηd ?_
      rw [htrialY0, sfgmLip_zero]
      exact acceptsStep_of_hasLipschitzGrad_ce hsmooth (by norm_num [cfg]) e₀
    rw [hacc0, sfgmLip_zero]
    norm_num [cfg]
  have hα0 : sfgmAlpha cfg 0 = 1 / 2 := by
    rw [sfgmAlpha_eq_stepAlpha, sfgmGamma_zero, sigmaCurv_zero, haccL0, stepAlpha_def]
    simp only [cfg]
    have hs : Real.sqrt ((1 - 1 : ℝ) ^ 2 + 4 * 4 * 1) = 4 := by
      rw [show (1 - 1 : ℝ) ^ 2 + 4 * 4 * 1 = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs]
    norm_num
  have hγ1 : sfgmGamma cfg 1 = 1 := by
    rw [sfgmGamma_succ_eq_stepGamma, hα0, sfgmGamma_zero, sigmaCurv_zero, stepGamma_def]
    norm_num [cfg]
  have hy0 : sfgmY cfg 0 = e₀ := by
    rw [sfgmY_eq_couplingY, sfgmX_zero, sfgmV_zero, sfgmGamma_zero, hγ1, hα0,
      memoryWeightSum_zero, memoryVec_zero, couplingY_def]
    simp only [cfg, add_zero, mul_zero]
    module
  have hx1 : sfgmX cfg 1 = (2 / 5 : ℝ) • e₀ := by
    rw [sfgmX_succ_eq_compositeGradMap, haccL0, hy0]
    change compositeGradMap id (fun z ↦ |z 0|) (7 / 5) 4 e₀ = (2 / 5 : ℝ) • e₀
    rw [compositeGradMap_half_norm_sq_l1 (by norm_num) (by norm_num), he0_0]
    have hsoft : Real.softThreshold ((7 / 5 : ℝ) / 4) (1 - 1 / 4 * 1) = 2 / 5 := by
      rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    rw [hsoft]
    ext j
    fin_cases j
    simp [e₀]
  have hr0 : reducedCompositeGrad cfg.gradFHat cfg.gHat cfg.τ (sfgmAcceptedLip cfg 0)
      (sfgmY cfg 0) = (12 / 5 : ℝ) • e₀ := by
    rw [reducedCompositeGrad_def, haccL0, hy0]
    have hx1' : compositeGradMap cfg.gradFHat cfg.gHat cfg.τ 4 e₀ = (2 / 5 : ℝ) • e₀ := by
      have hxs := sfgmX_succ_eq_compositeGradMap cfg 0
      rw [haccL0, hy0] at hxs
      exact hxs.symm.trans hx1
    rw [hx1']
    module
  have hv1 : sfgmV cfg 1 = (-1 / 5 : ℝ) • e₀ := by
    rw [sfgmV_succ_eq_stepCenter, hα0, sfgmGamma_zero, hγ1, hy0, sfgmV_zero,
      show reducedCompositeGrad cfg.gradFHat cfg.gHat cfg.τ (sfgmAcceptedLip cfg 0) e₀ =
        (12 / 5 : ℝ) • e₀ by simpa [hy0] using hr0,
      memoryVec_zero, stepCenter_def]
    simp only [cfg]
    module
  have htrialY1_0 : sfgmTrialY cfg (sfgmX cfg 1) (sfgmV cfg 1) (sfgmGamma cfg 1) (sfgmLip cfg 1)
      (memoryWeightSum cfg.β (sfgmGamma cfg) 1) (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) 1) 0 =
      0 := by
    rw [sfgmTrialY_def, sfgmLip_succ, haccL0, hγ1, hx1, hv1, memoryWeightSum_one, memoryVec_one,
      trialLip_zero]
    have hα_t : stepAlpha (cfg.etaD * 4) 1 (cfg.muFHat + 0) = 2 := by
      rw [stepAlpha_def]
      simp only [cfg]
      have hs : Real.sqrt ((1 + 0 - 1 : ℝ) ^ 2 + 4 * (1 / 16 * 4) * 1) = 1 := by norm_num
      rw [hs]
      norm_num
    have hγ_t : stepGamma 2 1 (cfg.muFHat + 0) = 1 := by
      rw [stepGamma_def]
      norm_num [cfg]
    simp only [hα_t, hγ_t, couplingY_def]
    simp only [add_zero, mul_zero]
    module
  have hT_trial : compositeGradMap cfg.gradFHat cfg.gHat cfg.τ (1 / 4 : ℝ) 0 = 0 := by
    change compositeGradMap id (fun z ↦ |z 0|) (7 / 5) (1 / 4) 0 = 0
    rw [compositeGradMap_half_norm_sq_l1 (by norm_num) (by norm_num)]
    have hsoft : Real.softThreshold ((7 / 5 : ℝ) / (1 / 4))
        ((0 : EuclideanSpace ℝ (Fin 1)) 0 - 1 / (1 / 4) * ((0 : EuclideanSpace ℝ (Fin 1)) 0)) =
        0 := by
      rw [Real.softThreshold_of_abs_le]
      simp
    rw [hsoft]
    simp
  have haccL1 : sfgmAcceptedLip cfg 1 = 1 / 4 := by
    have hacc1 : sfgmAcceptedLip cfg 1 = cfg.etaD * sfgmLip cfg 1 := by
      refine sfgmAcceptedLip_eq_of_acceptsStep_zero hsmooth hL₀ hηu hηd ?_
      rw [htrialY1_0, sfgmLip_succ, haccL0, show cfg.etaD * 4 = 1 / 4 by norm_num [cfg],
        acceptsStep_iff, hT_trial]
      simp [cfg, compositeObjective_def]
    rw [hacc1, sfgmLip_succ, haccL0]
    norm_num [cfg]
  have hα1 : sfgmAlpha cfg 1 = 2 := by
    rw [sfgmAlpha_eq_stepAlpha, haccL1, hγ1, sigmaCurv_one, stepAlpha_def]
    simp only [cfg]
    have hs : Real.sqrt ((1 - 1 : ℝ) ^ 2 + 4 * (1 / 4) * 1) = 1 := by norm_num
    rw [hs]
    norm_num
  have hγ2 : sfgmGamma cfg 2 = 1 := by
    rw [sfgmGamma_succ_eq_stepGamma, hα1, hγ1, sigmaCurv_one, stepGamma_def]
    norm_num [cfg]
  have hy1 : sfgmY cfg 1 = 0 := by
    rw [sfgmY_eq_couplingY, hα1, hγ1, hγ2, hx1, hv1, memoryWeightSum_one, memoryVec_one,
      couplingY_def]
    simp only [add_zero, mul_zero]
    module
  have hlam2 : estLambda (sfgmAlpha cfg) 2 = -1 / 2 := by
    rw [estLambda_succ, estLambda_succ, estLambda_zero, hα0, hα1]
    norm_num
  have hx2 : sfgmX cfg 2 = 0 := by
    rw [sfgmX_succ_eq_compositeGradMap, haccL1, hy1, hT_trial]
  have hinit_pos : 0 < compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
      compositeObjective cfg.fHat cfg.gHat cfg.τ 0 + cfg.γ₀ / 2 * ‖cfg.x₀ - 0‖ ^ 2 := by
    simp [cfg, compositeObjective_def, he0_norm, he0_0]
    norm_num
  refine ⟨hsmooth, hstrong, hg_conv, hmin, hL₀, by norm_num [cfg], hηu, by norm_num [cfg],
    hy1, haccL1, hα1, hlam2, ?_⟩
  rw [hlam2, hx2]
  simp only [sub_self]
  linarith

/-- `Fin 1` counterexample showing that when `L₀ < L_fHat` (`L₀ = 1`, `L_fHat = 4`) and
`etaU = 8`, `etaD = 1`, the published rate formula using `(L₀ + γ₀)` and `sfgmLip cfg 1` in place
of `sfgmMaxLip` fails at iteration `k = 1`. -/
theorem counterexample_thm4_underestimated_L0 :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let fHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * ‖x‖ ^ 2
    let gradFHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (4 : ℝ) • x
    let gHat : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let τ : ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let cfg : AlgorithmConfig 1 :=
      { fHat := fHat, gHat := gHat, gradFHat := gradFHat, τ := τ, x₀ := e₀, L₀ := 1,
        muFHat := 1, γ₀ := 0, etaU := 8, etaD := 1, β := 0 }
    TauCeti.HasLipschitzGrad 4 cfg.fHat cfg.gradFHat ∧
      StrongConvexOn Set.univ cfg.muFHat cfg.fHat ∧
      ConvexOn ℝ Set.univ cfg.gHat ∧
      IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar ∧
      0 < cfg.L₀ ∧
      cfg.γ₀ ∈ Set.Icc 0 cfg.muFHat ∧
      1 < cfg.etaU ∧
      cfg.etaD = 1 ∧
      cfg.β = 0 ∧
      sfgmLip cfg 1 = 8 ∧
      sfgmAcceptedLip cfg 1 = 8 ∧
      cfg.muFHat * (cfg.L₀ + cfg.γ₀) * ‖cfg.x₀ - xStar‖ ^ 2 /
          (sfgmLip cfg 1 *
            (Real.exp ((1 + 1 : ℝ) / 2 *
                Real.sqrt (sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) 1 / sfgmLip cfg 1)) -
              Real.exp (-((1 + 1 : ℝ) / 2 *
                Real.sqrt (sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) 1 / sfgmLip cfg 1)))) ^ 2) <
        compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg 1) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set fHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * ‖x‖ ^ 2
  set gradFHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (4 : ℝ) • x
  set cfg : AlgorithmConfig 1 :=
    { fHat := fHat, gHat := 0, gradFHat := gradFHat, τ := 1, x₀ := e₀, L₀ := 1,
      muFHat := 1, γ₀ := 0, etaU := 8, etaD := 1, β := 0 }
  have hsmooth : TauCeti.HasLipschitzGrad 4 cfg.fHat cfg.gradFHat := by
    refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hbase := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
      have hsc := hbase.const_mul (4 : ℝ)
      have hfn : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (4 : ℝ) * (‖z‖ ^ 2 / 2)) = cfg.fHat := by
        ext z
        simp only [cfg, fHat]
        ring
      rw [hfn] at hsc
      refine hsc.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, id_eq]
      rw [show cfg.gradFHat x = (4 : ℝ) • x from rfl, real_inner_smul_left, mul_comm]
    · rw [show cfg.gradFHat x - cfg.gradFHat y = (4 : ℝ) • (x - y) by simp [cfg, gradFHat]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hstrong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real (a • x) (b • y), norm_sub_sq_real x y, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow, eq_sub_of_add_eq hab]
      ring
    simp only [cfg, fHat, smul_eq_mul]
    have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    rw [hid]
    linarith
  have hg_conv : ConvexOn ℝ Set.univ cfg.gHat := convexOn_const 0 convex_univ
  have hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro x
    simp [cfg, fHat, compositeObjective_def]
  have hL₀ : 0 < cfg.L₀ := by norm_num [cfg]
  have hηu : 1 < cfg.etaU := by norm_num [cfg]
  have hηd : 0 < cfg.etaD := by norm_num [cfg]
  have htrial0_y0 : sfgmTrialY cfg (sfgmX cfg 0) (sfgmV cfg 0) (sfgmGamma cfg 0) (sfgmLip cfg 0)
      (memoryWeightSum cfg.β (sfgmGamma cfg) 0) (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) 0) 0 =
      e₀ := by
    rw [sfgmTrialY_def, sfgmX_zero, sfgmV_zero, sfgmGamma_zero, sfgmLip_zero,
      memoryWeightSum_zero, memoryVec_zero, trialLip_zero]
    have hα_t : stepAlpha (cfg.etaD * cfg.L₀) cfg.γ₀ (cfg.muFHat + 0) = 1 := by
      rw [stepAlpha_def]
      simp only [cfg]
      have hs : Real.sqrt ((1 + 0 - 0 : ℝ) ^ 2 + 4 * (1 * 1) * 0) = 1 := by norm_num
      rw [hs]
      norm_num
    have hγ_t : stepGamma 1 cfg.γ₀ (cfg.muFHat + 0) = 1 := by
      rw [stepGamma_def]
      norm_num [cfg]
    dsimp +zetaHave
    rw [hα_t, hγ_t, couplingY_def]
    simp only [cfg, add_zero, mul_zero]
    module
  have haccL0 : sfgmAcceptedLip cfg 0 = 8 := by
    classical
    have hex := exists_acceptsStep_trialLip (gHat := cfg.gHat) (τ := cfg.τ)
      hsmooth hηu hηd (sfgmLip_pos hL₀ hηu hηd 0)
      (sfgmTrialY cfg (sfgmX cfg 0) (sfgmV cfg 0) (sfgmGamma cfg 0) (sfgmLip cfg 0)
        (memoryWeightSum cfg.β (sfgmGamma cfg) 0)
        (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) 0))
    have hidx : sfgmBacktrackIdx cfg (sfgmX cfg 0) (sfgmV cfg 0) (sfgmGamma cfg 0) (sfgmLip cfg 0)
        (memoryWeightSum cfg.β (sfgmGamma cfg) 0)
        (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) 0) =
        @Nat.find _ (Classical.decPred _) hex := by
      rw [sfgmBacktrackIdx_def]
      exact dite_eq_left hex
    have hnot0 : ¬ AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ
        (trialLip cfg.etaU cfg.etaD (sfgmLip cfg 0) 0)
        (sfgmTrialY cfg (sfgmX cfg 0) (sfgmV cfg 0) (sfgmGamma cfg 0) (sfgmLip cfg 0)
          (memoryWeightSum cfg.β (sfgmGamma cfg) 0)
          (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) 0) 0) := by
      intro hacc
      rw [htrial0_y0, trialLip_zero, sfgmLip_zero,
        show cfg.etaD * cfg.L₀ = 1 by norm_num [cfg], acceptsStep_iff] at hacc
      have hT : compositeGradMap cfg.gradFHat cfg.gHat cfg.τ 1 e₀ = (-3 : ℝ) • e₀ := by
        change compositeGradMap cfg.gradFHat (0 : EuclideanSpace ℝ (Fin 1) → ℝ) 1 1 e₀ = _
        rw [compositeGradMap_zero_g_sq_ce zero_lt_one]
        simp only [one_div, inv_one, one_smul]
        simp only [cfg, gradFHat]
        module
      rw [hT] at hacc
      have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
      have hsub : (-3 : ℝ) • e₀ - e₀ = (-4 : ℝ) • e₀ := by module
      have hin : ⟪(4 : ℝ) • e₀, (-3 : ℝ) • e₀ - e₀⟫ = -16 := by
        rw [hsub, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          he0_norm]
        norm_num
      have hn3 : ‖(-3 : ℝ) • e₀‖ = 3 := by
        rw [norm_smul, he0_norm, Real.norm_eq_abs]
        norm_num
      have hn4 : ‖(-3 : ℝ) • e₀ - e₀‖ = 4 := by
        rw [hsub, norm_smul, he0_norm, Real.norm_eq_abs]
        norm_num
      rw [compositeObjective_def, compositeModel_def] at hacc
      simp only [cfg, fHat, gradFHat, Pi.zero_apply, mul_zero, add_zero] at hacc
      rw [hn3, he0_norm, hin, hn4] at hacc
      norm_num at hacc
    have hacc1 : AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ
        (trialLip cfg.etaU cfg.etaD (sfgmLip cfg 0) 1)
        (sfgmTrialY cfg (sfgmX cfg 0) (sfgmV cfg 0) (sfgmGamma cfg 0) (sfgmLip cfg 0)
          (memoryWeightSum cfg.β (sfgmGamma cfg) 0)
          (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) 0) 1) := by
      have hL8 : trialLip cfg.etaU cfg.etaD (sfgmLip cfg 0) 1 = 8 := by
        rw [trialLip_def, sfgmLip_zero]
        norm_num [cfg]
      rw [hL8]
      exact acceptsStep_of_hasLipschitzGrad_ce hsmooth (by norm_num) _
    have hfind1 : @Nat.find _ (Classical.decPred _) hex = 1 := by
      refine (Nat.find_eq_iff hex).2 ⟨hacc1, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      exact hnot0
    rw [sfgmAcceptedLip_def, hidx, hfind1, trialLip_def, sfgmLip_zero]
    norm_num [cfg]
  have hLip1 : sfgmLip cfg 1 = 8 := by rw [sfgmLip_succ, haccL0]
  have haccL1 : sfgmAcceptedLip cfg 1 = 8 := by
    have h1 := sfgmAcceptedLip_eq_of_acceptsStep_zero (k := 1) hsmooth hL₀ hηu hηd ?_
    · rw [h1, hLip1]
      norm_num [cfg]
    · rw [hLip1, show cfg.etaD * 8 = 8 by norm_num [cfg]]
      exact acceptsStep_of_hasLipschitzGrad_ce hsmooth (by norm_num) _
  have hα0 : sfgmAlpha cfg 0 = 1 / 8 := by
    rw [sfgmAlpha_eq_stepAlpha, sfgmGamma_zero, sigmaCurv_zero, haccL0, stepAlpha_def]
    simp only [cfg]
    have hs : Real.sqrt ((1 - 0 : ℝ) ^ 2 + 4 * 8 * 0) = 1 := by norm_num
    rw [hs]
    norm_num
  have hγ1 : sfgmGamma cfg 1 = 1 / 8 := by
    rw [sfgmGamma_succ_eq_stepGamma, hα0, sfgmGamma_zero, sigmaCurv_zero, stepGamma_def]
    norm_num [cfg]
  have hy0 : sfgmY cfg 0 = e₀ := by
    rw [sfgmY_eq_couplingY, sfgmX_zero, sfgmV_zero, sfgmGamma_zero, hγ1, hα0,
      memoryWeightSum_zero, memoryVec_zero, couplingY_def]
    simp only [cfg, add_zero, mul_zero]
    module
  have hx1 : sfgmX cfg 1 = (1 / 2 : ℝ) • e₀ := by
    rw [sfgmX_succ_eq_compositeGradMap, haccL0, hy0]
    change compositeGradMap cfg.gradFHat (0 : EuclideanSpace ℝ (Fin 1) → ℝ) 1 8 e₀ = _
    rw [compositeGradMap_zero_g_sq_ce (by norm_num)]
    simp only [cfg, gradFHat]
    module
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hF1 : compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg 1) -
      compositeObjective cfg.fHat cfg.gHat cfg.τ 0 = 1 / 2 := by
    rw [hx1]
    simp only [cfg, fHat, compositeObjective_def, Pi.zero_apply, mul_zero, add_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he0_norm, norm_zero]
    norm_num
  have hσ1 : sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) 1 = 1 := sigmaCurv_one _ _ _
  have hden_ge : 4 ≤ 8 * (Real.exp ((1 + 1 : ℝ) / 2 * Real.sqrt (1 / 8)) -
      Real.exp (-((1 + 1 : ℝ) / 2 * Real.sqrt (1 / 8)))) ^ 2 := by
    have hu_nn : 0 ≤ (1 + 1 : ℝ) / 2 * Real.sqrt (1 / 8) := by positivity
    have h4 := four_mul_sq_le_exp_sub_exp_neg_sq hu_nn
    have h4_eq : 4 * ((1 + 1 : ℝ) / 2 * Real.sqrt (1 / 8)) ^ 2 = 1 / 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  refine ⟨hsmooth, hstrong, hg_conv, hmin, hL₀, by norm_num [cfg], hηu, rfl, rfl,
    hLip1, haccL1, ?_⟩
  rw [hLip1, hσ1, hF1]
  rw [sub_zero, he0_norm, one_pow, add_zero, one_mul, one_mul]
  have hden_pos : 0 < 8 * (Real.exp ((1 + 1 : ℝ) / 2 * Real.sqrt (1 / 8)) -
      Real.exp (-((1 + 1 : ℝ) / 2 * Real.sqrt (1 / 8)))) ^ 2 := by linarith
  rw [div_lt_iff₀ hden_pos]
  linarith

end Papers.arxiv_2510_02965

end
