module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02123.RegretBound
public import Papers.arxiv_2511_02123.TwoArmBanditModel

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Joint Intended-Domain Instantiation of the `FGTS-VA` Regret Bounds

Instantiates the general log-partition regret bound (Appendix B, Theorem B.1,
`expected_regret_general_le`), the finite-class uniform-prior regret bound (Section 5, Theorem 5.4,
`expected_regret_finite_le`), and the finite `ε`-net linear-bandit regret bound (Section 5,
Remark 5.5, `expected_regret_linear_eps_net_le`) on the concrete non-degenerate two-round `d = 2`
heterogeneous-noise linear contextual bandit `FGTS-VA` probability space constructed in
`TwoArmBanditModel`, from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.twoArm_logPartitionMax_eq_one`: exact identity
  `logPartitionMax = 1` on `twoArmMeasure alpha c` for all parameters `(alpha, c)`.
* `Papers.arxiv_2511_02123.twoArm_expected_regret_general_le`: joint instantiation of
  Theorem B.1 (`expected_regret_general_le`) on the two-round `d = 2` linear contextual bandit
  `FGTS-VA` model with heterogeneous noise scales `σ₀ = 1/2`, `σ₁ = 1`.
* `Papers.arxiv_2511_02123.twoArm_expected_regret_finite_le`: joint instantiation of
  Theorem 5.4 (`expected_regret_finite_le`) on the same two-round `FGTS-VA` model.
* `Papers.arxiv_2511_02123.twoArm_expected_regret_linear_eps_net_le`: joint instantiation of
  Remark 5.5 (`expected_regret_linear_eps_net_le`) on the orthogonal parameter net `{e₀, e₁}`.

## Source correspondence

* `camera_ready.tex`:
  * Appendix B, Theorem B.1: `twoArm_expected_regret_general_le`.
  * Section 5, Theorem 5.4:
    `twoArm_expected_regret_finite_le`.
  * Section 5, Remark 5.5 (lines 375–377): `twoArm_expected_regret_linear_eps_net_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

section TwoArmInstantiation

private lemma twoArmActFiltration_mono (s₁ s₂ : Fin 2) (h : s₁ ≤ s₂) :
    twoArmActFiltration s₁ ≤ twoArmActFiltration s₂ := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact (twoArmActFiltration_le_histFiltration_of_lt hlt).trans
      (twoArmHistFiltration_le_actFiltration s₂)
  · exact le_rfl

private lemma twoArmActSet_nonempty (t : Fin 2) (ω : TwoArmSampleSpace) :
    (twoArmActSet t (twoArmCtx t ω)).Nonempty :=
  ⟨twoArmAct t ω, (twoArmAct_mem_and_isMaxOn t ω).1⟩

private lemma twoArmSigma_nonneg (s : Fin 2) : 0 ≤ twoArmSigma s.1 :=
  (twoArmSigma_pos s.1).le

private lemma twoArmEval_stronglyMeasurable (s : Fin 2) (f : twoArmRewardClass) :
    StronglyMeasurable[twoArmActFiltration s] (fun ω ↦ f.1 (twoArmCtx s ω, twoArmAct s ω)) :=
  (measurable_twoArmEval_act s f).stronglyMeasurable

private lemma twoArmAct_opt (ω : TwoArmSampleSpace) (t : Fin 2) :
    twoArmAct t ω ∈ twoArmActSet t (twoArmCtx t ω) ∧
      IsMaxOn (fun b ↦ (twoArmSample t ω).1 (twoArmCtx t ω, b))
        (twoArmActSet t (twoArmCtx t ω)) (twoArmAct t ω) :=
  twoArmAct_mem_and_isMaxOn t ω

/-- Exact log-partition horizon envelope identity on the two-arm `d = 2` linear contextual bandit
model: since `|twoArmRewardClass| = 2` and `log 2 < 1`, `logPartitionMax` equals `1` identically
for every `(alpha, c)`. -/
theorem twoArm_logPartitionMax_eq_one (alpha c : ℝ) :
    logPartitionMax (twoArmMeasure alpha c) twoArmPrior twoArmFStar alpha c twoArmSigma
      twoArmActSet twoArmCtx twoArmAct twoArmReward = 1 := by
  have : IsProbabilityMeasure (twoArmMeasure alpha c) :=
    isProbabilityMeasure_twoArmMeasure alpha c
  refine le_antisymm ?_ (one_le_logPartitionMax _ _ _ _ _ _ _ _ _ _)
  have hub := logPartitionMax_le_of_uniformOn (P := twoArmMeasure alpha c)
    twoArmRewardClass_isUnitIntervalBounded twoArmFStar alpha c twoArmSigma
    twoArmActSet twoArmCtx twoArmAct twoArmReward twoArmActSet_nonempty
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [twoArmPrior_def]
  rw [card_twoArmRewardClass, Nat.cast_ofNat, max_eq_left hlog2_lt.le] at hub
  exact hub

/-- **Joint Instantiation of Theorem B.1 (`expected_regret_general_le`)**:
all hypotheses of `expected_regret_general_le` are jointly satisfied on the concrete two-round
`d = 2` linear contextual bandit `FGTS-VA` probability space `twoArmMeasure alpha c` with
heterogeneous strictly positive noise scales `σ₀ = 1/2`, `σ₁ = 1`, yielding the Theorem B.1
regret bound with `0 < c`, `0 < dc`, and exact `Z = 1`. -/
theorem twoArm_expected_regret_general_le :
    let alpha : ℝ := 1 / Real.sqrt (2 : ℕ)
    let dc : ℝ := genDecouplingCoeff twoArmRewardClass 1 ((alpha ^ 2)⁻¹) 2
    let c : ℝ := 2 * Real.sqrt (1 / dc)
    0 < alpha ∧ 0 < dc ∧ 0 < c ∧
      logPartitionMax (twoArmMeasure alpha c) twoArmPrior twoArmFStar alpha c twoArmSigma
        twoArmActSet twoArmCtx twoArmAct twoArmReward = 1 ∧
      ∫ ω, banditRegret twoArmActSet twoArmFStar.1 twoArmCtx twoArmAct ω
          ∂(twoArmMeasure alpha c) ≤
        (9 / 4 : ℝ) * Real.sqrt ((alpha ^ 2 * (2 : ℕ) +
          ∑ t ∈ Finset.range 2, (twoArmSigma t) ^ 2) * 1 * dc) + dc := by
  dsimp only
  set alpha : ℝ := 1 / Real.sqrt (2 : ℕ)
  set dc : ℝ := genDecouplingCoeff twoArmRewardClass 1 ((alpha ^ 2)⁻¹) 2
  set c : ℝ := 2 * Real.sqrt (1 / dc)
  have halpha : 0 < alpha := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hdc_pos : 0 < dc :=
    genDecouplingCoeff_twoArmRewardClass_pos (inv_pos.mpr (sq_pos_of_pos halpha))
  have hc_pos : 0 < c := mul_pos two_pos (Real.sqrt_pos.mpr (one_div_pos.mpr hdc_pos))
  have hZ : logPartitionMax (twoArmMeasure alpha c) twoArmPrior twoArmFStar alpha c twoArmSigma
      twoArmActSet twoArmCtx twoArmAct twoArmReward = 1 :=
    twoArm_logPartitionMax_eq_one alpha c
  have : IsProbabilityMeasure (twoArmMeasure alpha c) :=
    isProbabilityMeasure_twoArmMeasure alpha c
  have : IsProbabilityMeasure twoArmPrior := isProbabilityMeasure_twoArmPrior
  have hbound := expected_regret_general_le (P := twoArmMeasure alpha c) (p₀ := twoArmPrior)
    twoArmRewardClass_isUnitIntervalBounded twoArmFStar halpha twoArmSigma_nonneg twoArmActSet
    twoArmCtx twoArmAct twoArmReward twoArmEps twoArmSample twoArmHistFiltration
    twoArmActFiltration twoArmHistFiltration_le_actFiltration twoArmActFiltration_le
    twoArmActFiltration_mono twoArmReward_def measurable_twoArmReward_hist
    twoArmEval_stronglyMeasurable measurable_twoArmEval_hist_prod
    measurable_twoArmMaxActReward_hist_prod twoArmActSet_nonempty
    (isCondSubgaussianNoise_twoArmEps alpha c) (hasCondDistrib_twoArmSample alpha c)
    twoArmAct_opt (by rw [hZ])
  rw [hZ] at hbound
  exact ⟨halpha, hdc_pos, hc_pos, hZ, hbound⟩

/-- **Joint Instantiation of Theorem 5.4 (`expected_regret_finite_le`)**:
all hypotheses of `expected_regret_finite_le` are jointly satisfied on the concrete two-round
`d = 2` linear contextual bandit `FGTS-VA` probability space `twoArmMeasure alpha c` under the
uniform prior `twoArmPrior`, yielding the Theorem 5.4 regret bound with `0 < c` and `0 < dc`. -/
theorem twoArm_expected_regret_finite_le :
    let alpha : ℝ := 1 / Real.sqrt (2 : ℕ)
    let dc : ℝ := genDecouplingCoeff twoArmRewardClass 1 ((alpha ^ 2)⁻¹) 2
    let c : ℝ := 2 * Real.sqrt (Real.log 2 / dc)
    0 < alpha ∧ 0 < dc ∧ 0 < c ∧
      ∫ ω, banditRegret twoArmActSet twoArmFStar.1 twoArmCtx twoArmAct ω
          ∂(twoArmMeasure alpha c) ≤
        3 * Real.sqrt ((1 + ∑ t ∈ Finset.range 2, (twoArmSigma t) ^ 2) * dc * Real.log 2) + dc := by
  dsimp only
  set alpha : ℝ := 1 / Real.sqrt (2 : ℕ)
  set dc : ℝ := genDecouplingCoeff twoArmRewardClass 1 ((alpha ^ 2)⁻¹) 2
  set c : ℝ := 2 * Real.sqrt (Real.log 2 / dc)
  have halpha : 0 < alpha := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hdc_pos : 0 < dc :=
    genDecouplingCoeff_twoArmRewardClass_pos (inv_pos.mpr (sq_pos_of_pos halpha))
  have hc_pos : 0 < c :=
    mul_pos two_pos (Real.sqrt_pos.mpr (div_pos (Real.log_pos (by norm_num)) hdc_pos))
  have : IsProbabilityMeasure (twoArmMeasure alpha c) :=
    isProbabilityMeasure_twoArmMeasure alpha c
  have hbound := expected_regret_finite_le (P := twoArmMeasure alpha c) (p₀ := twoArmPrior)
    twoArmPrior_def twoArmRewardClass_isUnitIntervalBounded twoArmFStar (by omega : 1 ≤ 2) rfl
    twoArmSigma_nonneg twoArmActSet twoArmCtx twoArmAct twoArmReward twoArmEps twoArmSample
    twoArmHistFiltration twoArmActFiltration twoArmHistFiltration_le_actFiltration
    twoArmActFiltration_le twoArmActFiltration_mono twoArmReward_def measurable_twoArmReward_hist
    twoArmEval_stronglyMeasurable measurable_twoArmEval_hist_prod
    measurable_twoArmMaxActReward_hist_prod twoArmActSet_nonempty
    (isCondSubgaussianNoise_twoArmEps alpha c) (hasCondDistrib_twoArmSample alpha c)
    twoArmAct_opt (by rw [card_twoArmRewardClass]; simp [c, dc, alpha])
  rw [card_twoArmRewardClass, Nat.cast_ofNat] at hbound
  exact ⟨halpha, hdc_pos, hc_pos, by simpa [dc, alpha] using hbound⟩

private lemma expected_regret_linear_eps_net_le_of_eq {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hN_sub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 1)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d))
    (hbound : ∀ θ ∈ N, ∀ z : 𝒳 × 𝒜, linRewardFn phi θ z ∈ Set.Icc (0 : ℝ) 1)
    (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {ε_net : ℝ≥0} (hN_card : (N.card : ℝ) ≤ (1 + 2 / (ε_net : ℝ)) ^ d)
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ_eq : ℱ = linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi)
    {p₀ : Measure ℱ} (hp₀ : p₀ = ProbabilityTheory.uniformOn (.univ : Set ℱ))
    (f_star : ℱ) {alpha c : ℝ} {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (halpha_eq : alpha = 1 / Real.sqrt T) (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1),
      @Measurable (Ω × ℱ) ℝ ((H t).prod inferInstance) _
        (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T,
      @Measurable (Ω × ℱ) ℝ ((H t).prod inferInstance) _
        (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt
      (Real.log (ℱ.ncard : ℝ) / genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      3 * Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        (2 * (d : ℝ) * Real.log (1 + (T : ℝ) ^ 2 / (d : ℝ))) *
        ((d : ℝ) * Real.log (1 + 2 / (ε_net : ℝ)))) +
      2 * (d : ℝ) * Real.log (1 + (T : ℝ) ^ 2 / (d : ℝ)) := by
  subst hℱ_eq
  exact expected_regret_linear_eps_net_le N hN_sub phi hbound hphi hN_card hp₀ f_star hT halpha_eq
    hsigma_nonneg actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G
    hf_prod_H hmax_prod_H hact_ne hsub hcond hopt hc_eq

/-- **Joint Instantiation of Remark 5.5 (`expected_regret_linear_eps_net_le`)**:
instantiates the finite `ε`-net linear contextual bandit regret bound on the two-element orthogonal
parameter net `{e₀, e₁} ⊆ Metric.closedBall 0 1` in `ℝ²` (`ε_net = 2`) executed by
`twoArmMeasure`. -/
theorem twoArm_expected_regret_linear_eps_net_le :
    let alpha : ℝ := 1 / Real.sqrt (2 : ℕ)
    let dc : ℝ := genDecouplingCoeff twoArmRewardClass 1 ((alpha ^ 2)⁻¹) 2
    let c : ℝ := 2 * Real.sqrt (Real.log 2 / dc)
    ∫ ω, banditRegret twoArmActSet twoArmFStar.1 twoArmCtx twoArmAct ω
        ∂(twoArmMeasure alpha c) ≤
      3 * Real.sqrt ((1 + ∑ t ∈ Finset.range 2, (twoArmSigma t) ^ 2) *
        (2 * (2 : ℝ) * Real.log (1 + (2 : ℝ) ^ 2 / (2 : ℝ))) *
        ((2 : ℝ) * Real.log (1 + 2 / (2 : ℝ)))) +
      2 * (2 : ℝ) * Real.log (1 + (2 : ℝ) ^ 2 / (2 : ℝ)) := by
  classical
  dsimp only
  set alpha : ℝ := 1 / Real.sqrt (2 : ℕ)
  set dc : ℝ := genDecouplingCoeff twoArmRewardClass 1 ((alpha ^ 2)⁻¹) 2
  set c : ℝ := 2 * Real.sqrt (Real.log 2 / dc)
  let N : Finset (EuclideanSpace ℝ (Fin 2)) := {twoArmTheta0, twoArmTheta1}
  have hN_coe : (N : Set (EuclideanSpace ℝ (Fin 2))) = twoArmThetaSet := by
    ext θ; rw [twoArmThetaSet_def]; simp [N]
  have hclass_eq : twoArmRewardClass =
      linRewardClass (N : Set (EuclideanSpace ℝ (Fin 2))) twoArmPhi := by
    rw [hN_coe, twoArmRewardClass_def]
  have hN_card : (N.card : ℝ) ≤ (1 + 2 / ((2 : ℝ≥0) : ℝ)) ^ 2 := by
    have hcard_le : N.card ≤ 2 := Finset.card_le_two
    have hcast : (N.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
    norm_num; linarith
  have : IsProbabilityMeasure (twoArmMeasure alpha c) :=
    isProbabilityMeasure_twoArmMeasure alpha c
  have hncard : twoArmRewardClass.ncard = 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_twoArmRewardClass]
  have hbound := expected_regret_linear_eps_net_le_of_eq (P := twoArmMeasure alpha c) (d := 2) N
    (hN_coe ▸ twoArmThetaSet_subset_closedBall) twoArmPhi
    (fun θ hθ z ↦ twoArmThetaSet_linRewardFn_mem_Icc θ (hN_coe ▸ Finset.mem_coe.mpr hθ) z)
    norm_twoArmPhi_le_one (ε_net := 2) hN_card hclass_eq (p₀ := twoArmPrior) twoArmPrior_def
    twoArmFStar (by omega : 1 ≤ 2) (alpha := alpha) rfl twoArmSigma_nonneg twoArmActSet twoArmCtx
    twoArmAct twoArmReward twoArmEps twoArmSample twoArmHistFiltration twoArmActFiltration
    twoArmHistFiltration_le_actFiltration twoArmActFiltration_le twoArmActFiltration_mono
    twoArmReward_def measurable_twoArmReward_hist twoArmEval_stronglyMeasurable
    measurable_twoArmEval_hist_prod measurable_twoArmMaxActReward_hist_prod twoArmActSet_nonempty
    (isCondSubgaussianNoise_twoArmEps alpha c) (hasCondDistrib_twoArmSample alpha c)
    twoArmAct_opt (by rw [hncard, Nat.cast_ofNat])
  simpa using hbound

end TwoArmInstantiation

end Papers.arxiv_2511_02123
