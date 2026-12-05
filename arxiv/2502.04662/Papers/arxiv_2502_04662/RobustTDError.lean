module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04662.RobustMeanEstimation

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Operator Mixing Time, Adversarial Perturbation Bound, and One-Step TD Error Recursion
Operator mixing, dynamic thresholding, online Huber-TD law, and MSE recursion
(`Main.tex`, `arXiv:2502.04662v1`).
## Source correspondence
- `\label{def:mix}` (`370–375`), `\label{eqn:threshold}`/`\label{eqn:bnd_barb}`/
  `\label{eqn:bnd_hatb}`/`\label{eqn:hatb_final}` (`358–363`, `782–805`, `853–857`),
  `\label{lemm:robest_main}`/`\label{lemm:rob_est}`/`\label{eqn:hatb_finalbnd}` (`417–423`,
  `720–819`), `\label{lemma:recursion}`/`\label{eqn:Bt}` (`822–880`).
## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2502_04662
open scoped BigOperators Matrix InnerProductSpace Topology NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

private lemma int_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (B : ℝ) (hbd : ∀ ω, |f ω| ≤ B) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable B <| .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbd ω)
private lemma hle1 {ε : ℝ} (h : ε < 1 / 2) : ε ≤ 1 := by linarith
private lemma hC0 : 0 ≤ rumemUniversalConst := by rw [rumemUniversalConst_def]; norm_num

/-! ### 1. Operator Mixing Time Bounds -/
section OperatorMixingBounds
variable {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}
/-- Geometric operator-norm bound on `condExpectedTDMatrix - steadyTDMatrix`. -/
theorem norm_condExpectedTDMatrix_sub_steadyTDMatrix_le {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (m : ℕ) (s₀ s₁ : S) :
    ‖condExpectedTDMatrix P ϕ γ (m + 1) s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤
      4 * mixingDist P π m := by
  rw [condExpectedTDMatrix_succ, steadyTDMatrix_def, ← sum_sub_distrib]
  have h4 : 2 * ∑ u : S, |(P ^ m) s₁ u - π u| = 4 * tvDistVec (fun u ↦ (P ^ m) s₁ u) π := by
    simp_rw [tvDistVec_apply]; ring
  refine (norm_sum_le _ _).trans <| (sum_le_sum fun u _ ↦ ?_).trans <|
    (mul_sum _ _ _).symm.le.trans <| h4.trans_le <|
      mul_le_mul_of_nonneg_left (tvDistVec_pow_le_mixingDist P π m s₁) (by norm_num)
  rw [← sum_sub_distrib]; refine (norm_sum_le _ _).trans <| (sum_le_sum (g := fun v ↦
    2 * |(P ^ m) s₁ u - π u| * P u v) fun v _ ↦ ?_).trans_eq
      (by rw [← mul_sum, hP.row_sum, mul_one])
  calc ‖((P ^ m) s₁ u * P u v) • tdMatrix ϕ γ u v - (π u * P u v) • tdMatrix ϕ γ u v‖
      = ‖(((P ^ m) s₁ u - π u) * P u v) • tdMatrix ϕ γ u v‖ :=
        congrArg norm ((sub_smul _ _ (tdMatrix ϕ γ u v)).symm.trans
          (congrArg (· • tdMatrix ϕ γ u v) (sub_mul ((P ^ m) s₁ u) (π u) (P u v)).symm))
    _ = |(P ^ m) s₁ u - π u| * P u v * ‖tdMatrix ϕ γ u v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg u v)]
    _ ≤ |(P ^ m) s₁ u - π u| * P u v * 2 :=
        mul_le_mul_of_nonneg_left (norm_tdMatrix_le_two hϕ hγ0 hγ1 u v)
          (mul_nonneg (abs_nonneg _) (hP.nonneg u v))
    _ = 2 * |(P ^ m) s₁ u - π u| * P u v := by ring
private lemma opMix_wit {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπp : IsProbDist π) (hπs : IsStationaryMeasure P π) (hmix : ∃ t : ℕ, 1 ≤ t ∧
      mixingDist P π t ≤ 1 / 4) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 < η) : 1 ≤ Nat.ceil (Real.logb 2 (4 / η)) *
      markovMixingTime P π + 1 ∧ ∀ k ≥ Nat.ceil (Real.logb 2 (4 / η)) * markovMixingTime P π + 1,
      ∀ s₀ s₁ : S, ‖condExpectedTDMatrix P ϕ γ k s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤ η := by
  refine ⟨Nat.le_add_left 1 _, fun k hk s₀ s₁ ↦ ?_⟩; rw [show k = (k - 1) + 1 by omega]
  set ℓ := Nat.ceil (Real.logb 2 (4 / η)); have hpow : (1 / 2 : ℝ) ^ ℓ ≤ η / 4 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_ceil (Real.logb 2 (4 / η)))
    rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast] at h1
    rw [one_div, inv_pow, ← inv_div 4 η]; gcongr
  exact ((norm_condExpectedTDMatrix_sub_steadyTDMatrix_le hP hϕ hγ0 hγ1 (k - 1) s₀ s₁).trans <|
    mul_le_mul_of_nonneg_left (mixingDist_antitone hP hπs (by omega)) (by norm_num)).trans <|
    (mul_le_mul_of_nonneg_left (mixingDist_mul_markovMixingTime_le hP hπp hπs hmix ℓ)
      (by norm_num)).trans <| (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq (by ring)
/-- Attainment and positivity of `operatorMixingTime`. -/
theorem operatorMixingTime_spec {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) (hmix : ∃ t : ℕ, 1 ≤ t ∧
      mixingDist P π t ≤ 1 / 4) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 < η) : 1 ≤ operatorMixingTime P π ϕ γ η ∧
      ∀ k ≥ operatorMixingTime P π ϕ γ η, ∀ s₀ s₁ : S,
        ‖condExpectedTDMatrix P ϕ γ k s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤ η := by
  rw [operatorMixingTime_def]; exact Nat.sInf_mem (⟨_, opMix_wit hP hπ_prob hπ_stat hmix hϕ hγ0 hγ1
    hη⟩ : {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ s₀ s₁ : S,
      ‖condExpectedTDMatrix P ϕ γ k s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤ η}.Nonempty)
/-- Logarithmic upper bound on `operatorMixingTime`. -/
theorem operatorMixingTime_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) (hmix : ∃ t : ℕ, 1 ≤ t ∧
      mixingDist P π t ≤ 1 / 4) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 < η) : operatorMixingTime P π ϕ γ η ≤
      Nat.ceil (Real.logb 2 (4 / η)) * markovMixingTime P π + 1 := by
  rw [operatorMixingTime_def]; exact Nat.sInf_le (opMix_wit hP hπ_prob hπ_stat hmix hϕ hγ0 hγ1 hη)
/-- Specialization of `operatorMixingTime_spec` under `IsErgodicMarkovChain P`. -/
theorem operatorMixingTime_spec_of_isErgodicMarkovChain {P : Matrix S S ℝ} (hP :
    IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ :
      IsNormalizedFeature ϕ) {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 < η) : 1 ≤
      operatorMixingTime P π ϕ γ η ∧ ∀ k ≥ operatorMixingTime P π ϕ γ η, ∀ s₀ s₁ : S,
        ‖condExpectedTDMatrix P ϕ γ k s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤ η :=
  operatorMixingTime_spec hP hπ_prob hπ_stat (exists_mixingDist_le_of_isErgodicMarkovChain hP hMC
    hπ_prob hπ_stat (by norm_num)) hϕ hγ0 hγ1 hη
/-- Specialization of `operatorMixingTime_le` under `IsErgodicMarkovChain P`. -/
theorem operatorMixingTime_le_of_isErgodicMarkovChain {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat :
      IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 < η) : operatorMixingTime P π ϕ γ η ≤
      Nat.ceil (Real.logb 2 (4 / η)) * markovMixingTime P π + 1 :=
  operatorMixingTime_le hP hπ_prob hπ_stat (exists_mixingDist_le_of_isErgodicMarkovChain hP hMC
    hπ_prob hπ_stat (by norm_num)) hϕ hγ0 hγ1 hη
end OperatorMixingBounds

/-! ### 2. Noise Scale, Threshold Bounds, and Iterate Integrability -/
section DeterministicBounds
variable {S : Type*} {K : ℕ}
lemma one_le_noiseScale (rBar ρ : ℝ) : 1 ≤ noiseScale rBar ρ := noiseScale_def .. ▸ le_max_left ..
lemma noiseScale_nonneg (rBar ρ : ℝ) : 0 ≤ noiseScale rBar ρ :=
  zero_le_one.trans (one_le_noiseScale ..)
lemma rBar_le_noiseScale (rBar ρ : ℝ) : rBar ≤ noiseScale rBar ρ :=
  noiseScale_def .. ▸ (le_max_left rBar ρ).trans (le_max_right 1 _)
lemma ρ_le_noiseScale (rBar ρ : ℝ) : ρ ≤ noiseScale rBar ρ :=
  noiseScale_def .. ▸ (le_max_right rBar ρ).trans (le_max_right 1 _)
lemma noiseScale_le_instanceScale (θStar θ₀ : EuclideanSpace ℝ (Fin K)) (rBar ρ : ℝ) :
    noiseScale rBar ρ ≤ instanceScale θStar θ₀ rBar ρ :=
  instanceScale_def .. ▸ (le_max_right _ _).trans (le_max_right _ _)
lemma norm_θStar_le_instanceScale (θStar θ₀ : EuclideanSpace ℝ (Fin K)) (rBar ρ : ℝ) :
    ‖θStar‖ ≤ instanceScale θStar θ₀ rBar ρ := instanceScale_def .. ▸ le_max_left _ _
lemma norm_θ₀_le_instanceScale (θStar θ₀ : EuclideanSpace ℝ (Fin K)) (rBar ρ : ℝ) :
    ‖θ₀‖ ≤ instanceScale θStar θ₀ rBar ρ :=
  instanceScale_def .. ▸ (le_max_left _ _).trans (le_max_right _ _)
lemma instanceScale_nonneg (θStar θ₀ : EuclideanSpace ℝ (Fin K)) (rBar ρ : ℝ) :
    0 ≤ instanceScale θStar θ₀ rBar ρ :=
  (noiseScale_nonneg ..).trans (noiseScale_le_instanceScale ..)
/-- Norm bound $\|\bar{b}\|_2 \le \sigma_1$ on the steady-state reward vector. -/
theorem norm_steadyTDRewardVec_le_noiseScale [Fintype S] {π : S → ℝ} (hπ_prob : IsProbDist π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ) {R : S → ℝ} {rBar : ℝ}
    (hR : ∀ s, |R s| ≤ rBar) (ρ : ℝ) : ‖steadyTDRewardVec π ϕ R‖ ≤ noiseScale rBar ρ :=
  (norm_steadyTDRewardVec_le hπ_prob hϕ hR).trans (rBar_le_noiseScale rBar ρ)
/-- Nonnegativity of the dynamic thresholding radius $G_t \ge 0$ for $K, T \ge 1$. -/
theorem robustTDThreshold_nonneg {C σ₁ ε : ℝ} {K τMix T t : ℕ} (hC : 0 ≤ C) (hσ₁ : 0 ≤ σ₁)
    (hK : 1 ≤ K) (hT : 1 ≤ T) : 0 ≤ robustTDThreshold C K τMix T t σ₁ ε := by
  have hlog : 0 ≤ Real.log (12 * (K : ℝ) * T ^ 3) := Real.log_nonneg
    ((by norm_num : (1 : ℝ) ≤ 12 * 1 * 1 ^ 3).trans (by gcongr <;> exact_mod_cast ‹_›))
  rw [robustTDThreshold_def]; positivity
/-- Post-burn-in upper bound $G_t \le 2 C \sqrt{K} \sigma_1$. -/
theorem robustTDThreshold_le_two_mul {C σ₁ ε : ℝ} {K τMix T t : ℕ} (hC : 0 ≤ C) (hσ₁ : 0 ≤ σ₁)
    (hK : 1 ≤ K) (hT : 2 ≤ T) (hτMix : 1 ≤ τMix) (hε1 : ε ≤ 1) (ht : (τMix : ℝ) * (2 * Real.log
      (12 * (K : ℝ) * (T : ℝ) ^ 3)) ^ 2 ≤ (t : ℝ)) : robustTDThreshold C K τMix T t σ₁ ε ≤
      2 * C * Real.sqrt (K : ℝ) * σ₁ := by
  rw [robustTDThreshold_def]; set L := 2 * Real.log (12 * (K : ℝ) * T ^ 3)
  have hL : 0 < L := mul_pos two_pos <| Real.log_pos <|
    (by norm_num : (1 : ℝ) < 12 * 1 * 2 ^ 3).trans_le (by gcongr <;> exact_mod_cast ‹_›)
  have hq : L * Real.sqrt ((τMix : ℝ) / t) ≤ 1 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
    rw [one_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, mul_comm (L ^ 2)]
    exact (div_le_one (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hτMix) (sq_pos_of_pos hL))
      ht)).mpr ht
  exact (mul_le_mul_of_nonneg_left (by linarith [hq, Real.sqrt_le_one.mpr hε1] :
    Real.sqrt ε + L * Real.sqrt ((τMix : ℝ) / t) ≤ 2) (by positivity)).trans_eq (by ring)
/-- Deterministic pathwise error bound $\|\hat{b}_t - \bar{b}\|_2 \le G_t + 2 \sigma_1$. -/
theorem norm_robustRewardVec_sub_steady_le [Fintype S] {π : S → ℝ} {ϕ : S → EuclideanSpace ℝ
    (Fin K)} {R : S → ℝ} {C σ₁ ε : ℝ} {τMix T t : ℕ} {s : ℕ → S} {rTilde : ℕ → ℝ} (hnonneg :
      0 ≤ robustTDThreshold C K τMix T t σ₁ ε + σ₁) (hb : ‖steadyTDRewardVec π ϕ R‖ ≤ σ₁) :
    ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde t - steadyTDRewardVec π ϕ R‖ ≤
      robustTDThreshold C K τMix T t σ₁ ε + 2 * σ₁ :=
  (norm_sub_le _ _).trans ((add_le_add (norm_robustRewardVec_le hnonneg) hb).trans_eq (by ring))
/-- Deterministic pathwise error bound $\|\hat{b}_t - \bar{b}\|_2 \le 2(C + 1)\sqrt{K}\sigma_1$. -/
theorem norm_robustRewardVec_sub_steady_le_two_mul [Fintype S] {π : S → ℝ} {ϕ : S → EuclideanSpace
    ℝ (Fin K)} {R : S → ℝ} {C σ₁ ε : ℝ} {τMix T t : ℕ} {s : ℕ → S} {rTilde : ℕ → ℝ} (hnonneg :
      0 ≤ robustTDThreshold C K τMix T t σ₁ ε + σ₁) (hThr : robustTDThreshold C K τMix T t σ₁ ε ≤
      2 * C * Real.sqrt (K : ℝ) * σ₁) (hK : 1 ≤ K) (hσ₁ : 0 ≤ σ₁) (hb :
      ‖steadyTDRewardVec π ϕ R‖ ≤ σ₁) : ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde t -
      steadyTDRewardVec π ϕ R‖ ≤ 2 * (C + 1) * Real.sqrt (K : ℝ) * σ₁ := by
  nlinarith only [norm_robustRewardVec_sub_steady_le (s := s) (rTilde := rTilde) (t := t)
    hnonneg hb, hThr, Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hK)),
    hσ₁]
/-- Deterministic norm bound $\|\hat{b}_t\|_2 \le (2 C \sqrt{K} + 1)\sigma$. -/
theorem norm_robustRewardVec_le_instanceScale {ϕ : S → EuclideanSpace ℝ (Fin K)} {C σ₁ ε rBar ρ :
    ℝ} {τMix T t : ℕ} {θStar θ₀ : EuclideanSpace ℝ (Fin K)} {s : ℕ → S} {rTilde : ℕ → ℝ}
    (hnonneg : 0 ≤ robustTDThreshold C K τMix T t σ₁ ε + σ₁) (hThr : robustTDThreshold C K τMix T t
      σ₁ ε ≤ 2 * C * Real.sqrt (K : ℝ) * σ₁) (hC : 0 ≤ C) (hσ₁ : σ₁ ≤ instanceScale θStar θ₀ rBar
      ρ) : ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde t‖ ≤ (2 * C * Real.sqrt (K : ℝ) + 1) *
      instanceScale θStar θ₀ rBar ρ :=
  (norm_robustRewardVec_le hnonneg).trans ((by linarith only [hThr] :
    robustTDThreshold C K τMix T t σ₁ ε + σ₁ ≤ (2 * C * Real.sqrt (K : ℝ) + 1) * σ₁).trans
    (mul_le_mul_of_nonneg_left hσ₁ (by positivity)))
private lemma m_raw_aux [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] {Ω : Type*}
    [MeasurableSpace Ω] (ϕ : S → EuclideanSpace ℝ (Fin K)) (τM T : ℕ) (ε : ℝ) {s : ℕ → Ω → S}
    {rT : ℕ → Ω → ℝ} {t : ℕ} (hs : ∀ k ≤ t, Measurable (s k)) (hr : ∀ k ≤ t, Measurable (rT k)) :
    Measurable (fun ω ↦ rawRobustRewardVec ϕ τM T ε (fun k ↦ s k ω) (fun k ↦ rT k ω) t) := by
  rw [show (fun ω ↦ rawRobustRewardVec ϕ τM T ε (fun k ↦ s k ω) (fun k ↦ rT k ω) t) = fun ω ↦
    WithLp.toLp 2 fun i : Fin K ↦ rumem τM (t + 1) ε (1 / ((K : ℝ) * T ^ 2)) fun j : Fin (t + 1)
      ↦ ϕ (s j.val ω) i * rT j.val ω by ext ω i; exact rawRobustRewardVec_coord ..]
  exact (PiLp.continuous_toLp 2 _).measurable.comp <| measurable_pi_iff.mpr fun i ↦
    (measurable_rumem _ _ _ _).comp <| measurable_pi_iff.mpr fun j : Fin (t + 1) ↦
      ((Measurable.of_discrete (f := (ϕ · i))).comp (hs _ (by omega))).mul (hr _ (by omega))
/-- Measurability of `rawRobustRewardVec` wrt measurable `(s, rTilde)`. -/
theorem measurable_rawRobustRewardVec [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Ω : Type*} [MeasurableSpace Ω] (ϕ : S → EuclideanSpace ℝ (Fin K)) (τMix T : ℕ) (ε : ℝ)
    {s : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ} (hs : ∀ k, Measurable (s k)) (hrTilde : ∀ k, Measurable
      (rTilde k)) (t : ℕ) : Measurable (fun ω ↦ rawRobustRewardVec ϕ τMix T ε (fun k ↦ s k ω)
        (fun k ↦ rTilde k ω) t) := m_raw_aux ϕ τMix T ε (fun k _ ↦ hs k) (fun k _ ↦ hrTilde k)
/-- Measurability of `robustRewardVec` wrt measurable `(s, rTilde)`. -/
theorem measurable_robustRewardVec [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Ω : Type*} [MeasurableSpace Ω] (ϕ : S → EuclideanSpace ℝ (Fin K)) (C : ℝ) (τMix T : ℕ)
    (σ₁ ε : ℝ) {s : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ} (hs : ∀ k, Measurable (s k)) (hrTilde : ∀ k,
      Measurable (rTilde k)) (t : ℕ) : Measurable (fun ω ↦ robustRewardVec ϕ C τMix T σ₁ ε
        (fun k ↦ s k ω) (fun k ↦ rTilde k ω) t) :=
  have hraw := measurable_rawRobustRewardVec ϕ τMix T ε hs hrTilde t
  by simpa only [robustRewardVec_def] using
    Measurable.ite (measurableSet_lt measurable_const hraw.norm) measurable_const hraw
private lemma m_iter_filt [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] {Ω : Type*}
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ k, m k ≤ m (k + 1)) (ϕ : S → EuclideanSpace ℝ (Fin K))
    (γ α C : ℝ) (τM T TBar : ℕ) (σ₁ ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) {s : ℕ → Ω → S}
    {rT : ℕ → Ω → ℝ} (hs : ∀ k, Measurable[m k] (s k)) (hr : ∀ k, Measurable[m (k + 1)] (rT k))
    (t : ℕ) : Measurable[m t] (fun ω ↦ robustTDIter ϕ γ α C τM T TBar σ₁ ε θ₀ (fun n ↦ s n ω)
      (fun n ↦ rT n ω) t) := by
  have hm_le := monotone_nat_of_le_succ hm
  induction t with | zero => simp [measurable_const] | succ k ih =>
  by_cases hk : k + 1 ≤ TBar
  · simpa only [robustTDIter_eq_init_of_le (ht := hk)] using measurable_const
  · let := m (k + 1); have hθk := ih.mono (hm k) le_rfl
    have hraw := m_raw_aux ϕ τM T ε (t := k) (fun j hj ↦ (hs j).mono (hm_le (by omega)) le_rfl)
      (fun j hj ↦ (hr j).mono (hm_le (by omega)) le_rfl)
    simp_rw [robustTDIter_succ_of_ge (ht := (by omega : TBar ≤ k)), robustTDDirection_def,
      tdMatrix_apply, robustRewardVec_def]
    have hi := (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin K))).measurable
    have hϕm := Measurable.of_discrete (f := ϕ)
    have hϕ0 := hϕm.comp ((hs k).mono (hm k) le_rfl)
    exact hθk.add ((((measurable_const.mul (hi.comp ((hϕm.comp (hs (k + 1))).prodMk hθk))).sub
      (hi.comp (hϕ0.prodMk hθk))).smul hϕ0 |>.add (Measurable.ite
      (measurableSet_lt measurable_const hraw.norm) measurable_const hraw)).const_smul α)
/-- Measurability of `robustTDIter` at every step `t`. -/
theorem measurable_robustTDIter [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Ω : Type*} [MeasurableSpace Ω] (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ α C : ℝ)
    (τMix T TBar : ℕ) (σ₁ ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) {s : ℕ → Ω → S} {rTilde : ℕ →
      Ω → ℝ} (hs : ∀ k, Measurable (s k)) (hrTilde : ∀ k, Measurable (rTilde k)) (t : ℕ) :
    Measurable (fun ω ↦ robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ (fun k ↦ s k ω) (fun k ↦
      rTilde k ω) t) := m_iter_filt (fun _ ↦ le_rfl) ϕ γ α C τMix T TBar σ₁ ε θ₀ hs hrTilde t
private lemma norm_rob_le_max (ϕ : S → EuclideanSpace ℝ (Fin K)) (C : ℝ) (τM T : ℕ) (σ₁ ε : ℝ)
    (s : ℕ → S) (rT : ℕ → ℝ) (t : ℕ) : ‖robustRewardVec ϕ C τM T σ₁ ε s rT t‖ ≤
      max 0 (robustTDThreshold C K τM T t σ₁ ε + σ₁) := by
  rw [robustRewardVec_def]; split_ifs <;> [simp; exact (not_lt.mp ‹_›).trans (le_max_right 0 _)]
/-- Uniform deterministic norm bound on `robustTDIter` across all trajectories `(s, rTilde)`. -/
theorem exists_norm_robustTDIter_le [Finite S] (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ α C : ℝ)
    (τMix T TBar : ℕ) (σ₁ ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (s : ℕ → S) (rTilde : ℕ → ℝ), ‖robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde t‖ ≤
        B := by
  cases nonempty_fintype S; let Mϕ : ℝ := ∑ x : S, ‖ϕ x‖
  have hϕ x : ‖ϕ x‖ ≤ Mϕ := single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ x)
  have hA u v θ : ‖tdMatrix ϕ γ u v θ‖ ≤ (|γ| + 1) * Mϕ ^ 2 * ‖θ‖ := by
    rw [tdMatrix_apply, norm_smul, Real.norm_eq_abs]
    have hc x := (abs_real_inner_le_norm (ϕ x) θ).trans
      (mul_le_mul_of_nonneg_right (hϕ x) (norm_nonneg θ))
    have h1 : |γ * ⟪ϕ v, θ⟫_ℝ - ⟪ϕ u, θ⟫_ℝ| ≤ (|γ| + 1) * Mϕ * ‖θ‖ :=
      (abs_sub (γ * ⟪ϕ v, θ⟫_ℝ) _).trans ((add_le_add ((abs_mul γ ⟪ϕ v, θ⟫_ℝ).symm ▸
        mul_le_mul_of_nonneg_left (hc v) (abs_nonneg _)) (hc u)).trans_eq (by ring))
    exact (mul_le_mul h1 (hϕ u) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  induction t with | zero => exact ⟨‖θ₀‖, norm_nonneg θ₀, fun _ _ ↦ by simp⟩ | succ t ih =>
  obtain ⟨B, _, hB⟩ := ih; refine ⟨max ‖θ₀‖ (B + |α| * ((|γ| + 1) * Mϕ ^ 2 * B + max 0
    (robustTDThreshold C K τMix T t σ₁ ε + σ₁))), (norm_nonneg θ₀).trans (le_max_left _ _),
    fun s rTilde ↦ ?_⟩
  by_cases ht : t + 1 ≤ TBar
  · rw [robustTDIter_eq_init_of_le (ht := ht)]; exact le_max_left _ _
  · rw [robustTDIter_succ_of_ge (ht := by omega), robustTDDirection_def]; refine
      ((norm_add_le _ _).trans ?_).trans (le_max_right _ _); rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (hB s rTilde) (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans <|
      add_le_add ((hA _ _ _).trans <| mul_le_mul_of_nonneg_left (hB s rTilde) (by positivity))
        (norm_rob_le_max ..)) (abs_nonneg α))
private lemma int_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → EuclideanSpace ℝ (Fin K)} (hf : Measurable f) (c : EuclideanSpace ℝ (Fin K)) (B : ℝ)
    (hbd : ∀ ω, ‖f ω‖ ≤ B) : Integrable (fun ω ↦ ‖f ω - c‖ ^ 2) μ := int_abs_le
  ((hf.sub_const c).norm.pow_const 2) ((B + ‖c‖) ^ 2) fun ω ↦ (abs_of_nonneg
    (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add_left (hbd ω) _)) 2)
/-- Bochner integrability of `tdErrorSq (θ_t ω) θStar` on any finite measure space. -/
theorem integrable_tdErrorSq_robustTDIter [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ α C : ℝ) (τMix T TBar : ℕ)
    (σ₁ ε : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {s : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ}
    (hs : ∀ k, Measurable (s k)) (hrTilde : ∀ k, Measurable (rTilde k)) (t : ℕ) : Integrable
      (fun ω ↦ tdErrorSq (robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ (fun k ↦ s k ω)
        (fun k ↦ rTilde k ω) t) θStar) μ := by
  obtain ⟨B, _, hB⟩ := exists_norm_robustTDIter_le ϕ γ α C τMix T TBar σ₁ ε θ₀ t
  simp_rw [tdErrorSq_def]; exact int_norm_sub_sq
    (measurable_robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ hs hrTilde t) θStar B fun _ ↦ hB _ _
/-- Bochner integrability of `‖robustRewardVec ... t ω - bBar‖ ^ 2` on any finite measure space. -/
theorem integrable_norm_robustRewardVec_sub_sq [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ϕ : S → EuclideanSpace ℝ (Fin K)) (C : ℝ) (τMix T : ℕ) (σ₁ ε : ℝ)
    (bBar : EuclideanSpace ℝ (Fin K)) {s : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ} (hs : ∀ k, Measurable
      (s k)) (hrTilde : ∀ k, Measurable (rTilde k)) (t : ℕ) : Integrable (fun ω ↦ ‖robustRewardVec
      ϕ C τMix T σ₁ ε (fun k ↦ s k ω) (fun k ↦ rTilde k ω) t - bBar‖ ^ 2) μ := int_norm_sub_sq
  (measurable_robustRewardVec ϕ C τMix T σ₁ ε hs hrTilde t) bBar _ fun _ ↦ norm_rob_le_max ..
end DeterministicBounds

/-! ### 3. Canonical Online Huber-Contaminated Trajectory Law and Perturbation Bound -/
section OnlineHuberTrajectory
/-- Canonical trajectory space `(ℕ → S) × (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℝ)`. -/
abbrev OnlineHuberTDPath (S : Type*) : Type _ := (ℕ → S) × (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℝ)
/-- State trajectory coordinate $s_k(\omega)$. -/
def trajState {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) : S := ω.1 k
/-- Clean reward trajectory coordinate $r_k(\omega)$. -/
def trajCleanReward {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) : ℝ := ω.2.1 k
/-- Bernoulli corruption indicator coordinate $W_k(\omega)$. -/
def trajCoin {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) : Bool := ω.2.2.1 k
/-- Adversarial reward trajectory coordinate $r^{\mathrm{adv}}_k(\omega)$. -/
def trajAdvReward {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) : ℝ := ω.2.2.2 k
/-- Observed Huber-contaminated reward $\tilde{r}_k(\omega)$. -/
def trajObsReward {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) : ℝ :=
  if ω.2.2.1 k then ω.2.2.2 k else ω.2.1 k
@[simp] lemma trajState_apply {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) :
    trajState ω k = ω.1 k := by rfl
@[simp] lemma trajCleanReward_apply {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) :
    trajCleanReward ω k = ω.2.1 k := by rfl
@[simp] lemma trajCoin_apply {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) :
    trajCoin ω k = ω.2.2.1 k := by rfl
@[simp] lemma trajAdvReward_apply {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) :
    trajAdvReward ω k = ω.2.2.2 k := by rfl
lemma trajObsReward_apply {S : Type*} (ω : OnlineHuberTDPath S) (k : ℕ) :
    trajObsReward ω k = if trajCoin ω k then trajAdvReward ω k else trajCleanReward ω k := by rfl
section
variable {S : Type*} [MeasurableSpace S]
private lemma m_trajS (k : ℕ) : Measurable (trajState (S := S) · k) :=
  (measurable_pi_apply k).comp measurable_fst
private lemma m_trajC (k : ℕ) : Measurable (trajCleanReward (S := S) · k) :=
  (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
private lemma m_trajW (k : ℕ) : Measurable (trajCoin (S := S) · k) :=
  (measurable_pi_apply k).comp ((measurable_fst.comp measurable_snd).comp measurable_snd)
private lemma m_trajA (k : ℕ) : Measurable (trajAdvReward (S := S) · k) :=
  (measurable_pi_apply k).comp ((measurable_snd.comp measurable_snd).comp measurable_snd)
end
private lemma m_fin {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {f : ℕ → Ω → α}
    (hf : ∀ k, Measurable (f k)) (N : ℕ) : Measurable (fun ω (k : Fin N) ↦ f k.val ω) :=
  measurable_pi_iff.mpr fun k ↦ hf k.val
private lemma m_preSC {S : Type*} [MeasurableSpace S] (N : ℕ) : Measurable (fun ω :
    OnlineHuberTDPath S ↦ (fun k : Fin N ↦ trajState ω k.val, fun k : Fin N ↦ trajCleanReward ω
      k.val)) := (m_fin m_trajS N).prodMk (m_fin m_trajC N)
private def seqEquiv (ι : Type*) : (ι → ℝ × Bool × ℝ) ≃ᵐ (ι → ℝ) × (ι → Bool) × (ι → ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Bool × ℝ) ι).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ ι))
section CanonicalLaw
private noncomputable def stepObsProb {S : Type*} (D Q : S → Measure ℝ) (hD : ∀ x,
    IsProbabilityMeasure (D x)) (hQ : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x : S) : ProbabilityMeasure (ℝ × Bool × ℝ) :=
  ⟨(D x).prod ((corruptionCoinMeasure ε).prod (Q x)), by
    have := hD x; have := hQ x; have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
    infer_instance⟩
/-- Conditional kernel generating per-step clean rewards, coins, and adversarial rewards. -/
noncomputable def fullObsKernel {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Kernel (ℕ → S) ((ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℝ)) where
  toFun traj := (Measure.infinitePi fun k : ℕ ↦ (stepObsProb D Q hD_prob hQ_prob hε0 hε1
    (traj k) : Measure (ℝ × Bool × ℝ))).map (seqEquiv ℕ)
  measurable' := (Measure.measurable_map _ (seqEquiv ℕ).measurable).comp
    (TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval fun k ↦
      (Measurable.of_discrete (f := stepObsProb D Q hD_prob hQ_prob hε0 hε1)).comp
        (measurable_pi_apply k)))
/-- `fullObsKernel` is a Markov kernel. -/
instance instIsMarkovKernel_fullObsKernel {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsMarkovKernel (fullObsKernel hD_prob hQ_prob hε0 hε1) :=
  ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff (seqEquiv ℕ).measurable.aemeasurable).mpr
    inferInstance⟩
/-- Canonical joint probability measure on `OnlineHuberTDPath S`. -/
noncomputable def onlineHuberTDLaw {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ_prob : IsProbDist π) {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Measure (OnlineHuberTDPath S) := (markovChainLaw hπ_prob.toPMF.toMeasure (markovKernel hP)) ⊗ₘ
  fullObsKernel hD_prob hQ_prob hε0 hε1
/-- `onlineHuberTDLaw` is a probability measure. -/
instance isProbabilityMeasure_onlineHuberTDLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {D Q : S → Measure ℝ} (hD_prob : ∀ x,
      IsProbabilityMeasure (D x)) (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) : IsProbabilityMeasure (onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1) :=
  by rw [onlineHuberTDLaw]; infer_instance
private lemma m_preObs (N : ℕ) : Measurable (fun (obs : (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℝ))
    (j : Fin N) ↦ (obs.1 j.val, obs.2.1 j.val, obs.2.2 j.val)) := by fun_prop
private lemma map_fullObsKernel_pre {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {D Q : S → Measure ℝ} (hD : ∀ x, IsProbabilityMeasure (D x))
    (hQ : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (traj : ℕ → S)
    (N : ℕ) : (fullObsKernel hD hQ hε0 hε1 traj).map (fun obs (j : Fin N) ↦ (obs.1 j.val,
      obs.2.1 j.val, obs.2.2 j.val)) = Measure.pi fun j : Fin N ↦
      (D (traj j.val)).prod ((corruptionCoinMeasure ε).prod (Q (traj j.val))) := by
  dsimp only [fullObsKernel, Kernel.coe_mk]
  rw [Measure.map_map (m_preObs N) (seqEquiv ℕ).measurable]
  exact TauCeti.MeasureTheory.map_prefixProj_infinitePi
    (fun k ↦ stepObsProb D Q hD hQ hε0 hε1 (traj k)) N
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
/-- Finite-horizon joint law of `((s_{<N}, rClean_{<N}), W_{<N})` under `onlineHuberTDLaw`. -/
theorem onlineHuberTDLaw_map_prefix_joint {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {D Q : S → Measure ℝ} (hD_prob : ∀ x,
      IsProbabilityMeasure (D x)) (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (N : ℕ) : (onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1).map (fun ω ↦
      ((fun k : Fin N ↦ trajState ω k.val, fun k : Fin N ↦ trajCleanReward ω k.val), fun k : Fin N
      ↦ trajCoin ω k.val)) = (markovPrefixLaw hP hπ_prob N ⊗ₘ cleanProductKernel D N).prod
      (Measure.pi fun _ : Fin N ↦ corruptionCoinMeasure ε) := by
  have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
  have := isProbabilityMeasure_markovPrefixLaw hP hπ_prob N
  have := isMarkovKernel_cleanProductKernel hD_prob N
  let μW := Measure.pi fun _ : Fin N ↦ corruptionCoinMeasure ε
  let s_pre (t : ℕ → S) (k : Fin N) := t k.val
  have hm_pre : Measurable s_pre := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  let ψ (o : (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℝ)) :=
    (fun k : Fin N ↦ o.1 k.val, fun k : Fin N ↦ o.2.1 k.val)
  have hK t : (fullObsKernel hD_prob hQ_prob hε0 hε1 t).map ψ =
      (cleanProductKernel D N (s_pre t)).prod μW := by
    let eF := seqEquiv (Fin N)
    let pr (z : (Fin N → ℝ) × (Fin N → Bool) × (Fin N → ℝ)) := (z.1, z.2.1)
    have := fun k : Fin N ↦ hD_prob (t k.val); have := fun k : Fin N ↦ hQ_prob (t k.val)
    have hmp : MeasurePreserving eF _ ((Measure.pi fun k : Fin N ↦ D (t k.val)).prod (μW.prod
        (Measure.pi fun k : Fin N ↦ Q (t k.val)))) := ((MeasurePreserving.id _).prod
      (measurePreserving_arrowProdEquivProdArrow Bool ℝ (Fin N) _ _)).comp
      (measurePreserving_arrowProdEquivProdArrow ℝ (Bool × ℝ) (Fin N) _ _)
    rw [show ψ = pr ∘ (eF ∘ fun o (j : Fin N) ↦ (o.1 j.val, o.2.1 j.val, o.2.2 j.val)) from rfl,
      ← Measure.map_map (by fun_prop) (eF.measurable.comp (m_preObs N)), ← Measure.map_map
      eF.measurable (m_preObs N), map_fullObsKernel_pre hD_prob hQ_prob hε0 hε1 t N, hmp.map_eq]
    exact (Measure.prod_eq fun A B hA hB ↦ by rw [Measure.map_apply (by fun_prop) (hA.prod hB),
      show pr ⁻¹' (A ×ˢ B) = A ×ˢ (B ×ˢ Set.univ) by ext z; simp [pr], Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one, cleanProductKernel_apply]).symm
  let Φ (ω : OnlineHuberTDPath S) := ((fun k : Fin N ↦ trajState ω k.val,
    fun k : Fin N ↦ trajCleanReward ω k.val), fun k : Fin N ↦ trajCoin ω k.val)
  have hΦm : Measurable Φ := (m_preSC N).prodMk (m_fin m_trajW N)
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  have hsec t : fullObsKernel hD_prob hQ_prob hε0 hε1 t (Prod.mk t ⁻¹' (Φ ⁻¹' (A ×ˢ B))) =
      cleanProductKernel D N (s_pre t) (Prod.mk (s_pre t) ⁻¹' A) * μW B := by
    rw [show Prod.mk t ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ψ ⁻¹' ((Prod.mk (s_pre t) ⁻¹' A) ×ˢ B) by
        ext; simp [Φ, ψ, s_pre],
      ← Measure.map_apply (by fun_prop) ((measurable_prodMk_left hA).prod hB), hK t,
      Measure.prod_prod]
  let g (x : Fin N → S) := cleanProductKernel D N x (Prod.mk x ⁻¹' A)
  have hm_kern : Measurable fun a : ℕ → S ↦ g (s_pre a) :=
    (Measurable.of_discrete (f := g)).comp hm_pre
  rw [Measure.map_apply hΦm (hA.prod hB), onlineHuberTDLaw, Measure.compProd_apply
    (hΦm (hA.prod hB)), lintegral_congr hsec, lintegral_mul_const _ hm_kern,
    ← lintegral_map (f := g) .of_discrete hm_pre, ← markovPrefixLaw_def,
    ← Measure.compProd_apply hA]
/-- Marginal law of the corruption indicators `W_{<N}` under `onlineHuberTDLaw`. -/
theorem onlineHuberTDLaw_map_coin {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ_prob : IsProbDist π) {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (N : ℕ) :
    (onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1).map (fun ω (k : Fin N) ↦ trajCoin ω k.val)
      = Measure.pi fun _ : Fin N ↦ corruptionCoinMeasure ε := by
  have := isProbabilityMeasure_markovPrefixLaw hP hπ_prob N
  have := isMarkovKernel_cleanProductKernel hD_prob N
  have h := congrArg (Measure.map Prod.snd)
    (onlineHuberTDLaw_map_prefix_joint hP hπ_prob hD_prob hQ_prob hε0 hε1 N)
  rw [Measure.map_map measurable_snd ((m_preSC N).prodMk (m_fin m_trajW N)),
    Measure.map_snd_prod, measure_univ, one_smul] at h; exact h
/-- Marginal law of `(s_{<N}, rClean_{<N})` under `onlineHuberTDLaw`. -/
theorem onlineHuberTDLaw_map_state_cleanReward {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {D Q : S → Measure ℝ} (hD_prob : ∀ x,
      IsProbabilityMeasure (D x)) (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (N : ℕ) : (onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1).map (fun ω ↦
      (fun k : Fin N ↦ trajState ω k.val, fun k : Fin N ↦ trajCleanReward ω k.val)) =
      markovPrefixLaw hP hπ_prob N ⊗ₘ cleanProductKernel D N := by
  have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
  have h := congrArg (Measure.map Prod.fst)
    (onlineHuberTDLaw_map_prefix_joint hP hπ_prob hD_prob hQ_prob hε0 hε1 N)
  rw [Measure.map_map measurable_fst ((m_preSC N).prodMk (m_fin m_trajW N)),
    Measure.map_fst_prod, measure_univ, one_smul] at h; exact h
/-- Independence of `(s_{<N}, rClean_{<N})` and `W_{<N}` under `onlineHuberTDLaw`. -/
theorem indepFun_prefix_coin_onlineHuberTDLaw {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {D Q : S → Measure ℝ} (hD_prob : ∀ x,
      IsProbabilityMeasure (D x)) (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (N : ℕ) : IndepFun (fun ω : OnlineHuberTDPath S ↦ (fun k : Fin N ↦
      trajState ω k.val, fun k : Fin N ↦ trajCleanReward ω k.val)) (fun ω : OnlineHuberTDPath S ↦
      fun k : Fin N ↦ trajCoin ω k.val) (onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (m_preSC N).aemeasurable
    (m_fin m_trajW N).aemeasurable, onlineHuberTDLaw_map_state_cleanReward,
    onlineHuberTDLaw_map_coin]
  exact onlineHuberTDLaw_map_prefix_joint hP hπ_prob hD_prob hQ_prob hε0 hε1 N
end CanonicalLaw

section HistoryAndMarkovProperty
/-- History $\sigma$-algebra $\mathcal{F}_k = \sigma(s_{\le k}, \tilde{r}_{<k})$. -/
@[instance_reducible] def tdHistorySigma {Ω S : Type*} [MeasurableSpace S]
    (s : ℕ → Ω → S) (rTilde : ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω := .comap
  (fun ω ↦ (fun j : Fin (k + 1) ↦ s j.val ω, fun j : Fin k ↦ rTilde j.val ω)) inferInstance
lemma tdHistorySigma_def {Ω S : Type*} [MeasurableSpace S]
    (s : ℕ → Ω → S) (rTilde : ℕ → Ω → ℝ) (k : ℕ) :
    tdHistorySigma s rTilde k = MeasurableSpace.comap
      (fun ω ↦ (fun j : Fin (k + 1) ↦ s j.val ω, fun j : Fin k ↦ rTilde j.val ω))
      inferInstance := by rfl
theorem tdHistorySigma_mono {Ω S : Type*} [MeasurableSpace S]
    (s : ℕ → Ω → S) (rTilde : ℕ → Ω → ℝ) : Monotone (tdHistorySigma s rTilde) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  let : MeasurableSpace Ω := tdHistorySigma s rTilde (m + 1)
  have hf : Measurable (fun ω ↦ (fun j : Fin (m + 1) ↦ s j.val ω,
      fun j : Fin m ↦ rTilde j.val ω)) :=
    ((measurable_pi_iff.mpr fun j : Fin (m + 1) ↦
        (measurable_pi_apply j.castSucc).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j : Fin m ↦
        (measurable_pi_apply j.castSucc).comp measurable_snd)).comp
      (measurable_iff_comap_le (f := fun ω ↦
        (fun j : Fin (m + 2) ↦ s j.val ω, fun j : Fin (m + 1) ↦ rTilde j.val ω)).mpr le_rfl)
  exact hf.comap_le
theorem tdHistorySigma_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {s : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ} (hs : ∀ k, Measurable (s k))
    (hr : ∀ k, Measurable (rTilde k)) (k : ℕ) :
    tdHistorySigma s rTilde k ≤ ‹MeasurableSpace Ω› := by
  rw [tdHistorySigma]
  exact Measurable.comap_le <|
    (measurable_pi_iff.mpr fun j : Fin (k + 1) ↦ hs j.val).prodMk
      (measurable_pi_iff.mpr fun j : Fin k ↦ hr j.val)
private lemma m_histS {Ω S : Type*} [MeasurableSpace S] (s : ℕ → Ω → S) (rT : ℕ → Ω → ℝ)
    (k : ℕ) : Measurable[tdHistorySigma s rT k] (s k) := by
  rw [tdHistorySigma]; exact ((measurable_pi_apply (Fin.last k)).comp
    (measurable_fst : Measurable fun p : (Fin (k + 1) → S) × (Fin k → ℝ) ↦ p.1)).comp
    (measurable_iff_comap_le.mpr le_rfl)
private lemma m_histR {Ω S : Type*} [MeasurableSpace S] (s : ℕ → Ω → S) (rT : ℕ → Ω → ℝ)
    (k : ℕ) : Measurable[tdHistorySigma s rT (k + 1)] (rT k) := by
  rw [tdHistorySigma]; exact ((measurable_pi_apply (Fin.last k)).comp
    (measurable_snd : Measurable fun p : (Fin (k + 2) → S) × (Fin (k + 1) → ℝ) ↦ p.2)).comp
    (measurable_iff_comap_le.mpr le_rfl)
/-- The `k`-th `Robust-TD` iterate $\theta_k$ is measurable wrt `tdHistorySigma s rTilde k`. -/
theorem measurable_robustTDIter_tdHistorySigma {Ω S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ α C : ℝ)
    (τMix T TBar : ℕ) (σ₁ ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) (s : ℕ → Ω → S)
    (rTilde : ℕ → Ω → ℝ) (k : ℕ) : Measurable[tdHistorySigma s rTilde k] (fun ω ↦
      robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ (fun n ↦ s n ω) (fun n ↦ rTilde n ω) k) :=
  m_iter_filt (m := tdHistorySigma s rTilde) (fun m ↦ ((measurable_pi_iff.mpr fun j : Fin (m + 1)
      ↦ (measurable_pi_apply j.castSucc).comp measurable_fst).prodMk (measurable_pi_iff.mpr
      fun j : Fin m ↦ (measurable_pi_apply j.castSucc).comp measurable_snd) |>.comp
      (measurable_iff_comap_le (f := fun ω ↦ (fun j : Fin (m + 2) ↦ s j.val ω,
        fun j : Fin (m + 1) ↦ rTilde j.val ω)).mpr le_rfl)).comap_le)
    ϕ γ α C τMix T TBar σ₁ ε θ₀ (m_histS s rTilde) (m_histR s rTilde) k
/-- Markov conditional expectation identity on `onlineHuberTDLaw` given `tdHistorySigma`. -/
theorem condExp_futureState_onlineHuberTDLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {D Q : S → Measure ℝ} (hD_prob : ∀ x,
      IsProbabilityMeasure (D x)) (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (k : ℕ) {f : (ℕ → S) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bd : ∀ traj,
      |f traj| ≤ B) : (onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1)[fun ω ↦ f (fun n ↦
        trajState ω (k + n)) | tdHistorySigma (fun n ω ↦ trajState ω n) (fun n ω ↦
        trajObsReward ω n) k] =ᵐ[onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1] fun ω ↦
      ∫ traj, f traj ∂(markovChainLaw (Measure.dirac (trajState ω k)) (markovKernel hP)) := by
  have := isProbabilityMeasure_corruptionCoinMeasure hε0 hε1
  have := isProbabilityMeasure_onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1
  let μ := onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1
  let μS := markovChainLaw hπ_prob.toPMF.toMeasure (markovKernel hP)
  let Φ (ω : OnlineHuberTDPath S) := (fun j : Fin (k + 1) ↦ trajState ω j.val,
    fun j : Fin k ↦ trajObsReward ω j.val)
  have hΦm : Measurable Φ := (m_fin m_trajS _).prodMk (measurable_pi_iff.mpr fun j ↦
    .ite ((m_trajW j.val) (measurableSet_singleton true)) (m_trajA j.val) (m_trajC j.val))
  let hs x := ∫ traj, f traj ∂(markovChainLaw (Measure.dirac x) (markovKernel hP))
  have hh_sm := (Measurable.of_discrete (f := hs)).stronglyMeasurable
  have hg_sm : StronglyMeasurable[tdHistorySigma (flip trajState) (flip trajObsReward) k]
      (fun ω ↦ hs (trajState ω k)) := hh_sm.comp_measurable (m_histS _ _ k)
  have hh_bd x : |hs x| ≤ B := ((Real.norm_eq_abs (hs x)).symm.trans_le
    (norm_integral_le_of_norm_le_const (.of_forall fun t ↦
      (Real.norm_eq_abs _).trans_le (hf_bd t)))).trans_eq (by simp)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hΦm.comap_le (int_abs_le (hf_meas.comp
    (measurable_pi_iff.mpr fun n ↦ m_trajS (k + n))) B fun _ ↦ hf_bd _) (fun _ _ _ ↦ (int_abs_le
    (hg_sm.mono hΦm.comap_le).measurable B fun _ ↦ hh_bd _).integrableOn) ?_
    hg_sm.aestronglyMeasurable).symm
  rintro _ ⟨U, hU, rfl⟩ _
  have hm1 : Measurable (fun v : ℝ × Bool × ℝ ↦ if v.2.1 then v.2.2 else v.1) :=
    .ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
      (measurable_snd.comp measurable_snd) measurable_fst
  let ν x := ((D x).prod ((corruptionCoinMeasure ε).prod (Q x))).map
    (fun v : ℝ × Bool × ℝ ↦ if v.2.1 then v.2.2 else v.1)
  have hν x : IsProbabilityMeasure (ν x) := (Measure.isProbabilityMeasure_map_iff
    hm1.aemeasurable).mpr (by have := hD_prob x; have := hQ_prob x; infer_instance)
  let s_pre (s : ℕ → S) (j : Fin (k + 1)) := s j.val
  let ψ (w : Fin (k + 1) → S) :=
    (Measure.pi fun j : Fin k ↦ ν (w j.castSucc)).real (Prod.mk w ⁻¹' U)
  have hobs s : (fullObsKernel hD_prob hQ_prob hε0 hε1 s).real (Prod.mk s ⁻¹' (Φ ⁻¹' U)) =
      ψ (s_pre s) := by
    let fs (v : Fin k → ℝ × Bool × ℝ) (j : Fin k) := if (v j).2.1 then (v j).2.2 else (v j).1
    have hfs : Measurable fs := measurable_pi_iff.mpr fun j ↦ hm1.comp (measurable_pi_apply j)
    have := fun j : Fin k ↦ hD_prob (s j.val); have := fun j : Fin k ↦ hQ_prob (s j.val)
    have := fun j : Fin k ↦ hν (s j.val)
    rw [show Prod.mk s ⁻¹' (Φ ⁻¹' U) = (fs ∘ fun o (j : Fin k) ↦ (o.1 j.val, o.2.1 j.val,
        o.2.2 j.val)) ⁻¹' (Prod.mk (s_pre s) ⁻¹' U) by ext; simp [Φ, fs, s_pre, trajObsReward],
      Measure.real_def, ← Measure.map_apply (hfs.comp (m_preObs k)) (measurable_prodMk_left hU),
      ← Measure.map_map hfs (m_preObs k), map_fullObsKernel_pre hD_prob hQ_prob hε0 hε1 s k,
      Measure.pi_map_pi fun _ ↦ hm1.aemeasurable]; rfl
  have hcomp (F : (ℕ → S) → ℝ) (hFm : Measurable F) (hFbd : ∀ s, |F s| ≤ B) :
      ∫ ω in Φ ⁻¹' U, F ω.1 ∂μ = ∫ s, ψ (s_pre s) * F s ∂μS := by
    refine (integral_indicator (hΦm hU)).symm.trans ((Measure.integral_compProd (int_abs_le
      ((hFm.comp measurable_fst).indicator (hΦm hU)) B fun ω ↦ by
        by_cases h : ω ∈ Φ ⁻¹' U <;> simp [h, hFbd, (abs_nonneg _).trans (hFbd ω.1)])).trans
      (integral_congr_ae (.of_forall fun s ↦ ?_)))
    dsimp only; rw [show (fun o ↦ (Φ ⁻¹' U).indicator (F ∘ Prod.fst) (s, o)) =
        (Prod.mk s ⁻¹' (Φ ⁻¹' U)).indicator (fun _ ↦ F s) by
          ext o; by_cases hm : (s, o) ∈ Φ ⁻¹' U <;> simp [hm],
      integral_indicator (measurable_prodMk_left (hΦm hU)), setIntegral_const, hobs s, smul_eq_mul]
  change ∫ ω in Φ ⁻¹' U, hs (ω.1 k) ∂μ = ∫ ω in Φ ⁻¹' U, f (fun n ↦ trajState ω (k + n)) ∂μ
  rw [show (fun ω : OnlineHuberTDPath S ↦ f (fun n ↦ trajState ω (k + n))) = fun ω ↦
      f ((shift S)^[k] ω.1) from funext fun ω ↦ congrArg f (funext fun n ↦ by
        simp [shift_iterate_apply, Nat.add_comm]),
    hcomp (fun s ↦ hs (s k)) (hh_sm.measurable.comp (measurable_pi_apply k))
      (fun _ ↦ hh_bd _),
    hcomp (fun s ↦ f ((shift S)^[k] s)) (hf_meas.comp (measurable_shift_iterate k))
      (fun _ ↦ hf_bd _)]
  have hj := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
    hπ_prob.toPMF.toMeasure (markovKernel hP) k
  let Km := (markovKernel hP).markovChainKernel.comap (fun w : Fin (k + 1) → S ↦ w (Fin.last k))
    (measurable_pi_apply _)
  let μp := μS.map s_pre
  have hpm := (measurable_pi_iff.mpr fun (j : Fin (k + 1)) ↦ measurable_pi_apply j.val).prodMk
    (measurable_shift_iterate (α := S) k)
  have hmψ : Measurable fun q : (Fin (k + 1) → S) × (ℕ → S) ↦ ψ q.1 :=
    (Measurable.of_discrete (f := ψ)).comp measurable_fst
  have hsp (G : (Fin (k + 1) → S) × (ℕ → S) → ℝ) (hGm : Measurable G) (hGbd : ∀ q, |G q| ≤ B) :
      ∫ s, ψ (s_pre s) * G (s_pre s, (shift S)^[k] s) ∂μS =
        ∫ w, ψ w * ∫ traj, G (w, traj) ∂Km w ∂μp := by
    have hint : Integrable (fun q ↦ ψ q.1 * G q) (μp ⊗ₘ Km) := int_abs_le (hmψ.mul hGm) B fun q ↦
      (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _)
        ((abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)).trans (hGbd q))
    rw [← integral_map (f := fun q : (Fin (k + 1) → S) × (ℕ → S) ↦ ψ q.1 * G q)
      hpm.aemeasurable (hmψ.mul hGm).aestronglyMeasurable, hj, Measure.integral_compProd hint]
    exact integral_congr_ae <| .of_forall fun w ↦ by dsimp only; exact integral_const_mul _ _
  change ∫ s, ψ (s_pre s) * hs (s_pre s (Fin.last k)) ∂μS =
    ∫ s, ψ (s_pre s) * f ((shift S)^[k] s) ∂μS
  rw [hsp (fun q ↦ hs (q.1 (Fin.last k))) ((Measurable.of_discrete (f := hs)).comp
      ((measurable_pi_apply _).comp measurable_fst)) (fun _ ↦ hh_bd _),
    hsp (fun q ↦ f q.2) (hf_meas.comp measurable_snd) (fun _ ↦ hf_bd _)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_); dsimp only [Km]
  rw [Kernel.comap_apply, Kernel.markovChainKernel_apply, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
end HistoryAndMarkovProperty

section AdversarialPerturbationBound
/-- Explicit burn-in constant $c_1 \ge 140000$. -/
def burnInConst : ℝ := 140000
lemma burnInConst_def : burnInConst = 140000 := by rfl
/-- Explicit universal constant $c = 192 \cdot 4 \cdot (C + 1)^2$. -/
def adversarialPerturbConst : ℝ := 192 * 4 * (rumemUniversalConst + 1) ^ 2
lemma adversarialPerturbConst_def :
    adversarialPerturbConst = 192 * 4 * (rumemUniversalConst + 1) ^ 2 := by rfl
private lemma logKT_gt {K T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) :
    (9 / 13 : ℝ) < Real.log ((K : ℝ) * T) := (by linarith [Real.log_two_gt_d9] :
  (9 / 13 : ℝ) < Real.log 2).trans_le <| Real.log_le_log zero_lt_two <| (by norm_num : (2 : ℝ) ≤
  1 * 2).trans (mul_le_mul (Nat.one_le_cast.mpr hK) (by exact_mod_cast hT) (by norm_num) (by
  positivity))
private lemma log12_le {K T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) :
    Real.log (12 * (K : ℝ) * T ^ 3) ≤ 7 * Real.log ((K : ℝ) * T) := by
  have h12 : Real.log 12 < 5 / 2 := by
    rw [show (12 : ℝ) = 3 * 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]; linarith [Real.log_three_lt_d9, Real.log_two_lt_d9]
  have hK0 : 0 ≤ Real.log K := Real.log_nonneg (Nat.one_le_cast.mpr hK)
  have hT0 : (9 / 13 : ℝ) < Real.log T := (by linarith [Real.log_two_gt_d9] : (9 / 13 : ℝ) <
    Real.log 2).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hT))
  rw [mul_assoc, Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity)]; push_cast; linarith
private lemma burnIn_ineq {τM K T t : ℕ} {c₁ : ℝ} (hτM : 1 ≤ τM) (hK : 1 ≤ K) (hT : 2 ≤ T)
    (hc₁ : burnInConst ≤ c₁) (ht_ge : robustTDBurnIn c₁ τM K T ≤ t) (ht_le : t ≤ T) :
    let N := t + 1; let δ := 1 / ((K : ℝ) * (T : ℝ) ^ 2)
    1 ≤ t ∧ (τM : ℝ) * (2 * Real.log (12 * (K : ℝ) * (T : ℝ) ^ 3)) ^ 2 ≤ (t : ℝ) ∧ (∀ ε : ℝ,
      0 ≤ ε → ε ≤ 1 / 192 → max 2 (4 * rumemBucketCount ε δ N (rumemSubsampleCount N
      (rumemGap τM N δ)) * rumemGap τM N δ) ≤ N) ∧ ((rumemGap τM N δ : ℝ) / (N : ℝ)) * Real.log
      ((N : ℝ) / δ) ≤ (2 * Real.log (12 * (K : ℝ) * (T : ℝ) ^ 3)) ^ 2 * ((τM : ℝ) / (t : ℝ)) := by
  intro N δ; obtain ⟨hK', hT', hτ'⟩ : (1 : ℝ) ≤ K ∧ (2 : ℝ) ≤ T ∧ (1 : ℝ) ≤ τM :=
    ⟨by exact_mod_cast hK, by exact_mod_cast hT, by exact_mod_cast hτM⟩
  set L := Real.log ((K : ℝ) * T); set L12 := Real.log (12 * (K : ℝ) * T ^ 3)
  have hL := logKT_gt hK hT; have h12 := log12_le hK hT
  have ht_lb : 140000 * (τM : ℝ) * L ^ 2 ≤ t := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (burnInConst_def ▸ hc₁) (Nat.cast_nonneg _)) (sq_nonneg L)).trans
    ((robustTDBurnIn_def c₁ τM K T ▸ Nat.le_ceil _).trans (Nat.cast_le.mpr ht_ge))
  have hL2 : (9 / 13 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith only [hL]
  have ht1 : 1 ≤ t := Nat.one_le_cast.mp
    ((by norm_num : (1 : ℝ) ≤ 140000 * 1 * (9 / 13) ^ 2).trans
      (by nlinarith only [hL2, hτ', ht_lb]))
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hL12 : 0 ≤ L12 :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 12 * 1 * 2 ^ 3).trans (by gcongr))
  have hquad : (τM : ℝ) * (2 * L12) ^ 2 ≤ t := (mul_le_mul_of_nonneg_left
    (by nlinarith only [h12, hL12] : (2 * L12) ^ 2 ≤ 196 * L ^ 2) (Nat.cast_nonneg _)).trans
    (by nlinarith only [ht_lb, mul_nonneg (Nat.cast_nonneg τM) (sq_nonneg L)])
  have hdiv : (N : ℝ) / δ = (N : ℝ) * K * T ^ 2 := by dsimp [δ]; field_simp
  have hdiv1 : (1 : ℝ) ≤ (N : ℝ) / δ := hdiv ▸ (by norm_num : (1 : ℝ) ≤ 1 * 1 * 2 ^ 2).trans
    (by gcongr; exact_mod_cast (by omega : 1 ≤ N))
  have hdiv_le : (N : ℝ) / δ ≤ 2 * K * T ^ 3 := hdiv ▸ by
    have hNT : (N : ℝ) ≤ 2 * T := by exact_mod_cast (by omega : N ≤ 2 * T)
    nlinarith only [hNT, (by positivity : (0 : ℝ) ≤ (K : ℝ) * T ^ 2)]
  have hlogN : Real.log ((N : ℝ) / δ) ≤ L12 := Real.log_le_log (by positivity)
    (by nlinarith only [hdiv_le, (by positivity : (0 : ℝ) ≤ (K : ℝ) * T ^ 3)])
  let τ := rumemGap τM N δ; have hτ2 : 2 ≤ τ := two_le_rumemGap hτM (by omega) (by positivity)
    ((div_lt_one (by positivity)).mpr (by nlinarith only [hK', hT'])).le
  have hτ_le : (τ : ℝ) ≤ 2 * L12 * τM := by
    have h96 : (3 : ℝ) < L12 := by
      have h5 := Real.log_le_log (by positivity) ((by norm_num : (2 : ℝ) ^ 5 ≤ 12 * 1 * 2 ^ 3).trans
        (by gcongr : 12 * 1 * 2 ^ 3 ≤ 12 * (K : ℝ) * T ^ 3))
      rw [Real.log_pow] at h5; norm_num at h5; linarith [Real.log_two_gt_d9]
    have hceil : (τ : ℝ) < Real.logb 2 (6 * (N : ℝ) / δ) * τM + 1 := by
      dsimp [τ]; rw [rumemGap_def]; exact Nat.ceil_lt_add_one (mul_nonneg (Real.logb_nonneg
        (b := 2) (by norm_num) (by rw [mul_div_assoc]; nlinarith only [hdiv1])) (Nat.cast_nonneg _))
    have hlogb : Real.logb 2 (6 * (N : ℝ) / δ) ≤ (13 / 9) * L12 := by
      rw [Real.logb]; refine (div_le_div₀ hL12 (Real.log_le_log (by positivity)
        (by rw [mul_div_assoc]; linarith only [hdiv_le])) (by norm_num)
        (by linarith [Real.log_two_gt_d9] : (9 / 13 : ℝ) ≤ Real.log 2)).trans_eq (by ring)
    linarith [hceil, (by nlinarith [h96, hτ'] : (3 : ℝ) ≤ L12 * τM),
      mul_le_mul_of_nonneg_right hlogb (Nat.cast_nonneg τM)]
  have hτ_KT : (τ : ℝ) ≤ 14 * L * τM := by nlinarith only [hτ_le, h12, hτ']
  have hτ_N : τ ≤ N := (Nat.cast_le (α := ℝ)).mp ((hτ_KT.trans (((mul_le_mul_of_nonneg_right
    (by nlinarith only [hL] : 14 * L ≤ 140000 * L ^ 2) (Nat.cast_nonneg _)).trans_eq
    (by ring)).trans ht_lb)).trans (by exact_mod_cast Nat.le_succ t))
  refine ⟨ht1, hquad, ?_, ?_⟩
  · intro ε hε0 hε192; let n := rumemSubsampleCount N τ; let Bkt := rumemBucketCount ε δ N n
    let B := 128 * Real.log (24 / δ) + 256 / 7 * Real.log ((N : ℝ) / δ) + 1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast one_le_rumemSubsampleCount N τ
    have h24 : 24 / δ = 24 * (K : ℝ) * T ^ 2 := by dsimp [δ]; field_simp
    have h24_1 : (1 : ℝ) ≤ 24 / δ :=
      h24 ▸ (by norm_num : (1 : ℝ) ≤ 24 * 1 * 2 ^ 2).trans (by gcongr)
    have hlog24 : Real.log (24 / δ) ≤ L12 := Real.log_le_log (by positivity)
      (h24 ▸ by nlinarith only [hT', (by positivity : (0 : ℝ) ≤ (K : ℝ) * T ^ 2)])
    have := Real.log_nonneg h24_1; have := Real.log_nonneg hdiv1
    have hL_c : (Bkt : ℝ) < 12 * ε * n + B := by
      dsimp [Bkt, B]; rw [rumemBucketCount_def, rumemEffectiveCorruption_def]
      exact (Nat.ceil_lt_add_one (by positivity)).trans_eq (by field_simp [hn_pos.ne']; ring)
    have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hτ2
    have hn_le := rumemSubsampleCount_le_two_mul_div (by omega : 1 ≤ τ) hτ_N
    have hA_le : 4 * (12 * ε * n) * τ ≤ (N : ℝ) / 2 := ((by gcongr : 4 * (12 * ε * n) * τ ≤
      4 * (12 * ε * (2 * ((N : ℝ) / τ))) * τ).trans_eq (by field_simp [hτ_pos.ne']; ring)).trans
      ((by gcongr : 96 * ε * N ≤ 96 * (1 / 192) * N).trans_eq (by ring))
    have hB_mul : 4 * B * τ ≤ (N : ℝ) / 2 := by
      push_cast [N]; nlinarith only
        [(by dsimp [B]; linarith [hlog24, hlogN, h12, hL] : B ≤ 1154 * L), hτ_KT, ht_lb, hτ_pos,
          (by positivity : 0 ≤ B), (by positivity : (0 : ℝ) ≤ (τM : ℝ) * L ^ 2)]
    exact max_le (by omega) <| Nat.cast_le.mp <| (by push_cast; ring : ((4 * Bkt * τ : ℕ) : ℝ) =
      4 * (Bkt : ℝ) * τ).trans_le (by nlinarith only [hL_c, hA_le, hB_mul, hτ_pos])
  · have h1 : (τ : ℝ) / N ≤ 2 * L12 * ((τM : ℝ) / t) :=
      (div_le_div_of_nonneg_right hτ_le (Nat.cast_nonneg N)).trans
        ((div_le_div_of_nonneg_left (by positivity) ht_pos
          (by push_cast [N]; linarith only)).trans_eq (by ring))
    have h2 : (τ : ℝ) / N * Real.log (N / δ) ≤ 2 * L12 ^ 2 * ((τM : ℝ) / t) :=
      (mul_le_mul h1 hlogN (Real.log_nonneg hdiv1) (by positivity)).trans_eq (by ring)
    nlinarith only [h2, (by positivity : 0 ≤ L12 ^ 2 * ((τM : ℝ) / t))]
/-- Mean-square adversarial perturbation bound for `Robust-TD`. -/
theorem integral_norm_robustRewardVec_sub_sq_le {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob :
      IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {D : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hD_L2 : ∀ x, MemLp id 2 (D x)) {R : S → ℝ} {rBar ρ : ℝ} (hrBar : 0 ≤ rBar) (hρ : 0 ≤ ρ)
    (hD_mean : ∀ x, ∫ r, r ∂(D x) = R x) (hR : ∀ x, |R x| ≤ rBar) (hD_var : ∀ x,
      variance id (D x) ≤ ρ ^ 2) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {T : ℕ} (hK : 1 ≤ K)
    (hT : 2 ≤ T) {c₁ : ℝ} (hc₁ : burnInConst ≤ c₁) {t : ℕ} (ht_ge : robustTDBurnIn c₁
      (markovMixingTime P π) K T ≤ t) (ht_le : t ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℕ → Ω → S) (rClean : ℕ → Ω → ℝ)
    (W : ℕ → Ω → Bool) (rAdv : ℕ → Ω → ℝ) (hs_meas : ∀ k, Measurable (s k))
    (hrClean_meas : ∀ k, Measurable (rClean k)) (hW_meas : ∀ k, Measurable (W k))
    (hrAdv_meas : ∀ k, Measurable (rAdv k)) (hIndep : IndepFun (fun ω ↦ (fun k : Fin (t + 1) ↦
      s k.val ω, fun k : Fin (t + 1) ↦ rClean k.val ω)) (fun ω (k : Fin (t + 1)) ↦ W k.val ω) μ)
    (hW_law : μ.map (fun ω (k : Fin (t + 1)) ↦ W k.val ω) = Measure.pi (fun _ : Fin (t + 1) ↦
      corruptionCoinMeasure ε)) (hXF_law : μ.map (fun ω ↦ (fun k : Fin (t + 1) ↦ s k.val ω,
      fun k : Fin (t + 1) ↦ rClean k.val ω)) = markovPrefixLaw hP hπ_prob (t + 1) ⊗ₘ
      cleanProductKernel D (t + 1)) :
    ∫ ω, ‖robustRewardVec ϕ rumemUniversalConst (markovMixingTime P π) T (noiseScale rBar ρ) ε
        (fun k ↦ s k ω) (fun k ↦ if W k ω then rAdv k ω else rClean k ω) t -
      steadyTDRewardVec π ϕ R‖ ^ 2 ∂μ ≤ adversarialPerturbConst * (ε + Real.log ((K : ℝ) *
        (T : ℝ)) ^ 2 * (markovMixingTime P π : ℝ) / (t : ℝ)) * (K : ℝ) *
        (noiseScale rBar ρ) ^ 2 := by
  let τM := markovMixingTime P π; let σ₁ := noiseScale rBar ρ; let C := rumemUniversalConst
  let b₀ := steadyTDRewardVec π ϕ R; let rT n ω := if W n ω then rAdv n ω else rClean n ω
  let err ω := ‖robustRewardVec ϕ C τM T σ₁ ε (fun k ↦ s k ω) (fun k ↦ rT k ω) t - b₀‖ ^ 2
  have hC := hC0; have hσ₁ := noiseScale_nonneg rBar ρ
  have hb₀ := norm_steadyTDRewardVec_le_noiseScale hπ_prob hϕ hR ρ
  have hτM1 := (markovMixingTime_spec_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat).1
  obtain ⟨ht1, hquad, hcap, hrad⟩ := burnIn_ineq hτM1 hK hT hc₁ ht_ge ht_le
  have hTnn := robustTDThreshold_nonneg (τMix := τM) (T := T) (t := t) (ε := ε) hC hσ₁ hK (by omega)
  have hTle := robustTDThreshold_le_two_mul hC hσ₁ hK hT hτM1 (hle1 hε1) hquad
  have hdet (ω : Ω) : err ω ≤ 4 * (C + 1) ^ 2 * K * σ₁ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_robustRewardVec_sub_steady_le_two_mul (add_nonneg hTnn hσ₁) hTle hK hσ₁ hb₀) 2).trans_eq
    (by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring)
  have hrTm k : Measurable (rT k) := .ite ((hW_meas k) (measurableSet_singleton true))
    (hrAdv_meas k) (hrClean_meas k)
  have hint := integrable_norm_robustRewardVec_sub_sq (μ := μ) ϕ C τM T σ₁ ε b₀ hs_meas hrTm t
  set L := Real.log ((K : ℝ) * T); set L12 := Real.log (12 * (K : ℝ) * T ^ 3)
  let q := ε + L ^ 2 * τM / t; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  obtain ⟨hK', hT'⟩ : (1 : ℝ) ≤ K ∧ (2 : ℝ) ≤ T := ⟨by exact_mod_cast hK, by exact_mod_cast hT⟩
  have hL := logKT_gt hK hT
  have hL12 : 0 ≤ L12 :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 12 * 1 * 2 ^ 3).trans (by gcongr))
  by_cases hεs : ε ≤ 1 / 192
  · let N := t + 1; let δ := 1 / ((K : ℝ) * T ^ 2); have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith only [hK', hT'])
    let g_t := C * σ₁ * (Real.sqrt ε + 2 * L12 * Real.sqrt ((τM : ℝ) / t))
    let bRaw ω := rawRobustRewardVec ϕ τM T ε (fun k ↦ s k ω) (fun k ↦ rT k ω) t
    let E_i (i : Fin K) : Set Ω := {ω | |bRaw ω i - b₀ i| ≤ g_t}; let E : Set Ω := ⋂ i, E_i i
    have hEm : MeasurableSet E := .iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp (((PiLp.continuous_apply 2 _ i).measurable.comp
        (measurable_rawRobustRewardVec ϕ τM T ε hs_meas hrTm t)).sub_const _)) measurable_const
    have hcp (i : Fin K) : μ.real (E_i i)ᶜ ≤ δ := by
      let D_i x := (D x).map (ϕ x i * ·)
      let φ_i (p : (Fin N → S) × (Fin N → ℝ)) := (p.1, fun k ↦ ϕ (p.1 k) i * p.2 k)
      have hmϕ : Measurable (ϕ · i) := .of_discrete
      have hφ_i : Measurable φ_i := measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦
        (hmϕ.comp ((measurable_pi_apply k).comp measurable_fst)).mul
          ((measurable_pi_apply k).comp measurable_snd))
      have hi x := abs_apply_le_one_of_isNormalizedFeature hϕ x i
      have hSi k := hmϕ.comp (hs_meas k)
      have hrum := (rumem_error_prob_le_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat
        (fun x ↦ ⟨by have := hD_prob x; rw [Measure.map_apply (measurable_const_mul _) .univ]
                     simp⟩)
        (fun x ↦ memLp_id_map_mul (hD_L2 x) _) hrBar hρ
        (fun x ↦ by rw [integral_id_map_mul, hD_mean])
        (fun x ↦ (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (hi x)).trans
          (hR x)))
        (fun x ↦ variance_id_map_mul_le (hi x) (hD_var x)) hε0 (hle1 hε1) hδ0 hδ1 (hcap ε hε0
        hεs) (s ·.val) (fun k ω ↦ ϕ (s k.val ω) i * rClean k.val ω) (W ·.val) (fun k ω ↦
        ϕ (s k.val ω) i * rAdv k.val ω) (fun _ ↦ hs_meas _) (fun _ ↦ (hSi _).mul
        (hrClean_meas _)) (fun _ ↦ hW_meas _) (fun _ ↦ (hSi _).mul (hrAdv_meas _))
        (hIndep.comp hφ_i measurable_id) hW_law (by
          change μ.map (φ_i ∘ fun ω ↦ (fun k : Fin N ↦ s k.val ω, fun k : Fin N ↦
            rClean k.val ω)) = _
          rw [← Measure.map_map hφ_i ((m_fin hs_meas N).prodMk (m_fin hrClean_meas N)), hXF_law]
          exact map_compProd_cleanProductKernel_mul _ hD_prob (ϕ · i))).1
      have hrl : C * max rBar ρ * (Real.sqrt ε + Real.sqrt (((rumemGap τM N δ : ℝ) / N) *
          Real.log ((N : ℝ) / δ))) ≤ g_t := mul_le_mul (mul_le_mul_of_nonneg_left (max_le
        (rBar_le_noiseScale _ _) (ρ_le_noiseScale _ _)) hC) (add_le_add le_rfl ((Real.sqrt_le_sqrt
        hrad).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])))
        (by positivity) (by positivity)
      refine (measureReal_mono fun ω hω ↦ ?_).trans hrum
      simp only [E_i, bRaw, b₀, rT, τM, δ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      simp_rw [← mul_ite]
      rw [← rawRobustRewardVec_coord ϕ τM T ε (fun k ↦ s k ω) (fun k ↦ if W k ω then rAdv k ω else
        rClean k ω) t i, stationaryMean_mul_coord_eq_steadyTDRewardVec]
      dsimp only [C, τM] at hrl; exact hrl.trans_lt hω
    have hEc : μ.real Eᶜ ≤ 4 * (L ^ 2 * τM / t) := by
      have ⟨_, _⟩ : (K : ℝ) ≠ 0 ∧ (T : ℝ) ≠ 0 := ⟨by positivity, by positivity⟩
      have hsum : ∑ i : Fin K, μ.real (E_i i)ᶜ ≤ 1 / (t : ℝ) := (sum_le_sum fun i _ ↦ hcp i).trans
        ((by simp [δ]; field_simp : ∑ _ : Fin K, δ = 1 / (T : ℝ) ^ 2).trans_le
          (one_div_le_one_div_of_le ht_pos
            (by nlinarith only [hT', (by exact_mod_cast ht_le : (t : ℝ) ≤ T)])))
      have h4L : 1 ≤ 4 * L ^ 2 * τM := (one_mul 1).symm.trans_le (mul_le_mul
        (by nlinarith only [hL]) (by exact_mod_cast hτM1) zero_le_one (by positivity))
      exact ((Set.compl_iInter E_i ▸ measureReal_iUnion_fintype_le _).trans hsum).trans
        ((div_le_div_of_nonneg_right h4L ht_pos.le).trans_eq (by ring))
    let M_E := 392 * C ^ 2 * q * K * σ₁ ^ 2
    have hE_bd (ω : Ω) (hω : ω ∈ E) : err ω ≤ M_E := by
      rw [Set.mem_iInter] at hω
      have hnsq : ‖bRaw ω - b₀‖ ^ 2 ≤ robustTDThreshold C K τM T t σ₁ ε ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          ((Real.norm_eq_abs _).trans_le (hω i)) 2).trans_eq ?_
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, robustTDThreshold_def,
          g_t, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; ring
      dsimp only [err]; rw [robustRewardVec_eq_raw_of_norm_le ((norm_le_norm_sub_add
        (bRaw ω) b₀).trans (add_le_add (le_of_pow_le_pow_left₀ two_ne_zero hTnn hnsq) hb₀))]
      rw [robustTDThreshold_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
        at hnsq
      have h2 : (2 * L12 * Real.sqrt ((τM : ℝ) / t)) ^ 2 = 4 * L12 ^ 2 * ((τM : ℝ) / t) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h4L : 4 * L12 ^ 2 ≤ 196 * L ^ 2 := by nlinarith only [log12_le hK hT, hL12]
      have hsq : (Real.sqrt ε + 2 * L12 * Real.sqrt ((τM : ℝ) / t)) ^ 2 ≤ 392 * q := by
        dsimp [q]; rw [mul_div_assoc]; nlinarith only [Real.sq_sqrt hε0, h2, h4L,
          sq_nonneg (Real.sqrt ε - 2 * L12 * Real.sqrt ((τM : ℝ) / t)),
          (by positivity : (0 : ℝ) ≤ (τM : ℝ) / t), hε0]
      exact hnsq.trans <| by
        dsimp [M_E]; nlinarith only [hsq, (by positivity : 0 ≤ C ^ 2 * (K : ℝ) * σ₁ ^ 2)]
    have hset {U : Set Ω} {M : ℝ} (hUm : MeasurableSet U) (hbd : ∀ ω ∈ U, err ω ≤ M) :
        ∫ ω in U, err ω ∂μ ≤ μ.real U * M := (setIntegral_mono_on hint.integrableOn
      (integrableOn_const (hs := measure_ne_top μ _)) hUm hbd).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
    have hint_E := (hset hEm hE_bd).trans (mul_le_of_le_one_left (by positivity) measureReal_le_one)
    have hEc_q : μ.real Eᶜ ≤ 4 * q := by dsimp only [q]; linarith only [hEc, hε0]
    have hint_Ec : ∫ ω in Eᶜ, err ω ∂μ ≤ 16 * (C + 1) ^ 2 * q * K * σ₁ ^ 2 :=
      (hset hEm.compl fun ω _ ↦ hdet ω).trans
        ((mul_le_mul_of_nonneg_right hEc_q (by positivity)).trans_eq (by ring))
    have hc_le : 392 * C ^ 2 + 16 * (C + 1) ^ 2 ≤ adversarialPerturbConst := by
      rw [adversarialPerturbConst_def]; dsimp only [C]; nlinarith only [hC]
    change ∫ ω, err ω ∂μ ≤ _; rw [← integral_add_compl hEm hint]
    exact (add_le_add hint_E hint_Ec).trans ((by dsimp only [M_E]; ring : M_E + 16 * (C + 1) ^ 2 *
      q * K * σ₁ ^ 2 = (392 * C ^ 2 + 16 * (C + 1) ^ 2) * q * K * σ₁ ^ 2).trans_le (by gcongr))
  · let M := adversarialPerturbConst * q * K * σ₁ ^ 2
    have h192 : 1 ≤ 192 * q := by
      dsimp only [q]; linarith only [not_le.mp hεs, (by positivity : 0 ≤ L ^ 2 * τM / t)]
    have hM_bd ω : err ω ≤ M := (hdet ω).trans
      ((le_mul_of_one_le_left (by positivity) h192).trans_eq
        (by dsimp only [M, C]; rw [adversarialPerturbConst_def]; ring))
    exact (integral_mono hint (integrable_const M) hM_bd).trans_eq
      (by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, M, q, L, τM, σ₁])
/-- Canonical-space specialization of `integral_norm_robustRewardVec_sub_sq_le`. -/
theorem integral_norm_robustRewardVec_sub_sq_le_onlineHuberTDLaw {S : Type*} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob :
      IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ :
      IsNormalizedFeature ϕ) {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) (hD_L2 : ∀ x, MemLp id 2 (D x)) {R : S → ℝ}
    {rBar ρ : ℝ} (hrBar : 0 ≤ rBar) (hρ : 0 ≤ ρ) (hD_mean : ∀ x, ∫ r, r ∂(D x) = R x) (hR : ∀ x,
      |R x| ≤ rBar) (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 /
      2) {T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) {c₁ : ℝ} (hc₁ : burnInConst ≤ c₁) {t : ℕ} (ht_ge :
      robustTDBurnIn c₁ (markovMixingTime P π) K T ≤ t) (ht_le : t ≤ T) :
    ∫ ω, ‖robustRewardVec ϕ rumemUniversalConst (markovMixingTime P π) T (noiseScale rBar ρ) ε
        (trajState ω) (trajObsReward ω) t - steadyTDRewardVec π ϕ R‖ ^ 2
        ∂(onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 (by linarith only [hε1] : ε ≤ 1)) ≤
      adversarialPerturbConst * (ε + Real.log ((K : ℝ) * (T : ℝ)) ^ 2 *
        (markovMixingTime P π : ℝ) / (t : ℝ)) * (K : ℝ) * (noiseScale rBar ρ) ^ 2 :=
  integral_norm_robustRewardVec_sub_sq_le hP hMC hπ_prob hπ_stat hϕ hD_prob hD_L2 hrBar hρ hD_mean
    hR hD_var hε0 hε1 hK hT hc₁ ht_ge ht_le (flip trajState) (flip trajCleanReward) (flip trajCoin)
    (flip trajAdvReward) m_trajS m_trajC m_trajW m_trajA (indepFun_prefix_coin_onlineHuberTDLaw hP
    hπ_prob hD_prob hQ_prob hε0 (hle1 hε1) (t + 1)) (onlineHuberTDLaw_map_coin hP hπ_prob hD_prob
    hQ_prob hε0 (hle1 hε1) (t + 1)) (onlineHuberTDLaw_map_state_cleanReward hP hπ_prob hD_prob
    hQ_prob hε0 (hle1 hε1) (t + 1))
end AdversarialPerturbationBound
end OnlineHuberTrajectory

/-! ### 4. One-Step Mean-Square Error Recursion -/
section MainRecursion
/-- Perturbation bound $B_t = c(\epsilon + \log^2(KT)\tau_{\mathrm{mix}}/t) K \sigma_1^2$. -/
noncomputable def perturbationBoundBt (c ε : ℝ) (K T τMix t : ℕ) (σ₁ : ℝ) : ℝ :=
  c * (ε + Real.log ((K : ℝ) * (T : ℝ)) ^ 2 * (τMix : ℝ) / (t : ℝ)) * (K : ℝ) * σ₁ ^ 2
lemma perturbationBoundBt_def (c ε : ℝ) (K T τMix t : ℕ) (σ₁ : ℝ) : perturbationBoundBt c ε K T
    τMix t σ₁ = c * (ε + Real.log ((K : ℝ) * (T : ℝ)) ^ 2 * (τMix : ℝ) / (t : ℝ)) * (K : ℝ) *
      σ₁ ^ 2 := by rfl
/-- Markovian bias $M_t = 2\alpha\langle \theta_t - \theta^*, (A_t - \bar{A})\theta_t \rangle$. -/
noncomputable def markovBiasTerm {S : Type*} [Fintype S] {K : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin K))
    (γ α : ℝ) (θStar : EuclideanSpace ℝ (Fin K)) (P : Matrix S S ℝ) (π : S → ℝ) (s₀ s₁ : S) (θ :
      EuclideanSpace ℝ (Fin K)) : ℝ :=
  2 * α * ⟪θ - θStar, (tdMatrix ϕ γ s₀ s₁ - steadyTDMatrix P π ϕ γ) θ⟫_ℝ
lemma markovBiasTerm_def {S : Type*} [Fintype S] {K : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin K))
    (γ α : ℝ) (θStar : EuclideanSpace ℝ (Fin K)) (P : Matrix S S ℝ) (π : S → ℝ) (s₀ s₁ : S) (θ :
      EuclideanSpace ℝ (Fin K)) : markovBiasTerm ϕ γ α θStar P π s₀ s₁ θ =
      2 * α * ⟪θ - θStar, (tdMatrix ϕ γ s₀ s₁ - steadyTDMatrix P π ϕ γ) θ⟫_ℝ := by rfl
/-- Bochner integrability of `markovBiasTerm` along `robustTDIter` on any finite measure space. -/
theorem integrable_markovBiasTerm_robustTDIter {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ α C : ℝ) (τMix T TBar : ℕ) (σ₁ ε :
      ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (P : Matrix S S ℝ) (π : S → ℝ) {s : ℕ → Ω → S}
    {rTilde : ℕ → Ω → ℝ} (hs : ∀ k, Measurable (s k)) (hrTilde : ∀ k, Measurable (rTilde k))
    (t : ℕ) : Integrable (fun ω ↦ markovBiasTerm ϕ γ α θStar P π (s t ω) (s (t + 1) ω)
      (robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ (fun k ↦ s k ω) (fun k ↦ rTilde k ω) t)) μ := by
  classical
  let θ_t ω := robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ (fun k ↦ s k ω) (fun k ↦ rTilde k ω) t
  have hθ_m := measurable_robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ hs hrTilde t
  obtain ⟨B, _, hB⟩ := exists_norm_robustTDIter_le ϕ γ α C τMix T TBar σ₁ ε θ₀ t
  let g (p : S × S) := tdMatrix ϕ γ p.1 p.2 - steadyTDMatrix P π ϕ γ
  have happ_m : Measurable (fun ω ↦ g (s t ω, s (t + 1) ω) (θ_t ω)) := by
    rw [show (fun ω ↦ g (s t ω, s (t + 1) ω) (θ_t ω)) = fun ω ↦ ∑ p : S × S,
        if (s t ω, s (t + 1) ω) = p then g p (θ_t ω) else 0 from funext fun ω ↦ by simp]
    exact Finset.measurable_sum .univ fun p _ ↦ .ite (((hs t).prodMk (hs (t + 1)))
      (measurableSet_singleton p)) ((g p).continuous.measurable.comp hθ_m) measurable_const
  refine int_abs_le (measurable_const.mul ((continuous_inner (𝕜 := ℝ)).measurable.comp
    ((hθ_m.sub_const θStar).prodMk happ_m))) (2 * |α| * (B + ‖θStar‖) * ((∑ p : S × S,
    ‖g p‖) * B)) fun ω ↦ ?_
  rw [markovBiasTerm_def, abs_mul, abs_mul, abs_of_nonneg two_pos.le]
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (θ_t ω - θStar) _).trans (mul_le_mul
    ((norm_sub_le _ θStar).trans (add_le_add_left (hB _ _) _)) ((ContinuousLinearMap.le_opNorm
      _ _).trans (mul_le_mul (single_le_sum (f := fun p ↦ ‖g p‖) (fun _ _ ↦ norm_nonneg _)
        (mem_univ (s t ω, s (t + 1) ω))) (hB _ _) (norm_nonneg _) (sum_nonneg fun _ _ ↦
          norm_nonneg _))) (norm_nonneg _) (by positivity))) (by positivity)).trans_eq (by ring)
/-- Deterministic pathwise one-step squared-error inequality for `Robust-TD` at `t ≥ TBar`. -/
theorem tdErrorSq_robustTDIter_succ_le {S : Type*} [Fintype S] {K : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat :
      IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    (R : S → ℝ) {γ α ω C σ₁ ε rBar ρ : ℝ} {τMix T TBar t : ℕ} (θ₀ : EuclideanSpace ℝ (Fin K))
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω) (hα : 0 < α)
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hσ₁_le : σ₁ ≤ instanceScale (tdFixedPoint P π ϕ R γ) θ₀ rBar ρ)
    (hThr_nonneg : 0 ≤ robustTDThreshold C K τMix T t σ₁ ε + σ₁) (hThr_le :
      robustTDThreshold C K τMix T t σ₁ ε ≤ 2 * C * Real.sqrt (K : ℝ) * σ₁) (s : ℕ → S)
    (rTilde : ℕ → ℝ) (ht : TBar ≤ t) :
    let β := ω * (1 - γ); let θStar := tdFixedPoint P π ϕ R γ
    let σ := instanceScale θStar θ₀ rBar ρ
    let θ := robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde
    let bHat := robustRewardVec ϕ C τMix T σ₁ ε s rTilde t
    tdErrorSq (θ (t + 1)) θStar ≤ (1 - α * β + 12 * α ^ 2) * tdErrorSq (θ t) θStar + (24 + 12 *
      (2 * C + 1) ^ 2) * α ^ 2 * (K : ℝ) * σ ^ 2 + (α / β) * ‖bHat - steadyTDRewardVec π ϕ R‖ ^ 2
      + markovBiasTerm ϕ γ α θStar P π (s t) (s (t + 1)) (θ t) := by
  intro β θStar σ θ bHat; have hβ_pos := mul_pos hω_pos (sub_pos.mpr hγ1)
  let A_t := tdMatrix ϕ γ (s t) (s (t + 1)); let b_bar := steadyTDRewardVec π ϕ R
  have hexp : tdErrorSq (θ (t + 1)) θStar = (tdErrorSq (θ t) θStar + 2 * α * ⟪θ t - θStar,
      steadyTDDirection P π ϕ R γ (θ t)⟫_ℝ) + α ^ 2 * ‖A_t (θ t) + bHat‖ ^ 2 + markovBiasTerm ϕ γ
      α θStar P π (s t) (s (t + 1)) (θ t) + 2 * α * ⟪θ t - θStar, bHat - b_bar⟫_ℝ := by
    have hsucc : θ (t + 1) = θ t + α • (A_t (θ t) + bHat) := by
      simpa [θ, bHat, A_t, robustTDDirection_def, smul_add] using
        robustTDIter_succ_of_ge ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde ht
    simp only [tdErrorSq_def, markovBiasTerm_def, steadyTDDirection_def]
    rw [hsucc, add_sub_right_comm, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hα, mul_pow, show A_t (θ t) + bHat = (steadyTDMatrix P π ϕ γ (θ t) + b_bar) +
        (A_t - steadyTDMatrix P π ϕ γ) (θ t) + (bHat - b_bar) by rw [sub_apply]; abel,
      inner_add_right, inner_add_right]; dsimp only [A_t, b_bar]; ring
  have h1 : tdErrorSq (θ t) θStar + 2 * α * ⟪θ t - θStar, steadyTDDirection P π ϕ R γ (θ t)⟫_ℝ ≤
      (1 - 2 * α * β) * tdErrorSq (θ t) θStar := by
    have hc := inner_steadyTDDirection_le_neg hP hπ_prob hπ_stat hγ0 hγ1.le hω
      (steadyTDDirection_tdFixedPoint hP hπ_prob hπ_stat R hγ0 hγ1 hω_pos hω) (θ t)
    simp only [tdErrorSq_def] at hc ⊢; nlinarith only [hc, hα]
  have h2 : α ^ 2 * ‖A_t (θ t) + bHat‖ ^ 2 ≤ 12 * α ^ 2 * tdErrorSq (θ t) θStar +
      (24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * K * σ ^ 2 := by
    have hK' : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    have hKsq : (1 : ℝ) ≤ Real.sqrt K := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hK')
    have hAx v : ‖A_t v‖ ≤ 2 * ‖v‖ := (A_t.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_tdMatrix_le_two hϕ hγ0 hγ1.le (s t) (s (t + 1)))
        (norm_nonneg v))
    have hnorm : ‖A_t (θ t) + bHat‖ ≤ 2 * ‖θ t - θStar‖ + 2 * σ + (2 * C + 1) * Real.sqrt K * σ
        := by
      have htri : ‖A_t (θ t) + bHat‖ ≤ ‖A_t (θ t - θStar)‖ + ‖A_t θStar‖ + ‖bHat‖ := by
        rw [show A_t (θ t) + bHat = A_t (θ t - θStar) + A_t θStar + bHat by rw [← map_add,
          sub_add_cancel]]; exact (norm_add_le _ bHat).trans (add_le_add_left (norm_add_le _ _) _)
      have hb := (norm_robustRewardVec_le_instanceScale (ϕ := ϕ) (s := s) (rTilde := rTilde)
        hThr_nonneg hThr_le hC hσ₁_le).trans (mul_le_mul_of_nonneg_right
        (by nlinarith only [hC, hKsq] : 2 * C * Real.sqrt K + 1 ≤ (2 * C + 1) * Real.sqrt K)
        (instanceScale_nonneg ..))
      linarith only [htri, hAx (θ t - θStar), (hAx θStar).trans (mul_le_mul_of_nonneg_left
        (norm_θStar_le_instanceScale θStar θ₀ rBar ρ) zero_le_two), hb]
    have h3sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (h3sq ..)
    rw [mul_pow ((2 * C + 1) * Real.sqrt K), mul_pow (2 * C + 1), Real.sq_sqrt (Nat.cast_nonneg K)]
      at hsq
    have hsum_bd : ‖A_t (θ t) + bHat‖ ^ 2 ≤ 12 * ‖θ t - θStar‖ ^ 2 +
        (24 + 12 * (2 * C + 1) ^ 2) * K * σ ^ 2 := by
      nlinarith only [hsq, le_mul_of_one_le_left (sq_nonneg σ) hK',
        (by positivity : (0 : ℝ) ≤ (2 * C + 1) ^ 2 * K * σ ^ 2)]
    rw [tdErrorSq_def]; exact (mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg α)).trans_eq (by ring)
  have h4 : 2 * α * ⟪θ t - θStar, bHat - b_bar⟫_ℝ ≤
      α * β * tdErrorSq (θ t) θStar + (α / β) * ‖bHat - b_bar‖ ^ 2 := by
    have hamgm : 2 * (‖θ t - θStar‖ * ‖bHat - b_bar‖) ≤ β * ‖θ t - θStar‖ ^ 2 +
        ‖bHat - b_bar‖ ^ 2 / β := le_of_mul_le_mul_left (by
      rw [mul_add, mul_div_cancel₀ _ hβ_pos.ne']
      nlinarith only [sq_nonneg (β * ‖θ t - θStar‖ - ‖bHat - b_bar‖)]) hβ_pos
    rw [tdErrorSq_def]
    exact (by nlinarith only [real_inner_le_norm (θ t - θStar) (bHat - b_bar), hα] :
      2 * α * ⟪θ t - θStar, bHat - b_bar⟫_ℝ ≤ α * (2 * (‖θ t - θStar‖ * ‖bHat - b_bar‖))).trans
      ((mul_le_mul_of_nonneg_left hamgm hα.le).trans_eq (by ring))
  linarith only [hexp, h1, h2, h4]
/-- One-step mean-square error recursion for `Robust-TD`. -/
theorem integral_tdErrorSq_succ_le {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat :
      IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {D : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x)) (hD_L2 : ∀ x, MemLp id 2
      (D x)) {R : S → ℝ} {rBar ρ : ℝ} (hrBar : 0 ≤ rBar) (hρ : 0 ≤ ρ) (hD_mean : ∀ x, ∫ r, r ∂(D
      x) = R x) (hR : ∀ x, |R x| ≤ rBar) (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) {c₁ : ℝ} (hc₁ : burnInConst
      ≤ c₁) {t : ℕ} (ht_ge : robustTDBurnIn c₁ (markovMixingTime P π) K T ≤ t) (ht_le : t ≤ T)
    {γ α ω : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω)
    (hα : 0 < α) (θ₀ : EuclideanSpace ℝ (Fin K)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : ℕ → Ω → S) (rClean : ℕ → Ω → ℝ) (W : ℕ → Ω → Bool) (rAdv :
      ℕ → Ω → ℝ) (hs_meas : ∀ k, Measurable (s k)) (hrClean_meas : ∀ k, Measurable (rClean k))
    (hW_meas : ∀ k, Measurable (W k)) (hrAdv_meas : ∀ k, Measurable (rAdv k)) (hIndep : IndepFun
      (fun ω ↦ (fun k : Fin (t + 1) ↦ s k.val ω, fun k : Fin (t + 1) ↦ rClean k.val ω)) (fun ω
      (k : Fin (t + 1)) ↦ W k.val ω) μ) (hW_law : μ.map (fun ω (k : Fin (t + 1)) ↦ W k.val ω) =
      Measure.pi (fun _ : Fin (t + 1) ↦ corruptionCoinMeasure ε)) (hXF_law : μ.map (fun ω ↦
      (fun k : Fin (t + 1) ↦ s k.val ω, fun k : Fin (t + 1) ↦ rClean k.val ω)) =
      markovPrefixLaw hP hπ_prob (t + 1) ⊗ₘ cleanProductKernel D (t + 1)) :
    let β := ω * (1 - γ); let θStar := tdFixedPoint P π ϕ R γ
    let σ := instanceScale θStar θ₀ rBar ρ
    let B_t := perturbationBoundBt
      adversarialPerturbConst ε K T (markovMixingTime P π) t (noiseScale rBar ρ)
    let θ := fun k ω ↦ robustTDIter ϕ γ α rumemUniversalConst (markovMixingTime P π) T
      (robustTDBurnIn c₁ (markovMixingTime P π) K T) (noiseScale rBar ρ) ε θ₀ (fun n ↦ s n ω)
      (fun n ↦ if W n ω then rAdv n ω else rClean n ω) k
    ∫ ω, tdErrorSq (θ (t + 1) ω) θStar ∂μ ≤ (1 - α * β + 12 * α ^ 2) * (∫ ω, tdErrorSq (θ t ω)
      θStar ∂μ) + (24 + 12 * (2 * rumemUniversalConst + 1) ^ 2) * α ^ 2 * (K : ℝ) * σ ^ 2 +
      (α / β) * B_t + ∫ ω, markovBiasTerm ϕ γ α θStar P π (s t ω) (s (t + 1) ω) (θ t ω) ∂μ := by
  intro β θStar σ B_t θ; let τM := markovMixingTime P π; let σ₁ := noiseScale rBar ρ
  let C := rumemUniversalConst; let TBar := robustTDBurnIn c₁ τM K T
  let rT n ω := if W n ω then rAdv n ω else rClean n ω
  have hC := hC0; have hσ₁ := noiseScale_nonneg rBar ρ
  have hτM1 := (markovMixingTime_spec_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat).1
  obtain ⟨_, hquad, _, _⟩ := burnIn_ineq hτM1 hK hT hc₁ ht_ge ht_le
  have hTnn := add_nonneg (robustTDThreshold_nonneg (τMix := τM) (T := T) (t := t) (ε := ε)
    hC hσ₁ hK (by omega)) hσ₁
  have hTle := robustTDThreshold_le_two_mul hC hσ₁ hK hT hτM1 (hle1 hε1) hquad
  have hrTm k : Measurable (rT k) := .ite ((hW_meas k) (measurableSet_singleton true))
    (hrAdv_meas k) (hrClean_meas k)
  have hdt := integrable_tdErrorSq_robustTDIter (μ := μ) ϕ γ α C τM T TBar σ₁ ε θ₀ θStar hs_meas
    hrTm; have hb := integrable_norm_robustRewardVec_sub_sq (μ := μ) ϕ C τM T σ₁ ε
    (steadyTDRewardVec π ϕ R) hs_meas hrTm t; have hM := integrable_markovBiasTerm_robustTDIter
    (μ := μ) ϕ γ α C τM T TBar σ₁ ε θ₀ θStar P π hs_meas hrTm t
  have hadd {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
      Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
  have h1 := (hdt t).const_mul (1 - α * β + 12 * α ^ 2)
  have h2 := integrable_const (μ := μ) ((24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * K * σ ^ 2)
  have h3 := hb.const_mul (α / β)
  have hmono := integral_mono (hdt (t + 1)) (hadd (hadd (hadd h1 h2) h3) hM) fun ω ↦
    tdErrorSq_robustTDIter_succ_le hP hπ_prob hπ_stat hϕ R θ₀ hγ0 hγ1 hω_pos hω hα hK hC
      (noiseScale_le_instanceScale θStar θ₀ rBar ρ) hTnn hTle (fun n ↦ s n ω) (fun n ↦ rT n ω)
      ht_ge
  rw [integral_add (hadd (hadd h1 h2) h3) hM, integral_add (hadd h1 h2) h3, integral_add h1 h2,
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_const_mul] at hmono
  have hb_int := integral_norm_robustRewardVec_sub_sq_le hP hMC hπ_prob hπ_stat hϕ hD_prob hD_L2
    hrBar hρ hD_mean hR hD_var hε0 hε1 hK hT hc₁ ht_ge ht_le s rClean W rAdv hs_meas hrClean_meas
    hW_meas hrAdv_meas hIndep hW_law hXF_law
  dsimp only [C] at hmono; dsimp only [B_t, perturbationBoundBt]
  linarith only [hmono, mul_le_mul_of_nonneg_left hb_int
    (div_nonneg hα.le (mul_pos hω_pos (sub_pos.mpr hγ1)).le)]
/-- Canonical-space specialization of `integral_tdErrorSq_succ_le` on `onlineHuberTDLaw`. -/
theorem integral_tdErrorSq_succ_le_onlineHuberTDLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob :
      IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ :
      IsNormalizedFeature ϕ) {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) (hD_L2 : ∀ x, MemLp id 2 (D x)) {R : S → ℝ}
    {rBar ρ : ℝ} (hrBar : 0 ≤ rBar) (hρ : 0 ≤ ρ) (hD_mean : ∀ x, ∫ r, r ∂(D x) = R x) (hR : ∀ x,
      |R x| ≤ rBar) (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 /
      2) {T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) {c₁ : ℝ} (hc₁ : burnInConst ≤ c₁) {t : ℕ} (ht_ge :
      robustTDBurnIn c₁ (markovMixingTime P π) K T ≤ t) (ht_le : t ≤ T) {γ α ω : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω) (hα : 0 < α) (θ₀ :
      EuclideanSpace ℝ (Fin K)) :
    let β := ω * (1 - γ); let θStar := tdFixedPoint P π ϕ R γ
    let σ := instanceScale θStar θ₀ rBar ρ
    let B_t := perturbationBoundBt
      adversarialPerturbConst ε K T (markovMixingTime P π) t (noiseScale rBar ρ)
    let μ := onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 (by linarith only [hε1] : ε ≤ 1)
    let θ := fun k ω ↦ robustTDIter ϕ γ α rumemUniversalConst (markovMixingTime P π) T
      (robustTDBurnIn c₁ (markovMixingTime P π) K T) (noiseScale rBar ρ) ε θ₀
      (trajState ω) (trajObsReward ω) k
    ∫ ω, tdErrorSq (θ (t + 1) ω) θStar ∂μ ≤ (1 - α * β + 12 * α ^ 2) * (∫ ω, tdErrorSq (θ t ω)
      θStar ∂μ) + (24 + 12 * (2 * rumemUniversalConst + 1) ^ 2) * α ^ 2 * (K : ℝ) * σ ^ 2 +
      (α / β) * B_t + ∫ ω, markovBiasTerm ϕ γ α θStar P π (trajState ω t)
      (trajState ω (t + 1)) (θ t ω) ∂μ :=
  integral_tdErrorSq_succ_le hP hMC hπ_prob hπ_stat hϕ hD_prob hD_L2 hrBar hρ hD_mean hR hD_var
    hε0 hε1 hK hT hc₁ ht_ge ht_le hγ0 hγ1 hω_pos hω hα θ₀ (flip trajState) (flip trajCleanReward)
    (flip trajCoin) (flip trajAdvReward) m_trajS m_trajC m_trajW m_trajA
    (indepFun_prefix_coin_onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 (hle1 hε1) (t + 1))
    (onlineHuberTDLaw_map_coin hP hπ_prob hD_prob hQ_prob hε0 (hle1 hε1) (t + 1))
    (onlineHuberTDLaw_map_state_cleanReward hP hπ_prob hD_prob hQ_prob hε0 (hle1 hε1) (t + 1))
end MainRecursion
end Papers.arxiv_2502_04662
