module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05819.VarianceExpectation

/-!
# General Asymptotic Upper Bound (Section 3, Theorem 3.1)

This module combines the pointwise error decomposition (`ErrorDecomp`) and expectation bounds
(`VarianceExpectation`) via Markov's inequality to establish the finite-sample tail probability
bound (`prob_sq_error_gt_le`) and Theorem 3.1 (,
`localPolyEstimator_sq_error_isBigOP` and `localPolyEstimator_sq_error_isBigOP_sSup`), giving
$|\hat{g}(x) - g(x)|^2 = \mathcal{O}_P(\mathrm{upperBoundRate})$ uniformly in $g$.

## Main declarations

* `Papers.arxiv_2504_05819.prob_sq_error_gt_le`: non-asymptotic finite-sample tail probability
  bound on $|\hat{g}(x) - g(x)|^2$, uniform in $g$.
* `Papers.arxiv_2504_05819.localPolyEstimator_sq_error_isBigOP`: Theorem 3.1,
  parametrized by any uniform bound `M_β` on $\|g^{(\beta)}(y; \cdot)\|$ over
  $\mathcal{N}(x, \delta)$.
* `Papers.arxiv_2504_05819.localPolyEstimator_sq_error_isBigOP_sSup`: exact supremum
  formulation of Theorem 3.1.

## Source correspondence

* Section 3 (`main.tex`, lines 246–277): `prob_sq_error_gt_le`,
  `localPolyEstimator_sq_error_isBigOP`, `localPolyEstimator_sq_error_isBigOP_sSup`.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset Matrix MatrixOrder

namespace Papers.arxiv_2504_05819

section UpperBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem four_terms_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) + 4 * d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg ((a + b) - (c + d))]

private theorem markov_real_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_int : Integrable Z P)
    (hZ_nonneg : ∀ ω, 0 ≤ Z ω) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < Z ω} ≤ (∫ ω, Z ω ∂P) / t := by
  have hsub : {ω | t < Z ω} ⊆ {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (Z ω)} := fun _ hω ↦
    ENNReal.ofReal_le_ofReal hω.le
  have hmarkov : ENNReal.ofReal t * P {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (Z ω)} ≤
      ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P :=
    MeasureTheory.mul_meas_ge_le_lintegral₀ (hZ_int.aemeasurable.ennreal_ofReal) (ENNReal.ofReal t)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hZ_int
    (Filter.Eventually.of_forall hZ_nonneg)] at hmarkov
  have hlint_nonneg : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg hZ_nonneg
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal hlint_nonneg,
    ← Measure.real_def] at hreal
  have hmeas_le :
      P.real {ω | t < Z ω} ≤ P.real {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (Z ω)} :=
    measureReal_mono hsub
  rw [le_div_iff₀ ht]
  have hprod :
      P.real {ω | t < Z ω} * t ≤ P.real {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (Z ω)} * t :=
    mul_le_mul_of_nonneg_right hmeas_le ht.le
  linarith [mul_comm t (P.real {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (Z ω)})]

private theorem prob_zero_of_nonneg_integral_le_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {Z : Ω → ℝ} (hZ_int : Integrable Z P)
    (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (hint_le : (∫ ω, Z ω ∂P) ≤ 0) :
    P.real {ω | 0 < Z ω} = 0 := by
  have hint_eq : (∫ ω, Z ω ∂P) = 0 := le_antisymm hint_le (integral_nonneg hZ_nonneg)
  have hae : Z =ᵐ[P] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg hZ_nonneg hZ_int).mp hint_eq
  have hnull : P {ω | 0 < Z ω} = 0 := by
    refine measure_mono_null ?_ hae
    intro ω hω hzero
    change 0 < Z ω at hω
    change Z ω = 0 at hzero
    linarith
  simp [Measure.real, hnull]

private theorem kappaDelta_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < (2 - δ ^ 2) / (1 - δ ^ 2) := by
  have h1 : 0 < 1 - δ ^ 2 := by nlinarith
  have h2 : 0 < 2 - δ ^ 2 := by nlinarith
  exact div_pos h2 h1

private theorem condCov_tail_nonneg [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J : ℕ) {δ : ℝ} (X₁ : Ω → H) (hX₁ : Measurable X₁) :
    0 ≤ ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ :=
  tsum_nonneg fun m ↦ by
    rw [inner_condCovOp_basis P x δ hX₁ φ (J + m)]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg (hX₁ (measurableSet_localBall x δ)) fun _ _ ↦ sq_nonneg _)

private theorem two_term_sqrt_balance {η κδ c₂ M_c₃ E_K nP : ℝ}
    (hη : 0 < η) (hκδ : 0 < κδ) (hc₂ : 0 < c₂) (hMc₃ : 0 < M_c₃)
    (hEK : 0 < E_K) (hnP : 0 < nP) :
    let α := Real.sqrt (η * κδ * c₂ / 8) * E_K / (M_c₃ * nP)
    (κδ * c₂ * E_K / nP) / α =
      2 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η ∧
    8 * α * (nP * M_c₃ ^ 2) / (η * E_K) =
      2 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η := by
  intro α
  have hα : 0 < α := by dsimp [α]; positivity
  have hrhs : 0 < 2 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η := by positivity
  have hsq_rhs : (2 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η) ^ 2 =
      8 * κδ * c₂ * M_c₃ ^ 2 / η := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hη.le]
    ring
  have hsq_a : (Real.sqrt (η * κδ * c₂ / 8)) ^ 2 = η * κδ * c₂ / 8 :=
    Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · have hlhs : 0 < (κδ * c₂ * E_K / nP) / α := by positivity
    refine (sq_eq_sq₀ hlhs.le hrhs.le).mp ?_
    rw [hsq_rhs]
    dsimp only [α]
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, hsq_a]
    field_simp [hnP.ne', hEK.ne', hMc₃.ne', hη.ne', hκδ.ne', hc₂.ne']
  · have hlhs : 0 < 8 * α * (nP * M_c₃ ^ 2) / (η * E_K) := by positivity
    refine (sq_eq_sq₀ hlhs.le hrhs.le).mp ?_
    rw [hsq_rhs]
    dsimp only [α]
    rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, hsq_a]
    field_simp [hnP.ne', hEK.ne', hMc₃.ne', hη.ne', hκδ.ne', hc₂.ne']

private theorem prob_Z1_gt_le [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) {J K β n : ℕ}
    (hJ : 2 ≤ J) (hK : 1 ≤ K) (hβK : β ≤ K) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ)
    (hnorm_meas : Measurable normLam)
    (hnorm_zero : ∀ v, normLam v = 0 → v = 0)
    {c₁ c₂ σ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (X : Fin n → Ω → H) (X₁ : Ω → H) (ε : Fin n → Ω → ℝ)
    (hX : ∀ j : Fin n, Measurable (X j)) (hX₁ : Measurable X₁)
    (hident : ∀ j : Fin n, IdentDistrib (X j) X₁ P P)
    (hindep : Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P)
    (hcond : HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂)
    (hM_pd : (popDesignMatrix P x φ J K δ X₁).PosDef)
    (hball : 0 < P.real (X₁ ⁻¹' localBall x δ))
    (hε_int : ∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P)
    (hε_uncorr : ∀ j j' : Fin n, j ≠ j' →
      P[fun ω ↦ ε j ω * ε j' ω |
        ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] =ᵐ[P] 0)
    (hε_var : ∀ j : Fin n,
      P[fun ω ↦ (ε j ω) ^ 2 |
        ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (g : H → ℝ) (M_β : ℝ) {η : ℝ} (hη : 0 < η) :
    P.real {ω | (η / 2) * upperBoundRate P g x φ J K β n δ c₁ σ M_β X₁ <
        4 * ((biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 +
          (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2)} ≤
      8 * ((2 - δ ^ 2) / (1 - δ ^ 2)) * c₂ / η := by
  have hκδ_pos : 0 < (2 - δ ^ 2) / (1 - δ ^ 2) := kappaDelta_pos hδ0 hδ1
  set κδ : ℝ := (2 - δ ^ 2) / (1 - δ ^ 2)
  set e0 := zeroIndexVec J K hK
  let q0 : Ω → ℝ := fun ω ↦ dotProduct e0
    ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ e0)
  obtain ⟨hq0_int, hq0_exp_le⟩ := expected_designInv_zero_le P x φ hJ hK hn hδ0 hδ1
    normLam hnorm_meas hnorm_zero hc₁ hc₂ X X₁ hX hX₁ hident hindep hcond hM_pd hball
  set S_bias : ℝ := ∑ d ∈ Finset.range β,
    (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2
  set S_smooth : ℝ := δ ^ (2 * β) * M_β ^ 2 / ((β.factorial : ℝ) ^ 2)
  set S_cov : ℝ := ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ
  set E_K : ℝ := Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1))
  set R_rate : ℝ := upperBoundRate P g x φ J K β n δ c₁ σ M_β X₁
  have hS_bias_nonneg : 0 ≤ S_bias := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_smooth_nonneg : 0 ≤ S_smooth := by positivity
  have hS_cov_nonneg : 0 ≤ S_cov := condCov_tail_nonneg P x φ J X₁ hX₁
  have hE_K_pos : 0 < E_K := by
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
    positivity
  have hR_rate_eq : R_rate =
      E_K * ((σ ^ 2 + S_bias) / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) +
        S_smooth + S_cov) := upperBoundRate_def P g x φ J K β n δ c₁ σ M_β X₁
  have hR_rate_nonneg : 0 ≤ R_rate := by
    rw [hR_rate_eq]
    exact mul_nonneg hE_K_pos.le (by positivity)
  let B1 : Ω → ℝ := fun ω ↦ biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β
  let V : Ω → ℝ := fun ω ↦ varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)
  let Z1 : Ω → ℝ := fun ω ↦ 4 * (B1 ω ^ 2 + V ω ^ 2)
  have hB1_meas : Measurable B1 := by
    dsimp only [B1]
    simp_rw [biasRegTerm_def]
    refine Measurable.neg (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun k' _ ↦
      (measurable_designInv_entry x φ J K δ X hX k k').mul measurable_const
  have hB1_pt : ∀ ω, B1 ω ^ 2 ≤ q0 ω * S_bias := fun ω ↦
    biasRegTerm_sq_le g x φ J K hK δ (fun j ↦ X j ω) hβK
  have hB1_sq_int : Integrable (fun ω ↦ B1 ω ^ 2) P := by
    refine (hq0_int.mul_const S_bias).mono' (hB1_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hB1_pt ω
  have hV_sq_int : Integrable (fun ω ↦ V ω ^ 2) P :=
    integrable_varianceTerm_sq P x φ J K hK δ X ε hX hε_int
  have hZ1_int : Integrable Z1 P := (hB1_sq_int.add hV_sq_int).const_mul 4
  have hZ1_nonneg : ∀ ω, 0 ≤ Z1 ω := fun ω ↦ by dsimp [Z1]; positivity
  have hV_exp_le :=
    expected_varianceTerm_sq_le P x φ J K hK δ X ε σ hX hε_int hε_uncorr hε_var
  have hZ1_exp_le : (∫ ω, Z1 ω ∂P) ≤ 4 * (κδ * c₂ * R_rate) := by
    have hint_B1 : (∫ ω, B1 ω ^ 2 ∂P) ≤ S_bias * ∫ ω, q0 ω ∂P := by
      calc
        (∫ ω, B1 ω ^ 2 ∂P) ≤ ∫ ω, q0 ω * S_bias ∂P :=
          integral_mono hB1_sq_int (hq0_int.mul_const S_bias) hB1_pt
        _ = S_bias * ∫ ω, q0 ω ∂P := by rw [integral_mul_const, mul_comm]
    have hsum_le : (∫ ω, B1 ω ^ 2 ∂P) + (∫ ω, V ω ^ 2 ∂P) ≤
        (S_bias + σ ^ 2) * ∫ ω, q0 ω ∂P := by
      have hv1 : (∫ ω, V ω ^ 2 ∂P) ≤ σ ^ 2 * ∫ ω, q0 ω ∂P := hV_exp_le
      linarith only [hint_B1, hv1]
    have hcoeff_nonneg : 0 ≤ S_bias + σ ^ 2 := by positivity
    have hrate_step :
        (S_bias + σ ^ 2) * (κδ * c₂ * E_K / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ))) ≤
        κδ * c₂ * R_rate := by
      have hdiv_le :
          (S_bias + σ ^ 2) / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) ≤
          (σ ^ 2 + S_bias) / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) + S_smooth + S_cov := by
        rw [add_comm S_bias (σ ^ 2)]
        linarith only [hS_smooth_nonneg, hS_cov_nonneg]
      calc
        (S_bias + σ ^ 2) * (κδ * c₂ * E_K / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)))
          = (κδ * c₂) * (E_K * ((S_bias + σ ^ 2) / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)))) := by
              ring
        _ ≤ (κδ * c₂) * (E_K * ((σ ^ 2 + S_bias) / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) +
              S_smooth + S_cov)) := by gcongr
        _ = κδ * c₂ * R_rate := by rw [hR_rate_eq]
    have hint_Z1 : (∫ ω, Z1 ω ∂P) = 4 * ((∫ ω, B1 ω ^ 2 ∂P) + ∫ ω, V ω ^ 2 ∂P) := by
      dsimp [Z1]
      rw [integral_const_mul, integral_add hB1_sq_int hV_sq_int]
    have hstep1 : (S_bias + σ ^ 2) * ∫ ω, q0 ω ∂P ≤
        (S_bias + σ ^ 2) * (κδ * c₂ * E_K / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ))) :=
      mul_le_mul_of_nonneg_left hq0_exp_le hcoeff_nonneg
    linarith only [hint_Z1, hsum_le, hstep1, hrate_step]
  rcases eq_or_lt_of_le hR_rate_nonneg with hR0 | hRpos
  · rw [← hR0, mul_zero]
    rw [prob_zero_of_nonneg_integral_le_zero P hZ1_int hZ1_nonneg
      (by rw [← hR0] at hZ1_exp_le; linarith only [hZ1_exp_le])]
    positivity
  · have ht1 : 0 < (η / 2) * R_rate := by positivity
    have hm1 := markov_real_lt P hZ1_int hZ1_nonneg ht1
    have hdiv1 : (∫ ω, Z1 ω ∂P) / ((η / 2) * R_rate) ≤
        (4 * (κδ * c₂ * R_rate)) / ((η / 2) * R_rate) :=
      div_le_div_of_nonneg_right hZ1_exp_le ht1.le
    have hsimp1 : (4 * (κδ * c₂ * R_rate)) / ((η / 2) * R_rate) = 8 * κδ * c₂ / η := by
      field_simp [hη.ne', hRpos.ne']
      norm_num
    exact hm1.trans (hdiv1.trans_eq hsimp1)

private theorem prob_Z2_gt_le [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) {J K β n : ℕ}
    (hJ : 2 ≤ J) (hK : 1 ≤ K) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ)
    (hnorm_meas : Measurable normLam)
    (hnorm_zero : ∀ v, normLam v = 0 → v = 0)
    {c₁ c₂ c₃ σ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (X : Fin n → Ω → H) (X₁ : Ω → H)
    (hX : ∀ j : Fin n, Measurable (X j)) (hX₁ : Measurable X₁)
    (hident : ∀ j : Fin n, IdentDistrib (X j) X₁ P P)
    (hindep : Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P)
    (hcond : HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂)
    (hM_pd : (popDesignMatrix P x φ J K δ X₁).PosDef)
    (hball : 0 < P.real (X₁ ⁻¹' localBall x δ))
    (g : H → ℝ) {M_β : ℝ} (hM_nonneg : 0 ≤ M_β)
    (hg_cd : ∀ z ∈ localBall x δ, ContDiffAt ℝ β g z)
    (hM_bound : ∀ y ∈ localBall x δ, ‖iteratedFDeriv ℝ β g y‖ ≤ M_β)
    (hB2cond : ∑ k ∈ Finset.Ico 1 β,
      δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖ ≤ c₃)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | (η / 2) * upperBoundRate P g x φ J K β n δ c₁ σ M_β X₁ <
        4 * ((biasDimTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 +
          (biasSmoothTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2)} ≤
      4 * Real.sqrt 2 * Real.sqrt (((2 - δ ^ 2) / (1 - δ ^ 2)) * c₂) * max 1 c₃ /
        Real.sqrt η := by
  have hκδ_pos : 0 < (2 - δ ^ 2) / (1 - δ ^ 2) := kappaDelta_pos hδ0 hδ1
  set κδ : ℝ := (2 - δ ^ 2) / (1 - δ ^ 2)
  set e0 := zeroIndexVec J K hK
  let q0 : Ω → ℝ := fun ω ↦ dotProduct e0
    ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ e0)
  have hq0_nonneg : ∀ ω, 0 ≤ q0 ω := fun ω ↦ by
    have h0 := (designMatrix_add_tikhonovMatrix_posDef x φ J K δ
      (fun i ↦ X i ω)).inv.posSemidef.dotProduct_mulVec_nonneg e0
    simpa [q0] using h0
  obtain ⟨hq0_int, hq0_exp_le⟩ := expected_designInv_zero_le P x φ hJ hK hn hδ0 hδ1
    normLam hnorm_meas hnorm_zero hc₁ hc₂ X X₁ hX hX₁ hident hindep hcond hM_pd hball
  set S_bias : ℝ := ∑ d ∈ Finset.range β,
    (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2
  set S_smooth : ℝ := δ ^ (2 * β) * M_β ^ 2 / ((β.factorial : ℝ) ^ 2)
  set S_cov : ℝ := ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ
  set E_K : ℝ := Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1))
  set R_rate : ℝ := upperBoundRate P g x φ J K β n δ c₁ σ M_β X₁
  have hS_bias_nonneg : 0 ≤ S_bias := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_smooth_nonneg : 0 ≤ S_smooth := by positivity
  have hS_cov_nonneg : 0 ≤ S_cov := condCov_tail_nonneg P x φ J X₁ hX₁
  have hE_K_pos : 0 < E_K := by
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
    positivity
  have hR_rate_eq : R_rate =
      E_K * ((σ ^ 2 + S_bias) / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) +
        S_smooth + S_cov) := upperBoundRate_def P g x φ J K β n δ c₁ σ M_β X₁
  have hR_rate_nonneg : 0 ≤ R_rate := by
    rw [hR_rate_eq]
    exact mul_nonneg hE_K_pos.le (by positivity)
  let N_ball : Ω → ℝ := fun ω ↦
    ∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω)
  let T_tail : Ω → ℝ := fun ω ↦
    ∑ j : Fin n, (localBall x δ).indicator
      (fun _ ↦ ∑' m : ℕ, ⟪X j ω - x, φ (J + m)⟫_ℝ ^ 2) (X j ω)
  let W_bias : Ω → ℝ := fun ω ↦ c₃ ^ 2 * T_tail ω + S_smooth * N_ball ω
  let Z2 : Ω → ℝ := fun ω ↦ 4 * ((biasDimTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 +
    (biasSmoothTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2)
  have hB23_pt : ∀ ω, (biasDimTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 +
      (biasSmoothTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 ≤ q0 ω * W_bias ω := by
    intro ω
    have hb2 := biasDimTerm_sq_le g x φ J K hK (fun j ↦ X j ω)
      ((hg_cd x (self_mem_localBall hδ0.le)).of_le (Nat.cast_le.mpr (Nat.sub_le β 1)))
      hc₃ hB2cond
    have hb3 := biasSmoothTerm_sq_le_indicator g x φ J K hK hδ0 (fun j ↦ X j ω)
      hg_cd hM_nonneg hM_bound
    have hs3 : (δ ^ β / (β.factorial : ℝ) * M_β) ^ 2 = S_smooth := by
      dsimp only [S_smooth]
      rw [mul_pow, div_pow, ← pow_mul, mul_comm β 2]
      ring
    rw [hs3] at hb3
    change _ ≤ q0 ω * (c₃ ^ 2 * T_tail ω) at hb2
    change _ ≤ q0 ω * (N_ball ω * S_smooth) at hb3
    have hlin : q0 ω * (c₃ ^ 2 * T_tail ω) + q0 ω * (N_ball ω * S_smooth) = q0 ω * W_bias ω := by
      dsimp only [W_bias]; ring
    linarith only [hb2, hb3, hlin]
  have hN_ball_int_and_exp :
      Integrable N_ball P ∧ (∫ ω, N_ball ω ∂P) = (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) := by
    have hterm_int : ∀ j : Fin n,
        Integrable (fun ω ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω)) P := by
      intro j
      have hind_eq : (fun ω ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω)) =
          (X j ⁻¹' localBall x δ).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : X j ω ∈ localBall x δ <;> simp [hω]
      rw [hind_eq]
      exact (integrableOn_const (hs := measure_ne_top P _)).integrable_indicator
        (hX j (measurableSet_localBall x δ))
    have hterm_exp : ∀ j : Fin n,
        (∫ ω, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω) ∂P) =
          P.real (X₁ ⁻¹' localBall x δ) := by
      intro j
      have hid := ((hident j).comp
        ((measurable_const (a := (1 : ℝ))).indicator (measurableSet_localBall x δ))).integral_eq
      have hind_eq : (((localBall x δ).indicator (fun _ ↦ (1 : ℝ))) ∘ X₁) =
          (X₁ ⁻¹' localBall x δ).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : X₁ ω ∈ localBall x δ <;> simp [hω]
      refine hid.trans ?_
      rw [hind_eq, MeasureTheory.integral_indicator_const (1 : ℝ)
        (hX₁ (measurableSet_localBall x δ)), smul_eq_mul, mul_one]
    refine ⟨MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int j, ?_⟩
    dsimp [N_ball]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hterm_int j]
    simp [hterm_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT_tail_int_and_exp :
      Integrable T_tail P ∧
        (∫ ω, T_tail ω ∂P) = (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) * S_cov := by
    obtain ⟨h1_int, h1_exp⟩ := tail_sq_sum_integrable_and_integral P x φ J X₁ hX₁
    let f_tail : H → ℝ := fun y ↦
      (localBall x δ).indicator (fun _ ↦ ∑' m : ℕ, ⟪y - x, φ (J + m)⟫_ℝ ^ 2) y
    have hf_meas : Measurable f_tail :=
      (tail_sq_sum_measurable x φ J).indicator (measurableSet_localBall x δ)
    have hterm_int : ∀ j : Fin n, Integrable (fun ω ↦ f_tail (X j ω)) P := fun j ↦
      (((hident j).comp hf_meas).integrable_iff).mpr h1_int
    have hterm_exp : ∀ j : Fin n, (∫ ω, f_tail (X j ω) ∂P) =
        P.real (X₁ ⁻¹' localBall x δ) * S_cov := fun j ↦
      (((hident j).comp hf_meas).integral_eq).trans h1_exp
    refine ⟨MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int j, ?_⟩
    dsimp [T_tail]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hterm_int j]
    simp only [hterm_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hW_int : Integrable W_bias P :=
    (hT_tail_int_and_exp.1.const_mul (c₃ ^ 2)).add (hN_ball_int_and_exp.1.const_mul S_smooth)
  have hW_nonneg : ∀ ω, 0 ≤ W_bias ω := by
    intro ω
    dsimp [W_bias, T_tail, N_ball]
    have h1 : 0 ≤ ∑ j : Fin n, (localBall x δ).indicator
        (fun _ ↦ ∑' m : ℕ, ⟪X j ω - x, φ (J + m)⟫_ℝ ^ 2) (X j ω) :=
      Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) _
    have h2 : 0 ≤ ∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω) :=
      Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    positivity
  set M_c₃ : ℝ := max 1 c₃
  have hMc₃_pos : 0 < M_c₃ := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₃)
  have hW_exp_le : (∫ ω, W_bias ω ∂P) ≤
      (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) * M_c₃ ^ 2 * (R_rate / E_K) := by
    have hW_eq : (∫ ω, W_bias ω ∂P) =
        (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) * (c₃ ^ 2 * S_cov + S_smooth) := by
      dsimp [W_bias]
      rw [integral_add (hT_tail_int_and_exp.1.const_mul _) (hN_ball_int_and_exp.1.const_mul _),
        integral_const_mul, integral_const_mul, hT_tail_int_and_exp.2, hN_ball_int_and_exp.2]
      ring
    have hc3_sq_le : c₃ ^ 2 ≤ M_c₃ ^ 2 :=
      pow_le_pow_left₀ hc₃ (le_max_right 1 c₃) 2
    have h1_le : 1 ≤ M_c₃ ^ 2 := by
      have : (1 : ℝ) ^ 2 ≤ M_c₃ ^ 2 := pow_le_pow_left₀ zero_le_one (le_max_left 1 c₃) 2
      linarith only [this]
    have hcomb_le : c₃ ^ 2 * S_cov + S_smooth ≤ M_c₃ ^ 2 * (R_rate / E_K) := by
      have hR_div : R_rate / E_K =
          (σ ^ 2 + S_bias) / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) + S_smooth + S_cov := by
        rw [hR_rate_eq]
        field_simp [hE_K_pos.ne']
      have hsc_le : S_cov + S_smooth ≤ R_rate / E_K := by
        rw [hR_div]
        have : 0 ≤ (σ ^ 2 + S_bias) / ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) := by positivity
        linarith only [this]
      calc
        c₃ ^ 2 * S_cov + S_smooth ≤ M_c₃ ^ 2 * S_cov + M_c₃ ^ 2 * S_smooth := by nlinarith
        _ = M_c₃ ^ 2 * (S_cov + S_smooth) := by ring
        _ ≤ M_c₃ ^ 2 * (R_rate / E_K) := mul_le_mul_of_nonneg_left hsc_le (sq_nonneg _)
    rw [hW_eq]
    have hnp_nonneg : 0 ≤ (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) := by positivity
    calc
      (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) * (c₃ ^ 2 * S_cov + S_smooth)
        ≤ (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) * (M_c₃ ^ 2 * (R_rate / E_K)) :=
          mul_le_mul_of_nonneg_left hcomb_le hnp_nonneg
      _ = (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) * M_c₃ ^ 2 * (R_rate / E_K) := by ring
  rcases eq_or_lt_of_le hR_rate_nonneg with hR0 | hRpos
  · have hW_exp0 : (∫ ω, W_bias ω ∂P) ≤ 0 := by
      calc
        (∫ ω, W_bias ω ∂P) ≤ (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ) * M_c₃ ^ 2 * (R_rate / E_K) :=
          hW_exp_le
        _ = 0 := by rw [← hR0]; simp
    have hW_ae0 : W_bias =ᵐ[P] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg hW_nonneg hW_int).mp
        (le_antisymm hW_exp0 (integral_nonneg hW_nonneg))
    have hnull : P {ω | (η / 2) * R_rate < Z2 ω} = 0 := by
      refine measure_mono_null ?_ hW_ae0
      intro ω hω hW0
      change (η / 2) * R_rate < Z2 ω at hω
      change W_bias ω = 0 at hW0
      have hB0 : Z2 ω ≤ 0 := by
        dsimp [Z2]
        have := hB23_pt ω
        rw [hW0, mul_zero] at this
        linarith only [this]
      rw [← hR0, mul_zero] at hω
      linarith only [hω, hB0]
    rw [Measure.real, hnull]
    simp only [ENNReal.toReal_zero]
    positivity
  · set nP : ℝ := (n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)
    have hnP_pos : 0 < nP := by positivity
    set α : ℝ := Real.sqrt (η * κδ * c₂ / 8) * E_K / (M_c₃ * nP)
    have hα_pos : 0 < α := by positivity
    obtain ⟨hbal1, hbal2⟩ := two_term_sqrt_balance hη hκδ_pos hc₂ hMc₃_pos hE_K_pos hnP_pos
    have hsub_split : {ω | (η / 2) * R_rate < Z2 ω} ⊆
        {ω | α < q0 ω} ∪ {ω | (η / 2) * R_rate < 4 * α * W_bias ω} := by
      intro ω hω
      change (η / 2) * R_rate < Z2 ω at hω
      by_cases hq : α < q0 ω
      · exact Or.inl hq
      · push Not at hq
        refine Or.inr ?_
        have hZ2_le : Z2 ω ≤ 4 * (q0 ω * W_bias ω) := by
          dsimp [Z2]
          exact mul_le_mul_of_nonneg_left (hB23_pt ω) (by norm_num)
        have hle1 : Z2 ω ≤ 4 * α * W_bias ω := by
          have hmul : q0 ω * W_bias ω ≤ α * W_bias ω :=
            mul_le_mul_of_nonneg_right hq (hW_nonneg ω)
          linarith only [hZ2_le, hmul]
        exact lt_of_lt_of_le hω hle1
    have hunion : P.real {ω | (η / 2) * R_rate < Z2 ω} ≤
        P.real {ω | α < q0 ω} + P.real {ω | (η / 2) * R_rate < 4 * α * W_bias ω} :=
      (measureReal_mono hsub_split).trans (measureReal_union_le _ _)
    have hp_q0 : P.real {ω | α < q0 ω} ≤
        2 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η :=
      (markov_real_lt P hq0_int hq0_nonneg hα_pos).trans
        ((div_le_div_of_nonneg_right hq0_exp_le hα_pos.le).trans_eq hbal1)
    have hp_W : P.real {ω | (η / 2) * R_rate < 4 * α * W_bias ω} ≤
        2 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η := by
      have ht2 : 0 < (η / 2) * R_rate := by positivity
      have hm := markov_real_lt P (hW_int.const_mul (4 * α))
        (fun ω ↦ mul_nonneg (by positivity) (hW_nonneg ω)) ht2
      rw [integral_const_mul] at hm
      have hd : 4 * α * (∫ ω, W_bias ω ∂P) / ((η / 2) * R_rate) ≤
          4 * α * (nP * M_c₃ ^ 2 * (R_rate / E_K)) / ((η / 2) * R_rate) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW_exp_le (by positivity)) ht2.le
      have hcancel : 4 * α * (nP * M_c₃ ^ 2 * (R_rate / E_K)) / ((η / 2) * R_rate) =
          8 * α * (nP * M_c₃ ^ 2) / (η * E_K) := by
        field_simp [hE_K_pos.ne', hRpos.ne', hη.ne']
        ring
      exact hm.trans (hd.trans_eq (hcancel.trans hbal2))
    have hsum_bound : P.real {ω | (η / 2) * R_rate < Z2 ω} ≤
        4 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η := by
      have hr : 2 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η +
          2 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η =
          4 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * M_c₃ / Real.sqrt η := by ring
      linarith only [hunion, hp_q0, hp_W, hr]
    exact hsum_bound

/-- Finite-sample tail probability bound for $|\hat{g}(x) - g(x)|^2$, with explicit constants
independent of $g$, $n$, $J$, $K$, $\beta$, and $\sigma$. -/
theorem prob_sq_error_gt_le [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) {J K β n : ℕ}
    (hJ : 2 ≤ J) (hK : 1 ≤ K) (hβ : 1 ≤ β) (hβK : β ≤ K) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ)
    (hnorm_meas : Measurable normLam)
    (hnorm_zero : ∀ v, normLam v = 0 → v = 0)
    {c₁ c₂ c₃ σ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (X : Fin n → Ω → H) (X₁ : Ω → H) (Y ε : Fin n → Ω → ℝ)
    (hX : ∀ j : Fin n, Measurable (X j)) (hX₁ : Measurable X₁)
    (hident : ∀ j : Fin n, IdentDistrib (X j) X₁ P P)
    (hindep : Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P)
    (hcond : HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂)
    (hM_pd : (popDesignMatrix P x φ J K δ X₁).PosDef)
    (hball : 0 < P.real (X₁ ⁻¹' localBall x δ))
    (hε_int : ∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P)
    (hε_uncorr : ∀ j j' : Fin n, j ≠ j' →
      P[fun ω ↦ ε j ω * ε j' ω |
        ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] =ᵐ[P] 0)
    (hε_var : ∀ j : Fin n,
      P[fun ω ↦ (ε j ω) ^ 2 |
        ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (g : H → ℝ) {M_β : ℝ} (hM_nonneg : 0 ≤ M_β)
    (hmodel : ∀ j : Fin n, ∀ ω, Y j ω = g (X j ω) + ε j ω)
    (hg_cd : ∀ z ∈ localBall x δ, ContDiffAt ℝ β g z)
    (hM_bound : ∀ y ∈ localBall x δ, ‖iteratedFDeriv ℝ β g y‖ ≤ M_β)
    (hB2cond : ∑ k ∈ Finset.Ico 1 β,
      δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖ ≤ c₃)
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | η * upperBoundRate P g x φ J K β n δ c₁ σ M_β X₁ <
        (localPolyEstimator x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} ≤
      8 * ((2 - δ ^ 2) / (1 - δ ^ 2)) * c₂ / η +
        4 * Real.sqrt 2 * Real.sqrt (((2 - δ ^ 2) / (1 - δ ^ 2)) * c₂) * max 1 c₃ /
          Real.sqrt η := by
  have hp1 := prob_Z1_gt_le P x φ hJ hK hβK hn hδ0 hδ1 normLam hnorm_meas hnorm_zero
    hc₁ hc₂ X X₁ ε hX hX₁ hident hindep hcond hM_pd hball
    hε_int hε_uncorr hε_var g M_β hη
  have hp2 := prob_Z2_gt_le P x φ hJ hK hn hδ0 hδ1 normLam hnorm_meas hnorm_zero
    hc₁ hc₂ hc₃ (σ := σ) X X₁ hX hX₁ hident hindep hcond hM_pd hball
    g hM_nonneg hg_cd hM_bound hB2cond hη
  set R := upperBoundRate P g x φ J K β n δ c₁ σ M_β X₁
  have hsub_tot :
      {ω | η * R <
        (localPolyEstimator x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} ⊆
      {ω | (η / 2) * R <
        4 * ((biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 +
          (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2)} ∪
      {ω | (η / 2) * R <
        4 * ((biasDimTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 +
          (biasSmoothTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2)} := by
    intro ω hω
    by_cases h1 : (η / 2) * R <
        4 * ((biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 +
          (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2)
    · exact Or.inl h1
    · push Not at h1
      refine Or.inr ?_
      have hd := localPolyEstimator_sub_eq_decomp g x φ J K hK hβ hβK δ
        (fun j ↦ X j ω) (fun j ↦ Y j ω) (fun j ↦ ε j ω) (fun j ↦ hmodel j ω)
      have h4 := four_terms_sq_le
        (biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β)
        (biasDimTerm g x φ J K hK δ (fun j ↦ X j ω) β)
        (biasSmoothTerm g x φ J K hK δ (fun j ↦ X j ω) β)
        (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω))
      rw [mem_ofPred_eq, hd] at hω
      rw [mem_ofPred_eq]
      linarith only [hω, h1, h4]
  have hunion_tot := (measureReal_mono hsub_tot).trans (measureReal_union_le (μ := P) _ _)
  linarith only [hunion_tot, hp1, hp2]

/-- Theorem 3.1: General asymptotic upper bound
$|\hat{g}(x) - g(x)|^2 = \mathcal{O}_P(\mathrm{upperBoundRate})$, uniform in $g$ (as well as
in $n \ge 1$, $J \ge 2$, $K \ge 1$, and $1 \le \beta \le K$). -/
theorem localPolyEstimator_sq_error_isBigOP [CompleteSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c₁ c₂ c₃ σ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (X₁ : Ω → H) (hX₁ : Measurable X₁)
    (hball : 0 < P.real (X₁ ⁻¹' localBall x δ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {J K β n : ℕ} (hJ : 2 ≤ J) (hK : 1 ≤ K) (hβ : 1 ≤ β) (hβK : β ≤ K) (hn : 1 ≤ n)
        (normLam : EuclideanSpace ℝ (Fin J) → ℝ),
        Measurable normLam →
        (∀ v, normLam v = 0 → v = 0) →
        ∀ (X : Fin n → Ω → H) (Y ε : Fin n → Ω → ℝ),
        (∀ j : Fin n, Measurable (X j)) →
        (∀ j : Fin n, IdentDistrib (X j) X₁ P P) →
        (Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P) →
        HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂ →
        (popDesignMatrix P x φ J K δ X₁).PosDef →
        (∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P) →
        (∀ j j' : Fin n, j ≠ j' →
          P[fun ω ↦ ε j ω * ε j' ω |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] =ᵐ[P] 0) →
        (∀ j : Fin n,
          P[fun ω ↦ (ε j ω) ^ 2 |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] ≤ᵐ[P] fun _ ↦ σ ^ 2) →
        ∀ (g : H → ℝ) {M_β : ℝ},
        0 ≤ M_β →
        (∀ j : Fin n, ∀ ω, Y j ω = g (X j ω) + ε j ω) →
        (∀ z ∈ localBall x δ, ContDiffAt ℝ β g z) →
        (∀ y ∈ localBall x δ, ‖iteratedFDeriv ℝ β g y‖ ≤ M_β) →
        (∑ k ∈ Finset.Ico 1 β,
          δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖ ≤ c₃) →
        P.real {ω | η * upperBoundRate P g x φ J K β n δ c₁ σ M_β X₁ <
          (localPolyEstimator x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} < ε₀ := by
  have hκδ_pos : 0 < (2 - δ ^ 2) / (1 - δ ^ 2) := kappaDelta_pos hδ0 hδ1
  set κδ : ℝ := (2 - δ ^ 2) / (1 - δ ^ 2)
  set A₁ : ℝ := 8 * κδ * c₂
  set A₂ : ℝ := 4 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * max 1 c₃
  have hA₁_nonneg : 0 ≤ A₁ := by positivity
  set η : ℝ := max 1 (((A₁ + A₂) / (ε₀ / 2)) ^ 2)
  have hη_ge_one : 1 ≤ η := le_max_left 1 _
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη_ge_one
  refine ⟨η, hη_pos, ?_⟩
  intro J K β n hJ hK hβ hβK hn normLam hnorm_meas hnorm_zero
    X Y ε hX hident hindep hcond hM_pd
    hε_int hε_uncorr hε_var g M_β hM_nonneg hmodel hg_cd hM_bound hB2cond
  have hp := prob_sq_error_gt_le P x φ hJ hK hβ hβK hn hδ0 hδ1
    normLam hnorm_meas hnorm_zero hc₁ hc₂ hc₃ X X₁ Y ε hX hX₁ hident hindep hcond hM_pd
    hball hε_int hε_uncorr hε_var g hM_nonneg hmodel
    hg_cd hM_bound hB2cond hη_pos
  have hsqr_ge_one : 1 ≤ Real.sqrt η := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hη_ge_one
  have hsqr_le_η : Real.sqrt η ≤ η := by
    nlinarith [Real.sq_sqrt hη_pos.le]
  have hA₁_div : A₁ / η ≤ A₁ / Real.sqrt η := by
    rcases eq_or_lt_of_le hA₁_nonneg with h0 | hpos
    · simp [← h0]
    · exact div_le_div_of_nonneg_left hA₁_nonneg (by positivity) hsqr_le_η
  have hsqr_ge_ratio : (A₁ + A₂) / (ε₀ / 2) ≤ Real.sqrt η := by
    have h1 : ((A₁ + A₂) / (ε₀ / 2)) ^ 2 ≤ η := le_max_right 1 _
    calc
      (A₁ + A₂) / (ε₀ / 2) ≤ Real.sqrt (((A₁ + A₂) / (ε₀ / 2)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm.le
      _ ≤ Real.sqrt η := Real.sqrt_le_sqrt h1
  have hsum_le : (A₁ + A₂) / Real.sqrt η ≤ ε₀ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hsqr_ge_ratio
    linarith
  have hadd_div : A₁ / Real.sqrt η + A₂ / Real.sqrt η = (A₁ + A₂) / Real.sqrt η :=
    (add_div A₁ A₂ (Real.sqrt η)).symm
  dsimp only [A₁, A₂, κδ] at hp hA₁_div hadd_div hsum_le
  linarith

/-- Theorem 3.1 (, exact $\sup_{y \in \mathcal{N}}$ statement): when
`y ↦ ‖iteratedFDeriv ℝ β g y‖` is bounded above on `localBall x δ`, the uniform bound holds with
$M_\beta = \sup_{y \in \mathcal{N}(x, \delta)} \|g^{(\beta)}(y; \cdot)\|$. -/
theorem localPolyEstimator_sq_error_isBigOP_sSup [CompleteSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c₁ c₂ c₃ σ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (X₁ : Ω → H) (hX₁ : Measurable X₁)
    (hball : 0 < P.real (X₁ ⁻¹' localBall x δ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {J K β n : ℕ} (hJ : 2 ≤ J) (hK : 1 ≤ K) (hβ : 1 ≤ β) (hβK : β ≤ K) (hn : 1 ≤ n)
        (normLam : EuclideanSpace ℝ (Fin J) → ℝ),
        Measurable normLam →
        (∀ v, normLam v = 0 → v = 0) →
        ∀ (X : Fin n → Ω → H) (Y ε : Fin n → Ω → ℝ),
        (∀ j : Fin n, Measurable (X j)) →
        (∀ j : Fin n, IdentDistrib (X j) X₁ P P) →
        (Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P) →
        HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂ →
        (popDesignMatrix P x φ J K δ X₁).PosDef →
        (∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P) →
        (∀ j j' : Fin n, j ≠ j' →
          P[fun ω ↦ ε j ω * ε j' ω |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] =ᵐ[P] 0) →
        (∀ j : Fin n,
          P[fun ω ↦ (ε j ω) ^ 2 |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] ≤ᵐ[P] fun _ ↦ σ ^ 2) →
        ∀ (g : H → ℝ),
        (∀ j : Fin n, ∀ ω, Y j ω = g (X j ω) + ε j ω) →
        (∀ z ∈ localBall x δ, ContDiffAt ℝ β g z) →
        BddAbove ((fun z ↦ ‖iteratedFDeriv ℝ β g z‖) '' localBall x δ) →
        (∑ k ∈ Finset.Ico 1 β,
          δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖ ≤ c₃) →
        P.real {ω | η * upperBoundRate P g x φ J K β n δ c₁ σ
            (sSup ((fun z ↦ ‖iteratedFDeriv ℝ β g z‖) '' localBall x δ)) X₁ <
          (localPolyEstimator x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} < ε₀ := by
  obtain ⟨η, hη_pos, hmain⟩ := localPolyEstimator_sq_error_isBigOP P x φ hδ0 hδ1 hc₁ hc₂ hc₃
    X₁ hX₁ hball hε₀
  refine ⟨η, hη_pos, fun hJ hK hβ hβK hn normLam hnm hnz X Y ε hX hid hind hc hm
      hei heu hev g hmod hgcd hbdd hB2 ↦ ?_⟩
  exact hmain hJ hK hβ hβK hn normLam hnm hnz X Y ε hX hid hind hc hm hei heu hev g
    (le_csSup_of_le hbdd ⟨x, self_mem_localBall hδ0.le, rfl⟩ (norm_nonneg _))
    hmod hgcd (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hB2

end UpperBound

end Papers.arxiv_2504_05819
