module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Yiwen Guo, and Yisen Wang,
   "Identifying and Understanding Cross-Class Features in Adversarial Training",
   arXiv:2506.05032 (v1), https://arxiv.org/abs/2506.05032. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05032.AdversarialObjectives
public import Papers.arxiv_2506_05032.SyntheticModel

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Closed-Form Adversarial and Label-Smoothed Risks on the Synthetic Model

This module formalizes Lemmas 1–2, worst-case
$\ell_\infty$ perturbation optimality, and the exact closed-form expectations of the standard
robust training risk and label-smoothed adversarial
training risk from Section 4.2 and Appendices E.2, E.4 of Zeming Wei, Yiwen Guo,
and Yisen Wang, *"Identifying and Understanding Cross-Class Features in Adversarial Training"*
(`arXiv:2506.05032v1`):

1. **Lemma 1 and Lemma 2**:
   - `Papers.arxiv_2506_05032.expected_max_two_stdGaussian`:
     $\mathbb{E}[\max(X, Y)] = 1/\sqrt{\pi}$ for independent $X, Y \sim \mathcal{N}(0, 1)$.
   - `Papers.arxiv_2506_05032.marginMax`, `Papers.arxiv_2506_05032.advMarginMax`, and
     `Papers.arxiv_2506_05032.isGreatest_marginMax_image`: proof that $\delta^*(i)$ attains the
     exact worst-case $\ell_\infty$ perturbation over `Metric.closedBall 0 ε` for all
     $w_1, w_2, \varepsilon \ge 0$, connecting directly to `worstCaseSampleLoss`.
2. **Closed-form robust and label-smoothed risks**:
   - `Papers.arxiv_2506_05032.robustRisk`, `Papers.arxiv_2506_05032.robustRisk_eq`, and
     `Papers.arxiv_2506_05032.robustRisk_eq_std`.
   - `Papers.arxiv_2506_05032.lsSampleLoss`, `Papers.arxiv_2506_05032.lsRisk`,
     `Papers.arxiv_2506_05032.lsRisk_eq`, and `Papers.arxiv_2506_05032.lsRisk_eq_std`.

## Main declarations

- `Papers.arxiv_2506_05032.expected_max_two_stdGaussian`,
  `Papers.arxiv_2506_05032.marginMax`, `Papers.arxiv_2506_05032.advMarginMax`,
  `Papers.arxiv_2506_05032.advMarginMax_eq_worstCaseSampleLoss`,
  `Papers.arxiv_2506_05032.isGreatest_marginMax_image`,
  `Papers.arxiv_2506_05032.advMarginMax_eq`.
- `Papers.arxiv_2506_05032.integrable_advMarginMax_classDist`,
  `Papers.arxiv_2506_05032.integral_advMarginMax_classDist`,
  `Papers.arxiv_2506_05032.robustRisk`, `Papers.arxiv_2506_05032.robustRisk_eq`,
  `Papers.arxiv_2506_05032.robustRisk_eq_std`.
- `Papers.arxiv_2506_05032.lsSampleLoss`,
  `Papers.arxiv_2506_05032.integral_lsSampleLoss_classDist`,
  `Papers.arxiv_2506_05032.lsRisk`, `Papers.arxiv_2506_05032.lsRisk_eq`,
  `Papers.arxiv_2506_05032.lsRisk_eq_std`.

## Source correspondence

- Section 4.2 & Appendix E.1:
  `advMarginMax`, `advMarginMax_eq_worstCaseSampleLoss`, `robustRisk`.
- Appendix E.2: `expected_max_two_stdGaussian`.
- Appendix E.2: `isGreatest_marginMax_image`, `advMarginMax_eq`.
- Appendix E.2: `integral_advMarginMax_classDist`,
  `robustRisk_eq`, `robustRisk_eq_std`.
- Section 4.2 & Appendix E.4: `lsSampleLoss`,
  `integral_lsSampleLoss_classDist`, `lsRisk`, `lsRisk_eq`, `lsRisk_eq_std`.

## Formalization Notes

In Appendix E.4 (`proof.tex`, line 270), the coefficient of $w_1$
in the expanded label-smoothed risk is printed as $(1-\beta)\mu + (2-3\beta)\epsilon$ without the
leading minus sign on $(1-\beta)\mu$; the exact expansion proven in `lsRisk_eq` is
$(-(1-\beta)\mu + (2-3\beta)\epsilon) w_1$. (See `README.md#formalization-notes`.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2506_05032

/-! ### Worst-case perturbation optimality and closed-form risks -/

section RiskCalculations

private lemma add_one_ne_self_fin3 (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

private lemma add_two_ne_self_fin3 (i : Fin 3) : i + 2 ≠ i := by
  fin_cases i <;> decide

private lemma add_one_ne_add_two_fin3 (i : Fin 3) : i + 1 ≠ i + 2 := by
  fin_cases i <;> decide

/-- Expected maximum of two independent standard Gaussian random variables equals `1 / √π`. -/
theorem expected_max_two_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    ∫ ω, max (X ω) (Y ω) ∂P = 1 / √π :=
  hXY.integral_max_stdGaussian hX hY

/-- Maximum non-true-class logit gap `max_{j ≠ i} (f_w(x)_j - f_w(x)_i)` on `Sample`. -/
def marginMax (w₁ w₂ : ℝ) (i : Fin 3) (x : Sample) : ℝ :=
  (otherClasses i).sup' (otherClasses_nonempty i) fun j ↦ logit w₁ w₂ x j - logit w₁ w₂ x i

/-- Definitional expansion of `marginMax`. -/
lemma marginMax_def (w₁ w₂ : ℝ) (i : Fin 3) (x : Sample) :
    marginMax w₁ w₂ i x =
      (otherClasses i).sup' (otherClasses_nonempty i) fun j ↦
        logit w₁ w₂ x j - logit w₁ w₂ x i :=
  rfl

/-- Worst-case adversarial margin loss
`sup_{‖δ‖_∞ ≤ ε} max_{j ≠ i} (f_w(x + δ)_j - f_w(x + δ)_i)`. -/
noncomputable def advMarginMax (w₁ w₂ ε : ℝ) (i : Fin 3) (x : Sample) : ℝ :=
  sSup ((fun δ : Sample ↦ marginMax w₁ w₂ i (x + δ)) '' Metric.closedBall 0 ε)

/-- Definitional expansion of `advMarginMax`. -/
lemma advMarginMax_def (w₁ w₂ ε : ℝ) (i : Fin 3) (x : Sample) :
    advMarginMax w₁ w₂ ε i x =
      sSup ((fun δ : Sample ↦ marginMax w₁ w₂ i (x + δ)) '' Metric.closedBall 0 ε) :=
  rfl

/-- `advMarginMax` coincides with `worstCaseSampleLoss` applied to `logit w₁ w₂` and the
worst-non-true-class logit margin. -/
theorem advMarginMax_eq_worstCaseSampleLoss (w₁ w₂ ε : ℝ) (i : Fin 3) (x : Sample) :
    advMarginMax w₁ w₂ ε i x =
      worstCaseSampleLoss (logit w₁ w₂)
        (fun z j ↦ (otherClasses j).sup' (otherClasses_nonempty j) fun k ↦ z k - z j) ε x i := by
  rw [advMarginMax_def, worstCaseSampleLoss_def]
  simp only [marginMax_def]

/-- For any `w₁, w₂ ≥ 0`, `ε ≥ 0`, `i : Fin 3`, and `x : Sample`, the perturbation
`worstCasePerturb ε i` attains the exact global maximum of `δ ↦ marginMax w₁ w₂ i (x + δ)` over
`Metric.closedBall 0 ε`. -/
theorem isGreatest_marginMax_image {w₁ w₂ ε : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε)
    (i : Fin 3) (x : Sample) :
    IsGreatest ((fun δ : Sample ↦ marginMax w₁ w₂ i (x + δ)) '' Metric.closedBall 0 ε)
      (marginMax w₁ w₂ i (x + worstCasePerturb ε i)) := by
  refine ⟨⟨worstCasePerturb ε i, worstCasePerturb_mem_closedBall hε i, rfl⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hε] at hδ
  dsimp only
  rw [marginMax_def, marginMax_def]
  refine Finset.sup'_le (otherClasses_nonempty i) _ fun j hj ↦ ?_
  have hji : j ≠ i := mem_otherClasses_iff.mp hj
  refine le_trans ?_ (Finset.le_sup' (fun k ↦ logit w₁ w₂ (x + worstCasePerturb ε i) k -
    logit w₁ w₂ (x + worstCasePerturb ε i) i) hj)
  rw [logit_sub_eq w₁ w₂ (x + δ) hji, logit_sub_eq w₁ w₂ (x + worstCasePerturb ε i) hji]
  have hk_le : ∀ k : FeatureIdx, |δ k| ≤ ε := fun k ↦ by
    simpa [Real.dist_eq] using hδ k
  have hE : (x (Sum.inl j) + δ (Sum.inl j)) - (x (Sum.inl i) + δ (Sum.inl i)) ≤
      (x (Sum.inl j) + worstCasePerturb ε i (Sum.inl j)) -
        (x (Sum.inl i) + worstCasePerturb ε i (Sum.inl i)) := by
    have h1 := (abs_le.mp (hk_le (Sum.inl j))).2
    have h2 := (abs_le.mp (hk_le (Sum.inl i))).1
    simp [hji]
    linarith
  have hC : (x (Sum.inr i) + δ (Sum.inr i)) - (x (Sum.inr j) + δ (Sum.inr j)) ≤
      (x (Sum.inr i) + worstCasePerturb ε i (Sum.inr i)) -
        (x (Sum.inr j) + worstCasePerturb ε i (Sum.inr j)) := by
    have h1 := (abs_le.mp (hk_le (Sum.inr i))).2
    have h2 := (abs_le.mp (hk_le (Sum.inr j))).1
    simp [hji]
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_left hE hw₁) (mul_le_mul_of_nonneg_left hC hw₂)

/-- Exact evaluation of `advMarginMax` at `worstCasePerturb ε i` whenever `w₁, w₂, ε ≥ 0`. -/
theorem advMarginMax_eq {w₁ w₂ ε : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε)
    (i : Fin 3) (x : Sample) :
    advMarginMax w₁ w₂ ε i x = marginMax w₁ w₂ i (x + worstCasePerturb ε i) :=
  (isGreatest_marginMax_image hw₁ hw₂ hε i x).csSup_eq

private lemma max_neg_eq_max_sub_add (a b : ℝ) : max (-a) (-b) = max a b - (a + b) := by
  rcases le_total a b with h | h
  · rw [max_eq_left (neg_le_neg h), max_eq_right h]; ring
  · rw [max_eq_right (neg_le_neg h), max_eq_left h]; ring

private lemma marginMax_worstCasePerturb_eq_of_inactive_zero (w₁ : ℝ) {w₂ : ℝ} (hw₂ : 0 ≤ w₂)
    (ε : ℝ) (i : Fin 3) {x : Sample} (hxE1 : x (Sum.inl (i + 1)) = 0)
    (hxE2 : x (Sum.inl (i + 2)) = 0) (hxCi : x (Sum.inr i) = 0) :
    marginMax w₁ w₂ i (x + worstCasePerturb ε i) =
      w₁ * (2 * ε - x (Sum.inl i)) +
        w₂ * (2 * ε + max (x (Sum.inr (i + 1))) (x (Sum.inr (i + 2))) -
          x (Sum.inr (i + 1)) - x (Sum.inr (i + 2))) := by
  have h1 : i + 1 ≠ i := add_one_ne_self_fin3 i
  have h2 : i + 2 ≠ i := add_two_ne_self_fin3 i
  have hpair : marginMax w₁ w₂ i (x + worstCasePerturb ε i) =
      max (logit w₁ w₂ (x + worstCasePerturb ε i) (i + 1) -
          logit w₁ w₂ (x + worstCasePerturb ε i) i)
        (logit w₁ w₂ (x + worstCasePerturb ε i) (i + 2) -
          logit w₁ w₂ (x + worstCasePerturb ε i) i) := by
    rw [marginMax_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (otherClasses_nonempty i) _ fun j hj ↦ ?_
      have hj_pair : j = i + 1 ∨ j = i + 2 := by
        simpa [otherClasses_eq_pair i] using hj
      rcases hj_pair with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le
        (Finset.le_sup' (fun k ↦ logit w₁ w₂ (x + worstCasePerturb ε i) k -
          logit w₁ w₂ (x + worstCasePerturb ε i) i) (mem_otherClasses_iff.mpr h1))
        (Finset.le_sup' (fun k ↦ logit w₁ w₂ (x + worstCasePerturb ε i) k -
          logit w₁ w₂ (x + worstCasePerturb ε i) i) (mem_otherClasses_iff.mpr h2))
  rw [hpair, logit_sub_eq w₁ w₂ _ h1, logit_sub_eq w₁ w₂ _ h2]
  simp only [Pi.add_apply, worstCasePerturb_inl, worstCasePerturb_inr, h1, h2, ↓reduceIte,
    hxE1, hxE2, hxCi, zero_add]
  have hmax :
      max (w₁ * (ε - (x (Sum.inl i) + -ε)) + w₂ * (ε - (x (Sum.inr (i + 1)) + -ε)))
          (w₁ * (ε - (x (Sum.inl i) + -ε)) + w₂ * (ε - (x (Sum.inr (i + 2)) + -ε))) =
        w₁ * (2 * ε - x (Sum.inl i)) + w₂ * (2 * ε) +
          max (w₂ * (-x (Sum.inr (i + 1)))) (w₂ * (-x (Sum.inr (i + 2)))) := by
    have ha : w₁ * (ε - (x (Sum.inl i) + -ε)) + w₂ * (ε - (x (Sum.inr (i + 1)) + -ε)) =
        w₁ * (2 * ε - x (Sum.inl i)) + w₂ * (2 * ε) + w₂ * (-x (Sum.inr (i + 1))) := by ring
    have hb : w₁ * (ε - (x (Sum.inl i) + -ε)) + w₂ * (ε - (x (Sum.inr (i + 2)) + -ε)) =
        w₁ * (2 * ε - x (Sum.inl i)) + w₂ * (2 * ε) + w₂ * (-x (Sum.inr (i + 2))) := by ring
    rw [ha, hb, max_add_add_left]
  rw [hmax, ← mul_max_of_nonneg _ _ hw₂, max_neg_eq_max_sub_add]
  ring

private lemma classDist_active_laws (μ : ℝ) (v : ℝ≥0) (i : Fin 3) :
    HasLaw (fun x : Sample ↦ x (Sum.inl i)) (gaussianReal μ v) (classDist μ v i) ∧
    HasLaw (fun x : Sample ↦ x (Sum.inr (i + 1))) (gaussianReal μ v) (classDist μ v i) ∧
    HasLaw (fun x : Sample ↦ x (Sum.inr (i + 2))) (gaussianReal μ v) (classDist μ v i) := by
  have h1 : i + 1 ≠ i := add_one_ne_self_fin3 i
  have h2 : i + 2 ≠ i := add_two_ne_self_fin3 i
  refine ⟨?_, ?_, ?_⟩
  · simpa [classCoordLaw_def] using hasLaw_eval_classDist μ v i (Sum.inl i)
  · simpa [classCoordLaw_def, h1] using hasLaw_eval_classDist μ v i (Sum.inr (i + 1))
  · simpa [classCoordLaw_def, h2] using hasLaw_eval_classDist μ v i (Sum.inr (i + 2))

/-- Bochner integrability of `advMarginMax w₁ w₂ ε i` under `classDist μ v i`. -/
theorem integrable_advMarginMax_classDist (μ : ℝ) (v : ℝ≥0) {w₁ w₂ ε : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε) (i : Fin 3) :
    Integrable (advMarginMax w₁ w₂ ε i) (classDist μ v i) := by
  have h1 : i + 1 ≠ i := add_one_ne_self_fin3 i
  have h2 : i + 2 ≠ i := add_two_ne_self_fin3 i
  obtain ⟨hXi, hC1, hC2⟩ := classDist_active_laws μ v i
  have hi_int : Integrable (fun x : Sample ↦ x (Sum.inl i)) (classDist μ v i) :=
    hXi.integrable ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl)
  have hc1_int : Integrable (fun x : Sample ↦ x (Sum.inr (i + 1))) (classDist μ v i) :=
    hC1.integrable ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl)
  have hc2_int : Integrable (fun x : Sample ↦ x (Sum.inr (i + 2))) (classDist μ v i) :=
    hC2.integrable ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl)
  have hmax_int :
      Integrable (fun x : Sample ↦ max (x (Sum.inr (i + 1))) (x (Sum.inr (i + 2))))
        (classDist μ v i) :=
    hC1.integrable_max_gaussianReal hC2
  have hpart : Integrable (fun x : Sample ↦
      w₁ * (2 * ε - x (Sum.inl i)) +
        w₂ * (2 * ε + max (x (Sum.inr (i + 1))) (x (Sum.inr (i + 2))) -
          x (Sum.inr (i + 1)) - x (Sum.inr (i + 2)))) (classDist μ v i) :=
    (((integrable_const (2 * ε)).sub hi_int).const_mul w₁).add
      (((((integrable_const (2 * ε)).add hmax_int).sub hc1_int).sub hc2_int).const_mul w₂)
  refine hpart.congr ?_
  filter_upwards [ae_exclusive_inactive_eq_zero μ v h1, ae_exclusive_inactive_eq_zero μ v h2,
    ae_crossClass_own_eq_zero μ v i] with x hxE1 hxE2 hxCi
  symm
  rw [advMarginMax_eq hw₁ hw₂ hε,
    marginMax_worstCasePerturb_eq_of_inactive_zero w₁ hw₂ ε i hxE1 hxE2 hxCi]

/-- Closed-form expectation of `advMarginMax` under class distribution `classDist μ v i`. -/
theorem integral_advMarginMax_classDist (μ : ℝ) (v : ℝ≥0) {w₁ w₂ ε : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε) (i : Fin 3) :
    ∫ x : Sample, advMarginMax w₁ w₂ ε i x ∂(classDist μ v i) =
      (-μ + 2 * ε) * w₁ + (-μ + 2 * ε + √((v : ℝ) / π)) * w₂ := by
  have h1 : i + 1 ≠ i := add_one_ne_self_fin3 i
  have h2 : i + 2 ≠ i := add_two_ne_self_fin3 i
  have h12 : i + 1 ≠ i + 2 := add_one_ne_add_two_fin3 i
  have hae : (fun x : Sample ↦ advMarginMax w₁ w₂ ε i x) =ᵐ[classDist μ v i]
      fun x : Sample ↦ w₁ * (2 * ε - x (Sum.inl i)) +
        w₂ * (2 * ε + max (x (Sum.inr (i + 1))) (x (Sum.inr (i + 2))) -
          x (Sum.inr (i + 1)) - x (Sum.inr (i + 2))) := by
    filter_upwards [ae_exclusive_inactive_eq_zero μ v h1, ae_exclusive_inactive_eq_zero μ v h2,
      ae_crossClass_own_eq_zero μ v i] with x hxE1 hxE2 hxCi
    rw [advMarginMax_eq hw₁ hw₂ hε,
      marginMax_worstCasePerturb_eq_of_inactive_zero w₁ hw₂ ε i hxE1 hxE2 hxCi]
  rw [integral_congr_ae hae]
  obtain ⟨hXi, hC1, hC2⟩ := classDist_active_laws μ v i
  have hind : IndepFun (fun x : Sample ↦ x (Sum.inr (i + 1)))
      (fun x : Sample ↦ x (Sum.inr (i + 2))) (classDist μ v i) :=
    (iIndepFun_eval_classDist μ v i).indepFun (by simp [h12])
  have hi_int : Integrable (fun x : Sample ↦ x (Sum.inl i)) (classDist μ v i) :=
    hXi.integrable ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl)
  have hc1_int : Integrable (fun x : Sample ↦ x (Sum.inr (i + 1))) (classDist μ v i) :=
    hC1.integrable ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl)
  have hc2_int : Integrable (fun x : Sample ↦ x (Sum.inr (i + 2))) (classDist μ v i) :=
    hC2.integrable ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl)
  have hmax_int :
      Integrable (fun x : Sample ↦ max (x (Sum.inr (i + 1))) (x (Sum.inr (i + 2))))
        (classDist μ v i) :=
    hC1.integrable_max_gaussianReal hC2
  have hpart1 : Integrable (fun x : Sample ↦ w₁ * (2 * ε - x (Sum.inl i))) (classDist μ v i) :=
    ((integrable_const (2 * ε)).sub hi_int).const_mul w₁
  have hadd_int : Integrable (fun x : Sample ↦
      2 * ε + max (x (Sum.inr (i + 1))) (x (Sum.inr (i + 2)))) (classDist μ v i) :=
    (integrable_const (2 * ε)).add hmax_int
  have hsub1_int : Integrable (fun x : Sample ↦
      2 * ε + max (x (Sum.inr (i + 1))) (x (Sum.inr (i + 2))) -
        x (Sum.inr (i + 1))) (classDist μ v i) :=
    hadd_int.sub hc1_int
  have hpart2 : Integrable (fun x : Sample ↦
      w₂ * (2 * ε + max (x (Sum.inr (i + 1))) (x (Sum.inr (i + 2))) -
        x (Sum.inr (i + 1)) - x (Sum.inr (i + 2)))) (classDist μ v i) :=
    (hsub1_int.sub hc2_int).const_mul w₂
  rw [integral_add hpart1 hpart2, integral_const_mul, integral_const_mul,
    integral_sub (integrable_const _) hi_int, integral_sub hsub1_int hc2_int,
    integral_sub hadd_int hc1_int, integral_add (integrable_const (2 * ε)) hmax_int,
    integral_const, probReal_univ, one_smul, hXi.integral_eq, hC1.integral_eq,
    hC2.integral_eq, integral_id_gaussianReal, hind.integral_max_gaussianReal_same hC1 hC2]
  ring

/-- Robust adversarial training objective
$\mathcal{L}(f_w) = \mathbb{E}_{i \sim \{0,1,2\}} \mathbb{E}_{x \sim \mathcal{D}_i}
[\mathrm{advMarginMax}] + \frac{\lambda}{2}(w_1^2 + w_2^2)$. -/
noncomputable def robustRisk (μ : ℝ) (v : ℝ≥0) (lam ε w₁ w₂ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ i : Fin 3, ∫ x : Sample, advMarginMax w₁ w₂ ε i x ∂(classDist μ v i) +
    (lam / 2) * (w₁ ^ 2 + w₂ ^ 2)

/-- Definitional expansion of `robustRisk`. -/
lemma robustRisk_def (μ : ℝ) (v : ℝ≥0) (lam ε w₁ w₂ : ℝ) :
    robustRisk μ v lam ε w₁ w₂ =
      (1 / 3 : ℝ) * ∑ i : Fin 3, ∫ x : Sample, advMarginMax w₁ w₂ ε i x ∂(classDist μ v i) +
        (lam / 2) * (w₁ ^ 2 + w₂ ^ 2) :=
  rfl

/-- Exact quadratic simplification of `robustRisk` for nonnegative parameters `w₁, w₂, ε ≥ 0`. -/
theorem robustRisk_eq (μ : ℝ) (v : ℝ≥0) (lam : ℝ) {ε w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε) :
    robustRisk μ v lam ε w₁ w₂ =
      (-μ + 2 * ε) * w₁ + (-μ + 2 * ε + √((v : ℝ) / π)) * w₂ +
        (lam / 2) * (w₁ ^ 2 + w₂ ^ 2) := by
  rw [robustRisk_def]
  have hsum : (∑ i : Fin 3, ∫ x : Sample, advMarginMax w₁ w₂ ε i x ∂(classDist μ v i)) =
      3 * ((-μ + 2 * ε) * w₁ + (-μ + 2 * ε + √((v : ℝ) / π)) * w₂) := by
    simp only [integral_advMarginMax_classDist μ v hw₁ hw₂ hε, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    norm_num
  rw [hsum]
  ring

/-- Standard-deviation form of `robustRisk_eq` for `v = ⟨σ ^ 2, sq_nonneg σ⟩` and `0 ≤ σ`. -/
theorem robustRisk_eq_std (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (lam : ℝ) {ε w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε) :
    robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε w₁ w₂ =
      (-μ + 2 * ε) * w₁ + (-μ + 2 * ε + σ / √π) * w₂ +
        (lam / 2) * (w₁ ^ 2 + w₂ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  rw [robustRisk_eq μ v lam hw₁ hw₂ hε, hv, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]

/-- Label-smoothed adversarial training sample loss evaluated at the worst-case perturbation
$\delta^*(i) = \mathrm{worstCasePerturb}\ \varepsilon\ i$:
`(1 - β) * advMarginMax w₁ w₂ ε i x - (β / 2) * ∑ j ≠ i, logit w₁ w₂ (x + δ^*(i)) j`. -/
noncomputable def lsSampleLoss (β w₁ w₂ ε : ℝ) (i : Fin 3) (x : Sample) : ℝ :=
  (1 - β) * advMarginMax w₁ w₂ ε i x -
    (β / 2) * ∑ j ∈ otherClasses i, logit w₁ w₂ (x + worstCasePerturb ε i) j

/-- Definitional expansion of `lsSampleLoss`. -/
lemma lsSampleLoss_def (β w₁ w₂ ε : ℝ) (i : Fin 3) (x : Sample) :
    lsSampleLoss β w₁ w₂ ε i x =
      (1 - β) * advMarginMax w₁ w₂ ε i x -
        (β / 2) * ∑ j ∈ otherClasses i, logit w₁ w₂ (x + worstCasePerturb ε i) j :=
  rfl

private lemma sum_otherClasses_logit_worstCasePerturb_of_inactive_zero (w₁ w₂ ε : ℝ) (i : Fin 3)
    {x : Sample} (hxE1 : x (Sum.inl (i + 1)) = 0) (hxE2 : x (Sum.inl (i + 2)) = 0)
    (hxCi : x (Sum.inr i) = 0) :
    ∑ j ∈ otherClasses i, logit w₁ w₂ (x + worstCasePerturb ε i) j =
      2 * w₁ * ε + w₂ * (x (Sum.inr (i + 1)) + x (Sum.inr (i + 2))) := by
  fin_cases i <;>
    simp_all [logit_def, otherClasses_def, Finset.sum_erase_eq_sub, Fin.sum_univ_three] <;>
    ring

/-- Closed-form expectation of `lsSampleLoss` under `classDist μ v i`. -/
theorem integral_lsSampleLoss_classDist (μ : ℝ) (v : ℝ≥0) (β : ℝ) {w₁ w₂ ε : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε) (i : Fin 3) :
    ∫ x : Sample, lsSampleLoss β w₁ w₂ ε i x ∂(classDist μ v i) =
      (-(1 - β) * μ + (2 - 3 * β) * ε) * w₁ +
        ((1 - β) * (2 * ε + √((v : ℝ) / π)) - μ) * w₂ := by
  have h1 : i + 1 ≠ i := add_one_ne_self_fin3 i
  have h2 : i + 2 ≠ i := add_two_ne_self_fin3 i
  have hae :
      (fun x : Sample ↦
        (β / 2) * ∑ j ∈ otherClasses i, logit w₁ w₂ (x + worstCasePerturb ε i) j) =ᵐ[
          classDist μ v i]
      fun x : Sample ↦
        (β / 2) * (2 * w₁ * ε + w₂ * (x (Sum.inr (i + 1)) + x (Sum.inr (i + 2)))) := by
    filter_upwards [ae_exclusive_inactive_eq_zero μ v h1, ae_exclusive_inactive_eq_zero μ v h2,
      ae_crossClass_own_eq_zero μ v i] with x hxE1 hxE2 hxCi
    rw [sum_otherClasses_logit_worstCasePerturb_of_inactive_zero w₁ w₂ ε i hxE1 hxE2 hxCi]
  obtain ⟨_, hC1, hC2⟩ := classDist_active_laws μ v i
  have hc1_int : Integrable (fun x : Sample ↦ x (Sum.inr (i + 1))) (classDist μ v i) :=
    hC1.integrable ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl)
  have hc2_int : Integrable (fun x : Sample ↦ x (Sum.inr (i + 2))) (classDist μ v i) :=
    hC2.integrable ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl)
  have hwc_int : Integrable (fun x : Sample ↦
      w₂ * (x (Sum.inr (i + 1)) + x (Sum.inr (i + 2)))) (classDist μ v i) :=
    (hc1_int.add hc2_int).const_mul w₂
  have hsum_int : Integrable (fun x : Sample ↦
      (β / 2) * (2 * w₁ * ε + w₂ * (x (Sum.inr (i + 1)) + x (Sum.inr (i + 2)))))
      (classDist μ v i) :=
    ((integrable_const (2 * w₁ * ε)).add hwc_int).const_mul (β / 2)
  have hsecond_int : Integrable (fun x : Sample ↦
      (β / 2) * ∑ j ∈ otherClasses i, logit w₁ w₂ (x + worstCasePerturb ε i) j)
      (classDist μ v i) :=
    hsum_int.congr hae.symm
  have hfirst_int : Integrable (fun x : Sample ↦ (1 - β) * advMarginMax w₁ w₂ ε i x)
      (classDist μ v i) :=
    (integrable_advMarginMax_classDist μ v hw₁ hw₂ hε i).const_mul (1 - β)
  have hfun : (fun x : Sample ↦ lsSampleLoss β w₁ w₂ ε i x) =
      fun x : Sample ↦ (1 - β) * advMarginMax w₁ w₂ ε i x -
        (β / 2) * ∑ j ∈ otherClasses i, logit w₁ w₂ (x + worstCasePerturb ε i) j :=
    rfl
  rw [hfun, integral_sub hfirst_int hsecond_int, integral_const_mul,
    integral_advMarginMax_classDist μ v hw₁ hw₂ hε i, integral_congr_ae hae, integral_const_mul,
    integral_add (integrable_const (2 * w₁ * ε)) hwc_int, integral_const (2 * w₁ * ε),
    integral_const_mul, integral_add hc1_int hc2_int, probReal_univ, one_smul, hC1.integral_eq,
    hC2.integral_eq, integral_id_gaussianReal]
  ring

/-- Label-smoothed adversarial training objective
$\mathcal{L}_{\mathrm{LS}}(f_w) = \mathbb{E}_{i \sim \{0,1,2\}} \mathbb{E}_{x \sim \mathcal{D}_i}
[\mathrm{lsSampleLoss}] + \frac{\lambda}{2}(w_1^2 + w_2^2)$. -/
noncomputable def lsRisk (μ : ℝ) (v : ℝ≥0) (lam β ε w₁ w₂ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ i : Fin 3, ∫ x : Sample, lsSampleLoss β w₁ w₂ ε i x ∂(classDist μ v i) +
    (lam / 2) * (w₁ ^ 2 + w₂ ^ 2)

/-- Definitional expansion of `lsRisk`. -/
lemma lsRisk_def (μ : ℝ) (v : ℝ≥0) (lam β ε w₁ w₂ : ℝ) :
    lsRisk μ v lam β ε w₁ w₂ =
      (1 / 3 : ℝ) * ∑ i : Fin 3, ∫ x : Sample, lsSampleLoss β w₁ w₂ ε i x ∂(classDist μ v i) +
        (lam / 2) * (w₁ ^ 2 + w₂ ^ 2) :=
  rfl

/-- Exact quadratic simplification of `lsRisk` for nonnegative parameters `w₁, w₂, ε ≥ 0`. -/
theorem lsRisk_eq (μ : ℝ) (v : ℝ≥0) (lam β : ℝ) {ε w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε) :
    lsRisk μ v lam β ε w₁ w₂ =
      (-(1 - β) * μ + (2 - 3 * β) * ε) * w₁ +
        ((1 - β) * (2 * ε + √((v : ℝ) / π)) - μ) * w₂ +
        (lam / 2) * (w₁ ^ 2 + w₂ ^ 2) := by
  rw [lsRisk_def]
  have hsum : (∑ i : Fin 3, ∫ x : Sample, lsSampleLoss β w₁ w₂ ε i x ∂(classDist μ v i)) =
      3 * ((-(1 - β) * μ + (2 - 3 * β) * ε) * w₁ +
        ((1 - β) * (2 * ε + √((v : ℝ) / π)) - μ) * w₂) := by
    simp only [integral_lsSampleLoss_classDist μ v β hw₁ hw₂ hε, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsum]
  ring

/-- Standard-deviation form of `lsRisk_eq` for `v = ⟨σ ^ 2, sq_nonneg σ⟩` and `0 ≤ σ`. -/
theorem lsRisk_eq_std (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (lam β : ℝ) {ε w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε) :
    lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε w₁ w₂ =
      (-(1 - β) * μ + (2 - 3 * β) * ε) * w₁ +
        ((1 - β) * (2 * ε + σ / √π) - μ) * w₂ +
        (lam / 2) * (w₁ ^ 2 + w₂ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  rw [lsRisk_eq μ v lam β hw₁ hw₂ hε, hv, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]

end RiskCalculations

end Papers.arxiv_2506_05032
