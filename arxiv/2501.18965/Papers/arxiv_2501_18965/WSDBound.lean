module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Alexander Hägele, Adrien
   Taylor, Umut Simsekli, Francis Bach, "The Surprising Agreement Between Convex Optimization
   Theory and Learning-Rate Scheduling for Large Model Training", arXiv:2501.18965v2,
   https://arxiv.org/abs/2501.18965v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18965.SGDConvergence
public import Papers.arxiv_2501_18965.WSDSums

/-!
# Suboptimality Bound for the Warmup-Stable-Decay (`WSD`) Learning-Rate Schedule

This module formalizes the last-iterate suboptimality bound for the warmup-stable-decay (`WSD`)
learning-rate schedule without warmup (Theorem 3.4 and Theorem G.1), the linear-decay ($T_0 = 1$)
last-iterate rate and its Appendix G comparison, the logarithmic-in-$T$-free harmonic ratio and
proportional-cooldown bounds, and deterministic and genuine stochastic `Measure.pi` intended-domain
witnesses from Fabian Schaipp, Alexander Hägele, Adrien Taylor, Umut Simsekli, and Francis Bach,
*The Surprising Agreement Between Convex Optimization Theory and Learning-Rate Scheduling for Large
Model Training* (`arXiv:2501.18965v2`), under standard Lean axioms.

## Main declarations

- **Terminal-weight-modified `WSD` bounds (Theorem 3.4 and Theorem G.1)**:
  `Papers.arxiv_2501_18965.wsd_last_iterate_bound`,
  `Papers.arxiv_2501_18965.wsd_last_iterate_bound_shortened`,
  `Papers.arxiv_2501_18965.linearDecaySchedule_last_iterate_bound`,
  `Papers.arxiv_2501_18965.linearDecaySchedule_last_iterate_bound_le`.
- **Logarithmic-in-$T$-free and proportional-cooldown bounds**:
  `Papers.arxiv_2501_18965.wsdLambda2_le_one_add_log_ratio`,
  `Papers.arxiv_2501_18965.wsdLambda2_le_one_add_log_of_proportional`,
  `Papers.arxiv_2501_18965.wsd_last_iterate_bound_proportional_log`.
- **Intended-domain instantiations on $\ell_\infty$-norm regression**:
  `Papers.arxiv_2501_18965.exists_lInfRegression_wsd_last_iterate_bound_witness`,
  `Papers.arxiv_2501_18965.exists_lInfRegression_stochastic_wsd_last_iterate_bound_witness`.

## Source correspondence

- Section 3.2, Theorem 3.4 (`paper.tex:330-349`):
  `wsd_last_iterate_bound_shortened`, `wsdLambda2_le_one_add_log_ratio`,
  `wsdLambda2_le_one_add_log_of_proportional`, `wsd_last_iterate_bound_proportional_log`.
- Appendix G, Theorem G.1 (`appendix.tex:597-742`): `wsd_last_iterate_bound`
  (`appendix.tex:601-609`),
  `linearDecaySchedule_last_iterate_bound`, `linearDecaySchedule_last_iterate_bound_le`
  (`appendix.tex:627`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set BigOperators
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2501_18965

/-! ### 1. Terminal-Weight Modification via Remark (ii) and Linear-Decay ($T_0 = 1$) Case -/

section TerminalWeightAndLinearDecay

private lemma sum_Icc_pos_wsd {w : ℕ → ℝ} {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 < w t) : 0 < ∑ t ∈ Finset.Icc k T, w t := by
  refine Finset.sum_pos (fun t ht ↦ hw t ?_) (Finset.nonempty_Icc.mpr hkT)
  simp only [Finset.mem_Icc] at ht ⊢; exact ⟨le_trans hk ht.1, ht.2⟩

private lemma sgd_omegaBound_terminal_indep {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ : ℝ} {η η' G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (hT : 1 ≤ T) (hγ : 0 < γ)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g G)
    (hη'_eq : ∀ t ∈ Finset.Icc 1 (T - 1), η' t = η t)
    (hη'_pos : ∀ t ∈ Finset.Icc 1 T, 0 < η' t) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      omegaBound η' G ‖x₁ - xStar‖ γ T := by
  have hunit := isSGDTrajectory_iff.mp htraj
  have hgen := general_last_iterate_bound_terminal_indep ℙ ν xStar hconv hunit hT
    (η' := fun t ↦ γ * η' t)
    (fun t ht ↦ by simp only [hη'_eq t ht]) (fun t ht ↦ mul_pos hγ (hη'_pos t ht))
  rw [omegaBound_def, termT1_def, termT2_def]
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hS_pos : 0 < ∑ t ∈ Finset.Icc 1 T, η' t := sum_Icc_pos_wsd le_rfl hT hη'_pos
  have hS_ne : (∑ t ∈ Finset.Icc 1 T, η' t) ≠ 0 := hS_pos.ne'
  have hS_mul : (∑ t ∈ Finset.Icc 1 T, γ * η' t) = γ * ∑ t ∈ Finset.Icc 1 T, η' t := by
    rw [← Finset.mul_sum]
  have hG1 :
      (∑ t ∈ Finset.Icc 1 T, (γ * η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) ≤
        γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η' t) ^ 2 * (G t) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    calc (γ * η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)
        ≤ (γ * η' t) ^ 2 * (G t) ^ 2 :=
          mul_le_mul_of_nonneg_left (hG.integral_le ht) (sq_nonneg _)
      _ = γ ^ 2 * ((η' t) ^ 2 * (G t) ^ 2) := by ring
  have h1 :
      ‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 T, γ * η' t) +
        (∑ t ∈ Finset.Icc 1 T, (γ * η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) /
          (2 * ∑ t ∈ Finset.Icc 1 T, γ * η' t) ≤
      (1 / (2 * ∑ t ∈ Finset.Icc 1 T, η' t)) * ‖x₁ - xStar‖ ^ 2 / γ +
        γ * ((1 / (2 * ∑ t ∈ Finset.Icc 1 T, η' t)) *
          ∑ t ∈ Finset.Icc 1 T, (η' t) ^ 2 * (G t) ^ 2) := by
    rw [hS_mul]
    have hdiv :
        (‖x₁ - xStar‖ ^ 2 +
          (∑ t ∈ Finset.Icc 1 T, (γ * η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ))) /
            (2 * (γ * ∑ t ∈ Finset.Icc 1 T, η' t)) ≤
          (‖x₁ - xStar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η' t) ^ 2 * (G t) ^ 2) /
            (2 * (γ * ∑ t ∈ Finset.Icc 1 T, η' t)) :=
      div_le_div_of_nonneg_right (add_le_add_right hG1 _) (by positivity)
    have h_eq :
        (‖x₁ - xStar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η' t) ^ 2 * (G t) ^ 2) /
            (2 * (γ * ∑ t ∈ Finset.Icc 1 T, η' t)) =
          (1 / (2 * ∑ t ∈ Finset.Icc 1 T, η' t)) * ‖x₁ - xStar‖ ^ 2 / γ +
            γ * ((1 / (2 * ∑ t ∈ Finset.Icc 1 T, η' t)) *
              ∑ t ∈ Finset.Icc 1 T, (η' t) ^ 2 * (G t) ^ 2) := by
      field_simp [hγ_ne, hS_ne]
    rw [← add_div]; exact hdiv.trans_eq h_eq
  have h2 :
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
          ((γ * η' k) / ∑ t ∈ Finset.Icc (k + 1) T, γ * η' t) *
            ((1 / ∑ t ∈ Finset.Icc k T, γ * η' t) *
              ∑ t ∈ Finset.Icc k T, (γ * η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) ≤
        γ * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
          (η' k / ∑ t ∈ Finset.Icc (k + 1) T, η' t) *
            ((1 / ∑ t ∈ Finset.Icc k T, η' t) *
              ∑ t ∈ Finset.Icc k T, (η' t) ^ 2 * (G t) ^ 2)) := by
    rw [← mul_assoc, mul_comm γ (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, hkT1⟩ := Finset.mem_Icc.mp hk
    have hSk_ne : (∑ t ∈ Finset.Icc k T, η' t) ≠ 0 :=
      (sum_Icc_pos_wsd hk1 (by omega) hη'_pos).ne'
    have hSk1_ne : (∑ t ∈ Finset.Icc (k + 1) T, η' t) ≠ 0 :=
      (sum_Icc_pos_wsd (by omega) (by omega) hη'_pos).ne'
    have hSk_mul : (∑ t ∈ Finset.Icc k T, γ * η' t) = γ * ∑ t ∈ Finset.Icc k T, η' t := by
      rw [← Finset.mul_sum]
    have hSk1_mul :
        (∑ t ∈ Finset.Icc (k + 1) T, γ * η' t) = γ * ∑ t ∈ Finset.Icc (k + 1) T, η' t := by
      rw [← Finset.mul_sum]
    have hGk :
        (∑ t ∈ Finset.Icc k T, (γ * η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) ≤
          γ ^ 2 * ∑ t ∈ Finset.Icc k T, (η' t) ^ 2 * (G t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht1T : t ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨hk1.trans (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩
      calc (γ * η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)
          ≤ (γ * η' t) ^ 2 * (G t) ^ 2 :=
            mul_le_mul_of_nonneg_left (hG.integral_le ht1T) (sq_nonneg _)
        _ = γ ^ 2 * ((η' t) ^ 2 * (G t) ^ 2) := by ring
    have hcoeff : 0 ≤ ((γ * η' k) / ∑ t ∈ Finset.Icc (k + 1) T, γ * η' t) *
        (1 / ∑ t ∈ Finset.Icc k T, γ * η' t) := by
      rw [hSk_mul, hSk1_mul]
      have h1 := sum_Icc_pos_wsd hk1 (by omega) hη'_pos
      have h2 := sum_Icc_pos_wsd (by omega : 1 ≤ k + 1) (by omega) hη'_pos
      have h3 := hη'_pos k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
      positivity
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hGk hcoeff).trans_eq ?_
    rw [hSk_mul, hSk1_mul]; field_simp [hγ_ne, hSk_ne, hSk1_ne]
  linarith [hgen, h1, h2]

private lemma wsdLambda_sum_one_eq {T : ℕ} (hT : 1 < T) :
    wsdLambda1 1 T + wsdLambda2 1 T - wsdLambda3 1 T + wsdLambda4 1 T =
      1 + 1 / (3 * ((T : ℝ) + 1)) + (realHarmonic (T - 1) - 1) / (T : ℝ) +
        1 / ((T : ℝ) - 1) ^ 2 - 1 / ((T : ℝ) * ((T : ℝ) - 1)) := by
  have hT_le : 1 ≤ T := le_of_lt hT
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1_ne : (T : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    linarith
  rw [wsdLambda1_def, wsdLambda2_def, wsdLambda3_def, wsdLambda4_def,
    show T + 1 - 2 = T - 1 by omega, show T - 1 + 1 = T by omega]
  have hharmT : realHarmonic T = realHarmonic (T - 1) + 1 / (T : ℝ) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega]
    rw [realHarmonic_succ (T - 1), Nat.cast_sub hT_le, Nat.cast_one, sub_add_cancel]
  have hharmT1 : realHarmonic (T - 1) = realHarmonic (T - 1 - 1) + 1 / ((T : ℝ) - 1) := by
    conv_lhs => rw [show T - 1 = (T - 1 - 1) + 1 by omega]
    rw [realHarmonic_succ (T - 1 - 1)]
    have hc : ((T - 1 - 1 : ℕ) : ℝ) + 1 = ((T - 1 - 1 + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hc, show T - 1 - 1 + 1 = T - 1 by omega, Nat.cast_sub hT_le, Nat.cast_one]
  rw [hharmT, show realHarmonic (T - 1 - 1) = realHarmonic (T - 1) - 1 / ((T : ℝ) - 1) by
    linarith [hharmT1]]
  push_cast; field_simp [hT_ne, hT1_ne]; ring

private lemma termT2_linearDecay_le_of_le_three {T : ℕ} (hT_gt : 1 < T) (hT_le : T ≤ 3) (G : ℝ) :
    termT2 (wsdSchedule 1 T) (fun _ ↦ G) T ≤
      G ^ 2 * (wsdLambda1 1 T + wsdLambda2 1 T - wsdLambda3 1 T + wsdLambda4 1 T) := by
  rw [termT2_linearDecaySchedule hT_gt G, wsdLambda_sum_one_eq hT_gt]
  rcases (by omega : T = 2 ∨ T = 3) with rfl | rfl <;> (norm_num; nlinarith [sq_nonneg G])

private noncomputable def modifiedLinearSchedule (T t : ℕ) : ℝ :=
  if t = T then 2 / (T : ℝ) else wsdSchedule 1 T t

private lemma modifiedLinearSchedule_eq_of_lt {T t : ℕ} (ht : t < T) :
    modifiedLinearSchedule T t = wsdSchedule 1 T t := by simp [modifiedLinearSchedule, ne_of_lt ht]

private lemma modifiedLinearSchedule_at_horizon (T : ℕ) :
    modifiedLinearSchedule T T = 2 / (T : ℝ) := by simp [modifiedLinearSchedule]

private lemma modifiedLinearSchedule_pos {T t : ℕ} (hT : 1 ≤ T) (ht : t ∈ Finset.Icc 1 T) :
    0 < modifiedLinearSchedule T t := by
  simp only [Finset.mem_Icc] at ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [modifiedLinearSchedule_at_horizon]; exact div_pos two_pos (Nat.cast_pos.mpr (by omega))
  · rw [modifiedLinearSchedule_eq_of_lt hlt]; exact wsdSchedule_pos hT (Finset.mem_Icc.mpr ht)

private lemma sum_modifiedLinearSchedule_eq {l T : ℕ} (hl : l ≤ T) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc l T, modifiedLinearSchedule T t) =
      (∑ t ∈ Finset.Icc l T, wsdSchedule 1 T t) + 1 / (T : ℝ) := by
  have hsplit : Finset.Icc l T = insert T (Finset.Icc l (T - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    modifiedLinearSchedule_at_horizon, wsdSchedule_eq_div_of_ge hT hT]
  have hcongr : (∑ t ∈ Finset.Icc l (T - 1), modifiedLinearSchedule T t) =
      ∑ t ∈ Finset.Icc l (T - 1), wsdSchedule 1 T t :=
    Finset.sum_congr rfl (fun t ht ↦ modifiedLinearSchedule_eq_of_lt
      (by have := (Finset.mem_Icc.mp ht).2; omega))
  rw [hcongr]; push_cast; ring

private lemma sum_sq_modifiedLinearSchedule_eq {l T : ℕ} (hl : l ≤ T) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc l T, (modifiedLinearSchedule T t) ^ 2) =
      (∑ t ∈ Finset.Icc l T, (wsdSchedule 1 T t) ^ 2) + 3 / (T : ℝ) ^ 2 := by
  have hsplit : Finset.Icc l T = insert T (Finset.Icc l (T - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    modifiedLinearSchedule_at_horizon, wsdSchedule_eq_div_of_ge hT hT]
  have hcongr : (∑ t ∈ Finset.Icc l (T - 1), (modifiedLinearSchedule T t) ^ 2) =
      ∑ t ∈ Finset.Icc l (T - 1), (wsdSchedule 1 T t) ^ 2 :=
    Finset.sum_congr rfl (fun t ht ↦ by
      rw [modifiedLinearSchedule_eq_of_lt (by have := (Finset.mem_Icc.mp ht).2; omega)])
  rw [hcongr]; push_cast; ring

private lemma termT1_modifiedLinearSchedule_le {T : ℕ} (hT : 1 ≤ T) (D : ℝ) :
    termT1 (modifiedLinearSchedule T) D T ≤ termT1 (wsdSchedule 1 T) D T := by
  rw [termT1_def, termT1_def, sum_modifiedLinearSchedule_eq hT hT]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_pos : 0 < ∑ t ∈ Finset.Icc 1 T, wsdSchedule 1 T t := by
    rw [sum_wsdSchedule_one le_rfl hT]; linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg D)
  exact one_div_le_one_div_of_le (by positivity) (by linarith [div_pos one_pos hT_pos])

private lemma termT2_modifiedLinearSchedule_le {T : ℕ} (hT : 4 ≤ T) (G : ℝ) :
    termT2 (modifiedLinearSchedule T) (fun _ ↦ G) T ≤
      termT2 (wsdSchedule 1 T) (fun _ ↦ G) T - (2 / 3 : ℝ) * (G ^ 2 / (T : ℝ)) := by
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hT_ge4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  rw [termT2_def, termT2_def]
  have hfirst_le : (1 / (2 * ∑ t ∈ Finset.Icc 1 T, modifiedLinearSchedule T t)) *
        (∑ t ∈ Finset.Icc 1 T, (modifiedLinearSchedule T t) ^ 2 * G ^ 2) ≤
      (1 / (2 * ∑ t ∈ Finset.Icc 1 T, wsdSchedule 1 T t)) *
        (∑ t ∈ Finset.Icc 1 T, (wsdSchedule 1 T t) ^ 2 * G ^ 2) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_modifiedLinearSchedule_eq hT1 hT1,
      sum_sq_modifiedLinearSchedule_eq hT1 hT1, sum_wsdSchedule_one le_rfl hT1,
      sum_sq_wsdSchedule_of_ge le_rfl hT1]
    push_cast
    rw [show (T : ℝ) + 1 - 1 = (T : ℝ) by ring, show (T : ℝ) + 2 - 1 = (T : ℝ) + 1 by ring,
      show 2 * (T : ℝ) + 3 - 2 * 1 = 2 * (T : ℝ) + 1 by ring]
    have hdiff : (1 / (2 * ((1 / 2 : ℝ) * ((T : ℝ) + 1)))) *
          (((2 * (T : ℝ) + 1) * ((T : ℝ) + 1) * (T : ℝ) / (6 * (T : ℝ) ^ 2)) * G ^ 2) -
        (1 / (2 * ((1 / 2 : ℝ) * ((T : ℝ) + 1) + 1 / (T : ℝ)))) *
          ((((2 * (T : ℝ) + 1) * ((T : ℝ) + 1) * (T : ℝ) / (6 * (T : ℝ) ^ 2) +
            3 / (T : ℝ) ^ 2)) * G ^ 2) =
        G ^ 2 * (2 * (T : ℝ) - 8) / (3 * (T : ℝ) * ((T : ℝ) * ((T : ℝ) + 1) + 2)) := by
      field_simp [hT_ne, ne_of_gt (show 0 < (T : ℝ) + 1 by positivity),
        ne_of_gt (show 0 < (T : ℝ) * ((T : ℝ) + 1) + 2 by positivity)]; ring
    have hpos : 0 ≤ G ^ 2 * (2 * (T : ℝ) - 8) / (3 * (T : ℝ) * ((T : ℝ) * ((T : ℝ) + 1) + 2)) :=
      div_nonneg (mul_nonneg (sq_nonneg G) (by linarith)) (by positivity)
    linarith
  have hsplit1 : Finset.Icc 1 (T - 1) = insert (T - 1) (Finset.Icc 1 (T - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hprefix_le : (∑ k ∈ Finset.Icc 1 (T - 2),
      (modifiedLinearSchedule T k / ∑ t ∈ Finset.Icc (k + 1) T, modifiedLinearSchedule T t) *
        ((1 / ∑ t ∈ Finset.Icc k T, modifiedLinearSchedule T t) *
          ∑ t ∈ Finset.Icc k T, (modifiedLinearSchedule T t) ^ 2 * G ^ 2)) ≤
      ∑ k ∈ Finset.Icc 1 (T - 2),
        (wsdSchedule 1 T k / ∑ t ∈ Finset.Icc (k + 1) T, wsdSchedule 1 T t) *
          ((1 / ∑ t ∈ Finset.Icc k T, wsdSchedule 1 T t) *
            ∑ t ∈ Finset.Icc k T, (wsdSchedule 1 T t) ^ 2 * G ^ 2) := by
    refine Finset.sum_le_sum (fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    rw [← Finset.sum_mul, ← Finset.sum_mul, modifiedLinearSchedule_eq_of_lt (by omega : k < T),
      sum_modifiedLinearSchedule_eq (by omega) hT1, sum_modifiedLinearSchedule_eq (by omega) hT1,
      sum_sq_modifiedLinearSchedule_eq (by omega) hT1, wsdSchedule_eq_div_of_ge hT1 hk.1,
      sum_wsdSchedule_of_ge (by omega) (by omega), sum_wsdSchedule_of_ge hk.1 (by omega),
      sum_sq_wsdSchedule_of_ge hk.1 (by omega)]
    have hk_lt : (k : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ T)
    set m : ℝ := (T : ℝ) - (k : ℝ)
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hm1_pos : 0 < m + 1 := by linarith
    have hm2_pos : 0 < m + 2 := by linarith
    push_cast
    rw [show (T : ℝ) + 1 - 1 = (T : ℝ) by ring,
      show (T : ℝ) + 1 - (k : ℝ) = m + 1 by dsimp [m]; ring,
      show (T : ℝ) + 2 - ((k : ℝ) + 1) = m + 1 by dsimp [m]; ring,
      show (T : ℝ) + 1 - ((k : ℝ) + 1) = m by dsimp [m]; ring,
      show (T : ℝ) + 2 - (k : ℝ) = m + 2 by dsimp [m]; ring,
      show 2 * (T : ℝ) + 3 - 2 * (k : ℝ) = 2 * m + 3 by dsimp [m]; ring]
    have hdiff : ((m + 1) / (T : ℝ) / ((m + 1) * m / (2 * (T : ℝ)))) *
          (1 / ((m + 2) * (m + 1) / (2 * (T : ℝ))) *
            ((2 * m + 3) * (m + 2) * (m + 1) / (6 * (T : ℝ) ^ 2) * G ^ 2)) -
        ((m + 1) / (T : ℝ) / ((m + 1) * m / (2 * (T : ℝ)) + 1 / (T : ℝ))) *
          (1 / ((m + 2) * (m + 1) / (2 * (T : ℝ)) + 1 / (T : ℝ)) *
            (((2 * m + 3) * (m + 2) * (m + 1) / (6 * (T : ℝ) ^ 2) + 3 / (T : ℝ) ^ 2) * G ^ 2)) =
        G ^ 2 * (2 * (8 * m ^ 3 + 10 * m ^ 2 + 22 * m + 24)) /
          (3 * (T : ℝ) * m * ((m + 1) * m + 2) * ((m + 2) * (m + 1) + 2)) := by
      field_simp [hT_ne, ne_of_gt hm_pos, ne_of_gt hm1_pos, ne_of_gt hm2_pos,
        ne_of_gt (show 0 < (m + 1) * m + 2 by positivity),
        ne_of_gt (show 0 < (m + 2) * (m + 1) + 2 by positivity)]; ring
    have hpos : 0 ≤ G ^ 2 * (2 * (8 * m ^ 3 + 10 * m ^ 2 + 22 * m + 24)) /
        (3 * (T : ℝ) * m * ((m + 1) * m + 2) * ((m + 2) * (m + 1) + 2)) := by positivity
    linarith
  have h_T_sub_1 : (modifiedLinearSchedule T (T - 1) /
      ∑ t ∈ Finset.Icc (T - 1 + 1) T, modifiedLinearSchedule T t) *
        ((1 / ∑ t ∈ Finset.Icc (T - 1) T, modifiedLinearSchedule T t) *
          ∑ t ∈ Finset.Icc (T - 1) T, (modifiedLinearSchedule T t) ^ 2 * G ^ 2) =
      (wsdSchedule 1 T (T - 1) / ∑ t ∈ Finset.Icc (T - 1 + 1) T, wsdSchedule 1 T t) *
        ((1 / ∑ t ∈ Finset.Icc (T - 1) T, wsdSchedule 1 T t) *
          ∑ t ∈ Finset.Icc (T - 1) T, (wsdSchedule 1 T t) ^ 2 * G ^ 2) -
        (4 / 3 : ℝ) * (G ^ 2 / (T : ℝ)) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, modifiedLinearSchedule_eq_of_lt (by omega : T - 1 < T),
      show T - 1 + 1 = T by omega, sum_modifiedLinearSchedule_eq le_rfl hT1,
      sum_modifiedLinearSchedule_eq (by omega) hT1, sum_sq_modifiedLinearSchedule_eq (by omega) hT1,
      wsdSchedule_eq_div_of_ge hT1 (by omega : 1 ≤ T - 1), sum_wsdSchedule_of_ge hT1 le_rfl,
      sum_wsdSchedule_of_ge (by omega) (by omega), sum_sq_wsdSchedule_of_ge (by omega) (by omega),
      Nat.cast_sub hT1, Nat.cast_one, show (T : ℝ) + 1 - 1 = (T : ℝ) by ring,
      show (T : ℝ) + 1 - ((T : ℝ) - 1) = 2 by ring, show (T : ℝ) + 2 - (T : ℝ) = 2 by ring,
      show (T : ℝ) + 1 - (T : ℝ) = 1 by ring, show (T : ℝ) + 2 - ((T : ℝ) - 1) = 3 by ring,
      show 2 * (T : ℝ) + 3 - 2 * ((T : ℝ) - 1) = 5 by ring]
    field_simp [hT_ne]; ring
  rw [h_T_sub_1]; linarith

private lemma omegaBound_modifiedLinearSchedule_le {T : ℕ} (hT : 4 ≤ T)
    {D G : ℝ} (hD : 0 < D) (hG : 0 < G) :
    omegaBound (modifiedLinearSchedule T) (fun _ ↦ G) D
        (optimalBaseLR (wsdSchedule 1 T) (fun _ ↦ G) D T) T ≤
      D * G * Real.sqrt ((4 / ((T : ℝ) + ((1 : ℕ) : ℝ))) *
        (wsdLambda1 1 T + wsdLambda2 1 T - wsdLambda3 1 T + wsdLambda4 1 T)) := by
  have hT1 : 1 ≤ T := by omega
  have hT_gt : 1 < T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  set A : ℝ := termT1 (wsdSchedule 1 T) D T
  set A' : ℝ := termT1 (modifiedLinearSchedule T) D T
  set B : ℝ := termT2 (wsdSchedule 1 T) (fun _ ↦ G) T
  set B' : ℝ := termT2 (modifiedLinearSchedule T) (fun _ ↦ G) T
  set BL : ℝ := G ^ 2 * (wsdLambda1 1 T + wsdLambda2 1 T - wsdLambda3 1 T + wsdLambda4 1 T)
  have hA_pos : 0 < A := termT1_pos hT1 (ne_of_gt hD) (fun t ht ↦ wsdSchedule_pos hT1 ht)
  have hB_pos : 0 < B := termT2_pos hT1 (fun t ht ↦ wsdSchedule_pos hT1 ht) (fun _ _ ↦ hG)
  have hγ_pos : 0 < Real.sqrt (A / B) := Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
  have hA'_le : A' ≤ A := termT1_modifiedLinearSchedule_le hT1 D
  have hB'_le_sub : B' ≤ B - (2 / 3 : ℝ) * (G ^ 2 / (T : ℝ)) :=
    termT2_modifiedLinearSchedule_le hT G
  have hB'_le_B : B' ≤ B := by
    have hpos : 0 ≤ (2 / 3 : ℝ) * (G ^ 2 / (T : ℝ)) := by positivity
    linarith
  have havg_le_BL : (B + B') / 2 ≤ BL := by
    have h1 : (B + B') / 2 ≤ B - (1 / 3 : ℝ) * (G ^ 2 / (T : ℝ)) := by linarith
    have h2 : B - (1 / 3 : ℝ) * (G ^ 2 / (T : ℝ)) ≤ BL := by
      dsimp [B, BL]
      rw [termT2_linearDecaySchedule hT_gt G, wsdLambda_sum_one_eq hT_gt]
      have hT_ge4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
      have hT_add1_pos : (0 : ℝ) < (T : ℝ) + 1 := by linarith
      have hdiff : G ^ 2 * (1 + 1 / (3 * ((T : ℝ) + 1)) + (realHarmonic (T - 1) - 1) / (T : ℝ) +
            1 / ((T : ℝ) - 1) ^ 2 - 1 / ((T : ℝ) * ((T : ℝ) - 1))) -
          (G ^ 2 * (1 + (realHarmonic (T - 1) - 1 / 2) / (T : ℝ)) -
            (1 / 3 : ℝ) * (G ^ 2 / (T : ℝ))) =
          G ^ 2 * (((T : ℝ) - 1) / (6 * (T : ℝ) * ((T : ℝ) + 1)) +
            1 / ((T : ℝ) * ((T : ℝ) - 1) ^ 2)) := by
        field_simp [ne_of_gt hT_pos, ne_of_gt hT1_pos, ne_of_gt hT_add1_pos]; ring
      have hpos : 0 ≤ G ^ 2 * (((T : ℝ) - 1) / (6 * (T : ℝ) * ((T : ℝ) + 1)) +
            1 / ((T : ℝ) * ((T : ℝ) - 1) ^ 2)) :=
        mul_nonneg (sq_nonneg G) (add_nonneg (div_nonneg (by linarith) (by positivity))
          (by positivity))
      linarith
    linarith
  have havg_le_B : (B + B') / 2 ≤ B := by linarith
  have hB'_nonneg : 0 ≤ B' :=
    termT2_nonneg (fun t ht ↦ le_of_lt (modifiedLinearSchedule_pos hT1 ht))
  have havg_nonneg : 0 ≤ (B + B') / 2 := by linarith
  have havg_sq : ((B + B') / 2) ^ 2 ≤ B * BL := by
    calc ((B + B') / 2) ^ 2 = ((B + B') / 2) * ((B + B') / 2) := sq _
      _ ≤ B * BL := mul_le_mul havg_le_B havg_le_BL havg_nonneg (le_of_lt hB_pos)
  have havg_le_sqrt : (B + B') / 2 ≤ Real.sqrt (B * BL) := by
    rw [← Real.sqrt_sq havg_nonneg]; exact Real.sqrt_le_sqrt havg_sq
  have homega_le : omegaBound (modifiedLinearSchedule T) (fun _ ↦ G) D
        (optimalBaseLR (wsdSchedule 1 T) (fun _ ↦ G) D T) T ≤ 2 * Real.sqrt (A * BL) := by
    rw [omegaBound_def, optimalBaseLR_def]
    change A' / Real.sqrt (A / B) + Real.sqrt (A / B) * B' ≤ 2 * Real.sqrt (A * BL)
    have hdiv_le : A' / Real.sqrt (A / B) ≤ A / Real.sqrt (A / B) :=
      div_le_div_of_nonneg_right hA'_le (le_of_lt hγ_pos)
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hA_pos)
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hB_pos)
    have hsqrtA_ne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA_pos)
    have hsqrtB_ne : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB_pos)
    have hEq : A / Real.sqrt (A / B) + Real.sqrt (A / B) * B' =
        2 * (Real.sqrt A / Real.sqrt B) * ((B + B') / 2) := by
      rw [Real.sqrt_div (le_of_lt hA_pos)]; field_simp [hsqrtA_ne, hsqrtB_ne]; nlinarith
    have hEq2 :
        2 * (Real.sqrt A / Real.sqrt B) * Real.sqrt (B * BL) = 2 * Real.sqrt (A * BL) := by
      rw [Real.sqrt_mul (le_of_lt hB_pos), Real.sqrt_mul (le_of_lt hA_pos)]; field_simp [hsqrtB_ne]
    have hmul := mul_le_mul_of_nonneg_left havg_le_sqrt
      (show 0 ≤ 2 * (Real.sqrt A / Real.sqrt B) by positivity)
    linarith
  have hRHS_eq : 2 * Real.sqrt (A * BL) =
      D * G * Real.sqrt ((4 / ((T : ℝ) + ((1 : ℕ) : ℝ))) *
        (wsdLambda1 1 T + wsdLambda2 1 T - wsdLambda3 1 T + wsdLambda4 1 T)) := by
    have hAB_eq : A * BL = (D * G / 2) ^ 2 * ((4 / ((T : ℝ) + ((1 : ℕ) : ℝ))) *
        (wsdLambda1 1 T + wsdLambda2 1 T - wsdLambda3 1 T + wsdLambda4 1 T)) := by
      dsimp [A, BL]; rw [termT1_wsdSchedule le_rfl hT1 D]; ring
    rw [hAB_eq, Real.sqrt_mul (sq_nonneg (D * G / 2)),
      Real.sqrt_sq (by positivity : 0 ≤ D * G / 2)]; ring
  linarith

end TerminalWeightAndLinearDecay

/-! ### 2. Main Theorems: `WSD`, Linear Decay, and Log-Free Cooldown Bounds -/

section WSDTheorems

private lemma iterate_eq_init_of_baseLR_zero {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsSGDTrajectory ℙ ν f T 0 η x₁ x g s) :
    ∀ t ∈ Finset.Icc 1 (T + 1), ∀ ω, x t ω = x₁ := by
  rw [isSGDTrajectory_iff] at htraj; intro t ht; simp only [Finset.mem_Icc] at ht
  induction t, ht.1 using Nat.le_induction with
  | base => intro ω; exact htraj.init ω
  | succ m hm ih =>
    intro ω; have hm_le : m ≤ T := by omega
    rw [htraj.step m (Finset.mem_Icc.mpr ⟨hm, hm_le⟩) ω, zero_mul, zero_smul, sub_zero]
    exact ih ⟨hm, le_trans hm_le (Nat.le_succ T)⟩ ω

/-- **Last-iterate suboptimality bound for the `WSD` schedule**
(Theorem G.1, `appendix.tex:601-609`): for any $1 \le T_0 < T$, any
samplewise convex objective $f$ with second-moment subgradient bound $\mathbb{E}\|g_t\|^2 \le G^2$
($G > 0$), initial distance $D = \|x_1 - x_\star\|$, and optimal base learning-rate
$\gamma = \gamma^\star$,
$$\mathbb{E}[f(x_T) - f(x_\star)] \le D G \sqrt{\frac{4}{T + T_0}
  \left(\Lambda_1 + \Lambda_2 - \Lambda_3 + \Lambda_4\right)}.$$ -/
theorem wsd_last_iterate_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T₀ T : ℕ} {γ D G : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (hT₀_pos : 1 ≤ T₀) (hT₀_lt : T₀ < T)
    (htraj : IsSGDTrajectory ℙ ν f T γ (wsdSchedule T₀ T) x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g (fun _ ↦ G))
    (hD_eq : D = ‖x₁ - xStar‖)
    (hγ_eq : γ = optimalBaseLR (wsdSchedule T₀ T) (fun _ ↦ G) D T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      D * G * Real.sqrt ((4 / ((T : ℝ) + (T₀ : ℝ))) *
        (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) := by
  have hT1 : 1 ≤ T := by omega
  have hT₀_le : T₀ ≤ T := le_of_lt hT₀_lt
  have hG_pos : 0 < G := hG.pos (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)
  have hD_nonneg : 0 ≤ D := by rw [hD_eq]; exact norm_nonneg _
  rcases eq_or_lt_of_le hD_nonneg with hD_zero | hD_pos
  · symm at hD_zero
    have hx₁_eq : x₁ = xStar := sub_eq_zero.mp (norm_eq_zero.mp (hD_eq.symm.trans hD_zero))
    have hT1_zero : termT1 (wsdSchedule T₀ T) D T = 0 := by rw [termT1_def, hD_zero]; ring
    have hγ_zero : γ = 0 := by rw [hγ_eq, optimalBaseLR_def, hT1_zero, zero_div, Real.sqrt_zero]
    rw [hγ_zero] at htraj
    have hxT_eq : ∀ ω, x T ω = xStar := fun ω ↦ by
      rw [iterate_eq_init_of_baseLR_zero htraj T
        (Finset.mem_Icc.mpr ⟨hT1, Nat.le_succ T⟩) ω, hx₁_eq]
    simp_rw [hxT_eq, sub_self, integral_zero]
    rw [hD_zero, zero_mul, zero_mul]
  · have hT1_pos : 0 < termT1 (wsdSchedule T₀ T) D T :=
      termT1_pos hT1 (ne_of_gt hD_pos) (fun t ht ↦ wsdSchedule_pos hT₀_le ht)
    have hT2_pos : 0 < termT2 (wsdSchedule T₀ T) (fun _ ↦ G) T :=
      termT2_pos hT1 (fun t ht ↦ wsdSchedule_pos hT₀_le ht) (fun _ _ ↦ hG_pos)
    have hγ_pos : 0 < γ := by
      rw [hγ_eq]
      exact optimalBaseLR_pos hT1 (ne_of_gt hD_pos)
        (fun t ht ↦ wsdSchedule_pos hT₀_le ht) (fun _ _ ↦ hG_pos)
    rcases eq_or_lt_of_le hT₀_pos with hT₀_one | hT₀_ge2
    · subst hT₀_one
      by_cases hT_le3 : T ≤ 3
      · have hsgd := sgd_omegaBound_terminal_indep ℙ ν xStar hconv hT1 hγ_pos htraj hG
          (fun _ _ ↦ rfl) (fun t ht ↦ wsdSchedule_pos hT₀_le ht)
        rw [← hD_eq, hγ_eq, omegaBound_at_optimalBaseLR D (le_of_lt hT1_pos) hT2_pos] at hsgd
        have hprod_le : termT1 (wsdSchedule 1 T) D T * termT2 (wsdSchedule 1 T) (fun _ ↦ G) T ≤
            (D * G / 2) ^ 2 * ((4 / ((T : ℝ) + ((1 : ℕ) : ℝ))) *
              (wsdLambda1 1 T + wsdLambda2 1 T - wsdLambda3 1 T + wsdLambda4 1 T)) := by
          calc termT1 (wsdSchedule 1 T) D T * termT2 (wsdSchedule 1 T) (fun _ ↦ G) T
              ≤ termT1 (wsdSchedule 1 T) D T * (G ^ 2 * (wsdLambda1 1 T + wsdLambda2 1 T -
                  wsdLambda3 1 T + wsdLambda4 1 T)) :=
                mul_le_mul_of_nonneg_left
                  (termT2_linearDecay_le_of_le_three hT₀_lt hT_le3 G) (le_of_lt hT1_pos)
            _ = (D * G / 2) ^ 2 * ((4 / ((T : ℝ) + ((1 : ℕ) : ℝ))) *
                  (wsdLambda1 1 T + wsdLambda2 1 T - wsdLambda3 1 T + wsdLambda4 1 T)) := by
                rw [termT1_wsdSchedule le_rfl hT₀_le D]; ring
        have hsqrt := Real.sqrt_le_sqrt hprod_le
        rw [Real.sqrt_mul (sq_nonneg (D * G / 2)),
          Real.sqrt_sq (by positivity : 0 ≤ D * G / 2)] at hsqrt
        linarith
      · have hT_ge4 : 4 ≤ T := by omega
        have hsgd := sgd_omegaBound_terminal_indep ℙ ν xStar hconv hT1 hγ_pos htraj hG
          (fun t ht ↦ modifiedLinearSchedule_eq_of_lt
            (by have := (Finset.mem_Icc.mp ht).2; omega))
          (fun t ht ↦ modifiedLinearSchedule_pos hT1 ht)
        rw [← hD_eq, hγ_eq] at hsgd
        exact le_trans hsgd (omegaBound_modifiedLinearSchedule_le hT_ge4 hD_pos hG_pos)
    · have hsgd := sgd_omegaBound_terminal_indep ℙ ν xStar hconv hT1 hγ_pos htraj hG
        (fun _ _ ↦ rfl) (fun t ht ↦ wsdSchedule_pos hT₀_le ht)
      rw [← hD_eq, hγ_eq, omegaBound_at_optimalBaseLR D (le_of_lt hT1_pos) hT2_pos] at hsgd
      exact le_trans hsgd
        (two_mul_sqrt_termT1_termT2_wsdSchedule_le hT₀_ge2 hT₀_lt hD_nonneg (le_of_lt hG_pos))

/-- **Shortened last-iterate suboptimality bound for the `WSD` schedule**
(Theorem 3.4, `paper.tex:330-339`): combines the exact
Theorem G.1 bound (`wsd_last_iterate_bound`) with the asymptotic vanishing
$\Lambda_4(T_0, T) = o(1)$ as $T \to \infty$ for both fixed $T_0$ and proportional cooldown
$T_0 = \lfloor \beta T \rfloor$ ($\beta \in [0, 1)$). -/
theorem wsd_last_iterate_bound_shortened {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T₀ T : ℕ} {γ D G : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (hT₀_pos : 1 ≤ T₀) (hT₀_lt : T₀ < T)
    (htraj : IsSGDTrajectory ℙ ν f T γ (wsdSchedule T₀ T) x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g (fun _ ↦ G))
    (hD_eq : D = ‖x₁ - xStar‖)
    (hγ_eq : γ = optimalBaseLR (wsdSchedule T₀ T) (fun _ ↦ G) D T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      D * G * Real.sqrt ((4 / ((T : ℝ) + (T₀ : ℝ))) *
        (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) ∧
    ((∀ T₀' : ℕ, Filter.Tendsto (fun T' ↦ wsdLambda4 T₀' T') Filter.atTop (nhds 0)) ∧
     (∀ {β : ℝ}, 0 ≤ β → β < 1 →
       Filter.Tendsto (fun T' : ℕ ↦ wsdLambda4 (Nat.floor (β * (T' : ℝ))) T')
         Filter.atTop (nhds 0))) :=
  ⟨wsd_last_iterate_bound ℙ ν xStar hconv hT₀_pos hT₀_lt htraj hG hD_eq hγ_eq,
    ⟨wsdLambda4_tendsto_zero_fixed, fun hβ0 hβ1 ↦ wsdLambda4_tendsto_zero_proportional hβ0 hβ1⟩⟩

/-- **Exact linear-decay ($T_0 = 1$) last-iterate suboptimality bound**
(Appendix G, `appendix.tex:627`): for `linearDecaySchedule T` ($T > 1$)
at $\gamma = \gamma^\star$,
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  \frac{2 D G}{\sqrt{T + 1}} \sqrt{1 + \frac{H_{T - 1} - 1/2}{T}}.$$ -/
theorem linearDecaySchedule_last_iterate_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ D G : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f) (hT : 1 < T)
    (htraj : IsSGDTrajectory ℙ ν f T γ (linearDecaySchedule T) x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g (fun _ ↦ G))
    (hD_eq : D = ‖x₁ - xStar‖)
    (hγ_eq : γ = optimalBaseLR (linearDecaySchedule T) (fun _ ↦ G) D T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (2 * D * G / Real.sqrt ((T : ℝ) + 1)) *
        Real.sqrt (1 + (realHarmonic (T - 1) - 1 / 2) / (T : ℝ)) := by
  have hT1 : 1 ≤ T := le_of_lt hT
  have hG_pos : 0 < G := hG.pos (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)
  have hD_nonneg : 0 ≤ D := by rw [hD_eq]; exact norm_nonneg _
  rcases eq_or_lt_of_le hD_nonneg with hD_zero | hD_pos
  · symm at hD_zero
    have hx₁_eq : x₁ = xStar := sub_eq_zero.mp (norm_eq_zero.mp (hD_eq.symm.trans hD_zero))
    have hT1_zero : termT1 (linearDecaySchedule T) D T = 0 := by rw [termT1_def, hD_zero]; ring
    have hγ_zero : γ = 0 := by rw [hγ_eq, optimalBaseLR_def, hT1_zero, zero_div, Real.sqrt_zero]
    rw [hγ_zero] at htraj
    have hxT_eq : ∀ ω, x T ω = xStar := fun ω ↦ by
      rw [iterate_eq_init_of_baseLR_zero htraj T
        (Finset.mem_Icc.mpr ⟨hT1, Nat.le_succ T⟩) ω, hx₁_eq]
    simp_rw [hxT_eq, sub_self, integral_zero]
    rw [hD_zero, mul_zero, zero_mul, zero_div, zero_mul]
  · refine (convex_optimal_base_lr_bound_of_dist_le ℙ ν xStar hconv htraj hG hT1
      (fun t ht ↦ linearDecaySchedule_pos hT1 ht) hD_eq.symm.le hD_pos hγ_eq).trans_eq ?_
    exact two_mul_sqrt_termT1_termT2_linearDecaySchedule hT hD_pos.le hG_pos.le

/-- **Linear-decay last-iterate bound comparing to Defazio et al. (2023a, Thm. 13)**
(Appendix G, `appendix.tex:627`):
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  \left(2 + \frac{H_{T - 1} - 2/3}{T + 1}\right) \frac{D G}{\sqrt{T}}.$$ -/
theorem linearDecaySchedule_last_iterate_bound_le {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ D G : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f) (hT : 1 < T)
    (htraj : IsSGDTrajectory ℙ ν f T γ (linearDecaySchedule T) x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g (fun _ ↦ G))
    (hD_eq : D = ‖x₁ - xStar‖)
    (hγ_eq : γ = optimalBaseLR (linearDecaySchedule T) (fun _ ↦ G) D T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (2 + (realHarmonic (T - 1) - 2 / 3) / ((T : ℝ) + 1)) * (D * G / Real.sqrt (T : ℝ)) := by
  have hT1 : 1 ≤ T := le_of_lt hT
  have hG_pos : 0 < G := hG.pos (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)
  have hD_nonneg : 0 ≤ D := by rw [hD_eq]; exact norm_nonneg _
  refine (linearDecaySchedule_last_iterate_bound ℙ ν xStar hconv hT htraj hG hD_eq hγ_eq).trans ?_
  rw [← two_mul_sqrt_termT1_termT2_linearDecaySchedule hT hD_nonneg hG_pos.le]
  exact two_mul_sqrt_termT1_termT2_linearDecaySchedule_le hT hD_nonneg hG_pos.le

/-- **Logarithmic-in-$T$-free upper bound on $\Lambda_2$** (Section 3.2, `paper.tex:342`):
for all $1 \le T_0 < T$, the harmonic difference $\Lambda_2 = H_{T + T_0 - 2} - H_{T - T_0 + 1}$
satisfies
$$\Lambda_2 \le 1 + \ln\left(\frac{T + T_0}{T - T_0}\right),$$
which depends only on the ratio $\frac{T + T_0}{T - T_0}$ and eliminates the $\ln T$ growth present
in the constant schedule. -/
theorem wsdLambda2_le_one_add_log_ratio {T₀ T : ℕ} (h1 : 1 ≤ T₀) (hT₀ : T₀ < T) :
    wsdLambda2 T₀ T ≤ 1 + Real.log (((T : ℝ) + (T₀ : ℝ)) / ((T : ℝ) - (T₀ : ℝ))) := by
  rw [wsdLambda2_def]
  have hT₀_pos_R : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast h1
  have hT₀_lt_R : (T₀ : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hT₀
  have h_upper : realHarmonic (T + T₀ - 2) ≤ 1 + Real.log ((T : ℝ) + (T₀ : ℝ)) := by
    have ht1 : 1 ≤ T + T₀ - 2 := by omega
    have hb1 := (bound_harmonic_number ht1).2.2.2.2
    have hcast1 : ((T + T₀ - 2 : ℕ) : ℝ) ≤ (T : ℝ) + (T₀ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]; linarith
    linarith [Real.log_le_log (Nat.cast_pos.mpr ht1) hcast1]
  have h_lower : Real.log ((T : ℝ) - (T₀ : ℝ)) ≤ realHarmonic (T - T₀ + 1) := by
    have ht2 : 1 ≤ T - T₀ + 1 := by omega
    obtain ⟨_, h2, h3, h4, _⟩ := bound_harmonic_number ht2
    have hcast2 : (T : ℝ) - (T₀ : ℝ) ≤ ((T - T₀ + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (le_of_lt hT₀), Nat.cast_one]; linarith
    have hlog_le : Real.log (((T - T₀ + 1 : ℕ) : ℝ) + 1) ≤ realHarmonic (T - T₀ + 1) := by linarith
    exact le_trans (Real.log_le_log (by linarith) hcast2) hlog_le
  rw [Real.log_div (by linarith) (by linarith)]; linarith

/-- Under a proportional cooldown start $T_0 = \beta T$ with $1 \le T_0 < T$ (Section 3.2,
`paper.tex:341-342`), the harmonic difference term $\Lambda_2$ is bounded above by the
horizon-independent constant $1 + \ln\left(\frac{1 + \beta}{1 - \beta}\right)$. -/
theorem wsdLambda2_le_one_add_log_of_proportional {T₀ T : ℕ} {β : ℝ}
    (h1 : 1 ≤ T₀) (hT₀ : T₀ < T) (hβ : (T₀ : ℝ) = β * (T : ℝ)) :
    wsdLambda2 T₀ T ≤ 1 + Real.log ((1 + β) / (1 - β)) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio : (((T : ℝ) + (T₀ : ℝ)) / ((T : ℝ) - (T₀ : ℝ))) = (1 + β) / (1 - β) := by
    rw [hβ, show ((T : ℝ) + β * (T : ℝ)) / ((T : ℝ) - β * (T : ℝ)) =
      ((1 + β) * (T : ℝ)) / ((1 - β) * (T : ℝ)) by ring,
      mul_div_mul_right (1 + β) (1 - β) hT_ne]
  rw [← hratio]; exact wsdLambda2_le_one_add_log_ratio h1 hT₀

/-- **Proportional-cooldown logarithmic-in-$T$-free suboptimality bound**
(Section 3.2, `paper.tex:341-348`): under $1 \le T_0 < T$ and $T_0 = \beta T$ (which implies
$\beta \in (0, 1)$), substituting $\Lambda_1 = \frac{2}{3} + \frac{1 + 2\beta}{3(1 + \beta)}$ and
$\Lambda_2 \le 1 + \ln\left(\frac{1 + \beta}{1 - \beta}\right)$ into Theorem G.1 yields
$$\mathbb{E}[f(x_T) - f(x_\star)] \le \frac{D G}{\sqrt{T}}
  \sqrt{\frac{4}{1 + \beta} \left(\frac{5}{3} + \frac{1 + 2\beta}{3(1 + \beta)} - \Lambda_3
    + \ln\left(\frac{1 + \beta}{1 - \beta}\right) + \Lambda_4\right)}.$$ -/
theorem wsd_last_iterate_bound_proportional_log {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T₀ T : ℕ} {γ D G β : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (hT₀_pos : 1 ≤ T₀) (hT₀_lt : T₀ < T) (hβ : (T₀ : ℝ) = β * (T : ℝ))
    (htraj : IsSGDTrajectory ℙ ν f T γ (wsdSchedule T₀ T) x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g (fun _ ↦ G))
    (hD_eq : D = ‖x₁ - xStar‖)
    (hγ_eq : γ = optimalBaseLR (wsdSchedule T₀ T) (fun _ ↦ G) D T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (D * G / Real.sqrt (T : ℝ)) * Real.sqrt ((4 / (1 + β)) *
        (5 / 3 + (1 + 2 * β) / (3 * (1 + β)) - wsdLambda3 T₀ T +
          Real.log ((1 + β) / (1 - β)) + wsdLambda4 T₀ T)) := by
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_nonneg : 0 ≤ D := by rw [hD_eq]; exact norm_nonneg _
  have hG_nonneg : 0 ≤ G := (hG.pos (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)).le
  have hbase := wsd_last_iterate_bound ℙ ν xStar hconv hT₀_pos hT₀_lt htraj hG hD_eq hγ_eq
  have hL1 := wsdLambda1_of_proportional hT1 hβ
  have hL2 := wsdLambda2_le_one_add_log_of_proportional hT₀_pos hT₀_lt hβ
  have hinner_le :
      wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T ≤
        5 / 3 + (1 + 2 * β) / (3 * (1 + β)) - wsdLambda3 T₀ T +
          Real.log ((1 + β) / (1 - β)) + wsdLambda4 T₀ T := by
    rw [hL1]; linarith
  have hfac_eq : 4 / ((T : ℝ) + (T₀ : ℝ)) = (1 / (T : ℝ)) * (4 / (1 + β)) := by
    rw [hβ, show (T : ℝ) + β * (T : ℝ) = (T : ℝ) * (1 + β) by ring,
      div_mul_div_comm, one_mul]
  have hfac_nonneg : 0 ≤ 4 / ((T : ℝ) + (T₀ : ℝ)) := by positivity
  have hrad_le : (4 / ((T : ℝ) + (T₀ : ℝ))) *
        (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T) ≤
      (1 / (T : ℝ)) * ((4 / (1 + β)) *
        (5 / 3 + (1 + 2 * β) / (3 * (1 + β)) - wsdLambda3 T₀ T +
          Real.log ((1 + β) / (1 - β)) + wsdLambda4 T₀ T)) := by
    calc (4 / ((T : ℝ) + (T₀ : ℝ))) *
          (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)
        ≤ (4 / ((T : ℝ) + (T₀ : ℝ))) *
          (5 / 3 + (1 + 2 * β) / (3 * (1 + β)) - wsdLambda3 T₀ T +
            Real.log ((1 + β) / (1 - β)) + wsdLambda4 T₀ T) :=
          mul_le_mul_of_nonneg_left hinner_le hfac_nonneg
      _ = (1 / (T : ℝ)) * ((4 / (1 + β)) *
          (5 / 3 + (1 + 2 * β) / (3 * (1 + β)) - wsdLambda3 T₀ T +
            Real.log ((1 + β) / (1 - β)) + wsdLambda4 T₀ T)) := by
          rw [hfac_eq, mul_assoc]
  have hsqrt_le : Real.sqrt ((4 / ((T : ℝ) + (T₀ : ℝ))) *
        (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) ≤
      (1 / Real.sqrt (T : ℝ)) * Real.sqrt ((4 / (1 + β)) *
        (5 / 3 + (1 + 2 * β) / (3 * (1 + β)) - wsdLambda3 T₀ T +
          Real.log ((1 + β) / (1 - β)) + wsdLambda4 T₀ T)) := by
    have h1 := Real.sqrt_le_sqrt hrad_le
    rw [Real.sqrt_mul (one_div_nonneg.mpr hT_pos.le), Real.sqrt_div zero_le_one,
      Real.sqrt_one] at h1
    exact h1
  calc (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ)
      ≤ D * G * Real.sqrt ((4 / ((T : ℝ) + (T₀ : ℝ))) *
          (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) := hbase
    _ ≤ D * G * ((1 / Real.sqrt (T : ℝ)) * Real.sqrt ((4 / (1 + β)) *
          (5 / 3 + (1 + 2 * β) / (3 * (1 + β)) - wsdLambda3 T₀ T +
            Real.log ((1 + β) / (1 - β)) + wsdLambda4 T₀ T))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hD_nonneg hG_nonneg)
    _ = (D * G / Real.sqrt (T : ℝ)) * Real.sqrt ((4 / (1 + β)) *
          (5 / 3 + (1 + 2 * β) / (3 * (1 + β)) - wsdLambda3 T₀ T +
            Real.log ((1 + β) / (1 - β)) + wsdLambda4 T₀ T)) := by ring

end WSDTheorems

/-! ### 3. Intended-Domain Non-Vacuity for `WSD` on $\ell_\infty$-Norm Regression -/

section WSDWitnesses

/-- **Deterministic intended-domain non-vacuity witness for `wsd_last_iterate_bound`**:
in any dimension $d + 1 \ge 1$ and row count $m + 1 \ge 1$, for all $1 \le T_0 < T$, the
`wsdSchedule T₀ T` with optimal base learning-rate $\gamma^\star$ produces a non-degenerate
trajectory on $\ell_\infty$-norm regression satisfying Theorem G.1 (`wsd_last_iterate_bound`)
and the log-ratio bound (`wsdLambda2_le_one_add_log_ratio`). -/
theorem exists_lInfRegression_wsd_last_iterate_bound_witness
    (d m : ℕ) {T₀ T : ℕ} (hT₀_pos : 1 ≤ T₀) (hT₀_lt : T₀ < T) :
    let P : Measure Unit := Measure.dirac ()
    let ν : Measure Unit := Measure.dirac ()
    let γ : ℝ := optimalBaseLR (wsdSchedule T₀ T) (fun _ ↦ 1) 1 T
    ∃ (A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1))) (b : Fin (m + 1) → ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin (d + 1)))
      (x g : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1))) (s : ℕ → Unit → Unit),
      let f : EuclideanSpace ℝ (Fin (d + 1)) → Unit → ℝ := fun z _ ↦ lInfRegressionLoss A b z
      0 < γ ∧ x₁ ≠ xStar ∧ ‖x₁ - xStar‖ = 1 ∧
      expectedObjective ν f xStar = 0 ∧ expectedObjective ν f x₁ = 1 ∧
      IsSampleConvex f ∧ IsSGDTrajectory P ν f T γ (wsdSchedule T₀ T) x₁ x g s ∧
      HasGradNormSqBound P T g (fun _ ↦ 1) ∧
      (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂P) ≤
        ‖x₁ - xStar‖ * 1 * Real.sqrt ((4 / ((T : ℝ) + (T₀ : ℝ))) *
          (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) ∧
      wsdLambda2 T₀ T ≤ 1 + Real.log (((T : ℝ) + (T₀ : ℝ)) / ((T : ℝ) - (T₀ : ℝ))) := by
  dsimp only
  set P : Measure Unit := Measure.dirac (); set ν : Measure Unit := Measure.dirac ()
  set γ : ℝ := optimalBaseLR (wsdSchedule T₀ T) (fun _ ↦ 1) 1 T
  have hT1 : 1 ≤ T := by omega
  have hT₀_le : T₀ ≤ T := le_of_lt hT₀_lt
  have hγ_pos : 0 < γ :=
    optimalBaseLR_pos hT1 one_ne_zero (fun t ht ↦ wsdSchedule_pos hT₀_le ht) (fun _ _ ↦ zero_lt_one)
  obtain ⟨A, b, x₁, xStar, x, g, s, hx_ne, hnorm1, hstar0, hx1_1, hconv, htraj, hG, _⟩ :=
    exists_lInfRegression_sgdTrajectory_witness d m T γ (wsdSchedule T₀ T)
  exact ⟨A, b, x₁, xStar, x, g, s, hγ_pos, hx_ne, hnorm1, hstar0, hx1_1, hconv, htraj, hG,
    wsd_last_iterate_bound P ν xStar hconv hT₀_pos hT₀_lt htraj hG rfl (by rw [hnorm1]),
    wsdLambda2_le_one_add_log_ratio hT₀_pos hT₀_lt⟩

/-- **Genuine stochastic `Measure.pi` intended-domain non-vacuity witness for
`wsd_last_iterate_bound`**:
equipping `Ω = Fin T → Bool` with the uniform product probability measure `Measure.pi ν` and the
tilted $\ell_\infty$-norm regression objective, the `wsdSchedule T₀ T` at $\gamma = \gamma^\star$
yields genuinely random trajectories (`x 2 ω₁ ≠ x 2 ω₂` since $T \ge 2$) satisfying Theorem G.1. -/
theorem exists_lInfRegression_stochastic_wsd_last_iterate_bound_witness
    (d m : ℕ) {T₀ T : ℕ} (hT₀_pos : 1 ≤ T₀) (hT₀_lt : T₀ < T) :
    let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Fin T → Bool) := Measure.pi fun _ ↦ ν
    let γ : ℝ := optimalBaseLR (wsdSchedule T₀ T) (fun _ ↦ 3 / 2) 1 T
    IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧
    ∃ (A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1))) (b : Fin (m + 1) → ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin (d + 1)))
      (x g : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 1)))
      (s : ℕ → (Fin T → Bool) → Bool),
      let f : EuclideanSpace ℝ (Fin (d + 1)) → Bool → ℝ := fun z b₀ ↦
        lInfRegressionLoss A b z + (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ⟪A 0, z⟫_ℝ
      0 < γ ∧ x₁ ≠ xStar ∧ ‖x₁ - xStar‖ = 1 ∧
      expectedObjective ν f xStar = 0 ∧ expectedObjective ν f x₁ = 1 ∧
      IsSampleConvex f ∧
      @IsSGDTrajectory (d + 1) (Fin T → Bool) Bool _ _ P ν f T γ (wsdSchedule T₀ T) x₁ x g s ∧
      HasGradNormSqBound P T g (fun _ ↦ 3 / 2) ∧
      (∀ t ∈ Finset.Icc 1 T, P {ω | s t ω = true} = 1 / 2) ∧
      (∃ ω₁ ω₂, x 2 ω₁ ≠ x 2 ω₂) ∧
      (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂P) ≤
        ‖x₁ - xStar‖ * (3 / 2 : ℝ) * Real.sqrt ((4 / ((T : ℝ) + (T₀ : ℝ))) *
          (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) := by
  dsimp only
  let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let P : Measure (Fin T → Bool) := Measure.pi fun _ ↦ ν
  let γ : ℝ := optimalBaseLR (wsdSchedule T₀ T) (fun _ ↦ 3 / 2) 1 T
  have hT1 : 1 ≤ T := by omega
  have hT2 : 2 ≤ T := by omega
  have hT₀_le : T₀ ≤ T := le_of_lt hT₀_lt
  have hγ_pos : 0 < γ :=
    optimalBaseLR_pos hT1 one_ne_zero (fun t ht ↦ wsdSchedule_pos hT₀_le ht) fun _ _ ↦ by norm_num
  have hstep1_ne : γ * wsdSchedule T₀ T 1 ≠ 0 :=
    (mul_pos hγ_pos (wsdSchedule_pos hT₀_le (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩))).ne'
  obtain ⟨hP, hν, A, b, x₁, xStar, x, g, s,
      hx_ne, hnorm1, hstar0, hx1_1, hconv, htraj, hG, hprob, hstoch⟩ :=
    exists_lInfRegression_stochastic_sgdTrajectory_witness d m hT1 γ (wsdSchedule T₀ T)
  have : IsProbabilityMeasure P := hP
  have : IsProbabilityMeasure ν := hν
  exact ⟨hP, hν, A, b, x₁, xStar, x, g, s, hγ_pos, hx_ne, hnorm1, hstar0, hx1_1, hconv, htraj,
    hG, hprob, hstoch hT2 hstep1_ne,
    wsd_last_iterate_bound P ν xStar hconv hT₀_pos hT₀_lt htraj hG rfl (by rw [hnorm1])⟩

end WSDWitnesses

end Papers.arxiv_2501_18965
