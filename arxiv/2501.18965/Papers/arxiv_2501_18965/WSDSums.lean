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

public import Papers.arxiv_2501_18965.BoundFunctionals

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tail Sums, Schedule Terms, and Algebraic Bounds for `WSD` and Linear Decay

This module formalizes the closed-form tail sums, sums of squares, schedule functional components
$\Lambda_1, \Lambda_2, \Lambda_3, \Lambda_4$ and $\Omega_1, \Omega_2, \Omega_3$, the exact and
upper-bound evaluations of $\mathcal{T}_1$, $\mathcal{T}_2$, and
$2\sqrt{\mathcal{T}_1 \mathcal{T}_2}$, and the asymptotic vanishing of $\Lambda_4$ and
proportional-cooldown limits for the warmup-stable-decay (`WSD`) and linear-decay learning-rate
schedules from Section 3.2 and Appendix G of Fabian Schaipp, Alexander Hägele, Adrien Taylor,
Umut Simsekli, and Francis Bach, *The Surprising Agreement Between Convex Optimization Theory and
Learning-Rate Scheduling for Large Model Training* (`arXiv:2501.18965v2`), under standard Lean
axioms.

## Main declarations

- **Schedule terms $\Lambda_1, \Lambda_2, \Lambda_3, \Lambda_4$**:
  `Papers.arxiv_2501_18965.wsdLambda1`, `Papers.arxiv_2501_18965.wsdLambda2`,
  `Papers.arxiv_2501_18965.wsdLambda3`, `Papers.arxiv_2501_18965.wsdLambda4`.
- **Closed-form tail sums and sums of squares for `wsdSchedule`**:
  `Papers.arxiv_2501_18965.sum_wsdSchedule_of_ge`,
  `Papers.arxiv_2501_18965.sum_wsdSchedule_of_le`,
  `Papers.arxiv_2501_18965.sum_wsdSchedule_one`,
  `Papers.arxiv_2501_18965.sum_sq_wsdSchedule_of_ge`,
  `Papers.arxiv_2501_18965.sum_sq_wsdSchedule_of_le`.
- **Evaluations and upper bounds for $\mathcal{T}_1, \mathcal{T}_2, \Omega_1, \Omega_2, \Omega_3$**:
  `Papers.arxiv_2501_18965.termT1_wsdSchedule`,
  `Papers.arxiv_2501_18965.first_part_termT2_wsdSchedule_le`,
  `Papers.arxiv_2501_18965.wsdOmega1`, `Papers.arxiv_2501_18965.wsdOmega2`,
  `Papers.arxiv_2501_18965.wsdOmega3`, `Papers.arxiv_2501_18965.wsdOmega2_eq`,
  `Papers.arxiv_2501_18965.two_thirds_wsdOmega2_le`,
  `Papers.arxiv_2501_18965.sum_telescoping_wsdOmega3`,
  `Papers.arxiv_2501_18965.wsdOmega1_le`, `Papers.arxiv_2501_18965.termT2_wsdSchedule_le`,
  `Papers.arxiv_2501_18965.two_mul_sqrt_termT1_termT2_wsdSchedule_le`.
- **Linear-decay ($T_0 = 1$) exact closed forms and Defazio upper comparison**:
  `Papers.arxiv_2501_18965.termT2_linearDecaySchedule`,
  `Papers.arxiv_2501_18965.two_mul_sqrt_termT1_termT2_linearDecaySchedule`,
  `Papers.arxiv_2501_18965.two_mul_sqrt_termT1_termT2_linearDecaySchedule_le`.
- **Asymptotic vanishing of $\Lambda_4$ and proportional-cooldown limits**:
  `Papers.arxiv_2501_18965.realHarmonic_div_tendsto_zero`,
  `Papers.arxiv_2501_18965.wsdLambda4_tendsto_zero_of_sub_tendsto`,
  `Papers.arxiv_2501_18965.wsdLambda4_tendsto_zero_fixed`,
  `Papers.arxiv_2501_18965.wsdLambda4_tendsto_zero_proportional`,
  `Papers.arxiv_2501_18965.wsdLambda3_proportional_tendsto`,
  `Papers.arxiv_2501_18965.wsdLambda1_of_proportional`,
  `Papers.arxiv_2501_18965.wsd_proportional_asymptotic_const`.

## Source correspondence

- Section 3.2, Theorem 3.4 (`paper.tex:330-350`):
  `wsdLambda1`, `wsdLambda2`, `wsdLambda3`, `wsdLambda4`,
  `wsdLambda4_tendsto_zero_of_sub_tendsto`, `wsdLambda4_tendsto_zero_fixed`,
  `wsdLambda4_tendsto_zero_proportional`, `wsdLambda3_proportional_tendsto`,
  `wsdLambda1_of_proportional`, `wsd_proportional_asymptotic_const`.
- Appendix G, Theorem G.1 (`appendix.tex:597-742`): `realHarmonic_div_tendsto_zero`
  (`appendix.tex:610`),
  all tail-sum, $\Omega_1/\Omega_2/\Omega_3$, `WSD`, and linear-decay identities and upper bounds
  (`appendix.tex:627` for the Defazio comparison).

## Formalization notes

None.
-/

public section

open BigOperators

namespace Papers.arxiv_2501_18965

/-! ### 1. Schedule Functional Components $\Lambda_1, \Lambda_2, \Lambda_3, \Lambda_4$ -/

section LambdaComponents

/-- The first schedule term $\Lambda_1 := \frac{2}{3} + \frac{T + 2 T_0}{3 (T + T_0)}$ in the
`WSD` suboptimality bound. -/
noncomputable def wsdLambda1 (T₀ T : ℕ) : ℝ :=
  (2 / 3 : ℝ) + ((T : ℝ) + 2 * (T₀ : ℝ)) / (3 * ((T : ℝ) + (T₀ : ℝ)))

/-- Definitional unfolding of `wsdLambda1`. -/
theorem wsdLambda1_def (T₀ T : ℕ) :
    wsdLambda1 T₀ T =
      (2 / 3 : ℝ) + ((T : ℝ) + 2 * (T₀ : ℝ)) / (3 * ((T : ℝ) + (T₀ : ℝ))) := by rfl

/-- The second schedule term $\Lambda_2 := H_{T + T_0 - 2} - H_{T - T_0 + 1}$ in the `WSD`
suboptimality bound, capturing the harmonic number difference across the cooldown window. -/
noncomputable def wsdLambda2 (T₀ T : ℕ) : ℝ :=
  realHarmonic (T + T₀ - 2) - realHarmonic (T - T₀ + 1)

/-- Definitional unfolding of `wsdLambda2`. -/
theorem wsdLambda2_def (T₀ T : ℕ) :
    wsdLambda2 T₀ T = realHarmonic (T + T₀ - 2) - realHarmonic (T - T₀ + 1) := by rfl

/-- The third schedule term
$\Lambda_3 := \frac{(T - T_0)(T_0 - 1)}{3 (T - T_0 + 2)(T + T_0)}$ in the `WSD` suboptimality
bound. -/
noncomputable def wsdLambda3 (T₀ T : ℕ) : ℝ :=
  (((T : ℝ) - (T₀ : ℝ)) * ((T₀ : ℝ) - 1)) /
    (3 * ((T : ℝ) - (T₀ : ℝ) + 2) * ((T : ℝ) + (T₀ : ℝ)))

/-- Definitional unfolding of `wsdLambda3`. -/
theorem wsdLambda3_def (T₀ T : ℕ) :
    wsdLambda3 T₀ T =
      (((T : ℝ) - (T₀ : ℝ)) * ((T₀ : ℝ) - 1)) /
        (3 * ((T : ℝ) - (T₀ : ℝ) + 2) * ((T : ℝ) + (T₀ : ℝ))) := by rfl

/-- The fourth schedule term
$\Lambda_4 := \frac{1}{(T - T_0)^2} + \frac{H_{T - T_0 - 1}}{T - T_0 + 1}$ in the `WSD`
suboptimality bound. -/
noncomputable def wsdLambda4 (T₀ T : ℕ) : ℝ :=
  1 / ((T : ℝ) - (T₀ : ℝ)) ^ 2 + realHarmonic (T - T₀ - 1) / ((T : ℝ) - (T₀ : ℝ) + 1)

/-- Definitional unfolding of `wsdLambda4`. -/
theorem wsdLambda4_def (T₀ T : ℕ) :
    wsdLambda4 T₀ T =
      1 / ((T : ℝ) - (T₀ : ℝ)) ^ 2 +
        realHarmonic (T - T₀ - 1) / ((T : ℝ) - (T₀ : ℝ) + 1) := by rfl

end LambdaComponents

/-! ### 2. Tail Sums and Sums of Squares for the `WSD` Schedule -/

section TailSums

private lemma sum_Icc_sub_reflect {l T : ℕ} (hl : l ≤ T) (g : ℝ → ℝ) :
    (∑ t ∈ Finset.Icc l T, g ((T : ℝ) + 1 - (t : ℝ))) =
      ∑ s ∈ Finset.Icc 1 (T + 1 - l), g (s : ℝ) := by
  refine Finset.sum_bij (fun t _ ↦ T + 1 - t) ?_ ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
  · intro t₁ ht₁ t₂ ht₂ _; simp only [Finset.mem_Icc] at ht₁ ht₂; omega
  · intro s hs; simp only [Finset.mem_Icc] at hs
    exact ⟨T + 1 - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro t ht; simp only [Finset.mem_Icc] at ht
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]

/-- Closed-form tail sum $\sum_{t=l}^T \eta_t = \frac{(T + 2 - l)(T + 1 - l)}{2(T + 1 - T_0)}$ for
the `WSD` schedule during the linear-cooldown phase $T_0 \le l \le T$. -/
theorem sum_wsdSchedule_of_ge {T₀ l T : ℕ} (hT₀ : T₀ ≤ l) (hl : l ≤ T) :
    (∑ t ∈ Finset.Icc l T, wsdSchedule T₀ T t) =
      ((T : ℝ) + 2 - (l : ℝ)) * ((T : ℝ) + 1 - (l : ℝ)) /
        (2 * ((T : ℝ) + 1 - (T₀ : ℝ))) := by
  have hT₀T : T₀ ≤ T := le_trans hT₀ hl
  have hcongr : ∀ t ∈ Finset.Icc l T,
      wsdSchedule T₀ T t = ((T : ℝ) + 1 - (t : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ)) := fun t ht ↦
    wsdSchedule_eq_div_of_ge hT₀T (le_trans hT₀ (Finset.mem_Icc.mp ht).1)
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div,
    sum_Icc_sub_reflect hl (fun x ↦ x), sum_Icc_sub_eq hl]
  have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀T
  field_simp [show (T : ℝ) + 1 - (T₀ : ℝ) ≠ 0 by linarith]

private lemma finset_Icc_split_at_cooldown {T₀ l T : ℕ} (hl_pos : 1 ≤ l) (hl : l ≤ T₀)
    (hT₀ : T₀ ≤ T) :
    Finset.Icc l T = Finset.Icc l (T₀ - 1) ∪ Finset.Icc T₀ T ∧
      Disjoint (Finset.Icc l (T₀ - 1)) (Finset.Icc T₀ T) := by
  have h1T₀ : 1 ≤ T₀ := le_trans hl_pos hl
  refine ⟨by ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega, ?_⟩
  rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega

/-- Closed-form tail sum $\sum_{t=l}^T \eta_t = \frac{1}{2}(T + 2 + T_0 - 2 l)$ for the `WSD`
schedule starting in the constant phase $1 \le l \le T_0 \le T$. -/
theorem sum_wsdSchedule_of_le {T₀ l T : ℕ} (hl_pos : 1 ≤ l) (hl : l ≤ T₀) (hT₀ : T₀ ≤ T) :
    (∑ t ∈ Finset.Icc l T, wsdSchedule T₀ T t) =
      (1 / 2 : ℝ) * ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (l : ℝ)) := by
  obtain ⟨hunion, hdisj⟩ := finset_Icc_split_at_cooldown hl_pos hl hT₀
  rw [hunion, Finset.sum_union hdisj]
  have h_const : (∑ t ∈ Finset.Icc l (T₀ - 1), wsdSchedule T₀ T t) = (T₀ : ℝ) - (l : ℝ) := by
    have h1 : ∀ t ∈ Finset.Icc l (T₀ - 1), wsdSchedule T₀ T t = 1 := fun t ht ↦
      wsdSchedule_of_lt (by have := (Finset.mem_Icc.mp ht).2; omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show T₀ - 1 + 1 - l = T₀ - l by omega, Nat.cast_sub hl]
  rw [h_const, sum_wsdSchedule_of_ge le_rfl hT₀]
  have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
  field_simp [show (T : ℝ) + 1 - (T₀ : ℝ) ≠ 0 by linarith]; ring

/-- Closed-form full horizon sum $\sum_{t=1}^T \eta_t = \frac{1}{2}(T + T_0)$ for the `WSD`
schedule when $1 \le T_0 \le T$. -/
theorem sum_wsdSchedule_one {T₀ T : ℕ} (h1 : 1 ≤ T₀) (hT₀ : T₀ ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, wsdSchedule T₀ T t) = (1 / 2 : ℝ) * ((T : ℝ) + (T₀ : ℝ)) := by
  rw [sum_wsdSchedule_of_le le_rfl h1 hT₀]; push_cast; ring

/-- Closed-form tail sum of squares
$\sum_{t=l}^T \eta_t^2 = \frac{(2 T + 3 - 2 l)(T + 2 - l)(T + 1 - l)}{6(T + 1 - T_0)^2}$ for the
`WSD` schedule during the linear-cooldown phase $T_0 \le l \le T$. -/
theorem sum_sq_wsdSchedule_of_ge {T₀ l T : ℕ} (hT₀ : T₀ ≤ l) (hl : l ≤ T) :
    (∑ t ∈ Finset.Icc l T, (wsdSchedule T₀ T t) ^ 2) =
      (2 * (T : ℝ) + 3 - 2 * (l : ℝ)) * ((T : ℝ) + 2 - (l : ℝ)) *
        ((T : ℝ) + 1 - (l : ℝ)) / (6 * ((T : ℝ) + 1 - (T₀ : ℝ)) ^ 2) := by
  have hT₀T : T₀ ≤ T := le_trans hT₀ hl
  have hcongr : ∀ t ∈ Finset.Icc l T, (wsdSchedule T₀ T t) ^ 2 =
      ((T : ℝ) + 1 - (t : ℝ)) ^ 2 / ((T : ℝ) + 1 - (T₀ : ℝ)) ^ 2 := fun t ht ↦ by
    rw [wsdSchedule_eq_div_of_ge hT₀T (le_trans hT₀ (Finset.mem_Icc.mp ht).1), div_pow]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div,
    sum_Icc_sub_reflect hl (fun x ↦ x ^ 2), sum_sq_Icc_sub_eq hl]
  have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀T
  field_simp [show (T : ℝ) + 1 - (T₀ : ℝ) ≠ 0 by linarith]

/-- Closed-form tail sum of squares
$\sum_{t=l}^T \eta_t^2 = \frac{1}{6}\left(2 T + 4 T_0 + 5 - 6 l + \frac{1}{T + 1 - T_0}\right)$
for the `WSD` schedule starting in the constant phase $1 \le l \le T_0 \le T$. -/
theorem sum_sq_wsdSchedule_of_le {T₀ l T : ℕ} (hl_pos : 1 ≤ l) (hl : l ≤ T₀) (hT₀ : T₀ ≤ T) :
    (∑ t ∈ Finset.Icc l T, (wsdSchedule T₀ T t) ^ 2) =
      (1 / 6 : ℝ) *
        (2 * (T : ℝ) + 4 * (T₀ : ℝ) + 5 - 6 * (l : ℝ) + 1 / ((T : ℝ) + 1 - (T₀ : ℝ))) := by
  obtain ⟨hunion, hdisj⟩ := finset_Icc_split_at_cooldown hl_pos hl hT₀
  rw [hunion, Finset.sum_union hdisj]
  have h_const : (∑ t ∈ Finset.Icc l (T₀ - 1), (wsdSchedule T₀ T t) ^ 2) = (T₀ : ℝ) - (l : ℝ) := by
    have h1 : ∀ t ∈ Finset.Icc l (T₀ - 1), (wsdSchedule T₀ T t) ^ 2 = 1 := fun t ht ↦ by
      rw [wsdSchedule_of_lt (by have := (Finset.mem_Icc.mp ht).2; omega), one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show T₀ - 1 + 1 - l = T₀ - l by omega, Nat.cast_sub hl]
  rw [h_const, sum_sq_wsdSchedule_of_ge le_rfl hT₀]
  have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
  field_simp [show (T : ℝ) + 1 - (T₀ : ℝ) ≠ 0 by linarith]; ring

end TailSums

/-! ### 3. Bound Components $\mathcal{T}_1, \mathcal{T}_2, \Omega_1$–$\Omega_3$ and Linear Decay -/

section BoundComponents

/-- Exact closed form $\mathcal{T}_1(\eta_{1:T}, D, T) = \frac{D^2}{T + T_0}$ for the `WSD`
schedule when $1 \le T_0 \le T$. -/
theorem termT1_wsdSchedule {T₀ T : ℕ} (h1 : 1 ≤ T₀) (hT₀ : T₀ ≤ T) (D : ℝ) :
    termT1 (wsdSchedule T₀ T) D T = D ^ 2 / ((T : ℝ) + (T₀ : ℝ)) := by
  rw [termT1_def, sum_wsdSchedule_one h1 hT₀]; ring

/-- Upper bound on the full-horizon variance contribution
$\frac{1}{2 \sum_{t=1}^T \eta_t} \sum_{t=1}^T \eta_t^2 G^2 \le \frac{G^2 (T + 2 T_0)}{3(T + T_0)}$
for the `WSD` schedule when $1 \le T_0 < T$. -/
theorem first_part_termT2_wsdSchedule_le {T₀ T : ℕ} (h1 : 1 ≤ T₀) (hT₀ : T₀ < T) (G : ℝ) :
    (1 / (2 * ∑ t ∈ Finset.Icc 1 T, wsdSchedule T₀ T t)) *
        (∑ t ∈ Finset.Icc 1 T, (wsdSchedule T₀ T t) ^ 2 * G ^ 2) ≤
      G ^ 2 * ((T : ℝ) + 2 * (T₀ : ℝ)) / (3 * ((T : ℝ) + (T₀ : ℝ))) := by
  have hT₀_le : T₀ ≤ T := le_of_lt hT₀
  rw [← Finset.sum_mul, sum_wsdSchedule_one h1 hT₀_le, sum_sq_wsdSchedule_of_le le_rfl h1 hT₀_le]
  have hT₀_lt_R : (T₀ : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hT₀
  have hT₀_pos_R : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast h1
  have hdenom_pos : 0 < (T : ℝ) + 1 - (T₀ : ℝ) := by linarith
  have hsum_pos : 0 < (T : ℝ) + (T₀ : ℝ) := by linarith
  have hinv_le : 1 / ((T : ℝ) + 1 - (T₀ : ℝ)) ≤ 1 := by rw [div_le_one hdenom_pos]; linarith
  push_cast
  have hEq : (1 / (2 * ((1 / 2 : ℝ) * ((T : ℝ) + (T₀ : ℝ))))) *
      ((1 / 6 : ℝ) * (2 * (T : ℝ) + 4 * (T₀ : ℝ) + 5 - 6 * (1 : ℝ) +
        1 / ((T : ℝ) + 1 - (T₀ : ℝ))) * G ^ 2) =
      (G ^ 2 / (6 * ((T : ℝ) + (T₀ : ℝ)))) *
        (2 * (T : ℝ) + 4 * (T₀ : ℝ) - 1 + 1 / ((T : ℝ) + 1 - (T₀ : ℝ))) := by
    field_simp [ne_of_gt hsum_pos]; ring
  have hRhs : G ^ 2 * ((T : ℝ) + 2 * (T₀ : ℝ)) / (3 * ((T : ℝ) + (T₀ : ℝ))) =
      (G ^ 2 / (6 * ((T : ℝ) + (T₀ : ℝ)))) * (2 * (T : ℝ) + 4 * (T₀ : ℝ)) := by
    field_simp [ne_of_gt hsum_pos]; ring
  rw [hEq, hRhs]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sq_nonneg G) (by linarith))

/-- The stable-phase suffix-deviation sum
$$\Omega_1 := \sum_{k=1}^{T_0 - 1}
  \frac{2 T + 4 T_0 + 5 - 6 k + \frac{1}{T + 1 - T_0}}{(T + T_0 - 2 k)(T + 2 + T_0 - 2 k)}$$
in the decomposition of $\mathcal{T}_2$ for the `WSD` schedule. -/
noncomputable def wsdOmega1 (T₀ T : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (T₀ - 1),
    (2 * (T : ℝ) + 4 * (T₀ : ℝ) + 5 - 6 * (k : ℝ) + 1 / ((T : ℝ) + 1 - (T₀ : ℝ))) /
      (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) * ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ)))

/-- Definitional unfolding of `wsdOmega1`. -/
theorem wsdOmega1_def (T₀ T : ℕ) :
    wsdOmega1 T₀ T =
      ∑ k ∈ Finset.Icc 1 (T₀ - 1),
        (2 * (T : ℝ) + 4 * (T₀ : ℝ) + 5 - 6 * (k : ℝ) + 1 / ((T : ℝ) + 1 - (T₀ : ℝ))) /
          (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) *
            ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ))) := by rfl

/-- The cooldown-phase suffix-deviation sum
$$\Omega_2 := \sum_{k=T_0}^{T - 1} \frac{2 T + 3 - 2 k}{(T + 1 - T_0)(T - k)}$$
in the decomposition of $\mathcal{T}_2$ for the `WSD` schedule. -/
noncomputable def wsdOmega2 (T₀ T : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc T₀ (T - 1),
    (2 * (T : ℝ) + 3 - 2 * (k : ℝ)) / (((T : ℝ) + 1 - (T₀ : ℝ)) * ((T : ℝ) - (k : ℝ)))

/-- Definitional unfolding of `wsdOmega2`. -/
theorem wsdOmega2_def (T₀ T : ℕ) :
    wsdOmega2 T₀ T =
      ∑ k ∈ Finset.Icc T₀ (T - 1),
        (2 * (T : ℝ) + 3 - 2 * (k : ℝ)) /
          (((T : ℝ) + 1 - (T₀ : ℝ)) * ((T : ℝ) - (k : ℝ))) := by rfl

/-- The telescoping correction term
$\Omega_3 := \frac{(T - T_0)(T_0 - 1)}{(T - T_0 + 2)(T + T_0)} = 3 \Lambda_3$ in the upper bound for
$\Omega_1$. -/
noncomputable def wsdOmega3 (T₀ T : ℕ) : ℝ :=
  (((T : ℝ) - (T₀ : ℝ)) * ((T₀ : ℝ) - 1)) /
    (((T : ℝ) - (T₀ : ℝ) + 2) * ((T : ℝ) + (T₀ : ℝ)))

/-- Definitional unfolding of `wsdOmega3`. -/
theorem wsdOmega3_def (T₀ T : ℕ) :
    wsdOmega3 T₀ T =
      (((T : ℝ) - (T₀ : ℝ)) * ((T₀ : ℝ) - 1)) /
        (((T : ℝ) - (T₀ : ℝ) + 2) * ((T : ℝ) + (T₀ : ℝ))) := by rfl

/-- Exact closed form
$\Omega_2 = \frac{2 T - 2 T_0 + \frac{3}{T - T_0} + 3 H_{T - T_0 - 1}}{T - T_0 + 1}$ for the
cooldown-phase sum when $T_0 < T$. -/
theorem wsdOmega2_eq {T₀ T : ℕ} (hT₀ : T₀ < T) :
    wsdOmega2 T₀ T =
      (2 * (T : ℝ) - 2 * (T₀ : ℝ) + 3 / ((T : ℝ) - (T₀ : ℝ)) +
        3 * realHarmonic (T - T₀ - 1)) / ((T : ℝ) - (T₀ : ℝ) + 1) := by
  rw [wsdOmega2_def]
  have hbij : (∑ k ∈ Finset.Icc T₀ (T - 1),
      (2 * (T : ℝ) + 3 - 2 * (k : ℝ)) / (((T : ℝ) + 1 - (T₀ : ℝ)) * ((T : ℝ) - (k : ℝ)))) =
      ∑ s ∈ Finset.Icc 1 (T - T₀), (2 + 3 * (1 / (s : ℝ))) / ((T : ℝ) - (T₀ : ℝ) + 1) := by
    refine Finset.sum_bij (fun k _ ↦ T - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ _; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs
      exact ⟨T - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      have htk_ne : (T : ℝ) - (k : ℝ) ≠ 0 := by
        have hlt : (k : ℝ) < (T : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hdenom_ne : (T : ℝ) - (T₀ : ℝ) + 1 ≠ 0 := by
        have hlt : (T₀ : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hT₀
        linarith
      rw [Nat.cast_sub (by omega), show (T : ℝ) + 1 - (T₀ : ℝ) = (T : ℝ) - (T₀ : ℝ) + 1 by ring]
      field_simp [htk_ne, hdenom_ne]; ring
  rw [hbij, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← realHarmonic_eq_sum_Icc (T - T₀)]
  have hconst : (∑ _s ∈ Finset.Icc 1 (T - T₀), (2 : ℝ)) = 2 * ((T : ℝ) - (T₀ : ℝ)) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show T - T₀ + 1 - 1 = T - T₀ by omega, Nat.cast_sub (le_of_lt hT₀)]; ring
  have hharm : realHarmonic (T - T₀) =
      realHarmonic (T - T₀ - 1) + 1 / ((T : ℝ) - (T₀ : ℝ)) := by
    conv_lhs => rw [show T - T₀ = (T - T₀ - 1) + 1 by omega]
    rw [realHarmonic_succ (T - T₀ - 1)]
    have h2 : ((T - T₀ - 1 : ℕ) : ℝ) + 1 = ((T - T₀ - 1 + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [h2, show T - T₀ - 1 + 1 = T - T₀ by omega, Nat.cast_sub (le_of_lt hT₀)]
  rw [hconst, hharm]; ring

/-- Upper bound $\frac{2}{3} \Omega_2 \le \frac{4}{3} + 2 \Lambda_4$ on the cooldown-phase
contribution for $T_0 < T$. -/
theorem two_thirds_wsdOmega2_le {T₀ T : ℕ} (hT₀ : T₀ < T) :
    (2 / 3 : ℝ) * wsdOmega2 T₀ T ≤ (4 / 3 : ℝ) + 2 * wsdLambda4 T₀ T := by
  rw [wsdOmega2_eq hT₀, wsdLambda4_def]
  have hlt : (T₀ : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hT₀
  set d : ℝ := (T : ℝ) - (T₀ : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd1_pos : 0 < d + 1 := by linarith
  have hdiff : (4 / 3 : ℝ) + 2 * (1 / d ^ 2 + realHarmonic (T - T₀ - 1) / (d + 1)) -
      (2 / 3 : ℝ) * ((2 * (T : ℝ) - 2 * (T₀ : ℝ) + 3 / d +
        3 * realHarmonic (T - T₀ - 1)) / (d + 1)) =
      (4 * d ^ 2 + 6) / (3 * d ^ 2 * (d + 1)) := by
    rw [show 2 * (T : ℝ) - 2 * (T₀ : ℝ) = 2 * d by dsimp [d]; ring]
    field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]; ring
  have hnonneg : 0 ≤ (4 * d ^ 2 + 6) / (3 * d ^ 2 * (d + 1)) := by positivity
  linarith

private lemma sum_telescoping_wsdOmega3_aux (T₀ T m : ℕ) (hm : m ≤ T₀ - 1) (hT₀ : T₀ ≤ T) :
    (∑ k ∈ Finset.Icc 1 m,
      1 / (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) *
        ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ)))) =
      (m : ℝ) / (((T : ℝ) + (T₀ : ℝ) - 2 * (m : ℝ)) * ((T : ℝ) + (T₀ : ℝ))) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      ih (Nat.le_of_succ_le hm)]
    have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
    have hn_lt : (n : ℝ) + 1 ≤ (T₀ : ℝ) - 1 := by
      have h2 : ((n + 1 + 1 : ℕ) : ℝ) ≤ (T₀ : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at h2; linarith
    have hd1 : (T : ℝ) + (T₀ : ℝ) - 2 * (n : ℝ) ≠ 0 := by linarith
    have hd2 : (T : ℝ) + (T₀ : ℝ) - 2 * ((n : ℝ) + 1) ≠ 0 := by linarith
    have hd3 : (T : ℝ) + (T₀ : ℝ) ≠ 0 := by linarith
    push_cast
    rw [show (T : ℝ) + 2 + (T₀ : ℝ) - 2 * ((n : ℝ) + 1) =
      (T : ℝ) + (T₀ : ℝ) - 2 * (n : ℝ) by ring]
    field_simp [hd1, hd2, hd3]; ring

/-- Exact telescoping identity
$$\sum_{k=1}^{T_0 - 1} \frac{1}{(T + T_0 - 2 k)(T + 2 + T_0 - 2 k)}
  = \frac{T_0 - 1}{(T - T_0 + 2)(T + T_0)}$$
for $1 \le T_0 \le T$. -/
theorem sum_telescoping_wsdOmega3 {T₀ T : ℕ} (h1 : 1 ≤ T₀) (hT₀ : T₀ ≤ T) :
    (∑ k ∈ Finset.Icc 1 (T₀ - 1),
      1 / (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) *
        ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ)))) =
      ((T₀ : ℝ) - 1) / (((T : ℝ) - (T₀ : ℝ) + 2) * ((T : ℝ) + (T₀ : ℝ))) := by
  rw [sum_telescoping_wsdOmega3_aux T₀ T (T₀ - 1) le_rfl hT₀, Nat.cast_sub h1, Nat.cast_one]
  ring_nf

/-- Upper bound $\Omega_1 \le 3 \Lambda_2 - 3 \Lambda_3$ on the stable-phase suffix-deviation sum
when $2 \le T_0 < T$. -/
theorem wsdOmega1_le {T₀ T : ℕ} (h2 : 2 ≤ T₀) (hT₀ : T₀ < T) :
    wsdOmega1 T₀ T ≤ 3 * wsdLambda2 T₀ T - 3 * wsdLambda3 T₀ T := by
  rw [wsdOmega1_def, wsdLambda2_def, wsdLambda3_def]
  have h1 : 1 ≤ T₀ := by omega
  have hT₀_le : T₀ ≤ T := le_of_lt hT₀
  have hT₀_lt_R : (T₀ : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hT₀
  have hinv_le : 1 / ((T : ℝ) + 1 - (T₀ : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hterm_le : ∀ k ∈ Finset.Icc 1 (T₀ - 1),
      (2 * (T : ℝ) + 4 * (T₀ : ℝ) + 5 - 6 * (k : ℝ) + 1 / ((T : ℝ) + 1 - (T₀ : ℝ))) /
        (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) * ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ))) ≤
      3 * (1 / ((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ))) - ((T : ℝ) - (T₀ : ℝ)) *
        (1 / (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) *
          ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ)))) := by
    intro k hk; simp only [Finset.mem_Icc] at hk
    have hk_le : (k : ℝ) ≤ (T₀ : ℝ) - 1 := by
      have hk2 : ((k + 1 : ℕ) : ℝ) ≤ (T₀ : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hk2; linarith
    have hd1 : 0 < (T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ) := by linarith
    have hd2 : 0 < (T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ) := by linarith
    have hnum : 2 * (T : ℝ) + 4 * (T₀ : ℝ) + 5 - 6 * (k : ℝ) + 1 / ((T : ℝ) + 1 - (T₀ : ℝ)) ≤
        3 * ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ)) - ((T : ℝ) - (T₀ : ℝ)) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hd1 hd2))
    have hEq : (3 * ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ)) - ((T : ℝ) - (T₀ : ℝ))) /
        (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) * ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ))) =
        3 * (1 / ((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ))) - ((T : ℝ) - (T₀ : ℝ)) *
          (1 / (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) *
            ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ)))) := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2]
    linarith
  have hsum1 := Finset.sum_le_sum hterm_le
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_telescoping_wsdOmega3 h1 hT₀_le] at hsum1
  have hharm_le : (∑ k ∈ Finset.Icc 1 (T₀ - 1), (1 / ((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)))) ≤
      realHarmonic (T + T₀ - 2) - realHarmonic (T - T₀ + 1) := by
    rw [realHarmonic_sub_eq_sum_Icc (by omega)]
    let idx : ℕ → ℕ := fun k ↦ T + T₀ - 2 * k
    have himg_eq : (∑ k ∈ Finset.Icc 1 (T₀ - 1), (1 / ((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)))) =
        ∑ s ∈ (Finset.Icc 1 (T₀ - 1)).image idx, (1 / (s : ℝ)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        simp only [Finset.mem_Icc] at hk
        have hcast : ((idx k : ℕ) : ℝ) = (T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ) := by
          dsimp [idx]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        rw [hcast]
      · intro k₁ hk₁ k₂ hk₂ hEq
        simp only [Finset.coe_Icc, Set.mem_Icc, idx] at hk₁ hk₂ hEq; omega
    rw [himg_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro s hs; rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc, idx] at hk ⊢; omega
  have h3_eq : ((T : ℝ) - (T₀ : ℝ)) *
      (((T₀ : ℝ) - 1) / (((T : ℝ) - (T₀ : ℝ) + 2) * ((T : ℝ) + (T₀ : ℝ)))) =
      3 * ((((T : ℝ) - (T₀ : ℝ)) * ((T₀ : ℝ) - 1)) /
        (3 * ((T : ℝ) - (T₀ : ℝ) + 2) * ((T : ℝ) + (T₀ : ℝ)))) := by
    have hd : ((T : ℝ) - (T₀ : ℝ) + 2) * ((T : ℝ) + (T₀ : ℝ)) ≠ 0 := by positivity
    field_simp [hd]
  rw [h3_eq] at hsum1
  linarith [mul_le_mul_of_nonneg_left hharm_le (by norm_num : (0 : ℝ) ≤ 3)]

private lemma suffix_sum_termT2_wsdSchedule_eq {T₀ T : ℕ} (h1 : 1 ≤ T₀) (hT₀ : T₀ < T) (G : ℝ) :
    (∑ k ∈ Finset.Icc 1 (T - 1),
      (wsdSchedule T₀ T k / ∑ t ∈ Finset.Icc (k + 1) T, wsdSchedule T₀ T t) *
        ((1 / ∑ t ∈ Finset.Icc k T, wsdSchedule T₀ T t) *
          ∑ t ∈ Finset.Icc k T, (wsdSchedule T₀ T t) ^ 2 * G ^ 2)) =
      G ^ 2 * ((2 / 3 : ℝ) * (wsdOmega1 T₀ T + wsdOmega2 T₀ T)) := by
  have hT₀_le : T₀ ≤ T := le_of_lt hT₀
  have hT₀_lt_R : (T₀ : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hT₀
  obtain ⟨hunion, hdisj⟩ := finset_Icc_split_at_cooldown le_rfl h1 (by omega : T₀ ≤ T - 1)
  rw [hunion, Finset.sum_union hdisj, wsdOmega1_def, wsdOmega2_def]
  have h_left : (∑ k ∈ Finset.Icc 1 (T₀ - 1),
      (wsdSchedule T₀ T k / ∑ t ∈ Finset.Icc (k + 1) T, wsdSchedule T₀ T t) *
        ((1 / ∑ t ∈ Finset.Icc k T, wsdSchedule T₀ T t) *
          ∑ t ∈ Finset.Icc k T, (wsdSchedule T₀ T t) ^ 2 * G ^ 2)) =
      G ^ 2 * ((2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 1 (T₀ - 1),
        (2 * (T : ℝ) + 4 * (T₀ : ℝ) + 5 - 6 * (k : ℝ) + 1 / ((T : ℝ) + 1 - (T₀ : ℝ))) /
          (((T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ)) *
            ((T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    rw [← Finset.sum_mul, wsdSchedule_of_lt (by omega : k < T₀),
      sum_wsdSchedule_of_le (by omega) (by omega) hT₀_le,
      sum_wsdSchedule_of_le hk.1 (by omega) hT₀_le,
      sum_sq_wsdSchedule_of_le hk.1 (by omega) hT₀_le]
    have hk_le : (k : ℝ) ≤ (T₀ : ℝ) - 1 := by
      have hk2 : ((k + 1 : ℕ) : ℝ) ≤ (T₀ : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hk2; linarith
    have hd1 : (T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ) ≠ 0 := by linarith
    have hd2 : (T : ℝ) + 2 + (T₀ : ℝ) - 2 * (k : ℝ) ≠ 0 := by linarith
    push_cast
    rw [show (T : ℝ) + 2 + (T₀ : ℝ) - 2 * ((k : ℝ) + 1) =
      (T : ℝ) + (T₀ : ℝ) - 2 * (k : ℝ) by ring]
    field_simp [hd1, hd2]; ring
  have h_right : (∑ k ∈ Finset.Icc T₀ (T - 1),
      (wsdSchedule T₀ T k / ∑ t ∈ Finset.Icc (k + 1) T, wsdSchedule T₀ T t) *
        ((1 / ∑ t ∈ Finset.Icc k T, wsdSchedule T₀ T t) *
          ∑ t ∈ Finset.Icc k T, (wsdSchedule T₀ T t) ^ 2 * G ^ 2)) =
      G ^ 2 * ((2 / 3 : ℝ) * ∑ k ∈ Finset.Icc T₀ (T - 1),
        (2 * (T : ℝ) + 3 - 2 * (k : ℝ)) /
          (((T : ℝ) + 1 - (T₀ : ℝ)) * ((T : ℝ) - (k : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    rw [← Finset.sum_mul, wsdSchedule_eq_div_of_ge hT₀_le hk.1,
      sum_wsdSchedule_of_ge (by omega) (by omega), sum_wsdSchedule_of_ge hk.1 (by omega),
      sum_sq_wsdSchedule_of_ge hk.1 (by omega)]
    have hk_lt : (k : ℝ) < (T : ℝ) := Nat.cast_lt.mpr (by omega)
    have hd0 : (T : ℝ) + 1 - (T₀ : ℝ) ≠ 0 := by linarith
    have hd1 : (T : ℝ) - (k : ℝ) ≠ 0 := by linarith
    have hd2 : (T : ℝ) + 1 - (k : ℝ) ≠ 0 := by linarith
    have hd3 : (T : ℝ) + 2 - (k : ℝ) ≠ 0 := by linarith
    push_cast
    rw [show (T : ℝ) + 2 - ((k : ℝ) + 1) = (T : ℝ) + 1 - (k : ℝ) by ring,
      show (T : ℝ) + 1 - ((k : ℝ) + 1) = (T : ℝ) - (k : ℝ) by ring]
    field_simp [hd0, hd1, hd2, hd3]; ring
  rw [h_left, h_right]; ring

/-- Upper bound
$\mathcal{T}_2(\eta_{1:T}, G, T) \le G^2 (\Lambda_1 + \Lambda_2 - \Lambda_3 + \Lambda_4)$ for the
`WSD` schedule when $2 \le T_0 < T$. -/
theorem termT2_wsdSchedule_le {T₀ T : ℕ} (h2 : 2 ≤ T₀) (hT₀ : T₀ < T) (G : ℝ) :
    termT2 (wsdSchedule T₀ T) (fun _ ↦ G) T ≤
      G ^ 2 * (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T) := by
  have h1 : 1 ≤ T₀ := by omega
  rw [termT2_def, suffix_sum_termT2_wsdSchedule_eq h1 hT₀ G, wsdLambda1_def]
  have hfirst := first_part_termT2_wsdSchedule_le h1 hT₀ G
  have hom1 := wsdOmega1_le h2 hT₀
  have hom2 := two_thirds_wsdOmega2_le hT₀
  have hsum_om : (2 / 3 : ℝ) * (wsdOmega1 T₀ T + wsdOmega2 T₀ T) ≤
      (4 / 3 : ℝ) + 2 * wsdLambda2 T₀ T - 2 * wsdLambda3 T₀ T + 2 * wsdLambda4 T₀ T := by linarith
  have hmul_om : (1 / 2 : ℝ) * (G ^ 2 * ((2 / 3 : ℝ) * (wsdOmega1 T₀ T + wsdOmega2 T₀ T))) ≤
      (1 / 2 : ℝ) * (G ^ 2 *
        ((4 / 3 : ℝ) + 2 * wsdLambda2 T₀ T - 2 * wsdLambda3 T₀ T + 2 * wsdLambda4 T₀ T)) := by
    have hG2 : 0 ≤ (1 / 2 : ℝ) * G ^ 2 := by positivity
    nlinarith
  have hdistrib : G ^ 2 * ((T : ℝ) + 2 * (T₀ : ℝ)) / (3 * ((T : ℝ) + (T₀ : ℝ))) +
      (1 / 2 : ℝ) * (G ^ 2 *
        ((4 / 3 : ℝ) + 2 * wsdLambda2 T₀ T - 2 * wsdLambda3 T₀ T + 2 * wsdLambda4 T₀ T)) =
      G ^ 2 * ((2 / 3 : ℝ) + ((T : ℝ) + 2 * (T₀ : ℝ)) / (3 * ((T : ℝ) + (T₀ : ℝ))) +
        wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T) := by ring
  linarith

/-- Combined AM-GM upper bound
$$2 \sqrt{\mathcal{T}_1(\eta_{1:T}, D, T) \mathcal{T}_2(\eta_{1:T}, G, T)} \le
  D G \sqrt{\frac{4}{T + T_0} (\Lambda_1 + \Lambda_2 - \Lambda_3 + \Lambda_4)}$$
for the `WSD` schedule when $2 \le T_0 < T$. -/
theorem two_mul_sqrt_termT1_termT2_wsdSchedule_le {T₀ T : ℕ} (h2 : 2 ≤ T₀) (hT₀ : T₀ < T)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) :
    2 * Real.sqrt (termT1 (wsdSchedule T₀ T) D T *
        termT2 (wsdSchedule T₀ T) (fun _ ↦ G) T) ≤
      D * G * Real.sqrt ((4 / ((T : ℝ) + (T₀ : ℝ))) *
        (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) := by
  have h1 : 1 ≤ T₀ := by omega
  have hT₀_le : T₀ ≤ T := le_of_lt hT₀
  have hT1_nonneg : 0 ≤ termT1 (wsdSchedule T₀ T) D T :=
    termT1_nonneg D (fun t ht ↦ wsdSchedule_nonneg hT₀_le
      (le_trans (Finset.mem_Icc.mp ht).2 (Nat.le_succ T)))
  have hprod_le : termT1 (wsdSchedule T₀ T) D T * termT2 (wsdSchedule T₀ T) (fun _ ↦ G) T ≤
      (D * G / 2) ^ 2 * ((4 / ((T : ℝ) + (T₀ : ℝ))) *
        (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) := by
    calc termT1 (wsdSchedule T₀ T) D T * termT2 (wsdSchedule T₀ T) (fun _ ↦ G) T
        ≤ termT1 (wsdSchedule T₀ T) D T * (G ^ 2 * (wsdLambda1 T₀ T + wsdLambda2 T₀ T -
            wsdLambda3 T₀ T + wsdLambda4 T₀ T)) :=
          mul_le_mul_of_nonneg_left (termT2_wsdSchedule_le h2 hT₀ G) hT1_nonneg
      _ = (D * G / 2) ^ 2 * ((4 / ((T : ℝ) + (T₀ : ℝ))) *
            (wsdLambda1 T₀ T + wsdLambda2 T₀ T - wsdLambda3 T₀ T + wsdLambda4 T₀ T)) := by
          rw [termT1_wsdSchedule h1 hT₀_le D]; ring
  have hsqrt := Real.sqrt_le_sqrt hprod_le
  rw [Real.sqrt_mul (sq_nonneg (D * G / 2)),
    Real.sqrt_sq (by positivity : 0 ≤ D * G / 2)] at hsqrt
  linarith

/-- Exact closed form
$\mathcal{T}_2(\eta_{1:T}, G, T) = G^2 \left(1 + \frac{H_{T - 1} - 1 / 2}{T}\right)$ for the
linear-decay schedule ($T_0 = 1 < T$). -/
theorem termT2_linearDecaySchedule {T : ℕ} (hT : 1 < T) (G : ℝ) :
    termT2 (wsdSchedule 1 T) (fun _ ↦ G) T =
      G ^ 2 * (1 + (realHarmonic (T - 1) - 1 / 2) / (T : ℝ)) := by
  have hT_le : 1 ≤ T := le_of_lt hT
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1_ne : (T : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    linarith
  rw [termT2_def, suffix_sum_termT2_wsdSchedule_eq le_rfl hT G, ← Finset.sum_mul,
    sum_wsdSchedule_one le_rfl hT_le, sum_sq_wsdSchedule_of_ge le_rfl hT_le,
    wsdOmega1_def, wsdOmega2_eq hT, show Finset.Icc 1 (1 - 1) = ∅ by decide,
    Finset.sum_empty, zero_add]
  have hharm : realHarmonic (T - 1) = realHarmonic (T - 1 - 1) + 1 / ((T : ℝ) - 1) := by
    conv_lhs => rw [show T - 1 = (T - 1 - 1) + 1 by omega]
    rw [realHarmonic_succ (T - 1 - 1)]
    have h2 : ((T - 1 - 1 : ℕ) : ℝ) + 1 = ((T - 1 - 1 + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [h2, show T - 1 - 1 + 1 = T - 1 by omega, Nat.cast_sub hT_le, Nat.cast_one]
  rw [hharm]; push_cast; field_simp [hT_ne, hT1_ne]; ring

/-- Exact closed form of $2\sqrt{\mathcal{T}_1 \mathcal{T}_2}$ for `linearDecaySchedule T`
($T > 1$):
$$2\sqrt{\mathcal{T}_1(\eta_{1:T}, D, T)\, \mathcal{T}_2(\eta_{1:T}, G, T)} =
  \frac{2 D G}{\sqrt{T + 1}} \sqrt{1 + \frac{H_{T-1} - 1/2}{T}}.$$ -/
theorem two_mul_sqrt_termT1_termT2_linearDecaySchedule {T : ℕ} (hT : 1 < T)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) :
    2 * Real.sqrt (termT1 (linearDecaySchedule T) D T *
        termT2 (linearDecaySchedule T) (fun _ ↦ G) T) =
      (2 * D * G / Real.sqrt ((T : ℝ) + 1)) *
        Real.sqrt (1 + (realHarmonic (T - 1) - 1 / 2) / (T : ℝ)) := by
  have hT1 : 1 ≤ T := le_of_lt hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hlin : linearDecaySchedule T = wsdSchedule 1 T := funext (linearDecaySchedule_def T)
  rw [hlin, termT1_wsdSchedule le_rfl hT1 D, termT2_linearDecaySchedule hT G]
  rw [show (D ^ 2 / ((T : ℝ) + ((1 : ℕ) : ℝ))) *
        (G ^ 2 * (1 + (realHarmonic (T - 1) - 1 / 2) / (T : ℝ))) =
      (D * G) ^ 2 * ((1 / ((T : ℝ) + 1)) *
        (1 + (realHarmonic (T - 1) - 1 / 2) / (T : ℝ))) by push_cast; ring,
    Real.sqrt_mul (sq_nonneg (D * G)), Real.sqrt_sq (mul_nonneg hD hG),
    Real.sqrt_mul (one_div_nonneg.mpr hT1_pos.le), Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

/-- Upper comparison to the linear-decay bound cited in Appendix G (`appendix.tex:627`,
Defazio et al. 2023a, Thm. 13): for all $T > 1$,
$$2\sqrt{\mathcal{T}_1(\eta_{1:T}, D, T)\, \mathcal{T}_2(\eta_{1:T}, G, T)} \le
  \left(2 + \frac{H_{T - 1} - 2/3}{T + 1}\right) \frac{D G}{\sqrt{T}}.$$ -/
theorem two_mul_sqrt_termT1_termT2_linearDecaySchedule_le {T : ℕ} (hT : 1 < T)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) :
    2 * Real.sqrt (termT1 (linearDecaySchedule T) D T *
        termT2 (linearDecaySchedule T) (fun _ ↦ G) T) ≤
      (2 + (realHarmonic (T - 1) - 2 / 3) / ((T : ℝ) + 1)) * (D * G / Real.sqrt (T : ℝ)) := by
  rw [two_mul_sqrt_termT1_termT2_linearDecaySchedule hT hD hG]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hH : (1 : ℝ) ≤ realHarmonic (T - 1) := by
    simpa [realHarmonic_one] using realHarmonic_mono (by omega : 1 ≤ T - 1)
  set H : ℝ := realHarmonic (T - 1)
  have hH_half : 0 ≤ H - 1 / 2 := by dsimp [H]; linarith
  have hH_two_thirds : 0 ≤ H - 2 / 3 := by dsimp [H]; linarith
  have hfac_nonneg : 0 ≤ 1 + (H - 1 / 2) / (T : ℝ) := by positivity
  let L : ℝ := (2 / Real.sqrt ((T : ℝ) + 1)) * Real.sqrt (1 + (H - 1 / 2) / (T : ℝ))
  let R : ℝ := (2 + (H - 2 / 3) / ((T : ℝ) + 1)) / Real.sqrt (T : ℝ)
  have hL_nonneg : 0 ≤ L := by dsimp [L]; positivity
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hsq_le : L ^ 2 ≤ R ^ 2 := by
    have hL_sq : L ^ 2 = (4 / ((T : ℝ) + 1)) * (1 + (H - 1 / 2) / (T : ℝ)) := by
      dsimp [L]; rw [mul_pow, div_pow, Real.sq_sqrt hT1_pos.le, Real.sq_sqrt hfac_nonneg]; ring
    have hR_sq : R ^ 2 = (2 + (H - 2 / 3) / ((T : ℝ) + 1)) ^ 2 / (T : ℝ) := by
      dsimp [R]; rw [div_pow, Real.sq_sqrt hT_pos.le]
    have hdiff : R ^ 2 - L ^ 2 =
        ((10 / 3 : ℝ) / ((T : ℝ) + 1) + ((H - 2 / 3) / ((T : ℝ) + 1)) ^ 2) / (T : ℝ) := by
      rw [hL_sq, hR_sq]; field_simp [hT_pos.ne', hT1_pos.ne']; ring
    have hdiff_nonneg : 0 ≤ R ^ 2 - L ^ 2 := by rw [hdiff]; positivity
    linarith
  have hLR : L ≤ R := (sq_le_sq₀ hL_nonneg hR_nonneg).mp hsq_le
  have hmul := mul_le_mul_of_nonneg_left hLR (mul_nonneg hD hG)
  calc (2 * D * G / Real.sqrt ((T : ℝ) + 1)) * Real.sqrt (1 + (H - 1 / 2) / (T : ℝ))
      = (D * G) * L := by dsimp [L]; ring
    _ ≤ (D * G) * R := hmul
    _ = (2 + (H - 2 / 3) / ((T : ℝ) + 1)) * (D * G / Real.sqrt (T : ℝ)) := by dsimp [R]; ring

end BoundComponents

/-! ### 4. Asymptotic Vanishing of $\Lambda_4$ and Proportional-Cooldown Limits -/

section Asymptotics

/-- Vanishing of the harmonic ratio $H_{n - 1} / (n + 1) \to 0$ as $n \to \infty$
(Appendix G, `appendix.tex:610`:
$H_{T - T_0 - 1} = \mathcal{O}(\ln(T - T_0 - 1)) = o(T - T_0 + 1)$). -/
theorem realHarmonic_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ realHarmonic (n - 1) / ((n : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
    simpa [Function.comp_def, Real.rpow_one] using h1.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add hlog
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      div_nonneg (realHarmonic_nonneg (n - 1)) (by positivity))
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) hupper
  have h1 : 1 ≤ n - 1 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hH_le : realHarmonic (n - 1) ≤ 1 + Real.log (n : ℝ) := by
    have hb := (bound_harmonic_number h1).2.2.2.2
    linarith [Real.log_le_log hnm1_pos hnm1_le]
  calc realHarmonic (n - 1) / ((n : ℝ) + 1)
      ≤ realHarmonic (n - 1) / (n : ℝ) :=
        div_le_div_of_nonneg_left (realHarmonic_nonneg (n - 1)) hn_pos (by linarith)
    _ ≤ (1 + Real.log (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hH_le hn_pos.le
    _ = 1 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ) := add_div 1 (Real.log (n : ℝ)) (n : ℝ)

/-- General vanishing of the remainder $\Lambda_4(T_0(n), T(n)) \to 0$ whenever the cooldown window
$T(n) - T_0(n) \to \infty$ (Theorem 3.4, `paper.tex:330-339`, and Appendix G, `appendix.tex:610`).
-/
theorem wsdLambda4_tendsto_zero_of_sub_tendsto {T₀ T : ℕ → ℕ}
    (hsub : Filter.Tendsto (fun n ↦ T n - T₀ n) Filter.atTop Filter.atTop)
    (hlt : ∀ᶠ n in Filter.atTop, T₀ n < T n) :
    Filter.Tendsto (fun n ↦ wsdLambda4 (T₀ n) (T n)) Filter.atTop (nhds 0) := by
  have hinv_sq : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    simpa [one_div_pow] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hcomb : Filter.Tendsto
      (fun n ↦ 1 / ((T n - T₀ n : ℕ) : ℝ) ^ 2 +
        realHarmonic (T n - T₀ n - 1) / (((T n - T₀ n : ℕ) : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    simpa using (hinv_sq.comp hsub).add (realHarmonic_div_tendsto_zero.comp hsub)
  refine hcomb.congr' (hlt.mono fun n hn ↦ ?_)
  dsimp only; rw [wsdLambda4_def, Nat.cast_sub (le_of_lt hn)]

/-- Vanishing of the remainder $\Lambda_4(T_0, T) \to 0$ as $T \to \infty$ for any fixed cooldown
start $T_0 \in \mathbb{N}$ (Theorem 3.4, `paper.tex:330-339`, and Appendix G, `appendix.tex:610`).
-/
theorem wsdLambda4_tendsto_zero_fixed (T₀ : ℕ) :
    Filter.Tendsto (fun T ↦ wsdLambda4 T₀ T) Filter.atTop (nhds 0) :=
  wsdLambda4_tendsto_zero_of_sub_tendsto
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + T₀, fun n hn ↦ by omega⟩)
    (Filter.eventually_atTop.mpr ⟨T₀ + 1, fun n hn ↦ by omega⟩)

/-- Vanishing of the remainder $\Lambda_4(\lfloor \beta T \rfloor, T) \to 0$ as $T \to \infty$ for
any proportional cooldown fraction $\beta \in [0, 1)$ (Theorem 3.4, `paper.tex:330-348`). -/
theorem wsdLambda4_tendsto_zero_proportional {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Filter.Tendsto (fun T : ℕ ↦ wsdLambda4 (Nat.floor (β * (T : ℝ))) T)
      Filter.atTop (nhds 0) := by
  have h1mβ : 0 < 1 - β := by linarith
  have hlt : ∀ᶠ T : ℕ in Filter.atTop, Nat.floor (β * (T : ℝ)) < T := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl : ((Nat.floor (β * (T : ℝ)) : ℕ) : ℝ) ≤ β * (T : ℝ) :=
      Nat.floor_le (mul_nonneg hβ0 hT_pos.le)
    exact Nat.cast_lt.mp (lt_of_le_of_lt hfl (by nlinarith))
  have hsub : Filter.Tendsto (fun T : ℕ ↦ T - Nat.floor (β * (T : ℝ)))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil ((b : ℝ) / (1 - β)) + 1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl : ((Nat.floor (β * (T : ℝ)) : ℕ) : ℝ) ≤ β * (T : ℝ) :=
      Nat.floor_le (mul_nonneg hβ0 hT_pos.le)
    have hfl_le : Nat.floor (β * (T : ℝ)) ≤ T :=
      Nat.cast_le.mp (le_trans hfl (by nlinarith))
    have hceil : (b : ℝ) / (1 - β) ≤ (T : ℝ) := by
      have hc : (b : ℝ) / (1 - β) ≤ (Nat.ceil ((b : ℝ) / (1 - β)) : ℝ) := Nat.le_ceil _
      have hle : ((Nat.ceil ((b : ℝ) / (1 - β)) : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hb_le : (b : ℝ) ≤ (T : ℝ) * (1 - β) := (div_le_iff₀ h1mβ).mp hceil
    have hcast : ((T - Nat.floor (β * (T : ℝ)) : ℕ) : ℝ) =
        (T : ℝ) - ((Nat.floor (β * (T : ℝ)) : ℕ) : ℝ) := Nat.cast_sub hfl_le
    exact Nat.cast_le.mp (by rw [hcast]; nlinarith)
  exact wsdLambda4_tendsto_zero_of_sub_tendsto hsub hlt

/-- Asymptotic limit $\Lambda_3(\lfloor \beta T \rfloor, T) \to \frac{\beta}{3(1 + \beta)}$ as
$T \to \infty$ for proportional cooldown $T_0 = \lfloor \beta T \rfloor$ with $\beta \in (0, 1)$
(Section 3.2, `paper.tex:341`). -/
theorem wsdLambda3_proportional_tendsto {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Filter.Tendsto (fun T : ℕ ↦ wsdLambda3 (Nat.floor (β * (T : ℝ))) T)
      Filter.atTop (nhds (β / (3 * (1 + β)))) := by
  let r : ℕ → ℝ := fun T ↦ ((Nat.floor (β * (T : ℝ)) : ℕ) : ℝ) / (T : ℝ)
  have hinv : Filter.Tendsto (fun T : ℕ ↦ 1 / (T : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hr : Filter.Tendsto r Filter.atTop (nhds β) := by
    have hlo : Filter.Tendsto (fun T : ℕ ↦ β - 1 / (T : ℝ)) Filter.atTop (nhds β) := by
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgt : β * (T : ℝ) - 1 < ((Nat.floor (β * (T : ℝ)) : ℕ) : ℝ) := Nat.sub_one_lt_floor _
      dsimp [r]
      rw [show β - 1 / (T : ℝ) = (β * (T : ℝ) - 1) / (T : ℝ) by field_simp [hT_pos.ne']]
      exact div_le_div_of_nonneg_right hgt.le hT_pos.le
    · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : ((Nat.floor (β * (T : ℝ)) : ℕ) : ℝ) ≤ β * (T : ℝ) :=
        Nat.floor_le (mul_nonneg hβ0.le hT_pos.le)
      dsimp [r]
      exact (div_le_iff₀ hT_pos).mpr hle
  have hnum : Filter.Tendsto (fun T : ℕ ↦ (1 - r T) * (r T - 1 / (T : ℝ)))
      Filter.atTop (nhds ((1 - β) * β)) := by
    simpa using (tendsto_const_nhds.sub hr).mul (hr.sub hinv)
  have h2inv : Filter.Tendsto (fun T : ℕ ↦ 2 / (T : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 2
  have hden : Filter.Tendsto (fun T : ℕ ↦ 3 * (1 - r T + 2 / (T : ℝ)) * (1 + r T))
      Filter.atTop (nhds (3 * (1 - β) * (1 + β))) := by
    simpa using ((tendsto_const_nhds.sub hr).add h2inv).const_mul 3 |>.mul
      (tendsto_const_nhds.add hr)
  have hden_ne : 3 * (1 - β) * (1 + β) ≠ 0 := by nlinarith
  have hlim_eq : ((1 - β) * β) / (3 * (1 - β) * (1 + β)) = β / (3 * (1 + β)) := by
    have h1m : 1 - β ≠ 0 := by linarith
    have h1p : 1 + β ≠ 0 := by linarith
    field_simp [h1m, h1p]
  have hquot : Filter.Tendsto
      (fun T : ℕ ↦ ((1 - r T) * (r T - 1 / (T : ℝ))) /
        (3 * (1 - r T + 2 / (T : ℝ)) * (1 + r T)))
      Filter.atTop (nhds (β / (3 * (1 + β)))) := by
    rw [← hlim_eq]; exact hnum.div hden hden_ne
  refine hquot.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [r]; rw [wsdLambda3_def]; field_simp [hT_ne]

/-- Exact evaluation $\Lambda_1(T_0, T) = \frac{2}{3} + \frac{1 + 2 \beta}{3(1 + \beta)}$ under
proportional cooldown $T_0 = \beta T$ with $T \ge 1$ (Section 3.2, `paper.tex:346`). -/
theorem wsdLambda1_of_proportional {T₀ T : ℕ} {β : ℝ} (hT : 1 ≤ T)
    (hβ : (T₀ : ℝ) = β * (T : ℝ)) :
    wsdLambda1 T₀ T = 2 / 3 + (1 + 2 * β) / (3 * (1 + β)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_nonneg : 0 ≤ β := by nlinarith [Nat.cast_nonneg (α := ℝ) T₀]
  have h1p : 1 + β ≠ 0 := by linarith
  rw [wsdLambda1_def, hβ]
  have hsum : (T : ℝ) + β * (T : ℝ) = (1 + β) * (T : ℝ) := by ring
  rw [hsum]; field_simp [hT_pos.ne', h1p]

/-- Algebraic regrouping of the proportional-cooldown constant terms in Section 3.2
(`paper.tex:346-348`), isolating $\Lambda_4^{\mathrm{asymp}} = \frac{1 + 2\beta}{3(1 + \beta)} -
\frac{\beta}{3(1 + \beta)}$. -/
theorem wsd_proportional_asymptotic_const {β : ℝ} (hβ : 1 + β ≠ 0) :
    (2 / 3 : ℝ) + (1 + 2 * β) / (3 * (1 + β)) + 1 - β / (3 * (1 + β)) =
      5 / 3 + ((1 + 2 * β) / (3 * (1 + β)) - β / (3 * (1 + β))) := by
  field_simp [hβ]; ring

end Asymptotics

end Papers.arxiv_2501_18965
