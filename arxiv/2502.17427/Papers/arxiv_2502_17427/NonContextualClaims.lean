module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.ClipOgd

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A.1 Claims and First-Order Neyman Protocol for $\mathrm{ClipOGD}^{\mathrm{SC}}$

This module formalizes Claims 1--5 of Appendix A.1 and the
Appendix C.3 protocol remark of *Stronger Neyman Regret
Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`,
`appendix.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_17427.claim1_optimalPropensity_bounds`: Claim 1.
- `Papers.arxiv_2502_17427.claim2_optimalPropensity_mem_clipped`: Claim 2.
- `Papers.arxiv_2502_17427.claim3_gradient_moments`: Claim 3.
- `Papers.arxiv_2502_17427.claim4_neymanObjective_strongConvex`: Claim 4.
- `Papers.arxiv_2502_17427.claim5_oneStep_regret_bound`: Claim 5,
  one-step expected regret recursion with sharpened clipping-boundary indicator.
- `Papers.arxiv_2502_17427.clipOgdSC_firstOrderNeymanAlgorithm`: Appendix C.3 verification that
  $\mathrm{ClipOGD}^{\mathrm{SC}}$ conforms to `IsFirstOrderNeymanAlgorithm`.

## Source correspondence

Corresponds to `appendix.tex` (Appendix A.1 Claims 1--5,
`\label{claim:pstar}` through `\label{claim:onestep}`, and Appendix C.3 line 317).
See `Papers/arxiv_2502_17427/README.md` (`## Formalization Notes`) for the $C^4 h(t)^5$ vs.
$(C h(t))^5$ exponent note in Claim 5 (`appendix.tex:62`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

section NonContextualClaims

/-- Claim 1 (`\label{claim:pstar}`, Optimal Probability Bounds): under `OutcomeBounds y c C`,
setting $A = 1 + C / c \ge 2$, the hindsight-optimal propensity $p^*_T$ satisfies
$1 / A \le p^*_T \le 1 - 1 / A$ for every horizon $T \ge 1$. -/
theorem claim1_optimalPropensity_bounds {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {T : ℕ} (hT : 0 < T) :
    let A := 1 + C / c
    2 ≤ A ∧ 1 / A ≤ optimalPropensity y T ∧ optimalPropensity y T ≤ 1 - 1 / A := by
  intro A
  have hc : 0 < c := hB.c_pos
  have hA_ge : 2 ≤ A := by
    have := (one_le_div hc).mpr hB.c_le_C
    dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  set s1 := Real.sqrt (secondRawMoment y true T)
  set s0 := Real.sqrt (secondRawMoment y false T)
  have hs_ge : ∀ b, c ≤ Real.sqrt (secondRawMoment y b T) := fun b ↦
    (Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hB.avg_sq_ge T b hT)
  have hs_le : ∀ b, Real.sqrt (secondRawMoment y b T) ≤ C := fun b ↦
    (Real.sqrt_le_sqrt (hB.secondRawMoment_le b T)).trans_eq (Real.sqrt_sq hB.C_pos.le)
  have hs1_ge : c ≤ s1 := hs_ge true
  have hs0_ge : c ≤ s0 := hs_ge false
  have hs1_le : s1 ≤ C := hs_le true
  have hs0_le : s0 ≤ C := hs_le false
  have hs_pos : 0 < s1 + s0 := by linarith
  have hp_eq : optimalPropensity y T = s1 / (s1 + s0) := by
    rw [optimalPropensity_def]; simp [s1, s0, hs_pos.ne']
  have hA_eq : A = (c + C) / c := by dsimp only [A]; field_simp [hc.ne']
  have h1A_eq : 1 / A = c / (c + C) := by rw [hA_eq, one_div_div]
  refine ⟨hA_ge, ?_, ?_⟩
  · rw [hp_eq, h1A_eq, div_le_div_iff₀ (by linarith) hs_pos]; nlinarith
  · have h1sub : 1 - c / (c + C) = C / (c + C) := by
      field_simp [(by linarith : 0 < c + C).ne']; ring
    rw [hp_eq, h1A_eq, h1sub, div_le_div_iff₀ hs_pos (by linarith)]; nlinarith

/-- Claim 2 (`\label{claim:pstartime}`, How Quickly Optimal Probability Enters Admissible
Region): under `OutcomeBounds y c C` and `ClippingSchedule h hInv`, setting
$t^* = h_{\mathrm{inv}}(1 + C/c)$, for every $T \ge 1$ and every round $t \in \mathbb{N}$ with
$t^* \le t + 1$,
$$
  p^*_T \in \bigl[1 / h(t + 1),\, 1 - 1 / h(t + 1)\bigr].
$$ -/
theorem claim2_optimalPropensity_mem_clipped {y : ℕ → Bool → ℝ} {c C : ℝ}
    (hB : OutcomeBounds y c C) {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {T : ℕ} (hT : 0 < T) {t : ℕ} (ht : hInv (1 + C / c) ≤ (t : ℝ) + 1) :
    optimalPropensity y T ∈ Set.Icc (1 / h ((t : ℝ) + 1)) (1 - 1 / h ((t : ℝ) + 1)) := by
  set A := 1 + C / c
  obtain ⟨hA2, hp_lo, hp_hi⟩ := claim1_optimalPropensity_bounds hB hT
  have hA_pos : 0 < A := by linarith
  have ht1_ge : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hh_ge_A : A ≤ h ((t : ℝ) + 1) := by
    by_cases hA_le_h1 : A ≤ h 1
    · exact hA_le_h1.trans
        (hS.h_strictMono.monotoneOn (Set.mem_Ici.mpr le_rfl) ht1_ge ht1_ge)
    · push Not at hA_le_h1
      have h_eq : h (hInv A) = A := hS.right_inv A hA_le_h1.le
      have h_mono : h (hInv A) ≤ h ((t : ℝ) + 1) :=
        hS.h_strictMono.monotoneOn (hS.hInv_ge_one A) ht1_ge ht
      linarith
  have hinv_le := one_div_le_one_div_of_le hA_pos hh_ge_A
  exact ⟨hinv_le.trans hp_lo, hp_hi.trans (by linarith)⟩

private lemma abs_neg_sq_div_cube_le {y p H C : ℝ} (hp0 : 0 < p) (hy : y ^ 2 ≤ C ^ 2)
    (hinv : 1 / p ≤ H) :
    |-(y ^ 2 / p ^ 3)| ≤ C ^ 2 * H ^ 3 := by
  rw [abs_neg, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hp0 3),
    div_eq_mul_inv, ← inv_pow, ← one_div]
  exact mul_le_mul hy (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity) (sq_nonneg C)

private lemma abs_sq_div_cube_le {y p H C : ℝ} (hp1 : 0 < 1 - p) (hy : y ^ 2 ≤ C ^ 2)
    (hinv : 1 / (1 - p) ≤ H) :
    |y ^ 2 / (1 - p) ^ 3| ≤ C ^ 2 * H ^ 3 := by
  rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hp1 3),
    div_eq_mul_inv, ← inv_pow, ← one_div]
  exact mul_le_mul hy (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity) (sq_nonneg C)

lemma claim3_gradient_moments_adapted {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : Ω → ℕ → Bool → ℝ} (hy_meas : ∀ t b, StronglyMeasurable[ℱ t] (fun ω ↦ y ω t b))
    {C : ℝ} (hC : 0 ≤ C) (hy_bdd : ∀ ω t b, |y ω t b| ≤ C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p) (hh_pos : ∀ t : ℕ, 0 < h ((t : ℝ) + 1)) (t : ℕ) :
    (∫ ω, clipOgdGradient (y ω) (fun s ↦ p s ω) (fun s ↦ Z s ω) t ∂P =
      ∫ ω, neymanObjectiveDeriv (y ω) t (p t ω) ∂P) ∧
    (∫ ω, |clipOgdGradient (y ω) (fun s ↦ p s ω) (fun s ↦ Z s ω) t| ∂P ≤
      2 * C ^ 2 * h ((t : ℝ) + 1) ^ 2) ∧
    (∫ ω, clipOgdGradient (y ω) (fun s ↦ p s ω) (fun s ↦ Z s ω) t ^ 2 ∂P ≤
      2 * C ^ 4 * h ((t : ℝ) + 1) ^ 5) := by
  have hy_sq_le : ∀ ω t b, y ω t b ^ 2 ≤ C ^ 2 := fun ω t b ↦ by
    have h1 : |y ω t b| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy_bdd ω t b) 2
    simpa [sq_abs] using h1
  have hinv_bdd := hD.inv_le_of_clipped hclip hh_pos t
  have hnn1 : ∀ ω, 0 ≤ 1 / p t ω := fun ω ↦ one_div_nonneg.mpr (hD.prob_pos t ω).le
  have hnn0 : ∀ ω, 0 ≤ 1 / (1 - p t ω) := fun ω ↦ one_div_nonneg.mpr (hD.one_sub_prob_pos t ω).le
  have hp_meas : StronglyMeasurable[ℱ t] (p t) := hD.prob_stronglyMeasurable t
  have ha0_meas : StronglyMeasurable[ℱ t] (fun ω ↦ y ω t true ^ 2 / p t ω ^ 3) :=
    ((hy_meas t true).pow 2).div (hp_meas.pow 3)
  have hb0_meas : StronglyMeasurable[ℱ t] (fun ω ↦ y ω t false ^ 2 / (1 - p t ω) ^ 3) :=
    ((hy_meas t false).pow 2).div ((stronglyMeasurable_const.sub hp_meas).pow 3)
  have ha_bdd : ∀ ω, |-(y ω t true ^ 2 / p t ω ^ 3)| ≤ C ^ 2 * h ((t : ℝ) + 1) ^ 3 := fun ω ↦
    abs_neg_sq_div_cube_le (hD.prob_pos t ω) (hy_sq_le ω t true) (hinv_bdd ω).1
  have hb_bdd : ∀ ω, |y ω t false ^ 2 / (1 - p t ω) ^ 3| ≤ C ^ 2 * h ((t : ℝ) + 1) ^ 3 := fun ω ↦
    abs_sq_div_cube_le (hD.one_sub_prob_pos t ω) (hy_sq_le ω t false) (hinv_bdd ω).2
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [clipOgdGradient_def]
    rw [hD.integral_ite_treatment (a := fun ω ↦ -(y ω t true ^ 2 / p t ω ^ 3))
      ha0_meas.neg hb0_meas ha_bdd hb_bdd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [neymanObjectiveDeriv_def]
    field_simp [(hD.prob_pos t ω).ne', (hD.one_sub_prob_pos t ω).ne']
  · have habs_eq : (fun ω ↦ |clipOgdGradient (y ω) (fun s ↦ p s ω) (fun s ↦ Z s ω) t|) =
        fun ω ↦ if Z t ω then y ω t true ^ 2 / p t ω ^ 3
          else y ω t false ^ 2 / (1 - p t ω) ^ 3 := by
      ext ω
      rw [clipOgdGradient_def]
      split_ifs
      · rw [abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (hD.prob_pos t ω).le 3))]
      · rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (hD.one_sub_prob_pos t ω).le 3))]
    rw [habs_eq, hD.integral_ite_treatment ha0_meas hb0_meas
      (fun ω ↦ by simpa [abs_neg] using ha_bdd ω) hb_bdd]
    have hpt_le : ∀ ω, p t ω * (y ω t true ^ 2 / p t ω ^ 3) +
        (1 - p t ω) * (y ω t false ^ 2 / (1 - p t ω) ^ 3) ≤
        2 * C ^ 2 * h ((t : ℝ) + 1) ^ 2 := fun ω ↦ by
      have hsimp : p t ω * (y ω t true ^ 2 / p t ω ^ 3) +
          (1 - p t ω) * (y ω t false ^ 2 / (1 - p t ω) ^ 3) =
          y ω t true ^ 2 * (1 / p t ω) ^ 2 + y ω t false ^ 2 * (1 / (1 - p t ω)) ^ 2 := by
        field_simp [(hD.prob_pos t ω).ne', (hD.one_sub_prob_pos t ω).ne']
      rw [hsimp]
      linarith [mul_le_mul (hy_sq_le ω t true) (pow_le_pow_left₀ (hnn1 ω) (hinv_bdd ω).1 2)
          (sq_nonneg _) (sq_nonneg C),
        mul_le_mul (hy_sq_le ω t false) (pow_le_pow_left₀ (hnn0 ω) (hinv_bdd ω).2 2)
          (sq_nonneg _) (sq_nonneg C)]
    have hint_rhs : Integrable (fun ω ↦ p t ω * (y ω t true ^ 2 / p t ω ^ 3) +
        (1 - p t ω) * (y ω t false ^ 2 / (1 - p t ω) ^ 3)) P :=
      hD.integrable_of_bounded
        ((hp_meas.mul ha0_meas).add ((stronglyMeasurable_const.sub hp_meas).mul hb0_meas))
        (B := 2 * C ^ 2 * h ((t : ℝ) + 1) ^ 2) fun ω ↦ by
          have := hD.prob_pos t ω; have := hD.one_sub_prob_pos t ω
          rw [abs_of_nonneg (by positivity)]; exact hpt_le ω
    exact (integral_mono hint_rhs (integrable_const _) hpt_le).trans_eq (by simp)
  · have hsq_eq : (fun ω ↦ clipOgdGradient (y ω) (fun s ↦ p s ω) (fun s ↦ Z s ω) t ^ 2) =
        fun ω ↦ if Z t ω then (y ω t true ^ 2 / p t ω ^ 3) ^ 2
          else (y ω t false ^ 2 / (1 - p t ω) ^ 3) ^ 2 := by
      ext ω; rw [clipOgdGradient_def]; split_ifs <;> ring
    rw [hsq_eq, hD.integral_ite_treatment
      (a := fun ω ↦ (y ω t true ^ 2 / p t ω ^ 3) ^ 2)
      (b := fun ω ↦ (y ω t false ^ 2 / (1 - p t ω) ^ 3) ^ 2)
      (ha0_meas.pow 2) (hb0_meas.pow 2)
      (fun ω ↦ by
        rw [abs_pow]; simpa [abs_neg] using pow_le_pow_left₀ (abs_nonneg _) (ha_bdd ω) 2)
      (fun ω ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_bdd ω) 2)]
    have hpt_le : ∀ ω, p t ω * (y ω t true ^ 2 / p t ω ^ 3) ^ 2 +
        (1 - p t ω) * (y ω t false ^ 2 / (1 - p t ω) ^ 3) ^ 2 ≤
        2 * C ^ 4 * h ((t : ℝ) + 1) ^ 5 := fun ω ↦ by
      have hsimp : p t ω * (y ω t true ^ 2 / p t ω ^ 3) ^ 2 +
          (1 - p t ω) * (y ω t false ^ 2 / (1 - p t ω) ^ 3) ^ 2 =
          (y ω t true ^ 2) ^ 2 * (1 / p t ω) ^ 5 +
            (y ω t false ^ 2) ^ 2 * (1 / (1 - p t ω)) ^ 5 := by
        field_simp [(hD.prob_pos t ω).ne', (hD.one_sub_prob_pos t ω).ne']
      have hy4 : ∀ b, (y ω t b ^ 2) ^ 2 ≤ C ^ 4 := fun b ↦ by
        linarith [pow_le_pow_left₀ (sq_nonneg _) (hy_sq_le ω t b) 2,
          show (C ^ 2) ^ 2 = C ^ 4 by ring]
      rw [hsimp]
      linarith [mul_le_mul (hy4 true) (pow_le_pow_left₀ (hnn1 ω) (hinv_bdd ω).1 5)
          (pow_nonneg (hnn1 ω) 5) (pow_nonneg hC 4),
        mul_le_mul (hy4 false) (pow_le_pow_left₀ (hnn0 ω) (hinv_bdd ω).2 5)
          (pow_nonneg (hnn0 ω) 5) (pow_nonneg hC 4)]
    have hint_rhs : Integrable (fun ω ↦ p t ω * (y ω t true ^ 2 / p t ω ^ 3) ^ 2 +
        (1 - p t ω) * (y ω t false ^ 2 / (1 - p t ω) ^ 3) ^ 2) P :=
      hD.integrable_of_bounded
        ((hp_meas.mul (ha0_meas.pow 2)).add
          ((stronglyMeasurable_const.sub hp_meas).mul (hb0_meas.pow 2)))
        (B := 2 * C ^ 4 * h ((t : ℝ) + 1) ^ 5) fun ω ↦ by
          have := hD.prob_pos t ω; have := hD.one_sub_prob_pos t ω
          rw [abs_of_nonneg (by positivity)]; exact hpt_le ω
    exact (integral_mono hint_rhs (integrable_const _) hpt_le).trans_eq (by simp)

/-- Claim 3 (`\label{claim:moments}`, Gradient Raw Moment Bounds): for any $h$-clipped adaptive
design and bounded outcomes, the ClipOGD gradient estimator $g_t$ satisfies
$\mathbb{E}[g_t] = \mathbb{E}[f'_t(p_t)]$, $\mathbb{E}[|g_t|] \le 2 C^2 h(t + 1)^2$, and
$\mathbb{E}[g_t^2] \le 2 C^4 h(t + 1)^5$. -/
theorem claim3_gradient_moments {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p) (hh_pos : ∀ t : ℕ, 0 < h ((t : ℝ) + 1)) (t : ℕ) :
    (∫ ω, clipOgdGradient y (fun s ↦ p s ω) (fun s ↦ Z s ω) t ∂P =
      ∫ ω, neymanObjectiveDeriv y t (p t ω) ∂P) ∧
    (∫ ω, |clipOgdGradient y (fun s ↦ p s ω) (fun s ↦ Z s ω) t| ∂P ≤
      2 * C ^ 2 * h ((t : ℝ) + 1) ^ 2) ∧
    (∫ ω, clipOgdGradient y (fun s ↦ p s ω) (fun s ↦ Z s ω) t ^ 2 ∂P ≤
      2 * C ^ 4 * h ((t : ℝ) + 1) ^ 5) :=
  claim3_gradient_moments_adapted (y := fun _ ↦ y) (fun _ _ ↦ stronglyMeasurable_const) hB.C_pos.le
    (fun _ t b ↦ hB.abs_le t b) hD hclip hh_pos t

lemma claim4_neymanObjective_strongConvex_of_sq {y : ℕ → Bool → ℝ} {c : ℝ}
    (hy_sq : ∀ t : ℕ, c ^ 2 ≤ y t true ^ 2 + y t false ^ 2) (t : ℕ) {p p' : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp' : p' ∈ Set.Ioo (0 : ℝ) 1) :
    neymanObjective y t p - neymanObjective y t p' ≤
      neymanObjectiveDeriv y t p * (p - p') - c ^ 2 * (p - p') ^ 2 := by
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hp'0 : 0 < p' := hp'.1
  have hp'1 : 0 < 1 - p' := sub_pos.mpr hp'.2
  have hid : neymanObjective y t p' - neymanObjective y t p -
      neymanObjectiveDeriv y t p * (p' - p) =
      (p - p') ^ 2 * (y t true ^ 2 / (p ^ 2 * p') +
        y t false ^ 2 / ((1 - p) ^ 2 * (1 - p'))) := by
    rw [neymanObjective_def, neymanObjective_def, neymanObjectiveDeriv_def]
    field_simp [hp0.ne', hp1.ne', hp'0.ne', hp'1.ne']; ring
  have hp_prod : p ^ 2 * p' ≤ 1 := by
    have : p ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hp0.le hp.2.le 2; nlinarith
  have h1p_prod : (1 - p) ^ 2 * (1 - p') ≤ 1 := by
    have : (1 - p) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hp1.le (by linarith) 2; nlinarith
  have h1 : y t true ^ 2 ≤ y t true ^ 2 / (p ^ 2 * p') := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (y t true)]
  have h2 : y t false ^ 2 ≤ y t false ^ 2 / ((1 - p) ^ 2 * (1 - p')) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (y t false)]
  have hquad := mul_le_mul_of_nonneg_right (show c ^ 2 ≤
    y t true ^ 2 / (p ^ 2 * p') + y t false ^ 2 / ((1 - p) ^ 2 * (1 - p')) by
      linarith [hy_sq t]) (sq_nonneg (p - p'))
  linarith

/-- Claim 4 (`\label{claim:strong}`, Strong Convexity of Objective): under `OutcomeBounds y c C`,
each per-round Neyman objective $f_t$ is $2 c^2$-strongly convex on $(0, 1)$:
$$
  f_t(p) - f_t(p') \le f'_t(p) (p - p') - c^2 (p - p')^2.
$$ -/
theorem claim4_neymanObjective_strongConvex {y : ℕ → Bool → ℝ} {c C : ℝ}
    (hB : OutcomeBounds y c C) (t : ℕ) {p p' : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp' : p' ∈ Set.Ioo (0 : ℝ) 1) :
    neymanObjective y t p - neymanObjective y t p' ≤
      neymanObjectiveDeriv y t p * (p - p') - c ^ 2 * (p - p') ^ 2 :=
  claim4_neymanObjective_strongConvex_of_sq hB.round_sq_ge t hp hp'

/-- Adapted one-step expected regret recursion for `ClipOGD` iterates when potential outcomes
`y : Ω → ℕ → Bool → ℝ` are $\mathcal{F}_t$-measurable and roundwise bounded. -/
theorem claim5_oneStep_regret_bound_adapted {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : Ω → ℕ → Bool → ℝ} (hy_meas : ∀ t b, StronglyMeasurable[ℱ t] (fun ω ↦ y ω t b))
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hy_bdd : ∀ ω t b, |y ω t b| ≤ C)
    (hy_sq : ∀ ω t, c ^ 2 ≤ y ω t true ^ 2 + y ω t false ^ 2)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 0 < η (s + 1))
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdIterates (y ω) η (fun s ↦ 1 / h (s : ℝ)) (fun s ↦ Z s ω) t) Z)
    {pStar : ℝ} (hpStar_lo : 1 / (1 + C / c) ≤ pStar)
    (hpStar_hi : pStar ≤ 1 - 1 / (1 + C / c)) (t : ℕ) :
    let δ : ℕ → ℝ := fun s ↦ 1 / h (s : ℝ)
    let p : ℕ → Ω → ℝ := fun s ω ↦ clipOgdIterates (y ω) η δ (fun r ↦ Z r ω) s
    let tStar : ℝ := hInv (1 + C / c)
    ∫ ω, (neymanObjective (y ω) t (p t ω) - neymanObjective (y ω) t pStar) ∂P ≤
      (1 / (2 * η (t + 2)) - c ^ 2) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
        (1 / (2 * η (t + 2))) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P +
        η (t + 2) * C ^ 4 * h ((t : ℝ) + 1) ^ 5 +
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
          2 * (1 / (η (t + 2) * h ((t : ℝ) + 2)) + C ^ 2 * h ((t : ℝ) + 1) ^ 2)
        else 0) := by
  intro δ p tStar
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hy_sq_le : ∀ ω t b, y ω t b ^ 2 ≤ C ^ 2 := fun ω t b ↦ by
    have h1 : |y ω t b| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy_bdd ω t b) 2
    simpa [sq_abs] using h1
  set A := 1 + C / c
  have hA2 : 2 ≤ A := by
    have := (one_le_div hc).mpr hcC
    dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hpStar_Ioo : pStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (one_div_pos.mpr hA_pos) hpStar_lo,
      lt_of_le_of_lt hpStar_hi (sub_lt_self 1 (one_div_pos.mpr hA_pos))⟩
  have hpStar_01 : pStar ∈ Set.Icc (0 : ℝ) 1 := ⟨hpStar_Ioo.1.le, hpStar_Ioo.2.le⟩
  have hδ_props : ∀ s : ℕ, 0 < δ (s + 1) ∧ δ (s + 1) ≤ 1 - δ (s + 1) := fun s ↦ by
    have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]
    have hh2 := hS.h_gt_two _ hs1
    have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hh2.le
    refine ⟨by dsimp only [δ]; positivity, by dsimp only [δ]; linarith⟩
  have hclip : IsClippedDesign h p := by
    rw [isClippedDesign_def]; intro s ω
    simpa [p, δ, Nat.cast_add, Nat.cast_one] using
      clipOgdIterates_mem_clipped (y ω) η δ (fun r ↦ Z r ω) (fun r ↦ (hδ_props r).2) s
  have hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1) := fun s ↦ by
    have := hS.h_gt_two ((s : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) s]); linarith
  have hinv_t := hD.inv_le_of_clipped hclip hh_pos t
  set g : Ω → ℝ := fun ω ↦ clipOgdGradient (y ω) (fun s ↦ p s ω) (fun s ↦ Z s ω) t
  have hη2 : 0 < η (t + 2) := hη (t + 1)
  have hδ2_pos : 0 < δ (t + 2) := (hδ_props (t + 1)).1
  have hδ2_le : δ (t + 2) ≤ 1 - δ (t + 2) := (hδ_props (t + 1)).2
  have hδ2_eq : δ (t + 2) = 1 / h ((t : ℝ) + 2) := by simp [δ, Nat.cast_add]
  have hnot_in_imp : pStar ∉ Set.Icc (δ (t + 2)) (1 - δ (t + 2)) →
      h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar := by
    intro hnotin
    have hh_lt_A : ¬ (A ≤ h ((t : ℝ) + 2)) := fun hge ↦ by
      have hinv := one_div_le_one_div_of_le hA_pos hge
      rw [hδ2_eq] at hnotin
      exact hnotin ⟨hinv.trans hpStar_lo, hpStar_hi.trans (by linarith)⟩
    have ht2_ge : (1 : ℝ) ≤ (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hh1_le_A : h 1 ≤ A := by
      by_contra hgt; push Not at hgt
      exact hh_lt_A (hgt.le.trans (hS.h_strictMono.monotoneOn
        (Set.mem_Ici.mpr le_rfl) ht2_ge ht2_ge))
    refine ⟨hh1_le_A, ?_⟩
    by_contra hgt; push Not at hgt
    have := hS.right_inv A hh1_le_A
    have := hS.h_strictMono.monotoneOn (hS.hInv_ge_one A) ht2_ge hgt.le
    exact hh_lt_A (by linarith)
  have hp_sub_le : ∀ (s : ℕ) (ω : Ω), |p s ω - pStar| ≤ 1 := fun s ω ↦ by
    rw [abs_le]
    constructor <;> linarith [hD.prob_pos s ω, (hD.prob_mem_Ioo s ω).2, hpStar_01.1, hpStar_01.2]
  have hpt_sq : ∀ ω : Ω,
      2 * η (t + 2) * (g ω * (p t ω - pStar)) ≤
        (p t ω - pStar) ^ 2 - (p (t + 1) ω - pStar) ^ 2 + η (t + 2) ^ 2 * g ω ^ 2 +
          (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
            4 * η (t + 2) * δ (t + 2) * (1 / η (t + 2) + |g ω| / 2)
          else 0) := fun ω ↦ by
    have hp_step : p (t + 1) ω = clipToInterval (δ (t + 2)) (p t ω - η (t + 2) * g ω) := by
      dsimp only [p, g]; rw [clipOgdIterates_succ, clipOgdStep_def]
    have hproj := abs_clipToInterval_sub_le hδ2_pos.le hδ2_le hpStar_01 (p t ω - η (t + 2) * g ω)
    rw [← hp_step] at hproj
    have hproj_tStar : |p (t + 1) ω - pStar| ≤ |p t ω - η (t + 2) * g ω - pStar| +
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then δ (t + 2) else 0) := by
      by_cases hp_in : pStar ∈ Set.Icc (δ (t + 2)) (1 - δ (t + 2))
      · simp only [hp_in, ↓reduceIte, add_zero] at hproj
        have hnn : 0 ≤ if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then δ (t + 2) else 0 := by
          split_ifs <;> linarith
        linarith
      · have ht_le := hnot_in_imp hp_in
        simpa [hp_in, ht_le] using hproj
    have hsq1 : (p (t + 1) ω - pStar) ^ 2 ≤ (|p t ω - η (t + 2) * g ω - pStar| +
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then δ (t + 2) else 0)) ^ 2 :=
      sq_abs (p (t + 1) ω - pStar) ▸ pow_le_pow_left₀ (abs_nonneg _) hproj_tStar 2
    by_cases ht_le : h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar
    · simp only [ht_le, and_self, ↓reduceIte] at hsq1 ⊢
      have hdiff_le : |p t ω - η (t + 2) * g ω - pStar| ≤ 1 + η (t + 2) * |g ω| := by
        calc
          |p t ω - η (t + 2) * g ω - pStar|
            = |(p t ω - pStar) - η (t + 2) * g ω| := by ring_nf
          _ ≤ |p t ω - pStar| + η (t + 2) * |g ω| := by
              simpa [abs_mul, abs_of_pos hη2] using abs_sub (p t ω - pStar) (η (t + 2) * g ω)
          _ ≤ 1 + η (t + 2) * |g ω| := by linarith [hp_sub_le t ω]
      have hexp1 : (|p t ω - η (t + 2) * g ω - pStar| + δ (t + 2)) ^ 2 =
          (p t ω - pStar) ^ 2 + η (t + 2) ^ 2 * g ω ^ 2 -
            2 * η (t + 2) * (g ω * (p t ω - pStar)) +
            δ (t + 2) * (2 * |p t ω - η (t + 2) * g ω - pStar| + δ (t + 2)) := by
        linear_combination sq_abs (p t ω - η (t + 2) * g ω - pStar)
      have hmul := mul_le_mul_of_nonneg_left (show 2 * |p t ω - η (t + 2) * g ω - pStar| +
        δ (t + 2) ≤ 4 + 2 * η (t + 2) * |g ω| by linarith) hδ2_pos.le
      have hrhs : 4 * η (t + 2) * δ (t + 2) * (1 / η (t + 2) + |g ω| / 2) =
          δ (t + 2) * (4 + 2 * η (t + 2) * |g ω|) := by field_simp [hη2.ne']; ring
      linarith
    · simp only [ht_le, ↓reduceIte, add_zero] at hsq1 ⊢
      have hexp0 : |p t ω - η (t + 2) * g ω - pStar| ^ 2 = (p t ω - pStar) ^ 2 +
          η (t + 2) ^ 2 * g ω ^ 2 - 2 * η (t + 2) * (g ω * (p t ω - pStar)) := by
        linear_combination sq_abs (p t ω - η (t + 2) * g ω - pStar)
      linarith
  have hp_meas : ∀ s : ℕ, StronglyMeasurable[ℱ s] (p s) := fun s ↦ hD.prob_stronglyMeasurable s
  have hg_meas : StronglyMeasurable[ℱ (t + 1)] g := by
    have heq : g = fun ω ↦ if Z t ω then -(y ω t true ^ 2 / p t ω ^ 3)
        else y ω t false ^ 2 / (1 - p t ω) ^ 3 :=
      funext fun ω ↦ clipOgdGradient_def (y ω) (fun s ↦ p s ω) (fun s ↦ Z s ω) t
    rw [heq]
    let _ : MeasurableSpace Ω := ℱ (t + 1)
    have hy1 := ((hy_meas t true).mono (ℱ.mono (Nat.le_succ t))).pow 2
    have hy0 := ((hy_meas t false).mono (ℱ.mono (Nat.le_succ t))).pow 2
    exact StronglyMeasurable.ite (hZ t (measurableSet_singleton true))
      (hy1.div ((hp_meas t).mono (ℱ.mono (Nat.le_succ t)) |>.pow 3)).neg
      (hy0.div ((stronglyMeasurable_const.sub ((hp_meas t).mono (ℱ.mono (Nat.le_succ t)))).pow 3))
  have ha_bdd : ∀ ω, |-(y ω t true ^ 2 / p t ω ^ 3)| ≤ C ^ 2 * h ((t : ℝ) + 1) ^ 3 := fun ω ↦
    abs_neg_sq_div_cube_le (hD.prob_pos t ω) (hy_sq_le ω t true) (hinv_t ω).1
  have hb_bdd : ∀ ω, |y ω t false ^ 2 / (1 - p t ω) ^ 3| ≤ C ^ 2 * h ((t : ℝ) + 1) ^ 3 :=
    fun ω ↦ abs_sq_div_cube_le (hD.one_sub_prob_pos t ω) (hy_sq_le ω t false) (hinv_t ω).2
  set Bg : ℝ := C ^ 2 * h ((t : ℝ) + 1) ^ 3
  have hg_bdd : ∀ ω, |g ω| ≤ Bg := fun ω ↦ by
    simp only [g, clipOgdGradient_def]; split_ifs
    · exact ha_bdd ω
    · exact hb_bdd ω
  have hp_sq_int : ∀ s : ℕ, Integrable (fun ω ↦ (p s ω - pStar) ^ 2) P := fun s ↦
    hD.integrable_of_bounded (((hp_meas s).sub stronglyMeasurable_const).pow 2) (B := 1)
      fun ω ↦ by
        rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hp_sub_le s ω) 2
  have hg_abs_int : Integrable (fun ω ↦ |g ω|) P :=
    hD.integrable_of_bounded hg_meas.norm (B := Bg) fun ω ↦ by
      simpa [Real.norm_eq_abs] using hg_bdd ω
  have hg_sq_int : Integrable (fun ω ↦ g ω ^ 2) P :=
    hD.integrable_of_bounded (hg_meas.pow 2) (B := Bg ^ 2) fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd ω) 2
  have hg_cross_int : Integrable (fun ω ↦ g ω * (p t ω - pStar)) P :=
    hD.integrable_of_bounded
      (hg_meas.mul (((hp_meas t).mono (ℱ.mono (Nat.le_succ t))).sub stronglyMeasurable_const))
      (B := max Bg 0 * 1) fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul ((hg_bdd ω).trans (le_max_left _ _)) (hp_sub_le t ω)
          (abs_nonneg _) (le_max_right _ _)
  have hg_cross_eq : ∫ ω, g ω * (p t ω - pStar) ∂P =
      ∫ ω, neymanObjectiveDeriv (y ω) t (p t ω) * (p t ω - pStar) ∂P := by
    have ha_m : StronglyMeasurable[ℱ t]
        (fun ω ↦ (-(y ω t true ^ 2 / p t ω ^ 3)) * (p t ω - pStar)) :=
      ((((hy_meas t true).pow 2).div ((hp_meas t).pow 3)).neg).mul
        ((hp_meas t).sub stronglyMeasurable_const)
    have hb_m : StronglyMeasurable[ℱ t]
        (fun ω ↦ (y ω t false ^ 2 / (1 - p t ω) ^ 3) * (p t ω - pStar)) :=
      (((hy_meas t false).pow 2).div ((stronglyMeasurable_const.sub (hp_meas t)).pow 3)).mul
        ((hp_meas t).sub stronglyMeasurable_const)
    have heq : (fun ω ↦ g ω * (p t ω - pStar)) =
        fun ω ↦ if Z t ω then (-(y ω t true ^ 2 / p t ω ^ 3)) * (p t ω - pStar)
          else (y ω t false ^ 2 / (1 - p t ω) ^ 3) * (p t ω - pStar) := by
      ext ω; simp only [g, clipOgdGradient_def]; split_ifs <;> rfl
    have hBg_nn : 0 ≤ Bg := by have := hh_pos t; positivity
    have ha_prod_bdd : ∀ ω, |(-(y ω t true ^ 2 / p t ω ^ 3)) * (p t ω - pStar)| ≤ Bg * 1 :=
      fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul (ha_bdd ω) (hp_sub_le t ω) (abs_nonneg _) hBg_nn
    have hb_prod_bdd : ∀ ω, |(y ω t false ^ 2 / (1 - p t ω) ^ 3) * (p t ω - pStar)| ≤ Bg * 1 :=
      fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul (hb_bdd ω) (hp_sub_le t ω) (abs_nonneg _) hBg_nn
    have hce := hD.integral_ite_treatment ha_m hb_m ha_prod_bdd hb_prod_bdd
    rw [heq, hce]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [p, δ]
    rw [neymanObjectiveDeriv_def]
    field_simp [(hD.prob_pos t ω).ne', (hD.one_sub_prob_pos t ω).ne']
  obtain ⟨_, hmom1, hmom2⟩ := claim3_gradient_moments_adapted hy_meas hC.le hy_bdd hD hclip hh_pos t
  have hmom1' : ∫ ω, |g ω| ∂P ≤ 2 * C ^ 2 * h ((t : ℝ) + 1) ^ 2 := hmom1
  have hmom2' : ∫ ω, g ω ^ 2 ∂P ≤ 2 * C ^ 4 * h ((t : ℝ) + 1) ^ 5 := hmom2
  have h_sc : ∫ ω, (neymanObjective (y ω) t (p t ω) - neymanObjective (y ω) t pStar) ∂P ≤
      ∫ ω, neymanObjectiveDeriv (y ω) t (p t ω) * (p t ω - pStar) ∂P -
        c ^ 2 * ∫ ω, (p t ω - pStar) ^ 2 ∂P := by
    have hney_int : Integrable (fun ω ↦ neymanObjective (y ω) t (p t ω)) P := by
      have hm : StronglyMeasurable[ℱ t] (fun ω ↦ neymanObjective (y ω) t (p t ω)) := by
        simp_rw [neymanObjective_def]
        exact (((hy_meas t true).pow 2).div (hp_meas t)).add
          (((hy_meas t false).pow 2).div (stronglyMeasurable_const.sub (hp_meas t)))
      refine hD.integrable_of_bounded hm
        (B := C ^ 2 * h ((t : ℝ) + 1) + C ^ 2 * h ((t : ℝ) + 1)) fun ω ↦ ?_
      rw [neymanObjective_def]
      have hpos1 := hD.prob_pos t ω
      have hpos0 := hD.one_sub_prob_pos t ω
      have hnn1 := one_div_nonneg.mpr hpos1.le
      have hnn0 := one_div_nonneg.mpr hpos0.le
      rw [abs_of_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hpos1.le)
          (div_nonneg (sq_nonneg _) hpos0.le)),
        div_eq_mul_inv (y ω t true ^ 2), div_eq_mul_inv (y ω t false ^ 2), ← one_div, ← one_div]
      exact add_le_add (mul_le_mul (hy_sq_le ω t true) (hinv_t ω).1 hnn1 (sq_nonneg C))
        (mul_le_mul (hy_sq_le ω t false) (hinv_t ω).2 hnn0 (sq_nonneg C))
    have hney_star_int : Integrable (fun ω ↦ neymanObjective (y ω) t pStar) P := by
      have hm : StronglyMeasurable[ℱ t] (fun ω ↦ neymanObjective (y ω) t pStar) := by
        simp_rw [neymanObjective_def]
        exact (((hy_meas t true).pow 2).div stronglyMeasurable_const).add
          (((hy_meas t false).pow 2).div stronglyMeasurable_const)
      refine hD.integrable_of_bounded hm
        (B := C ^ 2 / pStar + C ^ 2 / (1 - pStar)) fun ω ↦ ?_
      rw [neymanObjective_def]
      have hp'1 : 0 < 1 - pStar := sub_pos.mpr hpStar_Ioo.2
      rw [abs_of_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hpStar_Ioo.1.le)
          (div_nonneg (sq_nonneg _) hp'1.le))]
      exact add_le_add (div_le_div_of_nonneg_right (hy_sq_le ω t true) hpStar_Ioo.1.le)
        (div_le_div_of_nonneg_right (hy_sq_le ω t false) hp'1.le)
    have hderiv_int :
        Integrable (fun ω ↦ neymanObjectiveDeriv (y ω) t (p t ω) * (p t ω - pStar)) P := by
      have hm : StronglyMeasurable[ℱ t]
          (fun ω ↦ neymanObjectiveDeriv (y ω) t (p t ω) * (p t ω - pStar)) := by
        simp_rw [neymanObjectiveDeriv_def]
        exact (((((hy_meas t true).pow 2).div ((hp_meas t).pow 2)).neg.add
          (((hy_meas t false).pow 2).div ((stronglyMeasurable_const.sub (hp_meas t)).pow 2)))).mul
          ((hp_meas t).sub stronglyMeasurable_const)
      refine hD.integrable_of_bounded hm
        (B := (C ^ 2 * h ((t : ℝ) + 1) ^ 2 + C ^ 2 * h ((t : ℝ) + 1) ^ 2) * 1) fun ω ↦ ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (hp_sub_le t ω) (abs_nonneg _) (by positivity)
      rw [neymanObjectiveDeriv_def]
      have hnn1 := one_div_nonneg.mpr (hD.prob_pos t ω).le
      have hnn0 := one_div_nonneg.mpr (hD.one_sub_prob_pos t ω).le
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_div, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _),
        div_eq_mul_inv (y ω t true ^ 2), div_eq_mul_inv (y ω t false ^ 2),
        ← inv_pow, ← inv_pow, ← one_div, ← one_div]
      exact add_le_add
        (mul_le_mul (hy_sq_le ω t true) (pow_le_pow_left₀ hnn1 (hinv_t ω).1 2)
          (sq_nonneg _) (sq_nonneg C))
        (mul_le_mul (hy_sq_le ω t false) (pow_le_pow_left₀ hnn0 (hinv_t ω).2 2)
          (sq_nonneg _) (sq_nonneg C))
    have hmono := integral_mono (hney_int.sub hney_star_int)
      (hderiv_int.sub ((hp_sq_int t).const_mul (c ^ 2)))
      fun ω ↦ claim4_neymanObjective_strongConvex_of_sq (hy_sq ω) t
        (hD.prob_mem_Ioo t ω) hpStar_Ioo
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub hderiv_int ((hp_sq_int t).const_mul (c ^ 2)), integral_const_mul] at hmono
    exact hmono
  have hp_diff_int : Integrable (fun ω ↦ (p t ω - pStar) ^ 2 - (p (t + 1) ω - pStar) ^ 2) P :=
    (hp_sq_int t).sub (hp_sq_int (t + 1))
  have hg_scaled_int : Integrable (fun ω ↦ η (t + 2) ^ 2 * g ω ^ 2) P :=
    hg_sq_int.const_mul (η (t + 2) ^ 2)
  have hint12 : Integrable (fun ω ↦
      (p t ω - pStar) ^ 2 - (p (t + 1) ω - pStar) ^ 2 + η (t + 2) ^ 2 * g ω ^ 2) P :=
    hp_diff_int.add hg_scaled_int
  have hdiv_step : ∫ ω, neymanObjectiveDeriv (y ω) t (p t ω) * (p t ω - pStar) ∂P ≤
      (1 / (2 * η (t + 2))) *
        (∫ ω, (p t ω - pStar) ^ 2 ∂P - ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P) +
        η (t + 2) * C ^ 4 * h ((t : ℝ) + 1) ^ 5 +
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
          2 * (1 / (η (t + 2) * h ((t : ℝ) + 2)) + C ^ 2 * h ((t : ℝ) + 1) ^ 2)
        else 0) := by
    rw [← hg_cross_eq, ← mul_le_mul_iff_of_pos_left (by positivity : 0 < 2 * η (t + 2))]
    have hh2_gt1 : 1 ≤ h ((t : ℝ) + 2) := by
      have := hS.h_gt_two ((t : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) t]); linarith
    have hh2_ne : h ((t : ℝ) + 2) ≠ 0 := by linarith
    have h1 : η (t + 2) ^ 2 * ∫ ω, g ω ^ 2 ∂P ≤
        η (t + 2) ^ 2 * (2 * C ^ 4 * h ((t : ℝ) + 1) ^ 5) :=
      mul_le_mul_of_nonneg_left hmom2' (sq_nonneg _)
    set I0 := ∫ ω, (p t ω - pStar) ^ 2 ∂P
    set I1 := ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P
    have hmain_eq : I0 - I1 + η (t + 2) ^ 2 * (2 * C ^ 4 * h ((t : ℝ) + 1) ^ 5) =
        2 * η (t + 2) *
          ((1 / (2 * η (t + 2))) * (I0 - I1) + η (t + 2) * C ^ 4 * h ((t : ℝ) + 1) ^ 5) := by
      field_simp [hη2.ne']
    by_cases ht_le : h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar
    · simp only [ht_le, and_self, ↓reduceIte, hδ2_eq] at hpt_sq ⊢
      have htail_int : Integrable (fun ω ↦
          4 * η (t + 2) * (1 / h ((t : ℝ) + 2)) * (1 / η (t + 2) + |g ω| / 2)) P :=
        (integrable_const (1 / η (t + 2)) |>.add (hg_abs_int.div_const 2)).const_mul
          (4 * η (t + 2) * (1 / h ((t : ℝ) + 2)))
      have hint_r : Integrable (fun ω ↦ (p t ω - pStar) ^ 2 - (p (t + 1) ω - pStar) ^ 2 +
          η (t + 2) ^ 2 * g ω ^ 2 +
          4 * η (t + 2) * (1 / h ((t : ℝ) + 2)) * (1 / η (t + 2) + |g ω| / 2)) P :=
        hint12.add htail_int
      have hmono := integral_mono (hg_cross_int.const_mul (2 * η (t + 2))) hint_r hpt_sq
      rw [integral_const_mul, integral_add hint12 htail_int,
        integral_add hp_diff_int hg_scaled_int, integral_sub (hp_sq_int t) (hp_sq_int (t + 1)),
        integral_const_mul, integral_const_mul,
        integral_add (integrable_const _) (hg_abs_int.div_const 2),
        integral_const, integral_div] at hmono
      simp only [probReal_univ, one_smul] at hmono
      have h2 := mul_le_mul_of_nonneg_left (show 1 / η (t + 2) + (∫ ω, |g ω| ∂P) / 2 ≤
        1 / η (t + 2) + (2 * C ^ 2 * h ((t : ℝ) + 1) ^ 2) / 2 by linarith)
        (by positivity : 0 ≤ 4 * η (t + 2) * (1 / h ((t : ℝ) + 2)))
      have hid : 4 * η (t + 2) * (1 / h ((t : ℝ) + 2)) *
          (1 / η (t + 2) + 2 * C ^ 2 * h ((t : ℝ) + 1) ^ 2 / 2) =
          4 / h ((t : ℝ) + 2) +
            4 * η (t + 2) * C ^ 2 * h ((t : ℝ) + 1) ^ 2 * (1 / h ((t : ℝ) + 2)) := by
        field_simp [hη2.ne', hh2_ne]
      have hid2 : 2 * η (t + 2) *
          (2 * (1 / (η (t + 2) * h ((t : ℝ) + 2)) + C ^ 2 * h ((t : ℝ) + 1) ^ 2)) =
          4 / h ((t : ℝ) + 2) + 4 * η (t + 2) * C ^ 2 * h ((t : ℝ) + 1) ^ 2 := by
        field_simp [hη2.ne', hh2_ne]; norm_num
      have hinv_le1 : 1 / h ((t : ℝ) + 2) ≤ 1 := by
        simpa using one_div_le_one_div_of_le zero_lt_one hh2_gt1
      have hmul := mul_le_mul_of_nonneg_left hinv_le1
        (show 0 ≤ 4 * η (t + 2) * C ^ 2 * h ((t : ℝ) + 1) ^ 2 by positivity)
      linarith
    · simp only [ht_le, ↓reduceIte, add_zero] at hpt_sq ⊢
      have hmono := integral_mono (hg_cross_int.const_mul (2 * η (t + 2))) hint12 hpt_sq
      rw [integral_const_mul, integral_add hp_diff_int hg_scaled_int,
        integral_sub (hp_sq_int t) (hp_sq_int (t + 1)), integral_const_mul] at hmono
      linarith
  linarith

/-- Claim 5 (`\label{claim:onestep}`, One-Step Expected Regret Recursion): for ClipOGD iterates
$p_{t+1} = \Pi_{[\delta_{t+2}, 1 - \delta_{t+2}]}(p_t - \eta_{t+2} g_t)$ with
$\delta_{t+2} = 1 / h(t + 2)$, any comparator $p^* \in [1/A, 1 - 1/A]$ ($A = 1 + C/c$), and
$t^* = h_{\mathrm{inv}}(A)$,
$$
  \mathbb{E}[f_t(p_t) - f_t(p^*)]
  \le \left(\frac{1}{2 \eta_{t+2}} - c^2\right) \mathbb{E}[(p_t - p^*)^2]
    - \frac{1}{2 \eta_{t+2}} \mathbb{E}[(p_{t+1} - p^*)^2]
    + \eta_{t+2} C^4 h(t + 1)^5
    + 2 \cdot \mathbf{1}_{h(1) \le A \land t + 2 \le t^*}
      \left(\frac{1}{\eta_{t+2} h(t + 2)} + C^2 h(t + 1)^2\right).
$$ -/
theorem claim5_oneStep_regret_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 0 < η (s + 1))
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdIterates y η (fun s ↦ 1 / h (s : ℝ)) (fun s ↦ Z s ω) t) Z)
    {pStar : ℝ} (hpStar_lo : 1 / (1 + C / c) ≤ pStar)
    (hpStar_hi : pStar ≤ 1 - 1 / (1 + C / c)) (t : ℕ) :
    let δ : ℕ → ℝ := fun s ↦ 1 / h (s : ℝ)
    let p : ℕ → Ω → ℝ := fun s ω ↦ clipOgdIterates y η δ (fun r ↦ Z r ω) s
    let tStar : ℝ := hInv (1 + C / c)
    ∫ ω, (neymanObjective y t (p t ω) - neymanObjective y t pStar) ∂P ≤
      (1 / (2 * η (t + 2)) - c ^ 2) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
        (1 / (2 * η (t + 2))) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P +
        η (t + 2) * C ^ 4 * h ((t : ℝ) + 1) ^ 5 +
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
          2 * (1 / (η (t + 2) * h ((t : ℝ) + 2)) + C ^ 2 * h ((t : ℝ) + 1) ^ 2)
        else 0) :=
  claim5_oneStep_regret_bound_adapted (y := fun _ ↦ y) (fun _ _ ↦ stronglyMeasurable_const)
    hB.c_pos hB.c_le_C (fun _ t b ↦ hB.abs_le t b) (fun _ t ↦ hB.round_sq_ge t)
    hS hη hZ hD hpStar_lo hpStar_hi t

/-- $\mathrm{ClipOGD}^{\mathrm{SC}}$ conforms to the first-order Neyman regret minimization
protocol `IsFirstOrderNeymanAlgorithm` (Appendix C.3, line 317 of `appendix.tex`). -/
theorem clipOgdSC_firstOrderNeymanAlgorithm {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) Z) :
    IsFirstOrderNeymanAlgorithm ℱ P y h
      (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t)
      (fun t ω ↦ clipOgdGradient y (clipOgdSC y c h (fun s ↦ Z s ω)) (fun s ↦ Z s ω) t) := by
  have hZ := hD.treatment_measurable
  have hclip : IsClippedDesign h (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) :=
    clipOgdSC_isClipped y c (fun s ↦ (hS.h_gt_two _
      (by linarith [Nat.cast_nonneg (α := ℝ) s])).le) Z
  have hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1) := fun s ↦ by
    have := hS.h_gt_two ((s : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) s]); linarith
  refine ⟨hD.prob_stronglyMeasurable, hD.prob_mem_Ioo, hclip, ?_, ?_⟩
  · intro t
    have hp_meas := (hD.prob_stronglyMeasurable t).mono (ℱ.mono (Nat.le_succ t))
    have heq : (fun ω ↦ clipOgdGradient y (clipOgdSC y c h (fun s ↦ Z s ω))
        (fun s ↦ Z s ω) t) =
        fun ω ↦ if Z t ω then -(y t true ^ 2 / clipOgdSC y c h (fun s ↦ Z s ω) t ^ 3)
          else y t false ^ 2 / (1 - clipOgdSC y c h (fun s ↦ Z s ω) t) ^ 3 :=
      funext fun ω ↦ clipOgdGradient_def y (clipOgdSC y c h (fun s ↦ Z s ω)) (fun s ↦ Z s ω) t
    rw [heq]
    let _ : MeasurableSpace Ω := ℱ (t + 1)
    exact StronglyMeasurable.ite (hZ t (measurableSet_singleton true))
      (stronglyMeasurable_const.div (hp_meas.pow 3)).neg
      (stronglyMeasurable_const.div ((stronglyMeasurable_const.sub hp_meas).pow 3))
  · intro t
    have hinv_t := hD.inv_le_of_clipped hclip hh_pos t
    have hp_meas := hD.prob_stronglyMeasurable t
    have heq : (fun ω ↦ clipOgdGradient y (clipOgdSC y c h (fun s ↦ Z s ω))
        (fun s ↦ Z s ω) t) =
        fun ω ↦ if Z t ω then -(y t true ^ 2 / clipOgdSC y c h (fun s ↦ Z s ω) t ^ 3)
          else y t false ^ 2 / (1 - clipOgdSC y c h (fun s ↦ Z s ω) t) ^ 3 :=
      funext fun ω ↦ clipOgdGradient_def y (clipOgdSC y c h (fun s ↦ Z s ω)) (fun s ↦ Z s ω) t
    rw [heq]
    have hce := hD.condExp_ite_treatment
      (a := fun ω ↦ -(y t true ^ 2 / clipOgdSC y c h (fun s ↦ Z s ω) t ^ 3))
      (b := fun ω ↦ y t false ^ 2 / (1 - clipOgdSC y c h (fun s ↦ Z s ω) t) ^ 3)
      (stronglyMeasurable_const.div (hp_meas.pow 3)).neg
      (stronglyMeasurable_const.div ((stronglyMeasurable_const.sub hp_meas).pow 3))
      (Ba := C ^ 2 * h ((t : ℝ) + 1) ^ 3) (Bb := C ^ 2 * h ((t : ℝ) + 1) ^ 3)
      (fun ω ↦ abs_neg_sq_div_cube_le (hD.prob_pos t ω) (hB.sq_le t true) (hinv_t ω).1)
      (fun ω ↦ abs_sq_div_cube_le (hD.one_sub_prob_pos t ω) (hB.sq_le t false) (hinv_t ω).2)
    refine hce.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [neymanObjectiveDeriv_def]
    field_simp [(hD.prob_pos t ω).ne', (hD.one_sub_prob_pos t ω).ne']

end NonContextualClaims

end Papers.arxiv_2502_17427
