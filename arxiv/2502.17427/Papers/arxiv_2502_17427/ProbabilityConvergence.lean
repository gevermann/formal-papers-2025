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

public import Papers.arxiv_2502_17427.NonContextualRegret
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $L_2$ and In-Probability Convergence of $\mathrm{ClipOGD}^{\mathrm{SC}}$ Propensities

This module formalizes Section 3.2 and Appendix A.2 of *Stronger Neyman Regret Guarantees for
Adaptive
Experimental Design* (`arXiv:2502.17427v1`).

## Main declarations

- `Papers.arxiv_2502_17427.optimalPropensity_mem_Icc_bounds`: bounds
  $p^*_T \in [1 / (1 + C/c), 1 - 1 / (1 + C/c)]$ from Assumption 1 (`OutcomeBounds`).
- `Papers.arxiv_2502_17427.lemma1_l2_deviation`: Lemma 1,
  $L_2$-deviation bound $\mathbb{E}[(p_T - p^*_T)^2]$ for $\mathrm{ClipOGD}^{\mathrm{SC}}$.
- `corollary1_l2_convergence`: Corollary 1, $L_2$-convergence $\mathbb{E}[(p_T - p^*_T)^2] \to
  0$ when
  $\liminf_{T \to \infty} \mathbb{E}[\mathrm{RegVar}_T]/T \ge 0$.
- `Papers.arxiv_2502_17427.populationOptimalPropensity`,
  `Papers.arxiv_2502_17427.superpopulation_neymanRegret_nonneg`, and
  `Papers.arxiv_2502_17427.corollary2_superpopulation_convergence`: Corollary 2, automatic
  nonnegativity of expected Neyman regret and convergence in $L_2$ and in probability to the
  population optimal propensity $p^*$ for random i.i.d. superpopulation outcomes.

## Source correspondence

Corresponds to `arxiv_version.tex` (Section 3.2) and
`appendix.tex` (Appendix A.2).

## Formalization notes

In `arxiv_version.tex` (Lemma 1) and
`appendix.tex` (Appendix A.2), the numerator of the logarithmic clipping term is stated with
exponent $h(T)^2$ instead of $h(T)^5$, which is refuted asymptotically in
`Papers.arxiv_2502_17427.WitnessesAndDisproofs`. See `Papers/arxiv_2502_17427/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2502_17427

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section ConvergenceOfPropensities

/-- Under `OutcomeBounds y c C`, the optimal nonadaptive propensity $p^*_T$ lies in
$[1 / (1 + C/c), 1 - 1 / (1 + C/c)]$ for every horizon $T \ge 1$. -/
lemma optimalPropensity_mem_Icc_bounds {y : ℕ → Bool → ℝ} {c C : ℝ}
    (hB : OutcomeBounds y c C) {T : ℕ} (hT : 0 < T) :
    1 / (1 + C / c) ≤ optimalPropensity y T ∧
      optimalPropensity y T ≤ 1 - 1 / (1 + C / c) :=
  (claim1_optimalPropensity_bounds hB hT).2

private lemma neymanRegret_eq_sum_sub_min {y : ℕ → Bool → ℝ} (p : ℕ → ℝ) (T : ℕ) :
    neymanRegret y p T =
      ∑ t ∈ Finset.range T, neymanObjective y t (p t) -
        (T : ℝ) * (Real.sqrt (secondRawMoment y true T) +
          Real.sqrt (secondRawMoment y false T)) ^ 2 := by
  by_cases hT : T = 0
  · subst hT; simp
  set S := ∑ t ∈ Finset.range T, neymanObjective y t (p t)
  set s1 := Real.sqrt (secondRawMoment y true T)
  set s0 := Real.sqrt (secondRawMoment y false T)
  have hub : ∀ x ∈ (fun q : ℝ ↦ ∑ t ∈ Finset.range T,
      (neymanObjective y t (p t) - neymanObjective y t q)) '' Set.Ioo 0 1,
      x ≤ S - (T : ℝ) * (s1 + s0) ^ 2 := by
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    rw [Finset.sum_sub_distrib]
    linarith [sum_neymanObjective_sub_min_sq y T hq]
  have hbdd : BddAbove ((fun q : ℝ ↦ ∑ t ∈ Finset.range T,
      (neymanObjective y t (p t) - neymanObjective y t q)) '' Set.Ioo 0 1) :=
    ⟨S - (T : ℝ) * (s1 + s0) ^ 2, hub⟩
  refine le_antisymm ?_ ?_
  · rw [neymanRegret_def]
    exact csSup_le ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ hub
  · have hs1_sq : s1 ^ 2 = secondRawMoment y true T :=
      Real.sq_sqrt (secondRawMoment_nonneg _ _ _)
    have hs0_sq : s0 ^ 2 = secondRawMoment y false T :=
      Real.sq_sqrt (secondRawMoment_nonneg _ _ _)
    have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
    have hs0_nn : 0 ≤ s0 := Real.sqrt_nonneg _
    have hlim : ∀ M δ : ℝ, 0 ≤ M → 0 < δ →
        ∃ ε ∈ Set.Ioo (0 : ℝ) 1, M / (1 - ε) - M < δ := fun M δ hM hδ ↦ by
      set ε := min (1 / 4 : ℝ) (δ / (4 * (M + 1)))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
      have hε_le : ε ≤ 1 / 4 := min_le_left _ _
      have h1ε_ne : 1 - ε ≠ 0 := by linarith
      refine ⟨ε, ⟨hε_pos, by linarith⟩, ?_⟩
      have h1 : M / (1 - ε) - M = M * ε / (1 - ε) := by field_simp [h1ε_ne]; ring
      have h2 : M * ε / (1 - ε) ≤ 2 * (M * ε) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hM hε_pos.le]
      have h3 : M * ε ≤ (M + 1) * (δ / (4 * (M + 1))) :=
        mul_le_mul (by linarith) (min_le_right _ _) hε_pos.le (by positivity)
      have h4 : (M + 1) * (δ / (4 * (M + 1))) = δ / 4 := by
        field_simp [(by linarith : 0 < M + 1).ne']
      linarith
    by_cases hs1 : s1 = 0
    · by_contra hlt; push Not at hlt
      set δ := S - (T : ℝ) * (s1 + s0) ^ 2 - neymanRegret y p T
      obtain ⟨ε, hε_Ioo, hdiff⟩ := hlim ((T : ℝ) * s0 ^ 2) δ (by positivity) (by linarith)
      have hm1 : secondRawMoment y true T = 0 := by rw [← hs1_sq, hs1]; norm_num
      have hsum_q : ∑ t ∈ Finset.range T, neymanObjective y t ε =
          (T : ℝ) * s0 ^ 2 / (1 - ε) := by
        rw [sum_neymanObjective_eq y T hε_Ioo.1.ne' (sub_ne_zero.mpr hε_Ioo.2.ne'),
          hm1, ← hs0_sq, zero_div, zero_add]
        ring
      have hsup := le_csSup hbdd ⟨ε, hε_Ioo, rfl⟩
      dsimp only at hsup
      rw [← neymanRegret_def, Finset.sum_sub_distrib, hsum_q] at hsup
      have hss : (T : ℝ) * (s1 + s0) ^ 2 = (T : ℝ) * s0 ^ 2 := by simp [hs1]
      linarith
    · by_cases hs0 : s0 = 0
      · by_contra hlt; push Not at hlt
        set δ := S - (T : ℝ) * (s1 + s0) ^ 2 - neymanRegret y p T
        obtain ⟨ε, hε_Ioo, hdiff⟩ := hlim ((T : ℝ) * s1 ^ 2) δ (by positivity) (by linarith)
        have h1ε_Ioo : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hε_Ioo.2], by linarith [hε_Ioo.1]⟩
        have hm0 : secondRawMoment y false T = 0 := by rw [← hs0_sq, hs0]; norm_num
        have hsum_q : ∑ t ∈ Finset.range T, neymanObjective y t (1 - ε) =
            (T : ℝ) * s1 ^ 2 / (1 - ε) := by
          rw [sum_neymanObjective_eq y T h1ε_Ioo.1.ne' (sub_ne_zero.mpr h1ε_Ioo.2.ne'),
            hm0, ← hs1_sq, sub_sub_cancel, zero_div, add_zero]
          ring
        have hsup := le_csSup hbdd ⟨1 - ε, h1ε_Ioo, rfl⟩
        dsimp only at hsup
        rw [← neymanRegret_def, Finset.sum_sub_distrib, hsum_q] at hsup
        have hss : (T : ℝ) * (s1 + s0) ^ 2 = (T : ℝ) * s1 ^ 2 := by simp [hs0]
        linarith
      · have hs1_p : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm hs1)
        have hs0_p : 0 < s0 := lt_of_le_of_ne hs0_nn (Ne.symm hs0)
        have hpos : 0 < s1 + s0 := by linarith
        have hp_eq : optimalPropensity y T = s1 / (s1 + s0) := by
          rw [optimalPropensity_def]; simp [s1, s0, hpos.ne']
        have hpStar_Ioo : optimalPropensity y T ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [hp_eq]
          exact ⟨div_pos hs1_p hpos, (div_lt_one hpos).mpr (by linarith)⟩
        rw [← sum_neymanObjective_optimalPropensity y T hpos, ← Finset.sum_sub_distrib]
        exact neymanRegret_ge_sub_optimalPropensity y p T hpStar_Ioo

private lemma neymanRegret_integrable_and_lower_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) {T : ℕ} (hT : 0 < T) :
    Integrable (fun ω ↦ neymanRegret y (fun t ↦ p t ω) T) P ∧
      -(2 * C) ^ 2 ≤ (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ) := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hinv_t := hD.inv_le_of_clipped hclip hh_pos
  have hney_bdd : ∀ (t : ℕ) (ω : Ω),
      0 ≤ neymanObjective y t (p t ω) ∧
        neymanObjective y t (p t ω) ≤ 2 * C ^ 2 * h ((t : ℝ) + 1) := by
    intro t ω
    have hp0 := hD.prob_pos t ω
    have hp1 := hD.one_sub_prob_pos t ω
    rw [neymanObjective_def]
    refine ⟨by positivity, ?_⟩
    rw [div_eq_mul_inv (y t true ^ 2), div_eq_mul_inv (y t false ^ 2), ← one_div, ← one_div]
    have h1 := mul_le_mul (hB.sq_le t true) (hinv_t t ω).1
      (one_div_nonneg.mpr (le_of_lt hp0)) (sq_nonneg C)
    have h0 := mul_le_mul (hB.sq_le t false) (hinv_t t ω).2
      (one_div_nonneg.mpr (le_of_lt hp1)) (sq_nonneg C)
    linarith
  have hs_le : (Real.sqrt (secondRawMoment y true T) +
      Real.sqrt (secondRawMoment y false T)) ^ 2 ≤ (2 * C) ^ 2 := by
    have hs1 : Real.sqrt (secondRawMoment y true T) ≤ C :=
      (Real.sqrt_le_sqrt (hB.secondRawMoment_le true T)).trans_eq (Real.sqrt_sq hB.C_pos.le)
    have hs0 : Real.sqrt (secondRawMoment y false T) ≤ C :=
      (Real.sqrt_le_sqrt (hB.secondRawMoment_le false T)).trans_eq (Real.sqrt_sq hB.C_pos.le)
    have hnn : 0 ≤ Real.sqrt (secondRawMoment y true T) +
        Real.sqrt (secondRawMoment y false T) := by positivity
    exact pow_le_pow_left₀ hnn (by linarith) 2
  have hconst_le : (T : ℝ) * (Real.sqrt (secondRawMoment y true T) +
      Real.sqrt (secondRawMoment y false T)) ^ 2 ≤ (T : ℝ) * (2 * C) ^ 2 :=
    mul_le_mul_of_nonneg_left hs_le (le_of_lt hT_pos)
  have hmeas : StronglyMeasurable[ℱ T] (fun ω ↦ neymanRegret y (fun t ↦ p t ω) T) := by
    have heq : (fun ω ↦ neymanRegret y (fun t ↦ p t ω) T) =
        fun ω ↦ ∑ t ∈ Finset.range T, neymanObjective y t (p t ω) -
          (T : ℝ) * (Real.sqrt (secondRawMoment y true T) +
            Real.sqrt (secondRawMoment y false T)) ^ 2 := by
      ext ω; exact neymanRegret_eq_sum_sub_min (fun t ↦ p t ω) T
    rw [heq]
    have hsum_meas : ∀ S : Finset ℕ, (∀ t ∈ S, t ≤ T) →
        StronglyMeasurable[ℱ T] (fun ω ↦ ∑ t ∈ S, neymanObjective y t (p t ω)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact stronglyMeasurable_const
      | insert a s ha ih =>
          intro hle
          simp_rw [Finset.sum_insert ha]
          have ha_le : a ≤ T := hle a (Finset.mem_insert_self a s)
          have ha_m : StronglyMeasurable[ℱ T] (fun ω ↦ neymanObjective y a (p a ω)) := by
            simp_rw [neymanObjective_def]
            have hp_m := (hD.prob_stronglyMeasurable a).mono (ℱ.mono ha_le)
            exact (stronglyMeasurable_const.div hp_m).add
              (stronglyMeasurable_const.div (stronglyMeasurable_const.sub hp_m))
          exact ha_m.add (ih fun t ht ↦ hle t (Finset.mem_insert_of_mem ht))
    exact (hsum_meas (Finset.range T) fun t ht ↦
      Nat.le_of_lt (Finset.mem_range.mp ht)).sub stronglyMeasurable_const
  have hint : Integrable (fun ω ↦ neymanRegret y (fun t ↦ p t ω) T) P := by
    refine hD.integrable_of_bounded hmeas
      (B := ∑ t ∈ Finset.range T, (2 * C ^ 2 * h ((t : ℝ) + 1)) +
        (T : ℝ) * (2 * C) ^ 2) fun ω ↦ ?_
    rw [neymanRegret_eq_sum_sub_min (fun t ↦ p t ω) T, abs_le]
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, neymanObjective y t (p t ω) :=
      Finset.sum_nonneg fun t _ ↦ (hney_bdd t ω).1
    have hsum_le : ∑ t ∈ Finset.range T, neymanObjective y t (p t ω) ≤
        ∑ t ∈ Finset.range T, (2 * C ^ 2 * h ((t : ℝ) + 1)) :=
      Finset.sum_le_sum fun t _ ↦ (hney_bdd t ω).2
    have hsum_bdd_nn : 0 ≤ ∑ t ∈ Finset.range T, (2 * C ^ 2 * h ((t : ℝ) + 1)) :=
      Finset.sum_nonneg fun t _ ↦ by
        have := hh_pos t; positivity
    have hconst_nn : 0 ≤ (T : ℝ) * (Real.sqrt (secondRawMoment y true T) +
        Real.sqrt (secondRawMoment y false T)) ^ 2 := by positivity
    constructor <;> linarith
  refine ⟨hint, ?_⟩
  have hpt : ∀ ω, -(T : ℝ) * (2 * C) ^ 2 ≤ neymanRegret y (fun t ↦ p t ω) T := by
    intro ω
    rw [neymanRegret_eq_sum_sub_min (fun t ↦ p t ω) T]
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, neymanObjective y t (p t ω) :=
      Finset.sum_nonneg fun t _ ↦ (hney_bdd t ω).1
    linarith
  have hmono := integral_mono (integrable_const _) hint hpt
  simp only [integral_const, probReal_univ, one_smul] at hmono
  rw [le_div_iff₀ hT_pos]
  linarith

/-- Lemma 1 (`\label{lemma:l2deviation}`, $L_2$-Deviation from Benchmark Design): for
$\mathrm{ClipOGD}^{\mathrm{SC}}$ with clipping schedule $(h, h_{\mathrm{inv}})$ and every horizon
$T \ge 1$,
$$
  \mathbb{E}[(p_T - p^*_T)^2]
  \le -\frac{\mathbb{E}[\mathrm{RegVar}_T]}{c^2 T}
    + \frac{C^4}{2 c^4} \frac{h(T)^5 (\log(T + 1) + 1)}{T}
    + \frac{2 C^2 (1 + C/c)^2 t^* + 2 c^2 (t^*)^2}{c^2 T},
$$
where $t^* = h_{\mathrm{inv}}(1 + C/c)$ and $p^*_T = \mathrm{optimalPropensity}(y, T)$. -/
theorem lemma1_l2_deviation {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) Z)
    {T : ℕ} (hT : 0 < T) :
    let p : ℕ → Ω → ℝ := fun s ω ↦ clipOgdSC y c h (fun r ↦ Z r ω) s
    let tStar : ℝ := hInv (1 + C / c)
    ∫ ω, (p T ω - optimalPropensity y T) ^ 2 ∂P ≤
      -(∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (c ^ 2 * (T : ℝ)) +
        (C ^ 4 / (2 * c ^ 4)) *
          (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) +
        (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
          (c ^ 2 * (T : ℝ)) := by
  intro p tStar
  have hc : 0 < c := hB.c_pos
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hc2T_pos : 0 < c ^ 2 * (T : ℝ) := by positivity
  have ⟨hpStar_lo, hpStar_hi⟩ := optimalPropensity_mem_Icc_bounds hB hT
  have hc6 := claim6_cumulative_regret_bound hB hS hZ hD hpStar_lo hpStar_hi hT
  dsimp only at hc6
  have hclip : IsClippedDesign h p :=
    clipOgdSC_isClipped y c (fun s ↦ le_of_lt (hS.h_gt_two _
      (by linarith [Nat.cast_nonneg (α := ℝ) s]))) Z
  have hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1) := by
    intro s
    have := hS.h_gt_two ((s : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    linarith
  have hpos_s : 0 < Real.sqrt (secondRawMoment y true T) +
      Real.sqrt (secondRawMoment y false T) := by
    have hs1 : c ≤ Real.sqrt (secondRawMoment y true T) :=
      (Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hB.avg_sq_ge T true hT)
    linarith [Real.sqrt_nonneg (secondRawMoment y false T)]
  have hreg_eq : ∀ ω : Ω,
      neymanRegret y (fun t ↦ p t ω) T =
        ∑ t ∈ Finset.range T,
          (neymanObjective y t (p t ω) - neymanObjective y t (optimalPropensity y T)) := by
    intro ω
    rw [neymanRegret_eq_sum_sub_min (fun t ↦ p t ω) T,
      ← sum_neymanObjective_optimalPropensity y T hpos_s, Finset.sum_sub_distrib]
  have hp_meas : ∀ s : ℕ, StronglyMeasurable[ℱ s] (p s) := fun s ↦ hD.prob_stronglyMeasurable s
  have hint_t : ∀ t : ℕ, Integrable
      (fun ω ↦ neymanObjective y t (p t ω) - neymanObjective y t (optimalPropensity y T)) P := by
    intro t
    have hinv_t := hD.inv_le_of_clipped hclip hh_pos t
    have hney_m : StronglyMeasurable[ℱ t] (fun ω ↦ neymanObjective y t (p t ω)) := by
      simp_rw [neymanObjective_def]
      exact (stronglyMeasurable_const.div (hp_meas t)).add
        (stronglyMeasurable_const.div (stronglyMeasurable_const.sub (hp_meas t)))
    have hney_int : Integrable (fun ω ↦ neymanObjective y t (p t ω)) P :=
      hD.integrable_of_bounded hney_m
        (B := C ^ 2 * h ((t : ℝ) + 1) + C ^ 2 * h ((t : ℝ) + 1)) fun ω ↦ by
          rw [neymanObjective_def]
          have hp0 := hD.prob_pos t ω
          have hp1 := hD.one_sub_prob_pos t ω
          rw [abs_of_nonneg (by positivity), div_eq_mul_inv (y t true ^ 2),
            div_eq_mul_inv (y t false ^ 2), ← one_div, ← one_div]
          exact add_le_add
            (mul_le_mul (hB.sq_le t true) (hinv_t ω).1
              (one_div_nonneg.mpr (le_of_lt hp0)) (sq_nonneg C))
            (mul_le_mul (hB.sq_le t false) (hinv_t ω).2
              (one_div_nonneg.mpr (le_of_lt hp1)) (sq_nonneg C))
    exact hney_int.sub (integrable_const _)
  have hsum_swap : ∫ ω, ∑ t ∈ Finset.range T,
      (neymanObjective y t (p t ω) - neymanObjective y t (optimalPropensity y T)) ∂P =
      ∑ t ∈ Finset.range T,
        ∫ ω, (neymanObjective y t (p t ω) - neymanObjective y t (optimalPropensity y T)) ∂P := by
    induction Finset.range T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hsum_int : Integrable (∑ x ∈ s, fun ω ↦ neymanObjective y x (p x ω) -
            neymanObjective y x (optimalPropensity y T)) P := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | insert b u hb ih2 =>
              rw [Finset.sum_insert hb]
              exact (hint_t b).add ih2
        have hfun_eq : (fun ω ↦ ∑ x ∈ s, (neymanObjective y x (p x ω) -
            neymanObjective y x (optimalPropensity y T))) =
            ∑ x ∈ s, fun ω ↦ neymanObjective y x (p x ω) -
              neymanObjective y x (optimalPropensity y T) := by
          ext ω; simp
        rw [integral_add (hint_t a) (hfun_eq ▸ hsum_int), ih]
  rw [← mul_le_mul_iff_of_pos_left hc2T_pos]
  have hrhs_eq : c ^ 2 * (T : ℝ) *
      (-(∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (c ^ 2 * (T : ℝ)) +
        (C ^ 4 / (2 * c ^ 4)) *
          (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) +
        (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
          (c ^ 2 * (T : ℝ))) =
      -(∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) +
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
        2 * C ^ 2 * (1 + C / c) ^ 2 * tStar +
        2 * c ^ 2 * tStar ^ 2 := by
    field_simp [ne_of_gt hc, ne_of_gt hT_pos]
    ring
  rw [hrhs_eq]
  simp_rw [hreg_eq]
  rw [hsum_swap]
  rw [neg_mul] at hc6
  dsimp only [p, tStar] at hc6 ⊢
  linarith

/-- Corollary 1 (`\label{thm:convergenceinl2}`, $L_2$-Convergence to Benchmark Design):
if $\mathrm{ClipOGD}^{\mathrm{SC}}$ has asymptotically nonnegative normalized Neyman regret
$\liminf_{T \to \infty} \frac{\mathbb{E}[\mathrm{RegVar}_T]}{T} \ge 0$ and the clipping function
satisfies $h(T)^5 (\log(T + 1) + 1) / T \to 0$, then
$$
  \lim_{T \to \infty} \mathbb{E}\bigl[(p_T - p^*_T)^2\bigr] = 0.
$$ -/
theorem corollary1_l2_convergence {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) Z)
    (hreg_liminf : 0 ≤ Filter.liminf
      (fun T : ℕ ↦ (∫ ω, neymanRegret y (fun t ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) T ∂P) /
        (T : ℝ)) Filter.atTop)
    (hh_rate : Filter.Tendsto
      (fun T : ℕ ↦ h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun T : ℕ ↦ ∫ ω,
        (clipOgdSC y c h (fun s ↦ Z s ω) T - optimalPropensity y T) ^ 2 ∂P)
      Filter.atTop (nhds 0) := by
  let p : ℕ → Ω → ℝ := fun s ω ↦ clipOgdSC y c h (fun r ↦ Z r ω) s
  let tStar : ℝ := hInv (1 + C / c)
  have hc : 0 < c := hB.c_pos
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hclip : IsClippedDesign h p :=
    clipOgdSC_isClipped y c (fun s ↦ le_of_lt (hS.h_gt_two _
      (by linarith [Nat.cast_nonneg (α := ℝ) s]))) Z
  have hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1) := by
    intro s
    have := hS.h_gt_two ((s : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    linarith
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun T : ℕ ↦ (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ)) :=
    ⟨-(2 * C) ^ 2, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr
      ⟨1, fun T hT ↦ (neymanRegret_integrable_and_lower_bound hB hD hclip hh_pos hT).2⟩)⟩
  let rem : ℕ → ℝ := fun T ↦
    (C ^ 4 / (2 * c ^ 4)) *
      (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) +
    (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
      (c ^ 2 * (T : ℝ))
  have hrem_tendsto : Filter.Tendsto rem Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun T : ℕ ↦ (C ^ 4 / (2 * c ^ 4)) *
          (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hh_rate.const_mul (C ^ 4 / (2 * c ^ 4))
    have h2 : Filter.Tendsto
        (fun T : ℕ ↦ (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
          (c ^ 2 * (T : ℝ)))
        Filter.atTop (nhds 0) := by
      have hdiv : Filter.Tendsto
          (fun T : ℕ ↦ ((2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) / c ^ 2) /
            (T : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine hdiv.congr fun T ↦ ?_
      ring
    simpa [rem] using h1.add h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdelta_neg : -(c ^ 2 * (ε / 2)) <
      Filter.liminf (fun T : ℕ ↦ (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ))
        Filter.atTop := by
    have : 0 < c ^ 2 * (ε / 2) := by positivity
    linarith
  have hev_reg : ∀ᶠ T in Filter.atTop,
      -(c ^ 2 * (ε / 2)) < (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ) :=
    Filter.eventually_lt_of_lt_liminf hdelta_neg hbdd
  have hev_rem : ∀ᶠ T in Filter.atTop, rem T < ε / 2 := by
    have := (Metric.tendsto_atTop.mp hrem_tendsto) (ε / 2) (by linarith)
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := this
    refine ⟨N, fun T hT ↦ ?_⟩
    have hd := hN T hT
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_abs_lt hd
  have hev_all := hev_reg.and (hev_rem.and (Filter.eventually_ge_atTop 1))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun T hT ↦ ?_⟩
  obtain ⟨hregT, hremT, hT1⟩ := hN T hT
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hl1 := lemma1_l2_deviation hB hS hZ hD hT1
  dsimp only at hl1
  have hnn : 0 ≤ ∫ ω, (p T ω - optimalPropensity y T) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hreg_div : -(∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (c ^ 2 * (T : ℝ)) < ε / 2 := by
    have h1 : -((∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ)) < c ^ 2 * (ε / 2) := by
      linarith
    have h2 : -((∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ)) / c ^ 2 < ε / 2 := by
      rw [div_lt_iff₀ hc2_pos]
      linarith
    have heq : -(∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (c ^ 2 * (T : ℝ)) =
        -((∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ)) / c ^ 2 := by
      field_simp [ne_of_gt hc, ne_of_gt hT_pos]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  dsimp only [rem] at hremT
  linarith

/-- $\sigma$-algebra generated by the entire sequence of random potential outcomes
`y : ℕ → Ω → Bool → ℝ`. -/
@[expose, instance_reducible]
def outcomeSigmaAlgebra {Ω : Type*} (y : ℕ → Ω → Bool → ℝ) : MeasurableSpace Ω :=
  ⨆ (t : ℕ) (b : Bool), MeasurableSpace.comap (fun ω ↦ y t ω b) inferInstance

lemma outcomeSigmaAlgebra_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {y : ℕ → Ω → Bool → ℝ}
    (hy_meas : ∀ (t : ℕ) (b : Bool), Measurable[ℱ (t + 1)] (fun ω ↦ y t ω b)) :
    outcomeSigmaAlgebra y ≤ m0 := by
  refine iSup_le fun t ↦ iSup_le fun b ↦ ?_
  exact Measurable.comap_le ((hy_meas t b).mono (ℱ.le (t + 1)) le_rfl)

lemma outcome_measurable_outcomeSigmaAlgebra {Ω : Type*} (y : ℕ → Ω → Bool → ℝ)
    (t : ℕ) (b : Bool) :
    Measurable[outcomeSigmaAlgebra y] (fun ω ↦ y t ω b) :=
  measurable_iff_comap_le.mpr (le_iSup₂ (f := fun s c ↦
    MeasurableSpace.comap (fun ω ↦ y s ω c) inferInstance) t b)

/-- Filtration `ℱ` augmented upfront by `outcomeSigmaAlgebra y` (representing the adaptive coin
flips conditioned on the realized superpopulation outcomes). -/
@[expose]
def withOutcomesFiltration {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (y : ℕ → Ω → Bool → ℝ)
    (hy_meas : ∀ (t : ℕ) (b : Bool), Measurable[ℱ (t + 1)] (fun ω ↦ y t ω b)) :
    Filtration ℕ m0 where
  seq t := ℱ t ⊔ outcomeSigmaAlgebra y
  mono' _ _ hab := sup_le_sup (ℱ.mono hab) le_rfl
  le' t := sup_le (ℱ.le t) (outcomeSigmaAlgebra_le hy_meas)

@[simp]
lemma withOutcomesFiltration_apply {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (y : ℕ → Ω → Bool → ℝ)
    (hy_meas : ∀ (t : ℕ) (b : Bool), Measurable[ℱ (t + 1)] (fun ω ↦ y t ω b)) (t : ℕ) :
    withOutcomesFiltration ℱ y hy_meas t = ℱ t ⊔ outcomeSigmaAlgebra y :=
  rfl

/-- Population optimal propensity
$$
  p^* = \frac{\sqrt{\mathbb{E}[y_0(\mathrm{true})^2]}}
    {\sqrt{\mathbb{E}[y_0(\mathrm{true})^2]} + \sqrt{\mathbb{E}[y_0(\mathrm{false})^2]}}
$$
for a superpopulation outcome pair $y_0 : \Omega \to \mathrm{Bool} \to \mathbb{R}$. -/
noncomputable def populationOptimalPropensity {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) (y₀ : Ω → Bool → ℝ) : ℝ :=
  let s1 := Real.sqrt (∫ ω, y₀ ω true ^ 2 ∂P)
  let s0 := Real.sqrt (∫ ω, y₀ ω false ^ 2 ∂P)
  if s1 + s0 = 0 then 1 / 2 else s1 / (s1 + s0)

lemma populationOptimalPropensity_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) (y₀ : Ω → Bool → ℝ) :
    populationOptimalPropensity P y₀ =
      let s1 := Real.sqrt (∫ ω, y₀ ω true ^ 2 ∂P)
      let s0 := Real.sqrt (∫ ω, y₀ ω false ^ 2 ∂P)
      if s1 + s0 = 0 then 1 / 2 else s1 / (s1 + s0) := by
  rfl

lemma populationOptimalPropensity_mem_Icc_bounds {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {y₀ : Ω → Bool → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hy_bdd : ∀ ω b, |y₀ ω b| ≤ C)
    (hy_int : ∀ b, Integrable (fun ω ↦ y₀ ω b ^ 2) P)
    (hy_pop : ∀ b : Bool, c ^ 2 ≤ ∫ ω, y₀ ω b ^ 2 ∂P) :
    1 / (1 + C / c) ≤ populationOptimalPropensity P y₀ ∧
      populationOptimalPropensity P y₀ ≤ 1 - 1 / (1 + C / c) := by
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hm_le : ∀ b : Bool, ∫ ω, y₀ ω b ^ 2 ∂P ≤ C ^ 2 := fun b ↦ by
    have hpt : ∀ ω, y₀ ω b ^ 2 ≤ C ^ 2 := fun ω ↦ by
      have h1 : |y₀ ω b| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy_bdd ω b) 2
      simpa [sq_abs] using h1
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hy_int b) (integrable_const (C ^ 2)) hpt
  set s1 := Real.sqrt (∫ ω, y₀ ω true ^ 2 ∂P)
  set s0 := Real.sqrt (∫ ω, y₀ ω false ^ 2 ∂P)
  have hs1_ge : c ≤ s1 := (Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hy_pop true)
  have hs0_ge : c ≤ s0 := (Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hy_pop false)
  have hs1_le : s1 ≤ C := (Real.sqrt_le_sqrt (hm_le true)).trans_eq (Real.sqrt_sq hC.le)
  have hs0_le : s0 ≤ C := (Real.sqrt_le_sqrt (hm_le false)).trans_eq (Real.sqrt_sq hC.le)
  have hs_pos : 0 < s1 + s0 := by linarith
  have hp_eq : populationOptimalPropensity P y₀ = s1 / (s1 + s0) := by
    rw [populationOptimalPropensity_def]; simp [s1, s0, hs_pos.ne']
  have hA_eq : 1 / (1 + C / c) = c / (c + C) := by
    have : 1 + C / c = (c + C) / c := by field_simp [hc.ne']
    rw [this, one_div_div]
  have h1A_eq : 1 - c / (c + C) = C / (c + C) := by
    field_simp [(by linarith : 0 < c + C).ne']; ring
  rw [hp_eq, hA_eq]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) hs_pos]; nlinarith
  · rw [h1A_eq, div_le_div_iff₀ hs_pos (by linarith)]; nlinarith

private lemma neymanRegret_eq_sum_sub_min_general (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (T : ℕ) :
    neymanRegret y p T =
      (∑ t ∈ Finset.range T, neymanObjective y t (p t)) -
        (T : ℝ) * (Real.sqrt (secondRawMoment y true T) +
          Real.sqrt (secondRawMoment y false T)) ^ 2 := by
  set s1 := Real.sqrt (secondRawMoment y true T)
  set s0 := Real.sqrt (secondRawMoment y false T)
  have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs0_nn : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs1_sq : s1 ^ 2 = secondRawMoment y true T :=
    Real.sq_sqrt (secondRawMoment_nonneg y true T)
  have hs0_sq : s0 ^ 2 = secondRawMoment y false T :=
    Real.sq_sqrt (secondRawMoment_nonneg y false T)
  refine le_antisymm ?_ ?_
  · rw [neymanRegret_def]
    refine csSup_le ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    rw [Finset.sum_sub_distrib]
    linarith [sum_neymanObjective_sub_min_sq y T hq]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle_q : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        ∑ t ∈ Finset.range T, neymanObjective y t (p t) -
          ∑ t ∈ Finset.range T, neymanObjective y t q ≤ neymanRegret y p T := fun q hq ↦ by
      rw [neymanRegret_def]
      refine le_csSup ?_ ⟨q, hq, ?_⟩
      · refine ⟨∑ t ∈ Finset.range T, neymanObjective y t (p t) -
            (T : ℝ) * (s1 + s0) ^ 2, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        dsimp only
        rw [Finset.sum_sub_distrib]
        linarith [sum_neymanObjective_sub_min_sq y T hr]
      · dsimp only; rw [Finset.sum_sub_distrib]
    by_cases hs1 : s1 = 0
    · by_cases hs0 : s0 = 0
      · have hq := hle_q (1 / 2) ⟨by norm_num, by norm_num⟩
        rw [sum_neymanObjective_eq y T (by norm_num) (by norm_num),
          ← hs1_sq, ← hs0_sq, hs1, hs0] at hq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
          mul_zero, sub_zero] at hq
        rw [hs1, hs0]; norm_num; linarith
      · have hs0_pos : 0 < s0 := lt_of_le_of_ne hs0_nn (Ne.symm hs0)
        set M : ℝ := (T : ℝ) * s0 ^ 2 + 1
        have hM_pos : 0 < M := by positivity
        set q : ℝ := min (1 / 2 : ℝ) (ε / (2 * M))
        have hq_pos : 0 < q := lt_min (by norm_num) (div_pos hε (by positivity))
        have hq_half : q ≤ 1 / 2 := min_le_left _ _
        have hq_Ioo : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq_pos, by linarith⟩
        have hq := hle_q q hq_Ioo
        rw [sum_neymanObjective_eq y T hq_pos.ne' (by linarith), ← hs1_sq, ← hs0_sq, hs1] at hq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          zero_add] at hq
        have hdiff : (T : ℝ) * (s0 ^ 2 / (1 - q)) - (T : ℝ) * s0 ^ 2 ≤ ε := by
          have h1 : (T : ℝ) * (s0 ^ 2 / (1 - q)) - (T : ℝ) * s0 ^ 2 =
              ((T : ℝ) * s0 ^ 2) * (q / (1 - q)) := by
            field_simp [(by linarith : (1 : ℝ) - q ≠ 0)]; ring
          have h2 : q / (1 - q) ≤ 2 * q := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have h3 : ((T : ℝ) * s0 ^ 2) * (2 * q) ≤ M * (2 * (ε / (2 * M))) :=
            mul_le_mul (by dsimp only [M]; linarith)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
              (by positivity) hM_pos.le
          have h4 : M * (2 * (ε / (2 * M))) = ε := by field_simp [hM_pos.ne']
          calc (T : ℝ) * (s0 ^ 2 / (1 - q)) - (T : ℝ) * s0 ^ 2
            _ = ((T : ℝ) * s0 ^ 2) * (q / (1 - q)) := h1
            _ ≤ ((T : ℝ) * s0 ^ 2) * (2 * q) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ ε := by linarith
        rw [hs1, zero_add]; linarith
    · by_cases hs0 : s0 = 0
      · have hs1_pos : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm hs1)
        set M : ℝ := (T : ℝ) * s1 ^ 2 + 1
        have hM_pos : 0 < M := by positivity
        set δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * M))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
        have hq_Ioo : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hq := hle_q (1 - δ) hq_Ioo
        rw [sum_neymanObjective_eq y T (by linarith) (by linarith), ← hs1_sq, ← hs0_sq, hs0] at hq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          add_zero] at hq
        have hdiff : (T : ℝ) * (s1 ^ 2 / (1 - δ)) - (T : ℝ) * s1 ^ 2 ≤ ε := by
          have h1 : (T : ℝ) * (s1 ^ 2 / (1 - δ)) - (T : ℝ) * s1 ^ 2 =
              ((T : ℝ) * s1 ^ 2) * (δ / (1 - δ)) := by
            field_simp [(by linarith : (1 : ℝ) - δ ≠ 0)]; ring
          have h2 : δ / (1 - δ) ≤ 2 * δ := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have h3 : ((T : ℝ) * s1 ^ 2) * (2 * δ) ≤ M * (2 * (ε / (2 * M))) :=
            mul_le_mul (by dsimp only [M]; linarith)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
              (by positivity) hM_pos.le
          have h4 : M * (2 * (ε / (2 * M))) = ε := by field_simp [hM_pos.ne']
          calc (T : ℝ) * (s1 ^ 2 / (1 - δ)) - (T : ℝ) * s1 ^ 2
            _ = ((T : ℝ) * s1 ^ 2) * (δ / (1 - δ)) := h1
            _ ≤ ((T : ℝ) * s1 ^ 2) * (2 * δ) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ ε := by linarith
        rw [hs0, add_zero]; linarith
      · have hs1_pos : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm hs1)
        have hs0_pos : 0 < s0 := lt_of_le_of_ne hs0_nn (Ne.symm hs0)
        have hq := hle_q (optimalPropensity y T) (by
          rw [optimalPropensity_def]
          have hne : s1 + s0 ≠ 0 := by linarith
          simp only [s1, s0, hne, ↓reduceIte]
          exact ⟨div_pos hs1_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩)
        rw [sum_neymanObjective_optimalPropensity y T (by linarith)] at hq
        linarith

private lemma superpopulation_round_expectation_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → Bool → ℝ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hy_bdd : ∀ (t : ℕ) (ω : Ω) (b : Bool), |y t ω b| ≤ C)
    (hy_pop : ∀ b : Bool, c ^ 2 ≤ ∫ ω, y 0 ω b ^ 2 ∂P)
    (hy_meas : ∀ (t : ℕ) (b : Bool), Measurable[ℱ (t + 1)] (fun ω ↦ y t ω b))
    (hy_indep : ∀ t : ℕ,
      Indep (MeasurableSpace.comap (fun ω ↦ (y t ω false, y t ω true)) inferInstance) (ℱ t) P)
    (hy_ident : ∀ t : ℕ,
      IdentDistrib (fun ω ↦ (y t ω false, y t ω true)) (fun ω ↦ (y 0 ω false, y 0 ω true)) P P)
    {p : ℕ → Ω → ℝ} (hp_meas : ∀ t : ℕ, StronglyMeasurable[ℱ t] (p t))
    (hp_mem : ∀ (t : ℕ) (ω : Ω), p t ω ∈ Set.Ioo (0 : ℝ) 1)
    (hp_inv_int : ∀ t : ℕ,
      Integrable (fun ω ↦ 1 / p t ω) P ∧ Integrable (fun ω ↦ 1 / (1 - p t ω)) P)
    (t : ℕ) :
    let pStar : ℝ := populationOptimalPropensity P (y 0)
    (1 / (1 + C / c) ≤ pStar ∧ pStar ≤ 1 - 1 / (1 + C / c)) ∧
    0 ≤ ∫ ω, (neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
      neymanObjective (fun s b ↦ y s ω b) t pStar) ∂P := by
  intro pStar
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hy_sq_le : ∀ (s : ℕ) (ω : Ω) (b : Bool), y s ω b ^ 2 ≤ C ^ 2 := fun s ω b ↦ by
    have h1 : |y s ω b| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy_bdd s ω b) 2
    simpa [sq_abs] using h1
  have hy_m0 : ∀ (s : ℕ) (b : Bool), Measurable (fun ω ↦ y s ω b) := fun s b ↦
    (hy_meas s b).mono (ℱ.le (s + 1)) le_rfl
  have hy_sq_int : ∀ (s : ℕ) (b : Bool), Integrable (fun ω ↦ y s ω b ^ 2) P := fun s b ↦
    Integrable.of_bound ((hy_m0 s b).pow_const 2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le s ω b)
  obtain ⟨hpStar_lo, hpStar_hi⟩ := populationOptimalPropensity_mem_Icc_bounds P hc hcC
    (hy_bdd 0) (hy_sq_int 0) hy_pop
  refine ⟨⟨hpStar_lo, hpStar_hi⟩, ?_⟩
  have hA_pos : 0 < 1 + C / c := by
    have : 1 ≤ C / c := (one_le_div hc).mpr hcC
    linarith
  have hpStar_Ioo : pStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (one_div_pos.mpr hA_pos) hpStar_lo,
      lt_of_le_of_lt hpStar_hi (sub_lt_self 1 (one_div_pos.mpr hA_pos))⟩
  have hm_pair : Measurable[MeasurableSpace.comap (fun ω ↦ (y t ω false, y t ω true)) inferInstance]
      (fun ω ↦ (y t ω false, y t ω true)) :=
    measurable_iff_comap_le.mpr le_rfl
  have hm_b : ∀ b : Bool,
      Measurable[MeasurableSpace.comap (fun ω ↦ (y t ω false, y t ω true)) inferInstance]
        (fun ω ↦ y t ω b ^ 2) := fun b ↦ by
    cases b
    · exact (measurable_fst.pow_const 2).comp hm_pair
    · exact (measurable_snd.pow_const 2).comp hm_pair
  have hind_1 : (fun ω ↦ y t ω true ^ 2) ⟂ᵢ[P] (fun ω ↦ 1 / p t ω) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le (hy_indep t) ?_ ?_
    · exact measurable_iff_comap_le.mp (hm_b true)
    · exact measurable_iff_comap_le.mp ((measurable_const.div (hp_meas t).measurable))
  have hind_0 : (fun ω ↦ y t ω false ^ 2) ⟂ᵢ[P] (fun ω ↦ 1 / (1 - p t ω)) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le (hy_indep t) ?_ ?_
    · exact measurable_iff_comap_le.mp (hm_b false)
    · exact measurable_iff_comap_le.mp
        (measurable_const.div (measurable_const.sub (hp_meas t).measurable))
  have hident_eq : ∀ b : Bool, ∫ ω, y t ω b ^ 2 ∂P = ∫ ω, y 0 ω b ^ 2 ∂P := fun b ↦ by
    cases b
    · exact ((hy_ident t).comp (measurable_fst.pow_const 2)).integral_eq
    · exact ((hy_ident t).comp (measurable_snd.pow_const 2)).integral_eq
  have hp_m0 : Measurable (p t) := (hp_meas t).measurable.mono (ℱ.le t) le_rfl
  have h1p_int : Integrable (fun ω ↦ 1 / p t ω) P := (hp_inv_int t).1
  have h1q_int : Integrable (fun ω ↦ 1 / (1 - p t ω)) P := (hp_inv_int t).2
  have hprod1_int : Integrable (fun ω ↦ y t ω true ^ 2 / p t ω) P := by
    have hmul : (fun ω ↦ y t ω true ^ 2 / p t ω) =
        fun ω ↦ y t ω true ^ 2 * (1 / p t ω) := by ext ω; ring
    rw [hmul]
    exact h1p_int.bdd_mul ((hy_m0 t true).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le t ω true)
  have hprod0_int : Integrable (fun ω ↦ y t ω false ^ 2 / (1 - p t ω)) P := by
    have hmul : (fun ω ↦ y t ω false ^ 2 / (1 - p t ω)) =
        fun ω ↦ y t ω false ^ 2 * (1 / (1 - p t ω)) := by ext ω; ring
    rw [hmul]
    exact h1q_int.bdd_mul ((hy_m0 t false).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le t ω false)
  have heq1 : ∫ ω, y t ω true ^ 2 / p t ω ∂P =
      (∫ ω, y 0 ω true ^ 2 ∂P) * ∫ ω, 1 / p t ω ∂P := by
    have hmul : (fun ω ↦ y t ω true ^ 2 / p t ω) =
        fun ω ↦ y t ω true ^ 2 * (1 / p t ω) := by ext ω; ring
    rw [hmul, ← Pi.mul_def, hind_1.integral_mul_eq_mul_integral
      ((hy_m0 t true).pow_const 2).aestronglyMeasurable
      (measurable_const.div hp_m0).aestronglyMeasurable, hident_eq true]
  have heq0 : ∫ ω, y t ω false ^ 2 / (1 - p t ω) ∂P =
      (∫ ω, y 0 ω false ^ 2 ∂P) * ∫ ω, 1 / (1 - p t ω) ∂P := by
    have hmul : (fun ω ↦ y t ω false ^ 2 / (1 - p t ω)) =
        fun ω ↦ y t ω false ^ 2 * (1 / (1 - p t ω)) := by ext ω; ring
    rw [hmul, ← Pi.mul_def, hind_0.integral_mul_eq_mul_integral
      ((hy_m0 t false).pow_const 2).aestronglyMeasurable
      (measurable_const.div (measurable_const.sub hp_m0)).aestronglyMeasurable, hident_eq false]
  have hstar1_int : Integrable (fun ω ↦ y t ω true ^ 2 / pStar) P :=
    (hy_sq_int t true).div_const pStar
  have hstar0_int : Integrable (fun ω ↦ y t ω false ^ 2 / (1 - pStar)) P :=
    (hy_sq_int t false).div_const (1 - pStar)
  have hstar1_eq : ∫ ω, y t ω true ^ 2 / pStar ∂P = (∫ ω, y 0 ω true ^ 2 ∂P) / pStar := by
    rw [integral_div, hident_eq true]
  have hstar0_eq : ∫ ω, y t ω false ^ 2 / (1 - pStar) ∂P =
      (∫ ω, y 0 ω false ^ 2 ∂P) / (1 - pStar) := by
    rw [integral_div, hident_eq false]
  have hprod_int : Integrable
      (fun ω ↦ y t ω true ^ 2 / p t ω + y t ω false ^ 2 / (1 - p t ω)) P :=
    hprod1_int.add hprod0_int
  have hstar_int : Integrable
      (fun ω ↦ y t ω true ^ 2 / pStar + y t ω false ^ 2 / (1 - pStar)) P :=
    hstar1_int.add hstar0_int
  have hobj_eq : ∫ ω, (neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
      neymanObjective (fun s b ↦ y s ω b) t pStar) ∂P =
      ∫ ω, ((∫ x, y 0 x true ^ 2 ∂P) / p t ω + (∫ x, y 0 x false ^ 2 ∂P) / (1 - p t ω) -
        ((∫ x, y 0 x true ^ 2 ∂P) / pStar + (∫ x, y 0 x false ^ 2 ∂P) / (1 - pStar))) ∂P := by
    simp_rw [neymanObjective_def]
    rw [integral_sub hprod_int hstar_int,
      integral_add hprod1_int hprod0_int, integral_add hstar1_int hstar0_int,
      heq1, heq0, hstar1_eq, hstar0_eq]
    have h1 : (fun ω ↦ (∫ x, y 0 x true ^ 2 ∂P) / p t ω) =
        fun ω ↦ (∫ x, y 0 x true ^ 2 ∂P) * (1 / p t ω) := by ext ω; ring
    have h0 : (fun ω ↦ (∫ x, y 0 x false ^ 2 ∂P) / (1 - p t ω)) =
        fun ω ↦ (∫ x, y 0 x false ^ 2 ∂P) * (1 / (1 - p t ω)) := by ext ω; ring
    have h_lhs1 : Integrable (fun ω ↦ (∫ x, y 0 x true ^ 2 ∂P) / p t ω) P := by
      rw [h1]; exact h1p_int.const_mul _
    have h_lhs0 : Integrable (fun ω ↦ (∫ x, y 0 x false ^ 2 ∂P) / (1 - p t ω)) P := by
      rw [h0]; exact h1q_int.const_mul _
    have hint1 : ∫ ω, (∫ x, y 0 x true ^ 2 ∂P) / p t ω ∂P =
        (∫ x, y 0 x true ^ 2 ∂P) * ∫ ω, 1 / p t ω ∂P := by
      rw [h1, integral_const_mul]
    have hint0 : ∫ ω, (∫ x, y 0 x false ^ 2 ∂P) / (1 - p t ω) ∂P =
        (∫ x, y 0 x false ^ 2 ∂P) * ∫ ω, 1 / (1 - p t ω) ∂P := by
      rw [h0, integral_const_mul]
    have h_lhs_sum : Integrable (fun ω ↦ (∫ x, y 0 x true ^ 2 ∂P) / p t ω +
        (∫ x, y 0 x false ^ 2 ∂P) / (1 - p t ω)) P :=
      h_lhs1.add h_lhs0
    rw [integral_sub h_lhs_sum (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_add h_lhs1 h_lhs0, hint1, hint0]
  rw [hobj_eq]
  refine integral_nonneg fun ω ↦ ?_
  change 0 ≤ _
  set μ1 := ∫ x, y 0 x true ^ 2 ∂P
  set μ0 := ∫ x, y 0 x false ^ 2 ∂P
  set s1 := Real.sqrt μ1
  set s0 := Real.sqrt μ0
  have hμ1_nn : 0 ≤ μ1 := by linarith [sq_nonneg c, hy_pop true]
  have hμ0_nn : 0 ≤ μ0 := by linarith [sq_nonneg c, hy_pop false]
  have hs_pos : 0 < s1 + s0 := by
    have hs1 : c ≤ s1 := (Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hy_pop true)
    have hs0 : c ≤ s0 := (Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hy_pop false)
    linarith
  have hpStar_eq : pStar = s1 / (s1 + s0) := by
    dsimp only [pStar]
    rw [populationOptimalPropensity_def]
    change (if s1 + s0 = 0 then 1 / 2 else s1 / (s1 + s0)) = s1 / (s1 + s0)
    split_ifs with h
    · exact absurd h hs_pos.ne'
    · rfl
  have h1pStar : 1 - pStar = s0 / (s1 + s0) := by
    rw [hpStar_eq]; field_simp [hs_pos.ne']; ring
  have hs1_sq : s1 ^ 2 = μ1 := Real.sq_sqrt hμ1_nn
  have hs0_sq : s0 ^ 2 = μ0 := Real.sq_sqrt hμ0_nn
  have hopt_val : μ1 / pStar + μ0 / (1 - pStar) = (s1 + s0) ^ 2 := by
    rw [← hs1_sq, ← hs0_sq, h1pStar, hpStar_eq]
    have hs1_pos : 0 < s1 :=
      lt_of_lt_of_le hc ((Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hy_pop true))
    have hs0_pos : 0 < s0 :=
      lt_of_lt_of_le hc ((Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hy_pop false))
    field_simp [hs_pos.ne', hs1_pos.ne', hs0_pos.ne']
  have hp0 : 0 < p t ω := (hp_mem t ω).1
  have hp1 : 0 < 1 - p t ω := sub_pos.mpr (hp_mem t ω).2
  have hdiff : μ1 / p t ω + μ0 / (1 - p t ω) - (s1 + s0) ^ 2 =
      (s1 * (1 - p t ω) - s0 * p t ω) ^ 2 / (p t ω * (1 - p t ω)) := by
    rw [← hs1_sq, ← hs0_sq]
    field_simp [hp0.ne', hp1.ne']; ring
  have hnn : 0 ≤ (s1 * (1 - p t ω) - s0 * p t ω) ^ 2 / (p t ω * (1 - p t ω)) := by positivity
  linarith

/-- In the i.i.d. superpopulation setting where $(y_t(\mathrm{false}), y_t(\mathrm{true}))$ are
identically distributed across $t$ and independent of $\mathcal{F}_t$, any adaptive design
$(p_t)$ with integrable $1/p_t, 1/(1 - p_t)$ has nonnegative expected Neyman regret
$\mathbb{E}[\mathrm{RegVar}_T] \ge 0$, and the population optimal propensity $p^*$ lies in
$[1/(1 + C/c), 1 - 1/(1 + C/c)]$. -/
theorem superpopulation_neymanRegret_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → Bool → ℝ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hy_bdd : ∀ (t : ℕ) (ω : Ω) (b : Bool), |y t ω b| ≤ C)
    (hy_pop : ∀ b : Bool, c ^ 2 ≤ ∫ ω, y 0 ω b ^ 2 ∂P)
    (hy_meas : ∀ (t : ℕ) (b : Bool), Measurable[ℱ (t + 1)] (fun ω ↦ y t ω b))
    (hy_indep : ∀ t : ℕ,
      Indep (MeasurableSpace.comap (fun ω ↦ (y t ω false, y t ω true)) inferInstance) (ℱ t) P)
    (hy_ident : ∀ t : ℕ,
      IdentDistrib (fun ω ↦ (y t ω false, y t ω true)) (fun ω ↦ (y 0 ω false, y 0 ω true)) P P)
    {p : ℕ → Ω → ℝ} (hp_meas : ∀ t : ℕ, StronglyMeasurable[ℱ t] (p t))
    (hp_mem : ∀ (t : ℕ) (ω : Ω), p t ω ∈ Set.Ioo (0 : ℝ) 1)
    (hp_inv_int : ∀ t : ℕ,
      Integrable (fun ω ↦ 1 / p t ω) P ∧ Integrable (fun ω ↦ 1 / (1 - p t ω)) P)
    (T : ℕ) :
    let pStar : ℝ := populationOptimalPropensity P (y 0)
    (1 / (1 + C / c) ≤ pStar ∧ pStar ≤ 1 - 1 / (1 + C / c)) ∧
    0 ≤ ∫ ω, neymanRegret (fun s b ↦ y s ω b) (fun t ↦ p t ω) T ∂P := by
  intro pStar
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hy_sq_le : ∀ (s : ℕ) (ω : Ω) (b : Bool), y s ω b ^ 2 ≤ C ^ 2 := fun s ω b ↦ by
    have h1 : |y s ω b| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy_bdd s ω b) 2
    simpa [sq_abs] using h1
  have hy_m0 : ∀ (s : ℕ) (b : Bool), Measurable (fun ω ↦ y s ω b) := fun s b ↦
    (hy_meas s b).mono (ℱ.le (s + 1)) le_rfl
  have hp_m0 : ∀ s : ℕ, Measurable (p s) := fun s ↦ (hp_meas s).measurable.mono (ℱ.le s) le_rfl
  have hA_pos : 0 < 1 + C / c := by
    have : 1 ≤ C / c := (one_le_div hc).mpr hcC
    linarith
  have hround := fun t ↦ superpopulation_round_expectation_nonneg hc hcC hy_bdd hy_pop hy_meas
    hy_indep hy_ident hp_meas hp_mem hp_inv_int t
  have ⟨hpStar_lo, hpStar_hi⟩ := (hround 0).1
  refine ⟨⟨hpStar_lo, hpStar_hi⟩, ?_⟩
  have hpStar_Ioo : pStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (one_div_pos.mpr hA_pos) hpStar_lo,
      lt_of_le_of_lt hpStar_hi (sub_lt_self 1 (one_div_pos.mpr hA_pos))⟩
  have hdiff_int : ∀ t : ℕ, Integrable (fun ω ↦
      neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
        neymanObjective (fun s b ↦ y s ω b) t pStar) P := fun t ↦ by
    have h1 : Integrable (fun ω ↦ y t ω true ^ 2 / p t ω) P := by
      have hmul : (fun ω ↦ y t ω true ^ 2 / p t ω) =
          fun ω ↦ y t ω true ^ 2 * (1 / p t ω) := by ext ω; ring
      rw [hmul]
      exact (hp_inv_int t).1.bdd_mul ((hy_m0 t true).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le t ω true)
    have h0 : Integrable (fun ω ↦ y t ω false ^ 2 / (1 - p t ω)) P := by
      have hmul : (fun ω ↦ y t ω false ^ 2 / (1 - p t ω)) =
          fun ω ↦ y t ω false ^ 2 * (1 / (1 - p t ω)) := by ext ω; ring
      rw [hmul]
      exact (hp_inv_int t).2.bdd_mul ((hy_m0 t false).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le t ω false)
    have hs1 : Integrable (fun ω ↦ y t ω true ^ 2 / pStar) P :=
      (Integrable.of_bound ((hy_m0 t true).pow_const 2).aestronglyMeasurable (C ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le t ω true)).div_const _
    have hs0 : Integrable (fun ω ↦ y t ω false ^ 2 / (1 - pStar)) P :=
      (Integrable.of_bound ((hy_m0 t false).pow_const 2).aestronglyMeasurable (C ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le t ω false)).div_const _
    simp_rw [neymanObjective_def]
    exact (h1.add h0).sub (hs1.add hs0)
  have hreg_int : Integrable (fun ω ↦ neymanRegret (fun s b ↦ y s ω b) (fun t ↦ p t ω) T) P := by
    have heq : (fun ω ↦ neymanRegret (fun s b ↦ y s ω b) (fun t ↦ p t ω) T) =
        fun ω ↦ (∑ t ∈ Finset.range T, neymanObjective (fun s b ↦ y s ω b) t (p t ω)) -
          (T : ℝ) * (Real.sqrt (secondRawMoment (fun s b ↦ y s ω b) true T) +
            Real.sqrt (secondRawMoment (fun s b ↦ y s ω b) false T)) ^ 2 := by
      ext ω; exact neymanRegret_eq_sum_sub_min_general (fun s b ↦ y s ω b) (fun t ↦ p t ω) T
    rw [heq]
    have hsum_int : Integrable (fun ω ↦
        ∑ t ∈ Finset.range T, neymanObjective (fun s b ↦ y s ω b) t (p t ω)) P := by
      have hterm : ∀ t : ℕ, Integrable (fun ω ↦ neymanObjective (fun s b ↦ y s ω b) t (p t ω)) P :=
        fun t ↦ by
          have h1 : Integrable (fun ω ↦ y t ω true ^ 2 / p t ω) P := by
            have hmul : (fun ω ↦ y t ω true ^ 2 / p t ω) =
                fun ω ↦ y t ω true ^ 2 * (1 / p t ω) := by ext ω; ring
            rw [hmul]
            exact (hp_inv_int t).1.bdd_mul ((hy_m0 t true).pow_const 2).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le t ω true)
          have h0 : Integrable (fun ω ↦ y t ω false ^ 2 / (1 - p t ω)) P := by
            have hmul : (fun ω ↦ y t ω false ^ 2 / (1 - p t ω)) =
                fun ω ↦ y t ω false ^ 2 * (1 / (1 - p t ω)) := by ext ω; ring
            rw [hmul]
            exact (hp_inv_int t).2.bdd_mul ((hy_m0 t false).pow_const 2).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy_sq_le t ω false)
          simp_rw [neymanObjective_def]
          exact h1.add h0
      induction Finset.range T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have heq_s : (fun ω ↦ ∑ x ∈ insert a s,
              neymanObjective (fun s b ↦ y s ω b) x (p x ω)) =
              fun ω ↦ neymanObjective (fun s b ↦ y s ω b) a (p a ω) +
                ∑ x ∈ s, neymanObjective (fun s b ↦ y s ω b) x (p x ω) := by
            ext ω; rw [Finset.sum_insert ha]
          rw [heq_s]; exact (hterm a).add ih
    have hm_mom : ∀ b : Bool,
        Measurable (fun ω ↦ secondRawMoment (fun s b' ↦ y s ω b') b T) := fun b ↦ by
      simp_rw [secondRawMoment_def]
      exact measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ (hy_m0 t b).pow_const 2)
    have hmin_int : Integrable (fun ω ↦ (T : ℝ) *
        (Real.sqrt (secondRawMoment (fun s b ↦ y s ω b) true T) +
          Real.sqrt (secondRawMoment (fun s b ↦ y s ω b) false T)) ^ 2) P := by
      refine Integrable.of_bound
        (measurable_const.mul
          (((hm_mom true).sqrt.add (hm_mom false).sqrt).pow_const 2)).aestronglyMeasurable
        ((T : ℝ) * (2 * C) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hmom_le : ∀ b : Bool, secondRawMoment (fun s b' ↦ y s ω b') b T ≤ C ^ 2 := fun b ↦ by
        rw [secondRawMoment_def]
        by_cases hT : T = 0
        · subst hT
          simp only [CharP.cast_eq_zero, div_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
          positivity
        · have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
          calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t ω b ^ 2
            _ ≤ (1 / (T : ℝ)) * ∑ _ ∈ Finset.range T, C ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun t _ ↦ hy_sq_le t ω b) (by positivity)
            _ = C ^ 2 := by simp [Finset.sum_const]; field_simp [hT_pos.ne']
      have hs1_le : Real.sqrt (secondRawMoment (fun s b ↦ y s ω b) true T) ≤ C :=
        (Real.sqrt_le_sqrt (hmom_le true)).trans_eq (Real.sqrt_sq hC.le)
      have hs0_le : Real.sqrt (secondRawMoment (fun s b ↦ y s ω b) false T) ≤ C :=
        (Real.sqrt_le_sqrt (hmom_le false)).trans_eq (Real.sqrt_sq hC.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 2) (Nat.cast_nonneg _)
    exact hsum_int.sub hmin_int
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      (neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
        neymanObjective (fun s b ↦ y s ω b) t pStar)) P := by
    induction Finset.range T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have heq_s : (fun ω ↦ ∑ x ∈ insert a s,
            (neymanObjective (fun s b ↦ y s ω b) x (p x ω) -
              neymanObjective (fun s b ↦ y s ω b) x pStar)) =
            fun ω ↦ (neymanObjective (fun s b ↦ y s ω b) a (p a ω) -
              neymanObjective (fun s b ↦ y s ω b) a pStar) +
              ∑ x ∈ s, (neymanObjective (fun s b ↦ y s ω b) x (p x ω) -
                neymanObjective (fun s b ↦ y s ω b) x pStar) := by
          ext ω; rw [Finset.sum_insert ha]
        rw [heq_s]; exact (hdiff_int a).add ih
  have hpt : ∀ ω : Ω, ∑ t ∈ Finset.range T,
      (neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
        neymanObjective (fun s b ↦ y s ω b) t pStar) ≤
      neymanRegret (fun s b ↦ y s ω b) (fun t ↦ p t ω) T := fun ω ↦
    (neymanRegret_eq_sum_sub_min_general (fun s b ↦ y s ω b) (fun t ↦ p t ω) T).symm ▸ by
      rw [Finset.sum_sub_distrib]
      linarith [sum_neymanObjective_sub_min_sq (fun s b ↦ y s ω b) T hpStar_Ioo]
  have hmono := integral_mono hsum_int hreg_int hpt
  have hswap : ∫ ω, (∑ t ∈ Finset.range T,
      (neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
        neymanObjective (fun s b ↦ y s ω b) t pStar)) ∂P =
      ∑ t ∈ Finset.range T, ∫ ω, (neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
        neymanObjective (fun s b ↦ y s ω b) t pStar) ∂P := by
    induction Finset.range T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hs_int : Integrable (fun ω ↦ ∑ x ∈ s,
            (neymanObjective (fun s b ↦ y s ω b) x (p x ω) -
              neymanObjective (fun s b ↦ y s ω b) x pStar)) P := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | insert b u hb ih2 =>
              have heq_u : (fun ω ↦ ∑ x ∈ insert b u,
                  (neymanObjective (fun s b ↦ y s ω b) x (p x ω) -
                    neymanObjective (fun s b ↦ y s ω b) x pStar)) =
                  fun ω ↦ (neymanObjective (fun s b ↦ y s ω b) b (p b ω) -
                    neymanObjective (fun s b ↦ y s ω b) b pStar) +
                    ∑ x ∈ u, (neymanObjective (fun s b ↦ y s ω b) x (p x ω) -
                      neymanObjective (fun s b ↦ y s ω b) x pStar) := by
                ext ω; rw [Finset.sum_insert hb]
              rw [heq_u]; exact (hdiff_int b).add ih2
        rw [integral_add (hdiff_int a) hs_int, ih]
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω,
      (neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
        neymanObjective (fun s b ↦ y s ω b) t pStar) ∂P :=
    Finset.sum_nonneg fun t _ ↦ (hround t).2
  linarith

/-- Corollary 2 (Convergence in the Superpopulation Setting): when potential outcomes
$(y_t(\mathrm{false}), y_t(\mathrm{true}))$ are drawn i.i.d. from a fixed superpopulation
(identically distributed across $t$, independent of $\mathcal{F}_t$, bounded by $c, C$, and with
population second-moment lower bound $c^2 \le \mathbb{E}[y_0(b)^2]$), and
$h(T)^5 (\log(T + 1) + 1) / T \to 0$, $\mathrm{ClipOGD}^{\mathrm{SC}}$ converges to the
population optimal propensity $p^* = \mathrm{populationOptimalPropensity}(P, y_0)$ both in $L_2$
(with quantitative rate $O((h(T)^5 \log T + 1)/T)$) and in probability. -/
theorem corollary2_superpopulation_convergence {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → Bool → ℝ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hy_bdd : ∀ (t : ℕ) (ω : Ω) (b : Bool), |y t ω b| ≤ C)
    (hy_sq : ∀ (t : ℕ) (ω : Ω), c ^ 2 ≤ y t ω true ^ 2 + y t ω false ^ 2)
    (hy_pop : ∀ b : Bool, c ^ 2 ≤ ∫ ω, y 0 ω b ^ 2 ∂P)
    (hy_meas : ∀ (t : ℕ) (b : Bool), Measurable[ℱ (t + 1)] (fun ω ↦ y t ω b))
    (hy_indep : ∀ t : ℕ,
      Indep (MeasurableSpace.comap (fun ω ↦ (y t ω false, y t ω true)) inferInstance) (ℱ t) P)
    (hy_ident : ∀ t : ℕ,
      IdentDistrib (fun ω ↦ (y t ω false, y t ω true)) (fun ω ↦ (y 0 ω false, y 0 ω true)) P P)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hDY : IsAdaptiveDesign (withOutcomesFiltration ℱ y hy_meas) P
      (fun t ω ↦ clipOgdSC (fun s b ↦ y s ω b) c h (fun s ↦ Z s ω) t) Z)
    (hh_rate : Filter.Tendsto
      (fun T : ℕ ↦ h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ))
      Filter.atTop (nhds 0)) :
    let p : ℕ → Ω → ℝ := fun s ω ↦ clipOgdSC (fun r b ↦ y r ω b) c h (fun r ↦ Z r ω) s
    let pStar : ℝ := populationOptimalPropensity P (y 0)
    let tStar : ℝ := hInv (1 + C / c)
    (∀ T : ℕ, 0 < T →
      ∫ ω, (p T ω - pStar) ^ 2 ∂P ≤
        (C ^ 4 / (2 * c ^ 4)) *
          (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) +
        (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
          (c ^ 2 * (T : ℝ))) ∧
    Filter.Tendsto
      (fun T : ℕ ↦ ∫ ω, (p T ω - pStar) ^ 2 ∂P)
      Filter.atTop (nhds 0) ∧
    TendstoInMeasure P p Filter.atTop (fun _ ↦ pStar) := by
  intro p pStar tStar
  have hp_sm : ∀ t : ℕ, StronglyMeasurable[ℱ t] (p t) :=
    clipOgdSC_stronglyMeasurable_of_outcomes (fun t b ↦ (hy_meas t b).stronglyMeasurable) c h hZ
  have hclip : IsClippedDesign h p :=
    (isClippedDesign_def h p).mpr fun t ω ↦
      (isClippedDesign_def h _).mp (clipOgdSC_isClipped (fun s b ↦ y s ω b) c
        (fun s ↦ le_of_lt (hS.h_gt_two _ (by linarith [Nat.cast_nonneg (α := ℝ) s])))
        Z) t ω
  have hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1) := fun s ↦ by
    have := hS.h_gt_two ((s : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) s]); linarith
  have hp_mem : ∀ (t : ℕ) (ω : Ω), p t ω ∈ Set.Ioo (0 : ℝ) 1 := hDY.prob_mem_Ioo
  have hp_inv_int : ∀ t : ℕ,
      Integrable (fun ω ↦ 1 / p t ω) P ∧ Integrable (fun ω ↦ 1 / (1 - p t ω)) P := fun t ↦ by
    have hinv := fun ω ↦ hDY.inv_le_of_clipped hclip hh_pos t ω
    have hp_smY := hDY.prob_stronglyMeasurable t
    refine ⟨hDY.integrable_of_bounded (stronglyMeasurable_const.div hp_smY)
        (B := h ((t : ℝ) + 1)) fun ω ↦ ?_,
      hDY.integrable_of_bounded
        (stronglyMeasurable_const.div (stronglyMeasurable_const.sub hp_smY))
        (B := h ((t : ℝ) + 1)) fun ω ↦ ?_⟩
    · rw [abs_of_nonneg (one_div_nonneg.mpr (hDY.prob_pos t ω).le)]; exact (hinv ω).1
    · rw [abs_of_nonneg (one_div_nonneg.mpr (hDY.one_sub_prob_pos t ω).le)]; exact (hinv ω).2
  have hround := fun t ↦ superpopulation_round_expectation_nonneg hc hcC hy_bdd hy_pop hy_meas
    hy_indep hy_ident hp_sm hp_mem hp_inv_int t
  obtain ⟨hpStar_lo, hpStar_hi⟩ := (hround 0).1
  have hrate_bound : ∀ T : ℕ, 0 < T →
      ∫ ω, (p T ω - pStar) ^ 2 ∂P ≤
        (C ^ 4 / (2 * c ^ 4)) *
          (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) +
        (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
          (c ^ 2 * (T : ℝ)) := by
    intro T hT
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hc2T_pos : 0 < c ^ 2 * (T : ℝ) := by positivity
    have hy_measY : ∀ (t : ℕ) (b : Bool),
        StronglyMeasurable[(withOutcomesFiltration ℱ y hy_meas) t] (fun ω ↦ y t ω b) :=
      fun t b ↦ (outcome_measurable_outcomeSigmaAlgebra y t b).stronglyMeasurable.mono le_sup_right
    have hZY : ∀ t : ℕ, Measurable[(withOutcomesFiltration ℱ y hy_meas) (t + 1)] (Z t) :=
      fun t ↦ (hZ t).mono le_sup_left le_rfl
    have hc6 := claim6_cumulative_regret_bound_adapted (y := fun ω s b ↦ y s ω b) hy_measY
      hc hcC (fun ω s b ↦ hy_bdd s ω b) (fun ω s ↦ hy_sq s ω) hS hZY hDY
      hpStar_lo hpStar_hi hT
    dsimp only at hc6
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω,
        (neymanObjective (fun s b ↦ y s ω b) t (p t ω) -
          neymanObjective (fun s b ↦ y s ω b) t pStar) ∂P :=
      Finset.sum_nonneg fun t _ ↦ (hround t).2
    rw [← mul_le_mul_iff_of_pos_left hc2T_pos]
    have hrhs_eq : c ^ 2 * (T : ℝ) *
        ((C ^ 4 / (2 * c ^ 4)) *
            (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) +
          (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
            (c ^ 2 * (T : ℝ))) =
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
          2 * C ^ 2 * (1 + C / c) ^ 2 * tStar +
          2 * c ^ 2 * tStar ^ 2 := by
      field_simp [ne_of_gt hc, ne_of_gt hT_pos]; ring
    rw [hrhs_eq]
    dsimp only [p, tStar] at hc6 ⊢
    linarith
  let rem : ℕ → ℝ := fun T ↦
    (C ^ 4 / (2 * c ^ 4)) *
      (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) +
    (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
      (c ^ 2 * (T : ℝ))
  have hrem_tendsto : Filter.Tendsto rem Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun T : ℕ ↦ (C ^ 4 / (2 * c ^ 4)) *
          (h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hh_rate.const_mul (C ^ 4 / (2 * c ^ 4))
    have h2 : Filter.Tendsto
        (fun T : ℕ ↦ (2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) /
          (c ^ 2 * (T : ℝ)))
        Filter.atTop (nhds 0) := by
      have hdiv : Filter.Tendsto
          (fun T : ℕ ↦ ((2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2) / c ^ 2) /
            (T : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine hdiv.congr fun T ↦ ?_
      ring
    simpa [rem] using h1.add h2
  have hl2_tendsto : Filter.Tendsto
      (fun T : ℕ ↦ ∫ ω, (p T ω - pStar) ^ 2 ∂P)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem_tendsto ?_ ?_
    · exact Filter.Eventually.of_forall fun T ↦ integral_nonneg fun ω ↦ sq_nonneg _
    · rw [Filter.eventually_atTop]
      exact ⟨1, fun T hT ↦ hrate_bound T hT⟩
  refine ⟨hrate_bound, hl2_tendsto, ?_⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hmarkov : ∀ T : ℕ,
      P.real {ω | ε ≤ ‖p T ω - pStar‖} ≤
        (∫ ω, (p T ω - pStar) ^ 2 ∂P) / ε ^ 2 := by
    intro T
    have hsub : {ω | ε ≤ ‖p T ω - pStar‖} ⊆
        {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((p T ω - pStar) ^ 2)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ε ^ 2 ≤ |p T ω - pStar| ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hε) hω 2
      rwa [sq_abs] at hsq
    have hint_sq : Integrable (fun ω ↦ (p T ω - pStar) ^ 2) P :=
      hDY.integrable_of_bounded
        (((hDY.prob_stronglyMeasurable T).sub stronglyMeasurable_const).pow 2) (B := 1)
        fun ω ↦ by
          rw [abs_pow]
          have hA_pos : 0 < 1 + C / c := by
            have : 1 ≤ C / c := (one_le_div hc).mpr hcC
            linarith
          have h1A_pos : 0 < 1 / (1 + C / c) := one_div_pos.mpr hA_pos
          have h1 : |p T ω - pStar| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [hDY.prob_pos T ω, (hDY.prob_mem_Ioo T ω).2,
              hpStar_lo, hpStar_hi]
          simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have haemeas :
        AEMeasurable (fun ω ↦ ENNReal.ofReal ((p T ω - pStar) ^ 2)) P :=
      (hint_sq.aestronglyMeasurable.aemeasurable).ennreal_ofReal
    have hm := mul_meas_ge_le_lintegral₀ haemeas (ENNReal.ofReal (ε ^ 2))
    have hmono_meas : P {ω | ε ≤ ‖p T ω - pStar‖} ≤
        P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((p T ω - pStar) ^ 2)} :=
      measure_mono hsub
    have hmul_le : ENNReal.ofReal (ε ^ 2) * P {ω | ε ≤ ‖p T ω - pStar‖} ≤
        ENNReal.ofReal (∫ ω, (p T ω - pStar) ^ 2 ∂P) := by
      calc
        ENNReal.ofReal (ε ^ 2) * P {ω | ε ≤ ‖p T ω - pStar‖}
          ≤ ENNReal.ofReal (ε ^ 2) * P {ω | ENNReal.ofReal (ε ^ 2) ≤
              ENNReal.ofReal ((p T ω - pStar) ^ 2)} :=
            mul_le_mul_of_nonneg_left hmono_meas (by positivity)
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((p T ω - pStar) ^ 2) ∂P := hm
        _ = ENNReal.ofReal (∫ ω, (p T ω - pStar) ^ 2 ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hint_sq
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hε2_pos),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htoReal
    change ε ^ 2 * P.real {ω | ε ≤ ‖p T ω - pStar‖} ≤
      ∫ ω, (p T ω - pStar) ^ 2 ∂P at htoReal
    rw [le_div_iff₀ hε2_pos]
    linarith
  have hdiv_tendsto : Filter.Tendsto
      (fun T : ℕ ↦ (∫ ω, (p T ω - pStar) ^ 2 ∂P) / ε ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using hl2_tendsto.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_tendsto ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
  · exact Filter.Eventually.of_forall hmarkov

end ConvergenceOfPropensities

end Papers.arxiv_2502_17427
