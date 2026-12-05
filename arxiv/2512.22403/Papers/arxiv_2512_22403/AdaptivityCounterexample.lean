/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.CanonicalSpace
public import Papers.arxiv_2512_22403.LevelAlpha

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gain-of-Adaptivity Expected Stopping-Time Counterexample (Item 6)

Provides a compiling Lean 4 counterexample on a genuine 2-source canonical probability space
(`Fin 3 × Bool`) showing that the expected stopping-time comparison in Corollary 1
(`arXiv:2512.22403`, `\label{co:comparison}`) does not hold universally under the paper's standing
assumptions (`README.md#formalization-notes`, Item 6).

## Main declarations

- `Papers.arxiv_2512_22403.counterexample_corollary_comparison_expected_stopping_time`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Section IV-B Corollary 1 (`\label{co:comparison}`) and
  Section VI-E (`\label{a:proof_of_comparison}`).

## Formalization notes

Exhibits a concrete probability-space counterexample for Item 6 recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_22403

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

section Counterexample6

private lemma sqrt_one_add_le_quad {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    Real.sqrt (1 + x) ≤ 1 + x / 2 - x ^ 2 / 12 := by
  have hpos : 0 ≤ 1 + x / 2 - x ^ 2 / 12 := by nlinarith [hx.1, hx.2]
  rw [← Real.sqrt_sq hpos]
  refine Real.sqrt_le_sqrt ?_
  have hnn : 0 ≤ x ^ 2 * (12 - 12 * x + x ^ 2) / 144 := by
    have : 0 ≤ 12 - 12 * x + x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity
  have hid : (1 + x / 2 - x ^ 2 / 12) ^ 2 - (1 + x) = x ^ 2 * (12 - 12 * x + x ^ 2) / 144 := by
    ring
  linarith

private lemma onsBet_const_nineteen_hundredths_eq_half {s : ℕ} (hs : 2 ≤ s) :
    onsBet (fun _ ↦ (19 / 100 : ℝ)) s = 1 / 2 := by
  let v : ℕ → ℝ := fun _ ↦ 19 / 100
  have h1_b : (9 / 25 : ℝ) ≤ onsBet v 1 ∧ onsBet v 1 ≤ 1 / 2 := by
    refine ⟨?_, (onsBet_mem_Icc v 1).2⟩
    have h1 : onsBet v 1 = onsClip (onsEta * (19 / 100) / (10361 / 10000)) := by
      rw [onsBet_succ, onsBet_zero, onsGrad_def, onsBet_zero, onsQuadSum_succ, onsQuadSum_zero,
        onsGrad_def, onsBet_zero]; dsimp only [v]; norm_num
    rw [h1, onsClip_def, le_min_iff]
    exact ⟨by norm_num, le_max_of_le_right (by nlinarith [two_lt_onsEta])⟩
  have h2 : onsBet v 2 = 1 / 2 := by
    rw [onsBet_succ, onsClip_def, min_eq_left_iff, le_max_iff]; right
    have hden : (0 : ℝ) < 1 + 19 / 100 * onsBet v 1 := by linarith [h1_b.1]
    have hz1_lo : (38 / 219 : ℝ) ≤ onsGrad v 1 := by
      rw [onsGrad_def, le_div_iff₀ hden]; dsimp only [v]; linarith [h1_b.2]
    have hz1_hi : onsGrad v 1 ≤ 1 / 5 := by
      rw [onsGrad_def, div_le_iff₀ hden]; dsimp only [v]; linarith [h1_b.1]
    have ha2_le : onsQuadSum v 2 ≤ 11 / 10 := by
      rw [onsQuadSum_succ, onsQuadSum_succ, onsQuadSum_zero, onsGrad_def, onsBet_zero]
      dsimp only [v]; nlinarith [hz1_lo, hz1_hi]
    have hquot : (760 / 2409 : ℝ) ≤ onsEta * onsGrad v 1 / onsQuadSum v 2 := by
      rw [le_div_iff₀ (onsQuadSum_pos v 2)]; nlinarith [two_lt_onsEta, hz1_lo, ha2_le]
    linarith [h1_b.1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => simpa using h2
  | succ k ih =>
    have hk : onsBet v (2 + k) = 1 / 2 := ih (by omega)
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, onsBet_succ, hk, onsClip_def, min_eq_left_iff,
      le_max_iff]; right
    have hz_pos : 0 < onsGrad v (2 + k) := by rw [onsGrad_def, hk]; dsimp only [v]; norm_num
    linarith [div_nonneg (mul_nonneg onsEta_pos.le hz_pos.le) (onsQuadSum_pos v ((2 + k) + 1)).le]

private lemma onsWealth_const_nineteen_hundredths_ge {t : ℕ} (ht : 2 ≤ t) :
    (1 / 2 : ℝ) * (219 / 200 : ℝ) ^ (t - 2) ≤ onsWealth (fun _ ↦ (19 / 100 : ℝ)) t := by
  let v : ℕ → ℝ := fun _ ↦ 19 / 100
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero =>
    simp only [add_zero, Nat.sub_self, pow_zero, mul_one]
    rw [onsWealth_def, Finset.prod_range_succ, Finset.prod_range_one,
      show 1 + onsBet v 0 * v 0 = 1 by simp [v], one_mul]
    exact (one_add_onsBet_mul_mem_Icc (v := v) (t := 1) ⟨by norm_num, by norm_num⟩).1
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, onsWealth_succ,
      onsBet_const_nineteen_hundredths_eq_half (by omega),
      show 2 + k + 1 - 2 = (2 + k - 2) + 1 by omega, pow_succ, ← mul_assoc,
      show 1 + (1 / 2 : ℝ) * v (2 + k) = 219 / 200 by dsimp only [v]; norm_num]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)

private noncomputable def ce6G₁ : Fin 3 × Bool → ℝ := fun p ↦
  if p.1 = 0 then 1 / 2 else if p.1 = 1 then -1 / 2 else 31 / 100
private noncomputable def ce6G₂ : Fin 3 × Bool → ℝ := fun p ↦ if p.2 then 1 / 2 else -1 / 2
private noncomputable def ce6Class : Set (Fin 3 × Bool → ℝ) := {ce6G₁, -ce6G₁, ce6G₂, -ce6G₂}

private noncomputable def ce6P₁ : Fin 2 → Measure (Fin 3 × Bool) := fun k ↦
  if k = 0 then
    (ProbabilityTheory.bernoulliMeasure (0 : Fin 3) (1 : Fin 3) ⟨3 / 5, by norm_num⟩).prod
      (Measure.dirac false)
  else (Measure.dirac (0 : Fin 3)).prod
    (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)

private noncomputable def ce6P₂ : Fin 2 → Measure (Fin 3 × Bool) := fun k ↦
  if k = 0 then
    (ProbabilityTheory.bernoulliMeasure (0 : Fin 3) (1 : Fin 3) ⟨2 / 5, by norm_num⟩).prod
      (Measure.dirac false)
  else (Measure.dirac (2 : Fin 3)).prod
    (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)

private lemma ce6_class_and_prob :
    IsBoundedTestClass ce6Class ∧ IsSymmetricTestClass ce6Class ∧
      (∀ k, IsProbabilityMeasure (ce6P₁ k)) ∧ (∀ k, IsProbabilityMeasure (ce6P₂ k)) := by
  refine ⟨⟨⟨ce6G₁, Set.mem_insert _ _⟩, ?_⟩, ?_,
    fun k ↦ by fin_cases k <;> dsimp [ce6P₁] <;> infer_instance,
    fun k ↦ by fin_cases k <;> dsimp [ce6P₂] <;> infer_instance⟩
  · rintro f (rfl | rfl | rfl | rfl)
    · exact ⟨Measurable.of_discrete, fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [ce6G₁] <;> norm_num⟩
    · exact ⟨Measurable.of_discrete, fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [ce6G₁] <;> norm_num⟩
    · exact ⟨Measurable.of_discrete, fun ⟨_, b⟩ ↦ by cases b <;> simp [ce6G₂] <;> norm_num⟩
    · exact ⟨Measurable.of_discrete, fun ⟨_, b⟩ ↦ by cases b <;> simp [ce6G₂] <;> norm_num⟩
  · rintro f (rfl | rfl | rfl | rfl)
    · exact Or.inr (Set.mem_insert _ _)
    · rw [neg_neg]; exact Set.mem_insert _ _
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [neg_neg]; exact Or.inr (Or.inr (Set.mem_insert ce6G₂ {-ce6G₂}))

private lemma ce6_integral_P0 (h : (Fin 3 × Bool) × (Fin 3 × Bool) → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hh : ∀ q, |h q| ≤ B) :
    ∫ q, h q ∂((ce6P₁ 0).prod (ce6P₂ 0)) =
      3 / 5 * (2 / 5 * h ((0, false), (0, false)) + 3 / 5 * h ((0, false), (1, false))) +
      2 / 5 * (2 / 5 * h ((1, false), (0, false)) + 3 / 5 * h ((1, false), (1, false))) := by
  obtain ⟨_, _, hP₁, hP₂⟩ := ce6_class_and_prob
  have _ := hP₁ 0; have _ := hP₂ 0
  have hin : ∀ x : Fin 3 × Bool, ∫ y : Fin 3 × Bool, h (x, y) ∂(ce6P₂ 0) =
      2 / 5 * h (x, (0, false)) + 3 / 5 * h (x, (1, false)) := fun x ↦ by
    simp only [ce6P₂, ↓reduceIte]
    rw [integral_prod (fun y ↦ h (x, y)) (Integrable.of_bound
      Measurable.of_discrete.aestronglyMeasurable B (ae_of_all _ fun y ↦ hh (x, y)))]
    simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac]; ring
  rw [integral_prod h (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable B
    (ae_of_all _ hh))]
  simp only [hin, ce6P₁, ↓reduceIte]
  rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      calc |2 / 5 * h (x, (0, false)) + 3 / 5 * h (x, (1, false))|
          ≤ |2 / 5 * h (x, (0, false))| + |3 / 5 * h (x, (1, false))| := abs_add_le _ _
        _ = 2 / 5 * |h (x, (0, false))| + 3 / 5 * |h (x, (1, false))| := by
            rw [abs_mul, abs_mul]; norm_num
        _ ≤ B := by nlinarith [hh (x, (0, false)), hh (x, (1, false))]))]
  simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac]; ring

private lemma ce6_metrics :
    pairMean ce6P₁ ce6P₂ 0 ce6G₁ = 1 / 5 ∧ discrepancy ce6P₁ ce6P₂ ce6Class 0 = 1 / 5 ∧
      discrepancy ce6P₁ ce6P₂ ce6Class 1 = 19 / 100 ∧ suboptGap ce6P₁ ce6P₂ ce6Class 0 = 1 / 100 ∧
      supStd ce6P₁ ce6P₂ ce6Class 0 ^ 2 ≤ supStd ce6P₁ ce6P₂ ce6Class 1 ^ 2 := by
  obtain ⟨h𝒢, _, hP₁, hP₂⟩ := ce6_class_and_prob
  have hint_f : ∀ f ∈ ce6Class, ∀ (μ : Measure (Fin 3 × Bool)), IsProbabilityMeasure μ →
      Integrable f μ := fun f hf μ _ ↦
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun p ↦
      abs_le.mpr ⟨by linarith [((h𝒢.2 f hf).2 p).1], by linarith [((h𝒢.2 f hf).2 p).2]⟩)
  have hg1m : ce6G₁ ∈ ce6Class := Set.mem_insert _ _
  have hg2m : ce6G₂ ∈ ce6Class := Or.inr (Or.inr (Set.mem_insert _ _))
  have hm0_g1 : pairMean ce6P₁ ce6P₂ 0 ce6G₁ = 1 / 5 := by
    simp only [pairMean_def, ce6P₁, ce6P₂, ↓reduceIte]
    rw [integral_prod ce6G₁ (hint_f _ hg1m _ (hP₁ 0)),
      integral_prod ce6G₁ (hint_f _ hg1m _ (hP₂ 0))]
    simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac, ce6G₁, ↓reduceIte,
      Fin.one_eq_zero_iff]; norm_num
  have hm0_g2 : pairMean ce6P₁ ce6P₂ 0 ce6G₂ = 0 := by
    simp only [pairMean_def, ce6P₁, ce6P₂, ↓reduceIte]
    rw [integral_prod ce6G₂ (hint_f _ hg2m _ (hP₁ 0)),
      integral_prod ce6G₂ (hint_f _ hg2m _ (hP₂ 0))]
    simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac, ce6G₂]; ring
  have hm1_g1 : pairMean ce6P₁ ce6P₂ 1 ce6G₁ = 19 / 100 := by
    simp only [pairMean_def, ce6P₁, ce6P₂, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
    rw [integral_prod ce6G₁ (hint_f _ hg1m _ (hP₁ 1)),
      integral_prod ce6G₁ (hint_f _ hg1m _ (hP₂ 1))]
    simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac, ce6G₁, ↓reduceIte]
    norm_num
  have hm1_g2 : pairMean ce6P₁ ce6P₂ 1 ce6G₂ = 0 := by
    simp only [pairMean_def, ce6P₁, ce6P₂, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
    rw [integral_prod ce6G₂ (hint_f _ hg2m _ (hP₁ 1)),
      integral_prod ce6G₂ (hint_f _ hg2m _ (hP₂ 1))]
    simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac, ce6G₂, ↓reduceIte]; ring
  have hD_of : ∀ k (v : ℝ), 0 ≤ v → pairMean ce6P₁ ce6P₂ k ce6G₁ = v →
      pairMean ce6P₁ ce6P₂ k ce6G₂ = 0 →
        discrepancy ce6P₁ ce6P₂ ce6Class k = v := fun k v hv h1 h2 ↦ by
    rw [discrepancy_def, show ((fun g ↦ pairMean ce6P₁ ce6P₂ k g) '' ce6Class) = {v, -v, 0} by
      ext y; simp only [ce6Class, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨g, rfl | rfl | rfl | rfl, rfl⟩
        exacts [Or.inl h1, Or.inr (Or.inl (by rw [pairMean_neg, h1])), Or.inr (Or.inr h2),
          Or.inr (Or.inr (by rw [pairMean_neg, h2, neg_zero]))]
      · rintro (rfl | rfl | rfl)
        exacts [⟨ce6G₁, Or.inl rfl, h1⟩, ⟨-ce6G₁, Or.inr (Or.inl rfl), by rw [pairMean_neg, h1]⟩,
          ⟨ce6G₂, Or.inr (Or.inr (Or.inl rfl)), h2⟩],
      csSup_insert (Set.toFinite _).bddAbove (Set.insert_nonempty _ _), csSup_pair,
      max_eq_right (by linarith : -v ≤ 0), max_eq_left hv]
  have hD0 := hD_of 0 (1 / 5) (by norm_num) hm0_g1 hm0_g2
  have hD1 := hD_of 1 (19 / 100) (by norm_num) hm1_g1 hm1_g2
  have hgap : suboptGap ce6P₁ ce6P₂ ce6Class 0 = 1 / 100 := by
    rw [suboptGap_def, hD0, show {k : Fin 2 | k ≠ 0} = {1} by ext k; fin_cases k <;> simp,
      Set.image_singleton, csSup_singleton, hD1]; norm_num
  have hb_var : ∀ k, BddAbove ((fun g ↦ pairVar ce6P₁ ce6P₂ k g) '' ce6Class) := fun k ↦
    ⟨1, by rintro _ ⟨g, hg, rfl⟩; dsimp only
           rw [pairVar_eq_pairSecondMoment_sub_sq hP₁ hP₂ h𝒢 hg k]
           linarith [pairSecondMoment_le_one hP₁ hP₂ h𝒢 hg k, sq_nonneg (pairMean ce6P₁ ce6P₂ k g)]⟩
  have hvar0 : supStd ce6P₁ ce6P₂ ce6Class 0 ^ 2 ≤ 12 / 25 := by
    rw [supStd_def,
      Real.sq_sqrt ((pairVar_nonneg 0 ce6G₁).trans (le_csSup (hb_var 0) ⟨ce6G₁, hg1m, rfl⟩))]
    refine csSup_le ⟨_, ce6G₁, hg1m, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; dsimp only
    rw [pairVar_eq_pairSecondMoment_sub_sq hP₁ hP₂ h𝒢 hf 0, pairSecondMoment_def,
      ce6_integral_P0 _ zero_le_one fun q ↦ by
        rw [abs_sq, ← sq_abs]; nlinarith [abs_nonneg (f q.1 - f q.2), h𝒢.abs_sub_le_one hf q.1 q.2]]
    rcases hf with rfl | rfl | rfl | rfl
    · rw [hm0_g1]; simp [ce6G₁]; norm_num
    · rw [pairMean_neg, hm0_g1]; simp [ce6G₁]; norm_num
    · rw [hm0_g2]; simp [ce6G₂]; norm_num
    · rw [pairMean_neg, hm0_g2]; simp [ce6G₂]; norm_num
  have hvar1 : (1 / 2 : ℝ) ≤ supStd ce6P₁ ce6P₂ ce6Class 1 ^ 2 := by
    have _ := hP₁ 1; have _ := hP₂ 1
    have hvg2 : pairVar ce6P₁ ce6P₂ 1 ce6G₂ = 1 / 2 := by
      rw [pairVar_eq_pairSecondMoment_sub_sq hP₁ hP₂ h𝒢 hg2m 1, hm1_g2, pairSecondMoment_def]
      simp only [ce6P₁, ce6P₂, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
      have hin : ∀ x : Fin 3 × Bool, ∫ y : Fin 3 × Bool, (ce6G₂ x - ce6G₂ y) ^ 2 ∂
          ((Measure.dirac (2 : Fin 3)).prod
            (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)) =
          1 / 2 * (ce6G₂ x - 1 / 2) ^ 2 + 1 / 2 * (ce6G₂ x - -1 / 2) ^ 2 := fun x ↦ by
        rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
            nlinarith [abs_nonneg (ce6G₂ x - ce6G₂ y), h𝒢.abs_sub_le_one hg2m x y]))]
        simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac, ce6G₂, ↓reduceIte,
          Bool.false_eq_true]; ring
      rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          nlinarith [abs_nonneg (ce6G₂ q.1 - ce6G₂ q.2), h𝒢.abs_sub_le_one hg2m q.1 q.2]))]
      simp only [hin]
      rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun ⟨_, b⟩ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          cases b <;> simp [ce6G₂] <;> norm_num))]
      simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac, ce6G₂, ↓reduceIte,
        Bool.false_eq_true]; norm_num
    have hle := le_csSup (hb_var 1) ⟨ce6G₂, hg2m, hvg2⟩
    rw [supStd_def, Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hle)]; exact hle
  exact ⟨hm0_g1, hD0, hD1, hgap, by linarith⟩

private noncomputable def ce6C : ℝ := proposedExploreConst 2 (suboptGap ce6P₁ ce6P₂ ce6Class 0)

private lemma ce6C_nonneg : 0 ≤ ce6C := by
  have hgap := ce6_metrics.2.2.2.1
  have hpos : 0 < suboptGap ce6P₁ ce6P₂ ce6Class 0 := by linarith
  have h2lt := (proposedExploreConst_ge (K := 2) (by norm_num) hpos le_rfl le_rfl).2.1
  change 2 < ce6C at h2lt; linarith

private noncomputable def ce6P : Measure (CanonSpace 2 (Fin 3 × Bool)) :=
  canonMeas ce6C ce6C_nonneg ce6P₁ ce6P₂
private lemma isProbabilityMeasure_ce6P : IsProbabilityMeasure ce6P :=
  isProbabilityMeasure_canonMeas ce6C_nonneg ce6_class_and_prob.2.2.1 ce6_class_and_prob.2.2.2
private lemma isProbabilityMeasure_canon_ce6P :
    IsProbabilityMeasure (canonMeas ce6C ce6C_nonneg ce6P₁ ce6P₂) :=
  isProbabilityMeasure_ce6P
private noncomputable def ce6δAct : ℕ → CanonSpace 2 (Fin 3 × Bool) → Fin 2 :=
  canonSel (fun _ ↦ ce6G₁)
private noncomputable def ce6Pred : ℕ → Fin 2 → CanonSpace 2 (Fin 3 × Bool) → Fin 3 × Bool → ℝ :=
  canonPred (fun _ ↦ ce6G₁)
private noncomputable def ce6WAct : ℕ → CanonSpace 2 (Fin 3 × Bool) → ℝ :=
  wealthProcess ce6δAct ce6Pred (onsBetPred ce6δAct ce6Pred canonX₁ canonX₂) canonX₁ canonX₂
private noncomputable def ce6M : ℕ → CanonSpace 2 (Fin 3 × Bool) → ℝ := fun t ω ↦
  Real.sqrt (ce6WAct t ω) / ((1247 / 1200 : ℝ) ^ t * (5 / 4 : ℝ) ^ (sourceCount ce6δAct 1 t ω))

private lemma ce6_cnt1_prob_tendsto_zero :
    Tendsto (fun t : ℕ ↦
      ce6P.real {ω | (1 / 1000 : ℝ) * (t : ℝ) < (sourceCount ce6δAct 1 t ω : ℝ)})
      atTop (𝓝 0) := by
  obtain ⟨h𝒢, _, hP₁, hP₂⟩ := ce6_class_and_prob
  obtain ⟨hm0_g1, _, hD1, hgap, _⟩ := ce6_metrics
  let ℱ := canonFiltration 2 (Fin 3 × Bool)
  have _ : IsProbabilityMeasure ce6P := isProbabilityMeasure_ce6P
  have _ : IsProbabilityMeasure (canonMeas ce6C ce6C_nonneg ce6P₁ ce6P₂) :=
    isProbabilityMeasure_canon_ce6P
  have hSrc := isConditionalPairedSource_canon (gPred := fun _ ↦ ce6G₁) ce6C_nonneg hP₁ hP₂
    fun _ ↦ Measurable.of_discrete
  have hpred := isPredStrategy_canonPred (gPred := (fun _ : Fin 2 ↦ ce6G₁)) ℱ h𝒢
    fun _ ↦ Set.mem_insert _ _
  have hPol := isVanishingGreedyPolicy_canon (gPred := fun _ ↦ ce6G₁) ce6C_nonneg hP₁ hP₂ h𝒢
    fun _ ↦ Set.mem_insert _ _
  let c₁ : ℝ := 2560 / (1 / 100 : ℝ) ^ 2
  have hmis_sum : Summable fun s : ℕ ↦ ce6P.real {ω | ∃ k : Fin 2, k ≠ 0 ∧
      sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 0 s ω ≤
        sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ k s ω} := by
    let N₀ : ℕ := Nat.floor (exploreThresholdT1 2 c₁ ce6C) + 1
    let C_sub : ℝ := 1 / (1 - Real.exp (-((1 / 100 : ℝ) ^ 2 / 32))) + 2
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((summable_nat_add_iff N₀).mpr
        ((((Real.summable_one_div_nat_pow (p := 4)).mpr (by decide)).mul_left 2).add
          (((Real.summable_one_div_nat_pow (p := 5)).mpr (by decide)).mul_left (C_sub + 2))))
    set s : ℕ := n + N₀
    have hs : exploreThresholdT1 2 c₁ ce6C < (s : ℝ) := by
      dsimp only [s, N₀]; push_cast
      linarith [Nat.lt_floor_add_one (exploreThresholdT1 2 c₁ ce6C), show (0 : ℝ) ≤ n by positivity]
    have hsC : ce6C + 1 < (s : ℝ) :=
      lt_of_le_of_lt (by rw [exploreThresholdT1_def]; exact le_max_left _ _) hs
    have hs_pos : (0 : ℝ) < s := by linarith [ce6C_nonneg]
    have hC_ge : (2 : ℝ) * (c₁ + 40 * (2 : ℝ)) +
        4 * (2 : ℝ) * Real.sqrt (5 * (2 : ℝ) * (c₁ + 20 * (2 : ℝ))) ≤ ce6C := by
      dsimp only [ce6C, c₁]; rw [hgap, proposedExploreConst_def]; norm_num
    have hsub_ev : {ω | ∃ k : Fin 2, k ≠ 0 ∧
        sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 0 s ω ≤
          sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ k s ω} ⊆
        {ω | sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 0 s ω ≤
            ((39 / 200 : ℝ) : WithBot ℝ)} ∪
        {ω | ((39 / 200 : ℝ) : WithBot ℝ) ≤
            sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 1 s ω} := by
      rintro ω ⟨k, hk, hle⟩; have hk1 : k = 1 := by fin_cases k <;> simp_all
      subst hk1; rcases le_total (sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 0 s ω)
        ((39 / 200 : ℝ) : WithBot ℝ) with h0 | h0
      exacts [Or.inl h0, Or.inr (h0.trans hle)]
    have hup1 : ce6P.real {ω | ((39 / 200 : ℝ) : WithBot ℝ) ≤
        sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 1 s ω} ≤ C_sub * (1 / (s : ℝ) ^ 5) := by
      have h := subopt_empiricalMean_upper_tail (by norm_num) hSrc hP₁ hP₂ h𝒢 hpred hPol 1
        (r := 1 / 100) (by norm_num) (c₁ := c₁) (by dsimp only [c₁]; norm_num) hC_ge hs
      rw [hD1, show (19 / 100 + (1 / 100) / 2 : ℝ) = 39 / 200 by norm_num] at h
      exact h.trans_eq (by dsimp only [C_sub]; ring)
    have hlow0 : ce6P.real {ω | sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 0 s ω ≤
        ((39 / 200 : ℝ) : WithBot ℝ)} ≤ 2 * (1 / (s : ℝ) ^ 4) + 2 * (1 / (s : ℝ) ^ 5) := by
      let F : ℕ → CanonSpace 2 (Fin 3 × Bool) → (Fin 3 × Bool) × (Fin 3 × Bool) → ℝ :=
        fun _ _ p ↦ (1 / 5 : ℝ) - (ce6G₁ p.1 - ce6G₁ p.2)
      have _ := hP₁ 0; have _ := hP₂ 0
      obtain ⟨hE_sup, hE_int⟩ := hSrc.supermartingale_indicator_exp_hoeffding hP₁ hP₂ 0 (F := F)
        (B := 2) (w := 2) (θ := 1 / 200) (fun _ ↦ Measurable.of_discrete.comp measurable_snd)
        (fun _ _ p ↦ by dsimp only [F]; linarith [abs_sub (1 / 5 : ℝ) (ce6G₁ p.1 - ce6G₁ p.2),
          h𝒢.abs_sub_le_one (Set.mem_insert _ _) p.1 p.2])
        (fun i ω p₁ p₂ ↦ by
          rw [show F i ω p₁ - F i ω p₂ = (ce6G₁ p₂.1 - ce6G₁ p₂.2) - (ce6G₁ p₁.1 - ce6G₁ p₁.2) by
            dsimp only [F]; ring]
          linarith [abs_sub (ce6G₁ p₂.1 - ce6G₁ p₂.2) (ce6G₁ p₁.1 - ce6G₁ p₁.2),
            h𝒢.abs_sub_le_one (Set.mem_insert _ _) p₁.1 p₁.2,
            h𝒢.abs_sub_le_one (Set.mem_insert _ _) p₂.1 p₂.2])
        (fun _ _ ↦ by
          have hint_g : Integrable (fun p : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
              ce6G₁ p.1 - ce6G₁ p.2) ((ce6P₁ 0).prod (ce6P₂ 0)) :=
            Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
              (ae_of_all _ fun p ↦ by
                simpa only [Real.norm_eq_abs] using h𝒢.abs_sub_le_one (Set.mem_insert _ _) p.1 p.2)
          dsimp only [F]
          rw [integral_sub (integrable_const _) hint_g, integral_const, probReal_univ, smul_eq_mul,
            one_mul, ← pairMean_eq_integral_prod hP₁ hP₂ h𝒢 (Set.mem_insert _ _) 0,
            hm0_g1, sub_self])
        (by norm_num)
      let E : ℕ → CanonSpace 2 (Fin 3 × Bool) → ℝ := fun n ω ↦ Real.exp
        ((1 / 200 : ℝ) * (∑ i ∈ Finset.range n,
          if ce6δAct i ω = 0 then F i ω (canonX₁ i 0 ω, canonX₂ i 0 ω) else 0) -
          ((1 / 200 : ℝ) ^ 2 * (2 : ℝ) ^ 2 / 8) *
            (∑ i ∈ Finset.range n, if ce6δAct i ω = 0 then (1 : ℝ) else 0))
      let m₀ : ℕ := Nat.ceil (c₁ * Real.log s)
      let Am : ℕ → Set (CanonSpace 2 (Fin 3 × Bool)) := fun m ↦
        {ω | sourceCount ce6δAct 0 s ω = m ∧
          sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 0 s ω ≤ ((39 / 200 : ℝ) : WithBot ℝ)}
      have hterm : ∀ m ∈ Finset.Icc m₀ s, ce6P.real (Am m) ≤ 1 / (s : ℝ) ^ 5 := fun m hm_mem ↦ by
        have hm_ge : c₁ * Real.log s ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm_mem).1)
        have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith [ce6C_nonneg])
        have hm_pos : 0 < m := by
          have hm_r : (0 : ℝ) < (m : ℝ) :=
            lt_of_lt_of_le (by dsimp only [c₁]; positivity) hm_ge
          exact_mod_cast hm_r
        have hsub_m : Am m ⊆ {ω | (s : ℝ) ^ 5 ≤ E s ω} := by
          rintro ω ⟨hcnt, hle⟩
          rw [sourceEmpiricalMean_eq_coe_of_pos (hcnt ▸ hm_pos), hcnt, WithBot.coe_le_coe,
            div_le_iff₀ (by exact_mod_cast hm_pos)] at hle
          have hcnt' : (∑ i ∈ Finset.range s, if ce6δAct i ω = 0 then (1 : ℝ) else 0) = m := by
            rw [← hcnt, sourceCount_def, Nat.cast_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
          have hsum_F : (∑ i ∈ Finset.range s,
              if ce6δAct i ω = 0 then F i ω (canonX₁ i 0 ω, canonX₂ i 0 ω) else 0) =
              (m : ℝ) * (1 / 5) - ∑ i ∈ Finset.range s,
                if ce6δAct i ω = 0 then roundDiff ce6Pred canonX₁ canonX₂ i 0 ω else 0 := by
            rw [← hcnt', Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              dsimp only [F]; rw [roundDiff_def, ce6Pred, canonPred_apply, canonPred_apply]
              split_ifs <;> ring
          change (s : ℝ) ^ 5 ≤ E s ω; dsimp only [E]
          rw [← Real.rpow_natCast (s : ℝ) 5, Real.rpow_def_of_pos hs_pos, mul_comm, Real.exp_le_exp,
            hcnt', hsum_F]
          have hm_ge' : (25600000 : ℝ) * Real.log s ≤ (m : ℝ) := by
            dsimp only [c₁] at hm_ge; linarith
          push_cast; linarith
        have hmk : (s : ℝ) ^ 5 * ce6P.real {ω | (s : ℝ) ^ 5 ≤ E s ω} ≤ 1 :=
          (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (hE_sup.integrable s) ((s : ℝ) ^ 5)).trans (hE_int s)
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub_m) (by positivity)).trans hmk
      have hsub_u : {ω | sourceEmpiricalMean ce6δAct ce6Pred canonX₁ canonX₂ 0 s ω ≤
          ((39 / 200 : ℝ) : WithBot ℝ)} ⊆ (⋃ m ∈ Finset.Icc m₀ s, Am m) ∪
            {ω | (sourceCount ce6δAct 0 s ω : ℝ) < c₁ * Real.log s} := fun ω hle ↦ by
        by_cases hlt : (sourceCount ce6δAct 0 s ω : ℝ) < c₁ * Real.log s
        · exact Or.inr hlt
        · exact Or.inl (Set.mem_biUnion
            (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (not_lt.mp hlt), sourceCount_le ce6δAct 0 s ω⟩)
            ⟨rfl, hle⟩)
      have hu_le : ce6P.real (⋃ m ∈ Finset.Icc m₀ s, Am m) ≤ 2 * (1 / (s : ℝ) ^ 4) := by
        have hc : ((Finset.Icc m₀ s).card : ℝ) ≤ (s : ℝ) + 1 := by
          exact_mod_cast (show (Finset.Icc m₀ s).card ≤ s + 1 by rw [Nat.card_Icc]; omega)
        calc ce6P.real (⋃ m ∈ Finset.Icc m₀ s, Am m)
            ≤ ∑ m ∈ Finset.Icc m₀ s, ce6P.real (Am m) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc m₀ s, (1 / (s : ℝ) ^ 5) := Finset.sum_le_sum hterm
          _ = ((Finset.Icc m₀ s).card : ℝ) * (1 / (s : ℝ) ^ 5) := by simp
          _ ≤ (2 * (s : ℝ)) * (1 / (s : ℝ) ^ 5) := by gcongr; linarith [ce6C_nonneg]
          _ = 2 * (1 / (s : ℝ) ^ 4) := by field_simp [hs_pos.ne']
      exact ((measureReal_mono hsub_u).trans (measureReal_union_le _ _)).trans
        (add_le_add hu_le ((sourceCount_lt_log_le (by norm_num) hSrc hPol
          (by dsimp only [c₁]; positivity) hC_ge 0 hs).trans_eq (by ring)))
    exact ((measureReal_mono hsub_ev).trans (measureReal_union_le _ _)).trans
      (by simp only [one_div] at hup1 hlow0 ⊢; linarith)
  obtain ⟨hfreq1, _⟩ := ae_tendsto_subopt_sourceCount_div_zero ce6C_nonneg hSrc hPol hpred hmis_sum
  have hnorm : ∀ t ω, ‖(sourceCount ce6δAct 1 t ω : ℝ) / (t : ℝ)‖ ≤ 1 := fun t ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    by_cases ht0 : t = 0
    · simp [ht0]
    · rw [div_le_one (by exact_mod_cast (by omega : 0 < t))]
      exact Nat.cast_le.mpr (sourceCount_le ce6δAct 1 t ω)
  have hm_int : ∀ t : ℕ, Integrable (fun ω ↦ (sourceCount ce6δAct 1 t ω : ℝ) / (t : ℝ)) ce6P :=
    fun t ↦ Integrable.of_bound (((measurable_from_top.comp
      ((measurable_sourceCount hSrc 1 t).mono (ℱ.le t) le_rfl)).div_const _).aestronglyMeasurable)
      1 (ae_of_all _ (hnorm t))
  have hdom : Tendsto (fun t : ℕ ↦
      ∫ ω, (sourceCount ce6δAct 1 t ω : ℝ) / (t : ℝ) ∂ce6P) atTop (𝓝 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun t ↦ (hm_int t).aestronglyMeasurable) (integrable_const 1)
      (fun t ↦ ae_of_all _ (hnorm t)) (hfreq1 1 (by decide))
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ measureReal_nonneg⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩) (by simpa using hdom.const_mul 1000)
  have hsub : {ω | (1 / 1000 : ℝ) * (t : ℝ) < (sourceCount ce6δAct 1 t ω : ℝ)} ⊆
      {ω | (1 / 1000 : ℝ) ≤ (sourceCount ce6δAct 1 t ω : ℝ) / (t : ℝ)} :=
    fun _ hω ↦ (le_div_iff₀ (show (0 : ℝ) < t by exact_mod_cast (by omega : 0 < t))).mpr hω.le
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ce6P)
    (ae_of_all _ fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (hm_int t) (1 / 1000 : ℝ)
  have hmono := measureReal_mono (μ := ce6P) hsub; linarith

private lemma ce6_supermartingale :
    Supermartingale ce6M (canonFiltration 2 (Fin 3 × Bool)) ce6P ∧
      ∀ t ω, 0 ≤ ce6M t ω := by
  obtain ⟨h𝒢, _, hP₁, hP₂⟩ := ce6_class_and_prob
  let ℱ := canonFiltration 2 (Fin 3 × Bool)
  have _ : IsProbabilityMeasure ce6P := isProbabilityMeasure_ce6P
  have _ : IsProbabilityMeasure (canonMeas ce6C ce6C_nonneg ce6P₁ ce6P₂) :=
    isProbabilityMeasure_canon_ce6P
  have hSrc := isConditionalPairedSource_canon (gPred := fun _ ↦ ce6G₁) ce6C_nonneg hP₁ hP₂
    fun _ ↦ Measurable.of_discrete
  have hpred := isPredStrategy_canonPred (gPred := (fun _ : Fin 2 ↦ ce6G₁)) ℱ h𝒢
    fun _ ↦ Set.mem_insert _ _
  have hW_nn : ∀ t ω, 0 ≤ ce6WAct t ω := fun t ω ↦
    wealthProcess_nonneg h𝒢 ce6δAct hpred (isBetStrategy_onsBetPred hSrc hpred) canonX₁ canonX₂ t ω
  have hM_nn : ∀ t ω, 0 ≤ ce6M t ω := fun _ _ ↦ div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hM_meas : ∀ t, Measurable[ℱ t] (ce6M t) := fun t ↦
    (stronglyAdapted_wealthProcess hSrc hpred
      (isBetStrategy_onsBetPred hSrc hpred) t).measurable.sqrt.div
      (measurable_const.mul (Measurable.comp (mβ := inferInstance)
        (g := fun n : ℕ ↦ (5 / 4 : ℝ) ^ n) Measurable.of_discrete
        (measurable_sourceCount hSrc 1 t)))
  have hM_bdd : ∀ t ω, ce6M t ω ≤ (3 / 2 : ℝ) ^ t := fun t ω ↦ by
    have hW_le : ce6WAct t ω ≤ (3 / 2 : ℝ) ^ t := by
      induction t with
      | zero => simp [ce6WAct]
      | succ t ih =>
        dsimp only [ce6WAct]; rw [wealthProcess_succ, pow_succ]
        have hf : 1 + onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω *
            selectedDiff ce6δAct ce6Pred canonX₁ canonX₂ t ω ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
          one_add_onsBet_mul_mem_Icc (v := fun s ↦ selectedDiff ce6δAct ce6Pred canonX₁ canonX₂ s ω)
            (t := t) (selectedDiff_mem_Icc h𝒢 ce6δAct hpred canonX₁ canonX₂ t ω)
        exact mul_le_mul ih hf.2 (by linarith [hf.1]) (by positivity)
    have hden : (1 : ℝ) ≤ (1247 / 1200 : ℝ) ^ t * (5 / 4 : ℝ) ^ (sourceCount ce6δAct 1 t ω) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    calc ce6M t ω ≤ Real.sqrt (ce6WAct t ω) := div_le_self (Real.sqrt_nonneg _) hden
      _ ≤ Real.sqrt ((3 / 2 : ℝ) ^ t) := Real.sqrt_le_sqrt hW_le
      _ ≤ (3 / 2 : ℝ) ^ t := by
          nth_rw 2 [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (3 / 2) ^ t)]
          exact Real.sqrt_le_sqrt
            (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := t)])
  refine ⟨supermartingale_nat (fun t ↦ (hM_meas t).stronglyMeasurable)
    (fun t ↦ Integrable.of_bound (((hM_meas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable)
      ((3 / 2 : ℝ) ^ t) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hM_nn t ω)]; exact hM_bdd t ω)) fun t ↦ ?_, hM_nn⟩
  let R : CanonSpace 2 (Fin 3 × Bool) → ℝ := fun ω ↦
    Real.sqrt (1 + onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω *
        selectedDiff ce6δAct ce6Pred canonX₁ canonX₂ t ω) /
      ((1247 / 1200 : ℝ) * if ce6δAct t ω = 1 then 5 / 4 else 1)
  have hMR : ce6M (t + 1) = ce6M t * R := by
    ext ω; dsimp only [ce6M, R, Pi.mul_apply]
    have hW_succ : ce6WAct (t + 1) ω = ce6WAct t ω *
        (1 + onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω *
          selectedDiff ce6δAct ce6Pred canonX₁ canonX₂ t ω) :=
      wealthProcess_succ ..
    rw [hW_succ, Real.sqrt_mul (hW_nn t ω), sourceCount_succ, pow_succ, pow_add,
      show (5 / 4 : ℝ) ^ (if ce6δAct t ω = 1 then 1 else 0) =
        if ce6δAct t ω = 1 then 5 / 4 else 1 by split_ifs <;> norm_num]; ring
  have hR_bdd : ∀ ω, |R ω| ≤ 2 := fun ω ↦ by
    dsimp only [R]; rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity))]
    have hf : 1 + onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω *
        selectedDiff ce6δAct ce6Pred canonX₁ canonX₂ t ω ≤ 3 / 2 :=
      (one_add_onsBet_mul_mem_Icc (v := fun s ↦ selectedDiff ce6δAct ce6Pred canonX₁ canonX₂ s ω)
        (t := t) (selectedDiff_mem_Icc h𝒢 ce6δAct hpred canonX₁ canonX₂ t ω)).2
    calc Real.sqrt (1 + _) / _ ≤ Real.sqrt (1 + _) :=
          div_le_self (Real.sqrt_nonneg _) (by split_ifs <;> norm_num)
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR_meas : Measurable[ℱ (t + 1)] R :=
    ((measurable_const.add (((isBetStrategy_onsBetPred hSrc hpred t).1.measurable.mono
      (ℱ.mono (Nat.le_succ t)) le_rfl).mul (measurable_selectedDiff hSrc hpred t))).sqrt).div
      (measurable_const.mul (Measurable.ite (hSrc.measurableSet_selection t 1)
        measurable_const measurable_const))
  have hR_int : Integrable R ce6P :=
    Integrable.of_bound ((hR_meas.stronglyMeasurable.mono (ℱ.le (t + 1))).aestronglyMeasurable) 2
      (ae_of_all _ hR_bdd)
  have hMR_int : Integrable (ce6M t * R) ce6P :=
    Integrable.of_bound ((((hM_meas t).mono (ℱ.le t) le_rfl).mul
      (hR_meas.mono (ℱ.le (t + 1)) le_rfl)).aestronglyMeasurable) ((3 / 2 : ℝ) ^ t * 2)
      (ae_of_all _ fun ω ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nn t ω)]
        exact mul_le_mul (hM_bdd t ω) (hR_bdd ω) (abs_nonneg _) (by positivity))
  let F : Fin 2 → CanonSpace 2 (Fin 3 × Bool) → (Fin 3 × Bool) × (Fin 3 × Bool) → ℝ :=
    fun k ω q ↦ Real.sqrt (1 + onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω *
        (ce6G₁ q.1 - ce6G₁ q.2)) /
      ((1247 / 1200 : ℝ) * if k = 1 then 5 / 4 else 1)
  have hF_m : ∀ k, @Measurable (CanonSpace 2 (Fin 3 × Bool) × ((Fin 3 × Bool) × (Fin 3 × Bool)))
      ℝ ((ℱ t).prod inferInstance) _ (F k).uncurry := fun k ↦
    ((((isBetStrategy_onsBetPred hSrc hpred t).1.measurable.comp measurable_fst).mul
      (Measurable.comp (g := fun q : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ ce6G₁ q.1 - ce6G₁ q.2)
        Measurable.of_discrete measurable_snd)).const_add 1).sqrt.div_const _
  have hF_bdd : ∀ k ω q, |F k ω q| ≤ 2 := fun k ω q ↦ by
    dsimp only [F]; rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity))]
    have hprod : |onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω *
        (ce6G₁ q.1 - ce6G₁ q.2)| ≤ 1 / 2 := by
      have hb : |onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω| ≤ 1 / 2 :=
        abs_onsBet_le_half (fun s ↦ selectedDiff ce6δAct ce6Pred canonX₁ canonX₂ s ω) t
      have hg : |ce6G₁ q.1 - ce6G₁ q.2| ≤ 1 := h𝒢.abs_sub_le_one (Set.mem_insert _ _) q.1 q.2
      rw [abs_mul]; nlinarith [abs_nonneg (onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω),
        abs_nonneg (ce6G₁ q.1 - ce6G₁ q.2)]
    calc Real.sqrt (1 + _) / _ ≤ Real.sqrt (1 + _) :=
          div_le_self (Real.sqrt_nonneg _) (by split_ifs <;> norm_num)
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith [(abs_le.mp hprod).2])
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq_bdd : ∀ ω (q : (Fin 3 × Bool) × (Fin 3 × Bool)),
      |Real.sqrt (1 + onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω *
        (ce6G₁ q.1 - ce6G₁ q.2))| ≤ 3 :=
    fun ω q ↦ by
      have h1 := hF_bdd 0 ω q; dsimp only [F] at h1
      simp only [zero_ne_one, ↓reduceIte, mul_one, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 1247 / 1200)] at h1
      rw [div_le_iff₀ (by norm_num)] at h1; linarith
  have hF_mean0 : ∀ ω, ∫ q, F 0 ω q ∂((ce6P₁ 0).prod (ce6P₂ 0)) ≤ 1 := fun ω ↦ by
    have _ := hP₁ 0; have _ := hP₂ 0
    dsimp only [F]; simp only [zero_ne_one, ↓reduceIte, mul_one]
    rw [integral_div, div_le_one (by norm_num), ce6_integral_P0 _ (by norm_num) (hsq_bdd ω)]
    set lam := onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω
    have hlam : lam ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := onsBet_mem_Icc _ t
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [ce6G₁, ↓reduceIte, h10, sub_self, mul_zero, add_zero, Real.sqrt_one]
    have hp : Real.sqrt (1 + lam * (1 / 2 - -1 / 2)) ≤ 1 + lam / 2 - lam ^ 2 / 12 := by
      convert sqrt_one_add_le_quad hlam using 2; ring
    have hm : Real.sqrt (1 + lam * (-1 / 2 - 1 / 2)) ≤ 1 - lam / 2 - lam ^ 2 / 12 := by
      convert sqrt_one_add_le_quad (⟨by linarith [hlam.2], by linarith [hlam.1]⟩ :
        -lam ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) using 2 <;> ring
    have hest : 3 / 5 * (2 / 5 * 1 + 3 / 5 * Real.sqrt (1 + lam * (1 / 2 - -1 / 2))) +
        2 / 5 * (2 / 5 * Real.sqrt (1 + lam * (-1 / 2 - 1 / 2)) + 3 / 5 * 1) ≤
        3 / 5 * (2 / 5 * 1 + 3 / 5 * (1 + lam / 2 - lam ^ 2 / 12)) +
        2 / 5 * (2 / 5 * (1 - lam / 2 - lam ^ 2 / 12) + 3 / 5 * 1) := by gcongr
    have hq : 0 ≤ 13 / 300 * (lam - 1 / 2) ^ 2 + 17 / 300 * (1 / 2 - lam) := by
      nlinarith [sq_nonneg (lam - 1 / 2), hlam.2]
    linarith [show (1247 / 1200 : ℝ) - (3 / 5 * (2 / 5 * 1 + 3 / 5 * (1 + lam / 2 - lam ^ 2 / 12)) +
      2 / 5 * (2 / 5 * (1 - lam / 2 - lam ^ 2 / 12) + 3 / 5 * 1)) =
      13 / 300 * (lam - 1 / 2) ^ 2 + 17 / 300 * (1 / 2 - lam) by ring]
  have hF_mean1 : ∀ ω, ∫ q, F 1 ω q ∂((ce6P₁ 1).prod (ce6P₂ 1)) ≤ 1 := fun ω ↦ by
    have _ := hP₁ 1; have _ := hP₂ 1
    dsimp only [F]; simp only [↓reduceIte]; rw [integral_div, div_le_one (by norm_num)]
    set lam := onsBetPred ce6δAct ce6Pred canonX₁ canonX₂ t ω
    have hlam : lam ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := onsBet_mem_Icc _ t
    have hin : ∀ x : Fin 3 × Bool, ∫ y : Fin 3 × Bool, Real.sqrt (1 + lam * (ce6G₁ x - ce6G₁ y))
        ∂(ce6P₂ 1) = Real.sqrt (1 + lam * (ce6G₁ x - 31 / 100)) := fun x ↦ by
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [ce6P₂, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
      rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 3
        (ae_of_all _ fun y ↦ hsq_bdd ω (x, y)))]
      simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac, ce6G₁, h20, h21,
        ↓reduceIte, smul_eq_mul]
      ring
    rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 3
      (ae_of_all _ (hsq_bdd ω)))]
    simp only [hin, ce6P₁, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
    rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 3
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; simpa [ce6G₁] using hsq_bdd ω (x, (2, false))))]
    simp only [ProbabilityTheory.integral_bernoulliMeasure, integral_dirac, ce6G₁, ↓reduceIte,
      smul_eq_mul]
    rw [show (1 / 2 : ℝ) * Real.sqrt (1 + lam * (1 / 2 - 31 / 100)) +
      (1 - 1 / 2) * Real.sqrt (1 + lam * (1 / 2 - 31 / 100)) =
      Real.sqrt (1 + lam * (1 / 2 - 31 / 100)) by ring]
    exact (Real.sqrt_le_sqrt (by nlinarith [hlam.1, hlam.2])).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1247 / 1200 : ℝ) * (5 / 4)))
  let Rk : Fin 2 → CanonSpace 2 (Fin 3 × Bool) → ℝ := fun k ↦
    {ω | ce6δAct t ω = k}.indicator (fun ω ↦ F k ω (canonX₁ t k ω, canonX₂ t k ω))
  have hR_split : R = Rk 0 + Rk 1 := by
    ext ω; dsimp only [R, Rk, F, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h0 : ce6δAct t ω = 0
    · simp [h0, selectedDiff_def, roundDiff_def, ce6Pred, canonPred_apply]
    · have h1 : ce6δAct t ω = 1 := Fin.ext (by omega)
      simp [h1, selectedDiff_def, roundDiff_def, ce6Pred, canonPred_apply]
  have hRk_int : ∀ k : Fin 2, Integrable (Rk k) ce6P := fun k ↦
    Integrable.of_bound (((((((isBetStrategy_onsBetPred hSrc hpred t).1.measurable.mono (ℱ.le t)
      le_rfl).mul (Measurable.comp (g := fun q : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
          ce6G₁ q.1 - ce6G₁ q.2) Measurable.of_discrete
        ((hSrc.measurable_pair t k).mono (ℱ.le (t + 1)) le_rfl))).const_add 1).sqrt.div_const
      _).indicator (ℱ.le (t + 1) _ (hSrc.measurableSet_selection t k))).aestronglyMeasurable) 2
      (ae_of_all _ fun ω ↦ by
        dsimp only [Rk]; rw [Real.norm_eq_abs]; by_cases h : ce6δAct t ω = k
        · rw [Set.indicator_of_mem h]; exact hF_bdd k ω _
        · rw [Set.indicator_of_notMem h, abs_zero]; norm_num)
  have hsum1 : ce6P[{ω | ce6δAct t ω = 0}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] +
      ce6P[{ω | ce6δAct t ω = 1}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[ce6P] fun _ ↦ 1 := by
    have h1 : ({ω | ce6δAct t ω = 0}.indicator (fun _ ↦ (1 : ℝ)) +
        {ω | ce6δAct t ω = 1}.indicator (fun _ ↦ (1 : ℝ))) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp only [Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h0 : ce6δAct t ω = 0
      · simp [h0]
      · have h1 : ce6δAct t ω = 1 := Fin.ext (by omega)
        simp [h1]
    filter_upwards [condExp_add
      ((integrable_const (1 : ℝ)).indicator (ℱ.le (t + 1) _ (hSrc.measurableSet_selection t 0)))
      ((integrable_const (1 : ℝ)).indicator (ℱ.le (t + 1) _ (hSrc.measurableSet_selection t 1)))
      (ℱ t)] with ω hadd
    simp only [Pi.add_apply]
    change ce6P[{ω' | ce6δAct t ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) +
      {ω' | ce6δAct t ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω =
      ce6P[{ω' | ce6δAct t ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω +
      ce6P[{ω' | ce6δAct t ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω at hadd
    rw [← hadd, h1, condExp_const (ℱ.le t) (1 : ℝ)]
  have hR_le1 : ce6P[R | ℱ t] ≤ᵐ[ce6P] fun _ ↦ 1 := by
    rw [hR_split]
    filter_upwards [condExp_add (hRk_int 0) (hRk_int 1) (ℱ t),
      hSrc.condExp_indicator_prod_ae_eq hP₁ hP₂ t 0 (hF_m 0) (hF_bdd 0),
      hSrc.condExp_indicator_prod_ae_eq hP₁ hP₂ t 1 (hF_m 1) (hF_bdd 1),
      condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω :
        ∀ᵐ ω ∂ce6P, 0 ≤ {ω' | ce6δAct t ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) ω),
      condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω :
        ∀ᵐ ω ∂ce6P, 0 ≤ {ω' | ce6δAct t ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ω),
      hsum1] with ω hadd hc0 hc1 hp0 hp1 hs1
    simp only [Pi.add_apply] at hadd hs1 ⊢
    change ce6P[Rk 0 | ℱ t] ω = ce6P[{ω' | ce6δAct t ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω *
      ∫ p, F 0 ω p ∂((ce6P₁ 0).prod (ce6P₂ 0)) at hc0
    change ce6P[Rk 1 | ℱ t] ω = ce6P[{ω' | ce6δAct t ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω *
      ∫ p, F 1 ω p ∂((ce6P₁ 1).prod (ce6P₂ 1)) at hc1
    rw [hadd, hc0, hc1]
    have hp0' : 0 ≤ ce6P[{ω' | ce6δAct t ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω := hp0
    have hp1' : 0 ≤ ce6P[{ω' | ce6δAct t ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω := hp1
    have hm0 := mul_le_mul_of_nonneg_left (hF_mean0 ω) hp0'
    have hm1 := mul_le_mul_of_nonneg_left (hF_mean1 ω) hp1'
    linarith
  rw [hMR]
  filter_upwards
    [condExp_mul_of_stronglyMeasurable_left (hM_meas t).stronglyMeasurable hMR_int hR_int,
      hR_le1] with ω hmul hr1
  rw [hmul, Pi.mul_apply]; exact (mul_le_mul_of_nonneg_left hr1 (hM_nn t ω)).trans_eq (mul_one _)

/-- Counterexample showing that neither the finite-level nor the asymptotic expected stopping-time
comparison between active ONS testing (`asn2tStoppingTime`) and a passive ONS test on a suboptimal
source holds universally under the paper's standing assumptions: on a genuine 2-source instance
with `aStar = 0 ≠ 1`, `D^{(1)} > 0`, positive sub-optimality gap `r = 1 / 100`, passive constant
selector `δPass ≡ 1`, variance ordering `supStd ... aStar ^ 2 ≤ supStd ... 1 ^ 2`, and zero
population pseudo-regret (`ce6G₁` attains `pairMean = discrepancy` on both sources),
both `𝔼[τ_passive(α)] + B * (log (1 / α)) ^ (2 / 3) < 𝔼[τ_active(α)]` (for every `B : ℝ`) and
`𝔼[τ_passive(α)] + c * log (1 / α) < 𝔼[τ_active(α)]` (for a constant `c > 0`, refuting the
asymptotic `log (1 / α)`-normalized ratio inequality) hold eventually as `α → 0⁺`. -/
theorem counterexample_corollary_comparison_expected_stopping_time :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (P₁ P₂ : Fin 2 → Measure (Fin 3 × Bool)) (𝒢 : Set (Fin 3 × Bool → ℝ))
      (δAct δPass : ℕ → Ω → Fin 2) (pred : ℕ → Fin 2 → Ω → Fin 3 × Bool → ℝ)
      (X₁ X₂ : ℕ → Fin 2 → Ω → Fin 3 × Bool) (aStar : Fin 2)
      (gStar : Fin 3 × Bool → ℝ) (C : ℝ),
      IsProbabilityMeasure P ∧ (∀ k, IsProbabilityMeasure (P₁ k)) ∧
      (∀ k, IsProbabilityMeasure (P₂ k)) ∧ GlobalAlt P₁ P₂ ∧
      IsBoundedTestClass 𝒢 ∧ IsSymmetricTestClass 𝒢 ∧
      IsConditionalPairedSource P ℱ P₁ P₂ δAct X₁ X₂ ∧
      IsConditionalPairedSource P ℱ P₁ P₂ δPass X₁ X₂ ∧
      IsPredStrategy ℱ 𝒢 pred ∧
      C = proposedExploreConst 2 (suboptGap P₁ P₂ 𝒢 aStar) ∧
      IsVanishingGreedyPolicy P ℱ δAct pred X₁ X₂ C ∧
      IsWitnessFunc P₁ P₂ 𝒢 aStar gStar ∧ IsOptimalSource P₁ P₂ 𝒢 aStar ∧
      0 < discrepancy P₁ P₂ 𝒢 aStar ∧ 0 < suboptGap P₁ P₂ 𝒢 aStar ∧
      aStar ≠ 1 ∧ 0 < discrepancy P₁ P₂ 𝒢 1 ∧ (∀ s ω, δPass s ω = 1) ∧
      supStd P₁ P₂ 𝒢 aStar ^ 2 ≤ supStd P₁ P₂ 𝒢 1 ^ 2 ∧
      (∀ B : ℝ, ∀ᶠ α in 𝓝[>] (0 : ℝ),
        ∫⁻ ω, ENat.toENNReal
          (asn2tStoppingTime (wealthProcess δPass pred
            (onsBetPred δPass pred X₁ X₂) X₁ X₂) α ω) ∂P +
          ENNReal.ofReal (B * Real.log (1 / α) ^ (2 / 3 : ℝ)) <
        ∫⁻ ω, ENat.toENNReal
          (asn2tStoppingTime (wealthProcess δAct pred
            (onsBetPred δAct pred X₁ X₂) X₁ X₂) α ω) ∂P) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ α in 𝓝[>] (0 : ℝ),
        ∫⁻ ω, ENat.toENNReal
          (asn2tStoppingTime (wealthProcess δPass pred
            (onsBetPred δPass pred X₁ X₂) X₁ X₂) α ω) ∂P +
          ENNReal.ofReal (c * Real.log (1 / α)) <
        ∫⁻ ω, ENat.toENNReal
          (asn2tStoppingTime (wealthProcess δAct pred
            (onsBetPred δAct pred X₁ X₂) X₁ X₂) α ω) ∂P) := by
  obtain ⟨h𝒢, hSym, hP₁, hP₂⟩ := ce6_class_and_prob
  obtain ⟨hm0_g1, hD0, hD1, hgap, hvar⟩ := ce6_metrics
  obtain ⟨hM_sup, hM_nn⟩ := ce6_supermartingale
  let ℱ := canonFiltration 2 (Fin 3 × Bool)
  let δPass : ℕ → CanonSpace 2 (Fin 3 × Bool) → Fin 2 := fun _ _ ↦ 1
  have _ : IsProbabilityMeasure ce6P := isProbabilityMeasure_canonMeas ce6C_nonneg hP₁ hP₂
  have hSrcAct := isConditionalPairedSource_canon (gPred := fun _ ↦ ce6G₁) ce6C_nonneg hP₁ hP₂
    fun _ ↦ Measurable.of_discrete
  have hSrcPass := isConditionalPairedSource_const ce6C_nonneg hP₁ hP₂ (1 : Fin 2)
  have hpred := isPredStrategy_canonPred (gPred := (fun _ : Fin 2 ↦ ce6G₁)) ℱ h𝒢
    fun _ ↦ Set.mem_insert _ _
  have hPol := isVanishingGreedyPolicy_canon (gPred := fun _ ↦ ce6G₁) ce6C_nonneg hP₁ hP₂ h𝒢
    fun _ ↦ Set.mem_insert _ _
  have hPass_diff : ∀ᵐ ω ∂ce6P, ∀ s,
      selectedDiff δPass ce6Pred canonX₁ canonX₂ s ω = 19 / 100 := by
    have _ := hP₁ 1; have _ := hP₂ 1
    have hSm : MeasurableSet (((({(0 : Fin 3)} : Set (Fin 3)) ×ˢ (Set.univ : Set Bool)) ×ˢ
        (({(2 : Fin 3)} : Set (Fin 3)) ×ˢ (Set.univ : Set Bool)))) :=
      ((measurableSet_singleton (0 : Fin 3)).prod MeasurableSet.univ).prod
        ((measurableSet_singleton (2 : Fin 3)).prod MeasurableSet.univ)
    have hsupp : ((ce6P₁ 1).prod (ce6P₂ 1))
        ((({(0 : Fin 3)} : Set (Fin 3)) ×ˢ (Set.univ : Set Bool)) ×ˢ
         (({(2 : Fin 3)} : Set (Fin 3)) ×ˢ (Set.univ : Set Bool)))ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hSm]
      simp only [ce6P₁, ce6P₂, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
        Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.mem_singleton_iff, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply,
        measure_univ, mul_one]
    filter_upwards [ae_canonPair_mem ce6C_nonneg hP₁ hP₂ 1 hSm hsupp] with ω hmem s
    have h1 := (hmem s).1; have h2 := (hmem s).2
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at h1 h2
    simp [selectedDiff_def, roundDiff_def, δPass, ce6Pred, canonPred_apply, ce6G₁, h1, h2]
    norm_num
  have hlin : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ∫⁻ ω, ENat.toENNReal
        (asn2tStoppingTime (wealthProcess δPass ce6Pred
          (onsBetPred δPass ce6Pred canonX₁ canonX₂) canonX₁ canonX₂) α ω) ∂ce6P +
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (1 / α)) <
      ∫⁻ ω, ENat.toENNReal
        (asn2tStoppingTime (wealthProcess ce6δAct ce6Pred
          (onsBetPred ce6δAct ce6Pred canonX₁ canonX₂) canonX₁ canonX₂) α ω) ∂ce6P := by
    obtain ⟨T_cnt, hT_cnt⟩ :=
      Metric.tendsto_atTop.mp ce6_cnt1_prob_tendsto_zero (1 / 200) (by norm_num)
    let L : ℝ := max 1000 ((T_cnt : ℝ) + 2)
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (inv_pos.mpr (Real.exp_pos L))) fun α hα ↦ ?_
    dsimp only [Set.mem_ofPred_eq]
    have h1α : Real.exp L < 1 / α :=
      (lt_one_div hα.1 (Real.exp_pos L)).mp (by simpa [one_div] using hα.2)
    have hu_gt : L < Real.log (1 / α) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos L) h1α
    set u : ℝ := Real.log (1 / α)
    have hu1000 : 1000 < u := lt_of_le_of_lt (le_max_left _ _) hu_gt
    have hPass_ub : ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime
        (wealthProcess δPass ce6Pred (onsBetPred δPass ce6Pred canonX₁ canonX₂) canonX₁ canonX₂)
        α ω) ∂ce6P ≤ ENNReal.ofReal (12 * u + 3) := by
      let tp : ℕ := Nat.ceil (12 * u) + 2
      have hlog219 : (19 / 219 : ℝ) ≤ Real.log (219 / 200) := by
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 219 / 200),
          show (1 : ℝ) - (219 / 200)⁻¹ = 19 / 219 by norm_num]
      have htau_le : ∀ᵐ ω ∂ce6P, asn2tStoppingTime (wealthProcess δPass ce6Pred
          (onsBetPred δPass ce6Pred canonX₁ canonX₂) canonX₁ canonX₂) α ω ≤ (tp : WithTop ℕ) := by
        filter_upwards [hPass_diff] with ω hω
        refine hittingAfter_le_iff.mpr ⟨tp, ⟨by omega, le_rfl⟩, ?_⟩
        rw [wealthProcess_onsBetPred_eq_onsWealth,
          show (fun s ↦ selectedDiff δPass ce6Pred canonX₁ canonX₂ s ω) = fun _ ↦ (19 / 100 : ℝ)
            from funext hω]
        refine le_trans ?_ (onsWealth_const_nineteen_hundredths_ge (by omega : 2 ≤ tp))
        have hceil : 12 * u ≤ (tp - 2 : ℕ) := by
          rw [show tp - 2 = Nat.ceil (12 * u) by omega]; exact Nat.le_ceil _
        rw [← Real.exp_log (one_div_pos.mpr hα.1),
          ← Real.rpow_natCast (219 / 200 : ℝ) (tp - 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 219 / 200), mul_comm,
          show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
            rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num, ← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul hceil hlog219 (by norm_num) (by linarith), Real.log_two_lt_d9]
      calc ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime _ α ω) ∂ce6P
          ≤ ∫⁻ _ω, (tp : ℝ≥0∞) ∂ce6P := lintegral_mono_ae <|
              htau_le.mono fun _ hω ↦ (ENat.toENNReal_mono hω).trans_eq (ENat.toENNReal_coe tp)
        _ = (tp : ℝ≥0∞) := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (12 * u + 3) := by
            rw [← ENNReal.ofReal_natCast]; refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [tp]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 12 * u)]
    let ta : ℕ := Nat.floor ((25 / 2 : ℝ) * u)
    have hta_ge_T : T_cnt ≤ ta := Nat.le_floor <| by
      linarith [lt_of_le_of_lt (le_max_right 1000 ((T_cnt : ℝ) + 2)) hu_gt]
    let thr : ℝ := Real.exp ((7 / 1000 : ℝ) * u)
    have hville_lt : ce6P.real {ω | ∃ s : ℕ, 1 ≤ s ∧ thr ≤ ce6M s ω} ≤ 1 / 200 := by
      have hville := ville_inequality hM_sup (fun t ↦ ae_of_all _ (hM_nn t))
        (Real.exp_pos ((7 / 1000 : ℝ) * u))
      rw [show ∫ ω, ce6M 0 ω ∂ce6P = 1 by simp [ce6M, ce6WAct, probReal_univ],
        one_div, ← Real.exp_neg] at hville
      refine hville.trans ((Real.exp_le_exp.mpr (by linarith : -((7 / 1000 : ℝ) * u) ≤ -7)).trans
        ?_)
      rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.exp_neg,
        show ((7 : ℕ) : ℝ) = (7 : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        ((by norm_num : (200 : ℝ) ≤ (5 / 2 : ℝ) ^ 7).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7))
    have hcnt_lt : ce6P.real {ω | (1 / 1000 : ℝ) * (ta : ℝ) < (sourceCount ce6δAct 1 ta ω : ℝ)} ≤
        1 / 200 := by
      have hd := hT_cnt ta hta_ge_T
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd; exact hd.le
    have hstop_le : ce6P.real {ω | asn2tStoppingTime ce6WAct α ω ≤ (ta : WithTop ℕ)} ≤ 1 / 100 := by
      have hsub : {ω | asn2tStoppingTime ce6WAct α ω ≤ (ta : WithTop ℕ)} ⊆
          {ω | (1 / 1000 : ℝ) * (ta : ℝ) < (sourceCount ce6δAct 1 ta ω : ℝ)} ∪
            {ω | ∃ s : ℕ, 1 ≤ s ∧ thr ≤ ce6M s ω} := fun ω hle ↦ by
        by_cases hc : (1 / 1000 : ℝ) * (ta : ℝ) < (sourceCount ce6δAct 1 ta ω : ℝ)
        · exact Or.inl hc
        · refine Or.inr ?_
          obtain ⟨s, ⟨hs1, hsta⟩, hWs⟩ := hittingAfter_le_iff.mp hle
          refine ⟨s, hs1, ?_⟩
          have hcnt_s : (sourceCount ce6δAct 1 s ω : ℝ) ≤ (1 / 1000 : ℝ) * (ta : ℝ) :=
            (Nat.cast_le.mpr (monotone_sourceCount ce6δAct 1 ω hsta)).trans (not_lt.mp hc)
          have hden : (1247 / 1200 : ℝ) ^ s * (5 / 4 : ℝ) ^ (sourceCount ce6δAct 1 s ω) ≤
              Real.exp ((493 / 1000 : ℝ) * u) := by
            have h1200 : (1247 / 1200 : ℝ) ≤ Real.exp (47 / 1200) := by
              linarith [Real.add_one_le_exp (47 / 1200 : ℝ)]
            have hb1 : (1247 / 1200 : ℝ) ^ s ≤ Real.exp ((47 / 1200 : ℝ) * (ta : ℝ)) :=
              (pow_le_pow_left₀ (by norm_num) h1200 s).trans ((Real.exp_nat_mul _ s).symm.trans_le
                (Real.exp_le_exp.mpr (by nlinarith [show (s : ℝ) ≤ ta by exact_mod_cast hsta])))
            have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
              linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
            have hb2 : (5 / 4 : ℝ) ^ (sourceCount ce6δAct 1 s ω) ≤
                Real.exp ((1 / 4 : ℝ) * ((1 / 1000 : ℝ) * (ta : ℝ))) :=
              (pow_le_pow_left₀ (by norm_num) h54 _).trans ((Real.exp_nat_mul _ _).symm.trans_le
                (Real.exp_le_exp.mpr (by nlinarith)))
            have hta_fl := Nat.floor_le (by linarith : 0 ≤ (25 / 2 : ℝ) * u)
            calc (1247 / 1200 : ℝ) ^ s * (5 / 4 : ℝ) ^ (sourceCount ce6δAct 1 s ω)
                ≤ Real.exp ((47 / 1200 : ℝ) * (ta : ℝ)) *
                    Real.exp ((1 / 4 : ℝ) * ((1 / 1000 : ℝ) * (ta : ℝ))) :=
                  mul_le_mul hb1 hb2 (by positivity) (Real.exp_pos _).le
              _ = Real.exp ((473 / 12000 : ℝ) * (ta : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp ((493 / 1000 : ℝ) * u) := Real.exp_le_exp.mpr (by nlinarith)
          have hsqrt_ge : Real.exp ((1 / 2 : ℝ) * u) ≤ Real.sqrt (ce6WAct s ω) := by
            rw [show Real.exp ((1 / 2 : ℝ) * u) = Real.sqrt (1 / α) by
              rw [Real.sqrt_eq_rpow, ← Real.exp_log (one_div_pos.mpr hα.1), ← Real.exp_mul,
                mul_comm]]
            exact Real.sqrt_le_sqrt hWs
          dsimp only [ce6M, thr]; rw [le_div_iff₀ (by positivity)]
          calc Real.exp ((7 / 1000 : ℝ) * u) *
                ((1247 / 1200 : ℝ) ^ s * (5 / 4 : ℝ) ^ (sourceCount ce6δAct 1 s ω))
              ≤ Real.exp ((7 / 1000 : ℝ) * u) * Real.exp ((493 / 1000 : ℝ) * u) :=
                mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
            _ = Real.exp ((1 / 2 : ℝ) * u) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.sqrt (ce6WAct s ω) := hsqrt_ge
      have hmu := (measureReal_mono hsub (measure_ne_top ce6P _)).trans (measureReal_union_le _ _)
      linarith
    have hle_m : MeasurableSet {ω | asn2tStoppingTime ce6WAct α ω ≤ (ta : WithTop ℕ)} :=
      ℱ.le ta _ ((isStoppingTime_asn2tStoppingTime
        ((stronglyAdapted_wealthProcess hSrcAct hpred
          (isBetStrategy_onsBetPred hSrcAct hpred)).adapted) α) ta)
    have hcomp : {ω | (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω} =
        {ω | asn2tStoppingTime ce6WAct α ω ≤ (ta : WithTop ℕ)}ᶜ := by ext ω; simp [not_le]
    have hgt_ge :
        (99 / 100 : ℝ) ≤ ce6P.real {ω | (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω} := by
      rw [hcomp, probReal_compl_eq_one_sub hle_m]; linarith
    have hAct_lb : ENNReal.ofReal ((99 / 100 : ℝ) * (ta : ℝ)) ≤
        ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime ce6WAct α ω) ∂ce6P := by
      have hE_m : MeasurableSet {ω | (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω} :=
        hcomp ▸ hle_m.compl
      calc ENNReal.ofReal ((99 / 100 : ℝ) * (ta : ℝ))
          = (ta : ℝ≥0∞) * ENNReal.ofReal (99 / 100) := by
            rw [mul_comm, ENNReal.ofReal_mul (Nat.cast_nonneg ta), ENNReal.ofReal_natCast]
        _ ≤ (ta : ℝ≥0∞) * ce6P {ω | (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω} := by
            gcongr
            rw [← MeasureTheory.ofReal_measureReal
              (s := {ω | (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω})]
            exact ENNReal.ofReal_le_ofReal hgt_ge
        _ = ∫⁻ ω, (ta : ℝ≥0∞) *
              ({ω' | (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω'}.indicator
                (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂ce6P := by
            rw [lintegral_const_mul _ (measurable_const.indicator hE_m),
              ← lintegral_indicator_one hE_m]; rfl
        _ ≤ ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime ce6WAct α ω) ∂ce6P := lintegral_mono fun ω ↦ by
            by_cases hω : (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω
            · have hm : ω ∈ {ω' | (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω'} := hω
              rw [Set.indicator_of_mem hm, mul_one]
              exact (ENat.toENNReal_coe ta).symm.trans_le (ENat.toENNReal_mono hω.le)
            · have hnm : ω ∉ {ω' | (ta : WithTop ℕ) < asn2tStoppingTime ce6WAct α ω'} := hω
              rw [Set.indicator_of_notMem hnm, mul_zero]; positivity
    have hta_gt : (25 / 2 : ℝ) * u - 1 < (ta : ℝ) := by
      have h := Nat.lt_floor_add_one ((25 / 2 : ℝ) * u)
      change (25 / 2 : ℝ) * u < (ta : ℝ) + 1 at h; linarith
    have hta_pos : 0 < (99 / 100 : ℝ) * (ta : ℝ) := by nlinarith
    calc ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime (wealthProcess δPass ce6Pred
          (onsBetPred δPass ce6Pred canonX₁ canonX₂) canonX₁ canonX₂) α ω) ∂ce6P +
        ENNReal.ofReal ((1 / 4 : ℝ) * u)
        ≤ ENNReal.ofReal (12 * u + 3) + ENNReal.ofReal ((1 / 4 : ℝ) * u) :=
          add_le_add hPass_ub le_rfl
      _ < ENNReal.ofReal ((99 / 100 : ℝ) * (ta : ℝ)) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          exact (ENNReal.ofReal_lt_ofReal_iff hta_pos).mpr (by linarith)
      _ ≤ ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime ce6WAct α ω) ∂ce6P := hAct_lb
  refine ⟨CanonSpace 2 (Fin 3 × Bool), inferInstance, ce6P, ℱ, ce6P₁, ce6P₂, ce6Class, ce6δAct,
    δPass, ce6Pred, canonX₁, canonX₂, 0, ce6G₁, ce6C, inferInstance, hP₁, hP₂,
    globalAlt_of_discrepancy_pos h𝒢 ⟨0, by linarith⟩, h𝒢, hSym, hSrcAct, hSrcPass, hpred, rfl,
    hPol, ⟨Set.mem_insert _ _, hm0_g1.trans hD0.symm⟩,
    fun k ↦ by fin_cases k <;> simp [hD0, hD1]; norm_num, by linarith, by linarith, by decide,
    by linarith, fun _ _ ↦ rfl, hvar, fun B ↦ ?_, ⟨1 / 4, by norm_num, hlin⟩⟩
  let LB : ℝ := max 1 ((4 * (|B| + 1)) ^ 3)
  filter_upwards [hlin, Ioo_mem_nhdsGT (inv_pos.mpr (Real.exp_pos LB))] with α hα_lin hα
  have h1α : Real.exp LB < 1 / α :=
    (lt_one_div hα.1 (Real.exp_pos LB)).mp (by simpa [one_div] using hα.2)
  have hu_gt : LB < Real.log (1 / α) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos LB) h1α
  set u : ℝ := Real.log (1 / α)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hu_gt.le)
  have h23_nn : 0 ≤ u ^ (2 / 3 : ℝ) := Real.rpow_nonneg hu_pos.le _
  have hB_le : B * u ^ (2 / 3 : ℝ) ≤ (1 / 4 : ℝ) * u := by
    have hB_pow : (4 * (|B| + 1)) ^ 3 ≤ u := (le_max_right _ _).trans hu_gt.le
    have h13 : 4 * (|B| + 1) ≤ u ^ (1 / 3 : ℝ) := by
      have hpow : ((4 * (|B| + 1)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ u ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hB_pow) (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at hpow
    calc B * u ^ (2 / 3 : ℝ) ≤ |B| * u ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self B) h23_nn
      _ ≤ (1 / 4 : ℝ) * u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) h23_nn
      _ = (1 / 4 : ℝ) * (u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * u := by
          rw [← Real.rpow_add hu_pos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  exact lt_of_le_of_lt (add_le_add_right (ENNReal.ofReal_le_ofReal hB_le) _) hα_lin

end Counterexample6

end Papers.arxiv_2512_22403

end
