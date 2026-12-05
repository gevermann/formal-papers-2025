/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.Consistency

import PaperLib.Probability.Percolation.BernoulliProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2505_23273.Optimality

/-!
# Statistical Consistency Witness and Counterexample (`Theorem 3.2`)

This module formalizes the joint-hypothesis domain witness for the repaired asymptotic consistency
theorem (`Theorem 3.2`, `\label{consistency}`), the compiling genuine-carrier counterexample for
Erratum #8 (`IP2025.tex`, lines 571–591, 735–743, 774), and the
Section 3 unit-vector sensing-design scaling constraints (lines 549–553, 575–578):

1. `exists_joint_witness_consistency`: constructs an explicit sequence of probability spaces,
   i.i.d. symmetric Rademacher noise variables (`K = 1`), unit-norm stable designs, inlier moment
   bounds, uniform signal-norm lower bound `c₀ ≤ ‖x₀ n‖`, regularization scaling, and global
   minimizers satisfying all hypotheses of `tendsto_measureReal_min_norm_gt_mul_rate_zero`.
2. `not_consistency_without_norm_lower_bound`: refutes the standard $O_{\mathbb{P}}(r_n)$
   guarantee when `c₀ ≤ ‖x₀ n‖` is omitted, even when `x₀ n ≠ 0` and all remaining assumptions
   hold.
3. Unit-vector design scaling constraints (`mul_le_one_of_isStableDesign_of_norm_eq_one`,
   `dim_le_one_of_isStableDesign_of_norm_eq_one`,
   `mul_le_one_of_isInlierMomentLowerBound_of_norm_eq_one`): prove `(p : ℝ) * C₁ ≤ 1`,
   `p ≤ 1` when `1 / 2 < C₁`, and `(p : ℝ) * C₂ ≤ 1` whenever `∀ i, ‖a i‖ = 1`.

## Main declarations

* `Papers.«arxiv-2505.23273».exists_joint_witness_consistency`
* `Papers.«arxiv-2505.23273».not_consistency_without_norm_lower_bound`
* `Papers.«arxiv-2505.23273».mul_le_one_of_isStableDesign_of_norm_eq_one`
* `Papers.«arxiv-2505.23273».dim_le_one_of_isStableDesign_of_norm_eq_one`
* `Papers.«arxiv-2505.23273».mul_le_one_of_isInlierMomentLowerBound_of_norm_eq_one`

## Source correspondence

Anchored to `IP2025.tex` (Section 3, lines 549–591, 735–743, 774):

* `\label{cond-ai-c1c2}` & line 553: `mul_le_one_of_isStableDesign_of_norm_eq_one`,
  `dim_le_one_of_isStableDesign_of_norm_eq_one`.
* `\label{cond-ai-c2}` & line 553: `mul_le_one_of_isInlierMomentLowerBound_of_norm_eq_one`.
* `\label{consistency}` & `\label{explanation-con-lambda}`: `exists_joint_witness_consistency`,
  `not_consistency_without_norm_lower_bound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2505_23273

section ConsistencyWitnesses

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def rademacherMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  bernoulliHomMeasure (Fin n) halfUnit

private instance instIsProbRademacher (n : ℕ) :
    IsProbabilityMeasure (rademacherMeasure n) :=
  instIsProbabilityMeasureBernoulliHomMeasure (Fin n) halfUnit

private def rademacherVal (b : Bool) : ℝ := if b then 1 else -1

private def rademacherSign (n : ℕ) (i : Fin n) (ω : Fin n → Bool) : ℝ :=
  rademacherVal (ω i)

private lemma abs_rademacherSign (n : ℕ) (i : Fin n) (ω : Fin n → Bool) :
    |rademacherSign n i ω| = 1 := by
  dsimp [rademacherSign, rademacherVal]
  cases ω i <;> norm_num

private lemma sq_rademacherSign (n : ℕ) (i : Fin n) (ω : Fin n → Bool) :
    rademacherSign n i ω ^ 2 = 1 := by
  dsimp [rademacherSign, rademacherVal]
  cases ω i <;> norm_num

private lemma measurable_boolFun (f : Bool → ℝ) : Measurable f := fun _ _ ↦
  (Set.toFinite _).measurableSet

private lemma measurable_rademacherFun {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    Measurable f := fun _ _ ↦ by
  rw [measurableSpace_pi_bool_eq_top]
  trivial

private lemma measurable_rademacherSign (n : ℕ) (i : Fin n) :
    Measurable (rademacherSign n i) :=
  measurable_rademacherFun _

private lemma iIndepFun_rademacherSign (n : ℕ) :
    iIndepFun (rademacherSign n) (rademacherMeasure n) := by
  have h0 : iIndepFun (fun i (ω : Fin n → Bool) ↦ ω i) (rademacherMeasure n) :=
    iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ halfUnit)
  exact h0.comp (fun _ ↦ rademacherVal) fun _ ↦ measurable_boolFun _

private lemma map_rademacherSign (n : ℕ) (i : Fin n) :
    (rademacherMeasure n).map (rademacherSign n i) = bernoulliMeasure (1 : ℝ) (-1) halfUnit := by
  have h0 : (rademacherMeasure n).map (fun ω : Fin n → Bool ↦ ω i) =
      bernoulliMeasure true false halfUnit :=
    map_eval_bernoulliProdMeasure (fun _ ↦ halfUnit) i
  have hcomp : rademacherSign n i = rademacherVal ∘ fun ω : Fin n → Bool ↦ ω i := rfl
  have hval_t : rademacherVal true = (1 : ℝ) := by norm_num [rademacherVal]
  have hval_f : rademacherVal false = (-1 : ℝ) := by norm_num [rademacherVal]
  rw [hcomp, ← Measure.map_map (measurable_boolFun _) (measurable_pi_apply i), h0,
    map_bernoulliMeasure, hval_t, hval_f]

private lemma identDistrib_rademacherSign (n : ℕ) (hn : 0 < n) (i : Fin n) :
    IdentDistrib (rademacherSign n i) (rademacherSign n ⟨0, hn⟩)
      (rademacherMeasure n) (rademacherMeasure n) :=
  ⟨(measurable_rademacherSign n i).aemeasurable,
   (measurable_rademacherSign n ⟨0, hn⟩).aemeasurable,
   by rw [map_rademacherSign, map_rademacherSign]⟩

private lemma identDistrib_neg_rademacherSign (n : ℕ) (i : Fin n) :
    IdentDistrib (rademacherSign n i) (-rademacherSign n i)
      (rademacherMeasure n) (rademacherMeasure n) := by
  refine ⟨(measurable_rademacherSign n i).aemeasurable,
    (measurable_rademacherFun _).aemeasurable, ?_⟩
  have h0 : (rademacherMeasure n).map (fun ω : Fin n → Bool ↦ ω i) =
      bernoulliMeasure true false halfUnit :=
    map_eval_bernoulliProdMeasure (fun _ ↦ halfUnit) i
  have hcomp : -rademacherSign n i = (fun b ↦ -rademacherVal b) ∘ fun ω : Fin n → Bool ↦ ω i := rfl
  rw [map_rademacherSign, hcomp,
    ← Measure.map_map (measurable_boolFun _) (measurable_pi_apply i), h0, map_bernoulliMeasure]
  have hneg_t : -rademacherVal true = (-1 : ℝ) := by norm_num [rademacherVal]
  have hneg_f : -rademacherVal false = (1 : ℝ) := by norm_num [rademacherVal]
  rw [hneg_t, hneg_f, bernoulliMeasure_def, bernoulliMeasure_def]
  have hsym : unitInterval.symm halfUnit = halfUnit := by
    ext; norm_num [halfUnit]
  rw [hsym, add_comm]

private lemma hasSubexponentialMGF_abs_rademacherSign (n : ℕ) (hn : 0 < n) :
    TauCeti.Probability.HasSubexponentialMGF
      (fun ω ↦ |rademacherSign n ⟨0, hn⟩ ω|) 1 (rademacherMeasure n) := by
  have hconst : (fun ω ↦ |rademacherSign n ⟨0, hn⟩ ω|) = fun _ ↦ (1 : ℝ) :=
    funext fun ω ↦ abs_rademacherSign n ⟨0, hn⟩ ω
  rw [hconst]
  refine ⟨by norm_num, integrable_const 1, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · simp [integral_const, probReal_univ]
  · simp only [mgf, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero,
      Real.exp_zero]
    exact Real.one_le_exp (by positivity)

private lemma integral_abs_rademacherSign (n : ℕ) (hn : 0 < n) :
    ∫ ω, |rademacherSign n ⟨0, hn⟩ ω| ∂(rademacherMeasure n) = 1 := by
  have hconst : (fun ω ↦ |rademacherSign n ⟨0, hn⟩ ω|) = fun _ ↦ (1 : ℝ) :=
    funext fun ω ↦ abs_rademacherSign n ⟨0, hn⟩ ω
  rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_rademacherSign (n : ℕ) (i : Fin n) :
    ∫ ω, rademacherSign n i ω ∂(rademacherMeasure n) = 0 := by
  have h0 : (rademacherMeasure n).map (fun ω : Fin n → Bool ↦ ω i) =
      bernoulliMeasure true false halfUnit :=
    map_eval_bernoulliProdMeasure (fun _ ↦ halfUnit) i
  have hcomp : rademacherSign n i = fun ω ↦ rademacherVal (ω i) := rfl
  rw [hcomp, ← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_boolFun _).aestronglyMeasurable, h0, integral_bernoulliMeasure]
  norm_num [halfUnit, rademacherVal]

private lemma rademacher_integral_add (n : ℕ) (f g : (Fin n → Bool) → ℝ) :
    ∫ ω, (f ω + g ω) ∂(rademacherMeasure n) =
      (∫ ω, f ω ∂(rademacherMeasure n)) + ∫ ω, g ω ∂(rademacherMeasure n) :=
  integral_add Integrable.of_finite Integrable.of_finite

private lemma rademacher_integral_sub (n : ℕ) (f g : (Fin n → Bool) → ℝ) :
    ∫ ω, (f ω - g ω) ∂(rademacherMeasure n) =
      (∫ ω, f ω ∂(rademacherMeasure n)) - ∫ ω, g ω ∂(rademacherMeasure n) :=
  integral_sub Integrable.of_finite Integrable.of_finite

private lemma rademacher_integral_const_mul (n : ℕ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    ∫ ω, c * f ω ∂(rademacherMeasure n) = c * ∫ ω, f ω ∂(rademacherMeasure n) :=
  integral_const_mul c f

private def rademacherPartialSum (n : ℕ) (s : Finset (Fin n)) (ω : Fin n → Bool) : ℝ :=
  ∑ i ∈ s, rademacherSign n i ω

private lemma indepFun_rademacherPartialSum {n : ℕ} {s : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ s) :
    IndepFun (rademacherPartialSum n s) (rademacherSign n j) (rademacherMeasure n) := by
  have h0 := (iIndepFun_rademacherSign n).indepFun_finset s {j}
    (Finset.disjoint_singleton_right.2 hj) (measurable_rademacherSign n)
  have hφ : Measurable (fun f : s → ℝ ↦ ∑ i : s, f i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hψ : Measurable (fun g : ({j} : Finset (Fin n)) → ℝ ↦
      g ⟨j, Finset.mem_singleton_self j⟩) :=
    measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset (Fin n)))
  have h1 := h0.comp hφ hψ
  convert h1 using 1
  · ext ω
    exact (Finset.sum_coe_sort s (fun i ↦ rademacherSign n i ω)).symm
  · rfl

private lemma integral_rademacherPartialSum_sq (n : ℕ) (s : Finset (Fin n)) :
    ∫ ω, rademacherPartialSum n s ω ^ 2 ∂(rademacherMeasure n) = (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rademacherPartialSum]
  | @insert j s hj ih =>
    have hsplit : ∀ ω, rademacherPartialSum n (insert j s) ω ^ 2 =
        (rademacherPartialSum n s ω ^ 2 +
          2 * (rademacherPartialSum n s ω * rademacherSign n j ω)) + 1 := fun ω ↦ by
      have hsum : rademacherPartialSum n (insert j s) ω =
          rademacherSign n j ω + rademacherPartialSum n s ω := by
        simp [rademacherPartialSum, Finset.sum_insert hj]
      rw [hsum]
      nlinarith [sq_rademacherSign n j ω]
    simp_rw [hsplit]
    have hprod : ∫ ω, rademacherPartialSum n s ω * rademacherSign n j ω
        ∂(rademacherMeasure n) = 0 := by
      have hI := indepFun_rademacherPartialSum hj
      rw [hI.integral_fun_mul_eq_mul_integral
        Integrable.of_finite.aestronglyMeasurable
        Integrable.of_finite.aestronglyMeasurable,
        integral_rademacherSign, mul_zero]
    rw [rademacher_integral_add, rademacher_integral_add, rademacher_integral_const_mul,
      hprod, mul_zero, add_zero, ih, integral_const, probReal_univ, smul_eq_mul, one_mul,
      Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]

private lemma integral_rademacherPartialSum_pow4_le (n : ℕ) (s : Finset (Fin n)) :
    ∫ ω, rademacherPartialSum n s ω ^ 4 ∂(rademacherMeasure n) ≤ 3 * (s.card : ℝ) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rademacherPartialSum]
  | @insert j s hj ih =>
    have hsplit : ∀ ω, rademacherPartialSum n (insert j s) ω ^ 4 =
        ((rademacherPartialSum n s ω ^ 4 +
          4 * (rademacherPartialSum n s ω ^ 3 * rademacherSign n j ω)) +
        (6 * rademacherPartialSum n s ω ^ 2 +
          4 * (rademacherPartialSum n s ω * rademacherSign n j ω))) + 1 := fun ω ↦ by
      have hsum : rademacherPartialSum n (insert j s) ω =
          rademacherSign n j ω + rademacherPartialSum n s ω := by
        simp [rademacherPartialSum, Finset.sum_insert hj]
      have hx2 := sq_rademacherSign n j ω
      rw [hsum]
      calc (rademacherSign n j ω + rademacherPartialSum n s ω) ^ 4
          = rademacherPartialSum n s ω ^ 4 +
              4 * (rademacherPartialSum n s ω ^ 3 * rademacherSign n j ω) +
              6 * rademacherPartialSum n s ω ^ 2 * rademacherSign n j ω ^ 2 +
              4 * (rademacherPartialSum n s ω * rademacherSign n j ω) *
                rademacherSign n j ω ^ 2 +
              (rademacherSign n j ω ^ 2) ^ 2 := by ring
        _ = ((rademacherPartialSum n s ω ^ 4 +
              4 * (rademacherPartialSum n s ω ^ 3 * rademacherSign n j ω)) +
            (6 * rademacherPartialSum n s ω ^ 2 +
              4 * (rademacherPartialSum n s ω * rademacherSign n j ω))) + 1 := by
            rw [hx2]; ring
    simp_rw [hsplit]
    have hI := indepFun_rademacherPartialSum hj
    have hI3 : IndepFun (fun ω ↦ rademacherPartialSum n s ω ^ 3) (rademacherSign n j)
        (rademacherMeasure n) :=
      hI.comp (measurable_id.pow_const 3) measurable_id
    have hprod1 : ∫ ω, rademacherPartialSum n s ω * rademacherSign n j ω
        ∂(rademacherMeasure n) = 0 := by
      rw [hI.integral_fun_mul_eq_mul_integral
        Integrable.of_finite.aestronglyMeasurable
        Integrable.of_finite.aestronglyMeasurable,
        integral_rademacherSign, mul_zero]
    have hprod3 : ∫ ω, rademacherPartialSum n s ω ^ 3 * rademacherSign n j ω
        ∂(rademacherMeasure n) = 0 := by
      rw [hI3.integral_fun_mul_eq_mul_integral
        Integrable.of_finite.aestronglyMeasurable
        Integrable.of_finite.aestronglyMeasurable,
        integral_rademacherSign, mul_zero]
    rw [rademacher_integral_add, rademacher_integral_add, rademacher_integral_add,
      rademacher_integral_add, rademacher_integral_const_mul, rademacher_integral_const_mul,
      rademacher_integral_const_mul, hprod3, hprod1, mul_zero, add_zero, add_zero,
      integral_rademacherPartialSum_sq, integral_const, probReal_univ, smul_eq_mul, one_mul,
      Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    linarith

private lemma rademacher_tail_band_prob_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 8 : ℝ) ≤ (rademacherMeasure n).real
      {ω | (n : ℝ) / 4 ≤ rademacherPartialSum n Finset.univ ω ^ 2 ∧
        rademacherPartialSum n Finset.univ ω ^ 2 ≤ 16 * (n : ℝ)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set S : (Fin n → Bool) → ℝ := rademacherPartialSum n Finset.univ
  set Y : (Fin n → Bool) → ℝ := fun ω ↦ S ω ^ 2
  set A : Set (Fin n → Bool) := {ω | (n : ℝ) / 4 ≤ Y ω}
  set B : Set (Fin n → Bool) := {ω | Y ω ≤ 16 * (n : ℝ)}
  have hA : MeasurableSet A := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hB : MeasurableSet B := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hEY : ∫ ω, Y ω ∂(rademacherMeasure n) = (n : ℝ) := by
    simpa [Y, S] using integral_rademacherPartialSum_sq n Finset.univ
  have hEY2 : ∫ ω, Y ω ^ 2 ∂(rademacherMeasure n) ≤ 3 * (n : ℝ) ^ 2 := by
    have h4 : (fun ω ↦ Y ω ^ 2) = fun ω ↦ S ω ^ 4 := funext fun ω ↦ by dsimp [Y]; ring
    rw [h4]
    simpa [S] using integral_rademacherPartialSum_pow4_le n Finset.univ
  have hAc_le : ∫ ω, Aᶜ.indicator Y ω ∂(rademacherMeasure n) ≤ (n : ℝ) / 4 := by
    calc ∫ ω, Aᶜ.indicator Y ω ∂(rademacherMeasure n)
        ≤ ∫ _ω, ((n : ℝ) / 4) ∂(rademacherMeasure n) := by
          refine integral_mono Integrable.of_finite (integrable_const _) fun ω ↦ ?_
          by_cases hω : ω ∈ Aᶜ
          · have hlt : Y ω < (n : ℝ) / 4 := by simpa [A] using hω
            simpa [Set.indicator_of_mem hω] using hlt.le
          · rw [Set.indicator_of_notMem hω]
            positivity
      _ = (n : ℝ) / 4 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hA_split : ∫ ω, A.indicator Y ω ∂(rademacherMeasure n) +
      ∫ ω, Aᶜ.indicator Y ω ∂(rademacherMeasure n) = (n : ℝ) := by
    rw [← rademacher_integral_add n (A.indicator Y) (Aᶜ.indicator Y)]
    have hsum : (fun ω ↦ A.indicator Y ω + Aᶜ.indicator Y ω) = Y :=
      Set.indicator_self_add_compl A Y
    rw [hsum, hEY]
  have hAY_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ ∫ ω, A.indicator Y ω ∂(rademacherMeasure n) := by
    linarith
  have h_pz : 0 ≤ (16 * (n : ℝ) ^ 2) * (rademacherMeasure n).real A -
      (8 * (n : ℝ)) * (∫ ω, A.indicator Y ω ∂(rademacherMeasure n)) +
      ∫ ω, Y ω ^ 2 ∂(rademacherMeasure n) := by
    have hpt : ∀ ω, (0 : ℝ) ≤ ((16 * (n : ℝ) ^ 2) * A.indicator 1 ω -
        (8 * (n : ℝ)) * A.indicator Y ω) + Y ω ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        nlinarith [sq_nonneg (4 * (n : ℝ) - Y ω)]
      · simp only [Set.indicator_of_notMem hω, mul_zero, sub_zero, zero_add]
        exact sq_nonneg (Y ω)
    have hint := integral_mono (Integrable.of_finite : Integrable (fun _ ↦ (0 : ℝ))
      (rademacherMeasure n)) Integrable.of_finite hpt
    rw [integral_zero, rademacher_integral_add, rademacher_integral_sub,
      rademacher_integral_const_mul, rademacher_integral_const_mul,
      integral_indicator_one hA] at hint
    exact hint
  have hA_prob : (3 / 16 : ℝ) ≤ (rademacherMeasure n).real A := by
    have h1 : 0 ≤ (n : ℝ) ^ 2 * (16 * (rademacherMeasure n).real A - 3) := by
      nlinarith
    have h2 : 0 ≤ 16 * (rademacherMeasure n).real A - 3 :=
      nonneg_of_mul_nonneg_right h1 (sq_pos_of_pos hn_pos)
    linarith
  have hBc_prob : (rademacherMeasure n).real Bᶜ ≤ 1 / 16 := by
    have hpt : ∀ ω, (16 * (n : ℝ)) * Bᶜ.indicator 1 ω ≤ Y ω := fun ω ↦ by
      by_cases hω : ω ∈ Bᶜ
      · have hgt : 16 * (n : ℝ) < Y ω := by simpa [B] using hω
        simpa [Set.indicator_of_mem hω] using hgt.le
      · rw [Set.indicator_of_notMem hω, mul_zero]
        exact sq_nonneg (S ω)
    have hint := integral_mono (Integrable.of_finite (μ := rademacherMeasure n))
      Integrable.of_finite hpt
    rw [rademacher_integral_const_mul, integral_indicator_one hB.compl, hEY] at hint
    have hmul : 0 ≤ (n : ℝ) * (1 - 16 * (rademacherMeasure n).real Bᶜ) := by linarith
    have hpos : 0 ≤ 1 - 16 * (rademacherMeasure n).real Bᶜ :=
      nonneg_of_mul_nonneg_right hmul hn_pos
    linarith
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun ω hω ↦ by
    by_cases hBω : ω ∈ B
    · exact Or.inl ⟨hω, hBω⟩
    · exact Or.inr hBω
  have hunion : (rademacherMeasure n).real A ≤
      (rademacherMeasure n).real (A ∩ B) + (rademacherMeasure n).real Bᶜ :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have heq : A ∩ B = {ω | (n : ℝ) / 4 ≤ rademacherPartialSum n Finset.univ ω ^ 2 ∧
      rademacherPartialSum n Finset.univ ω ^ 2 ≤ 16 * (n : ℝ)} := rfl
  rw [← heq]
  linarith

private lemma isStableDesign_single_one {n : ℕ} (_hn : 1 ≤ n) :
    IsStableDesign (fun _ : Fin n ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1 := by
  refine ⟨zero_le_one, fun u v ↦ ?_⟩
  have hinner : ∀ i : Fin n,
      |⟪u, EuclideanSpace.single 0 1⟫_ℝ * ⟪EuclideanSpace.single 0 1, v⟫_ℝ| = ‖u‖ * ‖v‖ := by
    intro _
    have hu_norm : ‖u‖ = |u 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have hv_norm : ‖v‖ = |v 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    simp [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
      abs_mul, hu_norm, hv_norm]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * (‖u‖ * ‖v‖)) = 1 * ‖u‖ * ‖v‖ := by
    field_simp [hn_ne]
  linarith

private lemma isInlierMomentLowerBound_single_one {n : ℕ} (_hn : 1 ≤ n) {ε : Fin n → ℝ}
    (hε : ∀ i, |ε i| ≤ 6) :
    IsInlierMomentLowerBound (fun _ : Fin n ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (inlierIndices 24 (1 / 4) ε) 1 := by
  refine ⟨zero_lt_one, fun u v ↦ ?_⟩
  have hI : inlierIndices (24 : ℝ) (1 / 4) ε = Finset.univ := by
    ext i
    simp only [mem_inlierIndices, Finset.mem_univ, iff_true]
    linarith [hε i]
  rw [hI]
  have hinner : ∀ i : Fin n,
      (⟪u, EuclideanSpace.single 0 1⟫_ℝ * ⟪EuclideanSpace.single 0 1, v⟫_ℝ) ^ 2 =
        ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    intro _
    have hu_sq : ‖u‖ ^ 2 = u 0 ^ 2 := by simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sq_nonneg _)]
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 := by simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sq_nonneg _)]
    simp [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
      mul_pow, hu_sq, hv_sq]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * (‖u‖ ^ 2 * ‖v‖ ^ 2)) = 1 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    field_simp [hn_ne]
  linarith

private lemma tendsto_log_div_nat_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num) :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop

/-- Full non-vacuous joint-hypothesis witness confirming that ALL design, probability-space,
noise, inlier, uniform signal-norm (`c₀ ≤ ‖x₀ n‖`), minimum-entry, regularization-scaling, and
global-minimizer hypotheses of `Theorem 3.2` (`tendsto_measureReal_min_norm_gt_mul_rate_zero`)
are jointly inhabited for large `n`. -/
theorem exists_joint_witness_consistency :
    ∃ (p : ℕ → ℕ) (α C₁ C₂ ρ₀ c₀ K : ℝ)
      (a : ∀ n, Fin n → EuclideanSpace ℝ (Fin (p n)))
      (P : ∀ n, Measure (Fin n → Bool))
      (hP : ∀ n, IsProbabilityMeasure (P n))
      (ε : ∀ n, Fin n → (Fin n → Bool) → ℝ)
      (lam : ℕ → ℝ) (x₀ : ∀ n, EuclideanSpace ℝ (Fin (p n)))
      (xhat : ∀ n, (Fin n → Bool) → EuclideanSpace ℝ (Fin (p n))),
      (∀ᶠ n in atTop, 1 ≤ p n) ∧
      Tendsto (fun n : ℕ ↦ (p n : ℝ) * Real.log n / (n : ℝ)) atTop (𝓝 0) ∧
      0 < α ∧ 1 / 2 < C₁ ∧ 0 < ρ₀ ∧ ρ₀ < 1 - 1 / (2 * C₁) ∧ 0 < c₀ ∧ 0 < K ∧
      (∀ n i, ‖a n i‖ = 1) ∧
      (∀ᶠ n in atTop, IsStableDesign (a n) C₁) ∧
      (∀ n, iIndepFun (ε n) (P n)) ∧
      (∀ n i, Measurable (ε n i)) ∧
      (∀ n (hn : 0 < n) i, IdentDistrib (ε n i) (ε n ⟨0, hn⟩) (P n) (P n)) ∧
      (∀ n i, IdentDistrib (ε n i) (-ε n i) (P n) (P n)) ∧
      (∀ n (hn : 0 < n),
        @TauCeti.Probability.HasSubexponentialMGF (Fin n → Bool) _
          (fun ω ↦ |ε n ⟨0, hn⟩ ω|) K (P n) (hP n)) ∧
      (∀ᶠ n in atTop, ∀ (hn : 0 < n),
        6 * (P n)[fun ω' ↦ |ε n ⟨0, hn⟩ ω'|] ≤ α * (2 * (1 - ρ₀) * C₁ - 1)) ∧
      (∀ᶠ n in atTop, ∀ ω,
        IsInlierMomentLowerBound (a n) (inlierIndices α ρ₀ (fun i ↦ ε n i ω)) C₂) ∧
      (∀ᶠ n in atTop, 0 < lam n) ∧
      (∀ᶠ n in atTop, c₀ ≤ ‖x₀ n‖) ∧
      (∀ᶠ n in atTop, 2 * statThreshold n (p n) ^ ((1 : ℝ) / 6) ≤ minNonzeroMag (x₀ n)) ∧
      (∀ᶠ n in atTop,
        lam n * (Real.sqrt (l0Norm (x₀ n)) + halfNormPow (x₀ n)) ≤
          (1 / 4) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3)) ∧
      (∀ᶠ n in atTop,
        (Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag (x₀ n)) * ‖x₀ n‖ ^ 2 *
          statThreshold n (p n) ≤ lam n * Real.sqrt (l0Norm (x₀ n))) ∧
      (∀ n ω (x : EuclideanSpace ℝ (Fin (p n))),
        huberPRObjective α (lam n) (a n)
            (fun i ↦ prMeasurement (a n i) (x₀ n) (ε n i ω)) (xhat n ω) ≤
          huberPRObjective α (lam n) (a n)
            (fun i ↦ prMeasurement (a n i) (x₀ n) (ε n i ω)) x) := by
  let a : ∀ n, Fin n → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ EuclideanSpace.single 0 1
  let lam : ℕ → ℝ := fun n ↦
    if 1 ≤ n then (1 / 12) * statThreshold n 1 ^ ((2 : ℝ) / 3) else 1
  have hlam_pos_all : ∀ n : ℕ, 0 < lam n := fun n ↦ by
    dsimp only [lam]
    split_ifs with hn
    · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (statThreshold_pos (p := 1) hn) _)
    · exact zero_lt_one
  let x₀ : ∀ _n : ℕ, EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 4
  let xhat : ∀ n, (Fin n → Bool) → EuclideanSpace ℝ (Fin 1) := fun n ω ↦
    Classical.choose (exists_globalMin_huberPRObjective (by norm_num : (0 : ℝ) ≤ 24)
      (hlam_pos_all n) (a n)
      (fun i ↦ prMeasurement (a n i) (x₀ n) (rademacherSign n i ω)) (x₀ n))
  have ht_zero : Tendsto (fun n : ℕ ↦ statThreshold n 1) atTop (𝓝 0) :=
    tendsto_statThreshold_zero (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      (by simpa using tendsto_log_div_nat_zero)
  refine ⟨fun _ ↦ 1, 24, 1, 1, 1 / 4, 4, 1, a, rademacherMeasure, instIsProbRademacher,
    rademacherSign, lam, x₀, xhat, Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun n i ↦ by simp [a], ?_, iIndepFun_rademacherSign, measurable_rademacherSign,
    identDistrib_rademacherSign, identDistrib_neg_rademacherSign,
    hasSubexponentialMGF_abs_rademacherSign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using tendsto_log_div_nat_zero
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact isStableDesign_single_one hn
  · filter_upwards with n hn
    rw [integral_abs_rademacherSign n hn]
    norm_num
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn ω
    exact isInlierMomentLowerBound_single_one hn fun i ↦ by
      rw [abs_rademacherSign]; norm_num
  · exact Filter.Eventually.of_forall fun n ↦ hlam_pos_all n
  · filter_upwards with n
    simp [x₀]
  · filter_upwards [eventually_ge_atTop (1 : ℕ),
      ht_zero.eventually (eventually_le_nhds zero_lt_one)] with _n _hn ht_le1
    have hmin_eq : minNonzeroMag (x₀ _n) = 4 := by
      have hne : x₀ _n ≠ 0 := by
        intro h
        have := congrFun (congrArg WithLp.ofLp h) 0
        simp [x₀] at this
      obtain ⟨j, _, hj_eq⟩ := exists_norm_coord_eq_minNonzeroMag hne
      rw [Subsingleton.elim j 0] at hj_eq
      rw [← hj_eq]
      simp [x₀]
    rw [hmin_eq]
    have ht16_le1 : statThreshold _n 1 ^ ((1 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one (statThreshold_nonneg _n 1) ht_le1 (by norm_num)
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hl0_eq : l0Norm (x₀ n) = 1 := by
      have hsupp : signalSupport (x₀ n) = Finset.univ := by
        ext j; rw [Subsingleton.elim j 0]; simp [x₀]
      simp [l0Norm_def, hsupp]
    have hhalf_eq : halfNormPow (x₀ n) = 2 := by
      simp [x₀, halfNormPow_def, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [lam]
    rw [ite_eq_left_iff.2 fun h ↦ absurd hn h, hl0_eq, hhalf_eq]
    norm_num
    have hpos : 0 ≤ statThreshold n 1 ^ ((2 : ℝ) / 3) :=
      Real.rpow_nonneg (statThreshold_nonneg n 1) _
    linarith
  · have ht13_zero : Tendsto (fun n : ℕ ↦ statThreshold n 1 ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 3)) 0 :=
        Real.continuous_rpow_const (by norm_num) |>.continuousAt
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
        hcont.tendsto.comp ht_zero
    have hc_pos : 0 < (1 / 12 : ℝ) / (16 * Real.sqrt 2) := by positivity
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      ht13_zero.eventually (eventually_le_nhds hc_pos)] with n hn ht13_small
    have ht_pos : 0 < statThreshold n 1 := statThreshold_pos (p := 1) hn
    have hl0_eq : l0Norm (x₀ n) = 1 := by
      have hsupp : signalSupport (x₀ n) = Finset.univ := by
        ext j; rw [Subsingleton.elim j 0]; simp [x₀]
      simp [l0Norm_def, hsupp]
    have hmin_eq : minNonzeroMag (x₀ n) = 4 := by
      have hne : x₀ n ≠ 0 := by
        intro h
        have := congrFun (congrArg WithLp.ofLp h) 0
        simp [x₀] at this
      obtain ⟨j, _, hj_eq⟩ := exists_norm_coord_eq_minNonzeroMag hne
      rw [Subsingleton.elim j 0] at hj_eq
      rw [← hj_eq]
      simp [x₀]
    have hnorm_eq : ‖x₀ n‖ = 4 := by simp [x₀]
    dsimp only [lam]
    rw [ite_eq_left_iff.2 fun h ↦ absurd hn h, hl0_eq, hmin_eq, hnorm_eq]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt4]
    have ht_split : statThreshold n 1 =
        statThreshold n 1 ^ ((1 : ℝ) / 3) * statThreshold n 1 ^ ((2 : ℝ) / 3) := by
      conv_lhs => rw [← Real.rpow_one (statThreshold n 1)]
      rw [← Real.rpow_add ht_pos]
      congr 1; norm_num
    conv_lhs => rw [ht_split]
    have hpos23 : 0 ≤ statThreshold n 1 ^ ((2 : ℝ) / 3) := Real.rpow_nonneg ht_pos.le _
    have hmul : (16 * Real.sqrt 2) * statThreshold n 1 ^ ((1 : ℝ) / 3) ≤ 1 / 12 := by
      have := mul_le_mul_of_nonneg_left ht13_small (by positivity : 0 ≤ 16 * Real.sqrt 2)
      have hcancel : (16 * Real.sqrt 2) * ((1 / 12 : ℝ) / (16 * Real.sqrt 2)) = 1 / 12 := by
        field_simp [(by positivity : (16 * Real.sqrt 2) ≠ 0)]
      linarith
    calc (Real.sqrt 2 / 2) * 1 * 2 * 4 ^ 2 *
            (statThreshold n 1 ^ ((1 : ℝ) / 3) * statThreshold n 1 ^ ((2 : ℝ) / 3))
        = ((16 * Real.sqrt 2) * statThreshold n 1 ^ ((1 : ℝ) / 3)) *
            statThreshold n 1 ^ ((2 : ℝ) / 3) := by ring
      _ ≤ (1 / 12) * statThreshold n 1 ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hmul hpos23
      _ = 1 / 12 * statThreshold n 1 ^ ((2 : ℝ) / 3) * Real.sqrt (1 : ℕ) := by simp
  · intro n ω x
    exact (Classical.choose_spec (exists_globalMin_huberPRObjective (by norm_num : (0 : ℝ) ≤ 24)
      (hlam_pos_all n) (a n)
      (fun i ↦ prMeasurement (a n i) (x₀ n) (rademacherSign n i ω)) (x₀ n))).2 x

private noncomputable def ceA (n : ℕ) (_i : Fin n) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

private noncomputable def ceU (n : ℕ) : ℝ :=
  if 1 ≤ n then 2 * statThreshold n 1 ^ ((1 : ℝ) / 6) else 1

private lemma ceU_pos (n : ℕ) : 0 < ceU n := by
  dsimp only [ceU]
  split_ifs with hn
  · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (statThreshold_pos (p := 1) hn) _)
  · exact zero_lt_one

private lemma ceU_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ceU n = 2 * statThreshold n 1 ^ ((1 : ℝ) / 6) := by
  dsimp only [ceU]
  exact ite_eq_left_iff.2 fun h ↦ absurd hn h

private noncomputable def ceX0 (n : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (ceU n)

private lemma ceX0_ne (n : ℕ) : ceX0 n ≠ 0 := fun h0 ↦ by
  have h_eq : ceX0 n 0 = ceU n := by simp [ceX0]
  have h_z : ceX0 n 0 = 0 := by
    simpa only [PiLp.zero_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  exact (ceU_pos n).ne' (h_eq.symm.trans h_z)

private lemma ceX0_l0 (n : ℕ) : l0Norm (ceX0 n) = 1 := by
  have h0 : ceX0 n 0 ≠ 0 := by
    have h_eq : ceX0 n 0 = ceU n := by simp [ceX0]
    rw [h_eq]
    exact (ceU_pos n).ne'
  have hsupp : signalSupport (ceX0 n) = Finset.univ := by
    ext j
    rw [Subsingleton.elim j 0]
    exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ mem_signalSupport.2 h0⟩
  simp [l0Norm_def, hsupp]

private lemma ceX0_min (n : ℕ) : minNonzeroMag (ceX0 n) = ceU n := by
  obtain ⟨j, _, hj_eq⟩ := exists_norm_coord_eq_minNonzeroMag (ceX0_ne n)
  rw [Subsingleton.elim j 0] at hj_eq
  rw [← hj_eq]
  simpa [ceX0, Real.norm_eq_abs] using abs_of_pos (ceU_pos n)

private lemma ceX0_norm (n : ℕ) : ‖ceX0 n‖ = ceU n := by
  simpa [ceX0, Real.norm_eq_abs] using abs_of_pos (ceU_pos n)

private noncomputable def ceLam (n : ℕ) : ℝ :=
  if 1 ≤ n then (Real.sqrt 2 / 2) * Real.sqrt (ceU n) * (ceU n) ^ 2 * statThreshold n 1 else 1

private lemma ceLam_pos (n : ℕ) : 0 < ceLam n := by
  dsimp only [ceLam]
  split_ifs with hn
  · exact mul_pos
      (mul_pos (mul_pos (div_pos (Real.sqrt_pos.2 zero_lt_two) two_pos)
        (Real.sqrt_pos.2 (ceU_pos n))) (sq_pos_of_pos (ceU_pos n)))
      (statThreshold_pos (p := 1) hn)
  · exact zero_lt_one

private lemma ceLam_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ceLam n = (Real.sqrt 2 / 2) * Real.sqrt (ceU n) * (ceU n) ^ 2 * statThreshold n 1 := by
  dsimp only [ceLam]
  exact ite_eq_left_iff.2 fun h ↦ absurd hn h

private noncomputable def ceXhat (n : ℕ) (ω : Fin n → Bool) : EuclideanSpace ℝ (Fin 1) :=
  Classical.choose (exists_globalMin_huberPRObjective (by norm_num : (0 : ℝ) ≤ 24)
    (ceLam_pos n) (ceA n)
    (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) (ceX0 n))

private lemma ceXhat_isGlobalMin (n : ℕ) (ω : Fin n → Bool)
    (x : EuclideanSpace ℝ (Fin 1)) :
    huberPRObjective 24 (ceLam n) (ceA n)
        (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) (ceXhat n ω) ≤
      huberPRObjective 24 (ceLam n) (ceA n)
        (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x :=
  (Classical.choose_spec (exists_globalMin_huberPRObjective (by norm_num : (0 : ℝ) ≤ 24)
    (ceLam_pos n) (ceA n)
    (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) (ceX0 n))).2 x

private lemma ceLam_up_eventually :
    ∀ᶠ n in atTop,
      ceLam n * (Real.sqrt (l0Norm (ceX0 n)) + halfNormPow (ceX0 n)) ≤
        (1 / 4) * (1 : ℝ) * statThreshold n 1 ^ ((2 : ℝ) / 3) := by
  have ht_zero : Tendsto (fun n : ℕ ↦ statThreshold n 1) atTop (𝓝 0) :=
    tendsto_statThreshold_zero (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      (by simpa using tendsto_log_div_nat_zero)
  have ht23_zero : Tendsto (fun n : ℕ ↦ statThreshold n 1 ^ ((2 : ℝ) / 3)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((2 : ℝ) / 3)) 0 :=
      Real.continuous_rpow_const (by norm_num) |>.continuousAt
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using
      hcont.tendsto.comp ht_zero
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    ht_zero.eventually (eventually_le_nhds zero_lt_one),
    ht23_zero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 96))] with
    n hn ht_le1 ht23_small
  have ht_pos : 0 < statThreshold n 1 := statThreshold_pos (p := 1) hn
  have hu_le2 : ceU n ≤ 2 := by
    rw [ceU_of_one_le hn]
    have : statThreshold n 1 ^ ((1 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one ht_pos.le ht_le1 (by norm_num)
    linarith
  have hsqrt_u_le : Real.sqrt (ceU n) ≤ 2 := by
    calc Real.sqrt (ceU n) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhalf_eq : halfNormPow (ceX0 n) = Real.sqrt (ceU n) := by
    simp [ceX0, halfNormPow_def, abs_of_pos (ceU_pos n)]
  have hu_sq : ceU n ^ 2 = 4 * statThreshold n 1 ^ ((1 : ℝ) / 3) := by
    rw [ceU_of_one_le hn, mul_pow,
      ← Real.rpow_natCast (statThreshold n 1 ^ ((1 : ℝ) / 6)), ← Real.rpow_mul ht_pos.le]
    norm_num
  have ht43 : statThreshold n 1 ^ ((1 : ℝ) / 3) * statThreshold n 1 =
      statThreshold n 1 ^ ((2 : ℝ) / 3) * statThreshold n 1 ^ ((2 : ℝ) / 3) := by
    nth_rw 2 [← Real.rpow_one (statThreshold n 1)]
    rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
    congr 1; norm_num
  have hpos23 : 0 ≤ statThreshold n 1 ^ ((2 : ℝ) / 3) := Real.rpow_nonneg ht_pos.le _
  rw [ceLam_of_one_le hn, ceX0_l0, Nat.cast_one, Real.sqrt_one, hhalf_eq, hu_sq]
  have hsqrt2_le : Real.sqrt 2 / 2 ≤ 1 := by
    have : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  calc ((Real.sqrt 2 / 2) * Real.sqrt (ceU n)) *
          (4 * statThreshold n 1 ^ ((1 : ℝ) / 3)) * statThreshold n 1 *
          (1 + Real.sqrt (ceU n))
      = (Real.sqrt 2 / 2) * Real.sqrt (ceU n) * (1 + Real.sqrt (ceU n)) * 4 *
          (statThreshold n 1 ^ ((2 : ℝ) / 3) * statThreshold n 1 ^ ((2 : ℝ) / 3)) := by
        rw [← ht43]; ring
    _ ≤ 1 * 2 * (1 + 2) * 4 *
          (statThreshold n 1 ^ ((2 : ℝ) / 3) * statThreshold n 1 ^ ((2 : ℝ) / 3)) := by
        gcongr
    _ = 24 * statThreshold n 1 ^ ((2 : ℝ) / 3) * statThreshold n 1 ^ ((2 : ℝ) / 3) := by ring
    _ ≤ 24 * (1 / 96) * statThreshold n 1 ^ ((2 : ℝ) / 3) := by
        gcongr
    _ = (1 / 4) * 1 * statThreshold n 1 ^ ((2 : ℝ) / 3) := by ring

private lemma ce_tendsto_prod_zero :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) atTop (𝓝 0) := by
  have hlog7 : Tendsto (fun n : ℕ ↦ Real.log (1 + 2 * (n : ℝ)) ^ 7 / (n : ℝ))
      atTop (𝓝 0) := by
    have h_lin : Tendsto (fun n : ℕ ↦ 1 + 2 * (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    have h_base := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) (-1 / 2) 7
      (by norm_num)).comp h_lin
    refine h_base.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have hpow12_zero : Tendsto
      (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) ^ 12) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlog7.const_mul (4096 * 6 ^ 7)) ?_ ?_
    · filter_upwards with n
      exact pow_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (statThreshold_nonneg n 1)) (ceU_pos n).le) 12
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have ht_nn : 0 ≤ statThreshold n 1 := statThreshold_nonneg n 1
      have hu6 : ceU n ^ 6 = 64 * statThreshold n 1 := by
        rw [ceU_of_one_le hn, mul_pow,
          ← Real.rpow_natCast (statThreshold n 1 ^ ((1 : ℝ) / 6)), ← Real.rpow_mul ht_nn]
        norm_num
      have hnt2 : (n : ℝ) * statThreshold n 1 ^ 2 = 6 * Real.log (1 + 2 * (n : ℝ)) := by
        rw [mul_sq_statThreshold hn 1]
        norm_num
      have heq : (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) ^ 12 =
          4096 * 6 ^ 7 * (Real.log (1 + 2 * (n : ℝ)) ^ 7 / (n : ℝ)) := by
        calc (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) ^ 12
            = (Real.sqrt (n : ℝ) ^ 2) ^ 6 * (statThreshold n 1 ^ 2) ^ 6 * (ceU n ^ 6) ^ 2 := by
              ring
          _ = (n : ℝ) ^ 6 * (statThreshold n 1 ^ 2) ^ 6 * (64 * statThreshold n 1) ^ 2 := by
              rw [Real.sq_sqrt hn_pos.le, hu6]
          _ = 4096 * ((n : ℝ) * statThreshold n 1 ^ 2) ^ 7 / (n : ℝ) := by
              field_simp [hn_pos.ne']
              ring
          _ = 4096 * 6 ^ 7 * (Real.log (1 + 2 * (n : ℝ)) ^ 7 / (n : ℝ)) := by
              rw [hnt2]
              ring
      exact heq.le
  rw [Metric.tendsto_atTop] at hpow12_zero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hpow12_zero (ε ^ 12) (pow_pos hε 12)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (statThreshold_nonneg n 1)) (ceU_pos n).le
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hnn 12)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact lt_of_pow_lt_pow_left₀ 12 hε.le hlt

private lemma ce_pointwise_contradiction {n : ℕ} (hn4 : 4 ≤ n) {M : ℝ} (hM_pos : 0 < M)
    (hp_lt1 : Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n < 1 / (9 * M))
    (hp_lt2 : Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n < 1 / 136)
    (ht56_small : statThreshold n 1 ^ ((5 : ℝ) / 6) ≤ 1 / (2 * M))
    {ω : Fin n → Bool}
    (hω : (n : ℝ) / 4 ≤ rademacherPartialSum n Finset.univ ω ^ 2 ∧
      rademacherPartialSum n Finset.univ ω ^ 2 ≤ 16 * (n : ℝ)) :
    M * convergenceRate n 1 (ceLam n) 1 (ceX0 n) <
      min ‖ceXhat n ω - ceX0 n‖ ‖ceXhat n ω + ceX0 n‖ := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hrate_eq : convergenceRate n 1 (ceLam n) 1 (ceX0 n) = statThreshold n 1 := by
    have heq := convergenceRate_eq_statThreshold (n := n) (p := 1) zero_lt_one (ceX0_ne n)
    rw [← show ceLam n = (Real.sqrt 2 / 2) * 1 * Real.sqrt (minNonzeroMag (ceX0 n)) *
        ‖ceX0 n‖ ^ 2 * statThreshold n 1 / Real.sqrt (l0Norm (ceX0 n)) by
      rw [ceX0_l0, Nat.cast_one, Real.sqrt_one, ceX0_min, ceX0_norm, ceLam_of_one_le hn1]
      ring] at heq
    exact heq
  have hu_half_ge : 4 / Real.sqrt (n : ℝ) ≤ ceU n ^ 2 / 2 := by
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hlog_ge1 : 1 ≤ Real.log (1 + 2 * (n : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [Real.exp_one_lt_d9]
    have ht2_ge : 6 / (n : ℝ) ≤ statThreshold n 1 ^ 2 := by
      rw [sq_statThreshold]
      have : (6 : ℝ) ≤ 2 * (2 * ((1 : ℕ) : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) := by
        simp only [Nat.cast_one]
        linarith
      exact div_le_div_of_nonneg_right this hn_pos.le
    have hu2_pow6 : (4 / Real.sqrt (n : ℝ)) ^ 6 ≤ (ceU n ^ 2 / 2) ^ 6 := by
      have hu_sq6 : (ceU n ^ 2 / 2) ^ 6 = 64 * statThreshold n 1 ^ 2 := by
        rw [ceU_of_one_le hn1]
        have h_in : (2 * statThreshold n 1 ^ ((1 : ℝ) / 6)) ^ 2 / 2 =
            2 * (statThreshold n 1 ^ ((1 : ℝ) / 6)) ^ 2 := by ring
        rw [h_in, mul_pow, ← pow_mul,
          ← Real.rpow_natCast (statThreshold n 1 ^ ((1 : ℝ) / 6)),
          ← Real.rpow_mul (statThreshold_nonneg n 1)]
        norm_num
      have hsqrt6 : (4 / Real.sqrt (n : ℝ)) ^ 6 = 4096 / (n : ℝ) ^ 3 := by
        have : Real.sqrt (n : ℝ) ^ 6 = (n : ℝ) ^ 3 := by
          calc Real.sqrt (n : ℝ) ^ 6 = (Real.sqrt (n : ℝ) ^ 2) ^ 3 := by ring
            _ = (n : ℝ) ^ 3 := by rw [Real.sq_sqrt hn_pos.le]
        rw [div_pow, this]
        norm_num
      rw [hsqrt6, hu_sq6]
      have h384 : 384 / (n : ℝ) ≤ 64 * statThreshold n 1 ^ 2 := by
        calc 384 / (n : ℝ) = 64 * (6 / (n : ℝ)) := by ring
          _ ≤ 64 * statThreshold n 1 ^ 2 := mul_le_mul_of_nonneg_left ht2_ge (by norm_num)
      have hcmp : 4096 / (n : ℝ) ^ 3 ≤ 384 / (n : ℝ) := by
        rw [div_le_div_iff₀ (pow_pos hn_pos 3) hn_pos]
        have hn2_ge16 : 16 ≤ (n : ℝ) ^ 2 := by nlinarith
        calc 4096 * (n : ℝ) ≤ 6144 * (n : ℝ) := by linarith
          _ = 384 * 16 * (n : ℝ) := by ring
          _ ≤ 384 * (n : ℝ) ^ 2 * (n : ℝ) := by gcongr
          _ = 384 * (n : ℝ) ^ 3 := by ring
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hu2_pow6
  have hMt_le_u4 : M * statThreshold n 1 ≤ ceU n / 4 := by
    have ht_split : statThreshold n 1 =
        statThreshold n 1 ^ ((5 : ℝ) / 6) * statThreshold n 1 ^ ((1 : ℝ) / 6) := by
      conv_lhs => rw [← Real.rpow_one (statThreshold n 1)]
      rw [← Real.rpow_add (statThreshold_pos (p := 1) hn1)]
      congr 1; norm_num
    have ht16_nn : 0 ≤ statThreshold n 1 ^ ((1 : ℝ) / 6) :=
      Real.rpow_nonneg (statThreshold_nonneg n 1) _
    have hM56 : M * statThreshold n 1 ^ ((5 : ℝ) / 6) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left ht56_small hM_pos.le
      have hcancel : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    calc M * statThreshold n 1
        = (M * statThreshold n 1 ^ ((5 : ℝ) / 6)) * statThreshold n 1 ^ ((1 : ℝ) / 6) := by
          conv_lhs => rw [ht_split]
          ring
      _ ≤ (1 / 2) * statThreshold n 1 ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_right hM56 ht16_nn
      _ = ceU n / 4 := by rw [ceU_of_one_le hn1]; ring
  rw [hrate_eq]
  by_contra hle
  push Not at hle
  set x := ceXhat n ω
  set z : ℝ := x 0
  set S : ℝ := rademacherPartialSum n Finset.univ ω
  set s : ℝ := S / (n : ℝ)
  have hs_sq_lo : 1 / (4 * (n : ℝ)) ≤ s ^ 2 := by
    dsimp only [s, S]
    rw [div_pow]
    have h1 := div_le_div_of_nonneg_right hω.1 (sq_nonneg (n : ℝ))
    have heq : (n : ℝ) / 4 / (n : ℝ) ^ 2 = 1 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']
    linarith
  have hs_sq_hi : s ^ 2 ≤ 16 / (n : ℝ) := by
    dsimp only [s, S]
    rw [div_pow]
    have h1 := div_le_div_of_nonneg_right hω.2 (sq_nonneg (n : ℝ))
    have heq : 16 * (n : ℝ) / (n : ℝ) ^ 2 = 16 / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  have hs_abs_lo : 1 / (2 * Real.sqrt (n : ℝ)) ≤ |s| := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (abs_nonneg s) ?_
    rw [sq_abs, div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    linarith
  have hs_abs_hi : |s| ≤ 4 / Real.sqrt (n : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
    rw [sq_abs]
    have hrhs : (4 / Real.sqrt (n : ℝ)) ^ 2 = 16 / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      norm_num
    linarith [hs_sq_hi, hrhs]
  have hs_lo : -(4 / Real.sqrt (n : ℝ)) ≤ s := (abs_le.1 hs_abs_hi).1
  have h4_le_2 : 4 / Real.sqrt (n : ℝ) ≤ 2 := by
    have : 2 ≤ Real.sqrt (n : ℝ) := by
      calc (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn4)
    rw [div_le_iff₀ hsqrt_n_pos]
    linarith
  have hz_alt_sq_lo : ceU n ^ 2 / 2 ≤ ceU n ^ 2 + s := by linarith
  have hz_alt_sq_pos : 0 < ceU n ^ 2 + s := by linarith [sq_pos_of_pos (ceU_pos n)]
  set z_alt : ℝ := Real.sqrt (ceU n ^ 2 + s)
  set x_alt : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 z_alt
  have hz_alt_pos : 0 < z_alt := Real.sqrt_pos.2 hz_alt_sq_pos
  have hz_alt_sq : z_alt ^ 2 = ceU n ^ 2 + s := Real.sq_sqrt hz_alt_sq_pos.le
  have hz_alt_ge : ceU n / 2 ≤ z_alt := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) hz_alt_pos.le ?_
    rw [hz_alt_sq]
    nlinarith [sq_nonneg (ceU n)]
  have hnorm_sub : ‖x - ceX0 n‖ = |z - ceU n| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [x, ceX0, z, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hnorm_add : ‖x + ceX0 n‖ = |z + ceU n| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [x, ceX0, z, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have habs_diff : |(|z| - ceU n)| ≤ M * statThreshold n 1 := by
    rw [hnorm_sub, hnorm_add] at hle
    have h1 : |(|z| - ceU n)| ≤ |z - ceU n| := by
      simpa [abs_of_pos (ceU_pos n)] using abs_abs_sub_abs_le_abs_sub z (ceU n)
    have h2 : |(|z| - ceU n)| ≤ |z + ceU n| := by
      simpa [abs_neg, abs_of_pos (ceU_pos n), sub_neg_eq_add] using
        abs_abs_sub_abs_le_abs_sub z (-ceU n)
    exact (le_min h1 h2).trans hle
  have hz_abs_lo : (3 / 4 : ℝ) * ceU n ≤ |z| := by linarith [(abs_le.1 habs_diff).1]
  have hz_abs_hi : |z| ≤ (5 / 4 : ℝ) * ceU n := by linarith [(abs_le.1 habs_diff).2]
  have hz_ge : ceU n / 2 ≤ |z| := by linarith [(ceU_pos n).le]
  have hz_sq_diff : |z ^ 2 - ceU n ^ 2| ≤ (9 / 4 : ℝ) * (M * statThreshold n 1 * ceU n) := by
    have heq : |z ^ 2 - ceU n ^ 2| = |(|z| - ceU n)| * (|z| + ceU n) := by
      rw [← sq_abs z, sq_sub_sq, abs_mul, abs_of_nonneg (by linarith [(ceU_pos n).le])]
      ring
    rw [heq]
    have h1 : |z| + ceU n ≤ (9 / 4 : ℝ) * ceU n := by linarith
    calc |(|z| - ceU n)| * (|z| + ceU n)
        ≤ (M * statThreshold n 1) * ((9 / 4 : ℝ) * ceU n) :=
          mul_le_mul habs_diff h1 (add_nonneg (abs_nonneg _) (ceU_pos n).le)
            (mul_nonneg hM_pos.le (statThreshold_nonneg n 1))
      _ = (9 / 4 : ℝ) * (M * statThreshold n 1 * ceU n) := by ring
  have hz_sq_lt : |z ^ 2 - ceU n ^ 2| ≤ 1 / (4 * Real.sqrt (n : ℝ)) := by
    have h1 : 9 * M * (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hp_lt1.le (by positivity : 0 ≤ 9 * M)
      have hcancel : 9 * M * (1 / (9 * M)) = 1 := by field_simp [hM_pos.ne']
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc |z ^ 2 - ceU n ^ 2| * (4 * Real.sqrt (n : ℝ))
        ≤ ((9 / 4 : ℝ) * (M * statThreshold n 1 * ceU n)) * (4 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hz_sq_diff (by positivity)
      _ = 9 * M * (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) := by ring
      _ ≤ 1 := h1
  have hgap_sq_lo : 1 / (4 * Real.sqrt (n : ℝ)) ≤ |z ^ 2 - (ceU n ^ 2 + s)| := by
    have htri : |s| - |z ^ 2 - ceU n ^ 2| ≤ |z ^ 2 - (ceU n ^ 2 + s)| := by
      have heq : s = (ceU n ^ 2 + s - z ^ 2) + (z ^ 2 - ceU n ^ 2) := by ring
      have h1 : |s| ≤ |ceU n ^ 2 + s - z ^ 2| + |z ^ 2 - ceU n ^ 2| := by
        conv_lhs => rw [heq]
        exact abs_add_le _ _
      rw [abs_sub_comm] at h1
      linarith
    have hhalf : 1 / (2 * Real.sqrt (n : ℝ)) - 1 / (4 * Real.sqrt (n : ℝ)) =
        1 / (4 * Real.sqrt (n : ℝ)) := by ring
    linarith [hs_abs_lo, hz_sq_lt, htri, hhalf]
  have hgap_sq_2 : 1 / (32 * (n : ℝ)) ≤ (1 / 2 : ℝ) * (z ^ 2 - (ceU n ^ 2 + s)) ^ 2 := by
    have hpow : (1 / (4 * Real.sqrt (n : ℝ))) ^ 2 ≤ (z ^ 2 - (ceU n ^ 2 + s)) ^ 2 := by
      rw [← sq_abs (z ^ 2 - (ceU n ^ 2 + s))]
      exact pow_le_pow_left₀ (by positivity) hgap_sq_lo 2
    have hsq : (1 / (4 * Real.sqrt (n : ℝ))) ^ 2 = 1 / (16 * (n : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      ring
    calc 1 / (32 * (n : ℝ)) = (1 / 2 : ℝ) * (1 / (16 * (n : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * (1 / (4 * Real.sqrt (n : ℝ))) ^ 2 := by rw [hsq]
      _ ≤ (1 / 2 : ℝ) * (z ^ 2 - (ceU n ^ 2 + s)) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hz_lt_1 : |z ^ 2 - ceU n ^ 2| ≤ 1 := by
    have hden_ge1 : 1 ≤ 4 * Real.sqrt (n : ℝ) := by
      have : 2 ≤ Real.sqrt (n : ℝ) := by
        calc (2 : ℝ) = Real.sqrt 4 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn4)
      linarith
    exact hz_sq_lt.trans (div_le_one_of_le₀ hden_ge1 (by positivity))
  have hloss_diff :
      huberPRLoss 24 (ceA n)
          (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x -
        huberPRLoss 24 (ceA n)
          (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x_alt =
        (1 / 2 : ℝ) * (z ^ 2 - (ceU n ^ 2 + s)) ^ 2 := by
    have h_in : ∀ i : Fin n,
        ⟪ceA n i, x⟫_ℝ = z ∧ ⟪ceA n i, x_alt⟫_ℝ = z_alt ∧ ⟪ceA n i, ceX0 n⟫_ℝ = ceU n :=
      fun i ↦ by simp [ceA, x, x_alt, ceX0, z, EuclideanSpace.inner_single_left]
    have hx_res : ∀ i : Fin n, |‖⟪ceA n i, x⟫_ℝ‖ ^ 2 -
        prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)| ≤ 24 := fun i ↦ by
      rw [prMeasurement_apply, (h_in i).1, (h_in i).2.2, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs]
      calc |z ^ 2 - (ceU n ^ 2 + rademacherSign n i ω)|
          = |(z ^ 2 - ceU n ^ 2) - rademacherSign n i ω| := by ring_nf
        _ ≤ |z ^ 2 - ceU n ^ 2| + |rademacherSign n i ω| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hz_lt_1 (by rw [abs_rademacherSign])
        _ ≤ 24 := by norm_num
    have hx_alt_res : ∀ i : Fin n, |‖⟪ceA n i, x_alt⟫_ℝ‖ ^ 2 -
        prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)| ≤ 24 := fun i ↦ by
      rw [prMeasurement_apply, (h_in i).2.1, (h_in i).2.2, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs, hz_alt_sq]
      calc |ceU n ^ 2 + s - (ceU n ^ 2 + rademacherSign n i ω)|
          = |s - rademacherSign n i ω| := by ring_nf
        _ ≤ |s| + |rademacherSign n i ω| := abs_sub _ _
        _ ≤ 2 + 1 := add_le_add (hs_abs_hi.trans h4_le_2) (by rw [abs_rademacherSign])
        _ ≤ 24 := by norm_num
    rw [huberPRLoss_def, huberPRLoss_def, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        huberScore 24
            (‖⟪ceA n i, x⟫_ℝ‖ ^ 2 - prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) -
          huberScore 24
            (‖⟪ceA n i, x_alt⟫_ℝ‖ ^ 2 -
              prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) =
        (z ^ 2 - (ceU n ^ 2 + s)) ^ 2 / 2 -
          (z ^ 2 - (ceU n ^ 2 + s)) * (rademacherSign n i ω - s) := fun i ↦ by
      rw [huberScore_of_abs_le (hx_res i), huberScore_of_abs_le (hx_alt_res i),
        prMeasurement_apply, (h_in i).1, (h_in i).2.1, (h_in i).2.2]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [hz_alt_sq]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_zero : ∑ i : Fin n, (rademacherSign n i ω - s) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hS_eq : ∑ i : Fin n, rademacherSign n i ω = S := rfl
      rw [hS_eq]
      dsimp only [s]
      field_simp [hn_pos.ne']
      ring
    rw [hsum_zero, mul_zero, sub_zero]
    field_simp [hn_pos.ne']
  have hpen_diff : ceLam n * |halfNormPow x - halfNormPow x_alt| < 1 / (64 * (n : ℝ)) := by
    have hpx : halfNormPow x = Real.sqrt |z| := by simp [halfNormPow_def, x, z]
    have hpa : halfNormPow x_alt = Real.sqrt z_alt := by
      simp [halfNormPow_def, x_alt, abs_of_pos hz_alt_pos]
    rw [hpx, hpa]
    have hden_pos : 0 < (|z| + z_alt) * (Real.sqrt |z| + Real.sqrt z_alt) := by positivity
    have hsqrt_id : (Real.sqrt |z| - Real.sqrt z_alt) *
        ((|z| + z_alt) * (Real.sqrt |z| + Real.sqrt z_alt)) = z ^ 2 - z_alt ^ 2 := by
      have h1 : (Real.sqrt |z| - Real.sqrt z_alt) * (Real.sqrt |z| + Real.sqrt z_alt) =
          |z| - z_alt := by
        calc (Real.sqrt |z| - Real.sqrt z_alt) * (Real.sqrt |z| + Real.sqrt z_alt)
            = Real.sqrt |z| * Real.sqrt |z| - Real.sqrt z_alt * Real.sqrt z_alt := by ring
          _ = |z| - z_alt := by
              rw [Real.mul_self_sqrt (abs_nonneg z), Real.mul_self_sqrt hz_alt_pos.le]
      calc (Real.sqrt |z| - Real.sqrt z_alt) *
            ((|z| + z_alt) * (Real.sqrt |z| + Real.sqrt z_alt))
          = ((Real.sqrt |z| - Real.sqrt z_alt) * (Real.sqrt |z| + Real.sqrt z_alt)) *
              (|z| + z_alt) := by ring
        _ = (|z| - z_alt) * (|z| + z_alt) := by rw [h1]
        _ = |z| ^ 2 - z_alt ^ 2 := by ring
        _ = z ^ 2 - z_alt ^ 2 := by rw [sq_abs]
    have habs_sqrt : |Real.sqrt |z| - Real.sqrt z_alt| =
        |z ^ 2 - z_alt ^ 2| / ((|z| + z_alt) * (Real.sqrt |z| + Real.sqrt z_alt)) := by
      rw [eq_div_iff hden_pos.ne', ← abs_of_pos hden_pos, ← abs_mul, hsqrt_id]
    have hsum_ge : ceU n ≤ |z| + z_alt := by linarith
    have hsqrt_sum_ge : Real.sqrt (2 * ceU n) ≤ Real.sqrt |z| + Real.sqrt z_alt := by
      have h1 : Real.sqrt (ceU n / 2) ≤ Real.sqrt |z| := Real.sqrt_le_sqrt hz_ge
      have h2 : Real.sqrt (ceU n / 2) ≤ Real.sqrt z_alt := Real.sqrt_le_sqrt hz_alt_ge
      have hdouble : 2 * Real.sqrt (ceU n / 2) = Real.sqrt (2 * ceU n) := by
        refine le_antisymm ?_ ?_
        · refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _) ?_
          rw [mul_pow, Real.sq_sqrt (div_nonneg (ceU_pos n).le zero_le_two),
            Real.sq_sqrt (mul_nonneg zero_le_two (ceU_pos n).le)]
          linarith
        · refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
            (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ?_
          rw [mul_pow, Real.sq_sqrt (div_nonneg (ceU_pos n).le zero_le_two),
            Real.sq_sqrt (mul_nonneg zero_le_two (ceU_pos n).le)]
          linarith
      linarith
    have hden_ge : ceU n * Real.sqrt (2 * ceU n) ≤
        (|z| + z_alt) * (Real.sqrt |z| + Real.sqrt z_alt) :=
      mul_le_mul hsum_ge hsqrt_sum_ge (Real.sqrt_nonneg _)
        (add_nonneg (abs_nonneg z) hz_alt_pos.le)
    have hsqrt_prod :
        Real.sqrt 2 / 2 * Real.sqrt (ceU n) / Real.sqrt (2 * ceU n) = 1 / 2 := by
      rw [Real.sqrt_mul zero_le_two (ceU n)]
      field_simp [(Real.sqrt_pos.2 (ceU_pos n)).ne', Real.sqrt_ne_zero'.2 zero_lt_two]
    have hfac_eq :
        ceLam n / (ceU n * Real.sqrt (2 * ceU n)) = (1 / 2 : ℝ) * ceU n * statThreshold n 1 := by
      rw [ceLam_of_one_le hn1]
      have h1 : (Real.sqrt 2 / 2 * Real.sqrt (ceU n) * ceU n ^ 2 * statThreshold n 1) /
          (ceU n * Real.sqrt (2 * ceU n)) =
          (Real.sqrt 2 / 2 * Real.sqrt (ceU n) / Real.sqrt (2 * ceU n)) *
            ceU n * statThreshold n 1 := by
        field_simp [(ceU_pos n).ne', (Real.sqrt_pos.2 (mul_pos zero_lt_two (ceU_pos n))).ne']
      rw [h1, hsqrt_prod]
    have hz_diff_ub : |z ^ 2 - z_alt ^ 2| ≤ (17 / 4 : ℝ) / Real.sqrt (n : ℝ) := by
      rw [hz_alt_sq]
      have htri : |z ^ 2 - (ceU n ^ 2 + s)| ≤ |z ^ 2 - ceU n ^ 2| + |s| := by
        have heq : z ^ 2 - (ceU n ^ 2 + s) = (z ^ 2 - ceU n ^ 2) + (-s) := by ring
        rw [heq]
        simpa [abs_neg] using abs_add_le (z ^ 2 - ceU n ^ 2) (-s)
      have hfrac : 1 / (4 * Real.sqrt (n : ℝ)) + 4 / Real.sqrt (n : ℝ) =
          (17 / 4 : ℝ) / Real.sqrt (n : ℝ) := by ring
      linarith [htri, hz_sq_lt, hs_abs_hi, hfrac]
    have hlam_bound : ceLam n * |Real.sqrt |z| - Real.sqrt z_alt| ≤
        (17 / 8 : ℝ) * (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) / (n : ℝ) := by
      rw [habs_sqrt]
      calc ceLam n *
              (|z ^ 2 - z_alt ^ 2| / ((|z| + z_alt) * (Real.sqrt |z| + Real.sqrt z_alt)))
          ≤ ceLam n * (|z ^ 2 - z_alt ^ 2| / (ceU n * Real.sqrt (2 * ceU n))) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (abs_nonneg _)
                (mul_pos (ceU_pos n) (Real.sqrt_pos.2 (mul_pos zero_lt_two (ceU_pos n))))
                hden_ge)
              (ceLam_pos n).le
        _ = (ceLam n / (ceU n * Real.sqrt (2 * ceU n))) * |z ^ 2 - z_alt ^ 2| := by ring
        _ = ((1 / 2 : ℝ) * ceU n * statThreshold n 1) * |z ^ 2 - z_alt ^ 2| := by rw [hfac_eq]
        _ ≤ ((1 / 2 : ℝ) * ceU n * statThreshold n 1) * ((17 / 4 : ℝ) / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hz_diff_ub
              (mul_nonneg (mul_nonneg (by norm_num) (ceU_pos n).le) (statThreshold_nonneg n 1))
        _ = (17 / 8 : ℝ) * (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) / (n : ℝ) := by
            field_simp [hn_pos.ne', hsqrt_n_pos.ne']
            rw [Real.sq_sqrt hn_pos.le]
            ring
    have hnum_lt : (17 / 8 : ℝ) * (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) < 1 / 64 := by
      linarith
    calc ceLam n * |Real.sqrt |z| - Real.sqrt z_alt|
        ≤ (17 / 8 : ℝ) * (Real.sqrt (n : ℝ) * statThreshold n 1 * ceU n) / (n : ℝ) := hlam_bound
      _ < (1 / 64 : ℝ) / (n : ℝ) := div_lt_div_of_pos_right hnum_lt hn_pos
      _ = 1 / (64 * (n : ℝ)) := by ring
  have hobj_gt :
      huberPRObjective 24 (ceLam n) (ceA n)
          (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x_alt <
        huberPRObjective 24 (ceLam n) (ceA n)
          (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x := by
    have hdiff_eq :
        huberPRObjective 24 (ceLam n) (ceA n)
            (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x -
          huberPRObjective 24 (ceLam n) (ceA n)
            (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x_alt =
        (huberPRLoss 24 (ceA n)
            (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x -
          huberPRLoss 24 (ceA n)
            (fun i ↦ prMeasurement (ceA n i) (ceX0 n) (rademacherSign n i ω)) x_alt) +
          ceLam n * (halfNormPow x - halfNormPow x_alt) := by
      rw [huberPRObjective_def, huberPRObjective_def]
      ring
    have hpen_lb : -(1 / (64 * (n : ℝ))) < ceLam n * (halfNormPow x - halfNormPow x_alt) := by
      have h1 : -(ceLam n * |halfNormPow x - halfNormPow x_alt|) ≤
          ceLam n * (halfNormPow x - halfNormPow x_alt) := by
        have hle1 := mul_le_mul_of_nonneg_left (neg_abs_le (halfNormPow x - halfNormPow x_alt))
          (ceLam_pos n).le
        linarith
      linarith [hpen_diff, h1]
    have hgap_net : 1 / (64 * (n : ℝ)) = 1 / (32 * (n : ℝ)) - 1 / (64 * (n : ℝ)) := by ring
    have hpos64 : (0 : ℝ) < 1 / (64 * (n : ℝ)) := by positivity
    linarith [hdiff_eq, hloss_diff, hgap_sq_2, hpen_lb, hgap_net, hpos64]
  exact (not_lt_of_ge (ceXhat_isGlobalMin n ω x_alt)) hobj_gt

/-- **Erratum 8 (`IP2025.tex`, lines 571–591, 735–743, 774)**: omitting the uniform signal-norm
lower bound $c_0 \le \|\mathbf{x}^\diamond_n\|$ from `Theorem 3.2` (`\label{consistency}`) makes
the standard $O_{\mathbb{P}}(r_n)$ guarantee (`∀ δ > 0, ∃ M > 0, ∀ᶠ n, P(...) < δ`) false, even
when all remaining assumptions hold with $\mathbf{x}^\diamond_n \ne 0$. On `p n = 1`, `a n i = e₀`,
`α = 24`, `C₁ = 1`, `C₂ = 1`, `ρ₀ = 1/4`, symmetric Rademacher noise $\varepsilon_i \in \{\pm 1\}$,
`x₀ n = (2 * statThreshold n 1 ^ (1/6)) • e₀ → 0`, and $\lambda_n$ at the lower boundary of
`\label{cond-lambda-consistency}` (`r_n = t_n`), random fluctuations shift every global minimizer
by $\Theta(1 / (\sqrt{n}\,\|\mathbf{x}^\diamond_n\|)) \gg r_n$, yielding the uniform `1 / 8`
probability lower bound for every `M > 0`. -/
theorem not_consistency_without_norm_lower_bound :
    ¬ ∀ {p : ℕ → ℕ}, (∀ᶠ n in atTop, 1 ≤ p n) →
        Tendsto (fun n : ℕ ↦ (p n : ℝ) * Real.log n / (n : ℝ)) atTop (𝓝 0) →
        ∀ {α C₁ C₂ ρ₀ K : ℝ}, 0 < α → 1 / 2 < C₁ → 0 < ρ₀ → ρ₀ < 1 - 1 / (2 * C₁) →
        ∀ {a : ∀ n, Fin n → EuclideanSpace ℝ (Fin (p n))}, (∀ n i, ‖a n i‖ = 1) →
        (∀ᶠ n in atTop, IsStableDesign (a n) C₁) →
        ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
          {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
          {ε : ∀ n, Fin n → Ω n → ℝ},
        (∀ n, iIndepFun (ε n) (P n)) →
        (∀ n i, Measurable (ε n i)) →
        (∀ n (hn : 0 < n) i, IdentDistrib (ε n i) (ε n ⟨0, hn⟩) (P n) (P n)) →
        (∀ n i, IdentDistrib (ε n i) (-ε n i) (P n) (P n)) →
        (∀ n (hn : 0 < n),
          TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ |ε n ⟨0, hn⟩ ω|) K (P n)) →
        (∀ᶠ n in atTop, ∀ (hn : 0 < n),
          6 * (P n)[fun ω' ↦ |ε n ⟨0, hn⟩ ω'|] ≤ α * (2 * (1 - ρ₀) * C₁ - 1)) →
        (∀ᶠ n in atTop, ∀ ω,
          IsInlierMomentLowerBound (a n) (inlierIndices α ρ₀ (fun i ↦ ε n i ω)) C₂) →
        ∀ {lam : ℕ → ℝ}, (∀ᶠ n in atTop, 0 < lam n) →
        ∀ {x₀ : ∀ n, EuclideanSpace ℝ (Fin (p n))},
        (∀ n, x₀ n ≠ 0) →
        (∀ᶠ n in atTop, 2 * statThreshold n (p n) ^ ((1 : ℝ) / 6) ≤ minNonzeroMag (x₀ n)) →
        (∀ᶠ n in atTop,
          lam n * (Real.sqrt (l0Norm (x₀ n)) + halfNormPow (x₀ n)) ≤
            (1 / 4) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3)) →
        (∀ᶠ n in atTop,
          (Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag (x₀ n)) * ‖x₀ n‖ ^ 2 *
            statThreshold n (p n) ≤ lam n * Real.sqrt (l0Norm (x₀ n))) →
        ∀ {xhat : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))},
        (∀ n ω (x : EuclideanSpace ℝ (Fin (p n))),
          huberPRObjective α (lam n) (a n)
              (fun i ↦ prMeasurement (a n i) (x₀ n) (ε n i ω)) (xhat n ω) ≤
            huberPRObjective α (lam n) (a n)
              (fun i ↦ prMeasurement (a n i) (x₀ n) (ε n i ω)) x) →
        ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧
          ∀ᶠ n in atTop,
            (P n).real {ω | M * convergenceRate n (p n) (lam n) C₂ (x₀ n) <
              min ‖xhat n ω - x₀ n‖ ‖xhat n ω + x₀ n‖} < δ := by
  intro hthm
  have hOp := hthm (a := ceA) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (by simpa using tendsto_log_div_nat_zero) (by norm_num : (0 : ℝ) < 24)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    (fun _ _ ↦ by dsimp only [ceA]; simp)
    (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ isStableDesign_single_one hn)
    iIndepFun_rademacherSign measurable_rademacherSign identDistrib_rademacherSign
    identDistrib_neg_rademacherSign hasSubexponentialMGF_abs_rademacherSign
    (Filter.Eventually.of_forall fun n hn ↦ by
      rw [integral_abs_rademacherSign n hn]; norm_num)
    (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ω ↦
      isInlierMomentLowerBound_single_one hn fun i ↦ by rw [abs_rademacherSign]; norm_num)
    (Filter.Eventually.of_forall ceLam_pos)
    ceX0_ne
    (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ by
      rw [ceX0_min, ceU_of_one_le hn])
    ceLam_up_eventually
    (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ by
      rw [ceX0_l0, Nat.cast_one, Real.sqrt_one, ceX0_min, ceX0_norm, ceLam_of_one_le hn]
      linarith)
    ceXhat_isGlobalMin
  obtain ⟨M, hM_pos, hev_lt⟩ := hOp (1 / 8) (by norm_num)
  have ht_zero : Tendsto (fun n : ℕ ↦ statThreshold n 1) atTop (𝓝 0) :=
    tendsto_statThreshold_zero (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      (by simpa using tendsto_log_div_nat_zero)
  have ht56_zero : Tendsto (fun n : ℕ ↦ statThreshold n 1 ^ ((5 : ℝ) / 6)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((5 : ℝ) / 6)) 0 :=
      Real.continuous_rpow_const (by norm_num) |>.continuousAt
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((5 : ℝ) / 6) ≠ 0)] using
      hcont.tendsto.comp ht_zero
  have hc1 : (0 : ℝ) < 1 / (9 * M) := by positivity
  have hc2 : (0 : ℝ) < 1 / 136 := by norm_num
  have hc3 : (0 : ℝ) < 1 / (2 * M) := by positivity
  have hev_lb : ∀ᶠ n in atTop,
      (1 / 8 : ℝ) ≤ (rademacherMeasure n).real
        {ω | M * convergenceRate n 1 (ceLam n) 1 (ceX0 n) <
          min ‖ceXhat n ω - ceX0 n‖ ‖ceXhat n ω + ceX0 n‖} := by
    filter_upwards [eventually_ge_atTop (4 : ℕ),
      ce_tendsto_prod_zero.eventually (eventually_lt_nhds hc1),
      ce_tendsto_prod_zero.eventually (eventually_lt_nhds hc2),
      ht56_zero.eventually (eventually_le_nhds hc3)] with
      n hn4 hp_lt1 hp_lt2 ht56_small
    exact (rademacher_tail_band_prob_ge (by omega)).trans (measureReal_mono fun ω hω ↦
      ce_pointwise_contradiction hn4 hM_pos hp_lt1 hp_lt2 ht56_small hω)
  obtain ⟨n, hge, hlt⟩ := (hev_lb.and hev_lt).exists
  linarith

/-- Under the unit-vector sensing assumption (`∀ i, ‖a i‖ = 1`), any `C₁`-stable design
(`IsStableDesign`, `\label{cond-ai-c1c2}`) satisfies `(p : ℝ) * C₁ ≤ 1`. -/
theorem mul_le_one_of_isStableDesign_of_norm_eq_one {n p : ℕ} (hn : 1 ≤ n)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1) {C₁ : ℝ}
    (hstab : IsStableDesign a C₁) : (p : ℝ) * C₁ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcoord : ∀ k : Fin p, C₁ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (a i k) ^ 2 := fun k ↦ by
    have hk := hstab.2 (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      ← sq, sq_abs] using hk
  calc (p : ℝ) * C₁
      = ∑ _k : Fin p, C₁ := by simp
    _ ≤ ∑ k : Fin p, (1 / (n : ℝ)) * ∑ i : Fin n, (a i k) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcoord k
    _ = (1 / (n : ℝ)) * ∑ k : Fin p, ∑ i : Fin n, (a i k) ^ 2 := by rw [← Finset.mul_sum]
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin p, (a i k) ^ 2 := by rw [Finset.sum_comm]
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, (1 : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq : ∑ k : Fin p, (a i k) ^ 2 = ‖a i‖ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (a i)).symm
        rw [hsq, ha i, one_pow]
    _ = 1 := by simp [hn_pos.ne']

/-- Under the unit-vector sensing assumption (`∀ i, ‖a i‖ = 1`), the stability threshold
`1 / 2 < C₁` forces the ambient dimension to satisfy `p ≤ 1`. -/
theorem dim_le_one_of_isStableDesign_of_norm_eq_one {n p : ℕ} (hn : 1 ≤ n)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1) {C₁ : ℝ}
    (hstab : IsStableDesign a C₁) (hC₁ : 1 / 2 < C₁) : p ≤ 1 := by
  by_contra hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
  have hlt : 1 < (p : ℝ) * C₁ := by nlinarith
  linarith [mul_le_one_of_isStableDesign_of_norm_eq_one hn ha hstab]

/-- Under the unit-vector sensing assumption (`∀ i, ‖a i‖ = 1`), any inlier quadratic moment
lower bound (`IsInlierMomentLowerBound`, `\label{cond-ai-c2}`) satisfies `(p : ℝ) * C₂ ≤ 1`. -/
theorem mul_le_one_of_isInlierMomentLowerBound_of_norm_eq_one {n p : ℕ} (hn : 1 ≤ n)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1) {I₀ : Finset (Fin n)}
    {C₂ : ℝ} (hC₂ : IsInlierMomentLowerBound a I₀ C₂) : (p : ℝ) * C₂ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcoord : ∀ k : Fin p, C₂ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (a i k) ^ 2 := fun k ↦ by
    have hk := hC₂.2 (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
    have hnorm : ∀ i : Fin n, (a i k) ^ 2 ≤ 1 := fun i ↦ by
      have hle : |a i k| ≤ 1 := by
        simpa [Real.norm_eq_abs, ha i] using PiLp.norm_apply_le (p := 2) (a i) k
      nlinarith [sq_abs (a i k), abs_nonneg (a i k)]
    have hpow4 : ∀ i : Fin n, ((a i k) * (a i k)) ^ 2 ≤ (a i k) ^ 2 := fun i ↦ by
      have hle := hnorm i
      nlinarith [sq_nonneg (a i k)]
    have hsum_le : ∑ i ∈ I₀, ((a i k) * (a i k)) ^ 2 ≤ ∑ i : Fin n, (a i k) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hpow4 i).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (a i k))
    have hinner :
        C₂ ≤ (1 / (n : ℝ)) * ∑ i ∈ I₀, ((a i k) * (a i k)) ^ 2 := by
      simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hk
    exact hinner.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  calc (p : ℝ) * C₂
      = ∑ _k : Fin p, C₂ := by simp
    _ ≤ ∑ k : Fin p, (1 / (n : ℝ)) * ∑ i : Fin n, (a i k) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcoord k
    _ = (1 / (n : ℝ)) * ∑ k : Fin p, ∑ i : Fin n, (a i k) ^ 2 := by rw [← Finset.mul_sum]
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin p, (a i k) ^ 2 := by rw [Finset.sum_comm]
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, (1 : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq : ∑ k : Fin p, (a i k) ^ 2 = ‖a i‖ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (a i)).symm
        rw [hsq, ha i, one_pow]
    _ = 1 := by simp [hn_pos.ne']

end ConsistencyWitnesses

end Papers.arxiv_2505_23273
