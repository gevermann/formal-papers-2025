module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.CentralRankingBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.StrongLaw

/-!
# Unconditional $L_1$ Central Ranking Recovery for $n \le 7$ (`arXiv:2507.08108v1`)

This module extends `CentralRanking` and `CentralRankingBounds` to the specialized Step 1 $L_1$
objective ($\tilde{\alpha} = 1$) across all positive distance exponents $\alpha_0 > 0$:

1. **Cut-separation decomposition for $d_1$**: `mallowsDist_l1_sub_one_eq_sum_cut` and
   `expectedMallowsDist_l1_sub_one_eq_sum_cut` express $d_1(\pi, \sigma) - d_1(\pi, 1)$ and its
   expectation directly in terms of paired rank-cut differences across $0 < j < n$.
2. **Unconditional $L_1$ cut dominance and central-ranking optimality for $n \le 7$**: using a
   decidable 4-point inequality over `Fin 7` together with `(u₁^α₀ - 1)(u₂^α₀ - 1) ≥ 0`,
   `mallowsMeasure_real_lt_of_cut_le_seven` proves strict cut dominance $\mathbb{P}(\Pi(i) < j) <
   \mathbb{P}(\Pi(k) < j)$ whenever $k < j \le i$ and $n \le 7$, yielding
   `expectedMallowsDist_lt_of_ne_l1_of_le_seven`,
   `argmin_expectedMallowsDist_l1_eq_singleton_of_le_seven`,
   `eventually_centralRanking_l1_eq_ae_of_le_seven`,
   `tendsto_step1CentralRanking_l1_ae_and_prob_of_le_seven`, `centralRankingGap_pos_l1_of_le_seven`,
   and `measureReal_centralRanking_l1_ne_le_exp_of_le_seven` for all $\alpha_0 > 0, \beta_0 > 0$
   when $n \le 7$.
3. **$L_1$ inversion-swap proof counterexample on `Fin 6`**:
   `counterexample_lemma21_l1_marginal_and_inversion_step` shows that even at $\tilde{\alpha} = 1$
   and $\alpha_0 = 1/4$, adjacent marginal rank dominance $\mathbb{P}(\Pi(5) < 1) <
   \mathbb{P}(\Pi(4) < 1)$ fails and correcting an inversion can strictly increase the expected
   $L_1$ distance.

## Main declarations

* `Papers.arxiv_2507_08108.mallowsDist_l1_sub_one_eq_sum_cut`,
  `Papers.arxiv_2507_08108.expectedMallowsDist_l1_sub_one_eq_sum_cut`,
  `Papers.arxiv_2507_08108.mallowsMeasure_real_lt_of_cut_le_seven`,
  `Papers.arxiv_2507_08108.expectedMallowsDist_lt_of_ne_l1_of_le_seven`,
  `Papers.arxiv_2507_08108.argmin_expectedMallowsDist_l1_eq_singleton_of_le_seven`,
  `Papers.arxiv_2507_08108.eventually_centralRanking_l1_eq_ae_of_le_seven`,
  `Papers.arxiv_2507_08108.tendsto_step1CentralRanking_l1_ae_and_prob_of_le_seven`,
  `Papers.arxiv_2507_08108.centralRankingGap_ge_explicit_l1_of_le_seven`,
  `Papers.arxiv_2507_08108.centralRankingGap_pos_l1_of_le_seven`,
  `Papers.arxiv_2507_08108.measureReal_centralRanking_l1_ne_le_exp_of_le_seven`.
* `Papers.arxiv_2507_08108.counterexample_lemma21_l1_marginal_and_inversion_step`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/mle.tex` (`\label{lm:unqiue minimizer}`, lines 40–47; Remark 2.3, line 122;
  Theorem `\label{thm:main_mle}`(1), lines 136–141) and `text/appendix.tex` (lines 178–399).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 1. Cut-Separation Identity for Expected $L_1$ Distance -/

private lemma coordAbsDiff_eq_sum_cut {n : ℕ} (x v : Fin n) :
    coordAbsDiff x v =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val),
        ((if x < j then (1 : ℝ) else 0) + (if v < j then (1 : ℝ) else 0) -
          2 * (if x < j then (1 : ℝ) else 0) * (if v < j then (1 : ℝ) else 0)) := by
  have hsym : ∀ a b : Fin n, a ≤ b →
      coordAbsDiff a b =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val),
          ((if a < j then (1 : ℝ) else 0) + (if b < j then (1 : ℝ) else 0) -
            2 * (if a < j then (1 : ℝ) else 0) * (if b < j then (1 : ℝ) else 0)) := by
    intro a b hab
    have hterm : ∀ j : Fin n,
        ((if a < j then (1 : ℝ) else 0) + (if b < j then (1 : ℝ) else 0) -
          2 * (if a < j then (1 : ℝ) else 0) * (if b < j then (1 : ℝ) else 0)) =
          if a < j ∧ j ≤ b then (1 : ℝ) else 0 := fun j ↦ by
      by_cases haj : a < j <;> by_cases hbj : b < j
      · have : ¬ j ≤ b := not_le.mpr hbj
        simp [haj, hbj, this]; ring
      · have hjb : j ≤ b := le_of_not_gt hbj
        simp [haj, hbj, hjb]
      · exact absurd (lt_of_le_of_lt hab hbj) haj
      · simp [haj, hbj]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun j : Fin n ↦ 0 < j.val)).filter
        (fun j : Fin n ↦ a < j ∧ j ≤ b) =
        Finset.univ.filter (fun j : Fin n ↦ a < j ∧ j ≤ b) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt (Nat.zero_le a.val) h.1, h⟩⟩
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ a < j ∧ j ≤ b)).card = b.val - a.val := by
      have hbij : (Finset.univ.filter (fun j : Fin n ↦ a < j ∧ j ≤ b)).card =
          (Finset.Ioc a.val b.val).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ioc.mpr hj
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_Ioc] at hm
          have hmn : m < n := lt_of_le_of_lt hm.2 b.isLt
          exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      rw [hbij, Nat.card_Ioc]
    rw [hcard, coordAbsDiff_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr hab)), Nat.cast_sub hab]
  rcases le_total x v with hxv | hvx
  · exact hsym x v hxv
  · rw [coordAbsDiff_comm, hsym v x hvx]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact cut-separation formula for the difference of $L_1$ distances $d_1(\pi, \sigma) -
d_1(\pi, 1)$ in terms of upward and downward rank crossings across each cut $0 < j < n$. -/
theorem mallowsDist_l1_sub_one_eq_sum_cut {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    mallowsDist 1 π σ - mallowsDist 1 π 1 =
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val),
        ((∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u),
            if π u < j then (1 : ℝ) else 0) -
         (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j),
            if π u < j then (1 : ℝ) else 0)) := by
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 0 < j.val)
  rw [mallowsDist_def, mallowsDist_def, ← Finset.sum_sub_distrib]
  simp only [mallowsCoordDist_one, coordAbsDiff_eq_sum_cut, Equiv.Perm.one_apply]
  have hswap : (∑ u : Fin n, ((∑ j ∈ J, ((if π u < j then (1 : ℝ) else 0) +
        (if σ u < j then (1 : ℝ) else 0) -
        2 * (if π u < j then (1 : ℝ) else 0) * (if σ u < j then (1 : ℝ) else 0))) -
      ∑ j ∈ J, ((if π u < j then (1 : ℝ) else 0) + (if u < j then (1 : ℝ) else 0) -
        2 * (if π u < j then (1 : ℝ) else 0) * (if u < j then (1 : ℝ) else 0)))) =
      ∑ j ∈ J, ∑ u : Fin n, (((if σ u < j then (1 : ℝ) else 0) -
          (if u < j then (1 : ℝ) else 0)) +
        2 * ((if π u < j then (1 : ℝ) else 0) *
          ((if u < j then (1 : ℝ) else 0) - (if σ u < j then (1 : ℝ) else 0)))) := by
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_add_distrib]
  have hcancel : ∑ u : Fin n, ((if σ u < j then (1 : ℝ) else 0) -
      (if u < j then (1 : ℝ) else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun v ↦ if v < j then (1 : ℝ) else 0),
      sub_self]
  rw [hcancel, zero_add, ← Finset.mul_sum]
  congr 1
  have hterm : ∀ u : Fin n, (if π u < j then (1 : ℝ) else 0) *
      ((if u < j then (1 : ℝ) else 0) - (if σ u < j then (1 : ℝ) else 0)) =
      (if u < j ∧ j ≤ σ u then (if π u < j then (1 : ℝ) else 0) else 0) -
      (if j ≤ u ∧ σ u < j then (if π u < j then (1 : ℝ) else 0) else 0) := fun u ↦ by
    by_cases huj : u < j <;> by_cases hσj : σ u < j
    · have : ¬ j ≤ σ u := not_le.mpr hσj
      have : ¬ j ≤ u := not_le.mpr huj
      simp [*]
    · have : j ≤ σ u := le_of_not_gt hσj
      simp [*]
    · have : j ≤ u := le_of_not_gt huj
      simp [*]
    · simp [huj, hσj]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_filter]

/-- Cut-separation formula for the expected $L_1$ optimality gap under
`mallowsMeasure n α₀ β₀ 1`. -/
theorem expectedMallowsDist_l1_sub_one_eq_sum_cut {n : ℕ} (α₀ β₀ : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    expectedMallowsDist n α₀ β₀ 1 1 σ - expectedMallowsDist n α₀ β₀ 1 1 1 =
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val),
        ((∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u),
            (mallowsMeasure n α₀ β₀ 1).real {π | π u < j}) -
         (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j),
            (mallowsMeasure n α₀ β₀ 1).real {π | π u < j})) := by
  let p : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1
  have hreal : ∀ (u j : Fin n),
      (mallowsMeasure n α₀ β₀ 1).real {π | π u < j} =
        ∑ π : Equiv.Perm (Fin n), p π * (if π u < j then (1 : ℝ) else 0) := fun u j ↦ by
    rw [← integral_indicator_one MeasurableSet.of_discrete, integral_mallowsMeasure]
    refine Finset.sum_congr rfl fun π _ ↦ by
      simp [p, Set.indicator]
  rw [expectedMallowsDist_def, expectedMallowsDist_def, integral_mallowsMeasure,
    integral_mallowsMeasure, ← Finset.sum_sub_distrib]
  have h1 : ∑ π : Equiv.Perm (Fin n),
      (p π * mallowsDist 1 π σ - p π * mallowsDist 1 π 1) =
      ∑ π : Equiv.Perm (Fin n), p π * (mallowsDist 1 π σ - mallowsDist 1 π 1) :=
    Finset.sum_congr rfl fun π _ ↦ (mul_sub _ _ _).symm
  rw [h1]
  simp_rw [mallowsDist_l1_sub_one_eq_sum_cut, mul_left_comm (p _ : ℝ) 2 _, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, hreal]
  congr 1
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private lemma card_cut_upper_eq_lower {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u)).card =
      (Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j)).card := by
  have heq : (Finset.univ.filter (fun u : Fin n ↦ u < j)).card =
      (Finset.univ.filter (fun u : Fin n ↦ σ u < j)).card := by
    refine Finset.card_bij (fun u _ ↦ σ⁻¹ u) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h
      exact σ.symm.injective h
    · intro v hv
      exact ⟨σ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩,
        σ.symm_apply_apply v⟩
  have hL : Finset.univ.filter (fun u : Fin n ↦ u < j) =
      Finset.univ.filter (fun u : Fin n ↦ u < j ∧ σ u < j) ∪
        Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases hσ : σ u < j
      · exact Or.inl ⟨h, hσ⟩
      · exact Or.inr ⟨h, le_of_not_gt hσ⟩
    · rintro (h | h) <;> exact h.1
  have hR : Finset.univ.filter (fun u : Fin n ↦ σ u < j) =
      Finset.univ.filter (fun u : Fin n ↦ u < j ∧ σ u < j) ∪
        Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases hu : u < j
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨le_of_not_gt hu, h⟩
    · rintro (h | h) <;> exact h.2
  have hdL : Disjoint (Finset.univ.filter (fun u : Fin n ↦ u < j ∧ σ u < j))
      (Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le.mpr h1.2 h2.2
  have hdR : Disjoint (Finset.univ.filter (fun u : Fin n ↦ u < j ∧ σ u < j))
      (Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le.mpr h1.1 h2.1
  rw [hL, hR, Finset.card_union_of_disjoint hdL, Finset.card_union_of_disjoint hdR] at heq
  omega

/-! ### 2. Unconditional $L_1$ Cut Dominance and Central Ranking Recovery for $n \le 7$ -/

private def absDiffNat (x y : ℕ) : ℕ :=
  if x ≤ y then y - x else x - y

private lemma absDiffNat_cast_eq {n : ℕ} (a b : Fin n) :
    (absDiffNat a.val b.val : ℝ) = coordAbsDiff a b := by
  rw [absDiffNat, coordAbsDiff_def]
  split_ifs with h
  · rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have hlt : b.val ≤ a.val := Nat.le_of_not_le h
    rw [Nat.cast_sub hlt, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt))]

private lemma four_point_rpow_le_of_le_seven {n : ℕ} (hn : n ≤ 7) {α₀ : ℝ} (hα₀ : 0 < α₀)
    {a b k i j : Fin n} (haj : a < j) (hjb : j ≤ b) (hkj : k < j) (hji : j ≤ i) :
    coordAbsDiff a k ^ α₀ + coordAbsDiff b i ^ α₀ ≤
      coordAbsDiff b k ^ α₀ + coordAbsDiff a i ^ α₀ := by
  set d_bk := absDiffNat b.val k.val
  set d_ai := absDiffNat a.val i.val
  set d_ak := absDiffNat a.val k.val
  set d_bi := absDiffNat b.val i.val
  set A := min d_bk d_ai
  set D := max d_bk d_ai
  set B := min d_ak d_bi
  set C := max d_ak d_bi
  have hlt1 : a.val < b.val := lt_of_lt_of_le haj hjb
  have hlt2 : a.val < i.val := lt_of_lt_of_le haj hji
  have hlt3 : k.val < b.val := lt_of_lt_of_le hkj hjb
  have hlt4 : k.val < i.val := lt_of_lt_of_le hkj hji
  have ha7 : a.val < 7 := lt_of_lt_of_le a.isLt hn
  have hb7 : b.val < 7 := lt_of_lt_of_le b.isLt hn
  have hk7 : k.val < 7 := lt_of_lt_of_le k.isLt hn
  have hi7 : i.val < 7 := lt_of_lt_of_le i.isLt hn
  have hdisj : (B ≤ A ∧ C ≤ D) ∨ (0 < A ∧ A ≤ B ∧ A ≤ C ∧ B * C ≤ A * D) := by
    have hCD : C ≤ D := by
      dsimp only [C, D, d_bk, d_ai, d_ak, d_bi, absDiffNat]
      split_ifs <;> omega
    by_cases hBA : B ≤ A
    · exact Or.inl ⟨hBA, hCD⟩
    · have hA_pos : 0 < A := by
        dsimp only [A, d_bk, d_ai, absDiffNat]
        split_ifs <;> omega
      have hAB : A < B := lt_of_not_ge hBA
      have hBC_le : B ≤ C := min_le_max
      have hsum : A + B + C = D ∧ D ≤ 6 := by
        dsimp only [A, D, B, C, d_bk, d_ai, d_ak, d_bi, absDiffNat] at hAB ⊢
        split_ifs at hAB ⊢ <;> omega
      have hA1 : A = 1 := by omega
      have hB2 : B = 2 := by omega
      refine Or.inr ⟨hA_pos, hAB.le, hAB.le.trans hBC_le, ?_⟩
      rw [hA1, hB2]
      omega
  have hAD : coordAbsDiff b k ^ α₀ + coordAbsDiff a i ^ α₀ = (A : ℝ) ^ α₀ + (D : ℝ) ^ α₀ := by
    rw [← absDiffNat_cast_eq b k, ← absDiffNat_cast_eq a i]
    rcases le_total d_bk d_ai with h | h
    · dsimp only [A, D]; rw [min_eq_left h, max_eq_right h]
    · dsimp only [A, D]; rw [min_eq_right h, max_eq_left h, add_comm]
  have hBC : coordAbsDiff a k ^ α₀ + coordAbsDiff b i ^ α₀ = (B : ℝ) ^ α₀ + (C : ℝ) ^ α₀ := by
    rw [← absDiffNat_cast_eq a k, ← absDiffNat_cast_eq b i]
    rcases le_total d_ak d_bi with h | h
    · dsimp only [B, C]; rw [min_eq_left h, max_eq_right h]
    · dsimp only [B, C]; rw [min_eq_right h, max_eq_left h, add_comm]
  rw [hAD, hBC]
  rcases hdisj with ⟨hBA, hCD⟩ | ⟨hA_pos, hAB, hAC, hBC_AD⟩
  · exact add_le_add (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hBA) hα₀.le)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hCD) hα₀.le)
  · have hA_r : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    let u₁ : ℝ := (B : ℝ) / (A : ℝ)
    let u₂ : ℝ := (C : ℝ) / (A : ℝ)
    have hu₁ : 1 ≤ u₁ := (one_le_div hA_r).mpr (Nat.cast_le.mpr hAB)
    have hu₂ : 1 ≤ u₂ := (one_le_div hA_r).mpr (Nat.cast_le.mpr hAC)
    have hpow₁ : 1 ≤ u₁ ^ α₀ := Real.one_le_rpow hu₁ hα₀.le
    have hpow₂ : 1 ≤ u₂ ^ α₀ := Real.one_le_rpow hu₂ hα₀.le
    have hprod_ge : 0 ≤ (u₁ ^ α₀ - 1) * (u₂ ^ α₀ - 1) :=
      mul_nonneg (sub_nonneg.mpr hpow₁) (sub_nonneg.mpr hpow₂)
    have hmul_eq : u₁ ^ α₀ * u₂ ^ α₀ = (u₁ * u₂) ^ α₀ :=
      (Real.mul_rpow (by linarith) (by linarith)).symm
    have hprod_le : u₁ * u₂ ≤ (D : ℝ) / (A : ℝ) := by
      have hcast : (B : ℝ) * (C : ℝ) ≤ (A : ℝ) * (D : ℝ) := by exact_mod_cast hBC_AD
      dsimp only [u₁, u₂]
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hA_r hA_r) hA_r]
      nlinarith
    have hprod_rpow : (u₁ * u₂) ^ α₀ ≤ ((D : ℝ) / (A : ℝ)) ^ α₀ :=
      Real.rpow_le_rpow (mul_nonneg (by linarith) (by linarith)) hprod_le hα₀.le
    have hdiv_ineq : u₁ ^ α₀ + u₂ ^ α₀ ≤ 1 + ((D : ℝ) / (A : ℝ)) ^ α₀ := by
      linarith
    have hA_rpow_pos : 0 < (A : ℝ) ^ α₀ := Real.rpow_pos_of_pos hA_r α₀
    have hmul_ineq := mul_le_mul_of_nonneg_left hdiv_ineq hA_rpow_pos.le
    have hscale : ∀ x : ℝ, 0 ≤ x → (A : ℝ) ^ α₀ * (x / (A : ℝ)) ^ α₀ = x ^ α₀ := fun x hx ↦ by
      rw [Real.div_rpow hx hA_r.le, mul_div_cancel₀ _ hA_rpow_pos.ne']
    rw [mul_add, mul_add, mul_one, hscale (B : ℝ) (Nat.cast_nonneg _),
      hscale (C : ℝ) (Nat.cast_nonneg _), hscale (D : ℝ) (Nat.cast_nonneg _)] at hmul_ineq
    exact hmul_ineq

private lemma rpow_sub_rpow_ge_min {n : ℕ} {α₀ : ℝ} (hα₀ : 0 < α₀)
    {k i : Fin n} (hki : k < i) :
    min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)) ≤ (i : ℝ) ^ α₀ - (k : ℝ) ^ α₀ := by
  by_cases hk0 : k.val = 0
  · have hi_ge : (1 : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (show 0 < i.val from hk0 ▸ hki)
    have hrpow : (1 : ℝ) ≤ (i : ℝ) ^ α₀ := Real.one_le_rpow hi_ge hα₀.le
    have hk_eq : (k : ℝ) ^ α₀ = 0 := by
      simp [hk0, Real.zero_rpow hα₀.ne']
    rw [hk_eq, sub_zero]
    exact (min_le_left _ _).trans hrpow
  · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hki1 : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hki
    have hi_le_n : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
    have hmono : ((k : ℝ) + 1) ^ α₀ ≤ (i : ℝ) ^ α₀ :=
      Real.rpow_le_rpow (by linarith) hki1 hα₀.le
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α₀) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro x hx
      exact (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [hx.1]))).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun t : ℝ ↦ t ^ α₀) (α₀ * x ^ (α₀ - 1)) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α₀)
      (fun t ↦ α₀ * t ^ (α₀ - 1)) (by linarith) hcont hderiv
    rw [show ((k : ℝ) + 1 - (k : ℝ)) = 1 by ring, div_one] at hslope
    have hc1 : 1 ≤ c := by linarith [hc.1]
    have hcn : c ≤ (n : ℝ) := by linarith [hc.2]
    rcases le_or_gt 1 α₀ with h1α | hα1
    · have hc_pow : 1 ≤ c ^ (α₀ - 1) := Real.one_le_rpow hc1 (by linarith)
      have hge1 : 1 ≤ α₀ * c ^ (α₀ - 1) := by nlinarith
      exact (min_le_left _ _).trans (by linarith)
    · have hc_pow : (n : ℝ) ^ (α₀ - 1) ≤ c ^ (α₀ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hcn (by linarith)
      have hge_min : α₀ * (n : ℝ) ^ (α₀ - 1) ≤ α₀ * c ^ (α₀ - 1) :=
        mul_le_mul_of_nonneg_left hc_pow hα₀.le
      exact (min_le_right _ _).trans (by linarith)

private def permMapPairL1 {n : ℕ} (k i a b : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap (Equiv.swap k a i) b * Equiv.swap k a

private lemma permMapPairL1_first {n : ℕ} {k i a b : Fin n} (hki : k ≠ i) (hab : a ≠ b) :
    permMapPairL1 k i a b k = a := by
  have hne : a ≠ Equiv.swap k a i := fun h ↦
    hki ((Equiv.swap k a).injective ((Equiv.swap_apply_left k a).trans h))
  simp [permMapPairL1, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hab]

private lemma permMapPairL1_second {n : ℕ} (k i a b : Fin n) :
    permMapPairL1 k i a b i = b := by
  simp [permMapPairL1, Equiv.Perm.mul_apply]

private lemma rank_prob_diff_ge_of_cut_le_seven {n : ℕ} (hn : n ≤ 7) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {k j i : Fin n} (hkj : k < j) (hji : j ≤ i) :
    (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
        Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) ≤
      (mallowsMeasure n α₀ β₀ 1).real {π | π k < j} -
        (mallowsMeasure n α₀ β₀ 1).real {π | π i < j} := by
  have hki : k < i := lt_of_lt_of_le hkj hji
  have hn2 : 2 ≤ n := by have := i.isLt; omega
  let p : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1
  let f : Equiv.Perm (Fin n) → ℝ := fun π ↦
    ({σ : Equiv.Perm (Fin n) | σ k < j}.indicator 1 π) -
      ({σ : Equiv.Perm (Fin n) | σ i < j}.indicator 1 π)
  let τ : Equiv.Perm (Fin n) := Equiv.swap k i
  have hLHS : (mallowsMeasure n α₀ β₀ 1).real {π | π k < j} -
      (mallowsMeasure n α₀ β₀ 1).real {π | π i < j} = ∑ π : Equiv.Perm (Fin n), p π * f π := by
    rw [← integral_indicator_one MeasurableSet.of_discrete,
      ← integral_indicator_one MeasurableSet.of_discrete,
      integral_mallowsMeasure, integral_mallowsMeasure, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  have hf_swap : ∀ π : Equiv.Perm (Fin n), f (π * τ) = -f π := fun π ↦ by
    simp only [f, τ, Set.indicator, Set.mem_ofPred_eq, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Pi.one_apply]; ring
  have havg : ∑ π : Equiv.Perm (Fin n), p π * f π =
      (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin n), (p π - p (π * τ)) * f π := by
    have hcomp := (Equiv.sum_comp (Equiv.mulRight τ) fun π ↦ p π * f π).symm
    have hneg : ∑ π : Equiv.Perm (Fin n), p (π * τ) * f (π * τ) =
        -∑ π : Equiv.Perm (Fin n), p (π * τ) * f π := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hf_swap, mul_neg]
    have hsum : (2 : ℝ) * ∑ π : Equiv.Perm (Fin n), p π * f π =
        ∑ π : Equiv.Perm (Fin n), (p π - p (π * τ)) * f π := by
      conv_lhs => rw [two_mul]; rhs; rw [hcomp]; simp only [Equiv.coe_mulRight]; rw [hneg]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hd_swap_sub : ∀ π : Equiv.Perm (Fin n),
      mallowsDist α₀ (π * τ) 1 - mallowsDist α₀ π 1 =
        (coordAbsDiff (π i) k ^ α₀ + coordAbsDiff (π k) i ^ α₀) -
          (coordAbsDiff (π k) k ^ α₀ + coordAbsDiff (π i) i ^ α₀) := fun π ↦ by
    have h1 : mallowsDist α₀ (π * τ) 1 = mallowsDist α₀ π (1 * τ) := by
      rw [← mallowsDist_mul_right α₀ (π * τ) 1 τ, mul_assoc]
      simp [τ]
    rw [h1, mallowsDist_swap_right_sub α₀ π 1 hki.ne]
    simp only [mallowsPowerDiff_def, Equiv.Perm.one_apply, coordAbsDiff_def]; ring
  have hp_le_of_cut : ∀ π : Equiv.Perm (Fin n), π k < j → j ≤ π i → p (π * τ) ≤ p π :=
    fun π hpk hpi ↦ by
    have hle := four_point_rpow_le_of_le_seven hn hα₀ hpk hpi hkj hji
    have hd : mallowsDist α₀ π 1 ≤ mallowsDist α₀ (π * τ) 1 := by
      linarith [hd_swap_sub π]
    exact div_le_div_of_nonneg_right
      (by rw [mallowsWeight_def, mallowsWeight_def, Real.exp_le_exp]; nlinarith)
      (mallowsPartition_pos n α₀ β₀ 1).le
  have hterm_nonneg : ∀ π : Equiv.Perm (Fin n), 0 ≤ (p π - p (π * τ)) * f π := fun π ↦ by
    by_cases h1 : π k < j <;> by_cases h2 : π i < j
    · simp [f, Set.indicator, h1, h2]
    · rw [show f π = 1 by simp [f, Set.indicator, h1, h2], mul_one, sub_nonneg]
      exact hp_le_of_cut π h1 (le_of_not_gt h2)
    · have hp' := hp_le_of_cut (π * τ)
        (by simpa [τ, Equiv.Perm.mul_apply] using h2)
        (by simpa [τ, Equiv.Perm.mul_apply] using le_of_not_gt h1)
      rw [show π * τ * τ = π by simp [τ, mul_assoc]] at hp'
      rw [show f π = -1 by simp [f, Set.indicator, h1, h2]]; linarith
    · simp [f, Set.indicator, h1, h2]
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨n - 1, by omega⟩
  have ha : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]; omega
  let π₀ : Equiv.Perm (Fin n) := permMapPairL1 k i a₀ a₁
  have hπ₀k : π₀ k = a₀ := permMapPairL1_first hki.ne ha
  have hπ₀i : π₀ i = a₁ := permMapPairL1_second k i a₀ a₁
  have hπ₀_ne : π₀ ≠ π₀ * τ := fun heq ↦ by
    have happ := congrArg (· k) heq; simp [τ, Equiv.Perm.mul_apply, hπ₀k, hπ₀i, ha] at happ
  have hfπ₀ : f π₀ = 1 := by
    have hklt : π₀ k < j := by rw [hπ₀k]; exact lt_of_le_of_lt (Nat.zero_le k.val) hkj
    have hilt : ¬(π₀ i < j) := by rw [hπ₀i]; simp [a₁, Fin.lt_def]; omega
    simp [f, Set.indicator, hklt, hilt]
  have htwo : p π₀ - p (π₀ * τ) ≤
      (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin n), (p π - p (π * τ)) * f π := by
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({π₀, π₀ * τ} : Finset (Equiv.Perm (Fin n)))) fun π _ _ ↦ hterm_nonneg π
    rw [Finset.sum_pair hπ₀_ne, hfπ₀, mul_one,
      show (p (π₀ * τ) - p (π₀ * τ * τ)) * f (π₀ * τ) = p π₀ - p (π₀ * τ) by
        rw [show π₀ * τ * τ = π₀ by simp [τ, mul_assoc], hf_swap, hfπ₀]; ring] at hpair
    linarith
  have hd_diff : min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)) ≤
      mallowsDist α₀ (π₀ * τ) 1 - mallowsDist α₀ π₀ 1 := by
    rw [hd_swap_sub π₀, hπ₀k, hπ₀i]
    have h1 : coordAbsDiff a₀ k = (k : ℝ) := by
      rw [coordAbsDiff_def, show (a₀ : ℝ) = 0 by simp [a₀], zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 : coordAbsDiff a₀ i = (i : ℝ) := by
      rw [coordAbsDiff_def, show (a₀ : ℝ) = 0 by simp [a₀], zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
    have h3 : coordAbsDiff a₁ i ≤ coordAbsDiff a₁ k := by
      rw [coordAbsDiff_def, coordAbsDiff_def]
      have ha1_i : (i : ℝ) ≤ (a₁ : ℝ) := by
        have hi : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
        exact_mod_cast hi
      have ha1_k : (k : ℝ) ≤ (a₁ : ℝ) := by
        have hk : k.val ≤ n - 1 := Nat.le_sub_one_of_lt ((Fin.lt_def.mp hki).trans i.isLt)
        exact_mod_cast hk
      rw [abs_of_nonneg (sub_nonneg.mpr ha1_i), abs_of_nonneg (sub_nonneg.mpr ha1_k)]
      linarith [show (k : ℝ) ≤ (i : ℝ) by exact_mod_cast hki.le]
    have hrpow_tail : coordAbsDiff a₁ i ^ α₀ ≤ coordAbsDiff a₁ k ^ α₀ :=
      Real.rpow_le_rpow (coordAbsDiff_nonneg _ _) h3 hα₀.le
    rw [h1, h2]
    linarith [rpow_sub_rpow_ge_min hα₀ hki]
  have hZ_le : mallowsPartition n α₀ β₀ 1 ≤ (Nat.factorial n : ℝ) := by
    rw [mallowsPartition_def]
    calc ∑ π : Equiv.Perm (Fin n), mallowsWeight α₀ β₀ π 1
        ≤ ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) := Finset.sum_le_sum fun π _ ↦ by
          rw [mallowsWeight_def, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ₀.le)
            (mallowsDist_nonneg α₀ π 1)
      _ = (Nat.factorial n : ℝ) := by simp [Fintype.card_perm]
  have hw_ratio : mallowsWeight α₀ β₀ (π₀ * τ) 1 ≤
      Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1))) * mallowsWeight α₀ β₀ π₀ 1 := by
    rw [mallowsWeight_def, mallowsWeight_def, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [hd_diff]
  have hw_lo : Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) ≤ mallowsWeight α₀ β₀ π₀ 1 := by
    rw [mallowsWeight_def, Real.exp_le_exp]
    nlinarith [mallowsDist_le_rpow_add_one hα₀.le π₀ 1]
  have hg₀_pos : 0 < min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)) :=
    lt_min zero_lt_one (mul_pos hα₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _))
  have hexp_lt : Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1))) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have hZ_pos := mallowsPartition_pos n α₀ β₀ 1
  have hp_diff : (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
      Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) ≤ p π₀ - p (π₀ * τ) := by
    calc (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
          Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ)
        ≤ (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
          mallowsWeight α₀ β₀ π₀ 1 / (Nat.factorial n : ℝ) := by gcongr
      _ ≤ (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
          mallowsWeight α₀ β₀ π₀ 1 / mallowsPartition n α₀ β₀ 1 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by linarith) (mallowsWeight_nonneg α₀ β₀ π₀ 1)) hZ_pos hZ_le
      _ ≤ (mallowsWeight α₀ β₀ π₀ 1 - mallowsWeight α₀ β₀ (π₀ * τ) 1) /
          mallowsPartition n α₀ β₀ 1 := div_le_div_of_nonneg_right (by linarith) hZ_pos.le
      _ = p π₀ - p (π₀ * τ) := sub_div _ _ _
  rw [hLHS, havg]
  exact hp_diff.trans htwo

private lemma cut_gap_unit_pos {n : ℕ} (hn2 : 2 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    0 < (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
        Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) := by
  have hg₀_pos : 0 < min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)) :=
    lt_min zero_lt_one (mul_pos hα₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _))
  have hexp_lt : Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1))) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  exact div_pos (mul_pos (by linarith) (Real.exp_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos n))

/-- Strict rank-cut dominance under `mallowsMeasure n α₀ β₀ 1` for all $n \le 7$, $\alpha_0 > 0$,
$\beta_0 > 0$, and indices $k < j \le i$. -/
theorem mallowsMeasure_real_lt_of_cut_le_seven {n : ℕ} (hn : n ≤ 7) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {k j i : Fin n} (hkj : k < j) (hji : j ≤ i) :
    (mallowsMeasure n α₀ β₀ 1).real {π | π i < j} <
      (mallowsMeasure n α₀ β₀ 1).real {π | π k < j} := by
  have hn2 : 2 ≤ n := by have := i.isLt; omega
  linarith [rank_prob_diff_ge_of_cut_le_seven hn hα₀ hβ₀ hkj hji,
    cut_gap_unit_pos hn2 hα₀ hβ₀]

private lemma cut_sum_diff_nonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) (f : Fin n → ℝ)
    (hf : ∀ u v : Fin n, u < j → j ≤ v → σ v < j → f v ≤ f u) :
    0 ≤ (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u), f u) -
      (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j), f u) := by
  let U := Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u)
  let L := Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j)
  let e : U ≃ L := (Finset.equivFinOfCardEq rfl).trans
    (Finset.equivFinOfCardEq (card_cut_upper_eq_lower σ j).symm).symm
  rw [← Finset.sum_coe_sort U f, ← Finset.sum_coe_sort L f,
    ← Equiv.sum_comp e (fun v : L ↦ f v.1), ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun u _ ↦ sub_nonneg.mpr ?_
  have hu := (Finset.mem_filter.mp u.2).2
  have hv := (Finset.mem_filter.mp (e u).2).2
  exact hf u.1 (e u).1 hu.1 hv.1 hv.2

private lemma cut_sum_diff_ge_of_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (j k₀ : Fin n)
    (f : Fin n → ℝ) (g : ℝ) (hk₀ : k₀ < j ∧ j ≤ σ k₀)
    (hg : ∀ v : Fin n, j ≤ v → σ v < j → g ≤ f k₀ - f v)
    (hf : ∀ u v : Fin n, u < j → j ≤ v → σ v < j → f v ≤ f u) :
    g ≤ (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u), f u) -
      (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j), f u) := by
  let U := Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u)
  let L := Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j)
  let e : U ≃ L := (Finset.equivFinOfCardEq rfl).trans
    (Finset.equivFinOfCardEq (card_cut_upper_eq_lower σ j).symm).symm
  have hk₀_mem : k₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩
  rw [← Finset.sum_coe_sort U f, ← Finset.sum_coe_sort L f,
    ← Equiv.sum_comp e (fun v : L ↦ f v.1), ← Finset.sum_sub_distrib]
  have hv₀ := (Finset.mem_filter.mp (e ⟨k₀, hk₀_mem⟩).2).2
  have hterm_ge : g ≤ f k₀ - f (e ⟨k₀, hk₀_mem⟩).1 := hg (e ⟨k₀, hk₀_mem⟩).1 hv₀.1 hv₀.2
  refine hterm_ge.trans (Finset.single_le_sum (f := fun u : U ↦ f u.1 - f (e u).1)
    (fun u _ ↦ sub_nonneg.mpr ?_) (Finset.mem_univ ⟨k₀, hk₀_mem⟩))
  have hu := (Finset.mem_filter.mp u.2).2
  have hv := (Finset.mem_filter.mp (e u).2).2
  exact hf u.1 (e u).1 hu.1 hv.1 hv.2

private lemma expectedMallowsDist_one_sub_ge_l1_of_le_seven {n : ℕ} (hn : n ≤ 7) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {σ : Equiv.Perm (Fin n)} (hne : σ ≠ 1) :
    2 * (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
        Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) ≤
      expectedMallowsDist n α₀ β₀ 1 1 σ - expectedMallowsDist n α₀ β₀ 1 1 1 := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra hn2'
    have hsub : Subsingleton (Equiv.Perm (Fin n)) :=
      ⟨fun σ₁ σ₂ ↦ by ext x; have := (σ₁ x).isLt; have := (σ₂ x).isLt; omega⟩
    exact hne (Subsingleton.elim σ 1)
  obtain ⟨u₀, hu₀⟩ := DFunLike.ne_iff.mp hne
  let S : Finset (Fin n) := Finset.univ.filter (fun u ↦ σ u ≠ u)
  have hS : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩⟩
  let k₀ : Fin n := S.min' hS
  have hk₀_ne : σ k₀ ≠ k₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hlt_min : ∀ u : Fin n, u < k₀ → σ u = u := fun u huk ↦ by
    by_contra hnu
    exact not_le_of_gt huk (S.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩))
  have hk₀_lt : k₀ < σ k₀ := by
    rcases lt_trichotomy (σ k₀) k₀ with hlt | heq | hgt
    · exact absurd (σ.injective (hlt_min (σ k₀) hlt)) hk₀_ne
    · exact absurd heq hk₀_ne
    · exact hgt
  let j₀ : Fin n := σ k₀
  have hj₀_pos : 0 < j₀.val := lt_of_le_of_lt (Nat.zero_le k₀.val) hk₀_lt
  let pcut : Fin n → Fin n → ℝ := fun j u ↦ (mallowsMeasure n α₀ β₀ 1).real {π | π u < j}
  have hcut_nonneg : ∀ j : Fin n,
      0 ≤ (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u), pcut j u) -
        (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j), pcut j u) := fun j ↦
    cut_sum_diff_nonneg σ j (pcut j) fun u v hu hjv _ ↦
      (mallowsMeasure_real_lt_of_cut_le_seven hn hα₀ hβ₀ hu hjv).le
  let ggap := (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
    Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ)
  have hj₀_ge : ggap ≤
      (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < j₀ ∧ j₀ ≤ σ u), pcut j₀ u) -
        (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j₀ ≤ u ∧ σ u < j₀), pcut j₀ u) :=
    cut_sum_diff_ge_of_mem σ j₀ k₀ (pcut j₀) ggap ⟨hk₀_lt, le_rfl⟩
      (fun v hjv _ ↦ rank_prob_diff_ge_of_cut_le_seven hn hα₀ hβ₀ hk₀_lt hjv)
      (fun u v hu hjv _ ↦ (mallowsMeasure_real_lt_of_cut_le_seven hn hα₀ hβ₀ hu hjv).le)
  rw [expectedMallowsDist_l1_sub_one_eq_sum_cut]
  have hsingle := Finset.single_le_sum
    (s := Finset.univ.filter (fun j : Fin n ↦ 0 < j.val))
    (f := fun j : Fin n ↦
      (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u), pcut j u) -
        (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j), pcut j u))
    (fun j _ ↦ hcut_nonneg j) (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_pos⟩)
  change _ ≤ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val),
    ((∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < j ∧ j ≤ σ u), pcut j u) -
      (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j ≤ u ∧ σ u < j), pcut j u))
  have h2ggap : (2 : ℝ) * ggap =
      2 * (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
        Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) := by
    dsimp [ggap]; ring
  linarith [h2ggap, hj₀_ge.trans hsingle]

/-- For $n \le 7$, $\alpha_0 > 0$, $\beta_0 > 0$, and any $\sigma \ne \sigma_0$, $\sigma_0$
achieves strictly smaller expected $L_1$ distance than $\sigma$. -/
theorem expectedMallowsDist_lt_of_ne_l1_of_le_seven {n : ℕ} (hn : n ≤ 7) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (σ₀ : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hne : σ ≠ σ₀) :
    expectedMallowsDist n α₀ β₀ 1 σ₀ σ₀ < expectedMallowsDist n α₀ β₀ 1 σ₀ σ := by
  have hne1 : σ * σ₀⁻¹ ≠ 1 := mt mul_inv_eq_one.mp hne
  have hn2 : 2 ≤ n := by
    by_contra hn2'
    have hsub : Subsingleton (Equiv.Perm (Fin n)) :=
      ⟨fun σ₁ σ₂ ↦ by ext x; have := (σ₁ x).isLt; have := (σ₂ x).isLt; omega⟩
    exact hne (Subsingleton.elim σ σ₀)
  rw [expectedMallowsDist_eq_one n α₀ β₀ 1 σ₀ σ₀, mul_inv_cancel,
    expectedMallowsDist_eq_one n α₀ β₀ 1 σ₀ σ]
  have hge := expectedMallowsDist_one_sub_ge_l1_of_le_seven hn hα₀ hβ₀ hne1
  have hpos : 0 < 2 * (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
      Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) := by
    have h1 := cut_gap_unit_pos hn2 hα₀ hβ₀
    have h2 : 2 * (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
        Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) =
        2 * ((1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
          Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ)) := by ring
    linarith
  linarith

/-- For all $n \le 7$, $\alpha_0 > 0$, $\beta_0 > 0$, and $\sigma_0 \in S_n$, the global
minimizers of expected $L_1$ distance equal $\{\sigma_0\}$. -/
theorem argmin_expectedMallowsDist_l1_eq_singleton_of_le_seven {n : ℕ} (hn : n ≤ 7)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (σ₀ : Equiv.Perm (Fin n)) :
    {σ : Equiv.Perm (Fin n) |
      IsMinOn (fun τ ↦ ∫ π, mallowsDist 1 π τ ∂mallowsMeasure n α₀ β₀ σ₀) Set.univ σ} =
      {σ₀} := by
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsMinOn, IsMinFilter,
    Filter.eventually_principal, Set.mem_univ, forall_true_left, ← expectedMallowsDist_def]
  refine ⟨fun hmin ↦ by_contra fun hne ↦ not_lt_of_ge (hmin σ₀)
    (expectedMallowsDist_lt_of_ne_l1_of_le_seven hn hα₀ hβ₀ σ₀ hne), fun hσ τ ↦ ?_⟩
  rcases eq_or_ne τ σ₀ with rfl | hτ
  · rw [hσ]
  · exact hσ ▸ (expectedMallowsDist_lt_of_ne_l1_of_le_seven hn hα₀ hβ₀ σ₀ hτ).le

private lemma slln_l1_diff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)} {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : Pairwise (fun l₁ l₂ ↦ obs l₁ ⟂ᵢ[P] obs l₂))
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    (τ : Equiv.Perm (Fin n)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (∑ l ∈ Finset.range m,
        (mallowsDist 1 (obs l ω) τ - mallowsDist 1 (obs l ω) σ₀)) / (m : ℝ)) atTop
      (𝓝 (expectedMallowsDist n α₀ β₀ 1 σ₀ τ - expectedMallowsDist n α₀ β₀ 1 σ₀ σ₀)) := by
  let g : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsDist 1 π τ - mallowsDist 1 π σ₀
  have hg_meas : Measurable g := Measurable.of_discrete
  have hX_ident_mallows : ∀ l, IdentDistrib (g ∘ obs l) g P (mallowsMeasure n α₀ β₀ σ₀) :=
    fun l ↦ (h_ident l).comp hg_meas
  have hX_ident : ∀ l, IdentDistrib (g ∘ obs l) (g ∘ obs 0) P P :=
    fun l ↦ (hX_ident_mallows l).trans (hX_ident_mallows 0).symm
  have hX_int : Integrable (g ∘ obs 0) P :=
    (hX_ident_mallows 0).integrable_iff.mpr (integrable_mallowsMeasure α₀ β₀ σ₀ g)
  have hX_indep : Pairwise (fun l₁ l₂ ↦ (g ∘ obs l₁) ⟂ᵢ[P] (g ∘ obs l₂)) :=
    fun _ _ hne ↦ (h_indep hne).comp hg_meas hg_meas
  have hexp : P[g ∘ obs 0] =
      expectedMallowsDist n α₀ β₀ 1 σ₀ τ - expectedMallowsDist n α₀ β₀ 1 σ₀ σ₀ := by
    rw [(hX_ident_mallows 0).integral_eq,
      integral_sub (integrable_mallowsMeasure α₀ β₀ σ₀ _) (integrable_mallowsMeasure α₀ β₀ σ₀ _),
      ← expectedMallowsDist_def, ← expectedMallowsDist_def]
  exact hexp ▸ ProbabilityTheory.strong_law_ae_real (fun l ↦ g ∘ obs l) hX_int hX_indep hX_ident

/-- Under pairwise independent Mallows observations with $n \le 7$, $\alpha_0 > 0$, $\beta_0 > 0$,
any empirical $L_1$ minimizer $\hat{\sigma}_m$ equals $\sigma_0$ eventually almost surely. -/
theorem eventually_centralRanking_l1_eq_ae_of_le_seven {n : ℕ} (hn : n ≤ 7)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (σ₀ : Equiv.Perm (Fin n)) {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : Pairwise (fun l₁ l₂ ↦ obs l₁ ⟂ᵢ[P] obs l₂))
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hmin : ∀ m ω, IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ)
      Set.univ (σ_hat m ω)) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀ := by
  have hall := ae_all_iff.mpr (slln_l1_diff P h_indep h_ident)
  filter_upwards [hall] with ω hω
  have hτ_ev : ∀ τ ∈ Finset.univ.erase σ₀, ∀ᶠ m in atTop,
      0 < (∑ l ∈ Finset.range m,
        (mallowsDist 1 (obs l ω) τ - mallowsDist 1 (obs l ω) σ₀)) / (m : ℝ) := fun τ hτ ↦
    (hω τ).eventually (lt_mem_nhds (sub_pos.mpr
      (expectedMallowsDist_lt_of_ne_l1_of_le_seven hn hα₀ hβ₀ σ₀
        (Finset.ne_of_mem_erase hτ))))
  rw [← Filter.eventually_all_finset] at hτ_ev
  filter_upwards [hτ_ev, Filter.Ici_mem_atTop 1] with m hm hm1
  by_contra hne
  have hdiv := hm (σ_hat m ω) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  have hsum_pos := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm1)).mp hdiv
  rw [Finset.sum_sub_distrib, sub_pos] at hsum_pos
  exact not_lt_of_ge (hmin m ω (Set.mem_univ σ₀)) hsum_pos

private lemma tendsto_sum_zero_l1 {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 0)) : Tendsto (fun m ↦ ∑ x ∈ s, f x m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Almost-sure and in-probability consistency for the Step 1 empirical $L_1$ central ranking
estimator when $n \le 7$, $\alpha_0 > 0$, and $\beta_0 > 0$. -/
theorem tendsto_step1CentralRanking_l1_ae_and_prob_of_le_seven {n : ℕ} (hn : n ≤ 7)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (σ₀ : Equiv.Perm (Fin n)) {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : iIndepFun obs P)
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hmin : ∀ m ω, IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ)
      Set.univ (σ_hat m ω)) :
    (∀ᵐ ω ∂P, Tendsto (fun m ↦ σ_hat m ω) atTop (𝓝 σ₀)) ∧
      Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) := by
  have hpair : Pairwise (fun l₁ l₂ ↦ obs l₁ ⟂ᵢ[P] obs l₂) := fun _ _ hne ↦ h_indep.indepFun hne
  have hev := eventually_centralRanking_l1_eq_ae_of_le_seven hn P hα₀ hβ₀ σ₀ hpair h_ident hmin
  have hae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ σ_hat m ω) atTop (𝓝 σ₀) := by
    filter_upwards [hev] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ hm ↦ hm.symm)
  let Z : Equiv.Perm (Fin n) → ℕ → Ω → ℝ := fun τ m ω ↦
    (∑ l ∈ Finset.range m, (mallowsDist 1 (obs l ω) τ - mallowsDist 1 (obs l ω) σ₀)) / (m : ℝ)
  let μ_diff : Equiv.Perm (Fin n) → ℝ := fun τ ↦
    expectedMallowsDist n α₀ β₀ 1 σ₀ τ - expectedMallowsDist n α₀ β₀ 1 σ₀ σ₀
  have h_in_meas : ∀ τ ∈ Finset.univ.erase σ₀,
      Tendsto (fun m ↦ P.real {ω | μ_diff τ ≤ |Z τ m ω - μ_diff τ|}) atTop (𝓝 0) := by
    intro τ hτ
    let gτ : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsDist 1 π τ - mallowsDist 1 π σ₀
    have hgτ : Measurable gτ := Measurable.of_discrete
    have hmeas : ∀ m, AEStronglyMeasurable (Z τ m) P := fun m ↦ by
      simp_rw [Z, div_eq_inv_mul, ← smul_eq_mul]
      exact AEStronglyMeasurable.const_smul
        (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
          (hgτ.comp_aemeasurable (h_ident l).aemeasurable_fst).aestronglyMeasurable) ((m : ℝ)⁻¹)
    have htm := tendstoInMeasure_of_tendsto_ae hmeas (slln_l1_diff P hpair h_ident τ)
    have hpos : 0 < μ_diff τ := sub_pos.mpr
      (expectedMallowsDist_lt_of_ne_l1_of_le_seven hn hα₀ hβ₀ σ₀ (Finset.ne_of_mem_erase hτ))
    simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp htm) (μ_diff τ) hpos
  have hprob : Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_sum_zero_l1 (Finset.univ.erase σ₀) h_in_meas)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with m _
    have hsub : {ω | σ_hat m ω ≠ σ₀} ⊆
        ⋃ τ ∈ Finset.univ.erase σ₀, {ω | μ_diff τ ≤ |Z τ m ω - μ_diff τ|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
      refine ⟨σ_hat m ω, Finset.mem_erase.mpr ⟨hω, Finset.mem_univ _⟩, ?_⟩
      have hZ_nonpos : Z (σ_hat m ω) m ω ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (by rw [Finset.sum_sub_distrib]; exact sub_nonpos.mpr (hmin m ω (Set.mem_univ σ₀)))
          (Nat.cast_nonneg m)
      have hpos : 0 < μ_diff (σ_hat m ω) :=
        sub_pos.mpr (expectedMallowsDist_lt_of_ne_l1_of_le_seven hn hα₀ hβ₀ σ₀ hω)
      rw [abs_of_neg (by linarith)]; linarith
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le (Finset.univ.erase σ₀) _)
  exact ⟨hae, hprob⟩

/-- Explicit $\beta_0$-dependent lower bound on `centralRankingGap n α₀ β₀ 1` for $2 \le n \le 7$,
$\alpha_0 > 0$, and $\beta_0 > 0$. -/
theorem centralRankingGap_ge_explicit_l1_of_le_seven {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    2 * (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
        Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) ≤
      centralRankingGap n α₀ β₀ 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hswap_ne : Equiv.swap i₀ i₁ ≠ (1 : Equiv.Perm (Fin n)) := fun h ↦ by
    have happ := congrArg (· i₀) h
    simp [i₀, i₁, Fin.ext_iff] at happ
  have hne_set : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).Nonempty :=
    ⟨Equiv.swap i₀ i₁, Finset.mem_erase.mpr ⟨hswap_ne, Finset.mem_univ _⟩⟩
  rw [centralRankingGap_def]; simp only [hne_set, ↓reduceDIte]
  exact (Finset.le_inf'_iff hne_set _).mpr fun σ hσ ↦
    expectedMallowsDist_one_sub_ge_l1_of_le_seven hn7 hα₀ hβ₀ (Finset.ne_of_mem_erase hσ)

/-- Strict positivity of `centralRankingGap n α₀ β₀ 1` for $2 \le n \le 7$, $\alpha_0 > 0$,
and $\beta_0 > 0$. -/
theorem centralRankingGap_pos_l1_of_le_seven {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    0 < centralRankingGap n α₀ β₀ 1 := by
  have hge := centralRankingGap_ge_explicit_l1_of_le_seven hn2 hn7 hα₀ hβ₀
  have h1 := cut_gap_unit_pos hn2 hα₀ hβ₀
  have h2 : 2 * (1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
      Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) =
      2 * ((1 - Real.exp (-β₀ * min (1 : ℝ) (α₀ * (n : ℝ) ^ (α₀ - 1)))) *
        Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ)) := by ring
  linarith

/-- Finite-sample Hoeffding concentration bound for any empirical $L_1$ central ranking minimizer
when $n \le 7$, $\alpha_0 > 0$, and $\beta_0 > 0$. -/
theorem measureReal_centralRanking_l1_ne_le_exp_of_le_seven {n : ℕ} (hn7 : n ≤ 7)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (σ₀ : Equiv.Perm (Fin n)) {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : iIndepFun obs P)
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hmin : ∀ m ω, IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ)
      Set.univ (σ_hat m ω))
    (m : ℕ) :
    P.real {ω | σ_hat m ω ≠ σ₀} ≤
      (Nat.factorial n : ℝ) *
        Real.exp (-(m : ℝ) * (centralRankingGap n α₀ β₀ 1) ^ 2 / (2 * (n : ℝ) ^ (4 : ℝ))) := by
  by_cases hn : n < 2
  · have hsub : Subsingleton (Equiv.Perm (Fin n)) :=
      ⟨fun σ₁ σ₂ ↦ by ext x; have := (σ₁ x).isLt; have := (σ₂ x).isLt; omega⟩
    have hemp : {ω : Ω | σ_hat m ω ≠ σ₀} = ∅ := by
      ext ω; simp [Subsingleton.elim (σ_hat m ω) σ₀]
    rw [hemp, measureReal_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  push Not at hn
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    have h1 : P.real {ω | σ_hat 0 ω ≠ σ₀} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
        (by rw [measureReal_def, measure_univ, ENNReal.toReal_one])
    exact h1.trans (by exact_mod_cast Nat.factorial_pos n)
  let δ : ℝ := centralRankingGap n α₀ β₀ 1
  have hδ_pos : 0 < δ := centralRankingGap_pos_l1_of_le_seven hn hn7 hα₀ hβ₀
  let L : ℝ := (n : ℝ) ^ (2 : ℕ)
  have hL_pos : 0 < L := pow_pos (by exact_mod_cast (by omega : 0 < n)) 2
  let c : ℝ≥0 := (‖L - (-L)‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
    have hnorm : (‖L - (-L)‖₊ : ℝ) = 2 * L := by
      rw [coe_nnNorm, sub_neg_eq_add, ← two_mul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    calc (c : ℝ) = ((‖L - (-L)‖₊ : ℝ) / 2) ^ 2 := by norm_cast
      _ = L ^ (2 : ℕ) := by rw [hnorm]; ring
      _ = (n : ℝ) ^ (4 : ℕ) := by dsimp [L]; ring
      _ = (n : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
  have hτ_bound : ∀ τ ∈ Finset.univ.erase σ₀,
      P.real {ω | ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ ≤
        ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) σ₀} ≤
      Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (n : ℝ) ^ (4 : ℝ))) := by
    intro τ hτ
    have hne : τ ≠ σ₀ := Finset.ne_of_mem_erase hτ
    let g : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsDist 1 π σ₀ - mallowsDist 1 π τ
    have hg_meas : Measurable g := Measurable.of_discrete
    let Y : ℕ → Ω → ℝ := fun l ω ↦ g (obs l ω)
    let μY : ℕ → ℝ := fun l ↦ P[Y l]
    let X : ℕ → Ω → ℝ := fun l ω ↦ Y l ω - μY l
    have hg_bound : ∀ π σ : Equiv.Perm (Fin n), mallowsDist 1 π σ ≤ L := fun π σ ↦ by
      have hb := mallowsDist_le_rpow_add_one zero_le_one π σ
      simpa only [L, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] using hb
    have hg_Icc : ∀ π : Equiv.Perm (Fin n), g π ∈ Set.Icc (-L) L := fun π ↦
      ⟨by linarith [mallowsDist_nonneg 1 π σ₀, hg_bound π τ],
       by linarith [hg_bound π σ₀, mallowsDist_nonneg 1 π τ]⟩
    have hY_ident : ∀ l, IdentDistrib (Y l) g P (mallowsMeasure n α₀ β₀ σ₀) :=
      fun l ↦ (h_ident l).comp hg_meas
    have hY_mean : ∀ l, μY l =
        expectedMallowsDist n α₀ β₀ 1 σ₀ σ₀ - expectedMallowsDist n α₀ β₀ 1 σ₀ τ := fun l ↦ by
      dsimp only [μY]
      rw [(hY_ident l).integral_eq,
        integral_sub (integrable_mallowsMeasure α₀ β₀ σ₀ _) (integrable_mallowsMeasure α₀ β₀ σ₀ _),
        ← expectedMallowsDist_def, ← expectedMallowsDist_def]
    have hX_subG : ∀ l < m, HasSubgaussianMGF (X l) c P := fun l _ ↦
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        (hg_meas.comp_aemeasurable (h_ident l).aemeasurable_fst)
        (Filter.Eventually.of_forall fun ω ↦ hg_Icc (obs l ω))
    have hX_indep : iIndepFun X P :=
      h_indep.comp (fun l π ↦ g π - μY l) (fun _ ↦ Measurable.of_discrete)
    have hsub_ev : {ω | ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ ≤
        ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) σ₀} ⊆
        {ω | (m : ℝ) * δ ≤ ∑ l ∈ Finset.range m, X l ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsum_X : ∑ l ∈ Finset.range m, X l ω =
          (∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) σ₀ -
            ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ) +
          (m : ℝ) * (expectedMallowsDist n α₀ β₀ 1 σ₀ τ -
            expectedMallowsDist n α₀ β₀ 1 σ₀ σ₀) := by
        simp only [X, Y, g, hY_mean, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]; ring
      rw [hsum_X]
      nlinarith [centralRankingGap_le_sub_of_ne α₀ β₀ 1 σ₀ hne, Nat.cast_nonneg (α := ℝ) m]
    have hhoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hX_indep hX_subG
      (ε := (m : ℝ) * δ) (by positivity)
    refine (measureReal_mono hsub_ev (measure_ne_top P _)).trans (hhoeff.trans_eq ?_)
    congr 1; rw [hc_val]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    field_simp [hm_ne, hL_pos.ne']
  have hbad_sub : {ω | σ_hat m ω ≠ σ₀} ⊆
      ⋃ τ ∈ Finset.univ.erase σ₀,
        {ω | ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ ≤
          ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) σ₀} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    exact ⟨σ_hat m ω, Finset.mem_erase.mpr ⟨hω, Finset.mem_univ _⟩,
      hmin m ω (Set.mem_univ σ₀)⟩
  calc
    P.real {ω | σ_hat m ω ≠ σ₀}
      ≤ ∑ τ ∈ Finset.univ.erase σ₀,
          P.real {ω | ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ ≤
            ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) σ₀} :=
        (measureReal_mono hbad_sub (measure_ne_top P _)).trans
          (measureReal_biUnion_finset_le (Finset.univ.erase σ₀) _)
    _ ≤ ∑ _τ ∈ Finset.univ.erase σ₀,
          Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (n : ℝ) ^ (4 : ℝ))) :=
        Finset.sum_le_sum hτ_bound
    _ = ((Finset.univ.erase σ₀).card : ℝ) *
          Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (n : ℝ) ^ (4 : ℝ))) := by simp
    _ ≤ (Nat.factorial n : ℝ) *
          Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (n : ℝ) ^ (4 : ℝ))) := by
        gcongr
        have hcard : (Finset.univ.erase σ₀).card ≤ Fintype.card (Equiv.Perm (Fin n)) :=
          Finset.card_le_univ _
        rw [Fintype.card_perm, Fintype.card_fin] at hcard
        exact_mod_cast hcard

/-! ### 3. Counterexample to Marginal Dominance and Inversion-Swap Proof at $\tilde{\alpha} = 1$ -/

private def swapFourFiveFin6 : Equiv.Perm (Fin 6) :=
  Equiv.swap (4 : Fin 6) (5 : Fin 6)

private noncomputable def coordDiffFourFive (η : ℝ) (x : Fin 6) : ℝ :=
  mallowsCoordDist η x 5 - mallowsCoordDist η x 4

private lemma mallowsDist_mul_swapFourFive_sub (η : ℝ) (π : Equiv.Perm (Fin 6)) :
    mallowsDist η (π * swapFourFiveFin6) 1 - mallowsDist η π 1 =
      coordDiffFourFive η (π 4) - coordDiffFourFive η (π 5) := by
  have h1 : mallowsDist η (π * swapFourFiveFin6) 1 = mallowsDist η π (1 * swapFourFiveFin6) := by
    rw [← mallowsDist_mul_right η (π * swapFourFiveFin6) 1 swapFourFiveFin6, mul_assoc]
    simp [swapFourFiveFin6]
  rw [h1, one_mul]
  have h := mallowsDist_swap_right_sub η π 1 (by decide : (4 : Fin 6) ≠ 5)
  rw [one_mul] at h; rw [swapFourFiveFin6, h]
  simp only [Equiv.Perm.one_apply, coordDiffFourFive, mallowsCoordDist_def,
    coordAbsDiff_def, mallowsPowerDiff_def]
  have hf4 : ((4 : Fin 6) : ℝ) = 4 := rfl
  have hf5 : ((5 : Fin 6) : ℝ) = 5 := rfl
  rw [hf4, hf5]; ring

private lemma sum_perm_fin6_pair45 (K : Fin 6 → Fin 6 → ℝ) :
    ∑ π : Equiv.Perm (Fin 6), K (π 4) (π 5) =
      24 * ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag, K p.1 p.2 := by
  have hpair_eq : ∀ p ∈ (Finset.univ : Finset (Fin 6)).offDiag,
      ∑ π : Equiv.Perm (Fin 6), K (π 4) (π 5) =
        ∑ π : Equiv.Perm (Fin 6), K (π p.1) (π p.2) := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have h45 : (4 : Fin 6) ≠ (5 : Fin 6) := by decide
    let σ : Equiv.Perm (Fin 6) :=
      Equiv.swap (Equiv.swap (4 : Fin 6) p.1 5) p.2 * Equiv.swap 4 p.1
    have hne : p.1 ≠ Equiv.swap (4 : Fin 6) p.1 5 := fun h ↦
      h45 ((Equiv.swap 4 p.1).injective ((Equiv.swap_apply_left 4 p.1).trans h))
    have h4 : σ 4 = p.1 := by
      simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hp_ne]
    have h5 : σ 5 = p.2 := by simp [σ, Equiv.Perm.mul_apply]
    refine (Equiv.sum_comp (Equiv.mulRight σ) fun π ↦ K (π 4) (π 5)).symm.trans ?_
    exact Finset.sum_congr rfl fun π _ ↦ by simp [Equiv.Perm.mul_apply, h4, h5]
  have h30 : (30 : ℝ) * ∑ π : Equiv.Perm (Fin 6), K (π 4) (π 5) =
      ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag,
        ∑ π : Equiv.Perm (Fin 6), K (π p.1) (π p.2) := by
    have hcard : ((Finset.univ : Finset (Fin 6)).offDiag.card : ℝ) = 30 := by
      exact_mod_cast (by decide : (Finset.univ : Finset (Fin 6)).offDiag.card = 30)
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl hpair_eq
  rw [Finset.sum_comm] at h30
  have hoff : ∀ π : Equiv.Perm (Fin 6),
      ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag, K (π p.1) (π p.2) =
        ∑ q ∈ (Finset.univ : Finset (Fin 6)).offDiag, K q.1 q.2 := fun π ↦
    Finset.sum_nbij' (fun p ↦ (π p.1, π p.2)) (fun q ↦ (π⁻¹ q.1, π⁻¹ q.2))
      (fun p hp ↦ by
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
        exact π.injective.ne hp)
      (fun q hq ↦ by
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢
        exact π.symm.injective.ne hq)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  have h720 : ∑ π : Equiv.Perm (Fin 6),
      ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag, K (π p.1) (π p.2) =
      720 * ∑ q ∈ (Finset.univ : Finset (Fin 6)).offDiag, K q.1 q.2 := by
    rw [Finset.sum_congr rfl fun π _ ↦ hoff π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; norm_num [Nat.factorial]
  linarith

private lemma margin45_diff_at_zero (α₀ : ℝ) :
    (mallowsMeasure 6 α₀ 0 1).real {π | π 4 < (1 : Fin 6)} -
      (mallowsMeasure 6 α₀ 0 1).real {π | π 5 < (1 : Fin 6)} = 0 := by
  let f : Equiv.Perm (Fin 6) → ℝ := fun π ↦
    (if π 4 < (1 : Fin 6) then 1 else 0) - (if π 5 < (1 : Fin 6) then 1 else 0)
  have hLHS : (mallowsMeasure 6 α₀ 0 1).real {π | π 4 < (1 : Fin 6)} -
      (mallowsMeasure 6 α₀ 0 1).real {π | π 5 < (1 : Fin 6)} =
      ∑ π : Equiv.Perm (Fin 6), (1 / mallowsPartition 6 α₀ 0 1) * f π := by
    rw [← integral_indicator_one MeasurableSet.of_discrete,
      ← integral_indicator_one MeasurableSet.of_discrete,
      integral_mallowsMeasure, integral_mallowsMeasure, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [mallowsWeight_def, neg_zero, zero_mul, Real.exp_zero, f, Set.indicator,
      Set.mem_ofPred_eq, Pi.one_apply]
    ring
  have hf_swap : ∀ π : Equiv.Perm (Fin 6), f (π * swapFourFiveFin6) = -f π := fun π ↦ by
    simp only [f, swapFourFiveFin6, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]; ring
  have hsum0 : ∑ π : Equiv.Perm (Fin 6), f π = 0 := by
    have hcomp := (Equiv.sum_comp (Equiv.mulRight swapFourFiveFin6) f).symm
    have hneg : ∑ π : Equiv.Perm (Fin 6), f ((Equiv.mulRight swapFourFiveFin6) π) =
        -∑ π : Equiv.Perm (Fin 6), f π := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.coe_mulRight, hf_swap]
    linarith
  rw [hLHS, ← Finset.mul_sum, hsum0, mul_zero]

private lemma deriv_margin45_diff_at_zero (α₀ : ℝ) :
    HasDerivAt
      (fun β ↦ (mallowsMeasure 6 α₀ β 1).real {π | π 4 < (1 : Fin 6)} -
        (mallowsMeasure 6 α₀ β 1).real {π | π 5 < (1 : Fin 6)})
      ((1 / 30 : ℝ) *
        (6 * coordDiffFourFive α₀ 0 - ∑ x : Fin 6, coordDiffFourFive α₀ x))
      0 := by
  let f : Equiv.Perm (Fin 6) → ℝ := fun π ↦
    (if π 4 < (1 : Fin 6) then 1 else 0) - (if π 5 < (1 : Fin 6) then 1 else 0)
  let N : ℝ → ℝ := fun β ↦ ∑ π : Equiv.Perm (Fin 6), mallowsWeight α₀ β π 1 * f π
  have hfun : (fun β ↦ (mallowsMeasure 6 α₀ β 1).real {π | π 4 < (1 : Fin 6)} -
      (mallowsMeasure 6 α₀ β 1).real {π | π 5 < (1 : Fin 6)}) =
      fun β ↦ N β / mallowsPartition 6 α₀ β 1 := by
    ext β
    rw [← integral_indicator_one MeasurableSet.of_discrete,
      ← integral_indicator_one MeasurableSet.of_discrete,
      integral_mallowsMeasure, integral_mallowsMeasure, ← Finset.sum_sub_distrib]
    simp only [N, f, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]; ring
  have hf_swap : ∀ π : Equiv.Perm (Fin 6), f (π * swapFourFiveFin6) = -f π := fun π ↦ by
    simp only [f, swapFourFiveFin6, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]; ring
  have hN0 : N 0 = 0 := by
    have hw0 : ∀ π : Equiv.Perm (Fin 6), mallowsWeight α₀ 0 π 1 = 1 := fun _ ↦ by
      simp [mallowsWeight_def]
    simp only [N, hw0, one_mul]
    have hcomp := (Equiv.sum_comp (Equiv.mulRight swapFourFiveFin6) f).symm
    have hneg : ∑ π : Equiv.Perm (Fin 6), f ((Equiv.mulRight swapFourFiveFin6) π) =
        -∑ π : Equiv.Perm (Fin 6), f π := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.coe_mulRight, hf_swap]
    linarith
  have hZ0 : mallowsPartition 6 α₀ 0 1 = 720 := by
    simp only [mallowsPartition_def, mallowsWeight_def, neg_zero, zero_mul, Real.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]; norm_num [Nat.factorial]
  have hN_deriv : HasDerivAt N
      (∑ π : Equiv.Perm (Fin 6), (-mallowsDist α₀ π 1 * mallowsWeight α₀ 0 π 1) * f π) 0 :=
    HasDerivAt.fun_sum fun π _ ↦ (hasDerivAt_mallowsWeight_beta α₀ 0 π 1).mul_const (f π)
  have hquot := hN_deriv.div (hasDerivAt_mallowsPartition_beta 6 α₀ 0 1) (by rw [hZ0]; norm_num)
  rw [hfun]; refine hquot.congr_deriv ?_
  rw [hN0, zero_mul, sub_zero, hZ0]
  have hw0 : ∀ π : Equiv.Perm (Fin 6), mallowsWeight α₀ 0 π 1 = 1 := fun _ ↦ by
    simp [mallowsWeight_def]
  simp only [hw0, mul_one]
  let S := ∑ π : Equiv.Perm (Fin 6), (-mallowsDist α₀ π 1) * f π
  let hInd : Fin 6 → ℝ := fun x ↦ if x < (1 : Fin 6) then 1 else 0
  have hS_avg : S = (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin 6),
      (coordDiffFourFive α₀ (π 4) - coordDiffFourFive α₀ (π 5)) *
        (hInd (π 4) - hInd (π 5)) := by
    have hcomp := (Equiv.sum_comp (Equiv.mulRight swapFourFiveFin6)
      fun π ↦ (-mallowsDist α₀ π 1) * f π).symm
    have htwo : 2 * S = ∑ π : Equiv.Perm (Fin 6),
        (mallowsDist α₀ (π * swapFourFiveFin6) 1 - mallowsDist α₀ π 1) * f π := by
      rw [two_mul]; dsimp only [S]; conv_lhs => rhs; rw [hcomp]; simp only [Equiv.coe_mulRight]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun π _ ↦ by rw [hf_swap π]; ring
    have htwo' : 2 * S = ∑ π : Equiv.Perm (Fin 6),
        (coordDiffFourFive α₀ (π 4) - coordDiffFourFive α₀ (π 5)) *
          (hInd (π 4) - hInd (π 5)) := by
      rw [htwo]
      exact Finset.sum_congr rfl fun π _ ↦ by rw [mallowsDist_mul_swapFourFive_sub α₀ π]
    linarith
  have hpair := sum_perm_fin6_pair45 fun x y ↦
    (coordDiffFourFive α₀ x - coordDiffFourFive α₀ y) * (hInd x - hInd y)
  have hoff_eq : ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag,
      (coordDiffFourFive α₀ p.1 - coordDiffFourFive α₀ p.2) * (hInd p.1 - hInd p.2) =
      2 * (6 * coordDiffFourFive α₀ 0 - ∑ x : Fin 6, coordDiffFourFive α₀ x) := by
    have hdiag : ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag,
        (coordDiffFourFive α₀ p.1 - coordDiffFourFive α₀ p.2) * (hInd p.1 - hInd p.2) =
        ∑ x : Fin 6, ∑ y : Fin 6,
          (coordDiffFourFive α₀ x - coordDiffFourFive α₀ y) * (hInd x - hInd y) := by
      rw [← Finset.sum_product']
      refine Finset.sum_subset (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩) fun p _ hp ↦ ?_
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, not_not] at hp; rw [hp]; ring
    have hsum_h : ∑ x : Fin 6, hInd x = 1 := by simp [hInd, Fin.lt_def]
    have hsum_gh : ∑ x : Fin 6, coordDiffFourFive α₀ x * hInd x = coordDiffFourFive α₀ 0 := by
      simp [hInd, Fin.lt_def]
    rw [hdiag]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hpull : ∑ x : Fin 6, coordDiffFourFive α₀ x * (6 * hInd x) =
        6 * ∑ x : Fin 6, coordDiffFourFive α₀ x * hInd x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, hsum_h, hsum_gh]
    ring
  change S * 720 / 720 ^ 2 = _
  rw [hS_avg, hpair, hoff_eq]; ring

private lemma quarter_rpow_four_five :
    (14142 / 10000 : ℝ) ≤ (4 : ℝ) ^ (1 / 4 : ℝ) ∧
      (5 : ℝ) ^ (1 / 4 : ℝ) ≤ (14954 / 10000 : ℝ) := by
  have hle : ∀ {q x : ℝ}, 0 ≤ q → q ^ (4 : ℕ) ≤ x → q ≤ x ^ (1 / 4 : ℝ) := fun hq hqx ↦
    calc _ = (_ ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hq]; norm_num
      _ ≤ _ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (pow_nonneg hq 4) hqx (by norm_num)
  have hge : ∀ {x q : ℝ}, 0 ≤ x → 0 ≤ q → x ≤ q ^ (4 : ℕ) → x ^ (1 / 4 : ℝ) ≤ q :=
    fun hx hq hxq ↦
      calc _ ^ (1 / 4 : ℝ) ≤ (_ ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hx hxq (by norm_num)
        _ = _ := by rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hq]; norm_num
  exact ⟨hle (by norm_num) (by norm_num), hge (by norm_num) (by norm_num) (by norm_num)⟩

private lemma deriv_margin45_quarter_neg :
    6 * coordDiffFourFive (1 / 4) 0 - ∑ x : Fin 6, coordDiffFourFive (1 / 4) x < 0 := by
  obtain ⟨h4, h5⟩ := quarter_rpow_four_five
  simp only [Fin.sum_univ_six, coordDiffFourFive, mallowsCoordDist_def, coordAbsDiff_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hc3 : ((3 : Fin 6) : ℝ) = 3 := rfl
  have hc4 : ((4 : Fin 6) : ℝ) = 4 := rfl
  have hc5 : ((5 : Fin 6) : ℝ) = 5 := rfl
  rw [hc3, hc4, hc5]
  norm_num [abs_of_pos, abs_of_neg]
  linarith

private lemma expected_l1_swap45_diff (β₀ : ℝ) :
    let σ : Equiv.Perm (Fin 6) :=
      ⟨![2, 3, 4, 5, 1, 0], ![5, 4, 0, 1, 2, 3], by decide, by decide⟩
    expectedMallowsDist 6 (1 / 4) β₀ 1 1 (σ * Equiv.swap 4 5) -
        expectedMallowsDist 6 (1 / 4) β₀ 1 1 σ =
      2 * ((mallowsMeasure 6 (1 / 4) β₀ 1).real {π | π 5 < (1 : Fin 6)} -
        (mallowsMeasure 6 (1 / 4) β₀ 1).real {π | π 4 < (1 : Fin 6)}) := by
  intro σ
  have hpt : ∀ π : Equiv.Perm (Fin 6),
      mallowsDist 1 π (σ * Equiv.swap 4 5) - mallowsDist 1 π σ =
        2 * ((if π 5 < (1 : Fin 6) then (1 : ℝ) else 0) -
          (if π 4 < (1 : Fin 6) then (1 : ℝ) else 0)) := fun π ↦ by
    rw [mallowsDist_swap_right_sub 1 π σ (by decide : (4 : Fin 6) ≠ 5)]
    have hσ4 : σ 4 = 1 := rfl
    have hσ5 : σ 5 = 0 := rfl
    rw [hσ4, hσ5]
    have hx : ∀ x : Fin 6,
        mallowsPowerDiff 1 ((1 : Fin 6) : ℝ) ((0 : Fin 6) : ℝ) (x : ℝ) =
          if x < (1 : Fin 6) then 1 else -1 := fun x ↦ by
      fin_cases x <;> norm_num [mallowsPowerDiff_def, Fin.lt_def]
    rw [hx (π 5), hx (π 4)]
    by_cases h5 : π 5 < (1 : Fin 6) <;> by_cases h4 : π 4 < (1 : Fin 6) <;>
      simp [h5, h4] <;> ring
  rw [expectedMallowsDist_def, expectedMallowsDist_def,
    ← integral_sub (integrable_mallowsMeasure _ _ _ _) (integrable_mallowsMeasure _ _ _ _)]
  simp_rw [hpt, integral_const_mul]
  congr 1
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    ← integral_indicator_one MeasurableSet.of_discrete,
    ← integral_indicator_one MeasurableSet.of_discrete]
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun π ↦ ?_) <;>
    simp [Set.indicator]

/-- **Counterexample on `Fin 6` at $\tilde{\alpha} = 1$ and $\alpha_0 = 1/4$**: even when the
estimator uses $\tilde{\alpha} = 1$, there exists $\beta_0 > 0$ such that marginal stochastic
dominance $\mathbb{P}(\Pi(5) < 1) \le \mathbb{P}(\Pi(4) < 1)$ fails and correcting the inversion
$(4, 5)$ in $\sigma = [2, 3, 4, 5, 1, 0]$ strictly increases the expected $L_1$ distance. -/
theorem counterexample_lemma21_l1_marginal_and_inversion_step :
    let k : Fin 6 := 4
    let i : Fin 6 := 5
    let j : Fin 6 := 1
    let σ : Equiv.Perm (Fin 6) :=
      ⟨![2, 3, 4, 5, 1, 0], ![5, 4, 0, 1, 2, 3], by decide, by decide⟩
    k < i ∧ σ i < σ k ∧
      ∃ β₀ > 0,
        (mallowsMeasure 6 (1 / 4) β₀ 1).real {π | π k < j} <
          (mallowsMeasure 6 (1 / 4) β₀ 1).real {π | π i < j} ∧
        expectedMallowsDist 6 (1 / 4) β₀ 1 1 σ <
          expectedMallowsDist 6 (1 / 4) β₀ 1 1 (σ * Equiv.swap k i) := by
  refine ⟨by decide, by decide, ?_⟩
  have hev := ((deriv_margin45_diff_at_zero (1 / 4)).tendsto_slope_zero_right.eventually
    (gt_mem_nhds (mul_neg_of_pos_of_neg (by norm_num) deriv_margin45_quarter_neg))).and
    self_mem_nhdsWithin
  obtain ⟨β₀, hslope, hβ₀⟩ := hev.exists
  have hβ₀_pos : 0 < β₀ := hβ₀
  rw [margin45_diff_at_zero] at hslope
  simp only [zero_add, sub_zero, smul_eq_mul] at hslope
  have hlt : (mallowsMeasure 6 (1 / 4) β₀ 1).real {π | π 4 < (1 : Fin 6)} <
      (mallowsMeasure 6 (1 / 4) β₀ 1).real {π | π 5 < (1 : Fin 6)} := by
    have hinv : 0 < β₀⁻¹ := inv_pos.mpr hβ₀_pos
    nlinarith [mul_inv_cancel₀ hβ₀_pos.ne']
  have hdiff := expected_l1_swap45_diff β₀
  exact ⟨β₀, hβ₀_pos, hlt, by linarith⟩

end Papers.arxiv_2507_08108

end
