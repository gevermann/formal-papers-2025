module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Perfect message
   authentication codes are robust to small deviations from uniform key distributions",
   arXiv:2508.09783, https://arxiv.org/abs/2508.09783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09783.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Statistical Distance and Maximum Subset Probability (Lemma 1)

This module formalizes Section 3 of Boris Ryabko, *Perfect message authentication codes are robust
to small deviations from uniform key distributions* (`arXiv:2508.09783`):

- Partition identities for `Δ(P, U)` on `{a | P(a) > 1/n}` and `{a | P(a) < 1/n}` (equation
  `\label{del}`).
- Exact achievable range of `Δ(P, U)`: `[0, 1 - 1/n]`.
- Existence of maximizers (`IsGreatest`) and closed-form evaluation of `P_max^s` (Lemma 1,
  equations `\label{pmd}` and `\label{pm}`).

## Main results

- `Papers.arxiv_2508_09783.sum_pos_sub_card_div_eq_statDist`,
  `Papers.arxiv_2508_09783.sum_lt_sub_card_div_eq_neg_statDist`: equation `\label{del}`.
- `Papers.arxiv_2508_09783.exists_statDist_uniform_eq_iff`: exact range `[0, 1 - 1/|α|]` of
  `Δ(P, U)`.
- `Papers.arxiv_2508_09783.lemma1_maxFixedSubsetProb`: Lemma 1
  for a fixed subset `S₀` of size `1 ≤ |S₀| ≤ |α|`.
- `Papers.arxiv_2508_09783.lemma1_maxSubsetProb`: Lemma 1
  generalized to all `1 ≤ s`.
- `Papers.arxiv_2508_09783.sum_subset_le_maxSubsetProb`,
  `Papers.arxiv_2508_09783.apply_le_maxSubsetProb_one`: probability bounds consumed in
  Section 4.
-/

public section

namespace Papers.arxiv_2508_09783

open Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal

section PMFHelpers

variable {α : Type*} [Fintype α]

private theorem sum_pmf_toReal (P : PMF α) : ∑ a : α, (P a).toReal = 1 := by
  rw [← ENNReal.toReal_one, ← P.tsum_coe, tsum_fintype,
    ENNReal.toReal_sum fun a _ => P.apply_ne_top a]

/-- Helper constructing a `PMF α` from a nonnegative real-valued probability vector summing to `1`,
and preserving pointwise `.toReal` values. -/
private theorem exists_pmf_of_nonneg_sum_one (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hsum : ∑ a : α, f a = 1) :
    ∃ P : PMF α, ∀ a, (P a).toReal = f a := by
  have hsum' : ∑ a : α, ENNReal.ofReal (f a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hf a), hsum, ENNReal.ofReal_one]
  refine ⟨⟨fun a => ENNReal.ofReal (f a), hsum' ▸ hasSum_fintype _⟩, fun a => ?_⟩
  exact ENNReal.toReal_ofReal (hf a)

end PMFHelpers

section UniformStatisticalDistance

variable {α : Type*} [Fintype α] [Nonempty α]

private theorem uniform_apply_toReal (a : α) :
    ((PMF.uniformOfFintype α) a).toReal = 1 / (Fintype.card α : ℝ) := by
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- Partition identity on `A⁺ = {a | P(a) > 1/n}` (equation `\label{del}`):
`∑_{a ∈ A⁺} P(a) - |A⁺| / n = Δ(P, U)`. -/
theorem sum_pos_sub_card_div_eq_statDist (P : PMF α) :
    (∑ a ∈ Finset.univ.filter (fun a => (1 : ℝ) / Fintype.card α < (P a).toReal), (P a).toReal) -
      ((Finset.univ.filter (fun a => (1 : ℝ) / Fintype.card α < (P a).toReal)).card : ℝ) /
        Fintype.card α =
      statDist P (PMF.uniformOfFintype α) := by
  classical
  rw [statDist_eq_sum_filter_lt]
  simp_rw [uniform_apply_toReal]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Partition identity on `A⁻ ∪ A⁰ = {a | P(a) < 1/n}` (equation `\label{del}`):
`∑_{a ∈ A⁻ ∪ A⁰} P(a) - |A⁻ ∪ A⁰| / n = -Δ(P, U)`. -/
theorem sum_lt_sub_card_div_eq_neg_statDist (P : PMF α) :
    (∑ a ∈ Finset.univ.filter (fun a => (P a).toReal < (1 : ℝ) / Fintype.card α), (P a).toReal) -
      ((Finset.univ.filter (fun a => (P a).toReal < (1 : ℝ) / Fintype.card α)).card : ℝ) /
        Fintype.card α =
      -statDist P (PMF.uniformOfFintype α) := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have htotal : ∑ a : α, ((P a).toReal - 1 / (Fintype.card α : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_pmf_toReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div, div_self hn_pos.ne', sub_self]
  have hsplit :
      (∑ a ∈ Finset.univ.filter (fun a => (1 : ℝ) / Fintype.card α < (P a).toReal),
          ((P a).toReal - 1 / (Fintype.card α : ℝ))) +
      (∑ a ∈ Finset.univ.filter (fun a => (P a).toReal < (1 : ℝ) / Fintype.card α),
          ((P a).toReal - 1 / (Fintype.card α : ℝ))) = 0 := by
    rw [← htotal]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a => (1 : ℝ) / Fintype.card α < (P a).toReal)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun a => ¬ (1 : ℝ) / Fintype.card α < (P a).toReal))
      (fun a => (P a).toReal < (1 : ℝ) / Fintype.card α)]
    have hzero :
        ∑ a ∈ (Finset.univ.filter (fun a => ¬ (1 : ℝ) / Fintype.card α < (P a).toReal)).filter
            (fun a => ¬ (P a).toReal < (1 : ℝ) / Fintype.card α),
          ((P a).toReal - 1 / (Fintype.card α : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      linarith
    rw [hzero, add_zero]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · intro h; exact ⟨le_of_lt h, h⟩
    · intro h; exact h.2
  have hpos := sum_pos_sub_card_div_eq_statDist P
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] at hsplit
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] at hsplit
  linarith

/-- Statistical distance from the uniform distribution on a finite nonempty set `α` is bounded
above by `1 - 1 / |α|`. -/
theorem statDist_uniform_le (P : PMF α) :
    statDist P (PMF.uniformOfFintype α) ≤ 1 - 1 / (Fintype.card α : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  let Apos := Finset.univ.filter (fun a : α => (1 : ℝ) / Fintype.card α < (P a).toReal)
  rw [← sum_pos_sub_card_div_eq_statDist P]
  change (∑ a ∈ Apos, (P a).toReal) - (Apos.card : ℝ) / Fintype.card α ≤
    1 - 1 / (Fintype.card α : ℝ)
  by_cases hne : Apos.Nonempty
  · have hcard : (1 : ℝ) ≤ Apos.card := by exact_mod_cast hne.card_pos
    have hsum_le : ∑ a ∈ Apos, (P a).toReal ≤ 1 := by
      calc ∑ a ∈ Apos, (P a).toReal
          ≤ ∑ a : α, (P a).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 := sum_pmf_toReal P
    have hdiv : (1 : ℝ) / Fintype.card α ≤ (Apos.card : ℝ) / Fintype.card α :=
      div_le_div_of_nonneg_right hcard hn_pos.le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hinv : (1 : ℝ) / Fintype.card α ≤ 1 := by
      rw [div_le_one hn_pos]; exact hn_ge
    rw [hne]
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div, sub_self]
    linarith

/-- Any subset `S ⊆ α` has probability mass at most `Δ(P, U) + |S| / |α|`. -/
theorem sum_subset_le_statDist_add_div (P : PMF α) (S : Finset α) :
    ∑ a ∈ S, (P a).toReal ≤
      statDist P (PMF.uniformOfFintype α) + (S.card : ℝ) / Fintype.card α := by
  classical
  let Apos := Finset.univ.filter (fun a : α => (1 : ℝ) / Fintype.card α < (P a).toReal)
  have hpos :
      ∑ a ∈ Apos, ((P a).toReal - 1 / (Fintype.card α : ℝ)) =
        statDist P (PMF.uniformOfFintype α) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact sum_pos_sub_card_div_eq_statDist P
  have hle :
      ∑ a ∈ S, ((P a).toReal - 1 / (Fintype.card α : ℝ)) ≤
        ∑ a ∈ Apos, ((P a).toReal - 1 / (Fintype.card α : ℝ)) := by
    calc ∑ a ∈ S, ((P a).toReal - 1 / (Fintype.card α : ℝ))
        ≤ ∑ a ∈ S, max ((P a).toReal - 1 / (Fintype.card α : ℝ)) 0 :=
          Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ ∑ a : α, max ((P a).toReal - 1 / (Fintype.card α : ℝ)) 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
      _ = ∑ a ∈ Apos, ((P a).toReal - 1 / (Fintype.card α : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun a : α => (1 : ℝ) / Fintype.card α < (P a).toReal)]
          have h1 :
              ∑ a ∈ Apos, max ((P a).toReal - 1 / (Fintype.card α : ℝ)) 0 =
                ∑ a ∈ Apos, ((P a).toReal - 1 / (Fintype.card α : ℝ)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have hgt : (1 : ℝ) / Fintype.card α < (P a).toReal := (Finset.mem_filter.mp ha).2
            exact max_eq_left (by linarith)
          have h2 :
              ∑ a ∈ Finset.univ.filter (fun a : α => ¬ (1 : ℝ) / Fintype.card α < (P a).toReal),
                max ((P a).toReal - 1 / (Fintype.card α : ℝ)) 0 = 0 := by
            refine Finset.sum_eq_zero fun a ha => ?_
            have hle' : (P a).toReal ≤ (1 : ℝ) / Fintype.card α :=
              not_lt.mp (Finset.mem_filter.mp ha).2
            exact max_eq_right (by linarith)
          rw [h1, h2, add_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div, hpos] at hle
  linarith

/-- Any subset `S ⊆ α` of cardinality at most `s` has probability mass at most
`min (Δ(P, U) + s / |α|) 1`. -/
theorem sum_subset_le_min (P : PMF α) {S : Finset α} {s : ℕ} (hS : S.card ≤ s) :
    ∑ a ∈ S, (P a).toReal ≤
      min (statDist P (PMF.uniformOfFintype α) + (s : ℝ) / Fintype.card α) 1 := by
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  refine le_min ?_ ?_
  · calc ∑ a ∈ S, (P a).toReal
        ≤ statDist P (PMF.uniformOfFintype α) + (S.card : ℝ) / Fintype.card α :=
          sum_subset_le_statDist_add_div P S
      _ ≤ statDist P (PMF.uniformOfFintype α) + (s : ℝ) / Fintype.card α := by
          gcongr
  · calc ∑ a ∈ S, (P a).toReal
        ≤ ∑ a : α, (P a).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := sum_pmf_toReal P

/-- Explicit extremal distribution construction on any nonempty subset `S₀ ⊆ α` and achievable
statistical distance `δ ∈ [0, 1 - 1 / |α|]`, attaining both `Δ(P, U) = δ` and
`∑_{a ∈ S₀} P(a) = min (δ + |S₀| / |α|) 1`. -/
theorem exists_pmf_achieving_fixedSubset (S₀ : Finset α) (hS₀ : S₀.Nonempty)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    ∃ P : PMF α,
      statDist P (PMF.uniformOfFintype α) = δ ∧
      ∑ a ∈ S₀, (P a).toReal =
        if (S₀.card : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ)
        then δ + (S₀.card : ℝ) / Fintype.card α
        else 1 := by
  classical
  obtain ⟨a₀, ha₀⟩ := hS₀
  set n : ℝ := (Fintype.card α : ℝ)
  set s : ℝ := (S₀.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_erase : ((S₀.erase a₀).card : ℝ) = s - 1 := by
    have hpos : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
    rw [Finset.card_erase_of_mem ha₀, Nat.cast_sub hpos, Nat.cast_one]
  have hcard_compl : (S₀ᶜ.card : ℝ) = n - s := by
    have hle : S₀.card ≤ Fintype.card α := Finset.card_le_univ S₀
    rw [Finset.card_compl, Nat.cast_sub hle]
  by_cases hcase : s ≤ n * (1 - δ)
  · simp only [hcase, ↓reduceIte]
    by_cases hfull : S₀.card = Fintype.card α
    · have hs_eq : s = n := by dsimp only [s, n]; exact_mod_cast hfull
      have hδ_zero : δ = 0 := by nlinarith
      refine ⟨PMF.uniformOfFintype α, ?_, ?_⟩
      · rw [statDist_self, hδ_zero]
      · simp_rw [uniform_apply_toReal]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, hδ_zero, zero_add]
    · have hlt_nat : S₀.card < Fintype.card α :=
        lt_of_le_of_ne (Finset.card_le_univ S₀) hfull
      have hns_pos : 0 < n - s := by
        have : s < n := by dsimp only [s, n]; exact_mod_cast hlt_nat
        linarith
      let q : ℝ := (1 - δ - s / n) / (n - s)
      have hq_nonneg : 0 ≤ q := by
        apply div_nonneg _ hns_pos.le
        have : s / n ≤ 1 - δ := (div_le_iff₀ hn_pos).mpr (by linarith)
        linarith
      have hq_le : q ≤ 1 / n := by
        rw [div_le_iff₀ hns_pos]
        have hcalc : 1 - δ - s / n = (n - s) * (1 / n) - δ := by field_simp; ring
        linarith
      let f : α → ℝ := fun a =>
        if a = a₀ then δ + 1 / n
        else if a ∈ S₀ then 1 / n
        else q
      have hf_nonneg : ∀ a, 0 ≤ f a := by
        intro a
        simp only [f]
        split_ifs
        · positivity
        · positivity
        · exact hq_nonneg
      have hsum_S₀ : ∑ a ∈ S₀, f a = δ + s / n := by
        rw [← Finset.add_sum_erase S₀ f ha₀]
        have herase : ∑ a ∈ S₀.erase a₀, f a = (s - 1) * (1 / n) := by
          have hconst : ∀ a ∈ S₀.erase a₀, f a = 1 / n := by
            intro a ha
            have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
            have hmem : a ∈ S₀ := (Finset.mem_erase.mp ha).2
            simp [f, hne, hmem]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_erase]
        have ha0_val : f a₀ = δ + 1 / n := by simp [f]
        rw [ha0_val, herase]
        field_simp
        ring
      have hsum_compl : ∑ a ∈ S₀ᶜ, f a = 1 - δ - s / n := by
        have hconst : ∀ a ∈ S₀ᶜ, f a = q := by
          intro a ha
          have hnot : a ∉ S₀ := Finset.mem_compl.mp ha
          have hne : a ≠ a₀ := fun h => hnot (h ▸ ha₀)
          simp [f, hne, hnot]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_compl]
        dsimp only [q]
        field_simp
      have hsum_all : ∑ a : α, f a = 1 := by
        rw [← Finset.sum_add_sum_compl S₀ f, hsum_S₀, hsum_compl]
        ring
      obtain ⟨P, hP⟩ := exists_pmf_of_nonneg_sum_one f hf_nonneg hsum_all
      refine ⟨P, ?_, ?_⟩
      · rw [statDist_eq]
        simp_rw [hP, uniform_apply_toReal]
        rw [← Finset.sum_add_sum_compl S₀, ← Finset.add_sum_erase S₀ _ ha₀]
        have ht1 : |f a₀ - 1 / n| = δ := by
          have : f a₀ - 1 / n = δ := by simp [f]
          rw [this, abs_of_nonneg hδ₀]
        have ht2 : ∑ a ∈ S₀.erase a₀, |f a - 1 / n| = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
          have hmem : a ∈ S₀ := (Finset.mem_erase.mp ha).2
          simp [f, hne, hmem]
        have ht3 : ∑ a ∈ S₀ᶜ, |f a - 1 / n| = δ := by
          have hconst : ∀ a ∈ S₀ᶜ, |f a - 1 / n| = 1 / n - q := by
            intro a ha
            have hnot : a ∉ S₀ := Finset.mem_compl.mp ha
            have hne : a ≠ a₀ := fun h => hnot (h ▸ ha₀)
            simp only [f, hne, hnot, ↓reduceIte]
            rw [abs_of_nonpos (sub_nonpos.mpr hq_le), neg_sub]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_compl]
          dsimp only [q]
          field_simp
          ring
        rw [ht1, ht2, ht3]
        ring
      · simp_rw [hP]
        exact hsum_S₀
  · simp only [hcase, ↓reduceIte]
    have hs_gt_one : 1 < s := by
      have h1 : 1 / n ≤ 1 - δ := by linarith
      have h2 : 1 ≤ (1 - δ) * n := (div_le_iff₀ hn_pos).mp h1
      linarith [not_le.mp hcase]
    have hs1_pos : 0 < s - 1 := by linarith
    let r : ℝ := (1 - 1 / n - δ) / (s - 1)
    have hr_nonneg : 0 ≤ r := div_nonneg (by linarith) hs1_pos.le
    have hr_le : r ≤ 1 / n := by
      rw [div_le_iff₀ hs1_pos]
      have h1 : 1 - δ ≤ s / n := (le_div_iff₀ hn_pos).mpr (by linarith [not_le.mp hcase])
      have h2 : (s - 1) * (1 / n) = s / n - 1 / n := by field_simp
      linarith
    let f : α → ℝ := fun a =>
      if a = a₀ then δ + 1 / n
      else if a ∈ S₀ then r
      else 0
    have hf_nonneg : ∀ a, 0 ≤ f a := by
      intro a
      simp only [f]
      split_ifs
      · positivity
      · exact hr_nonneg
      · exact le_rfl
    have hsum_S₀ : ∑ a ∈ S₀, f a = 1 := by
      rw [← Finset.add_sum_erase S₀ f ha₀]
      have herase : ∑ a ∈ S₀.erase a₀, f a = (s - 1) * r := by
        have hconst : ∀ a ∈ S₀.erase a₀, f a = r := by
          intro a ha
          have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
          have hmem : a ∈ S₀ := (Finset.mem_erase.mp ha).2
          simp [f, hne, hmem]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      have ha0_val : f a₀ = δ + 1 / n := by simp [f]
      rw [ha0_val, herase]
      dsimp only [r]
      field_simp
      ring
    have hsum_compl : ∑ a ∈ S₀ᶜ, f a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hnot : a ∉ S₀ := Finset.mem_compl.mp ha
      have hne : a ≠ a₀ := fun h => hnot (h ▸ ha₀)
      simp [f, hne, hnot]
    have hsum_all : ∑ a : α, f a = 1 := by
      rw [← Finset.sum_add_sum_compl S₀ f, hsum_S₀, hsum_compl, add_zero]
    obtain ⟨P, hP⟩ := exists_pmf_of_nonneg_sum_one f hf_nonneg hsum_all
    refine ⟨P, ?_, ?_⟩
    · rw [statDist_eq]
      simp_rw [hP, uniform_apply_toReal]
      rw [← Finset.sum_add_sum_compl S₀, ← Finset.add_sum_erase S₀ _ ha₀]
      have ht1 : |f a₀ - 1 / n| = δ := by
        have : f a₀ - 1 / n = δ := by simp [f]
        rw [this, abs_of_nonneg hδ₀]
      have ht2 : ∑ a ∈ S₀.erase a₀, |f a - 1 / n| = (s - 1) * (1 / n - r) := by
        have hconst : ∀ a ∈ S₀.erase a₀, |f a - 1 / n| = 1 / n - r := by
          intro a ha
          have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
          have hmem : a ∈ S₀ := (Finset.mem_erase.mp ha).2
          simp only [f, hne, hmem, ↓reduceIte]
          rw [abs_of_nonpos (sub_nonpos.mpr hr_le), neg_sub]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      have ht3 : ∑ a ∈ S₀ᶜ, |f a - 1 / n| = (n - s) * (1 / n) := by
        have hconst : ∀ a ∈ S₀ᶜ, |f a - 1 / n| = 1 / n := by
          intro a ha
          have hnot : a ∉ S₀ := Finset.mem_compl.mp ha
          have hne : a ≠ a₀ := fun h => hnot (h ▸ ha₀)
          simp only [f, hne, hnot, ↓reduceIte, zero_sub, abs_neg]
          exact abs_of_nonneg (by positivity)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_compl]
      rw [ht1, ht2, ht3]
      dsimp only [r]
      field_simp
      ring
    · simp_rw [hP]
      exact hsum_S₀

/-- A real number `δ` is realized as `Δ(P, U)` for some probability distribution `P` on `α`
if and only if `0 ≤ δ ≤ 1 - 1 / |α|`. -/
theorem exists_statDist_uniform_eq_iff {δ : ℝ} :
    (∃ P : PMF α, statDist P (PMF.uniformOfFintype α) = δ) ↔
      0 ≤ δ ∧ δ ≤ 1 - 1 / (Fintype.card α : ℝ) := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨statDist_nonneg _ _, statDist_uniform_le P⟩
  · rintro ⟨hδ₀, hδ₁⟩
    obtain ⟨a₀⟩ := ‹Nonempty α›
    obtain ⟨P, hP, _⟩ :=
      exists_pmf_achieving_fixedSubset {a₀} (Finset.singleton_nonempty a₀) hδ₀ hδ₁
    exact ⟨P, hP⟩

/-- The maximum in equation `\label{pmd}` is attained on any nonempty fixed subset `S₀ ⊆ α` and
any achievable `δ ∈ [0, 1 - 1 / |α|]`, with greatest element `if |S₀| ≤ |α|(1 - δ) then
δ + |S₀| / |α| else 1`. -/
theorem isGreatest_fixedSubsetProb (S₀ : Finset α) (hS₀ : S₀.Nonempty)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    IsGreatest
      { r : ℝ | ∃ P : PMF α,
        statDist P (PMF.uniformOfFintype α) = δ ∧ r = ∑ a ∈ S₀, (P a).toReal }
      (if (S₀.card : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ)
       then δ + (S₀.card : ℝ) / Fintype.card α
       else 1) := by
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hval_eq :
      (if (S₀.card : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ)
       then δ + (S₀.card : ℝ) / Fintype.card α
       else 1) =
      min (δ + (S₀.card : ℝ) / Fintype.card α) 1 := by
    split_ifs with h
    · refine (min_eq_left ?_).symm
      have : (S₀.card : ℝ) / Fintype.card α ≤ 1 - δ := (div_le_iff₀ hn_pos).mpr (by linarith)
      linarith
    · refine (min_eq_right ?_).symm
      have : 1 - δ < (S₀.card : ℝ) / Fintype.card α :=
        (lt_div_iff₀ hn_pos).mpr (by linarith)
      linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hPdist, hPsum⟩ := exists_pmf_achieving_fixedSubset S₀ hS₀ hδ₀ hδ₁
    exact ⟨P, hPdist, hPsum.symm⟩
  · rintro r ⟨P, hPdist, rfl⟩
    rw [hval_eq, ← hPdist]
    exact sum_subset_le_min P le_rfl

/-- **Lemma 1** (`\label{sum}`, equation `\label{pm}`) for a fixed nonempty subset `S₀ ⊆ α`:
`max_{P : Δ(P, U) = δ} ∑_{a ∈ S₀} P(a) = δ + |S₀|/|α|` if `|S₀| ≤ |α|(1 - δ)`, and `1`
otherwise. -/
theorem lemma1_maxFixedSubsetProb (S₀ : Finset α) (hS₀ : S₀.Nonempty)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    maxFixedSubsetProb α S₀ δ =
      if (S₀.card : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ)
      then δ + (S₀.card : ℝ) / Fintype.card α
      else 1 :=
  maxFixedSubsetProb_eq_of_isGreatest (isGreatest_fixedSubsetProb S₀ hS₀ hδ₀ hδ₁)

/-- The maximum in `maxSubsetProb` is attained for every `1 ≤ s` and every achievable
`δ ∈ [0, 1 - 1 / |α|]`. -/
theorem isGreatest_subsetProb {s : ℕ} (hs : 1 ≤ s)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    IsGreatest
      { r : ℝ | ∃ (P : PMF α) (S : Finset α),
        statDist P (PMF.uniformOfFintype α) = δ ∧ S.card ≤ s ∧
          r = ∑ a ∈ S, (P a).toReal }
      (if (s : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ)
       then δ + (s : ℝ) / Fintype.card α
       else 1) := by
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hval_eq :
      (if (s : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ)
       then δ + (s : ℝ) / Fintype.card α
       else 1) =
      min (δ + (s : ℝ) / Fintype.card α) 1 := by
    split_ifs with h
    · refine (min_eq_left ?_).symm
      have : (s : ℝ) / Fintype.card α ≤ 1 - δ := (div_le_iff₀ hn_pos).mpr (by linarith)
      linarith
    · refine (min_eq_right ?_).symm
      have : 1 - δ < (s : ℝ) / Fintype.card α := (lt_div_iff₀ hn_pos).mpr (by linarith)
      linarith
  refine ⟨?_, ?_⟩
  · by_cases hle : s ≤ Fintype.card α
    · obtain ⟨S₀, _, hS₀_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ)
        (by simpa using hle)
      have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨P, hPdist, hPsum⟩ := exists_pmf_achieving_fixedSubset S₀ hS₀_ne hδ₀ hδ₁
      refine ⟨P, S₀, hPdist, le_of_eq hS₀_card, ?_⟩
      rw [hPsum, hS₀_card]
    · have hgt : Fintype.card α < s := not_le.mp hle
      have hnot : ¬ ((s : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ)) := by
        have h1 : (Fintype.card α : ℝ) < s := by exact_mod_cast hgt
        have h2 : (Fintype.card α : ℝ) * (1 - δ) ≤ Fintype.card α := by nlinarith
        linarith
      simp only [hnot, ↓reduceIte]
      obtain ⟨P, hPdist⟩ := exists_statDist_uniform_eq_iff.mpr ⟨hδ₀, hδ₁⟩
      refine ⟨P, Finset.univ, hPdist, by simpa using le_of_lt hgt, ?_⟩
      exact (sum_pmf_toReal P).symm
  · rintro r ⟨P, S, hPdist, hScard, rfl⟩
    rw [hval_eq, ← hPdist]
    exact sum_subset_le_min P hScard

/-- **Lemma 1** (`\label{sum}`, equation `\label{pm}`): for any `1 ≤ s` and any achievable
statistical distance `0 ≤ δ ≤ 1 - 1 / |α|`,
`P_max^s(δ) = δ + s / |α|` if `s ≤ |α|(1 - δ)`, and `1` otherwise. -/
theorem lemma1_maxSubsetProb {s : ℕ} (hs : 1 ≤ s)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    maxSubsetProb α s δ =
      if (s : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ)
      then δ + (s : ℝ) / Fintype.card α
      else 1 :=
  maxSubsetProb_eq_of_isGreatest (isGreatest_subsetProb hs hδ₀ hδ₁)

/-- For any subset `S₀` of cardinality `s ≥ 1`, the fixed-subset maximum `maxFixedSubsetProb`
(equation `\label{pmd}`) coincides with `maxSubsetProb α s δ`. -/
theorem maxFixedSubsetProb_eq_maxSubsetProb (S₀ : Finset α) {s : ℕ}
    (hcard : S₀.card = s) (hs : 1 ≤ s)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    maxFixedSubsetProb α S₀ δ = maxSubsetProb α s δ := by
  have hne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  rw [lemma1_maxFixedSubsetProb S₀ hne hδ₀ hδ₁, lemma1_maxSubsetProb hs hδ₀ hδ₁, hcard]

/-- Any subset `S` with `|S| ≤ s` (`1 ≤ s`) has probability mass at most `maxSubsetProb α s δ`
under any distribution `P` with `Δ(P, U) = δ`. -/
theorem sum_subset_le_maxSubsetProb (P : PMF α) {S : Finset α} {s : ℕ}
    (hs : 1 ≤ s) (hS : S.card ≤ s) {δ : ℝ}
    (hδ : statDist P (PMF.uniformOfFintype α) = δ) :
    ∑ a ∈ S, (P a).toReal ≤ maxSubsetProb α s δ := by
  have hrange : 0 ≤ δ ∧ δ ≤ 1 - 1 / (Fintype.card α : ℝ) :=
    exists_statDist_uniform_eq_iff.mp ⟨P, hδ⟩
  have hgt := isGreatest_subsetProb (α := α) hs hrange.1 hrange.2
  rw [lemma1_maxSubsetProb hs hrange.1 hrange.2]
  exact hgt.2 ⟨P, S, hδ, hS, rfl⟩

/-- Every single-element probability `P(a)` is bounded by `maxSubsetProb α 1 δ` when
`Δ(P, U) = δ`. -/
theorem apply_le_maxSubsetProb_one (P : PMF α) (a : α) {δ : ℝ}
    (hδ : statDist P (PMF.uniformOfFintype α) = δ) :
    (P a).toReal ≤ maxSubsetProb α 1 δ := by
  simpa using sum_subset_le_maxSubsetProb P (S := {a}) (s := 1) le_rfl (by simp) hδ

/-- For `s ≥ 1` and achievable `δ`, `maxSubsetProb α s δ` is nonnegative. -/
theorem maxSubsetProb_nonneg {s : ℕ} (hs : 1 ≤ s)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    0 ≤ maxSubsetProb α s δ := by
  rw [lemma1_maxSubsetProb hs hδ₀ hδ₁]
  split_ifs
  · positivity
  · exact zero_le_one

/-- For `s ≥ 1` and achievable `δ`, `maxSubsetProb α s δ ≤ δ + s / |α|` unconditionally. -/
theorem maxSubsetProb_le_add_div {s : ℕ} (hs : 1 ≤ s)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    maxSubsetProb α s δ ≤ δ + (s : ℝ) / Fintype.card α := by
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [lemma1_maxSubsetProb hs hδ₀ hδ₁]
  split_ifs with h
  · exact le_rfl
  · have : 1 - δ < (s : ℝ) / Fintype.card α := (lt_div_iff₀ hn_pos).mpr (by linarith)
    linarith

/-- For `s = 1`, `1 ≤ |α|(1 - δ)` holds automatically for every achievable `δ`, so
`maxSubsetProb α 1 δ = δ + 1 / |α|`. -/
theorem maxSubsetProb_one_eq {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    maxSubsetProb α 1 δ = δ + 1 / (Fintype.card α : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcond : (1 : ℝ) ≤ (Fintype.card α : ℝ) * (1 - δ) := by
    have h1 : 1 / (Fintype.card α : ℝ) ≤ 1 - δ := by linarith
    have h2 : 1 ≤ (1 - δ) * (Fintype.card α : ℝ) := (div_le_iff₀ hn_pos).mp h1
    linarith
  rw [lemma1_maxSubsetProb (s := 1) le_rfl hδ₀ hδ₁]
  simp only [Nat.cast_one, hcond, ↓reduceIte]

end UniformStatisticalDistance

end Papers.arxiv_2508_09783
