module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin,
   "Improved Weighted Maximin Share Guarantees for Indivisible Chores", arXiv:2510.10698,
   https://arxiv.org/abs/2510.10698. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10698.MovingKnife
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Agent Weighted Maximin Share Guarantee (`(√3 + 1) / 2`-WMMS)

This module gives an unconditional proof under standard Lean axioms of the two-agent weighted
maximin share bound `(√3 + 1) / 2` cited from [WangLiLu2024] in Section 5 of `arXiv:2510.10698`.

## Main results

* `Papers.arxiv_2510_10698.exists_two_agent_wmms`: every two-agent asymmetric chore division
  instance admits a `(√3 + 1) / 2`-`WMMS` assignment.
* `Papers.arxiv_2510_10698.bestApprox_two_weighted_le`: `bestApprox w ≤ (√3 + 1) / 2` for every
  `w : Entitlements 2`.
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Helper: subset-threshold greedy partition -/

/-- For any finite set `S`, nonnegative weights `f`, and threshold `t > 0`, if `f(S) ≥ t` and every
element of `S` has weight `< t`, then there exists a subset `E ⊆ S` with `f(E) < t` and an element
`x ∈ S \ E` such that `t ≤ f(E ∪ {x})` (hence `f(E ∪ {x}) < 2 * t`). -/
private theorem exists_maximal_lt_subset {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℝ) (hf_nonneg : ∀ a ∈ S, 0 ≤ f a) {t : ℝ} (ht : 0 < t)
    (hsum : t ≤ ∑ a ∈ S, f a) :
    ∃ (E : Finset α) (x : α), E ⊆ S ∧ x ∈ S ∧ x ∉ E ∧
      ∑ a ∈ E, f a < t ∧ t ≤ ∑ a ∈ insert x E, f a := by
  induction S using Finset.induction_on with
  | empty =>
    simp at hsum
    linarith
  | @insert y T hy ih =>
    have hfT : ∀ a ∈ T, 0 ≤ f a := fun a ha ↦ hf_nonneg a (Finset.mem_insert_of_mem ha)
    by_cases hT : t ≤ ∑ a ∈ T, f a
    · obtain ⟨E, x, hET, hxT, hxE, hlt, hge⟩ := ih hfT hT
      exact ⟨E, x, hET.trans (Finset.subset_insert y T), Finset.mem_insert_of_mem hxT, hxE,
        hlt, hge⟩
    · push Not at hT
      refine ⟨T, y, Finset.subset_insert y T, Finset.mem_insert_self y T, hy, hT, ?_⟩
      exact hsum

/-- Construct a complete 2-agent allocation assigning `S` to agent `0` and `univ \ S` to agent `1`.
-/
private def twoAgentAlloc {m : ℕ} (S : Finset (Fin m)) : BundleAllocation 2 m where
  bundle i := if i = 0 then S else Finset.univ \ S
  pairwiseDisjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_sdiff.symm
    · exact (hij rfl).elim

private theorem twoAgentAlloc_isComplete {m : ℕ} (S : Finset (Fin m)) :
    (twoAgentAlloc S).IsComplete := fun g ↦ by
  by_cases hg : g ∈ S
  · exact ⟨0, by simp [twoAgentAlloc, hg]⟩
  · exact ⟨1, by simp [twoAgentAlloc, hg]⟩

private theorem twoAgentAlloc_isAlphaWMMS {m : ℕ} {w : Entitlements 2}
    {V : AdditiveValuation 2 m ℝ} (hwmms : ∀ i : Fin 2, wmms w V i = w.val i)
    {α : ℝ} {S : Finset (Fin m)}
    (h0 : V.bundleVal 0 S ≤ α * w.val 0)
    (h1 : V.bundleVal 1 (Finset.univ \ S) ≤ α * w.val 1) :
    IsAlphaWMMS w V α (twoAgentAlloc S) := by
  refine isAlphaWMMS_iff.2 ⟨twoAgentAlloc_isComplete S, fun i ↦ ?_⟩
  rw [hwmms i]
  fin_cases i
  · simpa [twoAgentAlloc] using h0
  · simpa [twoAgentAlloc] using h1

/-! ### Normalized two-agent proof (`w₀ ≤ w₁`, `WMMS_i = w_i`) -/

private theorem exists_two_agent_wmms_normalized {m : ℕ} {w : Entitlements 2}
    {V : AdditiveValuation 2 m ℝ} (hsort : w.val 0 ≤ w.val 1)
    (hwmms : ∀ i : Fin 2, wmms w V i = w.val i) :
    ∃ A : BundleAllocation 2 m, IsAlphaWMMS w V ((Real.sqrt 3 + 1) / 2) A := by
  classical
  set k : ℝ := (Real.sqrt 3 + 1) / 2
  set w0 : ℝ := w.val 0
  set w1 : ℝ := w.val 1
  have hw0 : 0 < w0 := w.pos 0
  have hw1 : 0 < w1 := w.pos 1
  have hwsum : w0 + w1 = 1 := by
    have := w.sum_eq_one
    rwa [Fin.sum_univ_two] at this
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt3_gt : (1.7 : ℝ) < Real.sqrt 3 := by
    have h1 : (1.7 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  have hsqrt3_lt : Real.sqrt 3 < (1.8 : ℝ) := by
    have h1 : Real.sqrt 3 ^ 2 < (1.8 : ℝ) ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  have hk_sq : 2 * k ^ 2 = 2 * k + 1 := by
    have : k = (Real.sqrt 3 + 1) / 2 := rfl
    rw [this]
    nlinarith [hsq3]
  have hk_gt1 : 1 < k := by dsimp [k]; linarith
  have htot0 : V.bundleVal 0 Finset.univ ≤ 1 := bundleVal_univ_le_one_of_wmms_eq (hwmms 0)
  have htot1 : V.bundleVal 1 Finset.univ ≤ 1 := bundleVal_univ_le_one_of_wmms_eq (hwmms 1)
  -- Case 1: `w1 ≤ √3 * w0`: divide-and-choose on Agent 1's `WMMS` partition `(B₀, B₁)`.
  by_cases hcase1 : w1 ≤ Real.sqrt 3 * w0
  · obtain ⟨B, hBcomp, hBb⟩ := exists_isComplete_bundleVal_le_wmms w V 1
    have hB0 : V.bundleVal 1 (B.bundle 0) ≤ w0 := by
      have h := hBb 0
      rw [hwmms 1] at h
      have hc : w1 * (w0 / w1) = w0 := mul_div_cancel₀ _ hw1.ne'
      rwa [hc] at h
    have hB1 : V.bundleVal 1 (B.bundle 1) ≤ w1 := by
      have h := hBb 1
      rw [hwmms 1] at h
      have hc : w1 * (w1 / w1) = w1 := mul_div_cancel₀ _ hw1.ne'
      rwa [hc] at h
    have hsum0 : V.bundleVal 0 (B.bundle 0) + V.bundleVal 0 (B.bundle 1) ≤ 1 := by
      have h := sum_bundleVal_eq_univ V hBcomp 0
      rw [Fin.sum_univ_two] at h
      linarith
    have hhalf_le : (1 : ℝ) / 2 ≤ k * w0 := by
      dsimp [k]
      nlinarith [hwsum, hcase1]
    by_cases hpick : V.bundleVal 0 (B.bundle 0) ≤ V.bundleVal 0 (B.bundle 1)
    · refine ⟨B, isAlphaWMMS_iff.2 ⟨hBcomp, fun i ↦ ?_⟩⟩
      rw [hwmms i]
      fin_cases i
      · change V.bundleVal 0 (B.bundle 0) ≤ k * w0
        linarith
      · change V.bundleVal 1 (B.bundle 1) ≤ k * w1
        nlinarith [hB1, hk_gt1, hw1]
    · refine ⟨B.relabel (Equiv.swap 0 1),
        isAlphaWMMS_iff.2 ⟨(BundleAllocation.isComplete_relabel _).2 hBcomp, fun i ↦ ?_⟩⟩
      rw [hwmms i]
      fin_cases i
      · change V.bundleVal 0 (B.bundle 1) ≤ k * w0
        linarith
      · change V.bundleVal 1 (B.bundle 0) ≤ k * w1
        nlinarith [hB0, hsort, hk_gt1, hw1]
  -- Case 2: `(1 + √3) * w0 ≤ w1`: assign all chores to Agent 1.
  by_cases hcase2 : (Real.sqrt 3 + 1) * w0 ≤ w1
  · refine ⟨twoAgentAlloc ∅, twoAgentAlloc_isAlphaWMMS hwmms ?_ ?_⟩
    · rw [V.bundleVal_empty]
      nlinarith [hk_gt1, hw0]
    · rw [Finset.sdiff_empty]
      have h1le : (1 : ℝ) ≤ k * w1 := by
        have h2k : 2 * k * w0 ≤ w1 := by dsimp [k]; linarith
        nlinarith [hk_sq, hwsum, hw0, hw1]
      linarith
  -- Case 3: `√3 * w0 < w1 < (1 + √3) * w0`.
  push Not at hcase1 hcase2
  set t : ℝ := V.bundleVal 1 Finset.univ - k * w1
  -- Subcase 3.0: `t ≤ 0`, so giving all chores to Agent 1 already works.
  by_cases ht0 : t ≤ 0
  · refine ⟨twoAgentAlloc ∅, twoAgentAlloc_isAlphaWMMS hwmms ?_ ?_⟩
    · rw [V.bundleVal_empty]
      nlinarith [hk_gt1, hw0]
    · rw [Finset.sdiff_empty]
      linarith
  push Not at ht0
  -- Helper: any subset `S` with `V_0(S) ≤ k * w0` and `t ≤ V_1(S)` gives a `k`-WMMS allocation.
  have hfrom_subset : ∀ S : Finset (Fin m),
      V.bundleVal 0 S ≤ k * w0 → t ≤ V.bundleVal 1 S →
        ∃ A : BundleAllocation 2 m, IsAlphaWMMS w V k A := by
    intro S hS0 hS1
    refine ⟨twoAgentAlloc S, twoAgentAlloc_isAlphaWMMS hwmms hS0 ?_⟩
    rw [bundleVal_sdiff V 1 (Finset.subset_univ S)]
    linarith
  -- Helper: every single chore has cost `≤ w1` to Agent 1.
  have hsingle1 : ∀ g : Fin m, V.weight 1 g ≤ w1 := by
    intro g
    have h := weight_le_wmms_mul_maxVal_div w V 1 g
    rw [hwmms 1] at h
    have hmax : w.maxVal = w1 := by
      have hsorted : w.IsSorted := Entitlements.isSorted_iff.2 fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact hsort
        · exact absurd hab (by decide)
        · exact le_rfl
      simpa [w1] using w.maxVal_eq_last_of_sorted hsorted
    rw [hmax, mul_div_cancel₀ _ hw1.ne'] at h
    exact h
  -- Helper: at most ONE chore can have `V_0(g) > k * w0` (since `w1 < 2 * k * w0`).
  have hatmost_one_heavy0 : ∀ g₁ g₂ : Fin m, g₁ ≠ g₂ →
      V.weight 0 g₁ ≤ k * w0 ∨ V.weight 0 g₂ ≤ k * w0 := by
    intro g₁ g₂ hne
    by_contra hboth
    push Not at hboth
    obtain ⟨A, hAcomp, hAb⟩ := exists_isComplete_bundleVal_le_wmms w V 0
    have hA0 : V.bundleVal 0 (A.bundle 0) ≤ w0 := by
      have h := hAb 0
      rw [hwmms 0, div_self hw0.ne', mul_one] at h
      exact h
    have hA1 : V.bundleVal 0 (A.bundle 1) ≤ w1 := by
      have h := hAb 1
      rw [hwmms 0, mul_div_cancel₀ _ hw0.ne'] at h
      exact h
    have hin1 : ∀ g : Fin m, k * w0 < V.weight 0 g → g ∈ A.bundle 1 := by
      intro g hg
      obtain ⟨j, hj⟩ := hAcomp g
      fin_cases j
      · have hle : V.weight 0 g ≤ V.bundleVal 0 (A.bundle 0) := by
          rw [← V.bundleVal_singleton 0 g]
          exact bundleVal_mono V 0 (Finset.singleton_subset_iff.2 hj)
        nlinarith [hA0, hk_gt1, hw0]
      · exact hj
    have hsub : ({g₁, g₂} : Finset (Fin m)) ⊆ A.bundle 1 := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx2
      · exact hin1 x hboth.1
      · rw [Finset.mem_singleton.1 hx2]
        exact hin1 g₂ hboth.2
    have hpair : V.weight 0 g₁ + V.weight 0 g₂ ≤ V.bundleVal 0 (A.bundle 1) := by
      have h1 := bundleVal_mono V 0 hsub
      rw [V.bundleVal_insert (by simp [hne]), V.bundleVal_singleton] at h1
      linarith
    have h2k : w1 < 2 * k * w0 := by dsimp [k]; linarith
    linarith
  -- Let `H = { g : Fin m | t ≤ V_1(g) }`.
  let H : Finset (Fin m) := Finset.univ.filter fun g : Fin m ↦ t ≤ V.weight 1 g
  -- Subcase 3.1: `2 ≤ H.card`: pick two elements of `H`; at least one has `V_0 ≤ k * w0`.
  by_cases hH2 : 2 ≤ H.card
  · obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < H.card)
    have ht1 : t ≤ V.weight 1 h₁ := (Finset.mem_filter.1 hh₁).2
    have ht2 : t ≤ V.weight 1 h₂ := (Finset.mem_filter.1 hh₂).2
    rcases hatmost_one_heavy0 h₁ h₂ hne with hle1 | hle2
    · exact hfrom_subset {h₁} (by simpa using hle1) (by simpa using ht1)
    · exact hfrom_subset {h₂} (by simpa using hle2) (by simpa using ht2)
  -- Subcase 3.2: `H = ∅` (every chore has `V_1(g) < t`): split `univ` into 3 bundles each `≥ t`.
  by_cases hH0 : H = ∅
  · have hlt_all : ∀ g : Fin m, V.weight 1 g < t := by
      intro g
      by_contra hge
      push Not at hge
      have : g ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ g, hge⟩
      rw [hH0] at this
      exact Finset.notMem_empty g this
    -- Show `5 * t ≤ V_1(univ)`, i.e. `4 * V_1(univ) ≤ 5 * k * w1`.
    have h5t : 5 * t ≤ V.bundleVal 1 Finset.univ := by
      have h4le : 4 * (w0 + w1) ≤ 5 * k * w1 := by
        dsimp [k]
        nlinarith [hcase1, hsqrt3_gt, hw0, hw1]
      linarith [htot1, hwsum]
    have ht_le_u : t ≤ ∑ g ∈ (Finset.univ : Finset (Fin m)), V.weight 1 g := by
      change t ≤ V.bundleVal 1 Finset.univ; linarith
    obtain ⟨E₁, x₁, _, _, hx₁E₁, hE₁lt, hC₁ge⟩ :=
      exists_maximal_lt_subset Finset.univ (V.weight 1) (fun g _ ↦ V.weight_nonneg 1 g) ht0 ht_le_u
    let C₁ : Finset (Fin m) := insert x₁ E₁
    have hC₁_lt2 : V.bundleVal 1 C₁ < 2 * t := by
      change ∑ g ∈ insert x₁ E₁, V.weight 1 g < 2 * t
      rw [Finset.sum_insert hx₁E₁]
      linarith [hlt_all x₁]
    let R₁ : Finset (Fin m) := Finset.univ \ C₁
    have hR₁_ge3 : 3 * t ≤ V.bundleVal 1 R₁ := by
      rw [bundleVal_sdiff V 1 (Finset.subset_univ C₁)]
      linarith
    obtain ⟨E₂, x₂, hE₂R₁, hx₂R₁, hx₂E₂, hE₂lt, hC₂ge⟩ :=
      exists_maximal_lt_subset R₁ (V.weight 1) (fun g _ ↦ V.weight_nonneg 1 g) ht0
        (show t ≤ V.bundleVal 1 R₁ by linarith)
    let C₂ : Finset (Fin m) := insert x₂ E₂
    have hC₂_sub : C₂ ⊆ R₁ := Finset.insert_subset_iff.2 ⟨hx₂R₁, hE₂R₁⟩
    have hC₂_lt2 : V.bundleVal 1 C₂ < 2 * t := by
      change ∑ g ∈ insert x₂ E₂, V.weight 1 g < 2 * t
      rw [Finset.sum_insert hx₂E₂]
      linarith [hlt_all x₂]
    let C₃ : Finset (Fin m) := R₁ \ C₂
    have hC₃_ge : t ≤ V.bundleVal 1 C₃ := by
      rw [bundleVal_sdiff V 1 hC₂_sub]
      linarith
    -- `C₁, C₂, C₃` partition `univ`, so their `V_0`-cheapest costs `≤ (1/3) * V_0(univ) ≤ k * w0`.
    have hdisj12 : Disjoint C₁ C₂ := Finset.disjoint_sdiff.mono_right hC₂_sub
    have hdisj13 : Disjoint C₁ C₃ := Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
    have hdisj23 : Disjoint C₂ C₃ := Finset.disjoint_sdiff
    have hsum0_C : V.bundleVal 0 C₁ + V.bundleVal 0 C₂ + V.bundleVal 0 C₃ ≤ 1 := by
      have hu : C₁ ∪ C₂ ∪ C₃ = Finset.univ := by
        ext g
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true, R₁, C₃]
        by_cases h1 : g ∈ C₁ <;> by_cases h2 : g ∈ C₂ <;> simp [h1, h2]
      have h12 : V.bundleVal 0 (C₁ ∪ C₂) = V.bundleVal 0 C₁ + V.bundleVal 0 C₂ :=
        bundleVal_union_of_disjoint V 0 hdisj12
      have h123 : V.bundleVal 0 (C₁ ∪ C₂ ∪ C₃) =
          V.bundleVal 0 (C₁ ∪ C₂) + V.bundleVal 0 C₃ :=
        bundleVal_union_of_disjoint V 0 (Finset.disjoint_union_left.2 ⟨hdisj13, hdisj23⟩)
      rw [hu] at h123
      linarith
    have hthird : (1 : ℝ) / 3 ≤ k * w0 := by
      dsimp [k]
      nlinarith [hwsum, hcase2, hsqrt3_gt, hw0]
    by_cases hc1 : V.bundleVal 0 C₁ ≤ k * w0
    · exact hfrom_subset C₁ hc1 hC₁ge
    · by_cases hc2 : V.bundleVal 0 C₂ ≤ k * w0
      · exact hfrom_subset C₂ hc2 hC₂ge
      · exact hfrom_subset C₃ (by linarith) hC₃_ge
  -- Subcase 3.3: `H.card = 1`, say `H = {h₁}`.
  · have hHcard1 : H.card = 1 := by
      have hpos : 0 < H.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hH0)
      omega
    obtain ⟨h₁, hHeq⟩ := Finset.card_eq_one.1 hHcard1
    have hh₁_mem : h₁ ∈ H := by rw [hHeq]; exact Finset.mem_singleton_self h₁
    have ht_h₁ : t ≤ V.weight 1 h₁ := (Finset.mem_filter.1 hh₁_mem).2
    -- Subcase 3.3a: `V_0(h₁) ≤ k * w0` → assign `{h₁}` to Agent 0.
    by_cases hh₁0 : V.weight 0 h₁ ≤ k * w0
    · exact hfrom_subset {h₁} (by simpa using hh₁0) (by simpa using ht_h₁)
    -- Subcase 3.3b: `V_0(h₁) > k * w0`. Let `M' = univ \ {h₁}`.
    push Not at hh₁0
    let M' : Finset (Fin m) := Finset.univ \ {h₁}
    have hM'_lt : ∀ g ∈ M', V.weight 1 g < t := by
      intro g hg
      by_contra hge
      push Not at hge
      have hmem : g ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ g, hge⟩
      rw [hHeq, Finset.mem_singleton] at hmem
      exact (Finset.mem_sdiff.1 hg).2 (Finset.mem_singleton.2 hmem)
    have hM'_v0 : V.bundleVal 0 M' < 1 - k * w0 := by
      rw [bundleVal_sdiff V 0 (Finset.subset_univ _), V.bundleVal_singleton]
      linarith
    have hM'_v1_ge2 : 2 * t ≤ V.bundleVal 1 M' := by
      rw [bundleVal_sdiff V 1 (Finset.subset_univ _), V.bundleVal_singleton]
      have h2k1 : w0 + w1 ≤ (2 * k - 1) * w1 := by
        dsimp [k]
        nlinarith [hcase1, hsq3, hsqrt3_gt, hw0, hw1]
      linarith [hsingle1 h₁, htot1, hwsum]
    obtain ⟨E₁, x₁, hE₁M', hx₁M', hx₁E₁, hE₁lt, hD₁ge⟩ :=
      exists_maximal_lt_subset M' (V.weight 1) (fun g _ ↦ V.weight_nonneg 1 g) ht0
        (show t ≤ V.bundleVal 1 M' by linarith)
    let E₂ : Finset (Fin m) := {x₁}
    let D₁ : Finset (Fin m) := insert x₁ E₁
    change V.bundleVal 1 E₁ < t at hE₁lt
    change t ≤ V.bundleVal 1 D₁ at hD₁ge
    have hD₁_sub : D₁ ⊆ M' := Finset.insert_subset_iff.2 ⟨hx₁M', hE₁M'⟩
    let E₃ : Finset (Fin m) := M' \ D₁
    -- Subcase 3.3b(i): `t ≤ V_1(E₃)` → split `M'` into `(D₁, E₃)`, Agent 0 takes cheaper!
    by_cases hE₃ge : t ≤ V.bundleVal 1 E₃
    · have hsum_D : V.bundleVal 0 D₁ + V.bundleVal 0 E₃ = V.bundleVal 0 M' := by
        rw [bundleVal_sdiff V 0 hD₁_sub]
        ring
      have hhalf : 1 - k * w0 ≤ 2 * (k * w0) := by
        dsimp [k]
        nlinarith [hwsum, hcase2, hsqrt3_gt, hw0]
      by_cases hD₁0 : V.bundleVal 0 D₁ ≤ k * w0
      · exact hfrom_subset D₁ hD₁0 hD₁ge
      · exact hfrom_subset E₃ (by linarith) hE₃ge
    -- Subcase 3.3b(ii): `V_1(E₃) < t` → every pair among `(E₁, E₂, E₃)` has `V_1 ≥ t`,
    -- and `V_1(M') < 3 * t` forces `(2 / 3) * (1 - k * w0) ≤ k * w0`!
    · push Not at hE₃ge
      have hE₂lt : V.bundleVal 1 E₂ < t := by
        simpa [E₂, V.bundleVal_singleton] using hM'_lt x₁ hx₁M'
      have hdisj12 : Disjoint E₁ E₂ := Finset.disjoint_singleton_right.2 hx₁E₁
      have hdisj13 : Disjoint E₁ E₃ :=
        Finset.disjoint_sdiff.mono_left (Finset.subset_insert x₁ E₁)
      have hdisj23 : Disjoint E₂ E₃ :=
        Finset.disjoint_sdiff.mono_left
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x₁ E₁))
      have hD₁eq : E₁ ∪ E₂ = D₁ := by
        ext g
        simp only [E₂, D₁, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        exact or_comm
      have hsum_part : ∀ i : Fin 2,
          V.bundleVal i E₁ + V.bundleVal i E₂ + V.bundleVal i E₃ = V.bundleVal i M' := by
        intro i
        have h1 := bundleVal_union_of_disjoint V i hdisj12
        rw [hD₁eq] at h1
        rw [bundleVal_sdiff V i hD₁_sub]
        linarith
      -- `V_1(M') < 3 * t` yields `(3k - 3) * w1 < 2 * w0`, hence `(2/3) * (1 - k * w0) ≤ k * w0`.
      have hM'_lt3 : V.bundleVal 1 M' < 3 * t := by
        have := hsum_part 1
        linarith
      have h3t_bound : (3 * k - 3) * w1 < 2 * w0 := by
        have h1 : V.bundleVal 1 M' = V.bundleVal 1 Finset.univ - V.weight 1 h₁ := by
          rw [bundleVal_sdiff V 1 (Finset.subset_univ _), V.bundleVal_singleton]
        linarith [hsingle1 h₁, htot1, hwsum]
      have htwothirds : 2 * (1 - k * w0) ≤ 3 * (k * w0) := by
        have hprod : (4 : ℝ) ≤ (3 * k - 3) * (5 * k - 2) := by
          dsimp [k]
          nlinarith [hsq3, hsqrt3_gt]
        have h3k3_pos : 0 < 3 * k - 3 := by linarith
        have hmul : 4 * w0 ≤ (3 * k - 3) * (5 * k - 2) * w0 :=
          mul_le_mul_of_nonneg_right hprod hw0.le
        have hstep : (3 * k - 3) * (2 * w1) ≤ (3 * k - 3) * ((5 * k - 2) * w0) := by
          linarith [h3t_bound, hmul]
        have h2w1 : 2 * w1 ≤ (5 * k - 2) * w0 := le_of_mul_le_mul_left hstep h3k3_pos
        linarith [hwsum]
      -- Each of the 3 pairwise unions `E₁ ∪ E₂`, `E₁ ∪ E₃`, `E₂ ∪ E₃` has `V_1 ≥ t`.
      have h12_v1 : t ≤ V.bundleVal 1 (E₁ ∪ E₂) := by rw [hD₁eq]; exact hD₁ge
      have h13_v1 : t ≤ V.bundleVal 1 (E₁ ∪ E₃) := by
        rw [bundleVal_union_of_disjoint V 1 hdisj13]
        have := hsum_part 1
        linarith
      have h23_v1 : t ≤ V.bundleVal 1 (E₂ ∪ E₃) := by
        rw [bundleVal_union_of_disjoint V 1 hdisj23]
        have := hsum_part 1
        linarith
      have hsum0_pairs : V.bundleVal 0 (E₁ ∪ E₂) + V.bundleVal 0 (E₁ ∪ E₃) +
          V.bundleVal 0 (E₂ ∪ E₃) = 2 * V.bundleVal 0 M' := by
        rw [bundleVal_union_of_disjoint V 0 hdisj12,
          bundleVal_union_of_disjoint V 0 hdisj13,
          bundleVal_union_of_disjoint V 0 hdisj23]
        have := hsum_part 0
        linarith
      by_cases h12_0 : V.bundleVal 0 (E₁ ∪ E₂) ≤ k * w0
      · exact hfrom_subset (E₁ ∪ E₂) h12_0 h12_v1
      · by_cases h13_0 : V.bundleVal 0 (E₁ ∪ E₃) ≤ k * w0
        · exact hfrom_subset (E₁ ∪ E₃) h13_0 h13_v1
        · exact hfrom_subset (E₂ ∪ E₃) (by linarith) h23_v1

/-! ### Unconditional two-agent weighted `WMMS` guarantee ([WangLiLu2024]) -/

/-- Every two-agent asymmetric chore division instance admits a `(√3 + 1) / 2`-`WMMS` assignment
([WangLiLu2024]). -/
theorem exists_two_agent_wmms {m : ℕ} (w : Entitlements 2) (V : AdditiveValuation 2 m ℝ) :
    ∃ A : BundleAllocation 2 m, IsAlphaWMMS w V ((Real.sqrt 3 + 1) / 2) A := by
  have hk_nonneg : 0 ≤ (Real.sqrt 3 + 1) / 2 := by positivity
  -- WLOG sort the two entitlements so `w_0 ≤ w_1`.
  suffices hsorted : ∀ (w' : Entitlements 2) (V' : AdditiveValuation 2 m ℝ),
      w'.val 0 ≤ w'.val 1 →
        ∃ A : BundleAllocation 2 m, IsAlphaWMMS w' V' ((Real.sqrt 3 + 1) / 2) A by
    by_cases hle : w.val 0 ≤ w.val 1
    · exact hsorted w V hle
    · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hle' : (w.relabel σ).val 0 ≤ (w.relabel σ).val 1 := by
        simp only [Entitlements.relabel_val, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact le_of_not_ge hle
      obtain ⟨A', hA'⟩ := hsorted (w.relabel σ) (relabelValuation V σ) hle'
      refine ⟨A'.relabel σ.symm, isAlphaWMMS_iff.2
        ⟨(BundleAllocation.isComplete_relabel σ.symm).2 hA'.isComplete, fun i ↦ ?_⟩⟩
      have h1 := hA'.cost_le (σ.symm i)
      rw [relabelValuation_bundleVal, wmms_relabel] at h1
      simpa using h1
  intro w' V' hle
  -- If either agent has `wmms = 0`, assign all chores to her; otherwise scale so `wmms = w'`.
  by_cases hzero : ∃ i₀ : Fin 2, wmms w' V' i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    exact exists_isAlphaWMMS_of_wmms_eq_zero hk_nonneg hi₀
  · push Not at hzero
    have hpos : ∀ i : Fin 2, 0 < wmms w' V' i :=
      fun i ↦ lt_of_le_of_ne (wmms_nonneg w' V' i) (Ne.symm (hzero i))
    let c : Fin 2 → ℝ := fun i ↦ w'.val i / wmms w' V' i
    have hc_pos : ∀ i : Fin 2, 0 < c i := fun i ↦ div_pos (w'.pos i) (hpos i)
    have hc_nonneg : ∀ i : Fin 2, 0 ≤ c i := fun i ↦ (hc_pos i).le
    let V'' := scaleValuation V' c hc_nonneg
    have hV''_wmms : ∀ i : Fin 2, wmms w' V'' i = w'.val i := by
      intro i
      rw [wmms_scaleValuation]
      dsimp [c]
      exact div_mul_cancel₀ (w'.val i) (hpos i).ne'
    obtain ⟨A, hA⟩ := exists_two_agent_wmms_normalized hle hV''_wmms
    refine ⟨A, isAlphaWMMS_iff.2 ⟨hA.isComplete, fun i ↦ ?_⟩⟩
    have hb := hA.cost_le i
    rw [scaleValuation_bundleVal, wmms_scaleValuation] at hb
    exact le_of_mul_le_mul_left (by linarith) (hc_pos i)

/-- For any two-agent entitlement vector `w`, `bestApprox w ≤ (√3 + 1) / 2`. -/
theorem bestApprox_two_weighted_le (w : Entitlements 2) :
    bestApprox w ≤ (Real.sqrt 3 + 1) / 2 :=
  bestApprox_le (mem_achievableFactors_iff.2 fun _ V ↦ exists_two_agent_wmms w V)

end Papers.arxiv_2510_10698
