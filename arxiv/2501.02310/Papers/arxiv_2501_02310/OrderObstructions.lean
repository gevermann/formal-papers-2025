module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siqi Wei, Victoria Guenter, Raymond J.
   Spiteri, "Improving the stability and efficiency of high-order operator-splitting methods",
   arXiv:2501.02310, https://arxiv.org/abs/2501.02310. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02310.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order Conditions, Stage and Sub-Integration Bounds, and Splitting Families

Formalizes the order-condition analysis, stage and sub-integration lower bounds, Goldman–Kaper
backward-step necessity, Ruth's isolated third-order method, the two one-parameter families of
three-stage third-order two-split methods, and the verified local error measures of the tabulated
schemes in `arXiv:2501.02310`.

## Main declarations

- `Papers.arxiv_2501_02310.leadingError3Coeff1`,
  `Papers.arxiv_2501_02310.leadingError3Coeff2`,
  `Papers.arxiv_2501_02310.isOrderThree_iff_leadingError3Coeff_eq_zero`: third-order local error
  commutator defect coefficients.
- `Papers.arxiv_2501_02310.twoStage_first_four_order_eqns_unique`,
  `Papers.arxiv_2501_02310.not_exists_twoStage_isOrderThree`,
  `Papers.arxiv_2501_02310.three_le_stages_of_isOrderThree`: non-existence of 2-stage real
  third-order two-split methods (`s ≥ 3`).
- `Papers.arxiv_2501_02310.three_le_card_weights1_ne_zero`,
  `Papers.arxiv_2501_02310.three_le_card_weights2_ne_zero`,
  `Papers.arxiv_2501_02310.six_le_subintegrationCount_of_isOrderThree`,
  `Papers.arxiv_2501_02310.subintegrationCount_eq_six_of_isOrderThree`: minimum six
  sub-integrations (`f(M) ≥ 6`) for every real third-order two-split method.
- `Papers.arxiv_2501_02310.goldmanKaper_cubic_identity_left`,
  `Papers.arxiv_2501_02310.goldmanKaper_cubic_identity_right`,
  `Papers.arxiv_2501_02310.exists_weights1_neg_of_isOrderThree`,
  `Papers.arxiv_2501_02310.exists_weights2_neg_of_isOrderThree`: Goldman–Kaper cubic
  sum-of-squares identities and necessity of negative step weights in both operators.
- `Papers.arxiv_2501_02310.ruthTwoSplit_isOrderThree`,
  `Papers.arxiv_2501_02310.ruthTwoSplit_subintegrationCount`,
  `Papers.arxiv_2501_02310.ruthTwoSplit_lem3`,
  `Papers.arxiv_2501_02310.not_ruthTwoSplit_isOrderFour`,
  `Papers.arxiv_2501_02310.ruthTwoSplit_unique_of_weights2_last_eq_one`,
  `Papers.arxiv_2501_02310.threeStageDiscriminant`,
  `Papers.arxiv_2501_02310.threeStageDiscriminant_factor`,
  `Papers.arxiv_2501_02310.threeStageOrderThreeBranch`,
  `Papers.arxiv_2501_02310.threeStageOrderThreeBranch_isOrderThree`: Ruth's isolated solution,
  the two one-parameter three-stage third-order families, and tabulated method bounds.

## Source correspondence

- `beat_ruth_thesis.tex` (`arXiv:2501.02310`):
  - Section 1, `[goldman1996]`:
    `exists_weights1_neg_of_isOrderThree`, `exists_weights2_neg_of_isOrderThree`.
  - Section 2.1, `\cref{tab:Ruthcoeff}`:
    `ruthTwoSplit_isOrderThree`, `ruthTwoSplit_subintegrationCount`, `not_ruthTwoSplit_isOrderFour`,
    `ruthTwoSplit_unique_of_weights2_last_eq_one`.
  - Section 2.2, `\cref{eq:lem_3rd}`:
    `leadingError3Coeff1`, `leadingError3Coeff2`, `isOrderThree_iff_leadingError3Coeff_eq_zero`,
    `ruthTwoSplit_lyndonDefect41`, `ruthTwoSplit_lyndonDefect42`, `ruthTwoSplit_lyndonDefect43`,
    `ruthTwoSplit_lem3`.
  - Section 2.3, `\cref{OS23ordercond}`, `\cref{tab:Emb32AKScoeff}`:
    `twoStage_first_four_order_eqns_unique`, `not_exists_twoStage_isOrderThree`,
    `three_le_stages_of_isOrderThree`, `three_le_card_weights1_ne_zero`,
    `three_le_card_weights2_ne_zero`, `six_le_subintegrationCount_of_isOrderThree`,
    `subintegrationCount_eq_six_of_isOrderThree`, `threeStageDiscriminant`,
    `threeStageDiscriminant_factor`, `threeStageOrderThreeBranch`,
    `threeStageOrderThreeBranch_isOrderThree`, `aks3PrintedTwoSplit_isPalindromic`,
    `aks3PrintedTwoSplit_lem3_approx`.
  - Section 3.1, `\cref{tab:osftscoeff}`, `\cref{tab:comp_method}`:
    `ruthTwoSplit_lem3_approx`, `os437MinLEMPrintedTwoSplit_subintegrationCount`,
    `os437MinLEMPrintedTwoSplit_lem3_lt`.
  - Section 4.2, `\cref{tab:os437DR_minx}`:
    `os437DRMinXPrintedTwoSplit_subintegrationCount`, `os437DRMinXPrintedTwoSplit_isOrderOne`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open NumericalAnalysis

namespace Papers.arxiv_2501_02310

/-! ### Leading Error `E_3` Commutator Defect Coefficients -/

section LeadingErrorThree

/-- Coefficient `3 ∑_{i} α_i^{[2]} (∑_{k > i} α_k^{[1]})^2 - 1` multiplying
`[D^{[1]}, [D^{[1]}, D^{[2]}]]` in `E_3`. -/
def leadingError3Coeff1 {s : ℕ} (M : TwoSplitMethod s) : ℝ :=
  3 * (∑ i : Fin s, M.weights2 i * (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2) - 1

/-- Coefficient `3 ∑_{i} α_i^{[1]} (∑_{k ≥ i} α_k^{[2]})^2 - 1` multiplying
`[[D^{[1]}, D^{[2]}], D^{[2]}]` in `E_3`. -/
def leadingError3Coeff2 {s : ℕ} (M : TwoSplitMethod s) : ℝ :=
  3 * (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2) - 1

/-- A two-split method has order 3 if and only if it has order 2 and both leading `E_3`
commutator defect coefficients vanish. -/
theorem isOrderThree_iff_leadingError3Coeff_eq_zero {s : ℕ} (M : TwoSplitMethod s) :
    M.IsOrderThree ↔ M.IsOrderTwo ∧ leadingError3Coeff1 M = 0 ∧ leadingError3Coeff2 M = 0 := by
  rw [TwoSplitMethod.isOrderThree_iff, leadingError3Coeff1, leadingError3Coeff2]
  constructor
  · rintro ⟨h2, ha, hb⟩
    refine ⟨h2, ?_, ?_⟩ <;> linarith
  · rintro ⟨h2, ha, hb⟩
    refine ⟨h2, ?_, ?_⟩ <;> linarith

end LeadingErrorThree

/-! ### Non-Existence of Two-Stage Real Third-Order Two-Split Methods -/

section TwoStageObstruction

/-- The first four order-3 equations on `TwoSplitMethod 2` uniquely determine
`α^[1] = (1/3, 2/3)` and `α^[2] = (3/4, 1/4)`. -/
theorem twoStage_first_four_order_eqns_unique {M : TwoSplitMethod 2} (h2 : M.IsOrderTwo)
    (h3a : (∑ i : Fin 2, M.weights2 i *
      (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2) = 1 / 3) :
    M.weights1 0 = 1 / 3 ∧ M.weights1 1 = 2 / 3 ∧
      M.weights2 0 = 3 / 4 ∧ M.weights2 1 = 1 / 4 := by
  rw [TwoSplitMethod.isOrderTwo_iff, TwoSplitMethod.isOrderOne_iff] at h2
  obtain ⟨⟨h1a, h1b⟩, h2eq⟩ := h2
  rw [Fin.sum_univ_two] at h1a h1b h2eq h3a
  have hf0 : (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} := by ext k; fin_cases k <;> simp
  have hf1 : (Finset.univ.filter (· ≤ (1 : Fin 2))) = Finset.univ := by ext k; fin_cases k <;> simp
  have hg0 : (Finset.univ.filter ((0 : Fin 2) < ·)) = {1} := by ext k; fin_cases k <;> simp
  have hg1 : (Finset.univ.filter ((1 : Fin 2) < ·)) = ∅ := by ext k; fin_cases k <;> simp
  rw [hf0, hf1, Finset.sum_singleton, Fin.sum_univ_two] at h2eq
  rw [hg0, hg1, Finset.sum_singleton, Finset.sum_empty] at h3a
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h3a
  have hprod : M.weights2 0 * M.weights1 1 = 1 / 2 := by
    have hmul1 : (M.weights2 0 + M.weights2 1) * (M.weights1 0 + M.weights1 1) = 1 := by
      rw [h1b, h1a, one_mul]
    linarith [show M.weights2 0 * M.weights1 1 =
      (M.weights2 0 + M.weights2 1) * (M.weights1 0 + M.weights1 1) -
        (M.weights2 0 * M.weights1 0 + M.weights2 1 * (M.weights1 0 + M.weights1 1)) by ring]
  have hw20_ne : M.weights2 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    norm_num at hprod
  have hw11 : M.weights1 1 = 2 / 3 := by
    have hmul : M.weights2 0 * M.weights1 1 * (M.weights1 1 - 2 / 3) = 0 := by
      calc
        M.weights2 0 * M.weights1 1 * (M.weights1 1 - 2 / 3)
            = M.weights2 0 * M.weights1 1 ^ 2 - (2 / 3) * (M.weights2 0 * M.weights1 1) := by ring
        _ = 1 / 3 - (2 / 3) * (1 / 2) := by rw [h3a, hprod]
        _ = 0 := by norm_num
    rcases mul_eq_zero.mp hmul with h | h
    · exfalso
      rw [h] at hprod
      norm_num at hprod
    · linarith
  have hw10 : M.weights1 0 = 1 / 3 := by linarith
  have hw20 : M.weights2 0 = 3 / 4 := by
    rw [hw11] at hprod
    linarith
  have hw21 : M.weights2 1 = 1 / 4 := by linarith
  exact ⟨hw10, hw11, hw20, hw21⟩

/-- No 2-stage real two-split method satisfies the third-order conditions
(`(1/3)*1^2 + (2/3)*(1/4)^2 = 3/8 ≠ 1/3`). -/
theorem not_exists_twoStage_isOrderThree : ¬ ∃ M : TwoSplitMethod 2, M.IsOrderThree := by
  rintro ⟨M, h3⟩
  obtain ⟨hw10, hw11, hw20, hw21⟩ := twoStage_first_four_order_eqns_unique h3.1 h3.2.1
  have h3b := h3.2.2
  rw [Fin.sum_univ_two] at h3b
  have hk0 : (Finset.univ.filter ((0 : Fin 2) ≤ ·)) = Finset.univ := by ext k; fin_cases k <;> simp
  have hk1 : (Finset.univ.filter ((1 : Fin 2) ≤ ·)) = {1} := by ext k; fin_cases k <;> simp
  rw [hk0, hk1, Fin.sum_univ_two, Finset.sum_singleton, hw10, hw11, hw20, hw21] at h3b
  norm_num at h3b

/-- Every real third-order two-split method requires at least `s ≥ 3` stages. -/
theorem three_le_stages_of_isOrderThree {s : ℕ} {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    3 ≤ s := by
  by_contra hlt
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs with rfl | rfl | rfl
  · have h1 := h.isOrderOne.1
    simp at h1
  · have h1 := h.isOrderOne.1
    have h2 := h.isOrderOne.2
    have hord2 := h.isOrderTwo.2
    simp only [Fin.sum_univ_one] at h1 h2 hord2
    have hf : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {0} := by ext k; fin_cases k; simp
    rw [hf, Finset.sum_singleton, h1, h2] at hord2
    norm_num at hord2
  · exact not_exists_twoStage_isOrderThree ⟨M, h⟩

end TwoStageObstruction

/-! ### General Sub-Integration Lower Bound `f(M) ≥ 6` -/

section SubintegrationLowerBound

private lemma sum_eq_of_support_subset {s : ℕ} (w : Fin s → ℝ) (S : Finset (Fin s))
    (hsupp : ∀ k : Fin s, k ∉ S → w k = 0) (P : Fin s → Prop) [DecidablePred P] :
    (∑ k ∈ Finset.univ.filter P, w k) = ∑ k ∈ S.filter P, w k := by
  rw [← Finset.sum_subset (Finset.filter_subset_filter P (Finset.subset_univ S))]
  intro k hk hnot
  rw [Finset.mem_filter] at hk hnot
  exact hsupp k fun hkS ↦ hnot ⟨hkS, hk.2⟩

/-- Every real third-order two-split method has at least `3` nonzero weights in its first
operator slot. -/
theorem three_le_card_weights1_ne_zero {s : ℕ} {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    3 ≤ (Finset.univ.filter fun k : Fin s ↦ M.weights1 k ≠ 0).card := by
  by_contra hlt
  set S : Finset (Fin s) := Finset.univ.filter fun k : Fin s ↦ M.weights1 k ≠ 0
  have hsupp : ∀ k : Fin s, k ∉ S → M.weights1 k = 0 := by
    intro k hk
    by_contra hne
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
  have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    have hsum : (∑ k : Fin s, M.weights1 k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hsupp k (h0 ▸ Finset.notMem_empty k)
    have h1 := h.isOrderOne.1
    linarith
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hsupp1 : ∀ k : Fin s, k ≠ i₀ → M.weights1 k = 0 := fun k hk ↦
      hsupp k (by simp [hi₀, hk])
    have hw1_i₀ : M.weights1 i₀ = 1 := by
      have hs1 := h.isOrderOne.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hs1
      have hrest : (∑ k ∈ Finset.univ.erase i₀, M.weights1 k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hsupp1 k (Finset.ne_of_mem_erase hk)
      linarith
    set B : ℝ := ∑ i ∈ Finset.univ.filter (i₀ ≤ ·), M.weights2 i
    have hord2 : B = 1 / 2 := by
      have heq := h.isOrderTwo.2
      have hterm : ∀ i : Fin s, M.weights2 i *
          (∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) =
          if i₀ ≤ i then M.weights2 i else 0 := fun i ↦ by
        rw [sum_eq_of_support_subset M.weights1 S hsupp (· ≤ i), hi₀]
        by_cases hle : i₀ ≤ i
        · have hf : ({i₀} : Finset (Fin s)).filter (· ≤ i) = {i₀} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl
            exact hle
          rw [hf, Finset.sum_singleton, hw1_i₀, mul_one, ite_eq_left hle]
        · have hf : ({i₀} : Finset (Fin s)).filter (· ≤ i) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]
            rintro rfl
            exact hle
          rw [hf, Finset.sum_empty, mul_zero, ite_eq_right hle]
      simp_rw [hterm, ← Finset.sum_filter] at heq
      exact heq
    have hord3 : B ^ 2 = 1 / 3 := by
      have heq := h.2.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at heq
      have hrest : (∑ i ∈ Finset.univ.erase i₀, M.weights1 i *
          (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hsupp1 i (Finset.ne_of_mem_erase hi), zero_mul]
      rw [hrest, add_zero, hw1_i₀, one_mul] at heq
      exact heq
    rw [hord2] at hord3
    norm_num at hord3
  · obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp h2
    obtain ⟨i₁, i₂, hi_lt, hS_pair⟩ : ∃ i₁ i₂ : Fin s, i₁ < i₂ ∧ S = {i₁, i₂} := by
      rcases lt_trichotomy x y with hlt' | rfl | hgt'
      · exact ⟨x, y, hlt', hS⟩
      · exact absurd rfl hxy
      · exact ⟨y, x, hgt', by rw [hS, Finset.pair_comm]⟩
    have hi_ne : i₁ ≠ i₂ := ne_of_lt hi_lt
    have hsupp2 : ∀ k : Fin s, k ≠ i₁ → k ≠ i₂ → M.weights1 k = 0 := fun k hk1 hk2 ↦
      hsupp k (by simp [hS_pair, hk1, hk2])
    set a₁ : ℝ := M.weights1 i₁
    set a₂ : ℝ := M.weights1 i₂
    have ha_sum : a₁ + a₂ = 1 := by
      have hs1 := h.isOrderOne.1
      have hsub : ({i₁, i₂} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hsupp2 k hk.1 hk.2)] at hs1
      rw [Finset.sum_pair hi_ne] at hs1
      exact hs1
    set B₀ : ℝ := ∑ k ∈ Finset.univ.filter (· < i₁), M.weights2 k
    set B₁ : ℝ := ∑ k ∈ Finset.univ.filter (fun k ↦ i₁ ≤ k ∧ k < i₂), M.weights2 k
    set B₂ : ℝ := ∑ k ∈ Finset.univ.filter (i₂ ≤ ·), M.weights2 k
    have hB_sum : B₀ + B₁ + B₂ = 1 := by
      have h01 : B₀ + B₁ = ∑ k ∈ Finset.univ.filter (· < i₂), M.weights2 k := by
        rw [← Finset.sum_union
          (Finset.disjoint_filter.mpr fun k _ hk1 hk2 ↦ not_lt_of_ge hk2.1 hk1)]
        congr 1
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hk | ⟨_, hk⟩)
          · exact lt_trans hk hi_lt
          · exact hk
        · intro hk
          by_cases hlt1 : k < i₁
          · exact Or.inl hlt1
          · exact Or.inr ⟨le_of_not_gt hlt1, hk⟩
      rw [h01, ← Finset.sum_union
        (Finset.disjoint_filter.mpr fun k _ hk1 hk2 ↦ not_le_of_gt hk1 hk2)]
      have huniv : Finset.univ.filter (· < i₂) ∪ Finset.univ.filter (i₂ ≤ ·) = Finset.univ := by
        ext k
        simp [lt_or_ge]
      rw [huniv]
      exact h.isOrderOne.2
    have hB12 : (∑ k ∈ Finset.univ.filter (i₁ ≤ ·), M.weights2 k) = B₁ + B₂ := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun k _ hk1 hk2 ↦ not_le_of_gt hk1.2 hk2)]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hge1
        by_cases hlt2 : k < i₂
        · exact Or.inl ⟨hge1, hlt2⟩
        · exact Or.inr (le_of_not_gt hlt2)
      · rintro (⟨hge1, _⟩ | hge2)
        · exact hge1
        · exact le_trans (le_of_lt hi_lt) hge2
    have hord2 : B₁ * a₁ + B₂ = 1 / 2 := by
      have heq := h.isOrderTwo.2
      have hterm : ∀ i : Fin s, M.weights2 i *
          (∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) =
          (if i < i₁ then 0 else if i₁ ≤ i ∧ i < i₂ then M.weights2 i * a₁
            else M.weights2 i) := fun i ↦ by
        rw [sum_eq_of_support_subset M.weights1 S hsupp (· ≤ i), hS_pair]
        by_cases hlt1 : i < i₁
        · have hemp : ({i₁, i₂} : Finset (Fin s)).filter (· ≤ i) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl)
            · exact not_le_of_gt hlt1
            · exact not_le_of_gt (lt_trans hlt1 hi_lt)
          rw [hemp, Finset.sum_empty, mul_zero, ite_eq_left hlt1]
        · have hge1 : i₁ ≤ i := le_of_not_gt hlt1
          by_cases hlt2 : i < i₂
          · have hsub1 : ({i₁, i₂} : Finset (Fin s)).filter (· ≤ i) = {i₁} := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hk⟩
                · rfl
                · exact absurd hk (not_le_of_gt hlt2)
              · rintro rfl
                exact ⟨Or.inl rfl, hge1⟩
            rw [hsub1, Finset.sum_singleton, ite_eq_right hlt1, ite_eq_left ⟨hge1, hlt2⟩]
          · have hge2 : i₂ ≤ i := le_of_not_gt hlt2
            have hemp : ({i₁, i₂} : Finset (Fin s)).filter (· ≤ i) = {i₁, i₂} := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                and_iff_left_iff_imp]
              rintro (rfl | rfl) <;> assumption
            rw [hemp, Finset.sum_pair hi_ne]
            simp only [hlt1, ↓reduceIte, hge1, hlt2, and_false]
            change M.weights2 i * (a₁ + a₂) = M.weights2 i
            rw [ha_sum, mul_one]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add] at heq
      have hmid : (∑ x ∈ (Finset.univ.filter fun x ↦ ¬ x < i₁).filter (fun x ↦ i₁ ≤ x ∧ x < i₂),
          M.weights2 x * a₁) = B₁ * a₁ := by
        rw [← Finset.sum_mul]
        congr 2
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨not_lt_of_ge h'.1, h'⟩⟩
      have htail : (∑ x ∈ (Finset.univ.filter fun x ↦ ¬ x < i₁).filter
          (fun x ↦ ¬ (i₁ ≤ x ∧ x < i₂)), M.weights2 x) = B₂ := by
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, not_and]
        exact ⟨fun h' ↦ h'.2 h'.1, fun h' ↦ ⟨le_trans (le_of_lt hi_lt) h', fun _ ↦ h'⟩⟩
      rw [hmid, htail] at heq
      exact heq
    have hord3a : B₀ + B₁ * a₂ ^ 2 = 1 / 3 := by
      have heq := h.2.1
      have hterm : ∀ i : Fin s, M.weights2 i *
          (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2 =
          (if i < i₁ then M.weights2 i else if i₁ ≤ i ∧ i < i₂ then M.weights2 i * a₂ ^ 2
            else 0) := fun i ↦ by
        rw [sum_eq_of_support_subset M.weights1 S hsupp (i < ·), hS_pair]
        by_cases hlt1 : i < i₁
        · have hlt2 : i < i₂ := lt_trans hlt1 hi_lt
          have hfull : ({i₁, i₂} : Finset (Fin s)).filter (i < ·) = {i₁, i₂} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              and_iff_left_iff_imp]
            rintro (rfl | rfl) <;> assumption
          rw [hfull, Finset.sum_pair hi_ne]
          simp only [hlt1, ↓reduceIte]
          change M.weights2 i * (a₁ + a₂) ^ 2 = M.weights2 i
          rw [ha_sum, one_pow, mul_one]
        · have hge1 : i₁ ≤ i := le_of_not_gt hlt1
          by_cases hlt2 : i < i₂
          · have hsub2 : ({i₁, i₂} : Finset (Fin s)).filter (i < ·) = {i₂} := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hk⟩
                · exact absurd hk (not_lt_of_ge hge1)
                · rfl
              · rintro rfl
                exact ⟨Or.inr rfl, hlt2⟩
            rw [hsub2, Finset.sum_singleton]
            simp [hlt1, hge1, hlt2, a₂]
          · have hge2 : i₂ ≤ i := le_of_not_gt hlt2
            have hemp : ({i₁, i₂} : Finset (Fin s)).filter (i < ·) = ∅ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | rfl)
              · exact not_lt_of_ge hge1
              · exact not_lt_of_ge hge2
            rw [hemp, Finset.sum_empty]
            simp [hlt1, hge1, hlt2]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero] at heq
      have hmid : (∑ x ∈ (Finset.univ.filter fun x ↦ ¬ x < i₁).filter (fun x ↦ i₁ ≤ x ∧ x < i₂),
          M.weights2 x * a₂ ^ 2) = B₁ * a₂ ^ 2 := by
        rw [← Finset.sum_mul]
        congr 2
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨not_lt_of_ge h'.1, h'⟩⟩
      rw [hmid] at heq
      exact heq
    have hord3b : a₁ * (B₁ + B₂) ^ 2 + a₂ * B₂ ^ 2 = 1 / 3 := by
      have heq := h.2.2
      have hsub : ({i₁, i₂} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hsupp2 k hk.1 hk.2, zero_mul])] at heq
      rw [Finset.sum_pair hi_ne, hB12] at heq
      exact heq
    have hrel1 : B₁ * a₂ * (1 - a₂) = 1 / 6 := by
      have ha1 : a₁ = 1 - a₂ := by linarith
      have hB0 : B₀ = 1 - B₁ - B₂ := by linarith
      have hB2 : B₂ = 1 / 2 - B₁ * (1 - a₂) := by rw [ha1] at hord2; linarith
      rw [hB0, hB2] at hord3a
      linarith [show (1 - B₁ - (1 / 2 - B₁ * (1 - a₂)) + B₁ * a₂ ^ 2) - (1 / 3) =
        1 / 6 - B₁ * a₂ * (1 - a₂) by ring]
    have hrel2 : B₁ ^ 2 * a₂ * (1 - a₂) = 1 / 12 := by
      have ha1 : a₁ = 1 - a₂ := by linarith
      have hB2 : B₂ = 1 / 2 - B₁ * (1 - a₂) := by rw [ha1] at hord2; linarith
      rw [ha1, hB2] at hord3b
      linarith [show ((1 - a₂) * (B₁ + (1 / 2 - B₁ * (1 - a₂))) ^ 2 +
          a₂ * (1 / 2 - B₁ * (1 - a₂)) ^ 2) - (1 / 3) =
        B₁ ^ 2 * a₂ * (1 - a₂) - 1 / 12 by ring]
    have hB1 : B₁ = 1 / 2 := by
      have hdiff : (B₁ - 1 / 2) * (B₁ * a₂ * (1 - a₂)) = 0 := by
        calc
          (B₁ - 1 / 2) * (B₁ * a₂ * (1 - a₂))
              = B₁ ^ 2 * a₂ * (1 - a₂) - (1 / 2) * (B₁ * a₂ * (1 - a₂)) := by ring
          _ = 1 / 12 - (1 / 2) * (1 / 6) := by rw [hrel2, hrel1]
          _ = 0 := by norm_num
      rcases mul_eq_zero.mp hdiff with hB | hzero
      · linarith
      · rw [hzero] at hrel1
        norm_num at hrel1
    rw [hB1] at hrel1
    nlinarith [sq_nonneg (a₂ - 1 / 2)]

/-- Every real third-order two-split method has at least `3` nonzero weights in its second
operator slot. -/
theorem three_le_card_weights2_ne_zero {s : ℕ} {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    3 ≤ (Finset.univ.filter fun k : Fin s ↦ M.weights2 k ≠ 0).card := by
  have hadj := three_le_card_weights1_ne_zero h.adjoint
  have hbij : (Finset.univ.filter fun k : Fin s ↦ M.adjoint.weights1 k ≠ 0).card =
      (Finset.univ.filter fun k : Fin s ↦ M.weights2 k ≠ 0).card :=
    Finset.card_bij (fun k _ ↦ k.rev)
      (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h' ↦ Fin.rev_inj.mp h')
      fun b hb ↦ ⟨b.rev, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, Fin.rev_rev b⟩
  linarith

/-- Every real third-order two-split method requires at least `6` sub-integrations (`f(M) ≥ 6`). -/
theorem six_le_subintegrationCount_of_isOrderThree {s : ℕ} {M : TwoSplitMethod s}
    (h : M.IsOrderThree) : 6 ≤ M.subintegrationCount := by
  rw [TwoSplitMethod.subintegrationCount_def]
  have h1 := three_le_card_weights1_ne_zero h
  have h2 := three_le_card_weights2_ne_zero h
  omega

/-- Every 3-stage real third-order two-split method has all six weights nonzero (`f(M) = 6`). -/
theorem subintegrationCount_eq_six_of_isOrderThree {M : TwoSplitMethod 3} (h : M.IsOrderThree) :
    M.subintegrationCount = 6 :=
  le_antisymm (by simpa using M.subintegrationCount_le)
    (six_le_subintegrationCount_of_isOrderThree h)

end SubintegrationLowerBound

/-! ### Goldman–Kaper Cubic Sum-of-Squares Identities and Backward-Step Necessity -/

section GoldmanKaper

private lemma goldmanKaper_telescoping_sum {s : ℕ} (a b : Fin s → ℝ) :
    (∑ i : Fin s, a i *
        ((∑ k ∈ Finset.univ.filter (· < i), a k) + (1 / 2) * a i -
          (∑ k ∈ Finset.univ.filter (· < i), b k)) ^ 2) +
      (1 / 12) * (∑ i : Fin s, a i ^ 3) =
      (1 / 3) * (∑ i : Fin s, a i) ^ 3 -
        (∑ i : Fin s, a i) ^ 2 * (∑ k : Fin s, b k) +
        (∑ i : Fin s, b i * (∑ k ∈ Finset.univ.filter (· ≤ i), a k) ^ 2) +
        (∑ i : Fin s, a i * (∑ k ∈ Finset.univ.filter (· < i), b k) ^ 2) := by
  induction s with
  | zero => simp
  | succ m ih =>
    let a' : Fin m → ℝ := fun k ↦ a k.castSucc
    let b' : Fin m → ℝ := fun k ↦ b k.castSucc
    have h_ih := ih a' b'
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hpre_a : ∀ i : Fin m,
        (∑ k ∈ Finset.univ.filter (· < i.castSucc), a k) =
          ∑ k ∈ Finset.univ.filter (· < i), a' k := fun i ↦ by
      refine Finset.sum_bij
        (fun k hk ↦ ⟨k.1, lt_trans (Finset.mem_filter.mp hk).2 i.2⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
      · intro _ _ _ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
        ext
        rfl
      · intro _ _
        rfl
    have hpre_b : ∀ i : Fin m,
        (∑ k ∈ Finset.univ.filter (· < i.castSucc), b k) =
          ∑ k ∈ Finset.univ.filter (· < i), b' k := fun i ↦ by
      refine Finset.sum_bij
        (fun k hk ↦ ⟨k.1, lt_trans (Finset.mem_filter.mp hk).2 i.2⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
      · intro _ _ _ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
        ext
        rfl
      · intro _ _
        rfl
    have hle_a : ∀ i : Fin m,
        (∑ k ∈ Finset.univ.filter (· ≤ i.castSucc), a k) =
          ∑ k ∈ Finset.univ.filter (· ≤ i), a' k := fun i ↦ by
      refine Finset.sum_bij
        (fun k hk ↦ ⟨k.1, lt_of_le_of_lt (Finset.mem_filter.mp hk).2 i.2⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
      · intro _ _ _ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
        ext
        rfl
      · intro _ _
        rfl
    have hlast_a : (∑ k ∈ Finset.univ.filter (· < Fin.last m), a k) = ∑ k : Fin m, a' k := by
      refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro j _
        exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by ext; rfl⟩
      · intro _ _; rfl
    have hlast_b : (∑ k ∈ Finset.univ.filter (· < Fin.last m), b k) = ∑ k : Fin m, b' k := by
      refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro j _
        exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by ext; rfl⟩
      · intro _ _; rfl
    have hlast_le : (∑ k ∈ Finset.univ.filter (· ≤ Fin.last m), a k) =
        (∑ k : Fin m, a' k) + a (Fin.last m) := by
      have huniv : Finset.univ.filter (· ≤ Fin.last m) = Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Fin.le_last k
      rw [huniv, Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    simp_rw [hpre_a, hpre_b, hle_a]
    rw [hlast_a, hlast_b, hlast_le]
    set U : ℝ := ∑ k : Fin m, a' k
    set V : ℝ := ∑ k : Fin m, b' k
    set an : ℝ := a (Fin.last m)
    set bn : ℝ := b (Fin.last m)
    have hsplit_lhs :
        ((∑ i : Fin m, a' i *
            ((∑ k ∈ Finset.univ.filter (· < i), a' k) + (1 / 2) * a' i -
              (∑ k ∈ Finset.univ.filter (· < i), b' k)) ^ 2) +
          an * (U + (1 / 2) * an - V) ^ 2) +
        (1 / 12) * ((∑ i : Fin m, a' i ^ 3) + an ^ 3) =
        ((∑ i : Fin m, a' i *
            ((∑ k ∈ Finset.univ.filter (· < i), a' k) + (1 / 2) * a' i -
              (∑ k ∈ Finset.univ.filter (· < i), b' k)) ^ 2) +
          (1 / 12) * (∑ i : Fin m, a' i ^ 3)) +
          (an * (U + (1 / 2) * an - V) ^ 2 + (1 / 12) * an ^ 3) := by ring
    rw [hsplit_lhs, h_ih]
    ring

/-- **Goldman–Kaper First Cubic Sum-of-Squares Identity**: every real third-order two-split method
satisfies `∑_i α_i^{[1]} (∑_{k ≥ i} α_k^{[2]} + ∑_{k < i} α_k^{[1]} + α_i^{[1]}/2 - 1)^2 +
(1/12) ∑_i (α_i^{[1]})^3 = 0`. -/
theorem goldmanKaper_cubic_identity_left {s : ℕ} {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    (∑ i : Fin s, M.weights1 i *
        ((∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) +
          (∑ k ∈ Finset.univ.filter (· < i), M.weights1 k) +
          (1 / 2) * M.weights1 i - 1) ^ 2) +
      (1 / 12) * (∑ i : Fin s, M.weights1 i ^ 3) = 0 := by
  have h1a := h.isOrderOne.1
  have h1b := h.isOrderOne.2
  have hge_b : ∀ i : Fin s,
      (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) - 1 =
        -(∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) := fun i ↦ by
    have hsplit : (∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) +
        (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) = 1 := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun k _ hk1 hk2 ↦ not_le_of_gt hk1 hk2)]
      have huniv : Finset.univ.filter (· < i) ∪ Finset.univ.filter (i ≤ ·) = Finset.univ := by
        ext k; simp [lt_or_ge]
      rw [huniv]
      exact h1b
    linarith
  have hrew : ∀ i : Fin s,
      (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) +
        (∑ k ∈ Finset.univ.filter (· < i), M.weights1 k) +
        (1 / 2) * M.weights1 i - 1 =
      (∑ k ∈ Finset.univ.filter (· < i), M.weights1 k) + (1 / 2) * M.weights1 i -
        (∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) := fun i ↦ by
    linarith [hge_b i]
  simp_rw [hrew]
  rw [goldmanKaper_telescoping_sum M.weights1 M.weights2, h1a, h1b]
  have hadj_a : (∑ i : Fin s, M.weights2 i *
      (∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) ^ 2) = 1 / 3 := by
    have h3 := h.adjoint.2.2
    have hinner : ∀ i : Fin s, (∑ k ∈ Finset.univ.filter (i ≤ ·), M.adjoint.weights2 k) =
        ∑ k ∈ Finset.univ.filter (· ≤ i.rev), M.weights1 k := fun i ↦
      Finset.sum_bij (fun k _ ↦ k.rev)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev] at hk ⊢
          omega)
        (fun _ _ _ _ h' ↦ Fin.rev_inj.mp h')
        (fun k hk ↦ ⟨k.rev, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev] at hk ⊢
          omega, Fin.rev_rev k⟩)
        (fun _ _ ↦ rfl)
    calc
      (∑ i : Fin s, M.weights2 i * (∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) ^ 2)
          = ∑ i : Fin s, M.weights2 i.rev *
              (∑ k ∈ Finset.univ.filter (· ≤ i.rev), M.weights1 k) ^ 2 :=
            (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
      _ = ∑ i : Fin s, M.adjoint.weights1 i *
            (∑ k ∈ Finset.univ.filter (i ≤ ·), M.adjoint.weights2 k) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TwoSplitMethod.adjoint_weights1, hinner]
      _ = 1 / 3 := h3
  have halt_b : (∑ i : Fin s, M.weights1 i *
      (∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) ^ 2) = 1 / 3 :=
    ((M.isOrderThree_alt_iff h.isOrderOne).mpr ⟨h.isOrderTwo, h.2.2⟩).1
  rw [hadj_a, halt_b]
  norm_num

/-- **Goldman–Kaper Second Cubic Sum-of-Squares Identity**: every real third-order two-split
method satisfies the dual cubic sum-of-squares identity on the second operator weights. -/
theorem goldmanKaper_cubic_identity_right {s : ℕ} {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    (∑ i : Fin s, M.weights2 i *
        ((∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) +
          (∑ k ∈ Finset.univ.filter (i < ·), M.weights2 k) +
          (1 / 2) * M.weights2 i - 1) ^ 2) +
      (1 / 12) * (∑ i : Fin s, M.weights2 i ^ 3) = 0 := by
  have hadj := goldmanKaper_cubic_identity_left h.adjoint
  have h1 : ∀ i : Fin s, (∑ k ∈ Finset.univ.filter (i ≤ ·), M.adjoint.weights2 k) =
      ∑ k ∈ Finset.univ.filter (· ≤ i.rev), M.weights1 k := fun i ↦
    Finset.sum_bij (fun k _ ↦ k.rev)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev] at hk ⊢
        omega)
      (fun _ _ _ _ h' ↦ Fin.rev_inj.mp h')
      (fun k hk ↦ ⟨k.rev, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev] at hk ⊢
        omega, Fin.rev_rev k⟩)
      (fun _ _ ↦ rfl)
  have h2 : ∀ i : Fin s, (∑ k ∈ Finset.univ.filter (· < i), M.adjoint.weights1 k) =
      ∑ k ∈ Finset.univ.filter (i.rev < ·), M.weights2 k := fun i ↦
    Finset.sum_bij (fun k _ ↦ k.rev)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev] at hk ⊢
        omega)
      (fun _ _ _ _ h' ↦ Fin.rev_inj.mp h')
      (fun k hk ↦ ⟨k.rev, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev] at hk ⊢
        omega, Fin.rev_rev k⟩)
      (fun _ _ ↦ rfl)
  have hs1 :
      (∑ i : Fin s, M.weights2 i *
        ((∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) +
          (∑ k ∈ Finset.univ.filter (i < ·), M.weights2 k) +
          (1 / 2) * M.weights2 i - 1) ^ 2) =
      ∑ i : Fin s, M.weights2 i.rev *
        ((∑ k ∈ Finset.univ.filter (· ≤ i.rev), M.weights1 k) +
          (∑ k ∈ Finset.univ.filter (i.rev < ·), M.weights2 k) +
          (1 / 2) * M.weights2 i.rev - 1) ^ 2 :=
    (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
  have hs2 : (∑ i : Fin s, M.weights2 i ^ 3) = ∑ i : Fin s, M.weights2 i.rev ^ 3 :=
    (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
  calc
    (∑ i : Fin s, M.weights2 i *
        ((∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) +
          (∑ k ∈ Finset.univ.filter (i < ·), M.weights2 k) +
          (1 / 2) * M.weights2 i - 1) ^ 2) +
      (1 / 12) * (∑ i : Fin s, M.weights2 i ^ 3)
        = (∑ i : Fin s, M.weights2 i.rev *
            ((∑ k ∈ Finset.univ.filter (· ≤ i.rev), M.weights1 k) +
              (∑ k ∈ Finset.univ.filter (i.rev < ·), M.weights2 k) +
              (1 / 2) * M.weights2 i.rev - 1) ^ 2) +
          (1 / 12) * (∑ i : Fin s, M.weights2 i.rev ^ 3) := by rw [hs1, hs2]
    _ = (∑ i : Fin s, M.adjoint.weights1 i *
          ((∑ k ∈ Finset.univ.filter (i ≤ ·), M.adjoint.weights2 k) +
            (∑ k ∈ Finset.univ.filter (· < i), M.adjoint.weights1 k) +
            (1 / 2) * M.adjoint.weights1 i - 1) ^ 2) +
        (1 / 12) * (∑ i : Fin s, M.adjoint.weights1 i ^ 3) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TwoSplitMethod.adjoint_weights1, h1, h2]
    _ = 0 := hadj

/-- **Goldman–Kaper Backward-Step Necessity (Operator 1)**: every real third-order two-split
method has at least one strictly negative weight `α_k^{[1]} < 0`. -/
theorem exists_weights1_neg_of_isOrderThree {s : ℕ} {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    ∃ k : Fin s, M.weights1 k < 0 := by
  by_contra hno
  push Not at hno
  have hid := goldmanKaper_cubic_identity_left h
  have hsum_nn : 0 ≤ ∑ i : Fin s, M.weights1 i *
      ((∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) +
        (∑ k ∈ Finset.univ.filter (· < i), M.weights1 k) +
        (1 / 2) * M.weights1 i - 1) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hno i) (sq_nonneg _)
  have hcube_nn : ∀ i : Fin s, 0 ≤ M.weights1 i ^ 3 := fun i ↦ pow_nonneg (hno i) 3
  have hcube_sum_nn : 0 ≤ ∑ i : Fin s, M.weights1 i ^ 3 :=
    Finset.sum_nonneg fun i _ ↦ hcube_nn i
  have hcube_zero : (∑ i : Fin s, M.weights1 i ^ 3) = 0 := by linarith
  have hall_zero : ∀ i : Fin s, M.weights1 i = 0 := fun i ↦ by
    have hle : M.weights1 i ^ 3 ≤ ∑ j : Fin s, M.weights1 j ^ 3 :=
      Finset.single_le_sum (fun j _ ↦ hcube_nn j) (Finset.mem_univ i)
    have hpow0 : M.weights1 i ^ 3 = 0 := le_antisymm (hcube_zero ▸ hle) (hcube_nn i)
    by_contra hne
    exact absurd hpow0 (pow_ne_zero 3 hne)
  have h1 := h.isOrderOne.1
  rw [Finset.sum_eq_zero fun i _ ↦ hall_zero i] at h1
  norm_num at h1

/-- **Goldman–Kaper Backward-Step Necessity (Operator 2)**: every real third-order two-split
method has at least one strictly negative weight `α_k^{[2]} < 0`. -/
theorem exists_weights2_neg_of_isOrderThree {s : ℕ} {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    ∃ k : Fin s, M.weights2 k < 0 := by
  obtain ⟨k, hk⟩ := exists_weights1_neg_of_isOrderThree h.adjoint
  exact ⟨k.rev, by simpa using hk⟩

end GoldmanKaper

/-! ### Ruth's Method, One-Parameter Three-Stage Families, and Tabulated Methods -/

section RuthAndFamilies

/-- Ruth's 3-stage method satisfies the third-order conditions. -/
theorem ruthTwoSplit_isOrderThree : ruthTwoSplit.IsOrderThree := by
  rw [TwoSplitMethod.isOrderThree_iff, TwoSplitMethod.isOrderTwo_iff, TwoSplitMethod.isOrderOne_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · rw [Fin.sum_univ_three]
    have h0 : (Finset.univ.filter (· ≤ (0 : Fin 3))) = {0} := by ext k; fin_cases k <;> simp
    have h1 : (Finset.univ.filter (· ≤ (1 : Fin 3))) = {0, 1} := by ext k; fin_cases k <;> simp
    have h2 : (Finset.univ.filter (· ≤ (2 : Fin 3))) = Finset.univ := by ext k; fin_cases k <;> simp
    rw [h0, h1, h2, Finset.sum_singleton, Finset.sum_pair (by decide), Fin.sum_univ_three]
    norm_num
  · rw [Fin.sum_univ_three]
    have h0 : (Finset.univ.filter ((0 : Fin 3) < ·)) = {1, 2} := by ext k; fin_cases k <;> simp
    have h1 : (Finset.univ.filter ((1 : Fin 3) < ·)) = {2} := by ext k; fin_cases k <;> simp
    have h2 : (Finset.univ.filter ((2 : Fin 3) < ·)) = ∅ := by ext k; fin_cases k <;> simp
    rw [h0, h1, h2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
    norm_num
  · rw [Fin.sum_univ_three]
    have h0 : (Finset.univ.filter ((0 : Fin 3) ≤ ·)) = Finset.univ := by ext k; fin_cases k <;> simp
    have h1 : (Finset.univ.filter ((1 : Fin 3) ≤ ·)) = {1, 2} := by ext k; fin_cases k <;> simp
    have h2 : (Finset.univ.filter ((2 : Fin 3) ≤ ·)) = {2} := by ext k; fin_cases k <;> simp
    rw [h0, h1, h2, Fin.sum_univ_three, Finset.sum_pair (by decide), Finset.sum_singleton]
    norm_num

/-- Ruth's method requires `f = 6` sub-integrations. -/
theorem ruthTwoSplit_subintegrationCount : ruthTwoSplit.subintegrationCount = 6 :=
  subintegrationCount_eq_six_of_isOrderThree ruthTwoSplit_isOrderThree

/-- First degree-4 Lyndon defect `λ_{4,1}(Ruth) = -5 / 96`. -/
theorem ruthTwoSplit_lyndonDefect41 : ruthTwoSplit.lyndonDefect41 = -5 / 96 := by
  rw [TwoSplitMethod.lyndonDefect41_def, Fin.sum_univ_three]
  have h0 : (Finset.univ.filter ((0 : Fin 3) < ·)) = {1, 2} := by ext k; fin_cases k <;> simp
  have h1 : (Finset.univ.filter ((1 : Fin 3) < ·)) = {2} := by ext k; fin_cases k <;> simp
  have h2 : (Finset.univ.filter ((2 : Fin 3) < ·)) = ∅ := by ext k; fin_cases k <;> simp
  rw [h0, h1, h2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
  norm_num

/-- Second degree-4 Lyndon defect `λ_{4,2}(Ruth) = 1 / 3`. -/
theorem ruthTwoSplit_lyndonDefect42 : ruthTwoSplit.lyndonDefect42 = 1 / 3 := by
  rw [TwoSplitMethod.lyndonDefect42_def]
  have h0 : (Finset.univ.filter ((0 : Fin 3) < ·)) = {1, 2} := by ext k; fin_cases k <;> simp
  have h1 : (Finset.univ.filter ((1 : Fin 3) < ·)) = {2} := by ext k; fin_cases k <;> simp
  have h2 : (Finset.univ.filter ((2 : Fin 3) < ·)) = ∅ := by ext k; fin_cases k <;> simp
  have hp12 : ∀ a b : Fin 3, a ≠ b → ∀ f : Fin 3 → ℝ, ∑ x ∈ ({a, b} : Finset (Fin 3)), f x =
      f a + f b := fun a b hab f ↦ Finset.sum_pair hab
  simp only [Fin.sum_univ_three, h0, h1, h2, Finset.sum_singleton, Finset.sum_empty]
  simp_rw [hp12 1 2 (by decide)]
  simp only [h1, h2, Finset.sum_singleton, Finset.sum_empty]
  norm_num

/-- Third degree-4 Lyndon defect `λ_{4,3}(Ruth) = -1 / 9`. -/
theorem ruthTwoSplit_lyndonDefect43 : ruthTwoSplit.lyndonDefect43 = -1 / 9 := by
  rw [TwoSplitMethod.lyndonDefect43_def, Fin.sum_univ_three]
  have h0 : (Finset.univ.filter (· < (0 : Fin 3))) = ∅ := by ext k; fin_cases k <;> simp
  have h1 : (Finset.univ.filter (· < (1 : Fin 3))) = {0} := by ext k; fin_cases k <;> simp
  have h2 : (Finset.univ.filter (· < (2 : Fin 3))) = {0, 1} := by ext k; fin_cases k <;> simp
  rw [h0, h1, h2, Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide)]
  norm_num

/-- Exact local error measure `LEM_3(Ruth) = √10465 / 288`. -/
theorem ruthTwoSplit_lem3 : ruthTwoSplit.lem3 = Real.sqrt 10465 / 288 := by
  rw [TwoSplitMethod.lem3_def, ruthTwoSplit_lyndonDefect41, ruthTwoSplit_lyndonDefect42,
    ruthTwoSplit_lyndonDefect43]
  have hnum : (-5 / 96 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2 + (-1 / 9 : ℝ) ^ 2 = 10465 / 288 ^ 2 := by
    norm_num
  rw [hnum, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Ruth's third-order method does not satisfy the fourth-order conditions (`LEM_3(Ruth) ≠ 0`). -/
theorem not_ruthTwoSplit_isOrderFour : ¬ ruthTwoSplit.IsOrderFour := by
  rw [ruthTwoSplit.isOrderFour_iff_lem3_eq_zero ruthTwoSplit_isOrderThree, ruthTwoSplit_lem3]
  positivity

/-- Table 2 numerical verification: `|LEM_3(Ruth) - 0.36| < 0.005`. -/
theorem ruthTwoSplit_lem3_approx : |ruthTwoSplit.lem3 - 36 / 100| < 5 / 1000 := by
  rw [ruthTwoSplit_lem3, abs_lt]
  have hlo : (10229 / 100 : ℝ) < Real.sqrt 10465 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 10465 < 10230 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Ruth's method is the unique 3-stage real third-order two-split method with `α_3^{[2]} = 1`. -/
theorem ruthTwoSplit_unique_of_weights2_last_eq_one {M : TwoSplitMethod 3}
    (h3 : M.IsOrderThree) (hlast : M.weights2 2 = 1) : M = ruthTwoSplit := by
  have h1a := h3.isOrderOne.1
  have h1b := h3.isOrderOne.2
  have h2 := h3.isOrderTwo.2
  have h3a := h3.2.1
  have h3b := h3.2.2
  rw [Fin.sum_univ_three] at h1a h1b
  rw [Fin.sum_univ_three] at h2 h3a h3b
  have hf0 : (Finset.univ.filter (· ≤ (0 : Fin 3))) = {0} := by ext k; fin_cases k <;> simp
  have hf1 : (Finset.univ.filter (· ≤ (1 : Fin 3))) = {0, 1} := by ext k; fin_cases k <;> simp
  have hf2 : (Finset.univ.filter (· ≤ (2 : Fin 3))) = Finset.univ := by ext k; fin_cases k <;> simp
  rw [hf0, hf1, hf2, Finset.sum_singleton, Finset.sum_pair (by decide), Fin.sum_univ_three] at h2
  have hg0 : (Finset.univ.filter ((0 : Fin 3) < ·)) = {1, 2} := by ext k; fin_cases k <;> simp
  have hg1 : (Finset.univ.filter ((1 : Fin 3) < ·)) = {2} := by ext k; fin_cases k <;> simp
  have hg2 : (Finset.univ.filter ((2 : Fin 3) < ·)) = ∅ := by ext k; fin_cases k <;> simp
  rw [hg0, hg1, hg2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty] at h3a
  have hk0 : (Finset.univ.filter ((0 : Fin 3) ≤ ·)) = Finset.univ := by ext k; fin_cases k <;> simp
  have hk1 : (Finset.univ.filter ((1 : Fin 3) ≤ ·)) = {1, 2} := by ext k; fin_cases k <;> simp
  have hk2 : (Finset.univ.filter ((2 : Fin 3) ≤ ·)) = {2} := by ext k; fin_cases k <;> simp
  rw [hk0, hk1, hk2, Fin.sum_univ_three, Finset.sum_pair (by decide), Finset.sum_singleton] at h3b
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h3a
  rw [hlast] at h1b h2 h3b
  have hw21 : M.weights2 1 = -M.weights2 0 := by linarith
  have hw20_ne : M.weights2 0 ≠ 0 := by
    intro h0
    have h0' : M.weights2 1 = 0 := by linarith
    rw [h0, h0'] at h3a
    norm_num at h3a
  have hprod : M.weights2 0 * M.weights1 1 = 1 / 2 := by
    rw [hw21] at h2
    calc
      M.weights2 0 * M.weights1 1
          = -(M.weights2 0 * M.weights1 0 + -M.weights2 0 * (M.weights1 0 + M.weights1 1) +
              1 * (M.weights1 0 + M.weights1 1 + M.weights1 2) - 1 / 2) +
              (M.weights1 0 + M.weights1 1 + M.weights1 2 - 1) + 1 / 2 := by ring
      _ = 1 / 2 := by rw [h2, h1a]; ring
  have hsum2 : M.weights1 1 + 2 * M.weights1 2 = 2 / 3 := by
    rw [hw21] at h3a
    have hmul : (1 / 2 : ℝ) * (M.weights1 1 + 2 * M.weights1 2) = 1 / 3 := by
      calc
        (1 / 2 : ℝ) * (M.weights1 1 + 2 * M.weights1 2)
            = (M.weights2 0 * M.weights1 1) * (M.weights1 1 + 2 * M.weights1 2) := by rw [hprod]
        _ = M.weights2 0 * (M.weights1 1 + M.weights1 2) ^ 2 +
              -M.weights2 0 * M.weights1 2 ^ 2 := by ring
        _ = 1 / 3 := h3a
    linarith
  have hw20 : M.weights2 0 = 2 / 3 := by
    rw [hw21] at h3b
    have hrel : (M.weights2 0 - 2) * (M.weights2 0 * M.weights1 1) = -2 / 3 := by
      calc
        (M.weights2 0 - 2) * (M.weights2 0 * M.weights1 1)
            = (M.weights1 0 * (M.weights2 0 + -M.weights2 0 + 1) ^ 2 +
                M.weights1 1 * (-M.weights2 0 + 1) ^ 2 + M.weights1 2 * 1 ^ 2 - 1 / 3) -
              (M.weights1 0 + M.weights1 1 + M.weights1 2 - 1) - 2 / 3 := by ring
        _ = -2 / 3 := by rw [h3b, h1a]; ring
    rw [hprod] at hrel
    linarith
  have hw11 : M.weights1 1 = 3 / 4 := by
    rw [hw20] at hprod
    linarith
  have hw12 : M.weights1 2 = -1 / 24 := by linarith
  have hw10 : M.weights1 0 = 7 / 24 := by linarith
  ext k
  · fin_cases k <;> simp [hw10, hw11, hw12]
  · fin_cases k
    · simp [hw20]
    · simp [hw21, hw20]; norm_num
    · simp [hlast]

/-- Discriminant polynomial `144 θ^4 + 72 θ^3 - 99 θ^2 + 30 θ - 3` governing real solutions of the
two one-parameter families of 3-stage third-order two-split methods. -/
def threeStageDiscriminant (θ : ℝ) : ℝ :=
  144 * θ ^ 4 + 72 * θ ^ 3 - 99 * θ ^ 2 + 30 * θ - 3

/-- Exact algebraic factorization `3 (4 θ - 1) (12 θ^3 + 9 θ^2 - 6 θ + 1)` of
`threeStageDiscriminant`. -/
theorem threeStageDiscriminant_factor (θ : ℝ) :
    threeStageDiscriminant θ = 3 * (4 * θ - 1) * (12 * θ ^ 3 + 9 * θ ^ 2 - 6 * θ + 1) := by
  rw [threeStageDiscriminant]
  ring

/-- The two one-parameter families (`sign = 1` and `sign = -1`) of 3-stage third-order two-split
methods parametrized by `θ = α_3^{[2]}`. -/
noncomputable def threeStageOrderThreeBranch (sign θ : ℝ) : TwoSplitMethod 3 :=
  let a22 : ℝ := (1 - θ) / 2 + sign * Real.sqrt (threeStageDiscriminant θ) / (24 * θ - 6)
  let a12 : ℝ := 1 - a22 - θ
  let a31 : ℝ := -(3 * a22 + 3 * θ - 1) / (6 * a22 * (θ - 1))
  let a21 : ℝ := (2 * a31 * θ - 2 * a31 + 1) / (2 * a12)
  let a11 : ℝ := 1 - a21 - a31
  { weights1 := fun k ↦ match k.1 with | 0 => a11 | 1 => a21 | _ => a31
    weights2 := fun k ↦ match k.1 with | 0 => a12 | 1 => a22 | _ => θ }

/-- Every real parameter `θ ∉ {1/4, 1/3, 1}` with `0 ≤ threeStageDiscriminant θ` and
`sign ∈ {-1, 1}` yields a genuine 3-stage third-order two-split method with `6` sub-integrations. -/
theorem threeStageOrderThreeBranch_isOrderThree {sign θ : ℝ}
    (hsign : sign = 1 ∨ sign = -1) (h14 : θ ≠ 1 / 4) (h13 : θ ≠ 1 / 3) (h1 : θ ≠ 1)
    (hdisc : 0 ≤ threeStageDiscriminant θ) :
    (threeStageOrderThreeBranch sign θ).IsOrderThree ∧
      (threeStageOrderThreeBranch sign θ).subintegrationCount = 6 := by
  have hden1 : 24 * θ - 6 ≠ 0 := by
    intro h0; apply h14; linarith
  have hθ1 : θ - 1 ≠ 0 := sub_ne_zero.mpr h1
  set D : ℝ := Real.sqrt (threeStageDiscriminant θ)
  have hD_sq : D ^ 2 = threeStageDiscriminant θ := Real.sq_sqrt hdisc
  have hsign_sq : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
  set a22 : ℝ := (1 - θ) / 2 + sign * D / (24 * θ - 6)
  set a12 : ℝ := 1 - a22 - θ
  have ha22_quad : (12 * θ - 3) * a22 ^ 2 + (12 * θ ^ 2 - 15 * θ + 3) * a22 -
      (3 * θ - 1) ^ 2 = 0 := by
    have h12 : 12 * θ - 3 ≠ 0 := by intro h0; apply h14; linarith
    have hrep : (24 * θ - 6) * a22 = (1 - θ) * (12 * θ - 3) + sign * D := by
      dsimp only [a22]
      field_simp [hden1]
      ring
    have hsq : ((24 * θ - 6) * a22 - (1 - θ) * (12 * θ - 3)) ^ 2 =
        threeStageDiscriminant θ := by
      rw [hrep]
      ring_nf
      rw [hsign_sq, hD_sq, threeStageDiscriminant]
      ring
    have hid : 4 * (12 * θ - 3) * ((12 * θ - 3) * a22 ^ 2 + (12 * θ ^ 2 - 15 * θ + 3) * a22 -
        (3 * θ - 1) ^ 2) =
        ((24 * θ - 6) * a22 - (1 - θ) * (12 * θ - 3)) ^ 2 -
          (144 * θ ^ 4 + 72 * θ ^ 3 - 99 * θ ^ 2 + 30 * θ - 3) := by ring
    rw [threeStageDiscriminant] at hsq
    have hmul0 : 4 * (12 * θ - 3) * ((12 * θ - 3) * a22 ^ 2 + (12 * θ ^ 2 - 15 * θ + 3) * a22 -
        (3 * θ - 1) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with h0 | hq
    · exfalso; apply h12; linarith
    · exact hq
  have ha22_ne : a22 ≠ 0 := by
    intro h0
    rw [h0] at ha22_quad
    have hsq0 : (3 * θ - 1) ^ 2 = 0 := by linarith
    have hlin0 : 3 * θ - 1 = 0 := sq_eq_zero_iff.mp hsq0
    apply h13
    linarith
  have ha12_ne : a12 ≠ 0 := by
    intro h0
    have ha22_eq : a22 = 1 - θ := by dsimp only [a12] at h0; linarith
    rw [ha22_eq] at ha22_quad
    have hsq0 : (3 * θ - 1) ^ 2 = 0 := by linarith
    have hlin0 : 3 * θ - 1 = 0 := sq_eq_zero_iff.mp hsq0
    apply h13
    linarith
  set a31 : ℝ := -(3 * a22 + 3 * θ - 1) / (6 * a22 * (θ - 1))
  set a21 : ℝ := (2 * a31 * θ - 2 * a31 + 1) / (2 * a12)
  set a11 : ℝ := 1 - a21 - a31
  have hord3 : (threeStageOrderThreeBranch sign θ).IsOrderThree := by
    rw [TwoSplitMethod.isOrderThree_iff, TwoSplitMethod.isOrderTwo_iff,
      TwoSplitMethod.isOrderOne_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · simp only [threeStageOrderThreeBranch, Fin.sum_univ_three]
      change a11 + a21 + a31 = 1
      dsimp only [a11]
      ring
    · simp only [threeStageOrderThreeBranch, Fin.sum_univ_three]
      change a12 + a22 + θ = 1
      dsimp only [a12]
      ring
    · rw [Fin.sum_univ_three]
      have h0 : (Finset.univ.filter (· ≤ (0 : Fin 3))) = {0} := by ext k; fin_cases k <;> simp
      have h1 : (Finset.univ.filter (· ≤ (1 : Fin 3))) = {0, 1} := by ext k; fin_cases k <;> simp
      have h2 : (Finset.univ.filter (· ≤ (2 : Fin 3))) = Finset.univ := by
        ext k; fin_cases k <;> simp
      rw [h0, h1, h2, Finset.sum_singleton, Finset.sum_pair (by decide), Fin.sum_univ_three]
      simp only [threeStageOrderThreeBranch]
      change a12 * a11 + a22 * (a11 + a21) + θ * (a11 + a21 + a31) = 1 / 2
      dsimp only [a11, a21, a31]
      field_simp [ha12_ne, ha22_ne, hθ1]
      dsimp only [a12]
      ring
    · rw [Fin.sum_univ_three]
      have h0 : (Finset.univ.filter ((0 : Fin 3) < ·)) = {1, 2} := by ext k; fin_cases k <;> simp
      have h1 : (Finset.univ.filter ((1 : Fin 3) < ·)) = {2} := by ext k; fin_cases k <;> simp
      have h2 : (Finset.univ.filter ((2 : Fin 3) < ·)) = ∅ := by ext k; fin_cases k <;> simp
      rw [h0, h1, h2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
      simp only [threeStageOrderThreeBranch]
      change a12 * (a21 + a31) ^ 2 + a22 * a31 ^ 2 + θ * 0 ^ 2 = 1 / 3
      have hkey4 :
          a12 * (a21 + a31) ^ 2 + a22 * a31 ^ 2 + θ * 0 ^ 2 - 1 / 3 =
            (1 / (36 * a12 * a22 * (θ - 1))) *
              ((12 * θ - 3) * a22 ^ 2 + (12 * θ ^ 2 - 15 * θ + 3) * a22 - (3 * θ - 1) ^ 2) := by
        dsimp only [a21, a31]
        field_simp [ha12_ne, ha22_ne, hθ1]
        dsimp only [a12]
        ring
      rw [← sub_eq_zero, hkey4, ha22_quad, mul_zero]
    · rw [Fin.sum_univ_three]
      have h0 : (Finset.univ.filter ((0 : Fin 3) ≤ ·)) = Finset.univ := by
        ext k; fin_cases k <;> simp
      have h1 : (Finset.univ.filter ((1 : Fin 3) ≤ ·)) = {1, 2} := by ext k; fin_cases k <;> simp
      have h2 : (Finset.univ.filter ((2 : Fin 3) ≤ ·)) = {2} := by ext k; fin_cases k <;> simp
      rw [h0, h1, h2, Fin.sum_univ_three, Finset.sum_pair (by decide), Finset.sum_singleton]
      simp only [threeStageOrderThreeBranch]
      change a11 * (a12 + a22 + θ) ^ 2 + a21 * (a22 + θ) ^ 2 + a31 * θ ^ 2 = 1 / 3
      dsimp only [a11, a21, a31]
      field_simp [ha12_ne, ha22_ne, hθ1]
      dsimp only [a12]
      ring
  exact ⟨hord3, subintegrationCount_eq_six_of_isOrderThree hord3⟩

/-- `AKS3` is palindromic (`M* = M`). -/
theorem aks3PrintedTwoSplit_isPalindromic : aks3PrintedTwoSplit.IsPalindromic := by
  ext k <;> fin_cases k <;> simp

/-- `AKS3` has `6` sub-integrations. -/
theorem aks3PrintedTwoSplit_subintegrationCount : aks3PrintedTwoSplit.subintegrationCount = 6 := by
  rw [TwoSplitMethod.subintegrationCount_def]
  have h1 : (Finset.univ.filter fun k : Fin 3 ↦ aks3PrintedTwoSplit.weights1 k ≠ 0) =
      Finset.univ := by ext k; fin_cases k <;> norm_num
  have h2 : (Finset.univ.filter fun k : Fin 3 ↦ aks3PrintedTwoSplit.weights2 k ≠ 0) =
      Finset.univ := by ext k; fin_cases k <;> norm_num
  rw [h1, h2, Finset.card_fin]

/-- Table 2 numerical verification: `|LEM_3(AKS3) - 0.25| < 0.005`. -/
theorem aks3PrintedTwoSplit_lem3_approx :
    |aks3PrintedTwoSplit.lem3 - 25 / 100| < 5 / 1000 := by
  rw [TwoSplitMethod.lem3_def, TwoSplitMethod.lyndonDefect41_def,
    TwoSplitMethod.lyndonDefect42_def, TwoSplitMethod.lyndonDefect43_def, abs_lt]
  have h0 : (Finset.univ.filter ((0 : Fin 3) < ·)) = {1, 2} := by ext k; fin_cases k <;> simp
  have h1 : (Finset.univ.filter ((1 : Fin 3) < ·)) = {2} := by ext k; fin_cases k <;> simp
  have h2 : (Finset.univ.filter ((2 : Fin 3) < ·)) = ∅ := by ext k; fin_cases k <;> simp
  have g0 : (Finset.univ.filter (· < (0 : Fin 3))) = ∅ := by ext k; fin_cases k <;> simp
  have g1 : (Finset.univ.filter (· < (1 : Fin 3))) = {0} := by ext k; fin_cases k <;> simp
  have g2 : (Finset.univ.filter (· < (2 : Fin 3))) = {0, 1} := by ext k; fin_cases k <;> simp
  have hp12 : ∀ a b : Fin 3, a ≠ b → ∀ f : Fin 3 → ℝ, ∑ x ∈ ({a, b} : Finset (Fin 3)), f x =
      f a + f b := fun a b hab f ↦ Finset.sum_pair hab
  simp only [Fin.sum_univ_three, h0, h1, h2, g0, g1, g2, Finset.sum_singleton, Finset.sum_empty]
  simp_rw [hp12 1 2 (by decide), hp12 0 1 (by decide)]
  simp only [h1, h2, Finset.sum_singleton, Finset.sum_empty]
  have hlo : (245 / 1000 : ℝ) <
      Real.sqrt ((4 * (aks3PrintedTwoSplit.weights2 0 *
            (aks3PrintedTwoSplit.weights1 1 + aks3PrintedTwoSplit.weights1 2) ^ 3 +
          aks3PrintedTwoSplit.weights2 1 * aks3PrintedTwoSplit.weights1 2 ^ 3 +
          aks3PrintedTwoSplit.weights2 2 * 0 ^ 3) - 1) ^ 2 +
        (6 * ((aks3PrintedTwoSplit.weights2 0 ^ 2 *
              (aks3PrintedTwoSplit.weights1 1 + aks3PrintedTwoSplit.weights1 2) ^ 2 +
            aks3PrintedTwoSplit.weights2 1 ^ 2 * aks3PrintedTwoSplit.weights1 2 ^ 2 +
            aks3PrintedTwoSplit.weights2 2 ^ 2 * 0 ^ 2) +
          2 * (aks3PrintedTwoSplit.weights2 0 *
              (aks3PrintedTwoSplit.weights2 1 * aks3PrintedTwoSplit.weights1 2 ^ 2 +
                aks3PrintedTwoSplit.weights2 2 * 0 ^ 2) +
            aks3PrintedTwoSplit.weights2 1 * (aks3PrintedTwoSplit.weights2 2 * 0 ^ 2) +
            aks3PrintedTwoSplit.weights2 2 * 0)) - 1) ^ 2 +
        (4 * (aks3PrintedTwoSplit.weights1 0 * 0 ^ 3 +
          aks3PrintedTwoSplit.weights1 1 * aks3PrintedTwoSplit.weights2 0 ^ 3 +
          aks3PrintedTwoSplit.weights1 2 *
            (aks3PrintedTwoSplit.weights2 0 + aks3PrintedTwoSplit.weights2 1) ^ 3) - 1) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [aks3PrintedTwoSplit_weights1, aks3PrintedTwoSplit_weights2]
  have hhi :
      Real.sqrt ((4 * (aks3PrintedTwoSplit.weights2 0 *
            (aks3PrintedTwoSplit.weights1 1 + aks3PrintedTwoSplit.weights1 2) ^ 3 +
          aks3PrintedTwoSplit.weights2 1 * aks3PrintedTwoSplit.weights1 2 ^ 3 +
          aks3PrintedTwoSplit.weights2 2 * 0 ^ 3) - 1) ^ 2 +
        (6 * ((aks3PrintedTwoSplit.weights2 0 ^ 2 *
              (aks3PrintedTwoSplit.weights1 1 + aks3PrintedTwoSplit.weights1 2) ^ 2 +
            aks3PrintedTwoSplit.weights2 1 ^ 2 * aks3PrintedTwoSplit.weights1 2 ^ 2 +
            aks3PrintedTwoSplit.weights2 2 ^ 2 * 0 ^ 2) +
          2 * (aks3PrintedTwoSplit.weights2 0 *
              (aks3PrintedTwoSplit.weights2 1 * aks3PrintedTwoSplit.weights1 2 ^ 2 +
                aks3PrintedTwoSplit.weights2 2 * 0 ^ 2) +
            aks3PrintedTwoSplit.weights2 1 * (aks3PrintedTwoSplit.weights2 2 * 0 ^ 2) +
            aks3PrintedTwoSplit.weights2 2 * 0)) - 1) ^ 2 +
        (4 * (aks3PrintedTwoSplit.weights1 0 * 0 ^ 3 +
          aks3PrintedTwoSplit.weights1 1 * aks3PrintedTwoSplit.weights2 0 ^ 3 +
          aks3PrintedTwoSplit.weights1 2 *
            (aks3PrintedTwoSplit.weights2 0 + aks3PrintedTwoSplit.weights2 1) ^ 3) - 1) ^ 2) <
      255 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num [aks3PrintedTwoSplit_weights1, aks3PrintedTwoSplit_weights2]
  constructor <;> linarith

/-- `OS_2(4,3)7_{minLEM}` satisfies order-1 consistency and has `f = 7` sub-integrations. -/
theorem os437MinLEMPrintedTwoSplit_isOrderOne_and_count :
    os437MinLEMPrintedTwoSplit.IsOrderOne ∧ os437MinLEMPrintedTwoSplit.subintegrationCount = 7 := by
  refine ⟨?_, ?_⟩
  · rw [TwoSplitMethod.isOrderOne_iff, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num
  · rw [TwoSplitMethod.subintegrationCount_def]
    have h1 : (Finset.univ.filter fun k : Fin 4 ↦ os437MinLEMPrintedTwoSplit.weights1 k ≠ 0) =
        Finset.univ := by ext k; fin_cases k <;> norm_num
    have h2 : (Finset.univ.filter fun k : Fin 4 ↦ os437MinLEMPrintedTwoSplit.weights2 k ≠ 0) =
        {0, 1, 2} := by ext k; fin_cases k <;> norm_num
    rw [h1, h2, Finset.card_fin]
    decide

/-- Table 2 numerical verification: `LEM_3(OS_2(4,3)7_{minLEM}) < 10^{-7}` (matching `6.55e-8`). -/
theorem os437MinLEMPrintedTwoSplit_lem3_lt : os437MinLEMPrintedTwoSplit.lem3 < 1 / 10 ^ 7 := by
  rw [TwoSplitMethod.lem3_def, Real.sqrt_lt' (by norm_num), TwoSplitMethod.lyndonDefect41_def,
    TwoSplitMethod.lyndonDefect42_def, TwoSplitMethod.lyndonDefect43_def]
  have h0 : (Finset.univ.filter ((0 : Fin 4) < ·)) = {1, 2, 3} := by ext k; fin_cases k <;> simp
  have h1 : (Finset.univ.filter ((1 : Fin 4) < ·)) = {2, 3} := by ext k; fin_cases k <;> simp
  have h2 : (Finset.univ.filter ((2 : Fin 4) < ·)) = {3} := by ext k; fin_cases k <;> simp
  have h3 : (Finset.univ.filter ((3 : Fin 4) < ·)) = ∅ := by ext k; fin_cases k <;> simp
  have g0 : (Finset.univ.filter (· < (0 : Fin 4))) = ∅ := by ext k; fin_cases k <;> simp
  have g1 : (Finset.univ.filter (· < (1 : Fin 4))) = {0} := by ext k; fin_cases k <;> simp
  have g2 : (Finset.univ.filter (· < (2 : Fin 4))) = {0, 1} := by ext k; fin_cases k <;> simp
  have g3 : (Finset.univ.filter (· < (3 : Fin 4))) = {0, 1, 2} := by ext k; fin_cases k <;> simp
  have hp12 : ∀ a b : Fin 4, a ≠ b → ∀ f : Fin 4 → ℝ, ∑ x ∈ ({a, b} : Finset (Fin 4)), f x =
      f a + f b := fun a b hab f ↦ Finset.sum_pair hab
  have hp123 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∀ f : Fin 4 → ℝ,
      ∑ x ∈ ({a, b, c} : Finset (Fin 4)), f x = f a + f b + f c := fun a b c hab hac hbc f ↦ by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, g0, g1, g2, g3, Finset.sum_empty,
    Finset.sum_singleton]
  simp_rw [hp123 1 2 3 (by decide) (by decide) (by decide),
    hp12 2 3 (by decide),
    hp12 0 1 (by decide),
    hp123 0 1 2 (by decide) (by decide) (by decide)]
  simp only [h1, h2, h3, Finset.sum_empty, Finset.sum_singleton]
  simp_rw [hp12 2 3 (by decide)]
  norm_num [os437MinLEMPrintedTwoSplit_weights1, os437MinLEMPrintedTwoSplit_weights2]

/-- `OS_2(4,3)7_{DR x̂}` satisfies order-1 consistency and has `f = 7` sub-integrations. -/
theorem os437DRMinXPrintedTwoSplit_isOrderOne_and_count :
    os437DRMinXPrintedTwoSplit.IsOrderOne ∧ os437DRMinXPrintedTwoSplit.subintegrationCount = 7 := by
  refine ⟨?_, ?_⟩
  · rw [TwoSplitMethod.isOrderOne_iff, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num
  · rw [TwoSplitMethod.subintegrationCount_def]
    have h1 : (Finset.univ.filter fun k : Fin 4 ↦ os437DRMinXPrintedTwoSplit.weights1 k ≠ 0) =
        {1, 2, 3} := by ext k; fin_cases k <;> norm_num
    have h2 : (Finset.univ.filter fun k : Fin 4 ↦ os437DRMinXPrintedTwoSplit.weights2 k ≠ 0) =
        Finset.univ := by ext k; fin_cases k <;> norm_num
    rw [h1, h2, Finset.card_fin]
    decide

end RuthAndFamilies

end Papers.arxiv_2501_02310
