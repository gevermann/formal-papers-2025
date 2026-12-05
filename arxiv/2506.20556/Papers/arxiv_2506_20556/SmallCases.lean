module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Heering,
"On the Erdős-Ko-Rado problem of flags with type {1, n-3} of finite sets",
arXiv:2506.20556 (v1), https://arxiv.org/abs/2506.20556v1.
Original paper copyright (c) 2025 Philipp Heering, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2506_20556.CycleBound
public import Papers.arxiv_2506_20556.Examples
public import Papers.arxiv_2506_20556.Induction

/-!
# Exact Independence Numbers for Small `n` (`Table 2`, `n = 5, ..., 10`)

Purely mathematical proofs of the remaining Table 2 values `α(Γ(9, 1, 6)) = 168` (answering
Problem 2 of Metsch, 2022) and `α(Γ(10, 1, 7)) = 252`, together with the sharp boundary
observations from Section 4 of Philipp Heering (arXiv:2506.20556v1):

1. **Exchange construction**: for any independent set `ℱ` of `twoFlagGraph (Fin n) 1 (n - 3)`
   (`5 ≤ n`), replacing `ℱ₂ = {f ∈ ℱ | 0 ∉ f.upper}` by
   `ℱ₁ = {f | f.lower = {0} ∧ f ∉ ℱ}` produces an independent set
   `ℱ' = (ℱ \ ℱ₂) ∪ ℱ₁` every member of which contains `0` in its upper set.
2. **Table 2 base cases `n = 9` and `n = 10`**: combining
   `#ℱ' ≤ (n - 1).choose 3 + α(Γ(n - 1, 1, n - 4))` with `#ℱ₂ ≤ #ℱ₁ + 7` at `n = 9`
   (`161 + 7 = 168`) and `#ℱ₂ ≤ #ℱ₁` at `n = 10` (`84 + 168 = 252`), matched against the lower
   bounds from `TwoFlag.metschExample n 1 (n - 3) (n - 9)`.
3. **Boundary remarks**: `α(Γ(n, 1, n - 3)) = #(TwoFlag.metschExample n 1 (n - 3) 0)` for
   `6 ≤ n ≤ 10`, and `α(Γ(n, 1, n - 3)) ≠ n.choose 4 + 42` for `5 ≤ n < 9`.

## Main declarations

- **Table 2 values at `n = 9, 10`**: `indepNum_twoFlagGraph_nine_one_six`,
  `indepNum_twoFlagGraph_fin_nine_one_six`, `indepNum_twoFlagGraph_ten_one_seven`,
  `indepNum_twoFlagGraph_fin_ten_one_seven`.
- **Section 4 remarks**: `indepNum_twoFlagGraph_eq_card_metschExample_zero_of_six_le_ten`,
  `indepNum_twoFlagGraph_one_sub_three_ne_of_lt_nine`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 4, Table 2 (`\label{independence number}`, lines 429–450):
  `indepNum_twoFlagGraph_nine_one_six` and `indepNum_twoFlagGraph_ten_one_seven` (complementing
  `n = 5, 6, 7, 8` proved in `CycleBound.lean`).
- Section 4, lines 455 and 458: `indepNum_twoFlagGraph_eq_card_metschExample_zero_of_six_le_ten`
  and `indepNum_twoFlagGraph_one_sub_three_ne_of_lt_nine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

/-! ### 1. Exchange Upper Bound and Table 2 Values (`n = 9, 10`) -/

section NineAndTen

private lemma maximal_of_isNIndepSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {ℱ : Finset V} (hℱ : G.IsNIndepSet G.indepNum ℱ) :
    Maximal G.IsIndepSet (ℱ : Set V) := by
  classical
  refine ⟨hℱ.isIndepSet, fun S hS hsub ↦ ?_⟩
  by_contra hnot
  obtain ⟨y, hyS, hyℱ⟩ := Set.not_subset.mp hnot
  have hy_not : y ∉ ℱ := by simpa using hyℱ
  have hind' : G.IsIndepSet ((insert y ℱ : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact hS hyS (hsub hb) hab hadj
    · exact hS (hsub ha) hyS hab hadj
    · exact hℱ.isIndepSet ha hb hab hadj
  have hcard := hind'.card_le_indepNum
  rw [Finset.card_insert_of_notMem hy_not, hℱ.card_eq] at hcard
  omega

private lemma card_le_choose_add_indepNum_add_gap {n : ℕ} [NeZero n] (h7 : 7 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    {gap : ℕ}
    (hgap : #(ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper) ≤
      #(Finset.univ.filter fun f : TwoFlag (Fin n) 1 (n - 3) ↦
        f.lower = {(0 : Fin n)} ∧ f ∉ ℱ) + gap) :
    #ℱ ≤ (n - 1).choose 3 + (twoFlagGraph (Fin (n - 1)) 1 (n - 4)).indepNum + gap := by
  let ℱ₂ := ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper
  let ℱ₁ := Finset.univ.filter fun f : TwoFlag (Fin n) 1 (n - 3) ↦
    f.lower = {(0 : Fin n)} ∧ f ∉ ℱ
  let ℱ' := (ℱ \ ℱ₂) ∪ ℱ₁
  have hdisj : Disjoint (ℱ \ ℱ₂) ℱ₁ := Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦
    (Finset.mem_filter.mp hf₂).2.2 (Finset.mem_sdiff.mp hf₁).1
  have hind' : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ' : Set (TwoFlag (Fin n) 1 (n - 3))) := by
    intro g₁ hg₁ g₂ hg₂ hne12 hadj
    obtain ⟨_, hdisj_l1, hdisj_l2⟩ :=
      (twoFlagGraph_adj_iff_of_standing
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) g₁ g₂).mp hadj
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hg₁) with h1 | h1 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hg₂) with h2 | h2
    · exact hind (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1 hne12 hadj
    · have h0_g1 : (0 : Fin n) ∈ g₁.upper := by
        have h1' := Finset.mem_sdiff.mp h1
        by_contra h0
        exact h1'.2 (Finset.mem_filter.mpr ⟨h1'.1, h0⟩)
      have h0_g2 : (0 : Fin n) ∈ g₂.lower := by
        rw [(Finset.mem_filter.mp h2).2.1]; exact Finset.mem_singleton_self 0
      exact Finset.disjoint_left.mp hdisj_l2 h0_g2 h0_g1
    · have h0_g1 : (0 : Fin n) ∈ g₁.lower := by
        rw [(Finset.mem_filter.mp h1).2.1]; exact Finset.mem_singleton_self 0
      have h0_g2 : (0 : Fin n) ∈ g₂.upper := by
        have h2' := Finset.mem_sdiff.mp h2
        by_contra h0
        exact h2'.2 (Finset.mem_filter.mpr ⟨h2'.1, h0⟩)
      exact Finset.disjoint_left.mp hdisj_l1 h0_g1 h0_g2
    · have hopp_ll : AreOppositeSets (Fin n) g₁.lower g₂.lower :=
        ((twoFlagGraph_adj g₁ g₂).mp hadj).2.1
      rw [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1] at hopp_ll
      rcases hopp_ll with hdisj_ll | huniv
      · exact Finset.disjoint_left.mp hdisj_ll
          (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)
      · have hmem : (⟨1, by omega⟩ : Fin n) ∈
            (({(0 : Fin n)} : Finset (Fin n)) : Set (Fin n)) ∪
              ({(0 : Fin n)} : Finset (Fin n)) :=
          huniv ▸ Set.mem_univ _
        simp at hmem
  have h0_all : ∀ f ∈ ℱ', (0 : Fin n) ∈ f.upper := by
    intro f hf
    rcases Finset.mem_union.mp hf with h1 | h2
    · have h1' := Finset.mem_sdiff.mp h1
      by_contra h0
      exact h1'.2 (Finset.mem_filter.mpr ⟨h1'.1, h0⟩)
    · exact f.lower_subset_upper
        (by rw [(Finset.mem_filter.mp h2).2.1]; exact Finset.mem_singleton_self 0)
  have hℱ'_ub := TwoFlag.card_le_choose_add_indepNum_add_sdiff h7 hind' h0_all
  have hℱ'_card : #ℱ' = #ℱ - #ℱ₂ + #ℱ₁ := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have hℱ₂_le : #ℱ₂ ≤ #ℱ := Finset.card_filter_le _ _
  dsimp [ℱ₂, ℱ₁] at hgap hℱ₂_le hℱ'_card
  omega

/-- **Table 2 (`n = 9`)**: the opposition graph `twoFlagGraph (Fin 9) 1 6` has independence
number `168`. -/
theorem indepNum_twoFlagGraph_fin_nine_one_six : (twoFlagGraph (Fin 9) 1 6).indepNum = 168 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, hls⟩ := TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum 9 1 6
    have hmax := maximal_of_isNIndepSet hℱ
    by_cases hfull : TwoFlag.lowerWeight ℱ {(0 : Fin 9)} = (9 - 1).choose 3
    · have h0_all : ∀ f ∈ ℱ, (0 : Fin 9) ∈ f.upper := by
        have hall := (TwoFlag.lowerWeight_eq_choose_three_iff_forall_subset
          (by rw [Fintype.card_fin]; omega : 7 ≤ Fintype.card (Fin 9))
          hmax (Finset.card_singleton (0 : Fin 9))).mp hfull
        intro f hf
        exact hall f hf (Finset.mem_singleton_self 0)
      have hub := TwoFlag.card_le_choose_add_indepNum_add_sdiff
        (by omega : 7 ≤ 9) hℱ.isIndepSet h0_all
      rw [indepNum_twoFlagGraph_fin_eight_one_five] at hub
      have hc8 : (9 - 1).choose 3 = 56 := by decide
      rw [← hℱ.card_eq]
      omega
    · have hw_le := TwoFlag.lowerWeight_le_choose
        (by omega : 1 ≤ 9 - 3) ℱ ({(0 : Fin 9)} : Finset (Fin 9))
      rw [Fintype.card_fin] at hw_le
      have hsymm : (9 - 1).choose (9 - 3 - 1) = (9 - 1).choose 3 := by decide
      rw [hsymm] at hw_le
      have hlt : TwoFlag.lowerWeight ℱ {(0 : Fin 9)} < (9 - 1).choose 3 :=
        lt_of_le_of_ne hw_le hfull
      have hgap := TwoFlag.card_filter_zero_notMem_le_card_notMem_add_seven_of_nine hmax hls hlt
      have hub := card_le_choose_add_indepNum_add_gap (by omega : 7 ≤ 9) hℱ.isIndepSet hgap
      rw [indepNum_twoFlagGraph_fin_eight_one_five] at hub
      have hc8 : (9 - 1).choose 3 = 56 := by decide
      rw [← hℱ.card_eq]
      omega
  · have hlo := TwoFlag.le_indepNum_twoFlagGraph_one_sub_three (by omega : 9 ≤ 9)
    have hc9 : (9 : ℕ).choose 4 + 42 = 168 := by decide
    simpa [hc9] using hlo

/-- **Table 2 (`n = 9`)**: on any 9-element ground type `V`, the opposition graph
`twoFlagGraph V 1 6` has independence number `168`. -/
theorem indepNum_twoFlagGraph_nine_one_six {V : Type*} [Fintype V] (hV : Fintype.card V = 9) :
    (twoFlagGraph V 1 6).indepNum = 168 := by
  rw [indepNum_eq_of_iso (twoFlagGraphIso (Fintype.equivFinOfCardEq hV) 1 6)]
  exact indepNum_twoFlagGraph_fin_nine_one_six

/-- **Table 2 (`n = 10`)**: the opposition graph `twoFlagGraph (Fin 10) 1 7` has independence
number `252`. -/
theorem indepNum_twoFlagGraph_fin_ten_one_seven : (twoFlagGraph (Fin 10) 1 7).indepNum = 252 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, hls⟩ := TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum 10 1 7
    have hmax := maximal_of_isNIndepSet hℱ
    by_cases hfull : TwoFlag.lowerWeight ℱ {(0 : Fin 10)} = (10 - 1).choose 3
    · have h0_all : ∀ f ∈ ℱ, (0 : Fin 10) ∈ f.upper := by
        have hall := (TwoFlag.lowerWeight_eq_choose_three_iff_forall_subset
          (by rw [Fintype.card_fin]; omega : 7 ≤ Fintype.card (Fin 10))
          hmax (Finset.card_singleton (0 : Fin 10))).mp hfull
        intro f hf
        exact hall f hf (Finset.mem_singleton_self 0)
      have hub := TwoFlag.card_le_choose_add_indepNum_add_sdiff
        (by omega : 7 ≤ 10) hℱ.isIndepSet h0_all
      rw [indepNum_twoFlagGraph_fin_nine_one_six] at hub
      have hc9 : (10 - 1).choose 3 = 84 := by decide
      rw [← hℱ.card_eq]
      omega
    · have hw_le := TwoFlag.lowerWeight_le_choose
        (by omega : 1 ≤ 10 - 3) ℱ ({(0 : Fin 10)} : Finset (Fin 10))
      rw [Fintype.card_fin] at hw_le
      have hsymm : (10 - 1).choose (10 - 3 - 1) = (10 - 1).choose 3 := by decide
      rw [hsymm] at hw_le
      have hlt : TwoFlag.lowerWeight ℱ {(0 : Fin 10)} < (10 - 1).choose 3 :=
        lt_of_le_of_ne hw_le hfull
      have hgap := TwoFlag.card_filter_zero_notMem_le_card_notMem_of_ten hmax hls hlt
      have hgap' : #(ℱ.filter fun f ↦ (0 : Fin 10) ∉ f.upper) ≤
          #(Finset.univ.filter fun f : TwoFlag (Fin 10) 1 7 ↦
            f.lower = {(0 : Fin 10)} ∧ f ∉ ℱ) + 0 := by simpa using hgap
      have hub := card_le_choose_add_indepNum_add_gap (by omega : 7 ≤ 10) hℱ.isIndepSet hgap'
      rw [indepNum_twoFlagGraph_fin_nine_one_six] at hub
      have hc9 : (10 - 1).choose 3 = 84 := by decide
      rw [← hℱ.card_eq]
      omega
  · have hlo := TwoFlag.le_indepNum_twoFlagGraph_one_sub_three (by omega : 9 ≤ 10)
    have hc10 : (10 : ℕ).choose 4 + 42 = 252 := by decide
    simpa [hc10] using hlo

/-- **Table 2 (`n = 10`)**: on any 10-element ground type `V`, the opposition graph
`twoFlagGraph V 1 7` has independence number `252`. -/
theorem indepNum_twoFlagGraph_ten_one_seven {V : Type*} [Fintype V] (hV : Fintype.card V = 10) :
    (twoFlagGraph V 1 7).indepNum = 252 := by
  rw [indepNum_eq_of_iso (twoFlagGraphIso (Fintype.equivFinOfCardEq hV) 1 7)]
  exact indepNum_twoFlagGraph_fin_ten_one_seven

end NineAndTen

/-! ### 2. Boundary Remarks for `5 ≤ n ≤ 10` (`Section 4`) -/

section BoundaryRemarks

/-- **Section 4 remark (line 455)**: for `6 ≤ n ≤ 10`, the independence number of
`twoFlagGraph (Fin n) 1 (n - 3)` equals `#(TwoFlag.metschExample n 1 (n - 3) 0)`. -/
theorem indepNum_twoFlagGraph_eq_card_metschExample_zero_of_six_le_ten {n : ℕ}
    (h6 : 6 ≤ n) (h10 : n ≤ 10) :
    (twoFlagGraph (Fin n) 1 (n - 3)).indepNum = #(TwoFlag.metschExample n 1 (n - 3) 0) := by
  rw [TwoFlag.card_metschExample_one_sub_three_zero (by omega)]
  rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10) with rfl | rfl | rfl | rfl | rfl
  · rw [indepNum_twoFlagGraph_fin_six_one_three]; decide
  · rw [indepNum_twoFlagGraph_fin_seven_one_four]; decide
  · rw [indepNum_twoFlagGraph_fin_eight_one_five]; decide
  · rw [indepNum_twoFlagGraph_fin_nine_one_six]; decide
  · rw [indepNum_twoFlagGraph_fin_ten_one_seven]; decide

/-- **Section 4 remark (line 458)**: for `5 ≤ n < 9`, the independence number of
`twoFlagGraph (Fin n) 1 (n - 3)` is strictly different from `n.choose 4 + 42`. -/
theorem indepNum_twoFlagGraph_one_sub_three_ne_of_lt_nine {n : ℕ} (h5 : 5 ≤ n) (h9 : n < 9) :
    (twoFlagGraph (Fin n) 1 (n - 3)).indepNum ≠ n.choose 4 + 42 := by
  rcases (by omega : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with rfl | rfl | rfl | rfl
  · rw [indepNum_twoFlagGraph_fin_five_one_two]; decide
  · rw [indepNum_twoFlagGraph_fin_six_one_three]; decide
  · rw [indepNum_twoFlagGraph_fin_seven_one_four]; decide
  · rw [indepNum_twoFlagGraph_fin_eight_one_five]; decide

end BoundaryRemarks

end Papers.arxiv_2506_20556
