module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.EigenvaluesDvd

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Interval Infrastructure for Non-Divisible `b_{l,j}`

This module provides the combinatorial partition and block-interval inclusion–exclusion machinery
supporting Appendix A (`\label{ap:coefficients}`, `main.tex:713-733`) of Jan Petr and Pavel Turek,
*The wreath matrix* (`arXiv:2501.07269`), for `¬ k ∣ n`.

## Main declarations

* `mul_bCoeff_eq_sum_pairs`: permutation-fiber identity expressing `(2 * g!^m) * b_{l,j}` as a
  weighted sum over subsets `C₁ ⊆ B₀` of size `j` and `C₃ ⊆ univ \ B₀` of size `l - j`.
* `blkUnion`: union of consecutive `g`-blocks `blk a ∪ ... ∪ blk b`.
* `card_powersetCard_blkUnion_meet_one`, `card_powersetCard_blkUnion_meet_two`: counts of
  `s`-subsets of `blkUnion` meeting one or both endpoint `g`-blocks.
* `baseInterval_eq_blkUnion`, `univ_sdiff_baseInterval_eq_blkUnion`, `mem_blkUnion_iff_val_mem_Icc`,
  `subset_cyclicShiftBlock_iff_blocks`, `not_dvd_bounds`, `not_disjoint_gBlock_iff_mem_image`,
  `sum_Icc_filter_fiber`: structural helpers for block intervals and index fibers.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 4 and
Appendix A (`\label{ap:coefficients}`, lines 713–733).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

/-! ### 1. Four-Part Partition Permutation Count -/

private lemma card_equiv_of_card_eq {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (h : Fintype.card A = Fintype.card B) :
    Fintype.card (A ≃ B) = (Fintype.card A).factorial := by
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) (Fintype.equivOfCardEq h).symm),
    Fintype.card_perm]

private lemma card_perm_partition_three {α : Type*} [Fintype α] [DecidableEq α]
    {P₁ P₂ P₃ Q₁ Q₂ Q₃ : Finset α}
    (hP₁₂ : Disjoint P₁ P₂) (hP₁₃ : Disjoint P₁ P₃) (hP₂₃ : Disjoint P₂ P₃)
    (hQ₁₂ : Disjoint Q₁ Q₂) (hQ₁₃ : Disjoint Q₁ Q₃) (hQ₂₃ : Disjoint Q₂ Q₃)
    (hc₁ : P₁.card = Q₁.card) (hc₂ : P₂.card = Q₂.card) (hc₃ : P₃.card = Q₃.card) :
    #(Finset.univ.filter fun τ : Equiv.Perm α ↦
        P₁.map τ.toEmbedding = Q₁ ∧ P₂.map τ.toEmbedding = Q₂ ∧
          P₃.map τ.toEmbedding = Q₃) =
      P₁.card.factorial * P₂.card.factorial * P₃.card.factorial *
        (Fintype.card α - (P₁.card + P₂.card + P₃.card)).factorial := by
  let P₄ := Finset.univ \ (P₁ ∪ P₂ ∪ P₃)
  let Q₄ := Finset.univ \ (Q₁ ∪ Q₂ ∪ Q₃)
  have hPU_card : (P₁ ∪ P₂ ∪ P₃).card = P₁.card + P₂.card + P₃.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP₁₃, hP₂₃⟩),
      Finset.card_union_of_disjoint hP₁₂]
  have hQU_card : (Q₁ ∪ Q₂ ∪ Q₃).card = Q₁.card + Q₂.card + Q₃.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hQ₁₃, hQ₂₃⟩),
      Finset.card_union_of_disjoint hQ₁₂]
  have hc₄ : P₄.card = Q₄.card := by
    dsimp only [P₄, Q₄]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hPU_card, hQU_card, hc₁, hc₂, hc₃]
  have hP₄_card : P₄.card = Fintype.card α - (P₁.card + P₂.card + P₃.card) := by
    dsimp only [P₄]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hPU_card]
  let S := {τ : Equiv.Perm α //
    P₁.map τ.toEmbedding = Q₁ ∧ P₂.map τ.toEmbedding = Q₂ ∧ P₃.map τ.toEmbedding = Q₃}
  let R := (↥P₁ ≃ ↥Q₁) × (↥P₂ ≃ ↥Q₂) × (↥P₃ ≃ ↥Q₃) × (↥P₄ ≃ ↥Q₄)
  let mkRes (τ : Equiv.Perm α) (A B : Finset α) (h : A.map τ.toEmbedding = B) : ↥A ≃ ↥B :=
    { toFun := fun x ↦ ⟨τ x.1, h ▸ Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨τ⁻¹ y.1, by
        have hy : y.1 ∈ A.map τ.toEmbedding := by rw [h]; exact y.2
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp hy
        have hinv : τ⁻¹ y.1 = x := by rw [← hxy]; simp
        exact hinv ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hmap4 : ∀ τ : Equiv.Perm α,
      (P₁.map τ.toEmbedding = Q₁ ∧ P₂.map τ.toEmbedding = Q₂ ∧ P₃.map τ.toEmbedding = Q₃) →
        P₄.map τ.toEmbedding = Q₄ := fun τ ⟨h1, h2, h3⟩ ↦ by
    ext y
    simp only [P₄, Q₄, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_union, not_or]
    have himg : ∀ (A B : Finset α), A.map τ.toEmbedding = B → ∀ z, τ z ∈ B ↔ z ∈ A :=
      fun A B h z ↦ by
        constructor
        · intro hz
          have hz' : τ z ∈ A.map τ.toEmbedding := by rw [h]; exact hz
          obtain ⟨w, hw, hwz⟩ := Finset.mem_map.mp hz'
          exact τ.injective hwz ▸ hw
        · intro hz
          rw [← h]
          exact Finset.mem_map.mpr ⟨z, hz, rfl⟩
    constructor
    · rintro ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, rfl⟩
      exact ⟨⟨fun h ↦ hx1 ((himg P₁ Q₁ h1 x).mp h), fun h ↦ hx2 ((himg P₂ Q₂ h2 x).mp h)⟩,
        fun h ↦ hx3 ((himg P₃ Q₃ h3 x).mp h)⟩
    · intro ⟨⟨hy1, hy2⟩, hy3⟩
      refine ⟨τ⁻¹ y, ⟨⟨?_, ?_⟩, ?_⟩, by simp⟩
      · exact fun h ↦ hy1 (by simpa using (himg P₁ Q₁ h1 (τ⁻¹ y)).mpr h)
      · exact fun h ↦ hy2 (by simpa using (himg P₂ Q₂ h2 (τ⁻¹ y)).mpr h)
      · exact fun h ↦ hy3 (by simpa using (himg P₃ Q₃ h3 (τ⁻¹ y)).mpr h)
  let buildPerm : R → Equiv.Perm α := fun ⟨e₁, e₂, e₃, e₄⟩ ↦
    let fFun : α → α := fun x ↦
      if h1 : x ∈ P₁ then (e₁ ⟨x, h1⟩).1
      else if h2 : x ∈ P₂ then (e₂ ⟨x, h2⟩).1
      else if h3 : x ∈ P₃ then (e₃ ⟨x, h3⟩).1
      else (e₄ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩).1
    let fInv : α → α := fun y ↦
      if h1 : y ∈ Q₁ then (e₁.symm ⟨y, h1⟩).1
      else if h2 : y ∈ Q₂ then (e₂.symm ⟨y, h2⟩).1
      else if h3 : y ∈ Q₃ then (e₃.symm ⟨y, h3⟩).1
      else (e₄.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩).1
    { toFun := fFun
      invFun := fInv
      left_inv := fun x ↦ by
        dsimp only [fFun, fInv]
        by_cases h1 : x ∈ P₁
        · have hy1 : (e₁ ⟨x, h1⟩).1 ∈ Q₁ := (e₁ ⟨x, h1⟩).2
          simp [h1, hy1]
        · by_cases h2 : x ∈ P₂
          · have hy2 : (e₂ ⟨x, h2⟩).1 ∈ Q₂ := (e₂ ⟨x, h2⟩).2
            have hy1 : (e₂ ⟨x, h2⟩).1 ∉ Q₁ := Finset.disjoint_right.mp hQ₁₂ hy2
            simp [h1, h2, hy1, hy2]
          · by_cases h3 : x ∈ P₃
            · have hy3 : (e₃ ⟨x, h3⟩).1 ∈ Q₃ := (e₃ ⟨x, h3⟩).2
              have hy1 : (e₃ ⟨x, h3⟩).1 ∉ Q₁ := Finset.disjoint_right.mp hQ₁₃ hy3
              have hy2 : (e₃ ⟨x, h3⟩).1 ∉ Q₂ := Finset.disjoint_right.mp hQ₂₃ hy3
              simp [h1, h2, h3, hy1, hy2, hy3]
            · have hx4 : x ∈ P₄ :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩
              have hy4 := (Finset.mem_sdiff.mp (e₄ ⟨x, hx4⟩).2).2
              simp only [Finset.mem_union, not_or] at hy4
              have hy1 : (e₄ ⟨x, hx4⟩).1 ∉ Q₁ := hy4.1.1
              have hy2 : (e₄ ⟨x, hx4⟩).1 ∉ Q₂ := hy4.1.2
              have hy3 : (e₄ ⟨x, hx4⟩).1 ∉ Q₃ := hy4.2
              simp [h1, h2, h3, hy1, hy2, hy3]
      right_inv := fun y ↦ by
        dsimp only [fFun, fInv]
        by_cases h1 : y ∈ Q₁
        · have hx1 : (e₁.symm ⟨y, h1⟩).1 ∈ P₁ := (e₁.symm ⟨y, h1⟩).2
          simp [h1, hx1]
        · by_cases h2 : y ∈ Q₂
          · have hx2 : (e₂.symm ⟨y, h2⟩).1 ∈ P₂ := (e₂.symm ⟨y, h2⟩).2
            have hx1 : (e₂.symm ⟨y, h2⟩).1 ∉ P₁ := Finset.disjoint_right.mp hP₁₂ hx2
            simp [h1, h2, hx1, hx2]
          · by_cases h3 : y ∈ Q₃
            · have hx3 : (e₃.symm ⟨y, h3⟩).1 ∈ P₃ := (e₃.symm ⟨y, h3⟩).2
              have hx1 : (e₃.symm ⟨y, h3⟩).1 ∉ P₁ := Finset.disjoint_right.mp hP₁₃ hx3
              have hx2 : (e₃.symm ⟨y, h3⟩).1 ∉ P₂ := Finset.disjoint_right.mp hP₂₃ hx3
              simp [h1, h2, h3, hx1, hx2, hx3]
            · have hy4 : y ∈ Q₄ :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩
              have hx4 := (Finset.mem_sdiff.mp (e₄.symm ⟨y, hy4⟩).2).2
              simp only [Finset.mem_union, not_or] at hx4
              have hx1 : (e₄.symm ⟨y, hy4⟩).1 ∉ P₁ := hx4.1.1
              have hx2 : (e₄.symm ⟨y, hy4⟩).1 ∉ P₂ := hx4.1.2
              have hx3 : (e₄.symm ⟨y, hy4⟩).1 ∉ P₃ := hx4.2
              simp [h1, h2, h3, hx1, hx2, hx3] }
  have hequiv : S ≃ R :=
    { toFun := fun ⟨τ, h⟩ ↦
        (mkRes τ P₁ Q₁ h.1, mkRes τ P₂ Q₂ h.2.1, mkRes τ P₃ Q₃ h.2.2,
          mkRes τ P₄ Q₄ (hmap4 τ h))
      invFun := fun p ↦ ⟨buildPerm p, by
        rcases p with ⟨e₁, e₂, e₃, e₄⟩
        have happ : ∀ x : α, buildPerm (e₁, e₂, e₃, e₄) x =
            if h1 : x ∈ P₁ then (e₁ ⟨x, h1⟩).1
            else if h2 : x ∈ P₂ then (e₂ ⟨x, h2⟩).1
            else if h3 : x ∈ P₃ then (e₃ ⟨x, h3⟩).1
            else (e₄ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩).1 := by
          intro _; dsimp only [buildPerm]; rfl
        refine ⟨?_, ?_, ?_⟩
        · ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hx1, rfl⟩
            rw [happ, dite_eq_left hx1]
            exact (e₁ ⟨x, hx1⟩).2
          · intro hy1
            refine ⟨(e₁.symm ⟨y, hy1⟩).1, (e₁.symm ⟨y, hy1⟩).2, ?_⟩
            have hx1 : (e₁.symm ⟨y, hy1⟩).1 ∈ P₁ := (e₁.symm ⟨y, hy1⟩).2
            rw [happ, dite_eq_left hx1]
            simp
        · ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hx2, rfl⟩
            have hx1 : x ∉ P₁ := Finset.disjoint_right.mp hP₁₂ hx2
            rw [happ, dite_eq_right hx1, dite_eq_left hx2]
            exact (e₂ ⟨x, hx2⟩).2
          · intro hy2
            refine ⟨(e₂.symm ⟨y, hy2⟩).1, (e₂.symm ⟨y, hy2⟩).2, ?_⟩
            have hx2 : (e₂.symm ⟨y, hy2⟩).1 ∈ P₂ := (e₂.symm ⟨y, hy2⟩).2
            have hx1 : (e₂.symm ⟨y, hy2⟩).1 ∉ P₁ := Finset.disjoint_right.mp hP₁₂ hx2
            rw [happ, dite_eq_right hx1, dite_eq_left hx2]
            simp
        · ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hx3, rfl⟩
            have hx1 : x ∉ P₁ := Finset.disjoint_right.mp hP₁₃ hx3
            have hx2 : x ∉ P₂ := Finset.disjoint_right.mp hP₂₃ hx3
            rw [happ, dite_eq_right hx1, dite_eq_right hx2, dite_eq_left hx3]
            exact (e₃ ⟨x, hx3⟩).2
          · intro hy3
            refine ⟨(e₃.symm ⟨y, hy3⟩).1, (e₃.symm ⟨y, hy3⟩).2, ?_⟩
            have hx3 : (e₃.symm ⟨y, hy3⟩).1 ∈ P₃ := (e₃.symm ⟨y, hy3⟩).2
            have hx1 : (e₃.symm ⟨y, hy3⟩).1 ∉ P₁ := Finset.disjoint_right.mp hP₁₃ hx3
            have hx2 : (e₃.symm ⟨y, hy3⟩).1 ∉ P₂ := Finset.disjoint_right.mp hP₂₃ hx3
            rw [happ, dite_eq_right hx1, dite_eq_right hx2, dite_eq_left hx3]
            simp⟩
      left_inv := fun ⟨τ, h⟩ ↦ by
        apply Subtype.ext; ext x
        change (if h1 : x ∈ P₁ then τ x else if h2 : x ∈ P₂ then τ x
          else if h3 : x ∈ P₃ then τ x else τ x) = τ x
        split_ifs <;> rfl
      right_inv := fun ⟨e₁, e₂, e₃, e₄⟩ ↦ by
        refine Prod.ext (Equiv.ext fun ⟨x, hx1⟩ ↦ Subtype.ext ?_)
          (Prod.ext (Equiv.ext fun ⟨x, hx2⟩ ↦ Subtype.ext ?_)
            (Prod.ext (Equiv.ext fun ⟨x, hx3⟩ ↦ Subtype.ext ?_)
              (Equiv.ext fun ⟨x, hx4⟩ ↦ Subtype.ext ?_)))
        · change (if h1 : x ∈ P₁ then (e₁ ⟨x, h1⟩).1 else _) = (e₁ ⟨x, hx1⟩).1
          rw [dite_eq_left hx1]
        · have hx1 : x ∉ P₁ := Finset.disjoint_right.mp hP₁₂ hx2
          change (if h1 : x ∈ P₁ then _ else if h2 : x ∈ P₂ then (e₂ ⟨x, h2⟩).1 else _) =
            (e₂ ⟨x, hx2⟩).1
          rw [dite_eq_right hx1, dite_eq_left hx2]
        · have hx1 : x ∉ P₁ := Finset.disjoint_right.mp hP₁₃ hx3
          have hx2 : x ∉ P₂ := Finset.disjoint_right.mp hP₂₃ hx3
          change (if h1 : x ∈ P₁ then _ else if h2 : x ∈ P₂ then _ else if h3 : x ∈ P₃ then
            (e₃ ⟨x, h3⟩).1 else _) = (e₃ ⟨x, hx3⟩).1
          rw [dite_eq_right hx1, dite_eq_right hx2, dite_eq_left hx3]
        · obtain ⟨_, hx123⟩ := Finset.mem_sdiff.mp hx4
          simp only [Finset.mem_union, not_or] at hx123
          change (if h1 : x ∈ P₁ then _ else if h2 : x ∈ P₂ then _ else if h3 : x ∈ P₃ then _
            else (e₄ ⟨x, _⟩).1) = (e₄ ⟨x, hx4⟩).1
          rw [dite_eq_right hx123.1.1, dite_eq_right hx123.1.2, dite_eq_right hx123.2] }
  have hS_card : #(Finset.univ.filter fun τ : Equiv.Perm α ↦
      P₁.map τ.toEmbedding = Q₁ ∧ P₂.map τ.toEmbedding = Q₂ ∧
        P₃.map τ.toEmbedding = Q₃) = Fintype.card S := by
    rw [← Fintype.card_subtype]
  rw [hS_card, Fintype.card_congr hequiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod]
  have h1 : Fintype.card (↥P₁ ≃ ↥Q₁) = P₁.card.factorial :=
    (card_equiv_of_card_eq (A := ↥P₁) (B := ↥Q₁) (by simpa [Fintype.card_coe] using hc₁)).trans
      (by simp [Fintype.card_coe])
  have h2 : Fintype.card (↥P₂ ≃ ↥Q₂) = P₂.card.factorial :=
    (card_equiv_of_card_eq (A := ↥P₂) (B := ↥Q₂) (by simpa [Fintype.card_coe] using hc₂)).trans
      (by simp [Fintype.card_coe])
  have h3 : Fintype.card (↥P₃ ≃ ↥Q₃) = P₃.card.factorial :=
    (card_equiv_of_card_eq (A := ↥P₃) (B := ↥Q₃) (by simpa [Fintype.card_coe] using hc₃)).trans
      (by simp [Fintype.card_coe])
  have h4 : Fintype.card (↥P₄ ≃ ↥Q₄) =
      (Fintype.card α - (P₁.card + P₂.card + P₃.card)).factorial := by
    rw [← hP₄_card]
    exact (card_equiv_of_card_eq (A := ↥P₄) (B := ↥Q₄)
      (by simpa [Fintype.card_coe] using hc₄)).trans (by simp [Fintype.card_coe])
  rw [h1, h2, h3, h4]
  ring

/-- **Pairwise-subset permutation lift (`k ∤ n`)**: expresses `(2 * g!^m) * b_{l,j}` as the
factorial factor times a sum over `j`-subsets `C₁ ⊆ B₀` and `(l - j)`-subsets `C₃ ⊆ univ \ B₀`
counting cyclic `k`-blocks of `wreathId n k` containing `C₁ ∪ C₃`. -/
theorem mul_bCoeff_eq_sum_pairs {n k l j : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) (hjl : j ≤ l) (hlk : l ≤ k) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let m := n / g
    let _ : NeZero m := ⟨(div_pos_of_dvd hg).ne'⟩
    let B₀ := (baseInterval n k (by omega : k ≤ n)).1
    (2 * g.factorial ^ m) * bCoeff n k l j =
      j.factorial * (l - j).factorial * (k - j).factorial * (n - k - l + j).factorial *
        ∑ C₁ ∈ B₀.powersetCard j, ∑ C₃ ∈ (Finset.univ \ B₀).powersetCard (l - j),
          #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) := by
  intro g hg m _ B₀
  have hk : k ≤ n := by omega
  have hl : l ≤ n := hlk.trans hk
  let A₀ := (baseInterval n l hl).1
  let T₀ := (shiftBlock n k l j hk).1
  let P₁ := A₀ ∩ T₀
  let P₂ := T₀ \ A₀
  let P₃ := A₀ \ T₀
  have hP₁_card : P₁.card = j := by
    dsimp only [P₁]; rw [Finset.inter_comm]
    exact card_inter_shiftBlock_baseInterval hk hjl hlk h2k hl
  have hP₂_card : P₂.card = k - j := by
    dsimp only [P₂]
    have h := Finset.card_sdiff_add_card_inter T₀ A₀
    change (T₀ \ A₀).card + (T₀ ∩ A₀).card = T₀.card at h
    rw [Finset.inter_comm] at h
    change (T₀ \ A₀).card + P₁.card = T₀.card at h
    rw [hP₁_card, (shiftBlock n k l j hk).2] at h; omega
  have hP₃_card : P₃.card = l - j := by
    have h := Finset.card_sdiff_add_card_inter A₀ T₀
    change P₃.card + P₁.card = A₀.card at h
    rw [hP₁_card, (baseInterval n l hl).2] at h
    omega
  have hP₁₂ : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hP₁₃ : Disjoint P₁ P₃ := Finset.disjoint_left.mpr fun x h1 h3 ↦
    (Finset.mem_sdiff.mp h3).2 (Finset.mem_inter.mp h1).2
  have hP₂₃ : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun x h2 h3 ↦
    (Finset.mem_sdiff.mp h3).2 (Finset.mem_sdiff.mp h2).1
  have hP₁₂_U : P₁ ∪ P₂ = T₀ := by
    ext x
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hP₁₃_U : P₁ ∪ P₃ = A₀ := by
    ext x
    simp only [P₁, P₃, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  let blk : ZMod m → Finset (ZMod n) := fun i ↦
    Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))
  let wt (C₁ C₃ : Finset (ZMod n)) : ℕ :=
    #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦ C₁ ∪ C₃ ⊆ blk i)
  rw [mul_bCoeff_of_not_dvd_eq hk1 h2k hndvd hl]
  have hfib : ∀ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) ↦
      T₀.map τ.toEmbedding = B₀),
      P₁.map τ.toEmbedding ∈ B₀.powersetCard j ∧
        P₃.map τ.toEmbedding ∈ (Finset.univ \ B₀).powersetCard (l - j) ∧
        A₀.map τ.toEmbedding = P₁.map τ.toEmbedding ∪ P₃.map τ.toEmbedding := fun τ hτ ↦ by
    have hTB : T₀.map τ.toEmbedding = B₀ := (Finset.mem_filter.mp hτ).2
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, hP₁_card]⟩,
      Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, hP₃_card]⟩, ?_⟩
    · rw [← hTB]; exact Finset.map_subset_map.mpr Finset.inter_subset_right
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyB ↦ ?_⟩
      rw [← hTB, Finset.mem_map] at hyB
      obtain ⟨x', hx', hEq⟩ := hyB
      exact (Finset.mem_sdiff.mp hx).2 (τ.injective hEq ▸ hx')
    · rw [← hP₁₃_U, Finset.map_union]
  have hpart : (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) ↦
        T₀.map τ.toEmbedding = B₀),
      #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
        A₀.map τ.toEmbedding ⊆ blk i)) =
      ∑ C₁ ∈ B₀.powersetCard j, ∑ C₃ ∈ (Finset.univ \ B₀).powersetCard (l - j),
        #(Finset.univ.filter fun τ : Equiv.Perm (ZMod n) ↦
          T₀.map τ.toEmbedding = B₀ ∧ P₁.map τ.toEmbedding = C₁ ∧
            P₃.map τ.toEmbedding = C₃) * wt C₁ C₃ := by
    have hsplit_τ : ∀ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) ↦
        T₀.map τ.toEmbedding = B₀),
        #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          A₀.map τ.toEmbedding ⊆ blk i) =
          ∑ C₁ ∈ B₀.powersetCard j, ∑ C₃ ∈ (Finset.univ \ B₀).powersetCard (l - j),
            if T₀.map τ.toEmbedding = B₀ ∧ P₁.map τ.toEmbedding = C₁ ∧
                P₃.map τ.toEmbedding = C₃ then wt C₁ C₃ else 0 := fun τ hτ ↦ by
      obtain ⟨hC₁, hC₃, hAU⟩ := hfib τ hτ
      have hTB : T₀.map τ.toEmbedding = B₀ := (Finset.mem_filter.mp hτ).2
      rw [Finset.sum_eq_single (P₁.map τ.toEmbedding)]
      · rw [Finset.sum_eq_single (P₃.map τ.toEmbedding)]
        · simp only [hTB, and_self, ↓reduceIte, wt, hAU]
        · intro C₃ _ hne; exact ite_eq_right fun h ↦ hne h.2.2.symm
        · intro hnot; exact absurd hC₃ hnot
      · intro C₁ _ hne
        exact Finset.sum_eq_zero fun C₃ _ ↦ ite_eq_right fun h ↦ hne h.2.1.symm
      · intro hnot; exact absurd hC₁ hnot
    calc
      _ = ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) ↦
            T₀.map τ.toEmbedding = B₀),
          ∑ C₁ ∈ B₀.powersetCard j, ∑ C₃ ∈ (Finset.univ \ B₀).powersetCard (l - j),
            if T₀.map τ.toEmbedding = B₀ ∧ P₁.map τ.toEmbedding = C₁ ∧
                P₃.map τ.toEmbedding = C₃ then wt C₁ C₃ else 0 :=
          Finset.sum_congr rfl hsplit_τ
      _ = ∑ τ : Equiv.Perm (ZMod n),
          ∑ C₁ ∈ B₀.powersetCard j, ∑ C₃ ∈ (Finset.univ \ B₀).powersetCard (l - j),
            if T₀.map τ.toEmbedding = B₀ ∧ P₁.map τ.toEmbedding = C₁ ∧
                P₃.map τ.toEmbedding = C₃ then wt C₁ C₃ else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases hτ : T₀.map τ.toEmbedding = B₀
          · rw [ite_eq_left hτ]
          · rw [ite_eq_right hτ]
            symm
            exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              ite_eq_right fun h ↦ hτ h.1
      _ = ∑ C₁ ∈ B₀.powersetCard j, ∑ C₃ ∈ (Finset.univ \ B₀).powersetCard (l - j),
            ∑ τ : Equiv.Perm (ZMod n),
              if T₀.map τ.toEmbedding = B₀ ∧ P₁.map τ.toEmbedding = C₁ ∧
                  P₃.map τ.toEmbedding = C₃ then wt C₁ C₃ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_congr rfl fun C₃ _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ hC₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₃ hC₃ ↦ ?_
  obtain ⟨hC₁_sub, hC₁_card⟩ := Finset.mem_powersetCard.mp hC₁
  obtain ⟨hC₃_sub, hC₃_card⟩ := Finset.mem_powersetCard.mp hC₃
  let Q₁ := C₁
  let Q₂ := B₀ \ C₁
  let Q₃ := C₃
  have hQ₁₂ : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 h1
  have hQ₁₃ : Disjoint Q₁ Q₃ := Finset.disjoint_left.mpr fun x hx1 hx3 ↦
    (Finset.mem_sdiff.mp (hC₃_sub hx3)).2 (hC₁_sub hx1)
  have hQ₂₃ : Disjoint Q₂ Q₃ := Finset.disjoint_left.mpr fun x hx2 hx3 ↦
    (Finset.mem_sdiff.mp (hC₃_sub hx3)).2 (Finset.mem_sdiff.mp hx2).1
  have hc₁ : P₁.card = Q₁.card := hP₁_card.trans hC₁_card.symm
  have hc₂ : P₂.card = Q₂.card := by
    rw [hP₂_card]
    dsimp only [Q₂]
    rw [Finset.card_sdiff_of_subset hC₁_sub, (baseInterval n k hk).2, hC₁_card]
  have hc₃ : P₃.card = Q₃.card := hP₃_card.trans hC₃_card.symm
  have hcond : ∀ τ : Equiv.Perm (ZMod n),
      (T₀.map τ.toEmbedding = B₀ ∧ P₁.map τ.toEmbedding = Q₁ ∧ P₃.map τ.toEmbedding = Q₃) ↔
        (P₁.map τ.toEmbedding = Q₁ ∧ P₂.map τ.toEmbedding = Q₂ ∧ P₃.map τ.toEmbedding = Q₃) := by
    intro τ
    constructor
    · rintro ⟨hT, h1, h3⟩
      refine ⟨h1, ?_, h3⟩
      have hu : Q₁ ∪ P₂.map τ.toEmbedding = B₀ := by
        rw [← h1, ← Finset.map_union, hP₁₂_U, hT]
      have hdisj_img : Disjoint Q₁ (P₂.map τ.toEmbedding) := by
        rw [← h1]
        exact Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hy1
          obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_map.mp hy2
          exact Finset.disjoint_left.mp hP₁₂ hx₁ (τ.injective hxEq.symm ▸ hx₂)
      dsimp only [Q₂]
      rw [← hu, Finset.union_sdiff_cancel_left hdisj_img]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h1, h3⟩
      rw [← hP₁₂_U, Finset.map_union, h1, h2, Finset.union_sdiff_of_subset hC₁_sub]
  have hfilt_eq : (Finset.univ.filter fun τ : Equiv.Perm (ZMod n) ↦
      T₀.map τ.toEmbedding = B₀ ∧ P₁.map τ.toEmbedding = Q₁ ∧ P₃.map τ.toEmbedding = Q₃) =
      Finset.univ.filter fun τ : Equiv.Perm (ZMod n) ↦
        P₁.map τ.toEmbedding = Q₁ ∧ P₂.map τ.toEmbedding = Q₂ ∧ P₃.map τ.toEmbedding = Q₃ := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcond τ
  rw [hfilt_eq, card_perm_partition_three hP₁₂ hP₁₃ hP₂₃ hQ₁₂ hQ₁₃ hQ₂₃ hc₁ hc₂ hc₃,
    ZMod.card, hP₁_card, hP₂_card, hP₃_card,
    show n - (j + (k - j) + (l - j)) = n - k - l + j by omega]
  dsimp only [wt, blk]
  congr 1
  ring

/-! ### 2. Block-Interval Inclusion–Exclusion -/

/-- Union of consecutive `g`-blocks `gBlock n g u` for `u ∈ [a, b]` (where `g = gcd n k`). -/
noncomputable def blkUnion (n k a b : ℕ) : Finset (ZMod n) :=
  let g := Nat.gcd n k
  let m := n / g
  (Finset.Icc a b).biUnion (fun u ↦ gBlock n g (u : ZMod m))

private lemma gBlock_disjoint_of_ne {n g : ℕ} [NeZero n] (hg : g ∣ n)
    {u₁ u₂ : ZMod (n / g)} (hne : u₁ ≠ u₂) :
    Disjoint (gBlock n g u₁) (gBlock n g u₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne (((blockEquiv_fst_eq_iff hg x u₁).mpr hx₁).symm.trans
    ((blockEquiv_fst_eq_iff hg x u₂).mpr hx₂))

private lemma natCast_zmod_injOn {m a b : ℕ} (hbm : b < m) :
    Set.InjOn (fun u : ℕ ↦ (u : ZMod m)) (Finset.Icc a b) := by
  intro x hx y hy hEq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
  let _ : NeZero m := ⟨by omega⟩
  have h1 := congrArg ZMod.val hEq
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1

private lemma card_blkUnion {n k a b : ℕ} [NeZero n]
    (hbm : b < n / Nat.gcd n k) :
    (blkUnion n k a b).card = (b + 1 - a) * Nat.gcd n k := by
  let g := Nat.gcd n k
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  have hg_le : g ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hg
  let m := n / g
  dsimp only [blkUnion]
  rw [Finset.card_biUnion]
  · have hterm : ∀ u ∈ Finset.Icc a b, #(gBlock n g (u : ZMod m)) = g := fun u _ ↦
      card_gBlock hg_le _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  · intro u₁ hu₁ u₂ hu₂ hne
    refine gBlock_disjoint_of_ne hg fun hEq ↦ hne (natCast_zmod_injOn hbm hu₁ hu₂ hEq)

private lemma gBlock_subset_blkUnion {n k a b e : ℕ} (he : e ∈ Finset.Icc a b) :
    gBlock n (Nat.gcd n k) (e : ZMod (n / Nat.gcd n k)) ⊆ blkUnion n k a b := by
  dsimp only [blkUnion]
  exact Finset.subset_biUnion_of_mem
    (fun u : ℕ ↦ gBlock n (Nat.gcd n k) (u : ZMod (n / Nat.gcd n k))) he

private lemma card_blkUnion_sdiff {n k a b e : ℕ} [NeZero n] (hab : a ≤ b)
    (hbm : b < n / Nat.gcd n k) (he : e ∈ Finset.Icc a b) :
    (blkUnion n k a b \ gBlock n (Nat.gcd n k) (e : ZMod (n / Nat.gcd n k))).card =
      (b - a) * Nat.gcd n k := by
  let g := Nat.gcd n k
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  have hg_le : g ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hg
  rw [Finset.card_sdiff_of_subset (gBlock_subset_blkUnion he),
    card_blkUnion hbm, card_gBlock hg_le]
  change (b + 1 - a) * g - g = (b - a) * g
  rw [show b + 1 - a = b - a + 1 by omega, add_mul, one_mul, Nat.add_sub_cancel]

private lemma card_blkUnion_sdiff_two {n k a b e₁ e₂ : ℕ} [NeZero n] (hab : a ≤ b)
    (hbm : b < n / Nat.gcd n k) (he₁ : e₁ ∈ Finset.Icc a b) (he₂ : e₂ ∈ Finset.Icc a b)
    (hne : e₁ ≠ e₂) :
    ((blkUnion n k a b \ gBlock n (Nat.gcd n k) (e₁ : ZMod (n / Nat.gcd n k))) \
        gBlock n (Nat.gcd n k) (e₂ : ZMod (n / Nat.gcd n k))).card =
      (b - a - 1) * Nat.gcd n k := by
  let g := Nat.gcd n k
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  have hg_le : g ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hg
  have hne_z : (e₁ : ZMod (n / g)) ≠ (e₂ : ZMod (n / g)) := fun hEq ↦
    hne (natCast_zmod_injOn hbm he₁ he₂ hEq)
  have hdisj : Disjoint (gBlock n g (e₁ : ZMod (n / g))) (gBlock n g (e₂ : ZMod (n / g))) :=
    gBlock_disjoint_of_ne hg hne_z
  have hsub : gBlock n g (e₂ : ZMod (n / g)) ⊆ blkUnion n k a b \ gBlock n g (e₁ : ZMod (n / g)) :=
    Finset.subset_sdiff.mpr ⟨gBlock_subset_blkUnion he₂, hdisj.symm⟩
  rw [Finset.card_sdiff_of_subset hsub, card_blkUnion_sdiff hab hbm he₁, card_gBlock hg_le]
  have hlt : a < b := by
    simp only [Finset.mem_Icc] at he₁ he₂
    omega
  change (b - a) * g - g = (b - a - 1) * g
  conv_lhs => rw [show b - a = (b - a - 1) + 1 by omega, add_mul, one_mul, Nat.add_sub_cancel]

/-- Count of `s`-element subsets of `blkUnion n k a b` meeting the endpoint `g`-block `e`. -/
theorem card_powersetCard_blkUnion_meet_one {n k a b e s : ℕ} [NeZero n] (hab : a ≤ b)
    (hbm : b < n / Nat.gcd n k) (he : e ∈ Finset.Icc a b) :
    (#((blkUnion n k a b).powersetCard s |>.filter fun C ↦
        ¬ Disjoint C (gBlock n (Nat.gcd n k) (e : ZMod (n / Nat.gcd n k)))) : ℝ) =
      (((b + 1 - a) * Nat.gcd n k).choose s : ℝ) -
        (((b - a) * Nat.gcd n k).choose s : ℝ) := by
  let g := Nat.gcd n k
  let B := gBlock n g (e : ZMod (n / g))
  let F := (blkUnion n k a b).powersetCard s
  let Fd := F.filter fun C ↦ Disjoint C B
  have hsub : Fd ⊆ F := Finset.filter_subset _ _
  have hcomp : F.filter (fun C ↦ ¬ Disjoint C B) = F \ Fd := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_sdiff, Fd]
    tauto
  have hFd_eq : Fd = (blkUnion n k a b \ B).powersetCard s := by
    ext C
    simp only [Fd, F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    tauto
  rw [hcomp, Finset.card_sdiff_of_subset hsub, hFd_eq, Finset.card_powersetCard,
    Finset.card_powersetCard, card_blkUnion hbm,
    card_blkUnion_sdiff hab hbm he]
  have hle : Fd.card ≤ F.card := Finset.card_le_card hsub
  rw [hFd_eq, Finset.card_powersetCard, Finset.card_powersetCard,
    card_blkUnion hbm, card_blkUnion_sdiff hab hbm he] at hle
  rw [Nat.cast_sub hle]

/-- Count of `s`-element subsets (`1 ≤ s`) of `blkUnion n k a b` meeting both `g`-blocks `a` and
`b`. -/
theorem card_powersetCard_blkUnion_meet_two {n k a b s : ℕ} [NeZero n] (hab : a ≤ b)
    (hbm : b < n / Nat.gcd n k) (hs : 1 ≤ s) :
    (#((blkUnion n k a b).powersetCard s |>.filter fun C ↦
        ¬ Disjoint C (gBlock n (Nat.gcd n k) (a : ZMod (n / Nat.gcd n k))) ∧
          ¬ Disjoint C (gBlock n (Nat.gcd n k) (b : ZMod (n / Nat.gcd n k)))) : ℝ) =
      (((b + 1 - a) * Nat.gcd n k).choose s : ℝ) -
        2 * (((b - a) * Nat.gcd n k).choose s : ℝ) +
        (((b - a - 1) * Nat.gcd n k).choose s : ℝ) := by
  let g := Nat.gcd n k
  by_cases heq : a = b
  · subst heq
    have hfilt : ((blkUnion n k a a).powersetCard s |>.filter fun C ↦
        ¬ Disjoint C (gBlock n g (a : ZMod (n / g))) ∧
          ¬ Disjoint C (gBlock n g (a : ZMod (n / g)))) =
        (blkUnion n k a a).powersetCard s := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
      rintro ⟨hCU, hCs⟩
      have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      have hB : blkUnion n k a a = gBlock n g (a : ZMod (n / g)) := by
        dsimp only [blkUnion]
        rw [Finset.Icc_self, Finset.singleton_biUnion]
      rw [hB] at hCU
      obtain ⟨x, hx⟩ := hne
      exact ⟨fun hdisj ↦ Finset.disjoint_left.mp hdisj hx (hCU hx),
        fun hdisj ↦ Finset.disjoint_left.mp hdisj hx (hCU hx)⟩
    rw [hfilt, Finset.card_powersetCard, card_blkUnion hbm, Nat.sub_self,
      Nat.zero_sub, zero_mul, Nat.choose_eq_zero_of_lt hs]
    simp [show a + 1 - a = 1 by omega]
  · let F := (blkUnion n k a b).powersetCard s
    let Ba := gBlock n g (a : ZMod (n / g))
    let Bb := gBlock n g (b : ZMod (n / g))
    let Fa := F.filter fun C ↦ Disjoint C Ba
    let Fb := F.filter fun C ↦ Disjoint C Bb
    have hcomp : (F.filter fun C ↦ ¬ Disjoint C Ba ∧ ¬ Disjoint C Bb) = F \ (Fa ∪ Fb) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Fa, Fb]
      tauto
    have hsub : Fa ∪ Fb ⊆ F := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    have hU := Finset.card_union_add_card_inter Fa Fb
    have hFa_eq : Fa = (blkUnion n k a b \ Ba).powersetCard s := by
      ext C; simp only [Fa, F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
      tauto
    have hFb_eq : Fb = (blkUnion n k a b \ Bb).powersetCard s := by
      ext C; simp only [Fb, F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
      tauto
    have hFab_eq : Fa ∩ Fb = ((blkUnion n k a b \ Ba) \ Bb).powersetCard s := by
      ext C
      simp only [Fa, Fb, F, Finset.mem_inter, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_sdiff]
      tauto
    have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
    have hF_c : F.card = ((b + 1 - a) * Nat.gcd n k).choose s := by
      rw [Finset.card_powersetCard, card_blkUnion hbm]
    have hFa_c : Fa.card = ((b - a) * Nat.gcd n k).choose s := by
      rw [hFa_eq, Finset.card_powersetCard, card_blkUnion_sdiff hab hbm ha_mem]
    have hFb_c : Fb.card = ((b - a) * Nat.gcd n k).choose s := by
      rw [hFb_eq, Finset.card_powersetCard, card_blkUnion_sdiff hab hbm hb_mem]
    have hFab_c : (Fa ∩ Fb).card = ((b - a - 1) * Nat.gcd n k).choose s := by
      rw [hFab_eq, Finset.card_powersetCard, card_blkUnion_sdiff_two hab hbm ha_mem hb_mem heq]
    have hcle : (Fa ∪ Fb).card ≤ F.card := Finset.card_le_card hsub
    rw [hcomp, Finset.card_sdiff_of_subset hsub, Nat.cast_sub hcle]
    have hU_real : ((Fa ∪ Fb).card : ℝ) + ((Fa ∩ Fb).card : ℝ) = (Fa.card : ℝ) + (Fb.card : ℝ) := by
      exact_mod_cast hU
    rw [hFa_c, hFb_c, hFab_c] at hU_real
    rw [hF_c]
    linarith

/-! ### 3. Base Interval vs `g`-Block Partitions -/

/-- The base interval `[k]_n` equals `blkUnion n k 0 (k / g - 1)`. -/
theorem baseInterval_eq_blkUnion {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hk : k ≤ n) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    (baseInterval n k hk).1 = blkUnion n k 0 (k / g - 1) := by
  intro g hg _
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have hr1 : 1 ≤ k / g := Nat.div_pos (Nat.le_of_dvd hk1 hgk) hg_pos
  have hB₀ : (baseInterval n k hk).1 =
      Finset.cyclicShiftBlock n k ((0 : ZMod (n / g)).val * (g : ZMod n)) := by
    rw [ZMod.val_zero, Nat.cast_zero, zero_mul]
    ext z
    simp only [mem_baseInterval_iff, Finset.mem_cyclicShiftBlock, zero_add]
    exact ⟨fun ⟨i, hi1, hik, hz⟩ ↦ ⟨i, ⟨hi1, hik⟩, hz.symm⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t, ht.1, ht.2, hz.symm⟩⟩
  rw [hB₀, cyclicShiftBlock_k_eq_biUnion_gBlock 0]
  dsimp only [blkUnion]
  have hrng : Finset.range (k / g) = Finset.Icc 0 (k / g - 1) := by
    ext q; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hrng]
  refine Finset.biUnion_congr rfl fun q _ ↦ ?_
  rw [zero_add]

/-- The complement `univ \ [k]_n` equals `blkUnion n k (k / g) (n / g - 1)`. -/
theorem univ_sdiff_baseInterval_eq_blkUnion {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    Finset.univ \ (baseInterval n k (by omega)).1 = blkUnion n k (k / g) (n / g - 1) := by
  intro g hg _
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have hr1 : 1 ≤ k / Nat.gcd n k := Nat.div_pos (Nat.le_of_dvd hk1 hgk) hg_pos
  have hr_lt : k / g < n / g := by
    by_contra! hle
    have hmul : n / g * g ≤ k / g * g := Nat.mul_le_mul_right g hle
    rw [Nat.div_mul_cancel hg, Nat.div_mul_cancel hgk] at hmul
    omega
  rw [baseInterval_eq_blkUnion hk1 (by omega)]
  ext x
  let u := (blockEquiv n g hg x).1
  have hu_mem : x ∈ gBlock n g u := (blockEquiv_fst_eq_iff hg x u).mp rfl
  have hu_lt : u.val < n / g := ZMod.val_lt u
  have hr_lt' : k / Nat.gcd n k < n / Nat.gcd n k := hr_lt
  have hm_eq : n / Nat.gcd n k = n / g := rfl
  have hr_eq : k / Nat.gcd n k = k / g := rfl
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, blkUnion, Finset.mem_biUnion,
    Finset.mem_Icc]
  constructor
  · intro hnot
    refine ⟨u.val, ⟨?_, by omega⟩, ?_⟩
    · by_contra! hlt
      exact hnot ⟨u.val, ⟨Nat.zero_le _, by omega⟩, by simpa [ZMod.natCast_zmod_val] using hu_mem⟩
    · simpa [ZMod.natCast_zmod_val] using hu_mem
  · rintro ⟨v, ⟨hv1, hv2⟩, hxv⟩ ⟨w, ⟨hw1, hw2⟩, hxw⟩
    have hv_eq : (v : ZMod (n / g)) = u := ((blockEquiv_fst_eq_iff hg x _).mpr hxv).symm
    have hw_eq : (w : ZMod (n / g)) = u := ((blockEquiv_fst_eq_iff hg x _).mpr hxw).symm
    have hvw : (v : ZMod (n / g)) = (w : ZMod (n / g)) := hv_eq.trans hw_eq.symm
    have hval := congrArg ZMod.val hvw
    have hvm : v < n / g := by change v < n / Nat.gcd n k; omega
    have hwm : w < n / g := by change w < n / Nat.gcd n k; omega
    rw [ZMod.val_natCast_of_lt hvm, ZMod.val_natCast_of_lt hwm] at hval
    omega

/-- Membership in `blkUnion n k a b` holds iff the block coordinate lies in `[a, b]`. -/
theorem mem_blkUnion_iff_val_mem_Icc {n k a b : ℕ} [NeZero n] (hbm : b < n / Nat.gcd n k)
    (x : ZMod n) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    x ∈ blkUnion n k a b ↔ (blockEquiv n g hg x).1.val ∈ Finset.Icc a b := by
  intro g hg _
  have hbm' : b < n / g := hbm
  let u := (blockEquiv n g hg x).1
  have hu_mem : x ∈ gBlock n g u := (blockEquiv_fst_eq_iff hg x u).mp rfl
  simp only [blkUnion, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨v, ⟨hv1, hv2⟩, hxv⟩
    have hve : (v : ZMod (n / g)) = u := ((blockEquiv_fst_eq_iff hg x _).mpr hxv).symm
    have hval := congrArg ZMod.val hve
    rw [ZMod.val_natCast_of_lt (by omega)] at hval
    rw [← hval]
    exact ⟨hv1, hv2⟩
  · rintro ⟨hu1, hu2⟩
    refine ⟨u.val, ⟨hu1, hu2⟩, ?_⟩
    simpa [ZMod.natCast_zmod_val] using hu_mem

/-- Inclusion in the `i`-th cyclic `k`-block iff all block coordinates lie in `i + [0, k/g)`. -/
theorem subset_cyclicShiftBlock_iff_blocks {n k : ℕ} [NeZero n]
    (C : Finset (ZMod n)) (i : ZMod (n / Nat.gcd n k)) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n)) ↔
      ∀ x ∈ C, ∃ q < k / g, (blockEquiv n g hg x).1 = i + (q : ZMod (n / g)) := by
  intro g hg _
  rw [cyclicShiftBlock_k_eq_biUnion_gBlock i]
  constructor
  · intro hC x hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp (hC hx)
    rw [Finset.mem_range] at hq
    exact ⟨q, hq, (blockEquiv_fst_eq_iff hg x _).mpr hxq⟩
  · intro hC x hx
    obtain ⟨q, hq, hxq⟩ := hC x hx
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq,
      (blockEquiv_fst_eq_iff hg x _).mp hxq⟩

/-- Arithmetic bounds for the non-divisible regime `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`. -/
theorem not_dvd_bounds {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) :
    let g := Nat.gcd n k
    let m := n / g
    let r := k / g
    0 < g ∧ g ∣ n ∧ g ∣ k ∧ 2 ≤ r ∧ 2 * r < m ∧ 5 ≤ m ∧
      (n - k) / g = m - r := by
  intro g m r
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have h2lt : 2 * k < n := by
    rcases eq_or_lt_of_le h2k with h | h
    · exfalso; exact hndvd ⟨2, by linarith⟩
    · exact h
  have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hk1 hgk) hg_pos
  have hr2 : 2 ≤ r := by
    by_contra! hlt
    have hreq : r = 1 := by omega
    have hkg : k = g := by simpa [r, hreq] using (Nat.div_mul_cancel hgk).symm
    exact hndvd (hkg ▸ hg)
  have h2r : 2 * r < m := by
    refine Nat.lt_of_mul_lt_mul_right (a := g) ?_
    calc
      2 * r * g = 2 * (r * g) := by ring
      _ = 2 * k := by rw [Nat.div_mul_cancel hgk]
      _ < n := h2lt
      _ = m * g := (Nat.div_mul_cancel hg).symm
  have hsub_div : (n - k) / g = m - r := by
    have hm_mul : (m - r) * g = n - k := by
      rw [Nat.sub_mul, Nat.div_mul_cancel hg, Nat.div_mul_cancel hgk]
    exact Nat.div_eq_of_eq_mul_left hg_pos hm_mul.symm
  exact ⟨hg_pos, hg, hgk, hr2, h2r, by omega, hsub_div⟩

/-- A set `C` meets `gBlock n g u` iff `u` lies in the image of `C` under block projection. -/
theorem not_disjoint_gBlock_iff_mem_image {n g : ℕ} [NeZero n] (hg : g ∣ n)
    (C : Finset (ZMod n)) {u : ℕ} (hum : u < n / g) :
    ¬ Disjoint C (gBlock n g (u : ZMod (n / g))) ↔
      u ∈ C.image (fun x ↦ (blockEquiv n g hg x).1.val) := by
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨x, hxC, hxu⟩
    have hx_eq := (blockEquiv_fst_eq_iff hg x _).mpr hxu
    refine Finset.mem_image.mpr ⟨x, hxC, ?_⟩
    rw [hx_eq, ZMod.val_natCast_of_lt hum]
  · intro hu
    obtain ⟨x, hxC, hxu⟩ := Finset.mem_image.mp hu
    refine ⟨x, hxC, (blockEquiv_fst_eq_iff hg x _).mp ?_⟩
    rw [← hxu, ZMod.natCast_zmod_val]

/-- Fiber partition identity for real-valued sums over a `Finset`. -/
theorem sum_Icc_filter_fiber {α ι : Type*} [DecidableEq ι] (S : Finset α)
    (T : Finset ι) (f : α → ι) (hf : ∀ a ∈ S, f a ∈ T) (w : α → ℝ) :
    ∑ a ∈ S, w a = ∑ t ∈ T, ∑ a ∈ S.filter (fun a ↦ f a = t), w a := by
  symm
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro t _ ht; simp [Ne.symm ht]
  · intro hnot; exact absurd (hf a ha) hnot

end Papers.arxiv_2501_07269
