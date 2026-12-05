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

public import Papers.arxiv_2506_20556.KeyLemma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Key Weight Theorem and Inductive Reduction for `Γ(n, 1, n - 3)`

Comparison of `#ℱ₂` and `#ℱ₁`, the key maximum-weight theorem for `{0}` at `n ≥ 11`, and the
inductive reduction to `n - 1` (Philipp Heering, arXiv:2506.20556v1):

1. **Comparison of `#ℱ₂` and `#ℱ₁`**: weight-case analysis for `n = 9` (`#ℱ₂ ≤ #ℱ₁ + 7`),
   `n = 10` (`#ℱ₂ ≤ #ℱ₁`), and `n ≥ 11` (`#ℱ₂ < #ℱ₁` when `{0}` does not attain full lower
   weight `(n - 1).choose 3`).
2. **Key lemma and inductive bound**: for `n ≥ 11`, every left-shifted maximum independent set
   `ℱ` of `twoFlagGraph (Fin n) 1 (n - 3)` satisfies `lowerWeight ℱ {0} = (n - 1).choose 3`
   (`TwoFlag.lowerWeight_singleton_zero_eq_of_isLeftShifted_indepNum`, whereas `n = 9, 10` admit
   left-shifted independent sets of size `n.choose 4 + 42` where `{0}` does not attain
   `(n - 1).choose 3`), yielding the inductive step
   `(twoFlagGraph (Fin n) 1 (n - 3)).indepNum ≤
     (n - 1).choose 3 + (twoFlagGraph (Fin (n - 1)) 1 (n - 4)).indepNum`
   for `n ≥ 11` (`indepNum_twoFlagGraph_one_sub_three_le_step`).

## Main declarations

- **Comparison of `#ℱ₂` and `#ℱ₁`**:
  `TwoFlag.card_filter_zero_notMem_le_card_notMem_add_seven_of_nine`,
  `TwoFlag.card_filter_zero_notMem_le_card_notMem_of_ten`,
  `TwoFlag.card_filter_zero_notMem_lt_card_notMem_of_eleven_le`.
- **Key lemma & inductive step**:
  `TwoFlag.lowerWeight_singleton_zero_eq_of_isLeftShifted_indepNum`,
  `TwoFlag.exists_isLeftShifted_lowerWeight_singleton_zero_lt_of_nine_ten`,
  `TwoFlag.card_le_choose_add_indepNum_add_sdiff`,
  `indepNum_twoFlagGraph_one_sub_three_le_step`,
  `indepNum_twoFlagGraph_one_sub_three_le_of_ten_le`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 5, `\label{L: key for the proof}` (Lemma 5.4, lines 558–628) and Remark (line 564):
  `TwoFlag.card_filter_zero_notMem_lt_card_notMem_of_eleven_le`,
  `TwoFlag.lowerWeight_singleton_zero_eq_of_isLeftShifted_indepNum`, and
  `TwoFlag.exists_isLeftShifted_lowerWeight_singleton_zero_lt_of_nine_ten`.
- Section 5, Corollary 5.5 (lines 636–651): `TwoFlag.card_le_choose_add_indepNum_add_sdiff`,
  `indepNum_twoFlagGraph_one_sub_three_le_step`, and
  `indepNum_twoFlagGraph_one_sub_three_le_of_ten_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

/-! ### 1. Comparison of `#ℱ₂` and `#ℱ₁` for `n = 9`, `n = 10`, and `n ≥ 11` -/

section CompareF1F2

private lemma card_filter_zero_notMem_le_sum_upperWeight
    {V : Type*} [DecidableEq V] {b : ℕ} (z₀ : V)
    (ℱ : Finset (TwoFlag V 1 b)) :
    #(ℱ.filter fun f ↦ z₀ ∉ f.upper) ≤
      ∑ B ∈ (ℱ.filter fun f ↦ z₀ ∉ f.upper).image TwoFlag.upper,
        TwoFlag.upperWeight ℱ B := by
  let ℱ₂ := ℱ.filter fun f ↦ z₀ ∉ f.upper
  have hpart : ℱ₂ = (ℱ₂.image TwoFlag.upper).biUnion
      (fun B ↦ ℱ₂.filter fun f ↦ f.upper = B) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hf ↦ ⟨f.upper, ⟨f, hf, rfl⟩, hf, rfl⟩,
      by rintro ⟨B, _, hf, _⟩; exact hf⟩
  have hpw : Set.PairwiseDisjoint ((ℱ₂.image TwoFlag.upper : Finset (Finset V)) : Set _)
      (fun B ↦ ℱ₂.filter fun f ↦ f.upper = B) := by
    intro B₁ _ B₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    exact (Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2
  calc #ℱ₂
    _ = #((ℱ₂.image TwoFlag.upper).biUnion (fun B ↦ ℱ₂.filter fun f ↦ f.upper = B)) := by
        rw [← hpart]
    _ = ∑ B ∈ ℱ₂.image TwoFlag.upper, #(ℱ₂.filter fun f ↦ f.upper = B) :=
        Finset.card_biUnion hpw
    _ ≤ ∑ B ∈ ℱ₂.image TwoFlag.upper, TwoFlag.upperWeight ℱ B := by
        refine Finset.sum_le_sum fun B _ ↦ ?_
        rw [TwoFlag.upperWeight_def]
        exact Finset.card_le_card fun f hf ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1, (Finset.mem_filter.mp hf).2⟩

private lemma exists_two_max_upper_compl_two {n : ℕ} [NeZero n] (h9 : 9 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    (hls : TwoFlag.IsLeftShifted ℱ)
    {ℬ : Finset (Finset (Fin n))}
    (hℬ_sub : ℬ ⊆ (ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper).image TwoFlag.upper)
    (hℬ_max : ∀ B ∈ ℬ, TwoFlag.upperWeight ℱ B = n - 3)
    (hℬ_two : 2 ≤ #ℬ) :
    ∃ B₁ B₂ : Finset (Fin n),
      B₁.card = n - 3 ∧ B₂.card = n - 3 ∧
      TwoFlag.upperWeight ℱ B₁ = n - 3 ∧ TwoFlag.upperWeight ℱ B₂ = n - 3 ∧
      #(Finset.univ \ (B₁ ∪ B₂)) = 2 ∧
      ({(0 : Fin n)} : Finset (Fin n)) ⊆ Finset.univ \ (B₁ ∪ B₂) := by
  obtain ⟨B₁, hB₁, B₂, hB₂, hB_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < #ℬ)
  obtain ⟨f₁, hf₁, hf₁u⟩ := Finset.mem_image.mp (hℬ_sub hB₁)
  obtain ⟨f₂, hf₂, hf₂u⟩ := Finset.mem_image.mp (hℬ_sub hB₂)
  obtain ⟨hf₁ℱ, hf₁0⟩ := Finset.mem_filter.mp hf₁
  obtain ⟨hf₂ℱ, hf₂0⟩ := Finset.mem_filter.mp hf₂
  have h0_not : (0 : Fin n) ∉ B₁ ∪ B₂ := by
    rw [← hf₁u, ← hf₂u, Finset.mem_union, not_or]
    exact ⟨hf₁0, hf₂0⟩
  have hunion_ne : B₁ ∪ B₂ ≠ Finset.univ.erase 0 := by
    rw [← hf₁u, ← hf₂u]
    exact TwoFlag.not_union_upper_eq_erase_zero_of_isLeftShifted h9 hind hls hf₁ℱ hf₁0 hf₂ℱ hf₂0
  have hB₁_card : B₁.card = n - 3 := hf₁u ▸ f₁.card_upper
  have hB₂_card : B₂.card = n - 3 := hf₂u ▸ f₂.card_upper
  have hsub_erase : B₁ ∪ B₂ ⊆ Finset.univ.erase 0 :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, h0_not⟩
  have hlt_erase : #(B₁ ∪ B₂) < n - 1 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_erase, hunion_ne⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hlt
    exact hlt
  have hgt_B₁ : n - 3 < #(B₁ ∪ B₂) := by
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦ by
        have hsub21 : B₂ ⊆ B₁ := fun x hx ↦
          (show B₁ ∪ B₂ = B₁ from h.symm) ▸ Finset.mem_union_right B₁ hx
        exact hB_ne (Finset.eq_of_subset_of_card_le hsub21 (by rw [hB₂_card, hB₁_card])).symm⟩)
    rwa [hB₁_card] at hlt
  have hcompl_card : #(Finset.univ \ (B₁ ∪ B₂)) = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨B₁, B₂, hB₁_card, hB₂_card, hℬ_max B₁ hB₁, hℬ_max B₂ hB₂, hcompl_card,
    Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_not⟩)⟩

private lemma exists_star_center_mem_of_four_le {n : ℕ} [NeZero n] (h9 : 9 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    (hls : TwoFlag.IsLeftShifted ℱ)
    {ℬ : Finset (Finset (Fin n))}
    (hℬ_sub : ℬ ⊆ (ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper).image TwoFlag.upper)
    (hℬ_four : 4 ≤ #ℬ) :
    ∃ (c : Fin n) (X : Finset (Fin n)),
      (0 : Fin n) ≠ c ∧ (0 : Fin n) ∉ X ∧ c ∉ X ∧ #X = #ℬ ∧
      ∀ x ∈ X, Finset.univ \ {(0 : Fin n), c, x} ∈ ℬ := by
  let U₀ : Finset (Fin n) := Finset.univ.erase 0
  let comp : Finset (Fin n) → Finset (Fin n) := fun B ↦ U₀ \ B
  have hcomp_inj : Set.InjOn comp (ℬ : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp (hℬ_sub hB₁)
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp (hℬ_sub hB₂)
    have hf₁0 : (0 : Fin n) ∉ f₁.upper := (Finset.mem_filter.mp hf₁).2
    have hf₂0 : (0 : Fin n) ∉ f₂.upper := (Finset.mem_filter.mp hf₂).2
    ext x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hf₁0, hf₂0]
    · have hmem := Finset.ext_iff.mp heq x
      simp only [comp, U₀, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ] at hmem
      tauto
  let 𝒞 := ℬ.image comp
  have hsz : (𝒞 : Set (Finset (Fin n))).Sized 2 := by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (hℬ_sub hB)
    have hf0 : (0 : Fin n) ∉ f.upper := (Finset.mem_filter.mp hf).2
    have hsub : f.upper ⊆ U₀ := Finset.subset_erase.mpr ⟨Finset.subset_univ _, hf0⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, f.card_upper]
    omega
  have hint : (𝒞 : Set (Finset (Fin n))).Intersecting := by
    intro C₁ hC₁ C₂ hC₂ hdisj
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hC₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp (hℬ_sub hB₁)
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp (hℬ_sub hB₂)
    obtain ⟨hf₁ℱ, hf₁0⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨hf₂ℱ, hf₂0⟩ := Finset.mem_filter.mp hf₂
    apply TwoFlag.not_union_upper_eq_erase_zero_of_isLeftShifted h9 hind hls hf₁ℱ hf₁0 hf₂ℱ hf₂0
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (hx₁ | hx₂)
      · exact fun hx0 ↦ hf₁0 (hx0 ▸ hx₁)
      · exact fun hx0 ↦ hf₂0 (hx0 ▸ hx₂)
    · intro hx0
      by_contra hnot
      rw [not_or] at hnot
      have hc₁ : x ∈ comp f₁.upper := by simp [comp, U₀, hx0, hnot.1]
      have hc₂ : x ∈ comp f₂.upper := by simp [comp, U₀, hx0, hnot.2]
      exact Finset.disjoint_left.mp hdisj hc₁ hc₂
  have h𝒞_card : #𝒞 = #ℬ := Finset.card_image_of_injOn hcomp_inj
  rcases card_le_three_or_isStar_of_sized_two_intersecting hsz hint with hle3 | ⟨c, hstar⟩
  · omega
  · have hc_mem : ∀ C ∈ 𝒞, c ∈ C := hstar
    have hC_eq : ∀ C ∈ 𝒞, ∃ x : Fin n, x ≠ 0 ∧ x ≠ c ∧ C = {c, x} := by
      intro C hC
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
      have hC2 : (comp B).card = 2 := hsz hC
      have hcC : c ∈ comp B := hc_mem _ hC
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hcC, hC2])
      have hx_er : x ∈ (comp B).erase c := hx ▸ Finset.mem_singleton_self x
      have hxc : x ≠ c := Finset.ne_of_mem_erase hx_er
      have hx0 : x ≠ 0 :=
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx_er)).1).1
      refine ⟨x, hx0, hxc, ?_⟩
      calc comp B = insert c ((comp B).erase c) := (Finset.insert_erase hcC).symm
        _ = {c, x} := by rw [hx]
    have hc0 : c ≠ 0 := by
      obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < #𝒞)
      obtain ⟨B, _, hBC⟩ := Finset.mem_image.mp hC
      have hcC : c ∈ comp B := hBC ▸ hc_mem C hC
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcC).1).1
    let X' := 𝒞.biUnion (fun C ↦ C.erase c)
    have hX'_card : #X' = #𝒞 := by
      have hpw : (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint (fun C ↦ C.erase c) := by
        intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨x₁, _, hx₁c, rfl⟩ := hC_eq C₁ hC₁
        obtain ⟨x₂, _, hx₂c, rfl⟩ := hC_eq C₂ hC₂
        have her₁ : ({c, x₁} : Finset (Fin n)).erase c = {x₁} := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hx₁c, Or.inr h⟩⟩
        have her₂ : ({c, x₂} : Finset (Fin n)).erase c = {x₂} := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hx₂c, Or.inr h⟩⟩
        change Disjoint (({c, x₁} : Finset (Fin n)).erase c) (({c, x₂} : Finset (Fin n)).erase c)
        rw [her₁, her₂, Finset.disjoint_singleton]
        intro hx12
        apply hne
        rw [hx12]
      rw [Finset.card_biUnion hpw]
      calc ∑ C ∈ 𝒞, #(C.erase c)
        _ = ∑ _C ∈ 𝒞, 1 := Finset.sum_congr rfl fun C hC ↦ by
            rw [Finset.card_erase_of_mem (hc_mem C hC), hsz hC]
        _ = #𝒞 := by simp
    refine ⟨c, X', hc0.symm, ?_, ?_, hX'_card.trans h𝒞_card, ?_⟩
    · simp only [X', Finset.mem_biUnion, Finset.mem_erase, not_exists, not_and]
      intro C hC h0c h0C
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hC
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h0C).1).1 rfl
    · simp only [X', Finset.mem_biUnion, Finset.mem_erase, not_exists, not_and]
      intro _ _ hcc _
      exact hcc rfl
    · intro x hxX'
      obtain ⟨C, hC, hx_er⟩ := Finset.mem_biUnion.mp hxX'
      obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp hC
      obtain ⟨y, _, hyc, hCy⟩ := hC_eq C hC
      have hxy : x = y := by
        rw [hCy] at hx_er
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx_er
        rcases hx_er with ⟨hxc, rfl | rfl⟩
        · exact False.elim (hxc rfl)
        · rfl
      subst hxy
      have hB_eq : B = Finset.univ \ {(0 : Fin n), c, x} := by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (hℬ_sub hB)
        have hf0 : (0 : Fin n) ∉ f.upper := (Finset.mem_filter.mp hf).2
        have hcomp_eq : U₀ \ f.upper = {c, x} := hBC.trans hCy
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · intro hzf
          refine ⟨fun hz0 ↦ hf0 (hz0 ▸ hzf), ?_, ?_⟩
          · intro hzc
            have hc_mem' : z ∈ U₀ \ f.upper := by
              rw [hcomp_eq, hzc]; exact Finset.mem_insert_self c _
            exact (Finset.mem_sdiff.mp hc_mem').2 hzf
          · intro hzx
            have hx_mem' : z ∈ U₀ \ f.upper := by
              rw [hcomp_eq, hzx]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
            exact (Finset.mem_sdiff.mp hx_mem').2 hzf
        · rintro ⟨hz0, hzc, hzx⟩
          by_contra hzf
          have hz_comp : z ∈ {c, x} := hcomp_eq ▸
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩, hzf⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_comp
          rcases hz_comp with rfl | rfl
          · exact hzc rfl
          · exact hzx rfl
      rw [← hB_eq]
      exact hB

private lemma exists_star_center_of_four_le {n : ℕ} [NeZero n] (h9 : 9 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    (hls : TwoFlag.IsLeftShifted ℱ)
    {ℬ : Finset (Finset (Fin n))}
    (hℬ_sub : ℬ ⊆ (ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper).image TwoFlag.upper)
    (hℬ_max : ∀ B ∈ ℬ, TwoFlag.upperWeight ℱ B = n - 3)
    (hℬ_four : 4 ≤ #ℬ) :
    ∃ (c : Fin n) (X : Finset (Fin n)),
      (0 : Fin n) ≠ c ∧ (0 : Fin n) ∉ X ∧ c ∉ X ∧ 4 ≤ #X ∧
      ∀ x ∈ X, TwoFlag.upperWeight ℱ (Finset.univ \ {(0 : Fin n), c, x}) = n - 3 := by
  obtain ⟨c, X, hc0, h0X, hcX, hXc, hXmem⟩ :=
    exists_star_center_mem_of_four_le h9 hind hls hℬ_sub hℬ_four
  exact ⟨c, X, hc0, h0X, hcX, by omega, fun x hx ↦ hℬ_max _ (hXmem x hx)⟩

private lemma upperWeight_eq_or_le_sub_six_fin {n : ℕ} (h7 : 7 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hmax : Maximal (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    {B : Finset (Fin n)} (hB : B.card = n - 3) :
    TwoFlag.upperWeight ℱ B = n - 3 ∨ TwoFlag.upperWeight ℱ B ≤ n - 6 := by
  have hnb3 : n - 3 = Fintype.card (Fin n) - 3 := by rw [Fintype.card_fin]
  have h : ∀ (b : ℕ) (hb : n - 3 = b),
      (∀ (ℱ' : Finset (TwoFlag (Fin n) 1 b))
        (hmax' : Maximal (twoFlagGraph (Fin n) 1 b).IsIndepSet
          (ℱ' : Set (TwoFlag (Fin n) 1 b)))
        (hB' : B.card = b),
        TwoFlag.upperWeight ℱ' B = b ∨ TwoFlag.upperWeight ℱ' B ≤ b - 3) →
      TwoFlag.upperWeight ℱ B = n - 3 ∨ TwoFlag.upperWeight ℱ B ≤ n - 6 := by
    rintro _ rfl H
    have hsub : n - 3 - 3 = n - 6 := by omega
    rw [hsub] at H
    exact H ℱ hmax hB
  exact h (Fintype.card (Fin n) - 3) hnb3 fun ℱ' hmax' hB' ↦ by
    have hres := TwoFlag.upperWeight_eq_or_le_sub_six (by rw [Fintype.card_fin]; omega) hmax' hB'
    have hsub : Fintype.card (Fin n) - 3 - 3 = Fintype.card (Fin n) - 6 := by
      rw [Fintype.card_fin]; omega
    rwa [← hsub] at hres

/-- Comparison of `#ℱ₂` and `#ℱ₁` at `n = 9`: in a maximal left-shifted independent set `ℱ` of
`twoFlagGraph (Fin 9) 1 6` where `{0}` does not attain full lower weight `8.choose 3`, the
number of flags in `ℱ` avoiding `0` in their upper set exceeds the number of missing flags
over `{0}` by at most `7`. -/
theorem TwoFlag.card_filter_zero_notMem_le_card_notMem_add_seven_of_nine
    {ℱ : Finset (TwoFlag (Fin 9) 1 (9 - 3))}
    (hmax : Maximal (twoFlagGraph (Fin 9) 1 (9 - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin 9) 1 (9 - 3))))
    (hls : TwoFlag.IsLeftShifted ℱ)
    (hlt : TwoFlag.lowerWeight ℱ {(0 : Fin 9)} < (9 - 1).choose 3) :
    #(ℱ.filter fun f ↦ (0 : Fin 9) ∉ f.upper) ≤
      #(Finset.univ.filter fun f : TwoFlag (Fin 9) 1 (9 - 3) ↦
        f.lower = {(0 : Fin 9)} ∧ f ∉ ℱ) + 7 := by
  let ℱ₂ := ℱ.filter fun f ↦ (0 : Fin 9) ∉ f.upper
  let ℱ₁ := Finset.univ.filter fun f : TwoFlag (Fin 9) 1 (9 - 3) ↦
    f.lower = {(0 : Fin 9)} ∧ f ∉ ℱ
  change #ℱ₂ ≤ #ℱ₁ + 7
  have h10 : 10 ≤ #ℱ₁ := by
    have h := TwoFlag.le_card_notMem_of_lowerWeight_lt (by decide) hmax
      (Finset.card_singleton (0 : Fin 9)) hlt
    simp only [Fintype.card_fin] at h
    have hc : (9 - 4).choose 2 = 10 := by decide
    rw [hc] at h
    exact h
  by_cases hle6 : #ℱ₂ ≤ 6
  · omega
  · have hgt6 : 9 - 3 < #(ℱ.filter fun f ↦ (0 : Fin 9) ∉ f.upper) := by
      dsimp only [ℱ₂] at hle6
      omega
    obtain ⟨f₁, hf₁, f₂, hf₂, _, _, hf₁l, hf₂l, hcompl⟩ :=
      TwoFlag.exists_two_flags_compl_two_of_isLeftShifted (by decide) hls hgt6
    have h0sub : ({(0 : Fin 9)} : Finset (Fin 9)) ⊆ Finset.univ \ (f₁.upper ∪ f₂.upper) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_union, not_or]
        exact ⟨(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2⟩⟩)
    have h14 : 14 ≤ #ℱ₁ := by
      have h := TwoFlag.le_card_notMem_of_eq_lower_card_compl_two (by decide) hmax.prop
        (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 (hf₁l.trans hf₂l.symm)
        hcompl h0sub (Finset.card_singleton _)
      simp only [Fintype.card_fin] at h
      have hc : (9 - 5) * (9 - 4) - (9 - 5).choose 2 = 14 := by decide
      rw [hc] at h
      exact h
    let ℬ₂ := ℱ₂.image TwoFlag.upper
    have hℬ₂_le : #ℬ₂ ≤ 7 :=
      TwoFlag.card_image_upper_filter_zero_notMem_le (by decide) hmax.prop hls
    let ℬ_max := ℬ₂.filter fun B ↦ TwoFlag.upperWeight ℱ B = 6
    have hw_other : ∀ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B ≤ 3 := by
      intro B hB
      obtain ⟨hB₂, hnot⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB₂
      have hne6 : TwoFlag.upperWeight ℱ f.upper ≠ 6 := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨hB₂, h⟩)
      rcases upperWeight_eq_or_le_sub_six_fin (by decide) hmax f.card_upper with h6 | hle3
      · exact False.elim (hne6 h6)
      · exact hle3
    have hℱ₂_le : #ℱ₂ ≤ #ℬ_max * 6 + (#ℬ₂ - #ℬ_max) * 3 := by
      have hs1 : ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B = #ℬ_max * 6 := by
        rw [Finset.sum_congr rfl fun B hB ↦ (Finset.mem_filter.mp hB).2, Finset.sum_const,
          smul_eq_mul]
      have hs2 : ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B ≤ (#ℬ₂ - #ℬ_max) * 3 := by
        calc ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B
          _ ≤ ∑ _B ∈ ℬ₂ \ ℬ_max, 3 := Finset.sum_le_sum hw_other
          _ = #(ℬ₂ \ ℬ_max) * 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ = (#ℬ₂ - #ℬ_max) * 3 := by
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      calc #ℱ₂
        _ ≤ ∑ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B :=
            card_filter_zero_notMem_le_sum_upperWeight (0 : Fin 9) ℱ
        _ = ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B + ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B :=
            (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
        _ = ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B + ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B :=
            add_comm _ _
        _ ≤ #ℬ_max * 6 + (#ℬ₂ - #ℬ_max) * 3 := Nat.add_le_add (le_of_eq hs1) hs2
    have hℬ_max_le : #ℬ_max ≤ #ℬ₂ := Finset.card_filter_le _ _
    rcases Nat.lt_trichotomy #ℬ_max 1 with h0 | h1 | hgt1
    · omega
    · obtain ⟨B₁, hB₁⟩ := Finset.card_eq_one.mp h1
      have hB₁_mem : B₁ ∈ ℬ_max := hB₁ ▸ Finset.mem_singleton_self B₁
      obtain ⟨B₁_in, hw₁⟩ := Finset.mem_filter.mp hB₁_mem
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp B₁_in
      have h20 : 20 ≤ #ℱ₁ := by
        have h := TwoFlag.le_card_notMem_of_max_upperWeight (by decide) hmax.prop
          f.card_upper hw₁
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩))
          (Finset.card_singleton _)
        simp only [Fintype.card_fin] at h
        have hc : (9 - 3).choose 3 = 20 := by decide
        rw [hc] at h
        exact h
      omega
    · by_cases hle3 : #ℬ_max ≤ 3
      · have htwo : 2 ≤ #ℬ_max := by omega
        obtain ⟨B₁, B₂, hB₁c, hB₂c, hw₁, hw₂, hcomp, h0s⟩ :=
          exists_two_max_upper_compl_two (by decide) hmax.prop hls
            (Finset.filter_subset _ _) (fun B hB ↦ (Finset.mem_filter.mp hB).2)
            (by dsimp only [ℬ_max] at htwo; exact htwo)
        have h30 : 30 ≤ #ℱ₁ := by
          have h := TwoFlag.le_card_notMem_of_two_max_upperWeight (by decide) hmax.prop
            hB₁c hB₂c hw₁ hw₂ hcomp h0s (Finset.card_singleton _)
          simp only [Fintype.card_fin] at h
          have hc : 2 * (9 - 3).choose 3 - (9 - 4).choose 3 = 30 := by decide
          rw [hc] at h
          exact h
        omega
      · have hfour : 4 ≤ #ℬ_max := by omega
        obtain ⟨c, X, hc0, h0X, hcX, hX4, hwX⟩ :=
          exists_star_center_of_four_le (by decide) hmax.prop hls
            (Finset.filter_subset _ _) (fun B hB ↦ (Finset.mem_filter.mp hB).2)
            (by dsimp only [ℬ_max] at hfour; exact hfour)
        have h35 : 35 ≤ #ℱ₁ := by
          have h := TwoFlag.le_card_notMem_of_star_max_upperWeight (by decide) hmax.prop
            hc0 h0X hcX hwX hX4
          simp only [Fintype.card_fin] at h
          have hc : (9 - 2).choose 3 = 35 := by decide
          rw [hc] at h
          exact h
        omega

private lemma card_filter_zero_notMem_le_card_notMem_of_ten_no_max
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 10) (z₀ : V)
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))}
    (hmax : Maximal (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hℬ₂_le : #((ℱ.filter fun f ↦ z₀ ∉ f.upper).image TwoFlag.upper) ≤ 8)
    (h20 : 20 ≤ #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦
      f.lower = {z₀} ∧ f ∉ ℱ))
    (hnomax : ∀ B ∈ (ℱ.filter fun f ↦ z₀ ∉ f.upper).image TwoFlag.upper,
      TwoFlag.upperWeight ℱ B ≠ 7)
    (hstar : ∀ {ℬ : Finset (Finset V)},
      ℬ ⊆ (ℱ.filter fun f ↦ z₀ ∉ f.upper).image TwoFlag.upper → 4 ≤ #ℬ →
      ∃ c : V, ∃ X : Finset V, z₀ ≠ c ∧ z₀ ∉ X ∧ c ∉ X ∧ #X = #ℬ ∧
        ∀ x ∈ X, Finset.univ \ {z₀, c, x} ∈ ℬ) :
    #(ℱ.filter fun f ↦ z₀ ∉ f.upper) ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦
        f.lower = {z₀} ∧ f ∉ ℱ) := by
  let ℱ₂ := ℱ.filter fun f ↦ z₀ ∉ f.upper
  let ℱ₁ := Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦
    f.lower = {z₀} ∧ f ∉ ℱ
  change #ℱ₂ ≤ #ℱ₁
  let ℬ₂ := ℱ₂.image TwoFlag.upper
  by_cases hex4 : ∃ B ∈ ℬ₂, 4 ≤ TwoFlag.upperWeight ℱ B
  · obtain ⟨B', hB'₂, hwB'⟩ := hex4
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hB'₂
    have h34 : 34 ≤ #ℱ₁ := by
      have h := TwoFlag.le_card_notMem_of_disjoint_lower_upper (by omega) hmax.prop
        f.card_upper
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩))
        (Finset.card_singleton z₀)
      have hle_c : (10 - TwoFlag.upperWeight ℱ f.upper - 3).choose 3 ≤ 1 := by
        have hsub_le : 10 - TwoFlag.upperWeight ℱ f.upper - 3 ≤ 3 := by omega
        have hc := Nat.choose_le_choose 3 hsub_le
        have hc3 : (3 : ℕ).choose 3 = 1 := by decide
        omega
      have hc7 : (10 - 3).choose 3 = 35 := by decide
      simp only [hV, hc7] at h
      change 35 - (10 - TwoFlag.upperWeight ℱ f.upper - 3).choose 3 ≤ #ℱ₁ at h
      omega
    have hw_other : ∀ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B ≤ 4 := by
      intro B hB
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hB
      rcases TwoFlag.upperWeight_eq_or_le_sub_six (by omega) hmax g.card_upper with h7 | hle4
      · simp only [hV] at h7
        exact False.elim (hnomax g.upper hB h7)
      · simp only [hV] at hle4
        exact hle4
    have hℱ₂_le : #ℱ₂ ≤ #ℬ₂ * 4 := by
      calc #ℱ₂
        _ ≤ ∑ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B :=
            card_filter_zero_notMem_le_sum_upperWeight z₀ ℱ
        _ ≤ ∑ _B ∈ ℬ₂, 4 := Finset.sum_le_sum hw_other
        _ = #ℬ₂ * 4 := by rw [Finset.sum_const, smul_eq_mul]
    have hℬ₂_le' : #ℬ₂ ≤ 8 := hℬ₂_le
    dsimp only [ℱ₂, ℱ₁] at *
    omega
  · push Not at hex4
    have hℱ₂_le_mul : #ℱ₂ ≤ #ℬ₂ * 3 := by
      calc #ℱ₂
        _ ≤ ∑ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B :=
            card_filter_zero_notMem_le_sum_upperWeight z₀ ℱ
        _ ≤ ∑ _B ∈ ℬ₂, 3 := Finset.sum_le_sum fun B hB ↦ by have := hex4 B hB; omega
        _ = #ℬ₂ * 3 := by rw [Finset.sum_const, smul_eq_mul]
    by_cases hℬ₂_le6 : #ℬ₂ ≤ 6
    · dsimp only [ℱ₂, ℱ₁] at *
      omega
    · have hℬ₂_four : 4 ≤ #(ℱ₂.image TwoFlag.upper) := by
        dsimp only [ℬ₂] at hℬ₂_le6
        omega
      obtain ⟨c, X, hc0, h0X, hcX, hXc, hXmem⟩ := hstar (Finset.Subset.refl _) hℬ₂_four
      have hchoose : ∀ x ∈ X, ∃ f ∈ ℱ₂, f.upper = Finset.univ \ {z₀, c, x} := by
        intro x hx
        obtain ⟨f, hf, hfu⟩ := Finset.mem_image.mp (hXmem x hx)
        exact ⟨f, hf, hfu⟩
      choose fx hfx_mem hfx_u using hchoose
      have hlower_elem : ∀ (x : V) (hx : x ∈ X),
          ∃ y : V, (fx x hx).lower = {y} ∧ y ≠ z₀ ∧ y ≠ c ∧ y ≠ x := by
        intro x hx
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (fx x hx).card_lower
        have hy_mem : y ∈ (fx x hx).upper :=
          (fx x hx).lower_subset_upper (hy ▸ Finset.mem_singleton_self y)
        rw [hfx_u x hx] at hy_mem
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hy_mem
        exact ⟨y, hy, hy_mem.1, hy_mem.2.1, hy_mem.2.2⟩
      have hblock : ∀ (x : V) (hx : x ∈ X) (y : V),
          (fx x hx).lower = {y} →
          ∀ g : TwoFlag V 1 (Fintype.card V - 3),
            g.lower = {z₀} → {z₀, c, x} ⊆ g.upper → y ∉ g.upper → g ∈ ℱ₁ := by
        intro x hx y hyl g hgl hg_sub hyg
        have hfℱ : fx x hx ∈ ℱ := (Finset.mem_filter.mp (hfx_mem x hx)).1
        have hf0 : z₀ ∉ (fx x hx).upper := (Finset.mem_filter.mp (hfx_mem x hx)).2
        have hy0 : y ≠ z₀ := fun h ↦ hf0
          ((fx x hx).lower_subset_upper (by rw [hyl, h]; exact Finset.mem_singleton_self z₀))
        have hne : fx x hx ≠ g := fun h ↦ hf0
          (by rw [h]; exact g.lower_subset_upper (by rw [hgl]; exact Finset.mem_singleton_self z₀))
        have hadj : (twoFlagGraph V 1 (Fintype.card V - 3)).Adj (fx x hx) g := by
          refine (twoFlagGraph_adj (fx x hx) g).mpr
            ⟨hne, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_⟩
          · rw [hyl, hgl, Finset.disjoint_singleton]
            exact hy0
          · rw [hyl, Finset.disjoint_singleton_left]
            exact hyg
          · rw [hgl, Finset.disjoint_singleton_right]
            exact hf0
          · ext z
            simp only [Set.mem_univ, iff_true, Set.mem_union,
              Finset.mem_coe, hfx_u x hx, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            by_cases hz : z = z₀ ∨ z = c ∨ z = x
            · rcases hz with rfl | rfl | rfl <;>
                exact Or.inr (hg_sub (by simp))
            · push Not at hz
              exact Or.inl hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl, fun hgℱ ↦ ?_⟩
        exact hmax.prop hfℱ hgℱ hne hadj
      have h7eq : Fintype.card V - 3 = 7 := by omega
      let castFlag : TwoFlag V 1 7 → TwoFlag V 1 (Fintype.card V - 3) := fun g ↦
        ⟨g.lower, g.upper, g.card_lower, h7eq.symm ▸ g.card_upper, g.lower_subset_upper⟩
      have hinj_cast : Function.Injective castFlag := by
        intro g₁ g₂ heq
        ext z
        · exact Finset.ext_iff.mp (congrArg TwoFlag.lower heq) z
        · exact Finset.ext_iff.mp (congrArg TwoFlag.upper heq) z
      by_cases hdiff : ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂ ∧
          ∀ (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X), (fx x₁ hx₁).lower ≠ (fx x₂ hx₂).lower
      · obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂, hne_l⟩ := hdiff
        obtain ⟨y₁, hy₁l, hy₁0, hy₁c, hy₁x₁⟩ := hlower_elem x₁ hx₁
        obtain ⟨y₂, hy₂l, hy₂0, hy₂c, hy₂x₂⟩ := hlower_elem x₂ hx₂
        have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hne_l hx₁ hx₂ (by rw [hy₁l, hy₂l, h])
        have hmap_f1 : ∀ g ∈ Finset.univ.filter (fun g : TwoFlag V 1 7 ↦
            g.lower = {z₀} ∧
            (({z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper) ∨
             ({z₀, c, x₂} ⊆ g.upper ∧ y₂ ∉ g.upper))), castFlag g ∈ ℱ₁ := by
          intro g hg
          obtain ⟨_, hgl, hcase⟩ := Finset.mem_filter.mp hg
          rcases hcase with ⟨hs1, hy1⟩ | ⟨hs2, hy2⟩
          · exact hblock x₁ hx₁ y₁ hy₁l (castFlag g) hgl hs1 hy1
          · exact hblock x₂ hx₂ y₂ hy₂l (castFlag g) hgl hs2 hy2
        have h24 : 24 ≤ #ℱ₁ :=
          le_trans (TwoFlag.card_filter_singleton_lower_union_two_distinct_of_card_ten
            hV hc0
            (fun h ↦ h0X (h ▸ hx₁)) (fun h ↦ hcX (h ▸ hx₁))
            (fun h ↦ h0X (h ▸ hx₂)) (fun h ↦ hcX (h ▸ hx₂))
            hx₁₂ hy₁0 hy₁c hy₁x₁ hy₂0 hy₂c hy₂x₂ hy₁₂)
            (Finset.card_le_card_of_injOn castFlag hmap_f1 hinj_cast.injOn)
        have hℬ₂_le' : #ℬ₂ ≤ 8 := hℬ₂_le
        dsimp only [ℱ₂, ℱ₁] at *
        omega
      · push Not at hdiff
        have hX4 : 4 ≤ #X := by
          dsimp only [ℬ₂, ℱ₂] at hℬ₂_le6
          omega
        obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #X)
        obtain ⟨x₂, hx₂_er⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hx₁]; omega : 0 < #(X.erase x₁))
        have hx₁₂ : x₁ ≠ x₂ := (Finset.ne_of_mem_erase hx₂_er).symm
        have hx₂ : x₂ ∈ X := Finset.mem_of_mem_erase hx₂_er
        obtain ⟨x₃, hx₃_er⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hx₂_er, Finset.card_erase_of_mem hx₁]; omega :
            0 < #((X.erase x₁).erase x₂))
        have hx₂₃ : x₂ ≠ x₃ := (Finset.ne_of_mem_erase hx₃_er).symm
        have hx₃_er1 : x₃ ∈ X.erase x₁ := Finset.mem_of_mem_erase hx₃_er
        have hx₁₃ : x₁ ≠ x₃ := (Finset.ne_of_mem_erase hx₃_er1).symm
        have hx₃ : x₃ ∈ X := Finset.mem_of_mem_erase hx₃_er1
        obtain ⟨y, hyl₁, hy0, hyc, hyx₁⟩ := hlower_elem x₁ hx₁
        have hyl₂ : (fx x₂ hx₂).lower = {y} :=
          (hdiff x₁ hx₁ x₂ hx₂ hx₁₂).choose_spec.choose_spec.symm.trans hyl₁
        have hyl₃ : (fx x₃ hx₃).lower = {y} :=
          (hdiff x₁ hx₁ x₃ hx₃ hx₁₃).choose_spec.choose_spec.symm.trans hyl₁
        have hy_notX : y ∉ X := by
          intro hyX
          obtain ⟨z, hzl, _, _, hyz⟩ := hlower_elem y hyX
          have heq_y : {z} = {y} :=
            hzl.symm.trans
              ((hdiff x₁ hx₁ y hyX (fun h ↦ hyx₁ h.symm)).choose_spec.choose_spec.symm.trans hyl₁)
          exact hyz (Finset.singleton_injective heq_y)
        have hyx₂ : y ≠ x₂ := fun h ↦ hy_notX (h ▸ hx₂)
        have hyx₃ : y ≠ x₃ := fun h ↦ hy_notX (h ▸ hx₃)
        have hX_le7 : #X ≤ 7 := by
          have hsubU : X ⊆ Finset.univ \ {z₀, c, y} := by
            intro z hz
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ h0X (h ▸ hz), fun h ↦ hcX (h ▸ hz), fun h ↦ hy_notX (h ▸ hz)⟩
          have hcU : #(Finset.univ \ {z₀, c, y}) = 7 := by
            have hc3 : #({z₀, c, y} : Finset V) = 3 := by
              rw [Finset.card_insert_of_notMem
                    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                        exact ⟨hc0, hy0.symm⟩),
                Finset.card_insert_of_notMem
                    (by simp only [Finset.mem_singleton]
                        exact hyc.symm),
                Finset.card_singleton]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hc3]
          calc #X ≤ #(Finset.univ \ {z₀, c, y}) := Finset.card_le_card hsubU
            _ = 7 := hcU
        have hmap_f1 : ∀ g ∈ Finset.univ.filter (fun g : TwoFlag V 1 7 ↦
            g.lower = {z₀} ∧ {z₀, c} ⊆ g.upper ∧ y ∉ g.upper ∧
            (x₁ ∈ g.upper ∨ x₂ ∈ g.upper ∨ x₃ ∈ g.upper)), castFlag g ∈ ℱ₁ := by
          intro g hg
          obtain ⟨_, hgl, hg0c, hyg, hxs⟩ := Finset.mem_filter.mp hg
          have hsub_of : ∀ x : V, x ∈ g.upper → {z₀, c, x} ⊆ g.upper := by
            intro x hx z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hg0c (by simp)
            · exact hg0c (by simp)
            · exact hx
          rcases hxs with hx1g | hx2g | hx3g
          · exact hblock x₁ hx₁ y hyl₁ (castFlag g) hgl (hsub_of x₁ hx1g) hyg
          · exact hblock x₂ hx₂ y hyl₂ (castFlag g) hgl (hsub_of x₂ hx2g) hyg
          · exact hblock x₃ hx₃ y hyl₃ (castFlag g) hgl (hsub_of x₃ hx3g) hyg
        have h21 : 21 ≤ #ℱ₁ :=
          le_trans (TwoFlag.card_filter_singleton_lower_union_three_same_of_card_ten
            hV hc0
            (fun h ↦ h0X (h ▸ hx₁)) (fun h ↦ hcX (h ▸ hx₁))
            (fun h ↦ h0X (h ▸ hx₂)) (fun h ↦ hcX (h ▸ hx₂))
            (fun h ↦ h0X (h ▸ hx₃)) (fun h ↦ hcX (h ▸ hx₃))
            hx₁₂ hx₁₃ hx₂₃ hy0 hyc hyx₁ hyx₂ hyx₃)
            (Finset.card_le_card_of_injOn castFlag hmap_f1 hinj_cast.injOn)
        have hℬ₂_le7 : #ℬ₂ ≤ 7 := by
          dsimp only [ℬ₂, ℱ₂]
          omega
        dsimp only [ℱ₂, ℱ₁] at *
        omega

/-- Comparison of `#ℱ₂` and `#ℱ₁` at `n = 10`: in a maximal left-shifted independent set `ℱ` of
`twoFlagGraph (Fin 10) 1 7` where `{0}` does not attain full lower weight `9.choose 3`, the
number of flags in `ℱ` avoiding `0` in their upper set is at most the number of missing flags
over `{0}`. -/
theorem TwoFlag.card_filter_zero_notMem_le_card_notMem_of_ten
    {ℱ : Finset (TwoFlag (Fin 10) 1 (10 - 3))}
    (hmax : Maximal (twoFlagGraph (Fin 10) 1 (10 - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin 10) 1 (10 - 3))))
    (hls : TwoFlag.IsLeftShifted ℱ)
    (hlt : TwoFlag.lowerWeight ℱ {(0 : Fin 10)} < (10 - 1).choose 3) :
    #(ℱ.filter fun f ↦ (0 : Fin 10) ∉ f.upper) ≤
      #(Finset.univ.filter fun f : TwoFlag (Fin 10) 1 (10 - 3) ↦
        f.lower = {(0 : Fin 10)} ∧ f ∉ ℱ) := by
  let ℱ₂ := ℱ.filter fun f ↦ (0 : Fin 10) ∉ f.upper
  let ℱ₁ := Finset.univ.filter fun f : TwoFlag (Fin 10) 1 (10 - 3) ↦
    f.lower = {(0 : Fin 10)} ∧ f ∉ ℱ
  change #ℱ₂ ≤ #ℱ₁
  have h15 : 15 ≤ #ℱ₁ := by
    have h := TwoFlag.le_card_notMem_of_lowerWeight_lt (by decide) hmax
      (Finset.card_singleton (0 : Fin 10)) hlt
    simp only [Fintype.card_fin] at h
    have hc : (10 - 4).choose 2 = 15 := by decide
    rw [hc] at h
    exact h
  by_cases hle7 : #ℱ₂ ≤ 7
  · omega
  · have hgt7 : 10 - 3 < #(ℱ.filter fun f ↦ (0 : Fin 10) ∉ f.upper) := by
      dsimp only [ℱ₂] at hle7
      omega
    obtain ⟨f₁, hf₁, f₂, hf₂, _, _, hf₁l, hf₂l, hcompl⟩ :=
      TwoFlag.exists_two_flags_compl_two_of_isLeftShifted (by decide) hls hgt7
    have h0sub : ({(0 : Fin 10)} : Finset (Fin 10)) ⊆ Finset.univ \ (f₁.upper ∪ f₂.upper) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_union, not_or]
        exact ⟨(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2⟩⟩)
    have h20 : 20 ≤ #ℱ₁ := by
      have h := TwoFlag.le_card_notMem_of_eq_lower_card_compl_two (by decide) hmax.prop
        (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 (hf₁l.trans hf₂l.symm)
        hcompl h0sub (Finset.card_singleton _)
      simp only [Fintype.card_fin] at h
      have hc : (10 - 5) * (10 - 4) - (10 - 5).choose 2 = 20 := by decide
      rw [hc] at h
      exact h
    let ℬ₂ := ℱ₂.image TwoFlag.upper
    have hℬ₂_le : #ℬ₂ ≤ 8 :=
      TwoFlag.card_image_upper_filter_zero_notMem_le (by decide) hmax.prop hls
    let ℬ_max := ℬ₂.filter fun B ↦ TwoFlag.upperWeight ℱ B = 7
    have hw_other : ∀ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B ≤ 4 := by
      intro B hB
      obtain ⟨hB₂, hnot⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB₂
      have hne7 : TwoFlag.upperWeight ℱ f.upper ≠ 7 := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨hB₂, h⟩)
      rcases upperWeight_eq_or_le_sub_six_fin (by decide) hmax f.card_upper with h7 | hle4
      · exact False.elim (hne7 h7)
      · exact hle4
    have hℱ₂_le : #ℱ₂ ≤ #ℬ_max * 7 + (#ℬ₂ - #ℬ_max) * 4 := by
      have hs1 : ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B = #ℬ_max * 7 := by
        rw [Finset.sum_congr rfl fun B hB ↦ (Finset.mem_filter.mp hB).2, Finset.sum_const,
          smul_eq_mul]
      have hs2 : ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B ≤ (#ℬ₂ - #ℬ_max) * 4 := by
        calc ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B
          _ ≤ ∑ _B ∈ ℬ₂ \ ℬ_max, 4 := Finset.sum_le_sum hw_other
          _ = #(ℬ₂ \ ℬ_max) * 4 := by rw [Finset.sum_const, smul_eq_mul]
          _ = (#ℬ₂ - #ℬ_max) * 4 := by
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      calc #ℱ₂
        _ ≤ ∑ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B :=
            card_filter_zero_notMem_le_sum_upperWeight (0 : Fin 10) ℱ
        _ = ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B + ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B :=
            (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
        _ = ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B + ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B :=
            add_comm _ _
        _ ≤ #ℬ_max * 7 + (#ℬ₂ - #ℬ_max) * 4 := Nat.add_le_add (le_of_eq hs1) hs2
    have hℬ_max_le : #ℬ_max ≤ #ℬ₂ := Finset.card_filter_le _ _
    rcases Nat.lt_trichotomy #ℬ_max 1 with h0 | h1 | hgt1
    · have hemp : ℬ_max = ∅ := Finset.card_eq_zero.mp (by omega)
      have hnomax : ∀ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B ≠ 7 := fun B hB hw ↦ by
        have : B ∈ ℬ_max := Finset.mem_filter.mpr ⟨hB, hw⟩
        rw [hemp] at this
        exact Finset.notMem_empty B this
      exact card_filter_zero_notMem_le_card_notMem_of_ten_no_max
        (Fintype.card_fin 10) 0 hmax hℬ₂_le h20 hnomax
        (fun hsub h4 ↦ exists_star_center_mem_of_four_le (by decide) hmax.prop hls hsub h4)
    · obtain ⟨B₁, hB₁⟩ := Finset.card_eq_one.mp h1
      have hB₁_mem : B₁ ∈ ℬ_max := hB₁ ▸ Finset.mem_singleton_self B₁
      obtain ⟨B₁_in, hw₁⟩ := Finset.mem_filter.mp hB₁_mem
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp B₁_in
      have h35 : 35 ≤ #ℱ₁ := by
        have h := TwoFlag.le_card_notMem_of_max_upperWeight (by decide) hmax.prop
          f.card_upper hw₁
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩))
          (Finset.card_singleton _)
        simp only [Fintype.card_fin] at h
        have hc : (10 - 3).choose 3 = 35 := by decide
        rw [hc] at h
        exact h
      omega
    · by_cases hle3 : #ℬ_max ≤ 3
      · have htwo : 2 ≤ #ℬ_max := by omega
        obtain ⟨B₁, B₂, hB₁c, hB₂c, hw₁, hw₂, hcomp, h0s⟩ :=
          exists_two_max_upper_compl_two (by decide) hmax.prop hls
            (Finset.filter_subset _ _) (fun B hB ↦ (Finset.mem_filter.mp hB).2)
            (by dsimp only [ℬ_max] at htwo; exact htwo)
        have h50 : 50 ≤ #ℱ₁ := by
          have h := TwoFlag.le_card_notMem_of_two_max_upperWeight (by decide) hmax.prop
            hB₁c hB₂c hw₁ hw₂ hcomp h0s (Finset.card_singleton _)
          simp only [Fintype.card_fin] at h
          have hc : 2 * (10 - 3).choose 3 - (10 - 4).choose 3 = 50 := by decide
          rw [hc] at h
          exact h
        omega
      · have hfour : 4 ≤ #ℬ_max := by omega
        obtain ⟨c, X, hc0, h0X, hcX, hX4, hwX⟩ :=
          exists_star_center_of_four_le (by decide) hmax.prop hls
            (Finset.filter_subset _ _) (fun B hB ↦ (Finset.mem_filter.mp hB).2)
            (by dsimp only [ℬ_max] at hfour; exact hfour)
        have h56 : 56 ≤ #ℱ₁ := by
          have h := TwoFlag.le_card_notMem_of_star_max_upperWeight (by decide) hmax.prop
            hc0 h0X hcX hwX hX4
          simp only [Fintype.card_fin] at h
          have hc : (10 - 2).choose 3 = 56 := by decide
          rw [hc] at h
          exact h
        omega

private lemma six_mul_choose_three (x : ℕ) :
    6 * x.choose 3 = x * (x - 1) * (x - 2) := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose x 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
    Nat.succ_eq_add_one, Nat.sub_zero] at hd
  calc 6 * x.choose 3
    _ = (x - 2) * ((x - 1) * (x * 1)) := by linarith
    _ = x * (x - 1) * (x - 2) := by ring

private lemma arith_no_max_case {n : ℕ} (h11 : 11 ≤ n) :
    (n - 2) * (n - 6) + ((n - 1) / 2).choose 3 < (n - 3).choose 3 := by
  set m := (n - 1) / 2
  have h2m : 2 * m ≤ n - 1 := Nat.mul_div_le (n - 1) 2
  have hm5 : 5 ≤ m := by omega
  have hdesc1 : 6 * (n - 3).choose 3 = (n - 3) * (n - 4) * (n - 5) := by
    have h := six_mul_choose_three (n - 3)
    have hsub : n - 3 - 1 = n - 4 ∧ n - 3 - 2 = n - 5 := by omega
    rwa [hsub.1, hsub.2] at h
  have hdesc2 : 6 * m.choose 3 = m * (m - 1) * (m - 2) :=
    six_mul_choose_three m
  have h8m : 8 * (m * (m - 1) * (m - 2)) ≤ (n - 1) * (n - 3) * (n - 5) := by
    have h1 : 2 * m ≤ n - 1 := by omega
    have h2 : 2 * (m - 1) ≤ n - 3 := by omega
    have h3 : 2 * (m - 2) ≤ n - 5 := by omega
    calc 8 * (m * (m - 1) * (m - 2))
      _ = (2 * m) * (2 * (m - 1)) * (2 * (m - 2)) := by ring
      _ ≤ (n - 1) * (n - 3) * (n - 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  set k := n - 11
  have hnk : n = k + 11 := by omega
  have hpoly : 48 * (n - 2) * (n - 6) + (n - 1) * (n - 3) * (n - 5) <
      8 * ((n - 3) * (n - 4) * (n - 5)) := by
    rw [hnk]
    have hL : 48 * (k + 11 - 2) * (k + 11 - 6) + (k + 11 - 1) * (k + 11 - 3) * (k + 11 - 5) =
        (k + 10) * (k + 8) * (k + 6) + 48 * (k + 9) * (k + 5) := by
      have hsub : k + 11 - 2 = k + 9 ∧ k + 11 - 6 = k + 5 ∧ k + 11 - 1 = k + 10 ∧
          k + 11 - 3 = k + 8 ∧ k + 11 - 5 = k + 6 := by omega
      rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2]
      ring
    have hR : 8 * ((k + 11 - 3) * (k + 11 - 4) * (k + 11 - 5)) =
        8 * ((k + 8) * (k + 7) * (k + 6)) := by
      have hsub : k + 11 - 3 = k + 8 ∧ k + 11 - 4 = k + 7 ∧ k + 11 - 5 = k + 6 := by omega
      rw [hsub.1, hsub.2.1, hsub.2.2]
    rw [hL, hR]
    have hid : 8 * ((k + 8) * (k + 7) * (k + 6)) =
        (k + 10) * (k + 8) * (k + 6) + 48 * (k + 9) * (k + 5) +
          (7 * k ^ 3 + 96 * k ^ 2 + 308 * k + 48) := by ring
    omega
  have h48m : 48 * m.choose 3 ≤ (n - 1) * (n - 3) * (n - 5) := by
    calc 48 * m.choose 3 = 8 * (6 * m.choose 3) := by ring
      _ = 8 * (m * (m - 1) * (m - 2)) := by rw [hdesc2]
      _ ≤ (n - 1) * (n - 3) * (n - 5) := h8m
  have h48c : 8 * ((n - 3) * (n - 4) * (n - 5)) = 48 * (n - 3).choose 3 := by
    rw [← hdesc1]; ring
  have hmul48 : 48 * ((n - 2) * (n - 6) + m.choose 3) < 48 * (n - 3).choose 3 := by
    have hdist : 48 * ((n - 2) * (n - 6) + m.choose 3) =
        48 * (n - 2) * (n - 6) + 48 * m.choose 3 := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul48

private lemma arith_one_max_case {n : ℕ} (h11 : 11 ≤ n) :
    (n - 3) * (n - 5) < (n - 3).choose 3 := by
  have hdesc : 6 * (n - 3).choose 3 = (n - 3) * (n - 4) * (n - 5) := by
    have h := six_mul_choose_three (n - 3)
    have hsub : n - 3 - 1 = n - 4 ∧ n - 3 - 2 = n - 5 := by omega
    rwa [hsub.1, hsub.2] at h
  have hpos : 0 < (n - 3) * (n - 5) := Nat.mul_pos (by omega) (by omega)
  have hle : 7 * ((n - 3) * (n - 5)) ≤ (n - 3) * (n - 4) * (n - 5) := by
    calc 7 * ((n - 3) * (n - 5))
      _ = (n - 3) * 7 * (n - 5) := by ring
      _ ≤ (n - 3) * (n - 4) * (n - 5) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  omega

private lemma arith_two_max_case {n : ℕ} (h11 : 11 ≤ n) :
    (n - 2) * (n - 3) + (n - 4).choose 3 < 2 * (n - 3).choose 3 := by
  have hdesc1 : 6 * (n - 3).choose 3 = (n - 3) * (n - 4) * (n - 5) := by
    have h := six_mul_choose_three (n - 3)
    have hsub : n - 3 - 1 = n - 4 ∧ n - 3 - 2 = n - 5 := by omega
    rwa [hsub.1, hsub.2] at h
  have hdesc2 : 6 * (n - 4).choose 3 = (n - 4) * (n - 5) * (n - 6) := by
    have h := six_mul_choose_three (n - 4)
    have hsub : n - 4 - 1 = n - 5 ∧ n - 4 - 2 = n - 6 := by omega
    rwa [hsub.1, hsub.2] at h
  set k := n - 11
  have hnk : n = k + 11 := by omega
  have hpoly : 6 * ((n - 2) * (n - 3)) + (n - 4) * (n - 5) * (n - 6) <
      2 * ((n - 3) * (n - 4) * (n - 5)) := by
    rw [hnk]
    have hL : 6 * ((k + 11 - 2) * (k + 11 - 3)) + (k + 11 - 4) * (k + 11 - 5) * (k + 11 - 6) =
        6 * ((k + 9) * (k + 8)) + (k + 7) * (k + 6) * (k + 5) := by
      have hsub : k + 11 - 2 = k + 9 ∧ k + 11 - 3 = k + 8 ∧ k + 11 - 4 = k + 7 ∧
          k + 11 - 5 = k + 6 ∧ k + 11 - 6 = k + 5 := by omega
      rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2]
    have hR : 2 * ((k + 11 - 3) * (k + 11 - 4) * (k + 11 - 5)) =
        2 * ((k + 8) * (k + 7) * (k + 6)) := by
      have hsub : k + 11 - 3 = k + 8 ∧ k + 11 - 4 = k + 7 ∧ k + 11 - 5 = k + 6 := by omega
      rw [hsub.1, hsub.2.1, hsub.2.2]
    rw [hL, hR]
    have hid : 2 * ((k + 8) * (k + 7) * (k + 6)) =
        6 * ((k + 9) * (k + 8)) + (k + 7) * (k + 6) * (k + 5) +
          (k ^ 3 + 18 * k ^ 2 + 83 * k + 30) := by ring
    omega
  have h6c1 : 2 * ((n - 3) * (n - 4) * (n - 5)) = 6 * (2 * (n - 3).choose 3) := by
    rw [← hdesc1]; ring
  have hmul6 : 6 * ((n - 2) * (n - 3) + (n - 4).choose 3) < 6 * (2 * (n - 3).choose 3) := by
    have hdist : 6 * ((n - 2) * (n - 3) + (n - 4).choose 3) =
        6 * ((n - 2) * (n - 3)) + 6 * (n - 4).choose 3 := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul6

private lemma exists_two_flags_compl_two_fin {n b : ℕ} [NeZero n] (h7 : 7 ≤ n)
    (hb : b = n - 3) {ℱ : Finset (TwoFlag (Fin n) 1 b)}
    (hls : TwoFlag.IsLeftShifted ℱ)
    (hgt : b < #(ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper)) :
    ∃ f₁ ∈ ℱ.filter (fun f ↦ (0 : Fin n) ∉ f.upper),
      ∃ f₂ ∈ ℱ.filter (fun f ↦ (0 : Fin n) ∉ f.upper),
        f₁.upper ≠ f₂.upper ∧
        (⟨n - 1, by omega⟩ : Fin n) ∉ f₁.upper ∪ f₂.upper ∧
        f₁.lower = {(⟨1, by omega⟩ : Fin n)} ∧
        f₂.lower = {(⟨1, by omega⟩ : Fin n)} ∧
        #(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2 := by
  subst hb
  exact TwoFlag.exists_two_flags_compl_two_of_isLeftShifted h7 hls hgt

private lemma card_filter_zero_notMem_lt_card_notMem_of_eleven_le_aux
    {V : Type*} [Fintype V] [DecidableEq V] {n b : ℕ}
    (h11 : 11 ≤ n) (hV : Fintype.card V = n) (hb : b = Fintype.card V - 3) (z₀ : V)
    {ℱ : Finset (TwoFlag V 1 b)}
    (hmax : Maximal (twoFlagGraph V 1 b).IsIndepSet (ℱ : Set (TwoFlag V 1 b)))
    (hlt : TwoFlag.lowerWeight ℱ {z₀} < (n - 1).choose 3)
    (hℬ₂_le : #((ℱ.filter fun f ↦ z₀ ∉ f.upper).image TwoFlag.upper) ≤ n - 2)
    (hcompl2 : b < #(ℱ.filter fun f ↦ z₀ ∉ f.upper) →
      ∃ f₁ ∈ ℱ.filter (fun f ↦ z₀ ∉ f.upper),
        ∃ f₂ ∈ ℱ.filter (fun f ↦ z₀ ∉ f.upper),
          f₁.lower = f₂.lower ∧
          #(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2)
    (hmax2 : ∀ {ℬ : Finset (Finset V)},
      ℬ ⊆ (ℱ.filter fun f ↦ z₀ ∉ f.upper).image TwoFlag.upper →
      (∀ B ∈ ℬ, TwoFlag.upperWeight ℱ B = n - 3) → 2 ≤ #ℬ →
      ∃ B₁ B₂ : Finset V,
        B₁.card = n - 3 ∧ B₂.card = n - 3 ∧
        TwoFlag.upperWeight ℱ B₁ = n - 3 ∧ TwoFlag.upperWeight ℱ B₂ = n - 3 ∧
        #(Finset.univ \ (B₁ ∪ B₂)) = 2 ∧
        {z₀} ⊆ Finset.univ \ (B₁ ∪ B₂)) :
    #(ℱ.filter fun f ↦ z₀ ∉ f.upper) <
      #(Finset.univ.filter fun f : TwoFlag V 1 b ↦ f.lower = {z₀} ∧ f ∉ ℱ) := by
  subst hb
  by_contra hnot
  push Not at hnot
  let ℱ₂ := ℱ.filter fun f ↦ z₀ ∉ f.upper
  let ℱ₁ := Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦
    f.lower = {z₀} ∧ f ∉ ℱ
  change #ℱ₁ ≤ #ℱ₂ at hnot
  have hmiss0 : (n - 4).choose 2 ≤ #ℱ₁ := by
    have hlt_c : TwoFlag.lowerWeight ℱ {z₀} < (Fintype.card V - 1).choose 3 := by
      simp only [hV]
      exact hlt
    have h := TwoFlag.le_card_notMem_of_lowerWeight_lt
      (by omega) hmax (Finset.card_singleton z₀) hlt_c
    simp only [hV] at h
    exact h
  have hchoose_gt : n - 3 < (n - 4).choose 2 := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose (n - 4) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
      Nat.succ_eq_add_one, Nat.sub_zero] at hd
    have h2c : 2 * (n - 4).choose 2 = (n - 4 - 1) * (n - 4) := by linarith
    have hmul : 2 * (n - 3) < (n - 4 - 1) * (n - 4) := by
      have h1 : n - 4 - 1 = (n - 11) + 6 := by omega
      have h2 : n - 4 = (n - 11) + 7 := by omega
      have h3 : n - 3 = (n - 11) + 8 := by omega
      rw [h1, h2, h3]
      calc 2 * ((n - 11) + 8) < 6 * ((n - 11) + 7) := by omega
        _ ≤ ((n - 11) + 6) * ((n - 11) + 7) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hgt_n3 : Fintype.card V - 3 < #ℱ₂ := by
    simp only [hV]
    omega
  obtain ⟨f₁, hf₁, f₂, hf₂, hf₁₂_low, hcompl⟩ := hcompl2 hgt_n3
  have h0sub : ({z₀} : Finset V) ⊆ Finset.univ \ (f₁.upper ∪ f₂.upper) :=
    Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      rw [Finset.mem_union, not_or]
      exact ⟨(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2⟩⟩)
  have hmiss1 : (n - 5) * (n - 4) - (n - 5).choose 2 ≤ #ℱ₁ := by
    have h := TwoFlag.le_card_notMem_of_eq_lower_card_compl_two
      (by omega) hmax.prop
      (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hf₁₂_low
      hcompl h0sub (Finset.card_singleton z₀)
    simp only [hV] at h
    exact h
  let ℬ₂ := ℱ₂.image TwoFlag.upper
  have hℬ₂_le' : #ℬ₂ ≤ n - 2 := hℬ₂_le
  let ℬ_max := ℬ₂.filter fun B ↦ TwoFlag.upperWeight ℱ B = n - 3
  have hw_other : ∀ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B ≤ n - 6 := by
    intro B hB
    obtain ⟨hB₂, hnot⟩ := Finset.mem_sdiff.mp hB
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB₂
    have hne : TwoFlag.upperWeight ℱ f.upper ≠ n - 3 := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨hB₂, h⟩)
    rcases TwoFlag.upperWeight_eq_or_le_sub_six
      (by omega) hmax f.card_upper with hm | hle6
    · simp only [hV] at hm
      exact False.elim (hne hm)
    · simp only [hV] at hle6
      exact hle6
  have hℱ₂_le : #ℱ₂ ≤ #ℬ_max * (n - 3) + (#ℬ₂ - #ℬ_max) * (n - 6) := by
    have hs1 : ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B = #ℬ_max * (n - 3) := by
      rw [Finset.sum_congr rfl fun B hB ↦ (Finset.mem_filter.mp hB).2, Finset.sum_const,
        smul_eq_mul]
    have hs2 : ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B ≤ (#ℬ₂ - #ℬ_max) * (n - 6) := by
      calc ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B
        _ ≤ ∑ _B ∈ ℬ₂ \ ℬ_max, (n - 6) := Finset.sum_le_sum hw_other
        _ = #(ℬ₂ \ ℬ_max) * (n - 6) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (#ℬ₂ - #ℬ_max) * (n - 6) := by
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    calc #ℱ₂
      _ ≤ ∑ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B :=
          card_filter_zero_notMem_le_sum_upperWeight z₀ ℱ
      _ = ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B + ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B :=
          (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
      _ = ∑ B ∈ ℬ_max, TwoFlag.upperWeight ℱ B + ∑ B ∈ ℬ₂ \ ℬ_max, TwoFlag.upperWeight ℱ B :=
          add_comm _ _
      _ ≤ #ℬ_max * (n - 3) + (#ℬ₂ - #ℬ_max) * (n - 6) := Nat.add_le_add (le_of_eq hs1) hs2
  have hℬ_max_le : #ℬ_max ≤ #ℬ₂ := Finset.card_filter_le _ _
  rcases Nat.lt_trichotomy #ℬ_max 1 with h0 | h1 | hgt1
  · have hℬ₂_pos : 0 < #ℬ₂ := Finset.card_pos.mpr
      ⟨f₁.upper, Finset.mem_image_of_mem _ hf₁⟩
    have hex_avg : ∃ B' ∈ ℬ₂, #ℱ₂ ≤ #ℬ₂ * TwoFlag.upperWeight ℱ B' := by
      by_contra hall
      push Not at hall
      have hmul : #ℬ₂ * ∑ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B < #ℬ₂ * #ℱ₂ := by
        calc #ℬ₂ * ∑ B ∈ ℬ₂, TwoFlag.upperWeight ℱ B
          _ = ∑ B ∈ ℬ₂, #ℬ₂ * TwoFlag.upperWeight ℱ B := Finset.mul_sum _ _ _
          _ < ∑ _B ∈ ℬ₂, #ℱ₂ := Finset.sum_lt_sum_of_nonempty
              (Finset.card_pos.mp hℬ₂_pos) (fun B hB ↦ by have := hall B hB; omega)
          _ = #ℬ₂ * #ℱ₂ := by rw [Finset.sum_const, smul_eq_mul]
      have hlt_cancel := Nat.lt_of_mul_lt_mul_left hmul
      have hsum_ge := card_filter_zero_notMem_le_sum_upperWeight z₀ ℱ
      dsimp only [ℬ₂] at hlt_cancel
      dsimp only [ℱ₂, ℱ₁] at *
      omega
    obtain ⟨B', hB'₂, havg⟩ := hex_avg
    have h2w : n - 5 ≤ 2 * TwoFlag.upperWeight ℱ B' := by
      have hle_mul : (n - 5) * (n - 4) - (n - 5).choose 2 ≤ (n - 2) * TwoFlag.upperWeight ℱ B' := by
        calc (n - 5) * (n - 4) - (n - 5).choose 2
          _ ≤ #ℱ₁ := hmiss1
          _ ≤ #ℱ₂ := hnot
          _ ≤ #ℬ₂ * TwoFlag.upperWeight ℱ B' := havg
          _ ≤ (n - 2) * TwoFlag.upperWeight ℱ B' := Nat.mul_le_mul_right _ hℬ₂_le'
      have hdesc : 2 * (n - 5).choose 2 = (n - 5) * (n - 6) := by
        have hd := Nat.descFactorial_eq_factorial_mul_choose (n - 5) 2
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
          Nat.succ_eq_add_one, Nat.sub_zero] at hd
        have hsub : n - 5 - 1 = n - 6 := by omega
        rw [hsub] at hd
        linarith
      have hsub_le : (n - 5) * (n - 6) ≤ 2 * ((n - 5) * (n - 4)) := by
        calc (n - 5) * (n - 6) ≤ (n - 5) * (n - 4) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * ((n - 5) * (n - 4)) := by omega
      have hid : 2 * ((n - 5) * (n - 4)) - (n - 5) * (n - 6) = (n - 5) * (n - 2) := by
        zify [hsub_le, show 6 ≤ n by omega, show 5 ≤ n by omega, show 4 ≤ n by omega,
          show 2 ≤ n by omega]
        ring
      have hmul : (n - 5) * (n - 2) ≤ 2 * TwoFlag.upperWeight ℱ B' * (n - 2) := by
        have hcomm : 2 * TwoFlag.upperWeight ℱ B' * (n - 2) =
            2 * ((n - 2) * TwoFlag.upperWeight ℱ B') := by ring
        omega
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hB'₂
    have hmiss_avg := TwoFlag.le_card_notMem_of_disjoint_lower_upper (A := {z₀})
      (by omega) hmax.prop f'.card_upper
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf').2⟩))
      (Finset.card_singleton z₀)
    simp only [hV] at hmiss_avg
    have hcho_le : (n - TwoFlag.upperWeight ℱ f'.upper - 3).choose 3 ≤ ((n - 1) / 2).choose 3 :=
      Nat.choose_le_choose 3 (by omega)
    have hℱ₂_ub : #ℱ₂ ≤ (n - 2) * (n - 6) := by
      have hzero : #ℬ_max = 0 := by omega
      rw [hzero] at hℱ₂_le
      calc #ℱ₂
        _ ≤ 0 * (n - 3) + (#ℬ₂ - 0) * (n - 6) := hℱ₂_le
        _ ≤ (n - 2) * (n - 6) := by
            simp only [zero_mul, tsub_zero, zero_add]
            exact Nat.mul_le_mul_right _ hℬ₂_le'
    have harith := arith_no_max_case h11
    dsimp only [ℱ₂, ℱ₁] at *
    omega
  · obtain ⟨B₁, hB₁⟩ := Finset.card_eq_one.mp h1
    have hB₁_mem : B₁ ∈ ℬ_max := hB₁ ▸ Finset.mem_singleton_self B₁
    obtain ⟨B₁_in, hw₁⟩ := Finset.mem_filter.mp hB₁_mem
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp B₁_in
    have hmiss_one := TwoFlag.le_card_notMem_of_max_upperWeight (A := {z₀})
      (by omega) hmax.prop f.card_upper (by rw [hw₁, hV])
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩))
      (Finset.card_singleton z₀)
    simp only [hV] at hmiss_one
    have hℱ₂_ub : #ℱ₂ ≤ (n - 3) * (n - 5) := by
      have hone : #ℬ_max = 1 := h1
      rw [hone] at hℱ₂_le
      have hsub_le3 : #ℬ₂ - 1 ≤ n - 3 := by
        have hs := Nat.sub_le_sub_right hℬ₂_le' 1
        have h23 : n - 2 - 1 = n - 3 := by omega
        rwa [h23] at hs
      calc #ℱ₂
        _ ≤ 1 * (n - 3) + (#ℬ₂ - 1) * (n - 6) := hℱ₂_le
        _ ≤ 1 * (n - 3) + (n - 3) * (n - 6) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub_le3) _
        _ = (n - 3) * (n - 5) := by
            have h6 : n - 3 = (n - 6) + 3 := by omega
            have h5 : n - 5 = (n - 6) + 1 := by omega
            rw [h6, h5]
            ring
    have harith := arith_one_max_case h11
    dsimp only [ℱ₂, ℱ₁] at *
    omega
  · have hℬ_max_two : 2 ≤ #ℬ_max := by omega
    obtain ⟨B₁, B₂, hB₁c, hB₂c, hw₁, hw₂, hcomp, h0s⟩ :=
      hmax2 (Finset.filter_subset _ _) (fun B hB ↦ (Finset.mem_filter.mp hB).2) hℬ_max_two
    have hmiss_two := TwoFlag.le_card_notMem_of_two_max_upperWeight (A := {z₀})
      (by omega) hmax.prop
      (by rw [hV]; exact hB₁c) (by rw [hV]; exact hB₂c)
      (by rw [hw₁, hV]) (by rw [hw₂, hV])
      hcomp h0s (Finset.card_singleton z₀)
    simp only [hV] at hmiss_two
    have hℱ₂_ub : #ℱ₂ ≤ (n - 2) * (n - 3) := by
      calc #ℱ₂
        _ ≤ #ℬ_max * (n - 3) + (#ℬ₂ - #ℬ_max) * (n - 6) := hℱ₂_le
        _ ≤ #ℬ_max * (n - 3) + (#ℬ₂ - #ℬ_max) * (n - 3) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
        _ = #ℬ₂ * (n - 3) := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hℬ_max_le]
        _ ≤ (n - 2) * (n - 3) := Nat.mul_le_mul_right _ hℬ₂_le'
    have harith := arith_two_max_case h11
    dsimp only [ℱ₂, ℱ₁] at *
    omega

/-- Strict comparison `#ℱ₂ < #ℱ₁` for `11 ≤ n`: in a maximal left-shifted independent set `ℱ` of
`twoFlagGraph (Fin n) 1 (n - 3)` (`11 ≤ n`) where `{0}` does not attain full lower weight
`(n - 1).choose 3`, strictly fewer flags in `ℱ` avoid `0` in their upper set than are missing
over `{0}`. -/
theorem TwoFlag.card_filter_zero_notMem_lt_card_notMem_of_eleven_le
    {n : ℕ} [NeZero n] (h11 : 11 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hmax : Maximal (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    (hls : TwoFlag.IsLeftShifted ℱ)
    (hlt : TwoFlag.lowerWeight ℱ {(0 : Fin n)} < (n - 1).choose 3) :
    #(ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper) <
      #(Finset.univ.filter fun f : TwoFlag (Fin n) 1 (n - 3) ↦
        f.lower = {(0 : Fin n)} ∧ f ∉ ℱ) :=
  card_filter_zero_notMem_lt_card_notMem_of_eleven_le_aux
    (V := Fin n) (ℱ := ℱ) h11 (Fintype.card_fin n) (by rw [Fintype.card_fin]) (0 : Fin n) hmax hlt
    (TwoFlag.card_image_upper_filter_zero_notMem_le (by omega) hmax.prop hls)
    (fun hgt ↦ by
      obtain ⟨f₁, hf₁, f₂, hf₂, _, _, hf₁l, hf₂l, hcompl⟩ :=
        TwoFlag.exists_two_flags_compl_two_of_isLeftShifted (by omega) hls hgt
      exact ⟨f₁, hf₁, f₂, hf₂, hf₁l.trans hf₂l.symm, hcompl⟩)
    (fun hsub hw h2 ↦
      exists_two_max_upper_compl_two (by omega) hmax.prop hls hsub hw h2)

end CompareF1F2

/-! ### 2. Key Maximum-Weight Theorem and Inductive Bound (`Lemma 5.4`, `Corollary 5.5`) -/

section KeyLemmaAndInduction

private lemma maximal_of_isNIndepSet_indepNum {V : Type*} [Finite V]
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

/-- **Lemma 5.4 (`L: key for the proof`)**: for `n ≥ 11`, in every maximum left-shifted
independent set `ℱ` of `twoFlagGraph (Fin n) 1 (n - 3)`, the singleton `{0}` has maximum lower
weight `(n - 1).choose 3`. -/
theorem TwoFlag.lowerWeight_singleton_zero_eq_of_isLeftShifted_indepNum {n : ℕ} [NeZero n]
    (h11 : 11 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hℱ : (twoFlagGraph (Fin n) 1 (n - 3)).IsNIndepSet
      (twoFlagGraph (Fin n) 1 (n - 3)).indepNum ℱ)
    (hls : TwoFlag.IsLeftShifted ℱ) :
    TwoFlag.lowerWeight ℱ {(0 : Fin n)} = (n - 1).choose 3 := by
  by_contra hne
  have hle : TwoFlag.lowerWeight ℱ {(0 : Fin n)} ≤ (n - 1).choose 3 := by
    have h := TwoFlag.lowerWeight_le_choose
      (by omega : 1 ≤ n - 3) ℱ ({(0 : Fin n)} : Finset (Fin n))
    rw [Fintype.card_fin] at h
    have h1 : n - 3 - 1 = n - 1 - 3 := by omega
    rwa [h1, Nat.choose_symm (by omega : 3 ≤ n - 1)] at h
  have hlt : TwoFlag.lowerWeight ℱ {(0 : Fin n)} < (n - 1).choose 3 := lt_of_le_of_ne hle hne
  have hmax := maximal_of_isNIndepSet_indepNum hℱ
  let ℱ₂ := ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper
  let ℱ₁ := Finset.univ.filter fun f : TwoFlag (Fin n) 1 (n - 3) ↦
    f.lower = {(0 : Fin n)} ∧ f ∉ ℱ
  have hlt12 : #ℱ₂ < #ℱ₁ :=
    TwoFlag.card_filter_zero_notMem_lt_card_notMem_of_eleven_le h11 hmax hls hlt
  have hdisj : Disjoint (ℱ \ ℱ₂) ℱ₁ := Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦
    (Finset.mem_filter.mp hf₂).2.2 (Finset.mem_sdiff.mp hf₁).1
  have hind_ex : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (((ℱ \ ℱ₂) ∪ ℱ₁ : Finset (TwoFlag (Fin n) 1 (n - 3))) : Set _) := by
    intro g₁ hg₁ g₂ hg₂ hne12 hadj
    obtain ⟨_, hdisj_l1, hdisj_l2⟩ :=
      (twoFlagGraph_adj_iff_of_standing
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) g₁ g₂).mp hadj
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hg₁) with h1 | h1 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hg₂) with h2 | h2
    · exact hℱ.isIndepSet (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1 hne12 hadj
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
  have hcard_le : #((ℱ \ ℱ₂) ∪ ℱ₁) ≤ #ℱ := by
    calc #((ℱ \ ℱ₂) ∪ ℱ₁)
      _ ≤ (twoFlagGraph (Fin n) 1 (n - 3)).indepNum := hind_ex.card_le_indepNum
      _ = #ℱ := hℱ.card_eq.symm
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hcard_le
  have hℱ₂_le : #ℱ₂ ≤ #ℱ := Finset.card_filter_le _ _
  dsimp [ℱ₂, ℱ₁] at hlt12 hℱ₂_le hcard_le
  omega

/-- Remark (line 564): for `n = 9` and `n = 10`, `TwoFlag.metschExample n 1 (n - 3) 0` is a
left-shifted independent set of `twoFlagGraph (Fin n) 1 (n - 3)` of size `n.choose 4 + 42` in
which `{0}` has lower weight strictly smaller than `(n - 1).choose 3`. -/
theorem TwoFlag.exists_isLeftShifted_lowerWeight_singleton_zero_lt_of_nine_ten {n : ℕ} [NeZero n]
    (hn : n = 9 ∨ n = 10) :
    ∃ ℱ : Finset (TwoFlag (Fin n) 1 (n - 3)),
      (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
        (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))) ∧
      TwoFlag.IsLeftShifted ℱ ∧
      #ℱ = n.choose 4 + 42 ∧
      TwoFlag.lowerWeight ℱ {(0 : Fin n)} < (n - 1).choose 3 := by
  refine ⟨TwoFlag.metschExample n 1 (n - 3) 0,
    TwoFlag.isIndepSet_metschExample (by omega) (by omega) 0,
    TwoFlag.isLeftShifted_metschExample_zero n 1 (n - 3),
    ?_,
    ?_⟩
  · rw [TwoFlag.card_metschExample_one_sub_three_zero (by omega)]
    rcases hn with rfl | rfl <;> decide
  · have hlt := TwoFlag.lowerWeight_metschExample_zero_lt (n := n) (a := 1) (b := n - 3)
      (by omega) (by omega) (Finset.card_singleton (0 : Fin n))
    have hsymm : (n - 1).choose (n - 3 - 1) = (n - 1).choose 3 := by
      have h1 : n - 3 - 1 = n - 1 - 3 := by omega
      rw [h1, Nat.choose_symm (by omega : 3 ≤ n - 1)]
    rwa [hsymm] at hlt

/-- **Corollary 5.5 (structural decomposition)**: if `7 ≤ n` and every flag `f` in an independent
set `ℱ` of `twoFlagGraph (Fin n) 1 (n - 3)` satisfies `(0 : Fin n) ∈ f.upper`, then
`#ℱ ≤ (n - 1).choose 3 + (twoFlagGraph (Fin (n - 1)) 1 (n - 4)).indepNum`. -/
theorem TwoFlag.card_le_choose_add_indepNum_add_sdiff {n : ℕ} [NeZero n] (h7 : 7 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    (h0 : ∀ f ∈ ℱ, (0 : Fin n) ∈ f.upper) :
    #ℱ ≤ (n - 1).choose 3 + (twoFlagGraph (Fin (n - 1)) 1 (n - 4)).indepNum := by
  let ℱ_eq := ℱ.filter fun f ↦ f.lower = {(0 : Fin n)}
  let ℱ_ne := ℱ.filter fun f ↦ f.lower ≠ {(0 : Fin n)}
  have hpart : #ℱ = #ℱ_eq + #ℱ_ne :=
    (Finset.card_filter_add_card_filter_not
      (fun f : TwoFlag (Fin n) 1 (n - 3) ↦ f.lower = {(0 : Fin n)})).symm
  have heq_le : #ℱ_eq ≤ (n - 1).choose 3 := by
    rw [← TwoFlag.lowerWeight_def]
    have h := TwoFlag.lowerWeight_le_choose
      (by omega : 1 ≤ n - 3) ℱ ({(0 : Fin n)} : Finset (Fin n))
    rw [Fintype.card_fin] at h
    have h1 : n - 3 - 1 = n - 1 - 3 := by omega
    rwa [h1, Nat.choose_symm (by omega : 3 ≤ n - 1)] at h
  let V' := {x : Fin n // x ≠ 0}
  have hV'_card : Fintype.card V' = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  obtain ⟨B₀, _, hB₀⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V')) (by rw [Finset.card_univ, hV'_card]; omega : n - 4 ≤ _)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < B₀.card)
  let dummy : TwoFlag V' 1 (n - 4) :=
    ⟨{x₀}, B₀, Finset.card_singleton x₀, hB₀, Finset.singleton_subset_iff.mpr hx₀⟩
  let proj : TwoFlag (Fin n) 1 (n - 3) → TwoFlag V' 1 (n - 4) := fun f ↦
    if h : (0 : Fin n) ∈ f.upper ∧ f.lower ≠ {(0 : Fin n)} then
      { lower := f.lower.subtype (· ≠ 0)
        upper := f.upper.subtype (· ≠ 0)
        card_lower := by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp f.card_lower
          have hx0 : x ≠ 0 := fun h0x ↦ h.2 (by rw [hx, h0x])
          rw [hx, Finset.card_subtype, Finset.filter_true_of_mem (by simp [hx0]),
            Finset.card_singleton]
        card_upper := by
          rw [Finset.card_subtype, Finset.filter_ne']
          have h0_mem : (0 : Fin n) ∈ f.upper := h.1
          rw [Finset.card_erase_of_mem h0_mem, f.card_upper]
          omega
        lower_subset_upper := fun y hy ↦ Finset.mem_subtype.mpr
          (f.lower_subset_upper (Finset.mem_subtype.mp hy)) }
    else
      dummy
  have hproj_spec : ∀ f ∈ ℱ_ne,
      (proj f).lower = f.lower.subtype (· ≠ 0) ∧ (proj f).upper = f.upper.subtype (· ≠ 0) := by
    intro f hf
    obtain ⟨hfℱ, hfne⟩ := Finset.mem_filter.mp hf
    have hcond : (0 : Fin n) ∈ f.upper ∧ f.lower ≠ {(0 : Fin n)} := ⟨h0 f hfℱ, hfne⟩
    dsimp only [proj]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact ⟨rfl, rfl⟩
  have hinj : Set.InjOn proj (ℱ_ne : Set (TwoFlag (Fin n) 1 (n - 3))) := by
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨hf₁ℱ, hf₁ne⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨hf₂ℱ, hf₂ne⟩ := Finset.mem_filter.mp hf₂
    obtain ⟨hl₁, hu₁⟩ := hproj_spec f₁ hf₁
    obtain ⟨hl₂, hu₂⟩ := hproj_spec f₂ hf₂
    have hl_eq : f₁.lower.subtype (· ≠ 0) = f₂.lower.subtype (· ≠ 0) :=
      hl₁.symm.trans ((congrArg TwoFlag.lower heq).trans hl₂)
    have hu_eq : f₁.upper.subtype (· ≠ 0) = f₂.upper.subtype (· ≠ 0) :=
      hu₁.symm.trans ((congrArg TwoFlag.upper heq).trans hu₂)
    obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp f₁.card_lower
    obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp f₂.card_lower
    have hx₁0 : x₁ ≠ 0 := fun h ↦ hf₁ne (by rw [hx₁, h])
    have hx₂0 : x₂ ≠ 0 := fun h ↦ hf₂ne (by rw [hx₂, h])
    ext z
    · rcases eq_or_ne z 0 with rfl | hz0
      · simp [hx₁, hx₂, hx₁0.symm, hx₂0.symm]
      · have hm := Finset.ext_iff.mp hl_eq ⟨z, hz0⟩
        simpa using hm
    · rcases eq_or_ne z 0 with rfl | hz0
      · simp [h0 f₁ hf₁ℱ, h0 f₂ hf₂ℱ]
      · have hm := Finset.ext_iff.mp hu_eq ⟨z, hz0⟩
        simpa using hm
  have hind' : (twoFlagGraph V' 1 (n - 4)).IsIndepSet
      ((ℱ_ne.image proj : Finset (TwoFlag V' 1 (n - 4))) : Set _) := by
    intro g₁ hg₁ g₂ hg₂ hne12 hadj
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₁)
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₂)
    obtain ⟨hf₁ℱ, hf₁ne⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨hf₂ℱ, hf₂ne⟩ := Finset.mem_filter.mp hf₂
    obtain ⟨hl₁, hu₁⟩ := hproj_spec f₁ hf₁
    obtain ⟨hl₂, hu₂⟩ := hproj_spec f₂ hf₂
    obtain ⟨_, hopp_ll', hopp_l1u2, hopp_u1l2, hopp_uu'⟩ :=
      (twoFlagGraph_adj (proj f₁) (proj f₂)).mp hadj
    have hdisj_ll' : Disjoint (proj f₁).lower (proj f₂).lower := by
      refine (areOppositeSets_iff_disjoint_of_card_add_le ?_).mp hopp_ll'
      rw [(proj f₁).card_lower, (proj f₂).card_lower, hV'_card]
      omega
    have hdisj_l1' : Disjoint (proj f₁).lower (proj f₂).upper := by
      refine (areOppositeSets_iff_disjoint_of_card_add_le ?_).mp hopp_l1u2
      rw [(proj f₁).card_lower, (proj f₂).card_upper, hV'_card]
      omega
    have hdisj_l2' : Disjoint (proj f₂).lower (proj f₁).upper := by
      refine (areOppositeSets_iff_disjoint_of_card_add_le ?_).mp hopp_u1l2.symm
      rw [(proj f₂).card_lower, (proj f₁).card_upper, hV'_card]
      omega
    have hunion_uu' : (proj f₁).upper ∪ (proj f₂).upper = Finset.univ := by
      refine (areOppositeSets_iff_union_eq_univ_of_le_card_add ?_).mp hopp_uu'
      rw [(proj f₁).card_upper, (proj f₂).card_upper, hV'_card]
      omega
    have hf₁₂ : f₁ ≠ f₂ := fun heq ↦ hne12 (congrArg proj heq)
    have hadj_orig : (twoFlagGraph (Fin n) 1 (n - 3)).Adj f₁ f₂ := by
      refine (twoFlagGraph_adj f₁ f₂).mpr ⟨hf₁₂, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_⟩
      · rw [Finset.disjoint_left]
        intro z hzl₁ hzl₂
        obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp f₁.card_lower
        have hx₁0 : x₁ ≠ 0 := fun h ↦ hf₁ne (by rw [hx₁, h])
        have hz0 : z ≠ 0 := by
          rw [hx₁] at hzl₁; rw [Finset.mem_singleton.mp hzl₁]; exact hx₁0
        have hz_l1' : ⟨z, hz0⟩ ∈ (proj f₁).lower := by rw [hl₁]; exact Finset.mem_subtype.mpr hzl₁
        have hz_l2' : ⟨z, hz0⟩ ∈ (proj f₂).lower := by rw [hl₂]; exact Finset.mem_subtype.mpr hzl₂
        exact Finset.disjoint_left.mp hdisj_ll' hz_l1' hz_l2'
      · rw [Finset.disjoint_left]
        intro z hzl hzu
        obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp f₁.card_lower
        have hx₁0 : x₁ ≠ 0 := fun h ↦ hf₁ne (by rw [hx₁, h])
        have hz0 : z ≠ 0 := by
          rw [hx₁] at hzl; rw [Finset.mem_singleton.mp hzl]; exact hx₁0
        have hz_l' : ⟨z, hz0⟩ ∈ (proj f₁).lower := by rw [hl₁]; exact Finset.mem_subtype.mpr hzl
        have hz_u' : ⟨z, hz0⟩ ∈ (proj f₂).upper := by rw [hu₂]; exact Finset.mem_subtype.mpr hzu
        exact Finset.disjoint_left.mp hdisj_l1' hz_l' hz_u'
      · rw [Finset.disjoint_left]
        intro z hzu hzl
        obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp f₂.card_lower
        have hx₂0 : x₂ ≠ 0 := fun h ↦ hf₂ne (by rw [hx₂, h])
        have hz0 : z ≠ 0 := by
          rw [hx₂] at hzl; rw [Finset.mem_singleton.mp hzl]; exact hx₂0
        have hz_l' : ⟨z, hz0⟩ ∈ (proj f₂).lower := by rw [hl₂]; exact Finset.mem_subtype.mpr hzl
        have hz_u' : ⟨z, hz0⟩ ∈ (proj f₁).upper := by rw [hu₁]; exact Finset.mem_subtype.mpr hzu
        exact Finset.disjoint_left.mp hdisj_l2' hz_l' hz_u'
      · ext z
        simp only [Set.mem_univ, iff_true]
        rcases eq_or_ne z 0 with rfl | hz0
        · exact Or.inl (h0 f₁ hf₁ℱ)
        · have hm := (Finset.ext_iff.mp hunion_uu' ⟨z, hz0⟩).mpr (Finset.mem_univ _)
          rw [hu₁, hu₂] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact Or.inl (Finset.mem_subtype.mp h1)
          · exact Or.inr (Finset.mem_subtype.mp h2)
    exact hind hf₁ℱ hf₂ℱ hf₁₂ hadj_orig
  have hne_le : #ℱ_ne ≤ (twoFlagGraph (Fin (n - 1)) 1 (n - 4)).indepNum := by
    calc #ℱ_ne
      _ = #(ℱ_ne.image proj) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (twoFlagGraph V' 1 (n - 4)).indepNum := hind'.card_le_indepNum
      _ = (twoFlagGraph (Fin (n - 1)) 1 (n - 4)).indepNum :=
          indepNum_eq_of_iso (twoFlagGraphIso (Fintype.equivFinOfCardEq hV'_card) 1 (n - 4))
  omega

private lemma forall_zero_mem_upper_of_lowerWeight_eq_aux {n b : ℕ} [NeZero n]
    (h11 : 11 ≤ n) (hb : b = Fintype.card (Fin n) - 3)
    {ℱ : Finset (TwoFlag (Fin n) 1 b)}
    (hmax : Maximal (twoFlagGraph (Fin n) 1 b).IsIndepSet (ℱ : Set (TwoFlag (Fin n) 1 b)))
    (hw0 : TwoFlag.lowerWeight ℱ {(0 : Fin n)} = (n - 1).choose 3) :
    ∀ f ∈ ℱ, (0 : Fin n) ∈ f.upper := by
  subst hb
  have hw0_c : TwoFlag.lowerWeight ℱ {(0 : Fin n)} = (Fintype.card (Fin n) - 1).choose 3 := by
    simp only [Fintype.card_fin]; exact hw0
  have hall := (TwoFlag.lowerWeight_eq_choose_three_iff_forall_subset
    (by rw [Fintype.card_fin]; omega) hmax (Finset.card_singleton (0 : Fin n))).mp hw0_c
  exact fun f hf ↦ Finset.singleton_subset_iff.mp (hall f hf)

/-- Inductive step for Corollary 5.5: for `11 ≤ n`,
`(twoFlagGraph (Fin n) 1 (n - 3)).indepNum ≤
  (n - 1).choose 3 + (twoFlagGraph (Fin (n - 1)) 1 (n - 4)).indepNum`. -/
theorem indepNum_twoFlagGraph_one_sub_three_le_step {n : ℕ} (h11 : 11 ≤ n) :
    (twoFlagGraph (Fin n) 1 (n - 3)).indepNum ≤
      (n - 1).choose 3 + (twoFlagGraph (Fin (n - 1)) 1 (n - 4)).indepNum := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ℱ, hℱ, hls⟩ := TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum n 1 (n - 3)
  have hw0 := TwoFlag.lowerWeight_singleton_zero_eq_of_isLeftShifted_indepNum h11 hℱ hls
  have hmax := maximal_of_isNIndepSet_indepNum hℱ
  have h0_all := forall_zero_mem_upper_of_lowerWeight_eq_aux h11 (by rw [Fintype.card_fin]) hmax hw0
  rw [← hℱ.card_eq]
  exact TwoFlag.card_le_choose_add_indepNum_add_sdiff (by omega) hℱ.isIndepSet h0_all

/-- **Corollary 5.5 (inductive upper bound)**: given the `n = 10` base bound
`(twoFlagGraph (Fin 10) 1 7).indepNum ≤ 10.choose 4 + 42`, we have
`(twoFlagGraph (Fin n) 1 (n - 3)).indepNum ≤ n.choose 4 + 42` for all `10 ≤ n`. -/
theorem indepNum_twoFlagGraph_one_sub_three_le_of_ten_le
    (h10_base : (twoFlagGraph (Fin 10) 1 (10 - 3)).indepNum ≤ (10 : ℕ).choose 4 + 42)
    {n : ℕ} (h10 : 10 ≤ n) :
    (twoFlagGraph (Fin n) 1 (n - 3)).indepNum ≤ n.choose 4 + 42 := by
  induction n, h10 using Nat.le_induction with
  | base => exact h10_base
  | succ m hm ih =>
    have hstep := indepNum_twoFlagGraph_one_sub_three_le_step (by omega : 11 ≤ m + 1)
    have hsub : m + 1 - 1 = m ∧ m + 1 - 3 = m - 2 ∧ m + 1 - 4 = m - 3 := by omega
    have hpascal : (m + 1).choose 4 = m.choose 3 + m.choose 4 := Nat.choose_succ_succ m 3
    rw [hsub.1, hsub.2.1, hsub.2.2] at hstep; rw [hsub.2.1, hpascal]; omega

end KeyLemmaAndInduction

end Papers.arxiv_2506_20556
