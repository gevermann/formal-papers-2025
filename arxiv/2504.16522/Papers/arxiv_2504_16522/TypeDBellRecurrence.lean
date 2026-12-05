module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Nazmiye Alemdar, Mariam
   Zaarour, Hüseyin Altındiş, "On Bell numbers of type $D$", arXiv:2504.16522 (v1),
   https://arxiv.org/abs/2504.16522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16522.Defs
public import PaperLib.Combinatorics.TypeBStirling.SignedEnumeration
public import PaperLib.Combinatorics.TypeBStirling.SignedBell

import PaperLib.Order.Partition.Mobius
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recurrence Relation and Explicit Evaluations for Type $D$ Bell Numbers (`arXiv:2504.16522v1`)

This module proves Theorem 2.2 (`bellTypeD_succ`, `bellTypeD_succ_Icc`) of `arXiv:2504.16522v1`
by a direct combinatorial partition decomposition of type $D$ set partitions of $\langle n + 1
\rangle$ under standard Lean axioms, and verifies Example 2.3 ($D(3) = 15$, $D(4) = 72$, $D(5) =
403$).

## Main declarations

- `Papers.arxiv_2504_16522.bellTypeD_succ`, `Papers.arxiv_2504_16522.bellTypeD_succ_Icc`:
  Theorem 2.2 recurrence for $D(n + 1)$.
- `Papers.arxiv_2504_16522.bellTypeD_three_recurrence_example`,
  `Papers.arxiv_2504_16522.bellTypeD_four_recurrence_example`,
  `Papers.arxiv_2504_16522.bellTypeD_five_recurrence_example`: Example 2.3 evaluations.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.16522v1`):
- Section 2, Theorem 2.2 (`\label{99}`, eq. `\label{11}`, lines 263--280):
  `bellTypeD_succ`, `bellTypeD_succ_Icc`.
- Section 2, Example 2.3 (lines 284--292): `bellTypeD_three_recurrence_example`,
  `bellTypeD_four_recurrence_example`, `bellTypeD_five_recurrence_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_16522

open Finset

/-! ### Helper infrastructure for Case 1 (valid non-zero blocks containing $n + 1$) -/

private def validBlocks (n : ℕ) : Finset (Finset ℤ) :=
  (signedIcc (n + 1)).powerset.filter fun B ↦
    ((n + 1 : ℕ) : ℤ) ∈ B ∧ (0 : ℤ) ∉ B ∧ Disjoint B B.negMap

private lemma mem_validBlocks {n : ℕ} {B : Finset ℤ} :
    B ∈ validBlocks n ↔
      B ⊆ signedIcc (n + 1) ∧ ((n + 1 : ℕ) : ℤ) ∈ B ∧ (0 : ℤ) ∉ B ∧ Disjoint B B.negMap := by
  simp [validBlocks, mem_filter, mem_powerset]

private lemma validBlocks_injOn_abs {n : ℕ} {B : Finset ℤ} (hB : B ∈ validBlocks n) :
    Set.InjOn (fun x : ℤ ↦ |x|) B := fun _ hx _ hy hxy ↦ by
  rcases abs_eq_abs.mp hxy with rfl | hneg
  · rfl
  · exact absurd (mem_negMap.mpr (hneg ▸ hx))
      (disjoint_left.mp (mem_validBlocks.mp hB).2.2.2 hy)

private lemma validBlocks_image_abs_eq {n : ℕ} {B : Finset ℤ} (hB : B ∈ validBlocks n) :
    B.image (fun x : ℤ ↦ |x|) = {x ∈ B ∪ B.negMap | 0 < x} := by
  have h0 := (mem_validBlocks.mp hB).2.2.1
  ext y; simp only [mem_image, mem_filter, mem_union, mem_negMap]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ⟨?_, abs_pos.mpr fun h ↦ h0 (h ▸ hx)⟩, ?_⟩
  · rcases le_or_gt 0 x with hle | hlt
    · exact Or.inl (by rwa [abs_of_nonneg hle])
    · exact Or.inr (by rwa [abs_of_neg hlt, neg_neg])
  · rintro ⟨hx | hnx, hy⟩
    · exact ⟨y, hx, abs_of_pos hy⟩
    · exact ⟨-y, hnx, by rw [abs_neg, abs_of_pos hy]⟩

private lemma validBlocks_card_bounds {n : ℕ} {B : Finset ℤ} (hB : B ∈ validBlocks n) :
    1 ≤ #B ∧ #B ≤ n + 1 := by
  rcases mem_validBlocks.mp hB with ⟨hBsub, hm, h0, _⟩
  have himg : B.image (fun x : ℤ ↦ |x|) ⊆ Icc 1 ((n + 1 : ℕ) : ℤ) := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have h1 := abs_pos.mpr fun h ↦ h0 (h ▸ hx)
    exact mem_Icc.mpr ⟨by omega, abs_le.mpr (mem_signedIcc.mp (hBsub hx))⟩
  have hle := (card_image_of_injOn (validBlocks_injOn_abs hB)) ▸ card_le_card himg
  rw [Int.card_Icc] at hle
  exact ⟨card_pos.mpr ⟨_, hm⟩, by omega⟩

private lemma validBlocks_union_subset {n : ℕ} {B : Finset ℤ} (hB : B ∈ validBlocks n) :
    B ∪ B.negMap ⊆ signedIcc (n + 1) := fun _ hx ↦ by
  have hBsub := (mem_validBlocks.mp hB).1
  rcases mem_union.mp hx with h | h
  · exact hBsub h
  · have := mem_signedIcc.mp (hBsub (mem_negMap.mp h))
    exact mem_signedIcc.mpr ⟨by omega, by omega⟩

private lemma validBlocks_compl_negMap (n : ℕ) (B : Finset ℤ) :
    (signedIcc (n + 1) \ (B ∪ B.negMap)).negMap = signedIcc (n + 1) \ (B ∪ B.negMap) := by
  ext x; simp only [mem_negMap, mem_sdiff, mem_union, mem_signedIcc, neg_neg]
  have : -(n + 1 : ℤ) ≤ -x ∧ -x ≤ (n + 1 : ℤ) ↔ -(n + 1 : ℤ) ≤ x ∧ x ≤ (n + 1 : ℤ) := by omega
  tauto

private lemma validBlocks_zero_mem_compl {n : ℕ} {B : Finset ℤ} (hB : B ∈ validBlocks n) :
    (0 : ℤ) ∈ signedIcc (n + 1) \ (B ∪ B.negMap) :=
  mem_sdiff.mpr ⟨zero_mem_signedIcc _, by
    simp only [mem_union, mem_negMap, neg_zero, or_self]
    exact (mem_validBlocks.mp hB).2.2.1⟩

private lemma card_validBlocks_card_eq {n k : ℕ} (_hk : k ≤ n) :
    #{B ∈ validBlocks n | #B = k + 1} = 2 ^ k * n.choose k := by
  let m : ℤ := ((n + 1 : ℕ) : ℤ); let U : Finset ℤ := Icc 1 (n : ℤ)
  have hU_card : #U = n := by rw [Int.card_Icc]; omega
  let Pset := (U.powersetCard k).sigma fun J ↦ J.powerset
  have hPset_card : #Pset = 2 ^ k * n.choose k := by
    rw [card_sigma, sum_congr rfl fun J hJ ↦ by rw [card_powerset, (mem_powersetCard.mp hJ).2],
      sum_const, smul_eq_mul, card_powersetCard, hU_card]; ring
  have hU : ∀ {S : Finset ℤ}, S ⊆ U → ∀ {x : ℤ}, x ∈ S → 1 ≤ x ∧ x ≤ n := fun hS _ hx ↦
    mem_Icc.mp (hS hx)
  have hK'_sub : ∀ {J K : Finset ℤ}, J ⊆ U → K ⊆ J → K ∪ (J \ K).negMap ⊆ signedIcc n :=
    fun hJU hKJ y hy ↦ by
      rcases mem_union.mp hy with h | h
      · have := hU hJU (hKJ h); exact mem_signedIcc.mpr ⟨by omega, by omega⟩
      · have := hU hJU (sdiff_subset (mem_negMap.mp h))
        exact mem_signedIcc.mpr ⟨by omega, by omega⟩
  have hm_not : ∀ {J K : Finset ℤ}, J ⊆ U → K ⊆ J → m ∉ K ∪ (J \ K).negMap := fun hJU hKJ h ↦ by
    have := mem_signedIcc.mp (hK'_sub hJU hKJ h); omega
  have hpos_of : ∀ {J K : Finset ℤ}, J ⊆ U → K ⊆ J → {x ∈ K ∪ (J \ K).negMap | 0 < x} = K :=
    fun hJU hKJ ↦ by
      ext x; simp only [mem_filter, mem_union, mem_negMap]
      exact ⟨fun ⟨hx, _⟩ ↦ hx.elim id fun hnx ↦ by have := hU hJU (sdiff_subset hnx); omega,
        fun hx ↦ ⟨Or.inl hx, (hU hJU (hKJ hx)).1⟩⟩
  have hneg_of : ∀ {J K : Finset ℤ}, J ⊆ U → K ⊆ J →
      ({x ∈ K ∪ (J \ K).negMap | x < 0}).negMap = J \ K := fun hJU hKJ ↦ by
    ext x; simp only [mem_negMap, mem_filter, mem_union, neg_neg]
    exact ⟨fun ⟨hx, _⟩ ↦ hx.elim (fun hnx ↦ by have := hU hJU (hKJ hnx); omega) id,
      fun hx ↦ ⟨Or.inr hx, by have := hU hJU (sdiff_subset hx); omega⟩⟩
  rw [← hPset_card]; symm
  refine card_bij (fun p _ ↦ insert m (p.2 ∪ (p.1 \ p.2).negMap)) ?_ ?_ ?_
  · rintro ⟨J, K⟩ hp
    rcases mem_sigma.mp hp with ⟨hJ, hK⟩; dsimp only at hJ hK
    rcases mem_powersetCard.mp hJ with ⟨hJU, hJcard⟩
    have hKJ : K ⊆ J := mem_powerset.mp hK; let K' := K ∪ (J \ K).negMap
    have hnm_not : -m ∉ K' := fun h ↦ by have := mem_signedIcc.mp (hK'_sub hJU hKJ h); omega
    have h0_not : (0 : ℤ) ∉ insert m K' := fun h0 ↦ by
      rcases mem_insert.mp h0 with h | h; · omega
      · rcases mem_union.mp h with hK0 | hN0
        · have := hU hJU (hKJ hK0); omega
        · have := hU hJU (sdiff_subset (mem_negMap.mp hN0)); omega
    have hdisjK' : Disjoint K' K'.negMap := disjoint_left.mpr fun y hy1 hy2 ↦ by
      rw [mem_negMap] at hy2
      rcases mem_union.mp hy1 with h1 | h1 <;> rcases mem_union.mp hy2 with h2 | h2
      · have := hU hJU (hKJ h1); have := hU hJU (hKJ h2); omega
      · exact (mem_sdiff.mp (mem_negMap.mp h2)).2 (by simpa using h1)
      · exact (mem_sdiff.mp (mem_negMap.mp h1)).2 (by simpa using h2)
      · have := hU hJU (sdiff_subset (mem_negMap.mp h1))
        have := hU hJU (sdiff_subset (mem_negMap.mp h2)); omega
    have hdisj : Disjoint (insert m K') (insert m K').negMap := by
      rw [negMap_insert, disjoint_insert_left, disjoint_insert_right]
      exact ⟨by simp only [mem_insert, mem_negMap]; rintro (h | h) <;> [omega; exact hnm_not h],
        hnm_not, hdisjK'⟩
    have hdisjKN : Disjoint K (J \ K).negMap := disjoint_left.mpr fun y hy1 hy2 ↦ by
      have := hU hJU (hKJ hy1); have := hU hJU (sdiff_subset (mem_negMap.mp hy2)); omega
    have hcardK' : #K' = k := by
      change #(K ∪ (J \ K).negMap) = k
      rw [card_union_of_disjoint hdisjKN, card_negMap, card_sdiff_of_subset hKJ, hJcard]
      have := card_le_card hKJ; omega
    refine mem_filter.mpr ⟨mem_validBlocks.mpr ⟨insert_subset_iff.mpr ⟨mem_signedIcc.mpr
      ⟨by omega, le_rfl⟩, (hK'_sub hJU hKJ).trans (signedIcc_subset_succ n)⟩,
      mem_insert_self _ _, h0_not, hdisj⟩,
      by rw [card_insert_of_notMem (hm_not hJU hKJ), hcardK']⟩
  · rintro ⟨J₁, K₁⟩ hp₁ ⟨J₂, K₂⟩ hp₂ heq
    rcases mem_sigma.mp hp₁ with ⟨hJ₁, hK₁⟩
    rcases mem_sigma.mp hp₂ with ⟨hJ₂, hK₂⟩; dsimp only at hJ₁ hK₁ hJ₂ hK₂ heq
    have hJ₁U := (mem_powersetCard.mp hJ₁).1; have hJ₂U := (mem_powersetCard.mp hJ₂).1
    have hK₁J := mem_powerset.mp hK₁; have hK₂J := mem_powerset.mp hK₂
    have hB0 : K₁ ∪ (J₁ \ K₁).negMap = K₂ ∪ (J₂ \ K₂).negMap := by
      simpa [erase_insert (hm_not hJ₁U hK₁J), erase_insert (hm_not hJ₂U hK₂J)] using
        congrArg (fun S : Finset ℤ ↦ S.erase m) heq
    have hK_eq : K₁ = K₂ := by rw [← hpos_of hJ₁U hK₁J, hB0, hpos_of hJ₂U hK₂J]
    have hsdiff_eq : J₁ \ K₁ = J₂ \ K₂ := by rw [← hneg_of hJ₁U hK₁J, hB0, hneg_of hJ₂U hK₂J]
    have hJ_eq : J₁ = J₂ := by
      rw [← union_sdiff_of_subset hK₁J, hsdiff_eq, hK_eq, union_sdiff_of_subset hK₂J]
    subst hJ_eq hK_eq; rfl
  · intro B hB; rcases mem_filter.mp hB with ⟨hBv, hBcard⟩
    rcases mem_validBlocks.mp hBv with ⟨hBsub, hm, h0, hdisj⟩
    let B₀ := B.erase m; let K := {x ∈ B₀ | 0 < x}; let L := ({x ∈ B₀ | x < 0}).negMap
    let J := K ∪ L
    have hB0_sub : B₀ ⊆ signedIcc n := fun x hx ↦ by
      rcases mem_erase.mp hx with ⟨hxm, hxB⟩; have := mem_signedIcc.mp (hBsub hxB)
      have hxnm : x ≠ -m := fun h ↦ disjoint_left.mp hdisj hm
        (mem_negMap.mpr (by rw [show -((n + 1 : ℕ) : ℤ) = x from h.symm]; exact hxB))
      exact mem_signedIcc.mpr ⟨by omega, by omega⟩
    have hJU : J ⊆ U := fun x hx ↦ by
      rcases mem_union.mp hx with hxK | hxL
      · have := mem_filter.mp hxK
        exact mem_Icc.mpr ⟨by omega, (mem_signedIcc.mp (hB0_sub this.1)).2⟩
      · have := mem_signedIcc.mp (hB0_sub (mem_filter.mp (mem_negMap.mp hxL)).1)
        have := (mem_filter.mp (mem_negMap.mp hxL)).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hdisjKL : Disjoint K L := disjoint_left.mpr fun x hxK hxL ↦
      disjoint_left.mp hdisj (erase_subset _ _ (mem_filter.mp hxK).1)
        (mem_negMap.mpr (erase_subset _ _ (mem_filter.mp (mem_negMap.mp hxL)).1))
    have hB0_eq : K ∪ (J \ K).negMap = B₀ := by
      rw [union_sdiff_cancel_left hdisjKL, negMap_negMap]
      ext x; simp only [mem_union, mem_filter, K]
      refine ⟨fun hx ↦ hx.elim And.left And.left, fun hx ↦ ?_⟩
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ erase_subset _ _ hx)
      rcases lt_or_gt_of_ne hx0 with hlt | hpos
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, hpos⟩
    have hB0_card : #B₀ = k := by dsimp only [B₀, m]; have := card_erase_add_one hm; omega
    have hJ_card : #J = k := by
      rw [card_union_of_disjoint hdisjKL, card_negMap, ← hB0_card]
      have hcongr : {x ∈ B₀ | ¬ 0 < x} = {x ∈ B₀ | x < 0} := filter_congr fun x hx ↦ by
        have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ erase_subset _ _ hx); omega
      rw [← hcongr]; exact card_filter_add_card_filter_not (s := B₀) (fun x ↦ 0 < x)
    refine ⟨⟨J, K⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hJU, hJ_card⟩,
      mem_powerset.mpr subset_union_left⟩, ?_⟩
    dsimp only; rw [hB0_eq, insert_erase hm]

private lemma isTypeD_mapSetEquiv_imp {u₁ u₂ : Finset ℤ}
    (h0₁ : (0 : ℤ) ∈ u₁) (h0₂ : (0 : ℤ) ∈ u₂) (hneg₁ : u₁.negMap = u₁) (hneg₂ : u₂.negMap = u₂)
    (e : u₁ ≃ u₂)
    (hodd : ∀ (x : u₁) (hnx : -x.1 ∈ u₁), (e ⟨-x.1, hnx⟩).1 = -(e x).1)
    (hsym_odd : ∀ (y : u₂) (hny : -y.1 ∈ u₂), (e.symm ⟨-y.1, hny⟩).1 = -(e.symm y).1)
    (hpos : ∀ x : u₁, 0 < (e x).1 ↔ 0 < x.1) {P : Finpartition u₁} (hP : P.IsTypeD) :
    (Finpartition.mapSetEquiv e P).IsTypeD := by
  have he0 : (e ⟨0, h0₁⟩).1 = 0 := by
    have h := hodd ⟨0, h0₁⟩ (by simpa using h0₁); simp only [neg_zero] at h; omega
  have hesymm0 : e.symm ⟨0, h0₂⟩ = ⟨0, h0₁⟩ := e.symm_apply_eq.mpr (Subtype.ext he0.symm)
  have hmapBlock_neg : ∀ C : Finset ℤ,
      Finpartition.mapBlock e C.negMap = (Finpartition.mapBlock e C).negMap := fun C ↦ by
    ext y; rw [mem_negMap, Finpartition.mem_mapBlock, Finpartition.mem_mapBlock]
    refine ⟨fun ⟨hy, hmem⟩ ↦ ?_, fun ⟨hny, hmem⟩ ↦ ?_⟩
    · have hny : -y ∈ u₂ := by
        have h2 : -y ∈ u₂.negMap := neg_mem_negMap.mpr hy; rwa [hneg₂] at h2
      exact ⟨hny, by rw [hsym_odd ⟨y, hy⟩ hny]; exact mem_negMap.mp hmem⟩
    · have hy : y ∈ u₂ := by
        have h2 : y ∈ u₂.negMap := mem_negMap.mpr hny; rwa [hneg₂] at h2
      have hsymm := hsym_odd ⟨y, hy⟩ hny; dsimp only at hsymm
      exact ⟨hy, mem_negMap.mpr (by rwa [← hsymm])⟩
  have h0_mem_map : ∀ C : Finset ℤ, (0 : ℤ) ∈ Finpartition.mapBlock e C ↔ (0 : ℤ) ∈ C :=
    fun C ↦ by
      rw [Finpartition.mem_mapBlock]
      exact ⟨fun ⟨_, h⟩ ↦ by simpa [hesymm0] using h, fun h ↦ ⟨h0₂, by simpa [hesymm0] using h⟩⟩
  have hPsig := hP.isSigned; let Q := Finpartition.mapSetEquiv e P
  have hQsig : Q.IsSigned := by
    rw [Finpartition.isSigned_iff]; refine ⟨h0₂, ?_, ?_⟩
    · intro D hD; rw [Finpartition.mapSetEquiv_def] at hD ⊢
      rcases mem_image.mp hD with ⟨C, hCP, rfl⟩
      rw [← hmapBlock_neg C]; exact mem_image_of_mem _ (hPsig.negMap_mem_parts hCP)
    · intro D hD hDneg; rw [Finpartition.mapSetEquiv_def] at hD
      rcases mem_image.mp hD with ⟨C, hCP, rfl⟩; rw [← hmapBlock_neg C] at hDneg
      have hCneg : C.negMap = C := by
        have h1 := congrArg (Finpartition.mapBlock e.symm) hDneg
        have hsub : C.negMap ⊆ u₁ := fun z hz ↦ by
          have h2 : z ∈ u₁.negMap := mem_negMap.mpr (P.le hCP (mem_negMap.mp hz))
          rwa [hneg₁] at h2
        rwa [Finpartition.mapBlock_symm_self e hsub,
          Finpartition.mapBlock_symm_self e (P.le hCP)] at h1
      exact (h0_mem_map C).mpr (hPsig.zero_mem_of_negMap_eq hCP hCneg)
  have hQpart0 : Q.part 0 = Finpartition.mapBlock e (P.part 0) :=
    Q.part_eq_of_mem
      (by rw [Finpartition.mapSetEquiv_def]; exact mem_image_of_mem _ hPsig.part_zero_mem)
      ((h0_mem_map _).mpr (P.mem_part_self.mpr h0₁))
  have hpos_card : #Q.posZeroBlock = #P.posZeroBlock := by
    refine card_bij (fun y hy ↦ (e.symm ⟨y,
      Q.le hQsig.part_zero_mem (Finpartition.mem_posZeroBlock.mp hy).1⟩).1) ?_ ?_ ?_
    · intro y hy; rcases Finpartition.mem_posZeroBlock.mp hy with ⟨hy0, hypos⟩
      rw [hQpart0, Finpartition.mem_mapBlock] at hy0; rcases hy0 with ⟨hyu₂, hmem⟩
      exact Finpartition.mem_posZeroBlock.mpr ⟨hmem, (hpos (e.symm ⟨y, hyu₂⟩)).mp (by simpa)⟩
    · intro _ _ _ _ heq; exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    · intro x hx; rcases Finpartition.mem_posZeroBlock.mp hx with ⟨hx0, hxpos⟩
      have hxu₁ : x ∈ u₁ := P.le hPsig.part_zero_mem hx0
      refine ⟨(e ⟨x, hxu₁⟩).1, Finpartition.mem_posZeroBlock.mpr ⟨?_, (hpos ⟨x, hxu₁⟩).mpr hxpos⟩,
        by simp⟩
      rw [hQpart0, Finpartition.mem_mapBlock]; exact ⟨(e ⟨x, hxu₁⟩).2, by simpa using hx0⟩
  rw [Finpartition.isTypeD_iff] at hP ⊢; exact ⟨hQsig, hpos_card ▸ hP.2⟩

private def oddLiftMap {A B : Finset ℤ} (f : {x ∈ A | 0 < x} → {y ∈ B | 0 < y}) (x : ℤ) : ℤ :=
  if hx : x ∈ {z ∈ A | 0 < z} then (f ⟨x, hx⟩).1
  else if hnx : -x ∈ {z ∈ A | 0 < z} then -(f ⟨-x, hnx⟩).1 else 0

private lemma oddLiftMap_neg_of {A B : Finset ℤ} (f : {x ∈ A | 0 < x} → {y ∈ B | 0 < y})
    {x : ℤ} (hnx : -x ∈ {z ∈ A | 0 < z}) : oddLiftMap f x = -(f ⟨-x, hnx⟩).1 := by
  have hx : x ∉ {z ∈ A | 0 < z} := fun h ↦ by
    have := (mem_filter.mp h).2; have := (mem_filter.mp hnx).2; omega
  simp [oddLiftMap, hx, hnx]

private lemma oddLiftMap_odd {A B : Finset ℤ} (f : {x ∈ A | 0 < x} → {y ∈ B | 0 < y}) (x : ℤ) :
    oddLiftMap f (-x) = -oddLiftMap f x := by
  by_cases hx : x ∈ {z ∈ A | 0 < z}
  · have hnx : -(-x) ∈ {z ∈ A | 0 < z} := by simpa using hx
    rw [oddLiftMap_neg_of f hnx, show (⟨-(-x), hnx⟩ : {z ∈ A | 0 < z}) = ⟨x, hx⟩ from
      Subtype.ext (neg_neg _)]
    simp [oddLiftMap, hx]
  · by_cases hnx : -x ∈ {z ∈ A | 0 < z}
    · rw [oddLiftMap_neg_of f hnx]; simp [oddLiftMap, hnx]
    · simp [oddLiftMap, hx, hnx]

private lemma card_isTypeD_signedCompl {n k : ℕ} {B : Finset ℤ}
    (hB : B ∈ validBlocks n) (hcard : #B = k + 1) :
    #{R : Finpartition (signedIcc (n + 1) \ (B ∪ B.negMap)) | R.IsTypeD} = bellTypeD (n - k) := by
  let s := signedIcc (n + 1); let u := B ∪ B.negMap; let t := signedIcc (n - k)
  let m : ℤ := ((n + 1 : ℕ) : ℤ); have hu_sub : u ⊆ s := validBlocks_union_subset hB
  let u₁ := s \ u
  have h0₁ : (0 : ℤ) ∈ u₁ := validBlocks_zero_mem_compl hB
  have h0₂ : (0 : ℤ) ∈ t := zero_mem_signedIcc _
  have hneg₁ : u₁.negMap = u₁ := validBlocks_compl_negMap n B
  have hneg₂ : t.negMap = t := negMap_signedIcc _
  let posComp : Finset ℤ := {x ∈ u₁ | 0 < x}; let posU : Finset ℤ := {x ∈ u | 0 < x}
  have hposU_card : #posU = k + 1 := by
    change #{x ∈ u | 0 < x} = _
    rw [← validBlocks_image_abs_eq hB, card_image_of_injOn (validBlocks_injOn_abs hB), hcard]
  have hposS : {x ∈ s | 0 < x} = Icc 1 m := by
    ext x; simp only [s, mem_filter, mem_signedIcc, mem_Icc]; omega
  have hposComp : posComp = Icc 1 m \ posU := by
    rw [← hposS]; ext x; simp only [posComp, posU, u₁, mem_sdiff, mem_filter]; tauto
  have hposU_sub : posU ⊆ Icc 1 m := by
    rw [← hposS]; intro x hx; rcases mem_filter.mp hx with ⟨hxU, hxpos⟩
    exact mem_filter.mpr ⟨hu_sub hxU, hxpos⟩
  have hcard_posComp : #posComp = n - k := by
    rw [hposComp, card_sdiff_of_subset hposU_sub, Int.card_Icc, hposU_card]; omega
  let posT : Finset ℤ := {y ∈ t | 0 < y}
  have hposT : posT = Icc 1 ((n - k : ℕ) : ℤ) := by
    ext y; simp only [posT, t, mem_filter, mem_signedIcc, mem_Icc]; omega
  have hcard_posT : #posT = n - k := by rw [hposT, Int.card_Icc]; omega
  let f : posComp ≃ posT :=
    ((posComp.orderIsoOfFin hcard_posComp).symm.trans (posT.orderIsoOfFin hcard_posT)).toEquiv
  have hmem : ∀ {A C : Finset ℤ}, (0 : ℤ) ∈ C → A.negMap = A → C.negMap = C →
      ∀ (g : {x ∈ A | 0 < x} → {y ∈ C | 0 < y}) {x : ℤ}, x ∈ A → oddLiftMap g x ∈ C :=
    fun {A C} h0C hnegA hnegC g {x} hx ↦ by
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · have hnx : -x ∈ {z ∈ A | 0 < z} := mem_filter.mpr
          ⟨by have h2 : -x ∈ A.negMap := neg_mem_negMap.mpr hx; rwa [hnegA] at h2, by omega⟩
        rw [oddLiftMap_neg_of g hnx]
        have h2 : -(g ⟨-x, hnx⟩).1 ∈ C.negMap := neg_mem_negMap.mpr (mem_filter.mp (g _).2).1
        rwa [hnegC] at h2
      · have h0 : (0 : ℤ) ∉ {z ∈ A | 0 < z} := fun h ↦ by have := (mem_filter.mp h).2; omega
        simpa [oddLiftMap, h0] using h0C
      · have hxP : x ∈ {z ∈ A | 0 < z} := mem_filter.mpr ⟨hx, hgt⟩
        simpa [oddLiftMap, hxP] using (mem_filter.mp (g ⟨x, hxP⟩).2).1
  have hsym : ∀ {A C : Finset ℤ}, A.negMap = A →
      ∀ (g : {x ∈ A | 0 < x} ≃ {y ∈ C | 0 < y}) {x : ℤ}, x ∈ A →
        oddLiftMap g.symm (oddLiftMap g x) = x := fun {A C} hnegA g {x} hx ↦ by
    have hpos_c : ∀ {y : ℤ} (hy : y ∈ {z ∈ A | 0 < z}), oddLiftMap g.symm (oddLiftMap g y) = y :=
      fun {y} hy ↦ by
        have h1 : oddLiftMap g y = (g ⟨y, hy⟩).1 := by simp [oddLiftMap, hy]
        have h2 : oddLiftMap g.symm (g ⟨y, hy⟩).1 = (g.symm (g ⟨y, hy⟩)).1 := by
          simp [oddLiftMap, (g ⟨y, hy⟩).2]
        rw [h1, h2]; exact congrArg Subtype.val (g.symm_apply_apply ⟨y, hy⟩)
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hnx : -x ∈ {z ∈ A | 0 < z} := mem_filter.mpr
        ⟨by have h2 : -x ∈ A.negMap := neg_mem_negMap.mpr hx; rwa [hnegA] at h2, by omega⟩
      have hx_eq : oddLiftMap g x = -oddLiftMap g (-x) := by rw [← oddLiftMap_odd, neg_neg]
      rw [hx_eq, oddLiftMap_odd, hpos_c hnx, neg_neg]
    · have h0A : (0 : ℤ) ∉ {z ∈ A | 0 < z} := fun h ↦ by have := (mem_filter.mp h).2; omega
      have h0C : (0 : ℤ) ∉ {z ∈ C | 0 < z} := fun h ↦ by have := (mem_filter.mp h).2; omega
      simp [oddLiftMap, h0A, h0C]
    · exact hpos_c (mem_filter.mpr ⟨hx, hgt⟩)
  have hpos_iff : ∀ {A C : Finset ℤ}, A.negMap = A →
      ∀ (g : {x ∈ A | 0 < x} → {y ∈ C | 0 < y}) {x : ℤ}, x ∈ A →
        (0 < oddLiftMap g x ↔ 0 < x) := fun {A C} hnegA g {x} hx ↦ by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hnx : -x ∈ {z ∈ A | 0 < z} := mem_filter.mpr
        ⟨by have h2 : -x ∈ A.negMap := neg_mem_negMap.mpr hx; rwa [hnegA] at h2, by omega⟩
      rw [oddLiftMap_neg_of g hnx]; have := (mem_filter.mp (g ⟨-x, hnx⟩).2).2; omega
    · have h0A : (0 : ℤ) ∉ {z ∈ A | 0 < z} := fun h ↦ by have := (mem_filter.mp h).2; omega
      simp [oddLiftMap, h0A]
    · have hxP : x ∈ {z ∈ A | 0 < z} := mem_filter.mpr ⟨hx, hgt⟩
      have hgx : 0 < (g ⟨x, hxP⟩).1 := (mem_filter.mp (g ⟨x, hxP⟩).2).2
      simpa [oddLiftMap, hxP] using ⟨fun _ ↦ hgt, fun _ ↦ hgx⟩
  let e : ↑u₁ ≃ ↑t :=
    { toFun := fun x ↦ ⟨oddLiftMap f x.1, hmem h0₂ hneg₁ hneg₂ f x.2⟩
      invFun := fun y ↦ ⟨oddLiftMap f.symm y.1, hmem h0₁ hneg₂ hneg₁ f.symm y.2⟩
      left_inv := fun x ↦ Subtype.ext (hsym hneg₁ f x.2)
      right_inv := fun y ↦ Subtype.ext (hsym hneg₂ f.symm y.2) }
  rw [bellTypeD_def]
  refine card_bij (fun R _ ↦ Finpartition.mapSetEquiv e R) ?_ ?_ ?_
  · intro R hR
    exact mem_filter.mpr ⟨mem_univ _, isTypeD_mapSetEquiv_imp h0₁ h0₂ hneg₁ hneg₂ e
      (fun x _ ↦ oddLiftMap_odd f x.1) (fun y _ ↦ oddLiftMap_odd f.symm y.1)
      (fun x ↦ hpos_iff hneg₁ f x.2) (mem_filter.mp hR).2⟩
  · intro R₁ _ R₂ _ heq
    have h := congrArg (Finpartition.mapSetEquiv e.symm) heq
    simpa [Finpartition.mapSetEquiv_symm_self e] using h
  · intro Q hQ
    refine ⟨Finpartition.mapSetEquiv e.symm Q, mem_filter.mpr ⟨mem_univ _,
      isTypeD_mapSetEquiv_imp h0₂ h0₁ hneg₂ hneg₁ e.symm (fun y _ ↦ oddLiftMap_odd f.symm y.1)
        (fun x _ ↦ oddLiftMap_odd f x.1) (fun y ↦ hpos_iff hneg₂ f.symm y.2)
        (mem_filter.mp hQ).2⟩, Finpartition.mapSetEquiv_symm_self e.symm Q⟩

private def pairBlockPartition {n : ℕ} (B : Finset ℤ) (hB : B ∈ validBlocks n) :
    Finpartition (B ∪ B.negMap) where
  parts := {B, B.negMap}
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]; have hdisj := (mem_validBlocks.mp hB).2.2.2
    intro X hX Y hY hne; simp only [mem_coe, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      first | exact absurd rfl hne | exact hdisj | exact hdisj.symm
  sup_parts := by simp only [sup_insert, sup_singleton, id_eq]
  bot_notMem h := by
    have hm := (mem_validBlocks.mp hB).2.1
    simp only [bot_eq_empty, mem_insert, mem_singleton] at h
    rcases h with rfl | hNe
    · exact notMem_empty _ hm
    · have hnm : -((n + 1 : ℕ) : ℤ) ∈ B.negMap := mem_negMap.mpr (by simpa using hm)
      rw [← hNe] at hnm; exact notMem_empty _ hnm

private lemma card_typeD_part_succ_eq {n k : ℕ} {B : Finset ℤ}
    (hB : B ∈ validBlocks n) (hcard : #B = k + 1) :
    #{P : Finpartition (signedIcc (n + 1)) | P.IsTypeD ∧ P.part ((n + 1 : ℕ) : ℤ) = B} =
      bellTypeD (n - k) := by
  let s := signedIcc (n + 1); let u := B ∪ B.negMap; let m : ℤ := ((n + 1 : ℕ) : ℤ)
  rcases mem_validBlocks.mp hB with ⟨_, hmB, h0B, hdisjB⟩
  have hu_sub : u ⊆ s := validBlocks_union_subset hB
  have h0u : (0 : ℤ) ∉ u := by
    simp only [u, mem_union, mem_negMap, neg_zero, or_self]; exact h0B
  have h0s : (0 : ℤ) ∈ s := zero_mem_signedIcc (n + 1)
  have hB_ne : B ≠ B.negMap := fun h ↦ disjoint_left.mp hdisjB hmB (h ▸ hmB)
  have hpair_sub : ∀ {P : Finpartition s}, P.IsTypeD → P.part m = B →
      ({B, B.negMap} : Finset (Finset ℤ)) ⊆ P.parts := fun {P} hPD hpart X hX ↦ by
    have hBm : B ∈ P.parts := hpart ▸ P.part_mem.mpr (mem_signedIcc.mpr ⟨by omega, le_rfl⟩)
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl <;> [exact hBm; exact hPD.isSigned.negMap_mem_parts hBm]
  have hbi : s \ ({B, B.negMap} : Finset (Finset ℤ)).biUnion id = s \ u := by simp [u]
  let Ppair := pairBlockPartition B hB
  rw [← card_isTypeD_signedCompl hB hcard]
  refine card_bij (fun P hP ↦
    (P.sdiffParts (hpair_sub (mem_filter.mp hP).2.1 (mem_filter.mp hP).2.2)).copy hbi) ?_ ?_ ?_
  · intro P hP
    rcases (mem_filter.mp hP).2 with ⟨hPD, hpart⟩; have hPsig := hPD.isSigned
    let R := (P.sdiffParts (hpair_sub hPD hpart)).copy hbi
    have hR_parts : R.parts = P.parts \ {B, B.negMap} := rfl
    have hR_sig : R.IsSigned := by
      rw [Finpartition.isSigned_iff]; refine ⟨mem_sdiff.mpr ⟨h0s, h0u⟩, ?_, ?_⟩
      · intro C hC; rw [hR_parts, mem_sdiff] at hC ⊢
        refine ⟨hPsig.negMap_mem_parts hC.1, fun hnegT ↦ hC.2 ?_⟩
        simp only [mem_insert, mem_singleton] at hnegT ⊢
        rcases hnegT with h | h
        · exact Or.inr (by rw [← h, negMap_negMap])
        · exact Or.inl (by simpa using congrArg negMap h)
      · intro C hC hneg; rw [hR_parts, mem_sdiff] at hC
        exact hPsig.zero_mem_of_negMap_eq hC.1 hneg
    have hR_part0 : R.part 0 = P.part 0 := by
      have h0mem : P.part 0 ∈ R.parts := by
        rw [hR_parts, mem_sdiff]; refine ⟨hPsig.part_zero_mem, fun h ↦ ?_⟩
        have h0in : (0 : ℤ) ∈ P.part 0 := P.mem_part_self.mpr h0s
        simp only [mem_insert, mem_singleton] at h
        rcases h with h | h
        · exact h0B (h ▸ h0in)
        · exact h0B (by simpa using (h ▸ h0in : (0 : ℤ) ∈ B.negMap))
      exact R.part_eq_of_mem h0mem (P.mem_part_self.mpr h0s)
    have hpos_eq : R.posZeroBlock = P.posZeroBlock := by
      ext x; simp only [Finpartition.mem_posZeroBlock, hR_part0]
    refine mem_filter.mpr ⟨mem_univ _, (Finpartition.isTypeD_iff R).mpr ?_⟩
    rw [Finpartition.isTypeD_iff] at hPD; exact ⟨hR_sig, hpos_eq ▸ hPD.2⟩
  · intro P₁ hP₁ P₂ hP₂ heq
    have hT₁ := hpair_sub (mem_filter.mp hP₁).2.1 (mem_filter.mp hP₁).2.2
    have hT₂ := hpair_sub (mem_filter.mp hP₂).2.1 (mem_filter.mp hP₂).2.2
    have hparts_eq : P₁.parts \ {B, B.negMap} = P₂.parts \ {B, B.negMap} :=
      congrArg Finpartition.parts heq
    ext C; by_cases hC : C ∈ ({B, B.negMap} : Finset (Finset ℤ))
    · exact ⟨fun _ ↦ hT₂ hC, fun _ ↦ hT₁ hC⟩
    · have h1 : C ∈ P₁.parts ↔ C ∈ P₁.parts \ {B, B.negMap} := by simp [mem_sdiff, hC]
      have h2 : C ∈ P₂.parts ↔ C ∈ P₂.parts \ {B, B.negMap} := by simp [mem_sdiff, hC]
      rw [h1, hparts_eq, ← h2]
  · intro R hR
    have hRD := (mem_filter.mp hR).2; have hRsig := hRD.isSigned
    let P := Finpartition.disjUnionCompl hu_sub Ppair R
    have hP_parts : P.parts = {B, B.negMap} ∪ R.parts :=
      Finpartition.parts_disjUnionCompl hu_sub Ppair R
    have hP_part_m : P.part m = B := by
      rw [Finpartition.part_disjUnionCompl_of_mem hu_sub Ppair R (mem_union_left _ hmB)]
      exact Ppair.part_eq_of_mem (mem_insert_self _ _) hmB
    have hP_part0 : P.part 0 = R.part 0 :=
      Finpartition.part_disjUnionCompl_of_notMem hu_sub Ppair R h0s h0u
    have hP_sig : P.IsSigned := by
      rw [Finpartition.isSigned_iff]; refine ⟨h0s, ?_, ?_⟩
      · intro C hC; rw [hP_parts, mem_union] at hC ⊢
        rcases hC with hCT | hCR
        · simp only [mem_insert, mem_singleton] at hCT
          rcases hCT with rfl | rfl
          · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
          · rw [negMap_negMap]; exact Or.inl (mem_insert_self _ _)
        · exact Or.inr (hRsig.negMap_mem_parts hCR)
      · intro C hC hneg; rw [hP_parts, mem_union] at hC
        rcases hC with hCT | hCR
        · simp only [mem_insert, mem_singleton] at hCT; exfalso
          rcases hCT with rfl | rfl
          · exact hB_ne hneg.symm
          · exact hB_ne (by simpa [negMap_negMap] using hneg)
        · exact hRsig.zero_mem_of_negMap_eq hCR hneg
    have hpos_eq : P.posZeroBlock = R.posZeroBlock := by
      ext x; simp only [Finpartition.mem_posZeroBlock, hP_part0]
    refine ⟨P, mem_filter.mpr ⟨mem_univ _, ?_, hP_part_m⟩, ?_⟩
    · rw [Finpartition.isTypeD_iff] at hRD ⊢; exact ⟨hP_sig, hpos_eq ▸ hRD.2⟩
    · have hdisj_parts : Disjoint ({B, B.negMap} : Finset (Finset ℤ)) R.parts := by
        change Disjoint Ppair.parts R.parts; exact Finpartition.disjoint_parts_compl Ppair R
      ext C; change C ∈ P.parts \ {B, B.negMap} ↔ C ∈ R.parts
      rw [hP_parts, union_sdiff_cancel_left hdisj_parts]

private lemma case1_typeD_count (n : ℕ) :
    #{P : Finpartition (signedIcc (n + 1)) | P.IsTypeD ∧ ((n + 1 : ℕ) : ℤ) ∉ P.posZeroBlock} =
      ∑ k ∈ range (n + 1), 2 ^ k * n.choose k * bellTypeD (n - k) := by
  let s := signedIcc (n + 1); let m : ℤ := ((n + 1 : ℕ) : ℤ)
  let S₁ : Finset (Finpartition s) := {P : Finpartition s | P.IsTypeD ∧ m ∉ P.posZeroBlock}
  have hm_mem_s : m ∈ s := mem_signedIcc.mpr ⟨by omega, le_rfl⟩
  have hmaps : ∀ P ∈ S₁, P.part m ∈ validBlocks n := fun P hP ↦ by
    rcases (mem_filter.mp hP).2 with ⟨hPD, hm_not⟩
    have h0_not : (0 : ℤ) ∉ P.part m := fun h ↦ by
      have heq : P.part m = P.part 0 := P.eq_of_mem_parts (P.part_mem.mpr hm_mem_s)
        hPD.isSigned.part_zero_mem h (P.mem_part_self.mpr hPD.isSigned.zero_mem)
      exact hm_not (Finpartition.mem_posZeroBlock.mpr
        ⟨heq ▸ P.mem_part_self.mpr hm_mem_s, by omega⟩)
    exact mem_validBlocks.mpr ⟨P.part_subset m, P.mem_part_self.mpr hm_mem_s, h0_not,
      hPD.isSigned.disjoint_negMap_of_zero_notMem (P.part_mem.mpr hm_mem_s) h0_not⟩
  have hfiber_eq : ∀ B ∈ validBlocks n,
      #{P ∈ S₁ | P.part m = B} = #{P : Finpartition s | P.IsTypeD ∧ P.part m = B} := by
    intro B hB; refine congrArg card ?_; ext P; simp only [S₁, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨⟨hPD, _⟩, hp⟩ ↦ ⟨hPD, hp⟩, fun ⟨hPD, hp⟩ ↦ ⟨⟨hPD, fun hm_pos ↦ ?_⟩, hp⟩⟩
    have heq : P.part m = P.part 0 := P.eq_of_mem_parts (P.part_mem.mpr hm_mem_s)
      hPD.isSigned.part_zero_mem (P.mem_part_self.mpr hm_mem_s)
      (Finpartition.mem_posZeroBlock.mp hm_pos).1
    exact (mem_validBlocks.mp hB).2.2.1 (hp ▸ heq ▸ P.mem_part_self.mpr hPD.isSigned.zero_mem)
  have hfiber2 :
      ∑ B ∈ validBlocks n, #{P : Finpartition s | P.IsTypeD ∧ P.part m = B} =
        ∑ k ∈ range (n + 1), ∑ B ∈ (validBlocks n).filter (fun B ↦ #B = k + 1),
          #{P : Finpartition s | P.IsTypeD ∧ P.part m = B} := by
    rw [← sum_fiberwise_of_maps_to (s := validBlocks n) (t := range (n + 1)) (g := fun B ↦ #B - 1)
      (f := fun B ↦ #{P : Finpartition s | P.IsTypeD ∧ P.part m = B})]
    · refine sum_congr rfl fun k _ ↦ sum_congr ?_ fun _ _ ↦ rfl
      ext B; simp only [mem_filter]
      exact and_congr_right fun hB ↦ by have := (validBlocks_card_bounds hB).1; omega
    · intro B hB; have := (validBlocks_card_bounds hB).2; exact mem_range.mpr (by omega)
  change #S₁ = _
  rw [card_eq_sum_card_fiberwise hmaps, sum_congr rfl hfiber_eq, hfiber2]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hterm : ∀ B ∈ (validBlocks n).filter (fun B ↦ #B = k + 1),
      #{P : Finpartition s | P.IsTypeD ∧ P.part m = B} = bellTypeD (n - k) := fun B hB ↦ by
    rcases mem_filter.mp hB with ⟨hBv, hBc⟩; exact card_typeD_part_succ_eq hBv hBc
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_validBlocks_card_eq hk_le]

/-! ### Helper infrastructure for Case 2 ($n + 1$ belongs to the zero-block) -/

private lemma pairedBlockCount_le_of_posZeroBlock {n : ℕ}
    {P : Finpartition (signedIcc n)} (hP : P.IsSigned) :
    P.pairedBlockCount + #P.posZeroBlock ≤ n := by
  have hsum : ∑ B ∈ P.parts, #B = #(signedIcc n) := by
    simpa [P.biUnion_parts] using (card_biUnion (s := P.parts) (t := id)
      (fun A hA B hB hne ↦ P.disjoint hA hB hne)).symm
  have hdisj_pn : Disjoint P.posZeroBlock P.posZeroBlock.negMap :=
    disjoint_left.mpr fun x hx hnx ↦ by
      have := (Finpartition.mem_posZeroBlock.mp hx).2
      have := (Finpartition.mem_posZeroBlock.mp (mem_negMap.mp hnx)).2; omega
  have h0_not : (0 : ℤ) ∉ P.posZeroBlock ∪ P.posZeroBlock.negMap := by
    simp only [mem_union, mem_negMap, neg_zero, Finpartition.mem_posZeroBlock]; omega
  have hsub0 : insert (0 : ℤ) (P.posZeroBlock ∪ P.posZeroBlock.negMap) ⊆ P.part 0 := by
    intro x hx; simp only [mem_insert, mem_union, mem_negMap] at hx
    rcases hx with rfl | hx | hnx
    · exact P.mem_part_self.mpr hP.zero_mem
    · exact (Finpartition.mem_posZeroBlock.mp hx).1
    · exact hP.neg_mem_part_zero_iff.mp (by simpa using (Finpartition.mem_posZeroBlock.mp hnx).1)
  have hcard0 : 2 * #P.posZeroBlock + 1 ≤ #(P.part 0) := by
    have hc := card_le_card hsub0
    rw [card_insert_of_notMem h0_not, card_union_of_disjoint hdisj_pn, card_negMap] at hc; omega
  have hrest : #(P.parts.erase (P.part 0)) ≤ ∑ B ∈ P.parts.erase (P.part 0), #B := by
    calc #(P.parts.erase (P.part 0)) = ∑ _B ∈ P.parts.erase (P.part 0), 1 := by simp
      _ ≤ ∑ B ∈ P.parts.erase (P.part 0), #B := sum_le_sum fun B hB ↦
          card_pos.mpr (P.nonempty_of_mem_parts (erase_subset _ _ hB))
  have hsplit : #(P.parts.erase (P.part 0)) + #(P.part 0) ≤ ∑ B ∈ P.parts, #B := by
    rw [← add_sum_erase _ _ hP.part_zero_mem]; omega
  have hcnt : #(P.parts.erase (P.part 0)) = 2 * P.pairedBlockCount := by
    have := card_erase_add_one hP.part_zero_mem
    have := hP.card_parts_eq_two_mul_pairedBlockCount_add_one; omega
  rw [hsum, card_signedIcc, hcnt] at hsplit; omega

private lemma case2_typeD_count (n : ℕ) :
    #{P : Finpartition (signedIcc (n + 1)) | P.IsTypeD ∧ ((n + 1 : ℕ) : ℤ) ∈ P.posZeroBlock} =
      ∑ i ∈ Icc 1 n, n.choose i * ∑ k ∈ range (n - i + 1),
        2 ^ (n - i - k) * (n - i).stirlingSecond k := by
  let s := signedIcc (n + 1); let m : ℤ := ((n + 1 : ℕ) : ℤ); let U : Finset ℤ := Icc 1 (n : ℤ)
  have hU_card : #U = n := by rw [Int.card_Icc]; omega
  let S₂ : Finset (Finpartition s) := {P : Finpartition s | P.IsTypeD ∧ m ∈ P.posZeroBlock}
  let validPos : Finset (Finset ℤ) := U.powerset.filter fun I' ↦ 1 ≤ #I'
  have hmaps : ∀ P ∈ S₂, P.posZeroBlock.erase m ∈ validPos := fun P hP ↦ by
    rcases (mem_filter.mp hP).2 with ⟨hPD, hm_in⟩
    have hsub : P.posZeroBlock.erase m ⊆ U := fun x hx ↦ by
      rcases mem_erase.mp hx with ⟨hxm, hxpos⟩
      have := mem_Icc.mp (Finpartition.posZeroBlock_subset_Icc (n + 1) P hxpos)
      exact mem_Icc.mpr ⟨this.1, by omega⟩
    have h2 : 2 ≤ #P.posZeroBlock := by
      rw [Finpartition.isTypeD_def] at hPD
      exact hPD.2.elim (fun h0 ↦ absurd (card_pos.mpr ⟨m, hm_in⟩) (by omega)) id
    have := card_erase_add_one hm_in
    exact mem_filter.mpr ⟨mem_powerset.mpr hsub, by omega⟩
  have hfiber_part :
      ∑ I' ∈ validPos, #{P ∈ S₂ | P.posZeroBlock.erase m = I'} =
        ∑ i ∈ Icc 1 n, ∑ I' ∈ U.powersetCard i, #{P ∈ S₂ | P.posZeroBlock.erase m = I'} := by
    rw [← sum_fiberwise_of_maps_to (s := validPos) (t := Icc 1 n) (g := card)
      (f := fun I' ↦ #{P ∈ S₂ | P.posZeroBlock.erase m = I'})]
    · refine sum_congr rfl fun i hi ↦ sum_congr ?_ fun _ _ ↦ rfl
      ext I'; simp only [validPos, mem_filter, mem_powerset, mem_powersetCard, mem_Icc] at hi ⊢
      exact ⟨fun ⟨⟨h, _⟩, hc⟩ ↦ ⟨h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨⟨h, hc ▸ hi.1⟩, hc⟩⟩
    · intro I' hI'; rcases mem_filter.mp hI' with ⟨hI'p, h1⟩
      exact mem_Icc.mpr ⟨h1, hU_card ▸ card_le_card (mem_powerset.mp hI'p)⟩
  have hinner : ∀ i ∈ Icc 1 n, ∀ I' ∈ U.powersetCard i,
      #{P ∈ S₂ | P.posZeroBlock.erase m = I'} =
        ∑ k ∈ range (n - i + 1), 2 ^ (n - i - k) * (n - i).stirlingSecond k := by
    intro i hi I' hI'; rcases mem_powersetCard.mp hI' with ⟨hI'U, hI'card⟩
    have hm_not : m ∉ I' := fun hm_in ↦ by have := (mem_Icc.mp (hI'U hm_in)).2; omega
    let I := insert m I'
    have hI_sub : I ⊆ Icc 1 m := fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hxI'
      · exact mem_Icc.mpr ⟨by omega, le_rfl⟩
      · have := mem_Icc.mp (hI'U hxI'); exact mem_Icc.mpr ⟨this.1, by omega⟩
    have hI_card : #I = i + 1 := by rw [card_insert_of_notMem hm_not, hI'card]
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hset_eq : #{P ∈ S₂ | P.posZeroBlock.erase m = I'} =
        #{P : Finpartition s | P.IsSigned ∧ P.posZeroBlock = I} := by
      refine congrArg card ?_; ext P; simp only [S₂, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨⟨hPD, hm_in⟩, h⟩ ↦ ⟨hPD.isSigned, by dsimp [I]; rw [← h, insert_erase hm_in]⟩,
        fun ⟨hPsig, hpos⟩ ↦ ⟨⟨(Finpartition.isTypeD_iff P).mpr
          ⟨hPsig, by rw [hpos, hI_card]; omega⟩, hpos ▸ mem_insert_self _ _⟩,
          hpos ▸ erase_insert hm_not⟩⟩
    rw [hset_eq]
    have hmaps_k : ∀ P ∈ ({P : Finpartition s | P.IsSigned ∧ P.posZeroBlock = I} : Finset _),
        P.pairedBlockCount ∈ range (n - i + 1) := fun P hP ↦ by
      rcases (mem_filter.mp hP).2 with ⟨hPsig, hpos⟩
      have hle := pairedBlockCount_le_of_posZeroBlock hPsig; rw [hpos, hI_card] at hle
      exact mem_range.mpr (by omega)
    rw [card_eq_sum_card_fiberwise hmaps_k]
    refine sum_congr rfl fun k _ ↦ ?_
    have hset_k :
        #{P ∈ ({P : Finpartition s | P.IsSigned ∧ P.posZeroBlock = I} : Finset _) |
            P.pairedBlockCount = k} =
          #{P : Finpartition s | P.IsSigned ∧ P.posZeroBlock = I ∧ P.pairedBlockCount = k} := by
      refine congrArg card ?_; ext P; simp only [mem_filter, mem_univ, true_and, and_assoc]
    rw [hset_k, Finpartition.card_isSigned_posZeroBlock_eq hI_sub k, hI_card,
      show n + 1 - (i + 1) = n - i by omega]
  change #S₂ = _
  rw [card_eq_sum_card_fiberwise hmaps, hfiber_part]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_congr rfl (hinner i hi), sum_const, smul_eq_mul, card_powersetCard, hU_card]

/-! ### Main recurrence theorem (Theorem 2.2) and Example 2.3 evaluations -/

/-- Recurrence relation for type $D$ Bell numbers:
$D(n + 1) = \sum_{i=1}^{n} \binom{n}{i} \sum_{k=0}^{n - i} 2^{n - i - k} S(n - i, k) +
\sum_{k=0}^{n} 2^k \binom{n}{k} D(n - k)$
for all $n \in \mathbb{N}$, proved combinatorially by splitting according to whether $n + 1$ lies
outside or inside the zero-block. -/
theorem bellTypeD_succ (n : ℕ) :
    bellTypeD (n + 1) =
      ∑ i ∈ Icc 1 n,
        n.choose i * ∑ k ∈ range (n - i + 1), 2 ^ (n - i - k) * (n - i).stirlingSecond k +
      ∑ k ∈ range (n + 1), 2 ^ k * n.choose k * bellTypeD (n - k) := by
  rw [bellTypeD_def]
  let S₀ : Finset (Finpartition (signedIcc (n + 1))) :=
    {P : Finpartition (signedIcc (n + 1)) | P.IsTypeD}
  have hsplit := card_filter_add_card_filter_not (s := S₀)
    (fun P ↦ ((n + 1 : ℕ) : ℤ) ∈ P.posZeroBlock)
  have h2 : #(S₀.filter fun P ↦ ((n + 1 : ℕ) : ℤ) ∈ P.posZeroBlock) =
      #{P : Finpartition (signedIcc (n + 1)) | P.IsTypeD ∧ ((n + 1 : ℕ) : ℤ) ∈ P.posZeroBlock} :=
    congrArg card (by ext P; simp [S₀])
  have h1 : #(S₀.filter fun P ↦ ((n + 1 : ℕ) : ℤ) ∉ P.posZeroBlock) =
      #{P : Finpartition (signedIcc (n + 1)) | P.IsTypeD ∧ ((n + 1 : ℕ) : ℤ) ∉ P.posZeroBlock} :=
    congrArg card (by ext P; simp [S₀])
  change #S₀ = _
  rw [← hsplit, h2, h1, case2_typeD_count n, case1_typeD_count n]

/-- Closed-interval index formulation of `bellTypeD_succ` over $0 \le k \le n - i$ and
$0 \le k \le n$. -/
theorem bellTypeD_succ_Icc (n : ℕ) :
    bellTypeD (n + 1) =
      ∑ i ∈ Icc 1 n,
        n.choose i * ∑ k ∈ Icc 0 (n - i), 2 ^ (n - i - k) * (n - i).stirlingSecond k +
      ∑ k ∈ Icc 0 n, 2 ^ k * n.choose k * bellTypeD (n - k) := by
  have hIcc : ∀ m : ℕ, Icc 0 m = range (m + 1) := fun m ↦ by
    ext k; simp [mem_Icc, mem_range]
  rw [bellTypeD_succ n]; congr 1
  · refine sum_congr rfl fun i _ ↦ ?_; rw [hIcc (n - i)]
  · rw [hIcc n]

/-- Recurrence expansion for `bellTypeD 3`, yielding $D(3) = 15$. -/
theorem bellTypeD_three_recurrence_example :
    bellTypeD 3 =
      Nat.choose 2 1 * (2 * Nat.stirlingSecond 1 0 + Nat.stirlingSecond 1 1) +
        Nat.choose 2 2 * Nat.stirlingSecond 0 0 +
        (Nat.choose 2 0 * bellTypeD 2 + 2 * Nat.choose 2 1 * bellTypeD 1 +
          2 ^ 2 * Nat.choose 2 2 * bellTypeD 0) ∧
      bellTypeD 3 = 15 := by
  have h := bellTypeD_succ 2
  rw [show Icc 1 2 = {1, 2} from by decide] at h
  simp only [sum_insert, mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, sum_singleton,
    sum_range_succ, range_zero, sum_empty, Nat.reduceSub, Nat.reducePow, pow_zero, pow_one,
    one_mul, zero_add] at h
  refine ⟨by rw [h]; ring, ?_⟩
  rw [h]; norm_num [bellTypeD_two, bellTypeD_one, bellTypeD_zero, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_self, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]

/-- Recurrence expansion for `bellTypeD 4`, yielding $D(4) = 72$. -/
theorem bellTypeD_four_recurrence_example :
    bellTypeD 4 =
      Nat.choose 3 1 *
          (2 ^ 2 * Nat.stirlingSecond 2 0 + 2 * Nat.stirlingSecond 2 1 + Nat.stirlingSecond 2 2) +
        Nat.choose 3 2 * (2 * Nat.stirlingSecond 1 0 + Nat.stirlingSecond 1 1) +
        Nat.choose 3 3 * Nat.stirlingSecond 0 0 +
        (Nat.choose 3 0 * bellTypeD 3 + 2 * Nat.choose 3 1 * bellTypeD 2 +
          2 ^ 2 * Nat.choose 3 2 * bellTypeD 1 + 2 ^ 3 * Nat.choose 3 3 * bellTypeD 0) ∧
      bellTypeD 4 = 72 := by
  have h := bellTypeD_succ 3
  rw [show Icc 1 3 = {1, 2, 3} from by decide] at h
  simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
    not_false_eq_true, sum_singleton, sum_range_succ, range_zero, sum_empty, Nat.reduceSub,
    pow_zero, pow_one, one_mul, zero_add] at h
  have h3 := bellTypeD_three_recurrence_example.2
  refine ⟨by rw [h]; ring, ?_⟩
  rw [h]; norm_num [h3, bellTypeD_two, bellTypeD_one, bellTypeD_zero, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_self, Nat.stirlingSecond_succ_succ,
    Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]

/-- Recurrence expansion for `bellTypeD 5`, yielding $D(5) = 403$. -/
theorem bellTypeD_five_recurrence_example :
    bellTypeD 5 =
      Nat.choose 4 1 *
          (2 ^ 3 * Nat.stirlingSecond 3 0 + 2 ^ 2 * Nat.stirlingSecond 3 1 +
            2 * Nat.stirlingSecond 3 2 + Nat.stirlingSecond 3 3) +
        Nat.choose 4 2 *
          (2 ^ 2 * Nat.stirlingSecond 2 0 + 2 * Nat.stirlingSecond 2 1 + Nat.stirlingSecond 2 2) +
        Nat.choose 4 3 * (2 * Nat.stirlingSecond 1 0 + Nat.stirlingSecond 1 1) +
        Nat.choose 4 4 * Nat.stirlingSecond 0 0 +
        (Nat.choose 4 0 * bellTypeD 4 + 2 * Nat.choose 4 1 * bellTypeD 3 +
          2 ^ 2 * Nat.choose 4 2 * bellTypeD 2 + 2 ^ 3 * Nat.choose 4 3 * bellTypeD 1 +
          2 ^ 4 * Nat.choose 4 4 * bellTypeD 0) ∧
      bellTypeD 5 = 403 := by
  have h := bellTypeD_succ 4
  rw [show Icc 1 4 = {1, 2, 3, 4} from by decide] at h
  simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
    not_false_eq_true, sum_singleton, sum_range_succ, range_zero, sum_empty, Nat.reduceSub,
    pow_zero, pow_one, one_mul, zero_add] at h
  have h3 := bellTypeD_three_recurrence_example.2; have h4 := bellTypeD_four_recurrence_example.2
  refine ⟨by rw [h]; ring, ?_⟩
  rw [h]; norm_num [h4, h3, bellTypeD_two, bellTypeD_one, bellTypeD_zero, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_self, Nat.stirlingSecond_succ_succ,
    Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]

end Papers.arxiv_2504_16522
