module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Zhiyi Liu, Lihua Feng,
   Yongtao Li, "Two results on set families: Sturdiness and intersection", arXiv:2508.19723,
   https://arxiv.org/abs/2508.19723 (DOI: https://doi.org/10.1016/j.jcta.2025.106153).
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19723.SeparatedFiberCounting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Prefix-Weight Convexity and Theorem `\label{t3}` for Separated Families

Repaired discrete-convexity proof of Theorem `\label{t3}` (and its equal-uniformity
specialization $\ell = \ell'$) from Sections 1.2 and 3.3 of Yongjiang Wu, Zhiyi Liu, Lihua Feng,
and Yongtao Li, *Two results on set families: Sturdiness and intersection* (`arXiv:2508.19723`,
`Frankl_sProblem.tex`).

## Main declarations

- **Prefix weights (`Papers.arxiv_2508_19723`)**:
  `fPrefixWeight`, `gPrefixWeight`.
- **Main theorem for separated families**:
  `card_add_le_max_separated`, `card_add_le_separated_of_eq`.

## Source correspondence

- `Frankl_sProblem.tex` Section 1.2 (`lines 213–228`): Theorem `\label{t3}` and the $\ell = \ell'$
  specialization.
- `Frankl_sProblem.tex` Section 3.3 (`lines 625–685`): repaired proof of Theorem `\label{t3}` via
  discrete convexity of `fPrefixWeight` and `gPrefixWeight`.

## Formalization Notes

In `Frankl_sProblem.tex` Section 3.3 (`lines 672–679`), the proof claims $\omega_1(j + t) \ge
\omega_2(j + t)$, monotonicity $f(a + 1) \ge f(a)$, and $f(a) \ge g(a)$ on $[t, \ell']$, all of
which fail at $(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$ (proved in `SeparatedApplications`).
Theorem `\label{t3}` itself holds and is proved here via discrete convexity.
-/

public section

namespace Papers.arxiv_2508_19723

open Finset

section TheoremT3

/-- Sum of weights of $(\mathcal{K}_k(a, \ell, t), \mathcal{S}_k(a, \ell'))$. -/
def fPrefixWeight (k n ℓ ℓ' t a : ℕ) : ℕ :=
  familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k a ℓ t) +
    familyWeightNat (sepWeightNat k n ℓ') (containPrefix k a ℓ')

/-- Definitional unfolding of `fPrefixWeight`. -/
lemma fPrefixWeight_def (k n ℓ ℓ' t a : ℕ) :
    fPrefixWeight k n ℓ ℓ' t a =
      familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k a ℓ t) +
        familyWeightNat (sepWeightNat k n ℓ') (containPrefix k a ℓ') := by rfl

/-- Sum of weights of $(\mathcal{S}_k(a, \ell), \mathcal{K}_k(a, \ell', t))$. -/
def gPrefixWeight (k n ℓ ℓ' t a : ℕ) : ℕ :=
  familyWeightNat (sepWeightNat k n ℓ) (containPrefix k a ℓ) +
    familyWeightNat (sepWeightNat k n ℓ') (intersectPrefix k a ℓ' t)

/-- Definitional unfolding of `gPrefixWeight`. -/
lemma gPrefixWeight_def (k n ℓ ℓ' t a : ℕ) :
    gPrefixWeight k n ℓ ℓ' t a =
      familyWeightNat (sepWeightNat k n ℓ) (containPrefix k a ℓ) +
        familyWeightNat (sepWeightNat k n ℓ') (intersectPrefix k a ℓ' t) := by rfl

private def prefixAddDiff (k n ℓ t a : ℕ) : ℕ :=
  a.choose (t - 1) *
    ∑ j ∈ Iic (ℓ - t), (k - a - 1).choose j * sepWeightNat k n ℓ (j + t)

private def prefixDropDiff (k n ℓ' a : ℕ) : ℕ :=
  ∑ j ∈ Iic (ℓ' - a), (k - a - 1).choose j * sepWeightNat k n ℓ' (j + a)

private lemma disjoint_fin_tail {k a : ℕ} :
    Disjoint (finInitialSegment k a) (Finset.univ.filter fun x : Fin k ↦ a < x.val) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 : x.val < a := mem_finInitialSegment.mp hx1
  have h2 : a < x.val := (mem_filter.mp hx2).2
  omega

private lemma card_fin_tail {k a : ℕ} (hak : a < k) :
    #(Finset.univ.filter fun x : Fin k ↦ a < x.val) = k - a - 1 := by
  have hsplit : Finset.univ =
      finInitialSegment k (a + 1) ∪ (Finset.univ.filter fun x : Fin k ↦ a < x.val) := by
    ext x
    simp only [mem_univ, mem_union, mem_finInitialSegment, mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (finInitialSegment k (a + 1))
      (Finset.univ.filter fun x : Fin k ↦ a < x.val) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx1 : x.val < a + 1 := mem_finInitialSegment.mp h1
    have hx2 : a < x.val := (mem_filter.mp h2).2
    omega
  have hcard : k = (a + 1) + #(Finset.univ.filter fun x : Fin k ↦ a < x.val) := by
    have h1 := congrArg Finset.card hsplit
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint hdisj,
      card_finInitialSegment_of_le (by omega : a + 1 ≤ k)] at h1
    exact h1
  omega

private lemma familyWeightNat_intersectPrefix_succ {k n ℓ t a : ℕ} (ht : 1 ≤ t)
    (hat : t ≤ a) (hℓt : t ≤ ℓ) (hak : a < k) :
    familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k (a + 1) ℓ t) =
      familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k a ℓ t) +
        prefixAddDiff k n ℓ t a := by
  let a₀ : Fin k := ⟨a, hak⟩
  let tail : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ a < x.val
  let Δ := (intersectPrefix k (a + 1) ℓ t) \ (intersectPrefix k a ℓ t)
  have hsub : intersectPrefix k a ℓ t ⊆ intersectPrefix k (a + 1) ℓ t := by
    intro K hK
    rcases mem_intersectPrefix.mp hK with ⟨hKc, hKi⟩
    refine mem_intersectPrefix.mpr ⟨hKc, hKi.trans (card_le_card fun z hz ↦ ?_)⟩
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1,
      finInitialSegment_mono (Nat.le_succ a) (mem_inter.mp hz).2⟩
  have hdiff_eq : Δ = (powersetCardLe ℓ Finset.univ).filter fun K ↦
      #(K ∩ finInitialSegment k a) = t - 1 ∧ a₀ ∈ K := by
    ext K
    simp only [Δ, mem_sdiff, mem_intersectPrefix, mem_filter]
    constructor
    · rintro ⟨⟨hKc, hKi1⟩, hnot⟩
      have hlt : #(K ∩ finInitialSegment k a) < t := by
        by_contra hge
        exact hnot ⟨hKc, le_of_not_gt hge⟩
      have ha₀ : a₀ ∈ K := by
        by_contra ha_not
        have hEq : K ∩ finInitialSegment k (a + 1) = K ∩ finInitialSegment k a := by
          rw [finInitialSegment_succ hak, inter_insert_of_notMem ha_not]
        rw [hEq] at hKi1
        omega
      have hcard_succ : #(K ∩ finInitialSegment k (a + 1)) = #(K ∩ finInitialSegment k a) + 1 := by
        rw [finInitialSegment_succ hak, inter_insert_of_mem ha₀, card_insert_of_notMem]
        exact fun hm ↦ by
          have := mem_finInitialSegment.mp (mem_inter.mp hm).2
          simp [a₀] at this
      exact ⟨mem_powersetCardLe.mpr ⟨subset_univ _, hKc⟩, by omega, ha₀⟩
    · rintro ⟨hKc, hcard, ha₀⟩
      have hKc' := (mem_powersetCardLe.mp hKc).2
      have hcard_succ : #(K ∩ finInitialSegment k (a + 1)) = t := by
        rw [finInitialSegment_succ hak, inter_insert_of_mem ha₀, card_insert_of_notMem, hcard]
        · exact Nat.sub_add_cancel ht
        · exact fun hm ↦ by
            have := mem_finInitialSegment.mp (mem_inter.mp hm).2
            simp [a₀] at this
      exact ⟨⟨hKc', by omega⟩, fun ⟨_, hge⟩ ↦ by omega⟩
  have hsum_split := sum_sdiff hsub (f := fun K : Finset (Fin k) ↦ sepWeightNat k n ℓ #K)
  have hsum_eq : familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k (a + 1) ℓ t) =
      familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k a ℓ t) +
        familyWeightNat (sepWeightNat k n ℓ) Δ := by
    rw [familyWeightNat_def, familyWeightNat_def, familyWeightNat_def, ← hsum_split, add_comm]
  rw [hsum_eq]
  congr 1
  let pairToSet : Finset (Fin k) × Finset (Fin k) → Finset (Fin k) :=
    fun p ↦ insert a₀ (p.1 ∪ p.2)
  let dom1 := (finInitialSegment k a).powersetCard (t - 1)
  let dom2 := (Iic (ℓ - t)).biUnion fun j ↦ tail.powersetCard j
  let dom := dom1 ×ˢ dom2
  have hdisj_it : Disjoint (finInitialSegment k a) tail := disjoint_fin_tail
  have ha₀_not_it : a₀ ∉ finInitialSegment k a := by simp [a₀]
  have ha₀_not_tail : a₀ ∉ tail := by simp [tail, a₀]
  have hΔ_img : Δ = dom.image pairToSet := by
    rw [hdiff_eq]
    ext K
    rw [mem_filter, mem_powersetCardLe, mem_image]
    constructor
    · rintro ⟨⟨_, hKc⟩, hKinter, ha₀K⟩
      let S := K ∩ finInitialSegment k a
      let T := K ∩ tail
      have hK_split : K = insert a₀ (S ∪ T) := by
        ext x
        simp only [mem_insert, mem_union, S, T, mem_inter, mem_finInitialSegment, tail, mem_filter,
          mem_univ, true_and, Fin.ext_iff, a₀]
        constructor
        · intro hxK
          rcases lt_trichotomy x.val a with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hxK, hlt⟩)
          · exact Or.inl heq
          · exact Or.inr (Or.inr ⟨hxK, hgt⟩)
        · rintro (rfl | ⟨hxK, _⟩ | ⟨hxK, _⟩)
          · exact ha₀K
          · exact hxK
          · exact hxK
      have hdisj_ST : Disjoint S T := hdisj_it.mono inter_subset_right inter_subset_right
      have ha₀_not_ST : a₀ ∉ S ∪ T := by
        simp only [mem_union, not_or]
        exact ⟨fun hm ↦ ha₀_not_it (mem_inter.mp hm).2,
          fun hm ↦ ha₀_not_tail (mem_inter.mp hm).2⟩
      have hcard_K : #K = 1 + (t - 1) + #T := by
        conv_lhs => rw [hK_split]
        rw [card_insert_of_notMem ha₀_not_ST, card_union_of_disjoint hdisj_ST, hKinter]
        omega
      refine ⟨(S, T), mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hKinter⟩,
        mem_biUnion.mpr ⟨#T, mem_Iic.mpr (by omega),
          mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩⟩⟩, hK_split.symm⟩
    · rintro ⟨⟨S, T⟩, hmem, rfl⟩
      rcases mem_product.mp hmem with ⟨hS, hT⟩
      rcases mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      rcases mem_biUnion.mp hT with ⟨j, hj, hTj⟩
      rcases mem_powersetCard.mp hTj with ⟨hTsub, hTcard⟩
      have hj_le : j ≤ ℓ - t := mem_Iic.mp hj
      have hdisj_ST : Disjoint S T := hdisj_it.mono hSsub hTsub
      have ha₀_not_ST : a₀ ∉ S ∪ T := by
        simp only [mem_union, not_or]
        exact ⟨fun hm ↦ ha₀_not_it (hSsub hm), fun hm ↦ ha₀_not_tail (hTsub hm)⟩
      have hcard_ins : #(pairToSet (S, T)) = t + j := by
        dsimp only [pairToSet]
        rw [card_insert_of_notMem ha₀_not_ST, card_union_of_disjoint hdisj_ST, hScard, hTcard]
        omega
      have hinter_eq : insert a₀ (S ∪ T) ∩ finInitialSegment k a = S := by
        ext x
        simp only [mem_inter, mem_insert, mem_union]
        constructor
        · rintro ⟨rfl | hxS | hxT, hxseg⟩
          · exact False.elim (ha₀_not_it hxseg)
          · exact hxS
          · exact False.elim (Finset.disjoint_left.mp hdisj_it hxseg (hTsub hxT))
        · intro hxS
          exact ⟨Or.inr (Or.inl hxS), hSsub hxS⟩
      have hcard_le_ℓ : #(pairToSet (S, T)) ≤ ℓ := by omega
      exact ⟨⟨subset_univ _, hcard_le_ℓ⟩, by rw [hinter_eq, hScard], mem_insert_self _ _⟩
  have hinj : Set.InjOn pairToSet (dom : Set (Finset (Fin k) × Finset (Fin k))) := by
    rintro ⟨S₁, T₁⟩ h1 ⟨S₂, T₂⟩ h2 hEq
    rcases mem_product.mp (mem_coe.mp h1) with ⟨hS₁, hT₁⟩
    rcases mem_product.mp (mem_coe.mp h2) with ⟨hS₂, hT₂⟩
    have hS₁sub : S₁ ⊆ finInitialSegment k a := (mem_powersetCard.mp hS₁).1
    have hS₂sub : S₂ ⊆ finInitialSegment k a := (mem_powersetCard.mp hS₂).1
    rcases mem_biUnion.mp hT₁ with ⟨_, _, hTj₁⟩
    rcases mem_biUnion.mp hT₂ with ⟨_, _, hTj₂⟩
    have hT₁sub : T₁ ⊆ tail := (mem_powersetCard.mp hTj₁).1
    have hT₂sub : T₂ ⊆ tail := (mem_powersetCard.mp hTj₂).1
    have ha₀_not_1 : a₀ ∉ S₁ ∪ T₁ := fun hm ↦ (mem_union.mp hm).elim
      (fun h ↦ ha₀_not_it (hS₁sub h)) (fun h ↦ ha₀_not_tail (hT₁sub h))
    have ha₀_not_2 : a₀ ∉ S₂ ∪ T₂ := fun hm ↦ (mem_union.mp hm).elim
      (fun h ↦ ha₀_not_it (hS₂sub h)) (fun h ↦ ha₀_not_tail (hT₂sub h))
    have hU : S₁ ∪ T₁ = S₂ ∪ T₂ := by
      have her := congrArg (fun X ↦ X.erase a₀) hEq
      dsimp only [pairToSet] at her
      rwa [erase_insert ha₀_not_1, erase_insert ha₀_not_2] at her
    have hSeq : S₁ = S₂ := by
      have hi := congrArg (· ∩ finInitialSegment k a) hU
      rwa [union_inter_distrib_right, inter_eq_left.mpr hS₁sub,
        disjoint_iff_inter_eq_empty.mp (hdisj_it.symm.mono_left hT₁sub), union_empty,
        union_inter_distrib_right, inter_eq_left.mpr hS₂sub,
        disjoint_iff_inter_eq_empty.mp (hdisj_it.symm.mono_left hT₂sub), union_empty] at hi
    have hTeq : T₁ = T₂ := by
      have hi := congrArg (· ∩ tail) hU
      rwa [union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp (hdisj_it.mono_left hS₁sub), empty_union,
        inter_eq_left.mpr hT₁sub, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp (hdisj_it.mono_left hS₂sub), empty_union,
        inter_eq_left.mpr hT₂sub] at hi
    exact Prod.ext hSeq hTeq
  rw [familyWeightNat_def, hΔ_img, sum_image hinj]
  dsimp only [dom]
  rw [sum_product]
  have hinner : ∀ S ∈ dom1,
      ∑ T ∈ dom2, sepWeightNat k n ℓ #(pairToSet (S, T)) =
      ∑ j ∈ Iic (ℓ - t), (k - a - 1).choose j * sepWeightNat k n ℓ (j + t) := by
    intro S hS
    rcases mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
    have hdisj_pow : Set.PairwiseDisjoint (Iic (ℓ - t) : Set ℕ) fun j ↦ tail.powersetCard j := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    rw [sum_biUnion hdisj_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    have hconst : ∀ T ∈ tail.powersetCard j,
        sepWeightNat k n ℓ #(pairToSet (S, T)) = sepWeightNat k n ℓ (j + t) := by
      intro T hT
      rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj_ST : Disjoint S T := hdisj_it.mono hSsub hTsub
      have ha₀_not_ST : a₀ ∉ S ∪ T := by
        simp only [mem_union, not_or]
        exact ⟨fun hm ↦ ha₀_not_it (hSsub hm), fun hm ↦ ha₀_not_tail (hTsub hm)⟩
      dsimp only [pairToSet]
      rw [card_insert_of_notMem ha₀_not_ST, card_union_of_disjoint hdisj_ST, hScard, hTcard]
      congr 1; omega
    rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_fin_tail hak, smul_eq_mul]
  rw [sum_congr rfl hinner, sum_const, card_powersetCard,
    card_finInitialSegment_of_le (by omega : a ≤ k), smul_eq_mul, prefixAddDiff]

private lemma familyWeightNat_containPrefix_succ {k n ℓ' a : ℕ} (haℓ' : a + 1 ≤ ℓ')
    (hak : a < k) :
    familyWeightNat (sepWeightNat k n ℓ') (containPrefix k a ℓ') =
      familyWeightNat (sepWeightNat k n ℓ') (containPrefix k (a + 1) ℓ') +
        prefixDropDiff k n ℓ' a := by
  let a₀ : Fin k := ⟨a, hak⟩
  let tail : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ a < x.val
  let Δ := (containPrefix k a ℓ') \ (containPrefix k (a + 1) ℓ')
  have hsub : containPrefix k (a + 1) ℓ' ⊆ containPrefix k a ℓ' := by
    intro K hK
    rcases mem_containPrefix.mp hK with ⟨hKc, hKi⟩
    exact mem_containPrefix.mpr ⟨hKc, (finInitialSegment_mono (Nat.le_succ a)).trans hKi⟩
  have hdiff_eq : Δ = (powersetCardLe ℓ' Finset.univ).filter fun K ↦
      finInitialSegment k a ⊆ K ∧ a₀ ∉ K := by
    ext K
    simp only [Δ, mem_sdiff, mem_containPrefix, mem_filter]
    constructor
    · rintro ⟨⟨hKc, hKi⟩, hnot⟩
      have ha₀ : a₀ ∉ K := by
        intro ha₀K
        apply hnot
        refine ⟨hKc, ?_⟩
        rw [finInitialSegment_succ hak, insert_subset_iff]
        exact ⟨ha₀K, hKi⟩
      exact ⟨mem_powersetCardLe.mpr ⟨subset_univ _, hKc⟩, hKi, ha₀⟩
    · rintro ⟨hKc, hKi, ha₀⟩
      have hKc' := (mem_powersetCardLe.mp hKc).2
      refine ⟨⟨hKc', hKi⟩, fun ⟨_, hsub1⟩ ↦ ha₀ (hsub1 ?_)⟩
      rw [finInitialSegment_succ hak]
      exact mem_insert_self _ _
  have hsum_split := sum_sdiff hsub (f := fun K : Finset (Fin k) ↦ sepWeightNat k n ℓ' #K)
  have hsum_eq : familyWeightNat (sepWeightNat k n ℓ') (containPrefix k a ℓ') =
      familyWeightNat (sepWeightNat k n ℓ') (containPrefix k (a + 1) ℓ') +
        familyWeightNat (sepWeightNat k n ℓ') Δ := by
    rw [familyWeightNat_def, familyWeightNat_def, familyWeightNat_def, ← hsum_split, add_comm]
  rw [hsum_eq]
  congr 1
  let mapSet : Finset (Fin k) → Finset (Fin k) := fun T ↦ finInitialSegment k a ∪ T
  let dom := (Iic (ℓ' - a)).biUnion fun j ↦ tail.powersetCard j
  have hdisj_it : Disjoint (finInitialSegment k a) tail := disjoint_fin_tail
  have ha₀_not_it : a₀ ∉ finInitialSegment k a := by simp [a₀]
  have ha₀_not_tail : a₀ ∉ tail := by simp [tail, a₀]
  have hΔ_img : Δ = dom.image mapSet := by
    rw [hdiff_eq]
    ext K
    rw [mem_filter, mem_powersetCardLe, mem_image]
    constructor
    · rintro ⟨⟨_, hKc⟩, hKi, ha₀⟩
      let T := K ∩ tail
      have hK_split : K = finInitialSegment k a ∪ T := by
        ext x
        simp only [mem_union, T, mem_inter, mem_finInitialSegment, tail, mem_filter, mem_univ,
          true_and]
        constructor
        · intro hxK
          rcases lt_trichotomy x.val a with hlt | heq | hgt
          · exact Or.inl hlt
          · have hx_eq : x = a₀ := Fin.ext heq
            exact False.elim (ha₀ (hx_eq ▸ hxK))
          · exact Or.inr ⟨hxK, hgt⟩
        · rintro (hxseg | ⟨hxK, _⟩)
          · exact hKi (mem_finInitialSegment.mpr hxseg)
          · exact hxK
      have hdisj_KT : Disjoint (finInitialSegment k a) T := hdisj_it.mono_right inter_subset_right
      have hcard_K : #K = a + #T := by
        conv_lhs => rw [hK_split]
        rw [card_union_of_disjoint hdisj_KT, card_finInitialSegment_of_le (by omega : a ≤ k)]
      refine ⟨T, mem_biUnion.mpr ⟨#T, mem_Iic.mpr (by omega),
        mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩⟩, hK_split.symm⟩
    · rintro ⟨T, hT, rfl⟩
      rcases mem_biUnion.mp hT with ⟨j, hj, hTj⟩
      rcases mem_powersetCard.mp hTj with ⟨hTsub, hTcard⟩
      have hj_le : j ≤ ℓ' - a := mem_Iic.mp hj
      have hdisj_T : Disjoint (finInitialSegment k a) T := hdisj_it.mono_right hTsub
      have hcard_K : #(mapSet T) = a + j := by
        dsimp only [mapSet]
        rw [card_union_of_disjoint hdisj_T, card_finInitialSegment_of_le (by omega : a ≤ k), hTcard]
      have ha₀_not_K : a₀ ∉ finInitialSegment k a ∪ T := fun hm ↦
        (mem_union.mp hm).elim ha₀_not_it (fun h ↦ ha₀_not_tail (hTsub h))
      have hcard_le : #(mapSet T) ≤ ℓ' := by omega
      exact ⟨⟨subset_univ _, hcard_le⟩, subset_union_left, ha₀_not_K⟩
  have hinj : Set.InjOn mapSet (dom : Set (Finset (Fin k))) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    rcases mem_biUnion.mp (mem_coe.mp hT₁) with ⟨_, _, hTj₁⟩
    rcases mem_biUnion.mp (mem_coe.mp hT₂) with ⟨_, _, hTj₂⟩
    have hT₁sub : T₁ ⊆ tail := (mem_powersetCard.mp hTj₁).1
    have hT₂sub : T₂ ⊆ tail := (mem_powersetCard.mp hTj₂).1
    have hi := congrArg (· ∩ tail) hEq
    dsimp only [mapSet] at hi
    rwa [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hdisj_it, empty_union,
      inter_eq_left.mpr hT₁sub, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp hdisj_it, empty_union, inter_eq_left.mpr hT₂sub] at hi
  rw [familyWeightNat_def, hΔ_img, sum_image hinj]
  have hdisj_pow : Set.PairwiseDisjoint (Iic (ℓ' - a) : Set ℕ) fun j ↦ tail.powersetCard j := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  dsimp only [dom]
  rw [sum_biUnion hdisj_pow, prefixDropDiff]
  refine sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ T ∈ tail.powersetCard j,
      sepWeightNat k n ℓ' #(mapSet T) = sepWeightNat k n ℓ' (j + a) := by
    intro T hT
    rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hdisj_T : Disjoint (finInitialSegment k a) T := hdisj_it.mono_right hTsub
    dsimp only [mapSet]
    rw [card_union_of_disjoint hdisj_T, card_finInitialSegment_of_le (by omega : a ≤ k),
      hTcard, add_comm]
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_fin_tail hak, smul_eq_mul]

private lemma fPrefixWeight_diff_identity {k n ℓ ℓ' t a : ℕ} (ht : 1 ≤ t) (hat : t ≤ a)
    (haℓ' : a + 1 ≤ ℓ') (hℓ'ℓ : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k) :
    fPrefixWeight k n ℓ ℓ' t (a + 1) + prefixDropDiff k n ℓ' a =
      fPrefixWeight k n ℓ ℓ' t a + prefixAddDiff k n ℓ t a := by
  have h1 := familyWeightNat_intersectPrefix_succ (n := n) ht hat (by omega : t ≤ ℓ)
    (by omega : a < k)
  have h2 := familyWeightNat_containPrefix_succ (n := n) haℓ' (by omega : a < k)
  dsimp only [fPrefixWeight]
  omega

private lemma gPrefixWeight_diff_identity {k n ℓ ℓ' t a : ℕ} (ht : 1 ≤ t) (hat : t ≤ a)
    (haℓ : a + 1 ≤ ℓ) (hℓ't : t ≤ ℓ') (hℓk : ℓ ≤ k) :
    gPrefixWeight k n ℓ ℓ' t (a + 1) + prefixDropDiff k n ℓ a =
      gPrefixWeight k n ℓ ℓ' t a + prefixAddDiff k n ℓ' t a := by
  have h1 := familyWeightNat_intersectPrefix_succ (n := n) ht hat hℓ't (by omega : a < k)
  have h2 := familyWeightNat_containPrefix_succ (n := n) haℓ (by omega : a < k)
  dsimp only [gPrefixWeight]
  omega

private lemma sum_choose_pred_mul_le {m M : ℕ} {W : ℕ → ℕ} (hW : ∀ j, W (j + 1) ≤ W j) :
    ∑ j ∈ Iic m, (M + 1).choose j * W j ≤ 2 * ∑ j ∈ Iic m, M.choose j * W j := by
  have hsplit : ∀ j ∈ Iic m, (M + 1).choose j * W j =
      M.choose j * W j + (if 1 ≤ j then M.choose (j - 1) * W j else 0) := by
    intro j _
    cases j with
    | zero => simp
    | succ j =>
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte,
        Nat.add_sub_cancel, Nat.choose_succ_succ', add_mul]
      ring
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have htail : ∑ j ∈ Iic m, (if 1 ≤ j then M.choose (j - 1) * W j else 0) ≤
      ∑ j ∈ Iic m, M.choose j * W j := by
    cases m with
    | zero =>
      have h0 : Iic 0 = {0} := by ext x; simp
      rw [h0, sum_singleton, sum_singleton]
      simp
    | succ m' =>
      have hfilt : (∑ j ∈ Iic (m' + 1),
          if 1 ≤ j then M.choose (j - 1) * W j else 0) =
          ∑ j ∈ range (m' + 1), M.choose j * W (j + 1) := by
        rw [← sum_filter]
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hj' := mem_filter.mp hj
          exact mem_range.mpr (by have := mem_Iic.mp hj'.1; omega)
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := (mem_filter.mp hj₁).2
          have h2 := (mem_filter.mp hj₂).2
          omega
        · intro b hb
          refine ⟨b + 1, mem_filter.mpr ⟨mem_Iic.mpr (by have := mem_range.mp hb; omega),
            by omega⟩, by omega⟩
        · intro j hj
          have hj' := (mem_filter.mp hj).2
          rw [Nat.sub_add_cancel hj']
      rw [hfilt]
      have hsub : range (m' + 1) ⊆ Iic (m' + 1) := fun j hj ↦
        mem_Iic.mpr (by have := mem_range.mp hj; omega)
      refine (sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hW j)).trans ?_
      exact sum_le_sum_of_subset hsub
  omega

private lemma prefixAddDiff_le_two_mul_succ {k n ℓ t a : ℕ} (hn : 2 ≤ n) (hℓk : ℓ ≤ k)
    (hak : a + 2 ≤ k) :
    prefixAddDiff k n ℓ t a ≤ 2 * prefixAddDiff k n ℓ t (a + 1) := by
  dsimp only [prefixAddDiff]
  have hch_a : a.choose (t - 1) ≤ (a + 1).choose (t - 1) :=
    Nat.choose_le_choose (t - 1) (Nat.le_succ a)
  have hka : k - a - 1 = (k - (a + 1) - 1) + 1 := by omega
  have hsum_le := sum_choose_pred_mul_le (m := ℓ - t) (M := k - (a + 1) - 1)
    (W := fun j ↦ sepWeightNat k n ℓ (j + t))
    (fun j ↦ by
      have heq : j + 1 + t = (j + t) + 1 := by omega
      rw [heq]
      exact sepWeightNat_succ_le k n ℓ (j + t) hn hℓk)
  rw [← hka] at hsum_le
  calc a.choose (t - 1) * ∑ j ∈ Iic (ℓ - t), (k - a - 1).choose j * sepWeightNat k n ℓ (j + t)
      ≤ (a + 1).choose (t - 1) *
          (2 * ∑ j ∈ Iic (ℓ - t), (k - (a + 1) - 1).choose j * sepWeightNat k n ℓ (j + t)) :=
        Nat.mul_le_mul hch_a hsum_le
    _ = 2 * ((a + 1).choose (t - 1) *
          ∑ j ∈ Iic (ℓ - t), (k - (a + 1) - 1).choose j * sepWeightNat k n ℓ (j + t)) := by
        ring

private lemma two_mul_prefixDropDiff_succ_le {k n ℓ' a : ℕ} (hn : 2 ≤ n) (hℓ'k : ℓ' ≤ k)
    (haℓ' : a + 1 ≤ ℓ') (ha2 : a + 2 ≤ k) :
    2 * prefixDropDiff k n ℓ' (a + 1) ≤ prefixDropDiff k n ℓ' a := by
  dsimp only [prefixDropDiff]
  let W : ℕ → ℕ := fun j ↦ sepWeightNat k n ℓ' (j + a)
  have hsum1 : ∑ j ∈ Iic (ℓ' - (a + 1)),
      (k - (a + 1) - 1).choose j * sepWeightNat k n ℓ' (j + (a + 1)) =
      ∑ j ∈ Iic (ℓ' - (a + 1)), (k - a - 2).choose j * W (j + 1) := by
    refine sum_congr rfl fun j _ ↦ ?_
    have hka : k - (a + 1) - 1 = k - a - 2 := by omega
    rw [hka]
    dsimp only [W]
    have hja : j + (a + 1) = j + 1 + a := by omega
    rw [hja]
  have hle_W : ∑ j ∈ Iic (ℓ' - (a + 1)), (k - a - 2).choose j * W (j + 1) ≤
      ∑ j ∈ Iic (ℓ' - a), (k - a - 2).choose j * W j := by
    have hsub : Iic (ℓ' - (a + 1)) ⊆ Iic (ℓ' - a) := fun j hj ↦
      mem_Iic.mpr (by have := mem_Iic.mp hj; omega)
    have h1 : ∀ j ∈ Iic (ℓ' - (a + 1)),
        (k - a - 2).choose j * W (j + 1) ≤ (k - a - 2).choose j * W j := fun j _ ↦
      Nat.mul_le_mul_left _ (by
        dsimp only [W]
        have hja : j + 1 + a = (j + a) + 1 := by omega
        rw [hja]
        exact sepWeightNat_succ_le k n ℓ' (j + a) hn hℓ'k)
    exact (sum_le_sum h1).trans (sum_le_sum_of_subset hsub)
  have hreidx : ∑ j ∈ Iic (ℓ' - (a + 1)), (k - a - 2).choose j * W (j + 1) =
      ∑ j ∈ (Iic (ℓ' - a)).filter (1 ≤ ·), (k - a - 2).choose (j - 1) * W j := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_Iic.mpr (by have := mem_Iic.mp hj; omega), by omega⟩
    · intro j₁ _ j₂ _ hEq; omega
    · intro b hb
      have hb' := mem_filter.mp hb
      exact ⟨b - 1, mem_Iic.mpr (by have := mem_Iic.mp hb'.1; have := hb'.2; omega),
        Nat.sub_add_cancel hb'.2⟩
    · intro j _; rw [Nat.add_sub_cancel]
  have hsplit : ∑ j ∈ Iic (ℓ' - a), (k - a - 1).choose j * W j =
      ∑ j ∈ Iic (ℓ' - a), (k - a - 2).choose j * W j +
        ∑ j ∈ Iic (ℓ' - a), (if 1 ≤ j then (k - a - 2).choose (j - 1) * W j else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero => simp
    | succ j =>
      have hka : k - a - 1 = (k - a - 2) + 1 := by omega
      rw [hka]
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte,
        Nat.add_sub_cancel, Nat.choose_succ_succ', add_mul]
      ring
  have htail_eq : ∑ j ∈ Iic (ℓ' - a),
      (if 1 ≤ j then (k - a - 2).choose (j - 1) * W j else 0) =
      ∑ j ∈ (Iic (ℓ' - a)).filter (1 ≤ ·), (k - a - 2).choose (j - 1) * W j := by
    rw [← sum_filter]
  rw [hsum1, hsplit, htail_eq, ← hreidx]
  exact Nat.two_mul _ ▸ Nat.add_le_add_right hle_W _

private lemma fPrefixWeight_mono_step {k n ℓ ℓ' t a : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hat : t ≤ a) (ha2 : a + 2 ≤ ℓ') (hℓ'ℓ : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k)
    (hstep : fPrefixWeight k n ℓ ℓ' t a ≤ fPrefixWeight k n ℓ ℓ' t (a + 1)) :
    fPrefixWeight k n ℓ ℓ' t (a + 1) ≤ fPrefixWeight k n ℓ ℓ' t (a + 2) := by
  have hd1 := fPrefixWeight_diff_identity (n := n) ht hat (by omega : a + 1 ≤ ℓ') hℓ'ℓ hℓk
  have hd2 := fPrefixWeight_diff_identity (n := n) ht (by omega : t ≤ a + 1) ha2 hℓ'ℓ hℓk
  have ha_le : prefixAddDiff k n ℓ t a ≤ 2 * prefixAddDiff k n ℓ t (a + 1) :=
    prefixAddDiff_le_two_mul_succ hn hℓk (by omega)
  have hb_le : 2 * prefixDropDiff k n ℓ' (a + 1) ≤ prefixDropDiff k n ℓ' a :=
    two_mul_prefixDropDiff_succ_le hn (hℓ'ℓ.trans hℓk) (by omega) (by omega)
  have hd2' : fPrefixWeight k n ℓ ℓ' t (a + 2) + prefixDropDiff k n ℓ' (a + 1) =
      fPrefixWeight k n ℓ ℓ' t (a + 1) + prefixAddDiff k n ℓ t (a + 1) := hd2
  omega

private lemma gPrefixWeight_mono_step {k n ℓ ℓ' t a : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hat : t ≤ a) (ha2 : a + 2 ≤ ℓ) (hℓ't : t ≤ ℓ') (hℓ'ℓ : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k)
    (hstep : gPrefixWeight k n ℓ ℓ' t a ≤ gPrefixWeight k n ℓ ℓ' t (a + 1)) :
    gPrefixWeight k n ℓ ℓ' t (a + 1) ≤ gPrefixWeight k n ℓ ℓ' t (a + 2) := by
  have hd1 := gPrefixWeight_diff_identity (n := n) ht hat (by omega : a + 1 ≤ ℓ) hℓ't hℓk
  have hd2 := gPrefixWeight_diff_identity (n := n) ht (by omega : t ≤ a + 1) ha2 hℓ't hℓk
  have ha_le : prefixAddDiff k n ℓ' t a ≤ 2 * prefixAddDiff k n ℓ' t (a + 1) :=
    prefixAddDiff_le_two_mul_succ hn (hℓ'ℓ.trans hℓk) (by omega)
  have hb_le : 2 * prefixDropDiff k n ℓ (a + 1) ≤ prefixDropDiff k n ℓ a :=
    two_mul_prefixDropDiff_succ_le hn hℓk (by omega) (by omega)
  have hd2' : gPrefixWeight k n ℓ ℓ' t (a + 2) + prefixDropDiff k n ℓ (a + 1) =
      gPrefixWeight k n ℓ ℓ' t (a + 1) + prefixAddDiff k n ℓ' t (a + 1) := hd2
  omega

private lemma seq_step_le_right (u : ℕ → ℕ) (L b R : ℕ) (hLb : L ≤ b)
    (hqc : ∀ a, L ≤ a → a + 2 ≤ R → u a ≤ u (a + 1) → u (a + 1) ≤ u (a + 2))
    (hstep : u b ≤ u (b + 1)) : ∀ c, b ≤ c → c ≤ R → u c ≤ u R := by
  have hrec : ∀ d, b + d + 1 ≤ R → u (b + d) ≤ u (b + d + 1) := by
    intro d
    induction d with
    | zero => intro _; exact hstep
    | succ d ih =>
      intro hd
      have h1 : L ≤ b + d := Nat.le_trans hLb (Nat.le_add_right b d)
      have h2 : b + d + 2 ≤ R := by omega
      exact hqc (b + d) h1 h2 (ih (by omega))
  intro c hbc hcR
  have hind : ∀ r, c + r ≤ R → u c ≤ u (c + r) := by
    intro r
    induction r with
    | zero => intro _; exact le_rfl
    | succ r ihr =>
      intro hr
      refine (ihr (by omega)).trans ?_
      have h1 := hrec (c - b + r) (by omega)
      have heq1 : b + (c - b + r) = c + r := by omega
      have heq2 : c + r + 1 = c + (r + 1) := by omega
      rw [heq1, heq2] at h1
      exact h1
  have hfin := hind (R - c) (by omega)
  rwa [Nat.add_sub_cancel' hcR] at hfin

private lemma seq_le_max_endpoints (u : ℕ → ℕ) (L R : ℕ)
    (hqc : ∀ a, L ≤ a → a + 2 ≤ R → u a ≤ u (a + 1) → u (a + 1) ≤ u (a + 2)) :
    ∀ a ∈ Icc L R, u a ≤ max (u L) (u R) := by
  intro a ha
  rcases mem_Icc.mp ha with ⟨hLa, haR⟩
  suffices hleft : ∀ d, L + d ≤ R → u (L + d) ≤ max (u L) (u R) by
    have hfin := hleft (a - L) (by omega)
    rwa [Nat.add_sub_cancel' hLa] at hfin
  intro d
  induction d with
  | zero => intro _; exact le_max_left _ _
  | succ d ih =>
    intro hd
    by_cases hstep : u (L + d) ≤ u (L + d + 1)
    · exact (seq_step_le_right u L (L + d) R (Nat.le_add_right L d) hqc hstep
        (L + (d + 1)) (by omega) hd).trans (le_max_right _ _)
    · exact (le_of_not_ge hstep).trans (ih (by omega))

private lemma intersectPrefix_eq_containPrefix_at_t {k a ℓ : ℕ} (ha : a ≤ k) :
    intersectPrefix k a ℓ a = containPrefix k a ℓ := by
  ext K
  simp only [mem_intersectPrefix, mem_containPrefix]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hcard
    have hsub : K ∩ finInitialSegment k a ⊆ finInitialSegment k a := inter_subset_right
    have hEq : K ∩ finInitialSegment k a = finInitialSegment k a :=
      eq_of_subset_of_card_le hsub (by rw [card_finInitialSegment_of_le ha]; exact hcard)
    exact hEq ▸ inter_subset_left
  · intro hsub
    rw [inter_eq_right.mpr hsub, card_finInitialSegment_of_le ha]

private lemma fPrefixWeight_at_t {k n ℓ ℓ' t : ℕ} (ht : t ≤ k) :
    fPrefixWeight k n ℓ ℓ' t t = gPrefixWeight k n ℓ ℓ' t t := by
  dsimp only [fPrefixWeight, gPrefixWeight]
  rw [intersectPrefix_eq_containPrefix_at_t ht, intersectPrefix_eq_containPrefix_at_t ht, add_comm]

private lemma prefixDropDiff_le_prefixAddDiff_at_t {k n ℓ t : ℕ} (ht : 1 ≤ t) :
    prefixDropDiff k n ℓ t ≤ prefixAddDiff k n ℓ t t := by
  dsimp only [prefixDropDiff, prefixAddDiff]
  have ht1 : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
  have hch : 1 ≤ t.choose (t - 1) := by
    have ht_eq : t.choose (t - 1) = ((t - 1) + 1).choose (t - 1) := by rw [← ht1]
    rw [ht_eq, Nat.choose_succ_self_right]
    omega
  calc ∑ j ∈ Iic (ℓ - t), (k - t - 1).choose j * sepWeightNat k n ℓ (j + t)
      = 1 * ∑ j ∈ Iic (ℓ - t), (k - t - 1).choose j * sepWeightNat k n ℓ (j + t) :=
        (one_mul _).symm
    _ ≤ t.choose (t - 1) *
          ∑ j ∈ Iic (ℓ - t), (k - t - 1).choose j * sepWeightNat k n ℓ (j + t) :=
        Nat.mul_le_mul_right _ hch

private lemma two_mul_fPrefixWeight_at_t_le {k n ℓ ℓ' t : ℕ} (ht : 1 ≤ t) (ht1 : t + 1 ≤ ℓ')
    (hℓ'ℓ : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k) :
    2 * fPrefixWeight k n ℓ ℓ' t t ≤
      fPrefixWeight k n ℓ ℓ' t (t + 1) + gPrefixWeight k n ℓ ℓ' t (t + 1) := by
  have hdf := fPrefixWeight_diff_identity (k := k) (n := n) (ℓ := ℓ) (ℓ' := ℓ') (t := t) (a := t)
    ht le_rfl ht1 hℓ'ℓ hℓk
  have hdg := gPrefixWeight_diff_identity (k := k) (n := n) (ℓ := ℓ) (ℓ' := ℓ') (t := t) (a := t)
    ht le_rfl (ht1.trans hℓ'ℓ) (by omega) hℓk
  have hle1 : prefixDropDiff k n ℓ t ≤ prefixAddDiff k n ℓ t t :=
    prefixDropDiff_le_prefixAddDiff_at_t ht
  have hle2 : prefixDropDiff k n ℓ' t ≤ prefixAddDiff k n ℓ' t t :=
    prefixDropDiff_le_prefixAddDiff_at_t ht
  have hft : fPrefixWeight k n ℓ ℓ' t t = gPrefixWeight k n ℓ ℓ' t t :=
    fPrefixWeight_at_t (by omega)
  omega

private lemma prefix_max_bound_t3 {k n ℓ ℓ' t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (hℓ't : t ≤ ℓ')
    (hℓ'ℓ : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k) :
    (∀ a ∈ Icc t ℓ', fPrefixWeight k n ℓ ℓ' t a ≤
      max (fPrefixWeight k n ℓ ℓ' t ℓ')
        ((Icc (ℓ' + 1) ℓ).sup (gPrefixWeight k n ℓ ℓ' t))) ∧
    (∀ a ∈ Icc t ℓ, gPrefixWeight k n ℓ ℓ' t a ≤
      max (fPrefixWeight k n ℓ ℓ' t ℓ')
        ((Icc (ℓ' + 1) ℓ).sup (gPrefixWeight k n ℓ ℓ' t))) := by
  have hf_end : ∀ a ∈ Icc t ℓ',
      fPrefixWeight k n ℓ ℓ' t a ≤
        max (fPrefixWeight k n ℓ ℓ' t t) (fPrefixWeight k n ℓ ℓ' t ℓ') :=
    seq_le_max_endpoints (fPrefixWeight k n ℓ ℓ' t) t ℓ'
      (fun a hta ha2 hstep ↦ fPrefixWeight_mono_step hn ht hta ha2 hℓ'ℓ hℓk hstep)
  have hg_end : ∀ a ∈ Icc t ℓ,
      gPrefixWeight k n ℓ ℓ' t a ≤
        max (gPrefixWeight k n ℓ ℓ' t t) (gPrefixWeight k n ℓ ℓ' t ℓ) :=
    seq_le_max_endpoints (gPrefixWeight k n ℓ ℓ' t) t ℓ
      (fun a hta ha2 hstep ↦ gPrefixWeight_mono_step hn ht hta ha2 hℓ't hℓ'ℓ hℓk hstep)
  have hft_eq : fPrefixWeight k n ℓ ℓ' t t = gPrefixWeight k n ℓ ℓ' t t :=
    fPrefixWeight_at_t (by omega)
  let RHS := max (fPrefixWeight k n ℓ ℓ' t ℓ')
    ((Icc (ℓ' + 1) ℓ).sup (gPrefixWeight k n ℓ ℓ' t))
  have hft_le : fPrefixWeight k n ℓ ℓ' t t ≤ RHS := by
    by_cases htℓ' : t = ℓ'
    · subst htℓ'; exact le_max_left _ _
    · have ht1 : t + 1 ≤ ℓ' := by omega
      have h2t := two_mul_fPrefixWeight_at_t_le (k := k) (n := n) (ℓ := ℓ) (ℓ' := ℓ') ht ht1 hℓ'ℓ
        hℓk
      have hf_t1 := hf_end (t + 1) (mem_Icc.mpr ⟨by omega, ht1⟩)
      by_cases hle_f : fPrefixWeight k n ℓ ℓ' t t ≤ fPrefixWeight k n ℓ ℓ' t ℓ'
      · exact hle_f.trans (le_max_left _ _)
      · have hlt_f : fPrefixWeight k n ℓ ℓ' t ℓ' < fPrefixWeight k n ℓ ℓ' t t := lt_of_not_ge hle_f
        have hstep_f : fPrefixWeight k n ℓ ℓ' t (t + 1) ≤ fPrefixWeight k n ℓ ℓ' t t := by
          have hmax : max (fPrefixWeight k n ℓ ℓ' t t) (fPrefixWeight k n ℓ ℓ' t ℓ') =
              fPrefixWeight k n ℓ ℓ' t t := max_eq_left hlt_f.le
          rwa [hmax] at hf_t1
        have hstep_g : gPrefixWeight k n ℓ ℓ' t t ≤ gPrefixWeight k n ℓ ℓ' t (t + 1) := by
          omega
        by_cases hEq : ℓ' = ℓ
        · subst hEq
          have hgt_le := seq_step_le_right (gPrefixWeight k n ℓ' ℓ' t) t t ℓ' le_rfl
            (fun a hta ha2 hs ↦ gPrefixWeight_mono_step hn ht hta ha2 hℓ't le_rfl hℓk hs)
            hstep_g t le_rfl hℓ't
          have hfg_eq : gPrefixWeight k n ℓ' ℓ' t ℓ' = fPrefixWeight k n ℓ' ℓ' t ℓ' := by
            dsimp only [fPrefixWeight, gPrefixWeight]; rw [add_comm]
          have hle_ℓ' : fPrefixWeight k n ℓ' ℓ' t t ≤ fPrefixWeight k n ℓ' ℓ' t ℓ' := by
            rw [hft_eq, ← hfg_eq]
            exact hgt_le
          exact False.elim (hle_f hle_ℓ')
        · have hℓ'lt : ℓ' + 1 ≤ ℓ := by omega
          have hgt_le := seq_step_le_right (gPrefixWeight k n ℓ ℓ' t) t t (ℓ' + 1) le_rfl
            (fun a hta ha2 hs ↦
              gPrefixWeight_mono_step hn ht hta (by omega) hℓ't hℓ'ℓ hℓk hs)
            hstep_g t le_rfl (by omega)
          have hsup1 : gPrefixWeight k n ℓ ℓ' t (ℓ' + 1) ≤
              (Icc (ℓ' + 1) ℓ).sup (gPrefixWeight k n ℓ ℓ' t) :=
            Finset.le_sup (mem_Icc.mpr ⟨le_rfl, hℓ'lt⟩)
          rw [hft_eq]
          exact hgt_le.trans (hsup1.trans (le_max_right _ _))
  have hf_rhs : max (fPrefixWeight k n ℓ ℓ' t t) (fPrefixWeight k n ℓ ℓ' t ℓ') ≤ RHS :=
    max_le hft_le (le_max_left _ _)
  have hg_rhs : max (gPrefixWeight k n ℓ ℓ' t t) (gPrefixWeight k n ℓ ℓ' t ℓ) ≤ RHS := by
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      have hfg_eq : gPrefixWeight k n ℓ' ℓ' t ℓ' = fPrefixWeight k n ℓ' ℓ' t ℓ' := by
        dsimp only [fPrefixWeight, gPrefixWeight]; rw [add_comm]
      exact max_le (hft_eq ▸ hft_le) (hfg_eq ▸ le_max_left _ _)
    · have hℓ_sup : gPrefixWeight k n ℓ ℓ' t ℓ ≤
          (Icc (ℓ' + 1) ℓ).sup (gPrefixWeight k n ℓ ℓ' t) :=
        Finset.le_sup (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      exact max_le (hft_eq ▸ hft_le) (hℓ_sup.trans (le_max_right _ _))
  exact ⟨fun a ha ↦ (hf_end a ha).trans hf_rhs, fun a ha ↦ (hg_end a ha).trans hg_rhs⟩

/-- Tight upper bound for cross $t$-intersecting separated families: let $n \ge 2$ and
$k \ge \ell \ge \ell' \ge t \ge 1$. For any `BlockPartition α k n` $P$ on a linearly ordered
finite type `α`, and any nonempty cross $t$-intersecting separated families
$\mathcal{F} \subseteq \mathcal{H}(n, k, \ell)$ and
$\mathcal{G} \subseteq \mathcal{H}(n, k, \ell')$,
$$
|\mathcal{F}| + |\mathcal{G}| \le \max\left\{|\mathcal{F}_0| + |\mathcal{G}_0|,\;
  \max_{a \in [\ell' + 1, \ell]} \bigl(|\mathcal{F}_a| + |\mathcal{G}_a|\bigr)\right\}.
$$ -/
theorem card_add_le_max_separated {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ ℓ' t : ℕ} (P : BlockPartition α k n) (hn : 2 ≤ n) (ht : 1 ≤ t) (hℓ't : t ≤ ℓ')
    (hℓ'ℓ : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k) {ℱ 𝒢 : Finset (Finset α)} (hℱne : ℱ.Nonempty)
    (h𝒢ne : 𝒢.Nonempty) (hℱsub : ℱ ⊆ separatedPowerset P ℓ)
    (h𝒢sub : 𝒢 ⊆ separatedPowerset P ℓ')
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ max (#(sepFamZeroLeft P (by omega) ℓ ℓ' t) + #(sepFamZeroRight P (by omega) ℓ'))
      ((Icc (ℓ' + 1) ℓ).sup fun a ↦
        #(sepFamLeft P (by omega) ℓ a) + #(sepFamRight P (by omega) ℓ' t a)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨ℱ', 𝒢', hℱ'sub, h𝒢'sub, hℱ'sh, _, hcardF, hcardG, hcross'⟩ :=
    exists_allowed_shifted_pair P hℱsub h𝒢sub hcross
  have hℱ'ne : ℱ'.Nonempty := card_pos.mp (hcardF.symm ▸ hℱne.card_pos)
  have h𝒢'ne : 𝒢'.Nonempty := card_pos.mp (hcardG.symm ▸ h𝒢ne.card_pos)
  have hAℱne : (minBlockIndicesFamily P hn1 ℱ').Nonempty := by
    rw [minBlockIndicesFamily_def]; exact hℱ'ne.image _
  have hA𝒢ne : (minBlockIndicesFamily P hn1 𝒢').Nonempty := by
    rw [minBlockIndicesFamily_def]; exact h𝒢'ne.image _
  have hAℱsub := minBlockIndicesFamily_subset_powersetCardLe hn1 hℱ'sub
  have hA𝒢sub := minBlockIndicesFamily_subset_powersetCardLe hn1 h𝒢'sub
  have hAcross := minBlockIndicesFamily_isCrossTIntersecting P hn1 hℱ'sub h𝒢'sub hℱ'sh hcross'
  have hω₁ : IsNonincreasingWeight k (sepWeight k n ℓ) :=
    sepWeight_isNonincreasingWeight hn hℓk
  have hω₂ : IsNonincreasingWeight k (sepWeight k n ℓ') :=
    sepWeight_isNonincreasingWeight hn (hℓ'ℓ.trans hℓk)
  have hred := weight_add_le_max_prefix ht hℓ't hℓ'ℓ hω₁ hω₂ hAℱne hA𝒢ne hAℱsub hA𝒢sub hAcross
  have hwF_nat : (#ℱ' : ℝ) ≤ familyWeight (sepWeight k n ℓ) (minBlockIndicesFamily P hn1 ℱ') := by
    have hsw : sepWeight k n ℓ = fun j ↦ (sepWeightNat k n ℓ j : ℝ) := funext (sepWeight_def k n ℓ)
    rw [hsw, familyWeight_natCast]
    exact Nat.cast_le.mpr (card_separated_le_familyWeight P hn1 hℱ'sub)
  have hwG_nat : (#𝒢' : ℝ) ≤
      familyWeight (sepWeight k n ℓ') (minBlockIndicesFamily P hn1 𝒢') := by
    have hsw : sepWeight k n ℓ' = fun j ↦ (sepWeightNat k n ℓ' j : ℝ) :=
      funext (sepWeight_def k n ℓ')
    rw [hsw, familyWeight_natCast]
    exact Nat.cast_le.mpr (card_separated_le_familyWeight P hn1 h𝒢'sub)
  have hle_real : (#ℱ + #𝒢 : ℝ) ≤
      max
        ((Finset.Icc t ℓ').sup' (Finset.nonempty_Icc.mpr hℓ't) fun a ↦
          ((fPrefixWeight k n ℓ ℓ' t a : ℕ) : ℝ))
        ((Finset.Icc t ℓ).sup' (Finset.nonempty_Icc.mpr (hℓ't.trans hℓ'ℓ)) fun a ↦
          ((gPrefixWeight k n ℓ ℓ' t a : ℕ) : ℝ)) := by
    have hcast : (#ℱ + #𝒢 : ℝ) = (#ℱ' : ℝ) + (#𝒢' : ℝ) := by
      exact_mod_cast (by omega : #ℱ + #𝒢 = #ℱ' + #𝒢')
    rw [hcast]
    refine (add_le_add hwF_nat hwG_nat).trans (hred.trans ?_)
    have hsw1 : sepWeight k n ℓ = fun j ↦ (sepWeightNat k n ℓ j : ℝ) := funext (sepWeight_def k n ℓ)
    have hsw2 : sepWeight k n ℓ' = fun j ↦ (sepWeightNat k n ℓ' j : ℝ) :=
      funext (sepWeight_def k n ℓ')
    have heq1 : (fun a ↦ familyWeight (sepWeight k n ℓ) (intersectPrefix k a ℓ t) +
        familyWeight (sepWeight k n ℓ') (containPrefix k a ℓ')) =
        fun a ↦ ((fPrefixWeight k n ℓ ℓ' t a : ℕ) : ℝ) := by
      ext a
      dsimp only [fPrefixWeight]
      rw [hsw1, hsw2, familyWeight_natCast, familyWeight_natCast]
      norm_cast
    have heq2 : (fun a ↦ familyWeight (sepWeight k n ℓ) (containPrefix k a ℓ) +
        familyWeight (sepWeight k n ℓ') (intersectPrefix k a ℓ' t)) =
        fun a ↦ ((gPrefixWeight k n ℓ ℓ' t a : ℕ) : ℝ) := by
      ext a
      dsimp only [gPrefixWeight]
      rw [hsw1, hsw2, familyWeight_natCast, familyWeight_natCast]
      norm_cast
    rw [heq1, heq2]
  have hbound := prefix_max_bound_t3 (k := k) (n := n) (ℓ := ℓ) (ℓ' := ℓ') (t := t)
    hn ht hℓ't hℓ'ℓ hℓk
  let RHS := max (fPrefixWeight k n ℓ ℓ' t ℓ')
    ((Icc (ℓ' + 1) ℓ).sup (gPrefixWeight k n ℓ ℓ' t))
  have hsup1 : ((Finset.Icc t ℓ').sup' (Finset.nonempty_Icc.mpr hℓ't) fun a ↦
      ((fPrefixWeight k n ℓ ℓ' t a : ℕ) : ℝ)) ≤ (RHS : ℝ) := by
    refine Finset.sup'_le _ _ fun a ha ↦ Nat.cast_le.mpr (hbound.1 a ha)
  have hsup2 : ((Finset.Icc t ℓ).sup' (Finset.nonempty_Icc.mpr (hℓ't.trans hℓ'ℓ)) fun a ↦
      ((gPrefixWeight k n ℓ ℓ' t a : ℕ) : ℝ)) ≤ (RHS : ℝ) := by
    refine Finset.sup'_le _ _ fun a ha ↦ Nat.cast_le.mpr (hbound.2 a ha)
  have hle_rhs : #ℱ + #𝒢 ≤ RHS := by
    have h1 : ((#ℱ + #𝒢 : ℕ) : ℝ) ≤ (RHS : ℝ) :=
      (by exact_mod_cast hle_real : ((#ℱ + #𝒢 : ℕ) : ℝ) ≤ _).trans (max_le hsup1 hsup2)
    exact Nat.cast_le.mp h1
  have hf0 : fPrefixWeight k n ℓ ℓ' t ℓ' =
      #(sepFamZeroLeft P hn1 ℓ ℓ' t) + #(sepFamZeroRight P hn1 ℓ') := by
    dsimp only [fPrefixWeight]
    rw [card_sepFamZeroLeft, (card_sepFamZeroRight P hn1 (hℓ'ℓ.trans hℓk)).1,
      (card_sepFamZeroRight P hn1 (hℓ'ℓ.trans hℓk)).2]
  have hga : ∀ a, gPrefixWeight k n ℓ ℓ' t a =
      #(sepFamLeft P hn1 ℓ a) + #(sepFamRight P hn1 ℓ' t a) := by
    intro a
    dsimp only [gPrefixWeight]
    rw [card_sepFamLeft, card_sepFamRight]
  refine hle_rhs.trans_eq ?_
  dsimp only [RHS]
  rw [hf0]
  congr 1
  exact sup_congr rfl fun a _ ↦ hga a

/-- Equal-uniformity specialization ($\ell = \ell'$): when $n \ge 2$ and $k \ge \ell \ge t \ge 1$,
any nonempty cross $t$-intersecting separated families $\mathcal{F}, \mathcal{G} \subseteq
\mathcal{H}(n, k, \ell)$ satisfy $|\mathcal{F}| + |\mathcal{G}| \le |\mathcal{F}_0| +
|\mathcal{G}_0|$. -/
theorem card_add_le_separated_of_eq {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ t : ℕ} (P : BlockPartition α k n) (hn : 2 ≤ n) (ht : 1 ≤ t) (hℓt : t ≤ ℓ)
    (hℓk : ℓ ≤ k) {ℱ 𝒢 : Finset (Finset α)} (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hℱsub : ℱ ⊆ separatedPowerset P ℓ) (h𝒢sub : 𝒢 ⊆ separatedPowerset P ℓ)
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ #(sepFamZeroLeft P (by omega) ℓ ℓ t) + #(sepFamZeroRight P (by omega) ℓ) := by
  have h := card_add_le_max_separated P hn ht hℓt le_rfl hℓk hℱne h𝒢ne hℱsub h𝒢sub hcross
  have hempty : Icc (ℓ + 1) ℓ = ∅ := Icc_eq_empty (by omega)
  rw [hempty, sup_empty, bot_eq_zero, Nat.max_zero] at h
  exact h

end TheoremT3

end Papers.arxiv_2508_19723
