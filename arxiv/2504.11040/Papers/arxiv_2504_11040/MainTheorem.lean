module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Infinite topological
   entropy, positive mean dimension, and factors of subshifts", arXiv:2504.11040v1,
   https://arxiv.org/abs/2504.11040v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11040.Defs

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.Topology.Dimension.CoveringDimension
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Union Lemma and Main Theorem (`arXiv:2504.11040`, §1–§2)

This module formalizes Section 1 (Theorem 1.1) and Section 2 (Lemma 2.1, the proof of Theorem 1.1,
and the Section 2 remarks) of Lei Jin and Yixiao Qiao, *"Infinite topological entropy, positive
mean dimension, and factors of subshifts"* (`arXiv:2504.11040v1`):

1. **General union lemmas (`main.tex:84–92`)**:
   - `hasCompletelyPositiveMeanDim_of_union`: Lemma 2.1, showing that if
     $Y = Y_1 \cup Y_2$ is a union of two closed $S$-invariant subsystems with $Y_1 \cap Y_2 \ne
     \emptyset$ both having completely positive mean dimension, then $(Y, S)$ has completely
     positive mean dimension.
   - `hasCompletelyInfiniteEntropy_of_union` and `hasCompletelyPositiveEntropy_of_union`: the
     topological entropy counterparts noted in the remarks of Section 2 (`main.tex:92`).
   - `hasCompletelyPositiveMeanDim_of_iUnion_fin` and
     `hasCompletelyInfiniteEntropy_of_iUnion_fin`: finite-union corollaries for Section 3 examples.
2. **Main theorem (`\label{main1}`, `main.tex:36–43, 59–90`)**:
   - `disjoint_blockBaseSet_blockPhaseSet_one_of_disjoint_blockDiagonal`: monotone convergence
     argument showing $B \cap \Delta = \emptyset \implies X_0 \cap X_1 = \emptyset$ (`main.tex:67`).
   - `exists_bool_factor_of_disjoint_blockBaseSet_blockPhaseSet_one`: construction of the
     nontrivial two-point swap factor `(Bool, (!·))` of zero topological entropy and zero mean
     dimension (`main.tex:69`).
   - `hasCompletelyPositiveMeanDim_of_inter_blockDiagonal` and
     `hasCompletelyInfiniteEntropy_of_inter_blockDiagonal`: the implication (iii) $\implies$ (ii)
     and (iii) $\implies$ (i) for arbitrary compact metrizable alphabets and positive block lengths
     (`main.tex:71–82, 101`).
   - `main_theorem` (and pairwise equivalences): full equivalence of (i), (ii), and (iii) for
     path-connected closed $B \subseteq [0, 1]^2$.
3. **Section 2 rectangle remark (`main.tex:94`)**:
   - `isTopologicallyConjugate_blockSubshift_iterate_two_of_square`: for a square
     $B = [c, c']^2$, $(X, \sigma^2)$ is topologically conjugate to $(B^\mathbb{Z}, \sigma_B)$.
   - `not_isTopologicallyConjugate_twoSidedShift_of_rectangle`: disproof of the general rectangle
     conjugacy claim in the Section 2 remark (`main.tex:94`), showing that for
     $B = [0, 1] \times [0, 1/2]$ (which is a closed rectangle intersecting the diagonal),
     $(X, \sigma^2)$ is not topologically conjugate to any two-sided full shift $(A^\mathbb{Z},
     \sigma)$.
-/

public section

open Dynamics Filter Function Set Topology
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2504_11040

universe u v

/-! ### Finite-system entropy/mean-dimension helpers and closed-subsystem entropy monotonicity -/

/-- A self-map on a nonempty finite metrizable space has zero AKM topological entropy
(`main.tex:69, 108, 121`). -/
theorem akmEntropy_eq_zero_of_finite {Z : Type u} [TopologicalSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [Nonempty Z] [Finite Z]
    {R : Z → Z} :
    akmEntropy R Set.univ = 0 := by
  let uZ : UniformSpace Z := (TopologicalSpace.metrizableSpaceMetric Z).toUniformSpace
  rw [@akmEntropy_eq_coverEntropy Z uZ R Set.univ Set.finite_univ.isCompact
    (mapsTo_univ R Set.univ)]
  exact @coverEntropy_of_finite Z uZ R Set.univ Set.univ_nonempty Set.finite_univ

/-- A self-map on a finite $T_1$ space has zero Gromov mean dimension (`main.tex:69, 108, 121`). -/
theorem meanDim_eq_zero_of_finite {Z : Type u} [TopologicalSpace Z] [T1Space Z] [Finite Z]
    (R : Z → Z) :
    meanDim R = 0 := by
  by_cases hne : Nonempty Z
  · have hdim : coveringDim Z = 0 := coveringDim_eq_zero_of_finite_of_t1Space Z
    exact meanDim_eq_zero_of_coveringDim_lt_top (by rw [hdim]; decide)
  · have : IsEmpty Z := not_nonempty_iff.mp hne
    have hdim : coveringDim Z = ⊥ := coveringDim_of_isEmpty Z
    exact meanDim_eq_zero_of_coveringDim_lt_top (by rw [hdim]; exact WithBot.bot_lt_coe ⊤)

/-- On any topological space, the AKM topological entropy of a closed invariant subsystem is bounded
above by the AKM topological entropy of the ambient system. -/
theorem akmEntropy_restrict_le {Z : Type u} [TopologicalSpace Z] {R : Z → Z}
    {F : Set Z} (hF : IsClosedInvariant R F) :
    akmEntropy (hF.2.restrict R F F) Set.univ ≤ akmEntropy R Set.univ := by
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · have : IsEmpty (∅ : Set Z) := inferInstance
    rw [akmEntropy_def]
    refine iSup₂_le fun U _ ↦ ?_
    rw [akmCoverEntropy_def]
    have h0 : ∀ n : ℕ,
        (subcoverMincard (Set.univ : Set (∅ : Set Z))
          (dynSetCover (hF.2.restrict R ∅ ∅) U n)).toENNReal = 0 := fun n ↦ by
      have hempty : (Set.univ : Set (∅ : Set Z)) = ∅ := Set.eq_empty_of_isEmpty _
      rw [hempty, subcoverMincard_empty, ENat.toENNReal_zero]
    have hexp :
        ExpGrowth.expGrowthSup (fun n ↦
          (subcoverMincard (Set.univ : Set (∅ : Set Z))
            (dynSetCover (hF.2.restrict R ∅ ∅) U n)).toENNReal) = ⊥ := by
      simp_rw [h0]
      exact ExpGrowth.expGrowthSup_zero
    rw [hexp]
    exact bot_le
  · let R₁ : F → F := hF.2.restrict R F F
    have hsemi : Semiconj (Subtype.val : F → Z) R₁ R := fun _ ↦ rfl
    rw [akmEntropy_def]
    refine iSup₂_le fun U hU ↦ ?_
    have hopen_ext : ∀ A : U, ∃ V : Set Z, IsOpen V ∧ (Subtype.val ⁻¹' V = A.1) := fun A ↦
      isOpen_induced_iff.mp (hU.isOpen A.2)
    choose V hV_open hV_pre using hopen_ext
    let W : Set (Set Z) := insert Fᶜ (Set.range V)
    have hW_open : IsOpenCover Set.univ W := by
      refine ⟨?_, fun z _ ↦ ?_⟩
      · rintro B (rfl | ⟨A, rfl⟩)
        · exact hF.1.isOpen_compl
        · exact hV_open A
      · by_cases hz : z ∈ F
        · obtain ⟨A, hAU, hzA⟩ := Set.mem_sUnion.mp (hU.isSetCover (Set.mem_univ (⟨z, hz⟩ : F)))
          refine Set.mem_sUnion.mpr ⟨V ⟨A, hAU⟩, Or.inr ⟨⟨A, hAU⟩, rfl⟩, ?_⟩
          have hpre : (⟨z, hz⟩ : F) ∈ Subtype.val ⁻¹' V ⟨A, hAU⟩ := by
            rw [hV_pre ⟨A, hAU⟩]; exact hzA
          exact hpre
        · exact Set.mem_sUnion.mpr ⟨Fᶜ, Or.inl rfl, hz⟩
    obtain ⟨x₀, hx₀⟩ := hF_ne
    obtain ⟨A₀, hA₀U, _⟩ := Set.mem_sUnion.mp (hU.isSetCover (Set.mem_univ (⟨x₀, hx₀⟩ : F)))
    have href : IsCoverRefinement (coverPreimage (Subtype.val : F → Z) W) U := by
      rintro B ⟨C, rfl | ⟨A, rfl⟩, rfl⟩
      · refine ⟨A₀, hA₀U, fun y hy ↦ False.elim (hy y.2)⟩
      · refine ⟨A.1, A.2, ?_⟩
        dsimp only
        rw [hV_pre A]
    have href_dyn : ∀ n : ℕ,
        IsCoverRefinement (dynSetCover R₁ (coverPreimage (Subtype.val : F → Z) W) n)
          (dynSetCover R₁ U n) := fun n ↦ by
      cases n with
      | zero =>
        rw [dynSetCover_zero, dynSetCover_zero]
      | succ m =>
        rw [isCoverRefinement_iff]
        intro E hE
        rw [mem_dynSetCover_succ_iff] at hE
        rcases hE with ⟨A, hA, rfl⟩
        have hch : ∀ k : Fin (m + 1), ∃ B ∈ U, A k ⊆ B := fun k ↦
          isCoverRefinement_iff.mp href (A k) (hA k)
        choose B hBU hAB using hch
        refine ⟨⋂ k : Fin (m + 1), R₁^[(k : ℕ)] ⁻¹' B k,
          mem_dynSetCover_succ_iff.mpr ⟨B, hBU, rfl⟩, ?_⟩
        exact Set.iInter_mono fun k ↦ Set.preimage_mono (hAB k)
    have hcard : ∀ n : ℕ,
        (subcoverMincard (Set.univ : Set F) (dynSetCover R₁ U n)).toENNReal ≤
          (subcoverMincard (Set.univ : Set Z) (dynSetCover R W n)).toENNReal := fun n ↦ by
      refine ENat.toENNReal_mono ?_
      have h1 :
          subcoverMincard (Set.univ : Set F) (dynSetCover R₁ U n) ≤
            subcoverMincard (Set.univ : Set F)
              (dynSetCover R₁ (coverPreimage (Subtype.val : F → Z) W) n) :=
        (href_dyn n).subcoverMincard_le Set.univ
      have h2 :
          subcoverMincard (Set.univ : Set F)
              (dynSetCover R₁ (coverPreimage (Subtype.val : F → Z) W) n) =
            subcoverMincard ((Subtype.val : F → Z) '' Set.univ) (dynSetCover R W n) :=
        subcoverMincard_dynSetCover_of_semiconj hsemi Set.univ W n
      have h3 :
          subcoverMincard ((Subtype.val : F → Z) '' Set.univ) (dynSetCover R W n) ≤
            subcoverMincard (Set.univ : Set Z) (dynSetCover R W n) :=
        subcoverMincard_mono_subset (Set.subset_univ _) _
      exact (h1.trans_eq h2).trans h3
    have hcov_le : akmCoverEntropy R₁ Set.univ U ≤ akmCoverEntropy R Set.univ W := by
      rw [akmCoverEntropy_def, akmCoverEntropy_def]
      exact ExpGrowth.expGrowthSup_monotone hcard
    exact hcov_le.trans (le_iSup₂ (f := fun (C : Set (Set Z)) (_ : IsOpenCover Set.univ C) ↦
      akmCoverEntropy R Set.univ C) W hW_open)

/-! ### General union lemmas (Lemma 2.1, `main.tex:84–92`) -/

private lemma exists_nontrivial_image_of_union_inter_nonempty {Y Z : Type*} [Nontrivial Z]
    {Y₁ Y₂ : Set Y} (hcov : Y₁ ∪ Y₂ = Set.univ) (hinter : (Y₁ ∩ Y₂).Nonempty)
    {π : Y → Z} (hsurj : Surjective π) :
    Nontrivial (π '' Y₁) ∨ Nontrivial (π '' Y₂) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hsub1, hsub2⟩
  rcases hinter with ⟨y₀, hy₀1, hy₀2⟩
  obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne Z
  have hall : ∀ z : Z, z = π y₀ := fun z ↦ by
    obtain ⟨y, rfl⟩ := hsurj z
    have hy : y ∈ Y₁ ∪ Y₂ := hcov ▸ Set.mem_univ y
    rcases hy with hy1 | hy2
    · exact congrArg Subtype.val
        (@Subsingleton.elim _ hsub1 ⟨π y, y, hy1, rfl⟩ ⟨π y₀, y₀, hy₀1, rfl⟩)
    · exact congrArg Subtype.val
        (@Subsingleton.elim _ hsub2 ⟨π y, y, hy2, rfl⟩ ⟨π y₀, y₀, hy₀2, rfl⟩)
  exact hne ((hall z₁).trans (hall z₂).symm)

private lemma isClosedInvariant_image_of_factor {Y Z : Type*}
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    {S : Y → Y} {R : Z → Z} {π : Y → Z} (hπ : IsTopologicalSemiconj π S R)
    {F : Set Y} (hF : IsClosedInvariant S F) :
    IsClosedInvariant R (π '' F) := by
  refine ⟨(hF.1.isCompact.image hπ.continuous).isClosed, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨S y, hF.2 hy, hπ.semiconj y⟩

private def restrictFactorMap {Y Z : Type*} {π : Y → Z} {F : Set Y} (y : F) : (π '' F) :=
  ⟨π y.1, y.1, y.2, rfl⟩

private lemma isTopologicalSemiconj_restrictFactorMap {Y Z : Type*}
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    {S : Y → Y} {R : Z → Z} {π : Y → Z} (hπ : IsTopologicalSemiconj π S R)
    {F : Set Y} (hF : IsClosedInvariant S F) :
    IsTopologicalSemiconj (restrictFactorMap (π := π) (F := F)) (hF.2.restrict S F F)
      ((isClosedInvariant_image_of_factor hπ hF).2.restrict R (π '' F) (π '' F)) := by
  rw [isTopologicalSemiconj_iff]
  refine ⟨(hπ.continuous.comp continuous_subtype_val).subtype_mk _, ?_, ?_⟩
  · rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  · intro y
    exact Subtype.ext (hπ.semiconj y.1)

private lemma union_nontrivial_branch {Y Z : Type u}
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nontrivial Z]
    {S : Y → Y} {R : Z → Z} {π : Y → Z} (hπ : IsTopologicalSemiconj π S R)
    {Y₁ Y₂ : Set Y} (hY₁ : IsClosedInvariant S Y₁) (hY₂ : IsClosedInvariant S Y₂)
    (hcov : Y₁ ∪ Y₂ = Set.univ) (hinter : (Y₁ ∩ Y₂).Nonempty) :
    (Nontrivial (π '' Y₁) ∧ CompactSpace (π '' Y₁) ∧ IsClosedInvariant R (π '' Y₁)) ∨
      (Nontrivial (π '' Y₂) ∧ CompactSpace (π '' Y₂) ∧ IsClosedInvariant R (π '' Y₂)) := by
  rcases exists_nontrivial_image_of_union_inter_nonempty hcov hinter hπ.surjective with hnt | hnt
  · have hZ := isClosedInvariant_image_of_factor hπ hY₁
    exact Or.inl ⟨hnt, isCompact_iff_compactSpace.mp hZ.1.isCompact, hZ⟩
  · have hZ := isClosedInvariant_image_of_factor hπ hY₂
    exact Or.inr ⟨hnt, isCompact_iff_compactSpace.mp hZ.1.isCompact, hZ⟩

private lemma iUnion_fin_nontrivial_branch {Y Z : Type u}
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nontrivial Z]
    {S : Y → Y} {R : Z → Z} {π : Y → Z} (hπ : IsTopologicalSemiconj π S R)
    {q : ℕ} {F : Fin q → Set Y} (hF : ∀ r, IsClosedInvariant S (F r))
    (hcov : (⋃ r, F r) = Set.univ) (hinter : (⋂ r, F r).Nonempty) :
    ∃ r : Fin q, Nontrivial (π '' F r) ∧ CompactSpace (π '' F r) ∧
      IsClosedInvariant R (π '' F r) := by
  rcases hinter with ⟨y₀, hy₀⟩
  have hy₀_mem : ∀ r, y₀ ∈ F r := Set.mem_iInter.mp hy₀
  have hex : ∃ r : Fin q, Nontrivial (π '' F r) := by
    by_contra hall
    push Not at hall
    obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne Z
    have heq : ∀ z : Z, z = π y₀ := fun z ↦ by
      obtain ⟨y, rfl⟩ := hπ.surjective z
      obtain ⟨r, hyr⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ y)
      exact congrArg Subtype.val
        (@Subsingleton.elim _ (hall r) ⟨π y, y, hyr, rfl⟩ ⟨π y₀, y₀, hy₀_mem r, rfl⟩)
    exact hne ((heq z₁).trans (heq z₂).symm)
  rcases hex with ⟨r, hntr⟩
  have hZr := isClosedInvariant_image_of_factor hπ (hF r)
  exact ⟨r, hntr, isCompact_iff_compactSpace.mp hZr.1.isCompact, hZr⟩

/-- **Lemma 2.1 (`\label{general}`, `main.tex:84–89`)**: Let $(Y, S)$ be a compact dynamical system
and let $(Y_1, S)$ and $(Y_2, S)$ be closed $S$-invariant subsystems such that $Y = Y_1 \cup Y_2$
and $Y_1 \cap Y_2 \ne \emptyset$. If both $(Y_1, S)$ and $(Y_2, S)$ have completely positive mean
dimension, then so does $(Y, S)$. -/
theorem hasCompletelyPositiveMeanDim_of_union {Y : Type u}
    [TopologicalSpace Y] [CompactSpace Y]
    {S : Y → Y} {Y₁ Y₂ : Set Y}
    (hY₁ : IsClosedInvariant S Y₁) (hY₂ : IsClosedInvariant S Y₂)
    (hcov : Y₁ ∪ Y₂ = Set.univ) (hinter : (Y₁ ∩ Y₂).Nonempty)
    (h₁ : HasCompletelyPositiveMeanDim (hY₁.2.restrict S Y₁ Y₁))
    (h₂ : HasCompletelyPositiveMeanDim (hY₂.2.restrict S Y₂ Y₂)) :
    HasCompletelyPositiveMeanDim S := by
  rw [hasCompletelyPositiveMeanDim_iff]
  intro Z _ _ _ _ R hR ⟨π, hπ⟩
  rcases union_nontrivial_branch hπ hY₁ hY₂ hcov hinter with ⟨_, _, _⟩ | ⟨_, _, _⟩
  · exact (h₁.meanDim_pos ((hR.comp continuous_subtype_val).subtype_mk _)
      (isTopologicalSemiconj_restrictFactorMap hπ hY₁)).trans_le
      (meanDim_le_of_semiconj_injective continuous_subtype_val Subtype.val_injective fun _ ↦ rfl)
  · exact (h₂.meanDim_pos ((hR.comp continuous_subtype_val).subtype_mk _)
      (isTopologicalSemiconj_restrictFactorMap hπ hY₂)).trans_le
      (meanDim_le_of_semiconj_injective continuous_subtype_val Subtype.val_injective fun _ ↦ rfl)

/-- **Section 2 remark (`main.tex:92`) — infinite topological entropy union lemma**: if
$Y = Y_1 \cup Y_2$ with $Y_1 \cap Y_2 \ne \emptyset$ and both closed $S$-invariant subsystems
$(Y_1, S)$ and $(Y_2, S)$ have completely infinite topological entropy, then so does $(Y, S)$. -/
theorem hasCompletelyInfiniteEntropy_of_union {Y : Type u}
    [TopologicalSpace Y] [CompactSpace Y]
    {S : Y → Y} {Y₁ Y₂ : Set Y}
    (hY₁ : IsClosedInvariant S Y₁) (hY₂ : IsClosedInvariant S Y₂)
    (hcov : Y₁ ∪ Y₂ = Set.univ) (hinter : (Y₁ ∩ Y₂).Nonempty)
    (h₁ : HasCompletelyInfiniteEntropy (hY₁.2.restrict S Y₁ Y₁))
    (h₂ : HasCompletelyInfiniteEntropy (hY₂.2.restrict S Y₂ Y₂)) :
    HasCompletelyInfiniteEntropy S := by
  rw [hasCompletelyInfiniteEntropy_iff]
  intro Z _ _ _ _ R hR ⟨π, hπ⟩
  rcases union_nontrivial_branch hπ hY₁ hY₂ hcov hinter with ⟨_, _, hZ⟩ | ⟨_, _, hZ⟩
  · exact top_unique (h₁.akmEntropy_eq_top ((hR.comp continuous_subtype_val).subtype_mk _)
      (isTopologicalSemiconj_restrictFactorMap hπ hY₁) ▸ akmEntropy_restrict_le hZ)
  · exact top_unique (h₂.akmEntropy_eq_top ((hR.comp continuous_subtype_val).subtype_mk _)
      (isTopologicalSemiconj_restrictFactorMap hπ hY₂) ▸ akmEntropy_restrict_le hZ)

/-- **Section 2 remark (`main.tex:92`) — positive topological entropy union lemma**: if
$Y = Y_1 \cup Y_2$ with $Y_1 \cap Y_2 \ne \emptyset$ and every nontrivial compact metrizable
factor of $(Y_1, S)$ and $(Y_2, S)$ has positive AKM topological entropy, then every nontrivial
compact metrizable factor of $(Y, S)$ has positive AKM topological entropy. -/
theorem hasCompletelyPositiveEntropy_of_union {Y : Type u}
    [TopologicalSpace Y] [CompactSpace Y]
    {S : Y → Y} {Y₁ Y₂ : Set Y}
    (hY₁ : IsClosedInvariant S Y₁) (hY₂ : IsClosedInvariant S Y₂)
    (hcov : Y₁ ∪ Y₂ = Set.univ) (hinter : (Y₁ ∩ Y₂).Nonempty)
    (h₁ : ∀ (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
      [Nontrivial Z] (R : Z → Z), Continuous R →
      IsTopologicalFactor R (hY₁.2.restrict S Y₁ Y₁) →
      0 < akmEntropy R Set.univ)
    (h₂ : ∀ (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
      [Nontrivial Z] (R : Z → Z), Continuous R →
      IsTopologicalFactor R (hY₂.2.restrict S Y₂ Y₂) →
      0 < akmEntropy R Set.univ) :
    ∀ (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
      [Nontrivial Z] (R : Z → Z), Continuous R →
      IsTopologicalFactor R S →
      0 < akmEntropy R Set.univ := by
  intro Z _ _ _ _ R hR ⟨π, hπ⟩
  rcases union_nontrivial_branch hπ hY₁ hY₂ hcov hinter with ⟨_, _, hZ⟩ | ⟨_, _, hZ⟩
  · exact (h₁ (π '' Y₁) _ ((hR.comp continuous_subtype_val).subtype_mk _)
      ⟨_, isTopologicalSemiconj_restrictFactorMap hπ hY₁⟩).trans_le (akmEntropy_restrict_le hZ)
  · exact (h₂ (π '' Y₂) _ ((hR.comp continuous_subtype_val).subtype_mk _)
      ⟨_, isTopologicalSemiconj_restrictFactorMap hπ hY₂⟩).trans_le (akmEntropy_restrict_le hZ)

/-- Finite-union corollary of Lemma 2.1 (`main.tex:92, 101, 106`): if
$Y = \bigcup_{r : \mathrm{Fin}\,q} Y_r$ ($q > 0$) is a union of closed $S$-invariant subsystems
sharing a common point $y_0 \in \bigcap_r Y_r$ and each $(Y_r, S)$ has completely positive mean
dimension, then $(Y, S)$ has completely positive mean dimension. -/
theorem hasCompletelyPositiveMeanDim_of_iUnion_fin {Y : Type u}
    [TopologicalSpace Y] [CompactSpace Y]
    {S : Y → Y} {q : ℕ} {F : Fin q → Set Y}
    (hF : ∀ r, IsClosedInvariant S (F r))
    (hcov : (⋃ r, F r) = Set.univ)
    (hinter : (⋂ r, F r).Nonempty)
    (hmdim : ∀ r, HasCompletelyPositiveMeanDim ((hF r).2.restrict S (F r) (F r))) :
    HasCompletelyPositiveMeanDim S := by
  rw [hasCompletelyPositiveMeanDim_iff]
  intro Z _ _ _ _ R hR ⟨π, hπ⟩
  obtain ⟨r, _, _, _⟩ := iUnion_fin_nontrivial_branch hπ hF hcov hinter
  exact ((hmdim r).meanDim_pos ((hR.comp continuous_subtype_val).subtype_mk _)
    (isTopologicalSemiconj_restrictFactorMap hπ (hF r))).trans_le
    (meanDim_le_of_semiconj_injective continuous_subtype_val Subtype.val_injective fun _ ↦ rfl)

/-- Finite-union corollary of Lemma 2.1 for completely infinite topological entropy
(`main.tex:92, 101, 106`). -/
theorem hasCompletelyInfiniteEntropy_of_iUnion_fin {Y : Type u}
    [TopologicalSpace Y] [CompactSpace Y]
    {S : Y → Y} {q : ℕ} {F : Fin q → Set Y}
    (hF : ∀ r, IsClosedInvariant S (F r))
    (hcov : (⋃ r, F r) = Set.univ)
    (hinter : (⋂ r, F r).Nonempty)
    (hent : ∀ r, HasCompletelyInfiniteEntropy ((hF r).2.restrict S (F r) (F r))) :
    HasCompletelyInfiniteEntropy S := by
  rw [hasCompletelyInfiniteEntropy_iff]
  intro Z _ _ _ _ R hR ⟨π, hπ⟩
  obtain ⟨r, _, _, hZr⟩ := iUnion_fin_nontrivial_branch hπ hF hcov hinter
  exact top_unique ((hent r).akmEntropy_eq_top ((hR.comp continuous_subtype_val).subtype_mk _)
    (isTopologicalSemiconj_restrictFactorMap hπ (hF r)) ▸ akmEntropy_restrict_le hZr)

/-! ### Phase subsystems inside `blockSubshiftSet` and implication `(iii) → (ii)` / `(iii) → (i)` -/

/-- The image of the $r$-th phase set $X_r$ inside the subtype `blockSubshiftSet q B`. -/
def blockPhaseInSubshift {K : Type u} [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) :
    Set (blockSubshiftSet q B) :=
  {x : blockSubshiftSet q B | x.1 ∈ blockPhaseSet q B r}

/-- Membership characterization for `blockPhaseInSubshift`. -/
@[simp, grind =]
theorem mem_blockPhaseInSubshift_iff {K : Type u} [TopologicalSpace K] {q : ℕ}
    {B : Set (Fin q → K)} {r : ℤ} {x : blockSubshiftSet q B} :
    x ∈ blockPhaseInSubshift q B r ↔ x.1 ∈ blockPhaseSet q B r := by rfl

/-- `blockPhaseInSubshift q B r` is closed and `(blockSubshift q B)^[q]`-invariant (`main.tex:74`).
-/
theorem isClosedInvariant_blockPhaseInSubshift {K : Type u} [TopologicalSpace K] {q : ℕ}
    {B : Set (Fin q → K)} (hB : IsClosed B) (r : ℤ) :
    IsClosedInvariant ((blockSubshift q B)^[q]) (blockPhaseInSubshift q B r) := by
  refine ⟨(isClosed_blockPhaseSet hB r).preimage continuous_subtype_val, fun x hx ↦ ?_⟩
  rw [mem_blockPhaseInSubshift_iff, blockSubshift_iterate_coe]
  exact mapsTo_twoSidedShift_iterate_blockPhaseSet q B r hx

/-- Homeomorphism identifying `blockPhaseInSubshift q B r` with `blockPhaseSet q B r`. -/
def blockPhaseInSubshiftHomeomorph {K : Type u} [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K))
    (r : ℤ) :
    blockPhaseInSubshift q B r ≃ₜ blockPhaseSet q B r where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨blockPhaseInclusion q B r y,
    mem_blockPhaseInSubshift_iff.mpr (by simp [blockPhaseInclusion_coe])⟩
  left_inv x := by ext; simp [blockPhaseInclusion_coe]
  right_inv y := by ext; simp [blockPhaseInclusion_coe]
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_blockPhaseInclusion q B r).subtype_mk _

/-- The restricted $q$-th iterate on `blockPhaseInSubshift q B r` is topologically conjugate to
`blockPhaseIterateMap q B r`. -/
theorem isTopologicallyConjugate_blockPhaseInSubshift {K : Type u} [TopologicalSpace K] {q : ℕ}
    {B : Set (Fin q → K)} (hB : IsClosed B) (r : ℤ) :
    IsTopologicallyConjugate
      ((isClosedInvariant_blockPhaseInSubshift hB r).2.restrict ((blockSubshift q B)^[q]) _ _)
      (blockPhaseIterateMap q B r) :=
  isTopologicallyConjugate_iff.mpr
    ⟨blockPhaseInSubshiftHomeomorph q B r, fun x ↦ by
      ext
      simp [blockPhaseInSubshiftHomeomorph]⟩

/-- For any compact metrizable alphabet $K$, positive integer $q > 0$, and path-connected closed
subset $B \subseteq K^q$, if $\bigcap_{r \in \mathrm{Fin}\,q} X_r \ne \emptyset$, then the subshift
of block type $(X, \sigma)$ has completely positive mean dimension (`main.tex:71–82, 101, 106`). -/
theorem hasCompletelyPositiveMeanDim_of_iInter_blockPhaseSet_nonempty {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {q : ℕ} (hq : 0 < q) {B : Set (Fin q → K)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    (hinter : (⋂ r : Fin q, blockPhaseSet q B (r.1 : ℤ)).Nonempty) :
    HasCompletelyPositiveMeanDim (blockSubshift q B) := by
  have : CompactSpace (blockSubshiftSet q B) :=
    isCompact_iff_compactSpace.mp (isClosed_blockSubshiftSet hq hB_closed).isCompact
  have : TopologicalSpace.MetrizableSpace (ℤ → K) := by
    let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
    exact UniformSpace.metrizableSpace
  have : TopologicalSpace.MetrizableSpace (blockSubshiftSet q B) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  refine HasCompletelyPositiveMeanDim.of_iterate (k := q) ?_
  let F : Fin q → Set (blockSubshiftSet q B) := fun r ↦ blockPhaseInSubshift q B (r.1 : ℤ)
  have hF : ∀ r, IsClosedInvariant ((blockSubshift q B)^[q]) (F r) := fun r ↦
    isClosedInvariant_blockPhaseInSubshift hB_closed (r.1 : ℤ)
  have hcov : (⋃ r, F r) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, mem_blockPhaseInSubshift_iff]
    have hx : x.1 ∈ ⋃ r : Fin q, blockPhaseSet q B (r.1 : ℤ) :=
      blockSubshiftSet_eq_iUnion_fin hq B ▸ x.2
    exact Set.mem_iUnion.mp hx
  have hinter' : (⋂ r, F r).Nonempty := by
    rcases hinter with ⟨x, hx⟩
    have hx_all : ∀ r : Fin q, x ∈ blockPhaseSet q B (r.1 : ℤ) := Set.mem_iInter.mp hx
    have hx_sub : x ∈ blockSubshiftSet q B :=
      blockPhaseSet_subset_blockSubshiftSet q B 0 (hx_all ⟨0, hq⟩)
    exact ⟨⟨x, hx_sub⟩, Set.mem_iInter.mpr fun r ↦ hx_all r⟩
  refine hasCompletelyPositiveMeanDim_of_iUnion_fin hF hcov hinter' fun r ↦ ?_
  have hconj := isTopologicallyConjugate_blockPhaseInSubshift hB_closed (r.1 : ℤ)
  rw [hconj.hasCompletelyPositiveMeanDim_iff]
  exact hasCompletelyPositiveMeanDim_blockPhaseIterateMap hq hB_closed hB_path (r.1 : ℤ)

/-- For any compact metrizable alphabet $K$, positive integer $q > 0$, and path-connected closed
subset $B \subseteq K^q$, if $\bigcap_{r \in \mathrm{Fin}\,q} X_r \ne \emptyset$, then $(X, \sigma)$
has completely infinite topological entropy (`main.tex:71–82, 101, 106`). -/
theorem hasCompletelyInfiniteEntropy_of_iInter_blockPhaseSet_nonempty {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {q : ℕ} (hq : 0 < q) {B : Set (Fin q → K)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    (hinter : (⋂ r : Fin q, blockPhaseSet q B (r.1 : ℤ)).Nonempty) :
    HasCompletelyInfiniteEntropy (blockSubshift q B) := by
  have : CompactSpace (blockSubshiftSet q B) :=
    isCompact_iff_compactSpace.mp (isClosed_blockSubshiftSet hq hB_closed).isCompact
  have : TopologicalSpace.MetrizableSpace (ℤ → K) := by
    let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
    exact UniformSpace.metrizableSpace
  have : TopologicalSpace.MetrizableSpace (blockSubshiftSet q B) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  refine HasCompletelyInfiniteEntropy.of_iterate (k := q) ?_
  let F : Fin q → Set (blockSubshiftSet q B) := fun r ↦ blockPhaseInSubshift q B (r.1 : ℤ)
  have hF : ∀ r, IsClosedInvariant ((blockSubshift q B)^[q]) (F r) := fun r ↦
    isClosedInvariant_blockPhaseInSubshift hB_closed (r.1 : ℤ)
  have hcov : (⋃ r, F r) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, mem_blockPhaseInSubshift_iff]
    have hx : x.1 ∈ ⋃ r : Fin q, blockPhaseSet q B (r.1 : ℤ) :=
      blockSubshiftSet_eq_iUnion_fin hq B ▸ x.2
    exact Set.mem_iUnion.mp hx
  have hinter' : (⋂ r, F r).Nonempty := by
    rcases hinter with ⟨x, hx⟩
    have hx_all : ∀ r : Fin q, x ∈ blockPhaseSet q B (r.1 : ℤ) := Set.mem_iInter.mp hx
    have hx_sub : x ∈ blockSubshiftSet q B :=
      blockPhaseSet_subset_blockSubshiftSet q B 0 (hx_all ⟨0, hq⟩)
    exact ⟨⟨x, hx_sub⟩, Set.mem_iInter.mpr fun r ↦ hx_all r⟩
  refine hasCompletelyInfiniteEntropy_of_iUnion_fin hF hcov hinter' fun r ↦ ?_
  have hconj := isTopologicallyConjugate_blockPhaseInSubshift hB_closed (r.1 : ℤ)
  rw [hconj.hasCompletelyInfiniteEntropy_iff]
  exact hasCompletelyInfiniteEntropy_blockPhaseIterateMap hq hB_closed hB_path (r.1 : ℤ)

/-- **Implication (iii) $\implies$ (ii) for arbitrary alphabets and block lengths
(`main.tex:71–82, 101`)**: if $B \subseteq K^q$ is path-connected, closed, and meets the diagonal
of $K^q$, then $(X, \sigma)$ has completely positive mean dimension. -/
theorem hasCompletelyPositiveMeanDim_of_inter_blockDiagonal {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {q : ℕ} (hq : 0 < q) {B : Set (Fin q → K)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    (hdiag : (B ∩ blockDiagonal K q).Nonempty) :
    HasCompletelyPositiveMeanDim (blockSubshift q B) := by
  refine hasCompletelyPositiveMeanDim_of_iInter_blockPhaseSet_nonempty hq hB_closed hB_path ?_
  rcases nonempty_iInter_blockPhaseSet_of_inter_blockDiagonal hdiag with ⟨x, hx⟩
  exact ⟨x, Set.mem_iInter.mpr fun r ↦ Set.mem_iInter.mp hx (r.1 : ℤ)⟩

/-- **Implication (iii) $\implies$ (i) for arbitrary alphabets and block lengths
(`main.tex:71–82, 101`)**: if $B \subseteq K^q$ is path-connected, closed, and meets the diagonal
of $K^q$, then $(X, \sigma)$ has completely infinite topological entropy. -/
theorem hasCompletelyInfiniteEntropy_of_inter_blockDiagonal {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {q : ℕ} (hq : 0 < q) {B : Set (Fin q → K)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    (hdiag : (B ∩ blockDiagonal K q).Nonempty) :
    HasCompletelyInfiniteEntropy (blockSubshift q B) := by
  refine hasCompletelyInfiniteEntropy_of_iInter_blockPhaseSet_nonempty hq hB_closed hB_path ?_
  rcases nonempty_iInter_blockPhaseSet_of_inter_blockDiagonal hdiag with ⟨x, hx⟩
  exact ⟨x, Set.mem_iInter.mpr fun r ↦ Set.mem_iInter.mp hx (r.1 : ℤ)⟩

/-! ### Implication `(i) → (iii)` and `(ii) → (iii)` for $B \subseteq [0, 1]^2$ -/

/-- If $B \subseteq [0, 1]^2$ is closed, path-connected, and disjoint from the diagonal, then
$X_0 \cap X_1 = \emptyset$ (`main.tex:65–67`). -/
theorem disjoint_blockBaseSet_blockPhaseSet_one_of_disjoint_blockDiagonal
    {B : Set (Fin 2 → unitInterval)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    (hdisj : Disjoint B (blockDiagonal unitInterval 2)) :
    Disjoint (blockBaseSet 2 B) (blockPhaseSet 2 B 1) := by
  let f : (Fin 2 → unitInterval) → ℝ := fun v ↦ (v 1 : ℝ) - (v 0 : ℝ)
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp (continuous_apply 1)).sub
      (continuous_subtype_val.comp (continuous_apply 0))
  have hf_ne : ∀ v ∈ B, f v ≠ 0 := fun v hvB h0 ↦ by
    have heq : v 0 = v 1 := Subtype.ext (sub_eq_zero.mp h0).symm
    exact Set.disjoint_left.mp hdisj hvB (mem_blockDiagonal_two_iff.mpr heq)
  have himg_conn : IsPreconnected (f '' B) :=
    hB_path.isConnected.isPreconnected.image f hf_cont.continuousOn
  have himg_sub : f '' B ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
    rintro _ ⟨v, hvB, rfl⟩
    exact lt_or_gt_of_ne (hf_ne v hvB)
  have hio_disj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hor : (∀ v ∈ B, (v 1 : ℝ) < (v 0 : ℝ)) ∨ (∀ v ∈ B, (v 0 : ℝ) < (v 1 : ℝ)) := by
    have hsplit : f '' B ⊆ Set.Iio (0 : ℝ) ∨ f '' B ⊆ Set.Ioi (0 : ℝ) :=
      himg_conn.subset_or_subset isOpen_Iio isOpen_Ioi hio_disj himg_sub
    rcases hsplit with hlt | hgt
    · exact Or.inl fun v hvB ↦ sub_lt_zero.mp (hlt ⟨v, hvB, rfl⟩)
    · exact Or.inr fun v hvB ↦ sub_pos.mp (hgt ⟨v, hvB, rfl⟩)
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have hx0' : ∀ k : ℤ, extractBlock 2 0 x k ∈ B := mem_blockBaseSet_iff.mp hx0
  have hx1' : ∀ k : ℤ, extractBlock 2 1 x k ∈ B := mem_blockPhaseSet_iff.mp hx1
  have hstep : ∀ k : ℤ,
      ((fun j : Fin 2 ↦ x (2 * k + (j.1 : ℤ))) ∈ B) ∧
        ((fun j : Fin 2 ↦ x (2 * k + 1 + (j.1 : ℤ))) ∈ B) := fun k ↦ by
    refine ⟨?_, ?_⟩
    · convert hx0' k using 1
      ext j; simp only [extractBlock_apply, Nat.cast_ofNat]; congr 2; ring
    · convert hx1' (k + 1) using 1
      ext j; simp only [extractBlock_apply, Nat.cast_ofNat]; congr 2; ring
  rcases hor with hdec | hinc
  · have hstep_gt : ∀ i : ℤ, (x (i + 1) : ℝ) < (x i : ℝ) := fun i ↦ by
      rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h := hdec _ (hstep k).1
        simpa [two_mul, add_assoc] using h
      · have h := hdec _ (hstep k).2
        simpa [add_assoc] using h
    let a : ℕ → ℝ := fun n ↦ (x (n : ℤ) : ℝ)
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
      have h := hstep_gt (n : ℤ)
      dsimp [a]
      exact h.le
    have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (x (n : ℤ)).2.1⟩
    let b : ℝ := ⨅ n : ℕ, a n
    have htend : Tendsto a atTop (𝓝 b) := tendsto_atTop_ciInf ha_anti ha_bdd
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_ciInf fun n ↦ (x (n : ℤ)).2.1, (ciInf_le ha_bdd 0).trans (x 0).2.2⟩
    let b' : unitInterval := ⟨b, hb_mem⟩
    have htend_sub : Tendsto (fun n : ℕ ↦ x (n : ℤ)) atTop (𝓝 b') :=
      tendsto_subtype_rng.mpr htend
    have htend_blk : Tendsto (fun n : ℕ ↦ extractBlock 2 0 x (n : ℤ)) atTop (𝓝 (fun _ ↦ b')) := by
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      have hshift : Tendsto (fun n : ℕ ↦ 2 * n + j.1) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ by dsimp only [id_eq]; omega) tendsto_id
      have hcomp := htend_sub.comp hshift
      refine hcomp.congr fun n ↦ ?_
      simp only [Function.comp_apply, extractBlock_apply]
      congr 1
      push_cast
      ring
    have hdiag_mem : (fun _ : Fin 2 ↦ b') ∈ B :=
      hB_closed.mem_of_tendsto htend_blk (Eventually.of_forall fun n ↦ hx0' (n : ℤ))
    exact Set.disjoint_left.mp hdisj hdiag_mem (mem_blockDiagonal_iff.mpr ⟨b', rfl⟩)
  · have hstep_lt : ∀ i : ℤ, (x i : ℝ) < (x (i + 1) : ℝ) := fun i ↦ by
      rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h := hinc _ (hstep k).1
        simpa [two_mul, add_assoc] using h
      · have h := hinc _ (hstep k).2
        simpa [add_assoc] using h
    let a : ℕ → ℝ := fun n ↦ (x (n : ℤ) : ℝ)
    have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦ by
      have h := hstep_lt (n : ℤ)
      dsimp [a]
      exact h.le
    have ha_bdd : BddAbove (Set.range a) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (x (n : ℤ)).2.2⟩
    let b : ℝ := ⨆ n : ℕ, a n
    have htend : Tendsto a atTop (𝓝 b) := tendsto_atTop_ciSup ha_mono ha_bdd
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨(x 0).2.1.trans (le_ciSup ha_bdd 0), ciSup_le fun n ↦ (x (n : ℤ)).2.2⟩
    let b' : unitInterval := ⟨b, hb_mem⟩
    have htend_sub : Tendsto (fun n : ℕ ↦ x (n : ℤ)) atTop (𝓝 b') :=
      tendsto_subtype_rng.mpr htend
    have htend_blk : Tendsto (fun n : ℕ ↦ extractBlock 2 0 x (n : ℤ)) atTop (𝓝 (fun _ ↦ b')) := by
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      have hshift : Tendsto (fun n : ℕ ↦ 2 * n + j.1) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ by dsimp only [id_eq]; omega) tendsto_id
      have hcomp := htend_sub.comp hshift
      refine hcomp.congr fun n ↦ ?_
      simp only [Function.comp_apply, extractBlock_apply]
      congr 1
      push_cast
      ring
    have hdiag_mem : (fun _ : Fin 2 ↦ b') ∈ B :=
      hB_closed.mem_of_tendsto htend_blk (Eventually.of_forall fun n ↦ hx0' (n : ℤ))
    exact Set.disjoint_left.mp hdisj hdiag_mem (mem_blockDiagonal_iff.mpr ⟨b', rfl⟩)

/-- **Two-point swap factor construction (`main.tex:69`)**: whenever $B \subseteq K^2$ is closed and
nonempty and $X_0 \cap X_1 = \emptyset$, the subshift $(X, \sigma)$ admits the nontrivial two-point
swap system `(Bool, (!·))` as a topological factor. -/
theorem exists_bool_factor_of_disjoint_blockBaseSet_blockPhaseSet_one {K : Type u}
    [TopologicalSpace K] {B : Set (Fin 2 → K)}
    (hB_closed : IsClosed B) (hB_ne : B.Nonempty)
    (hdisj : Disjoint (blockBaseSet 2 B) (blockPhaseSet 2 B 1)) :
    ∃ π : blockSubshiftSet 2 B → Bool,
      IsTopologicalSemiconj π (blockSubshift 2 B) (fun b : Bool ↦ !b) := by
  classical
  let π : blockSubshiftSet 2 B → Bool := fun x ↦ if x.1 ∈ blockBaseSet 2 B then false else true
  have hx_mem : ∀ x : blockSubshiftSet 2 B,
      x.1 ∈ blockBaseSet 2 B ∨ x.1 ∈ blockPhaseSet 2 B 1 := fun x ↦
    (Set.ext_iff.mp (blockSubshiftSet_two_eq_union B) x.1).mp x.2
  have hpre_false : π ⁻¹' {false} = blockPhaseInSubshift 2 B 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_blockPhaseInSubshift_iff, π]
    rw [← blockBaseSet_def]
    by_cases hx : x.1 ∈ blockBaseSet 2 B
    · simp [hx]
    · simp [hx]
  have hpre_true : π ⁻¹' {true} = blockPhaseInSubshift 2 B 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_blockPhaseInSubshift_iff, π]
    by_cases hx : x.1 ∈ blockBaseSet 2 B
    · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact Set.disjoint_left.mp hdisj hx
    · simp only [hx, ↓reduceIte, true_iff]
      exact (hx_mem x).resolve_left hx
  have hcont : Continuous π := by
    rw [continuous_iff_isClosed]
    intro s _
    have hsub : π ⁻¹' s =
        (if false ∈ s then π ⁻¹' {false} else ∅) ∪ (if true ∈ s then π ⁻¹' {true} else ∅) := by
      ext x
      cases hpx : π x <;> simp [hpx]
    rw [hsub, hpre_false, hpre_true]
    refine IsClosed.union ?_ ?_
    · split_ifs
      · exact (isClosedInvariant_blockPhaseInSubshift hB_closed 0).1
      · exact isClosed_empty
    · split_ifs
      · exact (isClosedInvariant_blockPhaseInSubshift hB_closed 1).1
      · exact isClosed_empty
  have hsurj : Surjective π := fun b ↦ by
    cases b
    · obtain ⟨x0, hx0⟩ := nonempty_blockBaseSet (by decide : 0 < 2) hB_ne
      refine ⟨⟨x0, blockBaseSet_subset_blockSubshiftSet 2 B hx0⟩, ?_⟩
      change (if x0 ∈ blockBaseSet 2 B then false else true) = false
      simp [hx0]
    · obtain ⟨x1, hx1⟩ := nonempty_blockPhaseSet (by decide : 0 < 2) hB_ne 1
      have hx1_not0 : x1 ∉ blockBaseSet 2 B := Set.disjoint_right.mp hdisj hx1
      refine ⟨⟨x1, blockPhaseSet_subset_blockSubshiftSet 2 B 1 hx1⟩, ?_⟩
      change (if x1 ∈ blockBaseSet 2 B then false else true) = true
      simp [hx1_not0]
  have hsemi : Semiconj π (blockSubshift 2 B) (fun b : Bool ↦ !b) := fun x ↦ by
    change (if (blockSubshift 2 B x).1 ∈ blockBaseSet 2 B then false else true) =
      !(if x.1 ∈ blockBaseSet 2 B then false else true)
    by_cases hx0 : x.1 ∈ blockBaseSet 2 B
    · have hsx1 : (blockSubshift 2 B x).1 ∈ blockPhaseSet 2 B 1 := by
        rw [blockSubshift_coe, twoSidedShift_mem_blockPhaseSet_two_one_iff]
        exact hx0
      have hsx0 : (blockSubshift 2 B x).1 ∉ blockBaseSet 2 B := Set.disjoint_right.mp hdisj hsx1
      simp only [hx0, hsx0, ↓reduceIte, Bool.not_false]
    · have hx1 : x.1 ∈ blockPhaseSet 2 B 1 := (hx_mem x).resolve_left hx0
      have hsx0 : (blockSubshift 2 B x).1 ∈ blockBaseSet 2 B := by
        rw [blockSubshift_coe, twoSidedShift_mem_blockBaseSet_two_iff]
        exact hx1
      simp only [hx0, hsx0, ↓reduceIte, Bool.not_true]
  exact ⟨π, isTopologicalSemiconj_iff.mpr ⟨hcont, hsurj, hsemi⟩⟩

/-- **Implication (i) $\implies$ (iii) of Theorem 1.1 (`main.tex:64–69`)**. -/
theorem inter_blockDiagonal_nonempty_of_hasCompletelyInfiniteEntropy
    {B : Set (Fin 2 → unitInterval)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    (hent : HasCompletelyInfiniteEntropy (blockSubshift 2 B)) :
    (B ∩ blockDiagonal unitInterval 2).Nonempty := by
  by_contra hnot
  have hdisj_diag : Disjoint B (blockDiagonal unitInterval 2) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
  have hdisj := disjoint_blockBaseSet_blockPhaseSet_one_of_disjoint_blockDiagonal
    hB_closed hB_path hdisj_diag
  obtain ⟨π, hπ⟩ := exists_bool_factor_of_disjoint_blockBaseSet_blockPhaseSet_one
    hB_closed hB_path.nonempty hdisj
  have htop : akmEntropy (fun b : Bool ↦ !b) Set.univ = ⊤ :=
    hent.akmEntropy_eq_top continuous_of_discreteTopology hπ
  have hzero : akmEntropy (fun b : Bool ↦ !b) Set.univ = 0 := akmEntropy_eq_zero_of_finite
  rw [hzero] at htop
  exact EReal.zero_ne_top htop

/-- **Implication (ii) $\implies$ (iii) of Theorem 1.1 (`main.tex:60, 64–69`)**. -/
theorem inter_blockDiagonal_nonempty_of_hasCompletelyPositiveMeanDim
    {B : Set (Fin 2 → unitInterval)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    (hmdim : HasCompletelyPositiveMeanDim (blockSubshift 2 B)) :
    (B ∩ blockDiagonal unitInterval 2).Nonempty := by
  by_contra hnot
  have hdisj_diag : Disjoint B (blockDiagonal unitInterval 2) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
  have hdisj := disjoint_blockBaseSet_blockPhaseSet_one_of_disjoint_blockDiagonal
    hB_closed hB_path hdisj_diag
  obtain ⟨π, hπ⟩ := exists_bool_factor_of_disjoint_blockBaseSet_blockPhaseSet_one
    hB_closed hB_path.nonempty hdisj
  have hpos : 0 < meanDim (fun b : Bool ↦ !b) :=
    hmdim.meanDim_pos continuous_of_discreteTopology hπ
  rw [meanDim_eq_zero_of_finite] at hpos
  exact lt_irrefl 0 hpos

/-! ### Main Theorem (`\label{main1}`, `main.tex:36–43`) -/

/-- **Theorem 1.1 (Main theorem, `main.tex:36–43`)**:
Let $B$ be a path-connected and closed subset of $[0, 1]^2$, and let $(X, \sigma)$ be the subshift
of block type of $([0, 1]^\mathbb{Z}, \sigma)$ associated with $(2, B)$. Then the following three
conditions are equivalent:
- (i) every nontrivial factor of $(X, \sigma)$ has infinite topological entropy;
- (ii) every nontrivial factor of $(X, \sigma)$ has positive mean dimension;
- (iii) the set $B$ and the diagonal of $[0, 1]^2$ intersect. -/
theorem main_theorem {B : Set (Fin 2 → unitInterval)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B) :
    List.TFAE
      [ HasCompletelyInfiniteEntropy (blockSubshift 2 B),
        HasCompletelyPositiveMeanDim (blockSubshift 2 B),
        (B ∩ blockDiagonal unitInterval 2).Nonempty ] := by
  tfae_have 1 → 3 := inter_blockDiagonal_nonempty_of_hasCompletelyInfiniteEntropy hB_closed hB_path
  tfae_have 2 → 3 := inter_blockDiagonal_nonempty_of_hasCompletelyPositiveMeanDim hB_closed hB_path
  tfae_have 3 → 2 :=
    hasCompletelyPositiveMeanDim_of_inter_blockDiagonal (by decide : 0 < 2) hB_closed hB_path
  tfae_have 3 → 1 :=
    hasCompletelyInfiniteEntropy_of_inter_blockDiagonal (by decide : 0 < 2) hB_closed hB_path
  tfae_finish

/-- Pairwise equivalence (i) $\iff$ (iii) of Theorem 1.1 (`main.tex:36–43`). -/
theorem hasCompletelyInfiniteEntropy_iff_inter_blockDiagonal_nonempty
    {B : Set (Fin 2 → unitInterval)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B) :
    HasCompletelyInfiniteEntropy (blockSubshift 2 B) ↔
      (B ∩ blockDiagonal unitInterval 2).Nonempty :=
  (main_theorem hB_closed hB_path).out 1 3

/-- Pairwise equivalence (ii) $\iff$ (iii) of Theorem 1.1 (`main.tex:36–43`). -/
theorem hasCompletelyPositiveMeanDim_iff_inter_blockDiagonal_nonempty
    {B : Set (Fin 2 → unitInterval)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B) :
    HasCompletelyPositiveMeanDim (blockSubshift 2 B) ↔
      (B ∩ blockDiagonal unitInterval 2).Nonempty :=
  (main_theorem hB_closed hB_path).out 2 3

/-- Pairwise equivalence (i) $\iff$ (ii) of Theorem 1.1 (`main.tex:36–43`). -/
theorem hasCompletelyInfiniteEntropy_iff_hasCompletelyPositiveMeanDim_two
    {B : Set (Fin 2 → unitInterval)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B) :
    HasCompletelyInfiniteEntropy (blockSubshift 2 B) ↔
      HasCompletelyPositiveMeanDim (blockSubshift 2 B) :=
  (main_theorem hB_closed hB_path).out 1 2

/-! ### Section 2 rectangle remark (`main.tex:94`): square case and non-square counterexample -/

/-- **Square specialization of the Section 2 remark (`main.tex:94`)**: when
$B = [c, c'] \times [c, c'] \subseteq [0, 1]^2$ is a closed square, the two phase sets coincide
($X_0 = X_1 = X$) and $(X, \sigma^2)$ is topologically conjugate to the two-sided full shift
$(B^\mathbb{Z}, \sigma_B)$. -/
theorem isTopologicallyConjugate_blockSubshift_iterate_two_of_square
    (c c' : unitInterval) :
    let B : Set (Fin 2 → unitInterval) := {v | v 0 ∈ Set.Icc c c' ∧ v 1 ∈ Set.Icc c c'}
    IsTopologicallyConjugate ((blockSubshift 2 B)^[2]) ⇑(twoSidedShift B) := by
  intro B
  have hX0_eq : blockBaseSet 2 B = blockPhaseSet 2 B 1 := by
    ext x
    rw [mem_blockBaseSet_iff, mem_blockPhaseSet_iff]
    constructor
    · intro h k
      have hprev : extractBlock 2 0 x (k - 1) ∈ B := h (k - 1)
      have hcurr : extractBlock 2 0 x k ∈ B := h k
      have h1 : (k - 1) * (2 : ℤ) + (1 : ℤ) - 0 = k * (2 : ℤ) + (0 : ℤ) - 1 := by ring
      have h2 : k * (2 : ℤ) + (0 : ℤ) - 0 = k * (2 : ℤ) + (1 : ℤ) - 1 := by ring
      refine ⟨?_, ?_⟩
      · have hp := hprev.2
        simp only [extractBlock_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at hp
        simpa only [extractBlock_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, ← h1] using hp
      · have hc := hcurr.1
        simp only [extractBlock_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat] at hc
        simpa only [extractBlock_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, ← h2] using hc
    · intro h k
      have hcurr : extractBlock 2 1 x k ∈ B := h k
      have hnext : extractBlock 2 1 x (k + 1) ∈ B := h (k + 1)
      have h1 : k * (2 : ℤ) + (1 : ℤ) - 1 = k * (2 : ℤ) + (0 : ℤ) - 0 := by ring
      have h2 : (k + 1) * (2 : ℤ) + (0 : ℤ) - 1 = k * (2 : ℤ) + (1 : ℤ) - 0 := by ring
      refine ⟨?_, ?_⟩
      · have hc := hcurr.2
        simp only [extractBlock_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at hc
        simpa only [extractBlock_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, ← h1] using hc
      · have hn := hnext.1
        simp only [extractBlock_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat] at hn
        simpa only [extractBlock_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, ← h2] using hn
  have hsub_eq : blockSubshiftSet 2 B = blockPhaseSet 2 B 0 := by
    rw [blockSubshiftSet_two_eq_union B, ← hX0_eq, Set.union_self, blockBaseSet_def]
  let e : blockSubshiftSet 2 B ≃ₜ blockPhaseSet 2 B 0 :=
    { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hsub_eq x.1).mp x.2⟩
      invFun := fun y ↦ ⟨y.1, (Set.ext_iff.mp hsub_eq y.1).mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hconj1 : IsTopologicallyConjugate ((blockSubshift 2 B)^[2]) (blockPhaseIterateMap 2 B 0) :=
    isTopologicallyConjugate_iff.mpr ⟨e, fun x ↦ Subtype.ext (by simp [e])⟩
  exact hconj1.trans (isTopologicallyConjugate_blockPhaseIterateMap (by decide : 0 < 2) B 0)

private lemma twoSidedShift_topologically_transitive {A : Type v} [TopologicalSpace A]
    {U V : Set (ℤ → A)} (hUo : IsOpen U) (hVo : IsOpen V) (hU : U.Nonempty) (hV : V.Nonempty) :
    ∃ n : ℕ, (((⇑(twoSidedShift A))^[n]) '' U ∩ V).Nonempty := by
  rcases hU with ⟨u, hu⟩
  rcases hV with ⟨v, hv⟩
  rw [isOpen_pi_iff] at hUo hVo
  obtain ⟨sI, Uf, hu_in, hI_sub⟩ := hUo u hu
  obtain ⟨sJ, Vf, hv_in, hJ_sub⟩ := hVo v hv
  let M : ℕ := (sI.sup (fun i ↦ i.natAbs)) + (sJ.sup (fun j ↦ j.natAbs)) + 1
  let n : ℕ := M
  have hdisj : ∀ j ∈ sJ, j + (n : ℤ) ∉ sI := fun j hj hmem ↦ by
    have hj_le : j.natAbs ≤ sJ.sup (fun k ↦ k.natAbs) := Finset.le_sup (f := fun k ↦ k.natAbs) hj
    have hi_le : (j + (n : ℤ)).natAbs ≤ sI.sup (fun k ↦ k.natAbs) :=
      Finset.le_sup (f := fun k ↦ k.natAbs) hmem
    dsimp [n, M] at hi_le
    omega
  classical
  let w : ℤ → A := fun i ↦ if i ∈ sI then u i else v (i - (n : ℤ))
  have hwU : w ∈ U := hI_sub fun i hi ↦ by
    have hi' : i ∈ sI := Finset.mem_coe.mp hi
    have : w i = u i := by simp [w, hi']
    rw [this]
    exact (hu_in i hi').2
  have hswV : (⇑(twoSidedShift A))^[n] w ∈ V := hJ_sub fun j hj ↦ by
    rw [twoSidedShift_iterate_apply]
    have hnot : j + (n : ℤ) ∉ sI := hdisj j hj
    have : w (j + (n : ℤ)) = v j := by simp [w, hnot]
    rw [this]
    exact (hv_in j hj).2
  exact ⟨n, (⇑(twoSidedShift A))^[n] w, ⟨w, hwU, rfl⟩, hswV⟩

/-- **Disproof of the general rectangle conjugacy remark (`main.tex:94`)**:
For the closed rectangle $B = [0, 1] \times [0, 1/2] \subseteq [0, 1]^2$, $B$ is closed,
path-connected, and intersects the diagonal of $[0, 1]^2$, yet $(X, \sigma^2)$ is not topologically
conjugate to the two-sided full shift $(A^\mathbb{Z}, \sigma)$ for *any* topological space $A$
(because every full shift is topologically transitive, whereas $X \setminus X_1$ and
$X \setminus X_0$ are nonempty disjoint open $\sigma^2$-invariant subsets of $X$). -/
theorem not_isTopologicallyConjugate_twoSidedShift_of_rectangle :
    let half : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
    let B : Set (Fin 2 → unitInterval) :=
      {v | v 0 ∈ Set.Icc (0 : unitInterval) 1 ∧ v 1 ∈ Set.Icc (0 : unitInterval) half}
    IsClosed B ∧ IsPathConnected B ∧ (B ∩ blockDiagonal unitInterval 2).Nonempty ∧
      ∀ (A : Type v) [TopologicalSpace A],
        ¬ IsTopologicallyConjugate ((blockSubshift 2 B)^[2]) ⇑(twoSidedShift A) := by
  intro half B
  have hB_closed : IsClosed B :=
    (isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_Icc.preimage (continuous_apply 1))
  have h0_mem : (fun _ : Fin 2 ↦ (0 : unitInterval)) ∈ B := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, ?_⟩⟩
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  have hB_path : IsPathConnected B := by
    refine ⟨fun _ ↦ 0, h0_mem, fun v hv ↦ ?_⟩
    let γ : unitInterval → (Fin 2 → unitInterval) := fun t j ↦
      ⟨(t : ℝ) * (v j : ℝ),
        mul_nonneg t.2.1 (v j).2.1,
        by nlinarith [t.2.1, t.2.2, (v j).2.1, (v j).2.2]⟩
    refine ⟨⟨⟨γ, continuous_pi fun j ↦
        (continuous_subtype_val.mul continuous_const).subtype_mk _⟩,
      by ext j; simp [γ], by ext j; simp [γ]⟩, fun t ↦ ?_⟩
    refine ⟨⟨(γ t 0).2.1, (γ t 0).2.2⟩, ⟨(γ t 1).2.1, ?_⟩⟩
    change (t : ℝ) * (v 1 : ℝ) ≤ 1 / 2
    have hv1 : (v 1 : ℝ) ≤ 1 / 2 := hv.2.2
    nlinarith [t.2.1, t.2.2, (v 1).2.1]
  have hdiag : (B ∩ blockDiagonal unitInterval 2).Nonempty :=
    ⟨fun _ ↦ 0, h0_mem, mem_blockDiagonal_iff.mpr ⟨0, rfl⟩⟩
  refine ⟨hB_closed, hB_path, hdiag, fun A _ hconj ↦ ?_⟩
  obtain ⟨e, he⟩ := isTopologicallyConjugate_iff.mp hconj
  let x₀ : ℤ → unitInterval := fun i ↦ if Even i then 1 else 0
  let x₁ : ℤ → unitInterval := fun i ↦ if Even i then 0 else 1
  have hx₀_in0 : x₀ ∈ blockBaseSet 2 B := by
    rw [mem_blockBaseSet_iff]
    intro k
    have hnot : ¬ Even (k * (2 : ℤ) + (1 : ℤ) - 0) := by rintro ⟨m, hm⟩; omega
    refine ⟨⟨(extractBlock 2 0 x₀ k 0).2.1, (extractBlock 2 0 x₀ k 0).2.2⟩,
      ⟨(extractBlock 2 0 x₀ k 1).2.1, ?_⟩⟩
    change ((extractBlock 2 0 x₀ k 1 : unitInterval) : ℝ) ≤ 1 / 2
    simp only [extractBlock_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, x₀, hnot, ↓reduceIte]
    norm_num
  have hx₀_not1 : x₀ ∉ blockPhaseSet 2 B 1 := fun h ↦ by
    have hblk := (mem_blockPhaseSet_iff.mp h) 0
    have hev : Even ((0 : ℤ) * (2 : ℤ) + (1 : ℤ) - 1) := ⟨0, by ring⟩
    have hle : ((extractBlock 2 1 x₀ 0 1 : unitInterval) : ℝ) ≤ 1 / 2 := hblk.2.2
    simp only [extractBlock_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, x₀, hev,
      ↓reduceIte] at hle
    norm_num at hle
  have hx₁_in1 : x₁ ∈ blockPhaseSet 2 B 1 := by
    rw [mem_blockPhaseSet_iff]
    intro k
    have hev : Even (k * (2 : ℤ) + (1 : ℤ) - 1) := ⟨k, by ring⟩
    refine ⟨⟨(extractBlock 2 1 x₁ k 0).2.1, (extractBlock 2 1 x₁ k 0).2.2⟩,
      ⟨(extractBlock 2 1 x₁ k 1).2.1, ?_⟩⟩
    change ((extractBlock 2 1 x₁ k 1 : unitInterval) : ℝ) ≤ 1 / 2
    simp only [extractBlock_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, x₁, hev, ↓reduceIte]
    norm_num
  have hx₁_not0 : x₁ ∉ blockBaseSet 2 B := fun h ↦ by
    have hblk := (mem_blockBaseSet_iff.mp h) 0
    have hnot : ¬ Even ((0 : ℤ) * (2 : ℤ) + (1 : ℤ) - 0) := by rintro ⟨m, hm⟩; omega
    have hle : ((extractBlock 2 0 x₁ 0 1 : unitInterval) : ℝ) ≤ 1 / 2 := hblk.2.2
    simp only [extractBlock_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, x₁, hnot,
      ↓reduceIte] at hle
    norm_num at hle
  let U₀ : Set (blockSubshiftSet 2 B) := (blockPhaseInSubshift 2 B 1)ᶜ
  let V₀ : Set (blockSubshiftSet 2 B) := (blockPhaseInSubshift 2 B 0)ᶜ
  have hU₀_open : IsOpen U₀ := (isClosedInvariant_blockPhaseInSubshift hB_closed 1).1.isOpen_compl
  have hV₀_open : IsOpen V₀ := (isClosedInvariant_blockPhaseInSubshift hB_closed 0).1.isOpen_compl
  have hU₀_ne : U₀.Nonempty := ⟨⟨x₀, blockBaseSet_subset_blockSubshiftSet 2 B hx₀_in0⟩, hx₀_not1⟩
  have hV₀_ne : V₀.Nonempty :=
    ⟨⟨x₁, blockPhaseSet_subset_blockSubshiftSet 2 B 1 hx₁_in1⟩, by
      change x₁ ∉ blockPhaseSet 2 B 0
      rwa [← blockBaseSet_def]⟩
  obtain ⟨n, y, ⟨u, ⟨z, hzU, rfl⟩, rfl⟩, hyV⟩ := twoSidedShift_topologically_transitive
    (e.isOpenMap U₀ hU₀_open) (e.isOpenMap V₀ hV₀_open) (hU₀_ne.image e) (hV₀_ne.image e)
  rcases hyV with ⟨w, hwV, hweq⟩
  have hiter_eq : ((blockSubshift 2 B)^[2])^[n] z = w := by
    apply e.injective
    rw [he.iterate_right n z, hweq]
  have hz0 : z ∈ blockPhaseInSubshift 2 B 0 := by
    rw [mem_blockPhaseInSubshift_iff, ← blockBaseSet_def]
    exact ((Set.ext_iff.mp (blockSubshiftSet_two_eq_union B) z.1).mp z.2).resolve_right hzU
  have hw0 : w ∈ blockPhaseInSubshift 2 B 0 := by
    rw [← hiter_eq]
    exact (isClosedInvariant_blockPhaseInSubshift hB_closed 0).2.iterate n hz0
  exact hwV hw0

end Papers.arxiv_2504_11040
