module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26572.MainTheorem
public import PaperLib.Dynamics.OrnsteinWeiss.Basic

import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Characteristic Classes, Lattice Operations, and Zero Entropy (Definition 2.2 & Section 5)

Formalization of the characteristic-class definitions, lattice operations, and zero-entropy
characteristic class from Section 2.5 (Definition 2.2 `\label{Characteristic class}`) and
Section 5 of `arXiv:2510.26572v1` (Sejal Babel, Martha Łącka, and Marcel Mroczek,
*Generic Points in a Characteristic Class for Amenable Group Actions Are Closed in the
Besicovitch Pseudometric*), together with zero amenable Kolmogorov–Sinai entropy for
periodic (finite-orbit) invariant measures:

1. **All measure-preserving systems**: `allMeasurePreservingSystems`, `isCharacteristicClass_univ`.
2. **Intersections and generated characteristic classes**: `IsCharacteristicClass.inter`,
   `isCharacteristicClass_sInter`, `generatedCharacteristicClass`,
   `isCharacteristicClass_generatedCharacteristicClass`, `mem_generatedCharacteristicClass_self`,
   `generatedCharacteristicClass_subset`.
3. **Zero amenable Kolmogorov–Sinai entropy**: `zeroAmenableKSEntropyClass`,
   `isCharacteristicClass_zeroAmenableKSEntropy`.
4. **Zero entropy for periodic / finite-orbit invariant measures**:
   `ExistsFiniteIndexStabilizerAE`, `amenableKSEntropy_eq_zero_of_finiteIndex_stabilizer`.

## Source correspondence

- `amenable.tex` (`arXiv:2510.26572v1`, Section 2.5 & Section 5):
  - All measure-preserving $G$-actions on standard Borel probability spaces:
    `allMeasurePreservingSystems`, `isCharacteristicClass_univ`.
  - Zero entropy actions: `zeroAmenableKSEntropyClass`,
    `isCharacteristicClass_zeroAmenableKSEntropy`.
  - Smallest characteristic class containing a given system: `generatedCharacteristicClass`,
    `isCharacteristicClass_generatedCharacteristicClass`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

universe u

/-! ### 1. Universal Class and Lattice Operations on Characteristic Classes -/

section UniversalAndLattice

variable (G : Type u) [Group G]

/-- The collection of all measure-preserving `G`-actions on standard Borel probability spaces. -/
def allMeasurePreservingSystems : Set (MeasurePreservingGSystem G) := Set.univ

theorem allMeasurePreservingSystems_def :
    allMeasurePreservingSystems G = Set.univ := rfl

/-- All measure-preserving `G`-actions form a characteristic class. -/
theorem isCharacteristicClass_univ :
    IsCharacteristicClass G (allMeasurePreservingSystems G) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩

/-- The intersection of two characteristic classes is a characteristic class. -/
theorem IsCharacteristicClass.inter {C₁ C₂ : Set (MeasurePreservingGSystem G)}
    (h₁ : IsCharacteristicClass G C₁) (h₂ : IsCharacteristicClass G C₂) :
    IsCharacteristicClass G (C₁ ∩ C₂) :=
  ⟨fun S T ⟨hS₁, hS₂⟩ hfac ↦ ⟨h₁.1 S T hS₁ hfac, h₂.1 S T hS₂ hfac⟩,
    fun S lam hS hprob hinv hmarg ↦
      ⟨h₁.2 S lam (fun i ↦ (hS i).1) hprob hinv hmarg,
        h₂.2 S lam (fun i ↦ (hS i).2) hprob hinv hmarg⟩⟩

/-- An arbitrary intersection of characteristic classes is a characteristic class. -/
theorem isCharacteristicClass_sInter {ℱ : Set (Set (MeasurePreservingGSystem G))}
    (hℱ : ∀ C ∈ ℱ, IsCharacteristicClass G C) :
    IsCharacteristicClass G (⋂₀ ℱ) :=
  ⟨fun S T hS hfac C hC ↦ (hℱ C hC).1 S T (hS C hC) hfac,
    fun S lam hS hprob hinv hmarg C hC ↦
      (hℱ C hC).2 S lam (fun i ↦ hS i C hC) hprob hinv hmarg⟩

/-- The smallest characteristic class containing a given measure-preserving system `S₀`. -/
def generatedCharacteristicClass (S₀ : MeasurePreservingGSystem G) :
    Set (MeasurePreservingGSystem G) :=
  ⋂₀ {C : Set (MeasurePreservingGSystem G) | IsCharacteristicClass G C ∧ S₀ ∈ C}

theorem generatedCharacteristicClass_def (S₀ : MeasurePreservingGSystem G) :
    generatedCharacteristicClass G S₀ =
      ⋂₀ {C : Set (MeasurePreservingGSystem G) | IsCharacteristicClass G C ∧ S₀ ∈ C} := rfl

/-- `generatedCharacteristicClass G S₀` is a characteristic class. -/
theorem isCharacteristicClass_generatedCharacteristicClass (S₀ : MeasurePreservingGSystem G) :
    IsCharacteristicClass G (generatedCharacteristicClass G S₀) :=
  isCharacteristicClass_sInter G fun _ hC ↦ hC.1

/-- `S₀` belongs to `generatedCharacteristicClass G S₀`. -/
theorem mem_generatedCharacteristicClass_self (S₀ : MeasurePreservingGSystem G) :
    S₀ ∈ generatedCharacteristicClass G S₀ :=
  fun _ hC ↦ hC.2

/-- `generatedCharacteristicClass G S₀` is minimal among characteristic classes containing `S₀`. -/
theorem generatedCharacteristicClass_subset {C : Set (MeasurePreservingGSystem G)}
    (hC : IsCharacteristicClass G C) {S₀ : MeasurePreservingGSystem G} (hS₀ : S₀ ∈ C) :
    generatedCharacteristicClass G S₀ ⊆ C :=
  fun _ hS ↦ hS C ⟨hC, hS₀⟩

end UniversalAndLattice

/-! ### 2. Zero Amenable Kolmogorov–Sinai Entropy Characteristic Class -/

section ZeroEntropyClass

section ShearerEntropy

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]

private noncomputable def listRefinement (P : Finpartition (Set.univ : Set X)) :
    List G → Finpartition (Set.univ : Set X)
  | [] => ⊤
  | g :: gs => P.preimage (g • ·) ⊓ listRefinement P gs

omit [MeasurableSpace X] in
private lemma listRefinement_eq_groupRefinement [DecidableEq G]
    (P : Finpartition (Set.univ : Set X)) :
    ∀ l : List G, listRefinement P l = P.groupRefinement l.toFinset
  | [] => by simp [listRefinement]
  | g :: gs => by
      simp only [listRefinement, List.toFinset_cons, Finpartition.groupRefinement_insert,
        listRefinement_eq_groupRefinement P gs]

private lemma listRefinement_measurable (P : Finpartition (Set.univ : Set X))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) [MeasurableConstSMul G X] (l : List G) :
    ∀ A ∈ (listRefinement P l).parts, MeasurableSet A := by
  classical
  rw [listRefinement_eq_groupRefinement]
  exact fun _ ↦ P.measurableSet_of_mem_groupRefinement hP l.toFinset

omit [MeasurableSpace X] in
private lemma listRefinement_anti_sublist (P : Finpartition (Set.univ : Set X))
    {l₁ l₂ : List G} (hsub : l₁.Sublist l₂) :
    listRefinement P l₂ ≤ listRefinement P l₁ := by
  induction hsub with
  | slnil => exact le_rfl
  | cons _ _ ih => exact inf_le_of_right_le ih
  | cons_cons _ _ ih => exact inf_le_inf_left _ ih

private noncomputable def condInList [DecidableEq G] (μ : Measure X)
    (P : Finpartition (Set.univ : Set X)) : List G → G → ℝ
  | [], _ => 0
  | a :: gs, g =>
      if g = a then condPartitionEntropy μ (P.preimage (a • ·)) (listRefinement P gs)
      else condInList μ P gs g

private lemma condInList_nonneg [DecidableEq G] (μ : Measure X) [IsProbabilityMeasure μ]
    [MeasurableConstSMul G X] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) : ∀ (l : List G) (g : G), 0 ≤ condInList μ P l g
  | [], _ => le_rfl
  | a :: gs, g => by
      dsimp only [condInList]
      split_ifs
      · have hPa : ∀ A ∈ (P.preimage (a • ·)).parts, MeasurableSet A :=
          fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_const_smul a)
        exact condPartitionEntropy_nonneg hPa (listRefinement_measurable P hP gs)
      · exact condInList_nonneg μ hP gs g

private lemma condInList_le_partitionEntropy [DecidableEq G] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∀ (l : List G) (g : G), condInList μ P l g ≤ partitionEntropy μ P
  | [], _ => partitionEntropy_nonneg _
  | a :: gs, g => by
      dsimp only [condInList]
      split_ifs with hga
      · have hPa : ∀ A ∈ (P.preimage (a • ·)).parts, MeasurableSet A :=
          fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_const_smul a)
        exact (condPartitionEntropy_le_partitionEntropy hPa
          (listRefinement_measurable P hP gs)).trans_eq
          ((measurePreserving_smul a μ).partitionEntropy_preimage hP)
      · exact condInList_le_partitionEntropy hP gs g

private lemma partitionEntropy_listRefinement_eq_sum [DecidableEq G] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasurableConstSMul G X] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∀ {l : List G}, l.Nodup →
      partitionEntropy μ (listRefinement P l) = ∑ g ∈ l.toFinset, condInList μ P l g
  | [], _ => by simp [listRefinement]
  | a :: gs, hnodup => by
      rw [List.nodup_cons] at hnodup
      have ha_not : a ∉ gs.toFinset := by simpa using hnodup.1
      rw [listRefinement,
        partitionEntropy_inf_eq_add_condPartitionEntropy μ
          (P.preimage (a • ·)) (listRefinement P gs),
        partitionEntropy_listRefinement_eq_sum hP hnodup.2,
        List.toFinset_cons, Finset.sum_insert ha_not, condInList,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hga : g ≠ a := fun h ↦ ha_not (h ▸ hg)
      simp [condInList, hga]

private lemma partitionEntropy_listRefinement_sublist_le [DecidableEq G] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasurableConstSMul G X] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {l₁ l₂ : List G}
    (hsub : l₁.Sublist l₂) (hnodup : l₂.Nodup) :
    ∑ g ∈ l₁.toFinset, condInList μ P l₂ g ≤ partitionEntropy μ (listRefinement P l₁) := by
  induction hsub with
  | slnil => simp [listRefinement]
  | cons a h ih =>
      rw [List.nodup_cons] at hnodup
      refine (Finset.sum_congr rfl fun g hg ↦ ?_).trans_le (ih hnodup.2)
      have hg_l₁ : g ∈ _ := List.mem_toFinset.mp hg
      have hga : g ≠ a := fun h_eq ↦ hnodup.1 (h_eq ▸ h.subset hg_l₁)
      simp [condInList, hga]
  | cons_cons a h ih =>
      rw [List.nodup_cons] at hnodup
      have hPa : ∀ A ∈ (P.preimage (a • ·)).parts, MeasurableSet A :=
        fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_const_smul a)
      have ha_not : a ∉ _ := fun hmem ↦ hnodup.1 (h.subset (List.mem_toFinset.mp hmem))
      rw [listRefinement,
        partitionEntropy_inf_eq_add_condPartitionEntropy μ
          (P.preimage (a • ·)) (listRefinement P _),
        List.toFinset_cons, Finset.sum_insert ha_not]
      dsimp only [condInList]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_comm]
      refine add_le_add ?_ ?_
      · refine (Finset.sum_congr rfl fun g hg ↦ ?_).trans_le (ih hnodup.2)
        have hga : g ≠ a := fun h_eq ↦ ha_not (h_eq ▸ hg)
        simp [hga]
      · exact condPartitionEntropy_mono_right (μ := μ) hPa
          (listRefinement_measurable P hP _) (listRefinement_anti_sublist P h)

omit [MeasurableSpace X] in
private lemma groupRefinement_anti (P : Finpartition (Set.univ : Set X))
    {F₁ F₂ : Finset G} (hF : F₁ ⊆ F₂) :
    P.groupRefinement F₂ ≤ P.groupRefinement F₁ :=
  Finset.le_inf fun _ hg ↦ Finset.inf_le (hF hg)

omit [MeasurableSpace X] in
private lemma groupRefinement_image_mul_right [DecidableEq G]
    (P : Finpartition (Set.univ : Set X)) {K : Finset G} (hK : K.Nonempty) (g : G) :
    P.groupRefinement (K.image (· * g)) = (P.groupRefinement K).preimage (g • ·) := by
  induction K using Finset.induction_on with
  | empty => exact absurd hK Finset.not_nonempty_empty
  | insert a s ha ih =>
      rw [Finset.image_insert, Finpartition.groupRefinement_insert,
        Finpartition.groupRefinement_insert, Finpartition.preimage_inf,
        ← Finpartition.preimage_comp]
      have hcomp : ((a • ·) ∘ (g • ·) : X → X) = ((a * g) • ·) :=
        funext fun x ↦ (mul_smul a g x).symm
      rw [hcomp]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      · rw [ih hs]

private lemma shearer_groupRefinement_bound [DecidableEq G] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {K F : Finset G} (hK : K.Nonempty) (hF : F.Nonempty) :
    partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ) ≤
      partitionEntropy μ (P.groupRefinement K) / (K.card : ℝ) +
        (((F.filter fun f ↦ ¬∀ k ∈ K, k⁻¹ * f ∈ F).card : ℝ) / (F.card : ℝ)) *
          partitionEntropy μ P := by
  let lF : List G := F.toList
  have hlF_nodup : lF.Nodup := Finset.nodup_toList F
  have hlF_fin : lF.toFinset = F := Finset.toList_toFinset F
  let intK : Finset G := F.filter fun f ↦ ∀ k ∈ K, k⁻¹ * f ∈ F
  let bdry : Finset G := F.filter fun f ↦ ¬∀ k ∈ K, k⁻¹ * f ∈ F
  have hsub_term : ∀ g ∈ F,
      ∑ f ∈ F ∩ K.image (· * g), condInList μ P lF f ≤
        partitionEntropy μ (P.groupRefinement K) := by
    intro g _
    let lg : List G := lF.filter (fun f ↦ f ∈ K.image (· * g))
    have hlg_sub : lg.Sublist lF := List.filter_sublist
    have hlg_fin : lg.toFinset = F ∩ K.image (· * g) := by
      ext f
      simp [lg, hlF_fin]
    have hpart_le : P.groupRefinement (K.image (· * g)) ≤ listRefinement P lg := by
      rw [listRefinement_eq_groupRefinement, hlg_fin]
      exact groupRefinement_anti P Finset.inter_subset_right
    have hent_le : partitionEntropy μ (listRefinement P lg) ≤
        partitionEntropy μ (P.groupRefinement K) := by
      calc partitionEntropy μ (listRefinement P lg)
          ≤ partitionEntropy μ (P.groupRefinement (K.image (· * g))) :=
            partitionEntropy_anti
              (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP (K.image (· * g))) hpart_le
        _ = partitionEntropy μ ((P.groupRefinement K).preimage (g • ·)) := by
            rw [groupRefinement_image_mul_right P hK g]
        _ = partitionEntropy μ (P.groupRefinement K) :=
            (measurePreserving_smul g μ).partitionEntropy_preimage
              (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP K)
    rw [← hlg_fin]
    exact (partitionEntropy_listRefinement_sublist_le hP hlg_sub hlF_nodup).trans hent_le
  have hsum_all :
      ∑ g ∈ F, ∑ f ∈ F ∩ K.image (· * g), condInList μ P lF f ≤
        (F.card : ℝ) * partitionEntropy μ (P.groupRefinement K) := by
    calc ∑ g ∈ F, ∑ f ∈ F ∩ K.image (· * g), condInList μ P lF f
        ≤ ∑ _g ∈ F, partitionEntropy μ (P.groupRefinement K) :=
          Finset.sum_le_sum hsub_term
      _ = (F.card : ℝ) * partitionEntropy μ (P.groupRefinement K) := by
          simp [nsmul_eq_mul]
  have hswap :
      ∑ g ∈ F, ∑ f ∈ F ∩ K.image (· * g), condInList μ P lF f =
        ∑ f ∈ F, (((F.filter fun g ↦ f ∈ K.image (· * g)).card : ℝ) * condInList μ P lF f) := by
    have h1 : ∀ g ∈ F,
        ∑ f ∈ F ∩ K.image (· * g), condInList μ P lF f =
          ∑ f ∈ F, (if f ∈ K.image (· * g) then condInList μ P lF f else 0) := fun g _ ↦ by
      rw [← Finset.sum_filter]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hint_card : ∀ f ∈ intK,
      K.card ≤ (F.filter fun g ↦ f ∈ K.image (· * g)).card := by
    intro f hf
    obtain ⟨_, hf_all⟩ := Finset.mem_filter.mp hf
    have hsub_K : K.image (fun k ↦ k⁻¹ * f) ⊆ F.filter (fun g ↦ f ∈ K.image (· * g)) := by
      intro g hg
      obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_filter.mpr
        ⟨hf_all k hkK, Finset.mem_image.mpr ⟨k, hkK, mul_inv_cancel_left k f⟩⟩
    have hinj : Set.InjOn (fun k : G ↦ k⁻¹ * f) (K : Set G) := fun k₁ _ k₂ _ heq ↦
      inv_injective (mul_right_cancel heq)
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub_K
  have hint_sum_le :
      (K.card : ℝ) * ∑ f ∈ intK, condInList μ P lF f ≤
        (F.card : ℝ) * partitionEntropy μ (P.groupRefinement K) := by
    calc (K.card : ℝ) * ∑ f ∈ intK, condInList μ P lF f
        = ∑ f ∈ intK, (K.card : ℝ) * condInList μ P lF f := Finset.mul_sum _ _ _
      _ ≤ ∑ f ∈ intK,
            (((F.filter fun g ↦ f ∈ K.image (· * g)).card : ℝ) * condInList μ P lF f) := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hint_card f hf))
            (condInList_nonneg μ hP lF f)
      _ ≤ ∑ f ∈ F,
            (((F.filter fun g ↦ f ∈ K.image (· * g)).card : ℝ) * condInList μ P lF f) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun f _ _ ↦ ?_
          exact mul_nonneg (Nat.cast_nonneg _) (condInList_nonneg μ hP lF f)
      _ ≤ (F.card : ℝ) * partitionEntropy μ (P.groupRefinement K) := by
          rw [← hswap]
          exact hsum_all
  have hbdry_sum_le :
      ∑ f ∈ bdry, condInList μ P lF f ≤ (bdry.card : ℝ) * partitionEntropy μ P := by
    calc ∑ f ∈ bdry, condInList μ P lF f
        ≤ ∑ _f ∈ bdry, partitionEntropy μ P :=
          Finset.sum_le_sum fun f _ ↦ condInList_le_partitionEntropy hP lF f
      _ = (bdry.card : ℝ) * partitionEntropy μ P := by simp [nsmul_eq_mul]
  have hsplit : ∑ f ∈ F, condInList μ P lF f =
      (∑ f ∈ intK, condInList μ P lF f) + ∑ f ∈ bdry, condInList μ P lF f :=
    (Finset.sum_filter_add_sum_filter_not F (fun f ↦ ∀ k ∈ K, k⁻¹ * f ∈ F) _).symm
  have hK_pos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hK)
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have htot :
      (K.card : ℝ) * partitionEntropy μ (P.groupRefinement F) ≤
        (F.card : ℝ) * partitionEntropy μ (P.groupRefinement K) +
          (K.card : ℝ) * ((bdry.card : ℝ) * partitionEntropy μ P) := by
    rw [← hlF_fin, ← listRefinement_eq_groupRefinement,
      partitionEntropy_listRefinement_eq_sum hP hlF_nodup, hlF_fin, hsplit, mul_add]
    exact add_le_add hint_sum_le (mul_le_mul_of_nonneg_left hbdry_sum_le hK_pos.le)
  have hdiv := div_le_div_of_nonneg_right htot (mul_pos hK_pos hF_pos).le
  calc partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ)
      = ((K.card : ℝ) * partitionEntropy μ (P.groupRefinement F)) /
          ((K.card : ℝ) * (F.card : ℝ)) := by
        rw [mul_div_mul_left _ _ hK_pos.ne']
    _ ≤ ((F.card : ℝ) * partitionEntropy μ (P.groupRefinement K) +
          (K.card : ℝ) * ((bdry.card : ℝ) * partitionEntropy μ P)) /
          ((K.card : ℝ) * (F.card : ℝ)) := hdiv
    _ = partitionEntropy μ (P.groupRefinement K) / (K.card : ℝ) +
          ((bdry.card : ℝ) / (F.card : ℝ)) * partitionEntropy μ P := by
        rw [add_div]
        congr 1
        · rw [mul_comm (K.card : ℝ) (F.card : ℝ), mul_div_mul_left _ _ hF_pos.ne']
        · rw [mul_div_mul_left _ _ hK_pos.ne', mul_div_right_comm]

omit [MeasurableSpace X] [MulAction G X] in
private lemma tendsto_bdry_div_of_isLeftFolnerSeq [DecidableEq G] {F : ℕ → Finset G}
    (hF : IsLeftFolnerSeq F) (K : Finset G) :
    Tendsto (fun n : ℕ ↦
      (((F n).filter fun f ↦ ¬∀ k ∈ K, k⁻¹ * f ∈ F n).card : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n : ℕ ↦ ∑ k ∈ K, (((F n).image (k * ·) ∆ (F n)).card : ℝ) / ((F n).card : ℝ))
    (fun n ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    norm_cast
    have hsub : ((F n).filter fun f ↦ ¬∀ k ∈ K, k⁻¹ * f ∈ F n) ⊆
        K.biUnion fun k ↦ (F n).image (k * ·) ∆ (F n) := by
      intro f hf
      obtain ⟨hfF, hnot⟩ := Finset.mem_filter.mp hf
      push Not at hnot
      obtain ⟨k, hkK, hk_not⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨k, hkK, Finset.mem_symmDiff.mpr (Or.inr ⟨hfF, ?_⟩)⟩
      intro hmem_im
      obtain ⟨g, hgF, hkg⟩ := Finset.mem_image.mp hmem_im
      have hg_eq : g = k⁻¹ * f := by rw [← hkg, inv_mul_cancel_left]
      exact hk_not (hg_eq ▸ hgF)
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  · induction K using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        have hk_lim : Tendsto
            (fun n : ℕ ↦ (((F n).image (k * ·) ∆ (F n)).card : ℝ) / ((F n).card : ℝ))
            atTop (𝓝 0) := by
          simpa [Finset.smul_finset_def] using hF.2 k
        simpa using hk_lim.add ih

private lemma tendsto_partitionEntropy_div_of_isLeftFolnerSeq [DecidableEq G] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ partitionEntropy μ (P.groupRefinement (F n)) / ((F n).card : ℝ))
      atTop (𝓝 (amenablePartitionEntropy G μ P)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
      ha.trans_le (amenablePartitionEntropy_le_div P (hF.1 n)), fun b hb ↦ ?_⟩
  let ε : ℝ := (b - amenablePartitionEntropy G μ P) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hb)
  have hlt : amenablePartitionEntropy G μ P < amenablePartitionEntropy G μ P + ε := by linarith
  have hbdd : BddBelow
      ((fun F : Finset G ↦ partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ)) ''
        {F : Finset G | F.Nonempty}) := by
    refine ⟨0, fun x hx ↦ ?_⟩
    obtain ⟨E, _, rfl⟩ := hx
    exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨_, ⟨K, hK, hK_eq⟩, hK_lt⟩ :=
    (csInf_lt_iff hbdd ⟨_, ⟨{1}, Finset.singleton_nonempty 1, rfl⟩⟩).mp hlt
  rw [← hK_eq] at hK_lt
  have hbdry := tendsto_bdry_div_of_isLeftFolnerSeq hF K
  have hev_bdry : ∀ᶠ n in atTop,
      (((F n).filter fun f ↦ ¬∀ k ∈ K, k⁻¹ * f ∈ F n).card : ℝ) / ((F n).card : ℝ) *
        partitionEntropy μ P < ε := by
    have hlim_mul := hbdry.mul_const (partitionEntropy μ P)
    rw [zero_mul] at hlim_mul
    exact (tendsto_order.mp hlim_mul).2 ε hε
  filter_upwards [hev_bdry] with n hn
  have hsh := shearer_groupRefinement_bound (μ := μ) hP hK (hF.1 n)
  dsimp only [ε] at hK_lt hn
  linarith

omit [MeasurableSpace X] in
private lemma groupRefinement_inf
    (P Q : Finpartition (Set.univ : Set X)) (F : Finset G) :
    (P ⊓ Q).groupRefinement F = P.groupRefinement F ⊓ Q.groupRefinement F := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finpartition.groupRefinement_insert, Finpartition.groupRefinement_insert,
        Finpartition.groupRefinement_insert, Finpartition.preimage_inf, ih]
      ac_rfl

private lemma amenablePartitionEntropy_inf_le_add_of_folner [DecidableEq G] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    amenablePartitionEntropy G μ (P ⊓ Q) ≤
      amenablePartitionEntropy G μ P + amenablePartitionEntropy G μ Q := by
  have hPQ : ∀ C ∈ (P ⊓ Q).parts, MeasurableSet C :=
    fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hQ
  refine le_of_tendsto_of_tendsto
    (tendsto_partitionEntropy_div_of_isLeftFolnerSeq hF hPQ)
    ((tendsto_partitionEntropy_div_of_isLeftFolnerSeq hF hP).add
      (tendsto_partitionEntropy_div_of_isLeftFolnerSeq hF hQ))
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have hPF : ∀ A ∈ (P.groupRefinement (F n)).parts, MeasurableSet A :=
    fun _ ↦ P.measurableSet_of_mem_groupRefinement hP (F n)
  have hQF : ∀ B ∈ (Q.groupRefinement (F n)).parts, MeasurableSet B :=
    fun _ ↦ Q.measurableSet_of_mem_groupRefinement hQ (F n)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [groupRefinement_inf]
  exact partitionEntropy_inf_le_add hPF hQF

private lemma univ_ne_bot_of_prob {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] : (Set.univ : Set Y) ≠ ⊥ := fun h ↦
  one_ne_zero ((measure_univ (μ := ν)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))

private lemma measureReal_le_one_of_prob' {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (A : Set Y) : ν.real A ≤ 1 :=
  (measureReal_mono (μ := ν) (Set.subset_univ A)).trans_eq (by simp [Measure.real])

private lemma sum_erase_empty_image' {α Y M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set Y) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set Y → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

private lemma sum_parts_inf' {Y M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set Y)) (g : Set Y → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty, sum_erase_empty_image' (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) g hg, ← sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
      fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

private lemma sum_measureReal_inter_parts' {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {P : Finpartition (Set.univ : Set Y)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set Y} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, ν.real (A ∩ B) = ν.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B := Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦
    Set.inter_subset_right) fun x hxB ↦
    let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := ν) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private noncomputable def condPartTerm' {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (A : Set Y) (Q : Finpartition (Set.univ : Set Y)) : ℝ :=
  ∑ B ∈ Q.parts, ν.real B * Real.negMulLog (ν.real (A ∩ B) / ν.real B)

private lemma condPartitionEntropy_eq_sum_condPartTerm' {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {P Q : Finpartition (Set.univ : Set Y)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy ν P Q = ∑ A ∈ P.parts, condPartTerm' ν A Q := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf' P Q _ (by simp), sum_comm]
  have hterm (B : Set Y) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ B)) =
      Real.negMulLog (ν.real B) +
        ∑ A ∈ P.parts, ν.real B * Real.negMulLog (ν.real (A ∩ B) / ν.real B) := by
    by_cases hB0 : ν.real B = 0
    · have hAB0 (A : Set Y) : ν.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := ν) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0, Real.negMulLog_zero,
        zero_add, sum_eq_zero fun _ _ ↦ by simp]
    · have hexp (A : Set Y) (_ : A ∈ P.parts) : Real.negMulLog (ν.real (A ∩ B)) =
          (ν.real (A ∩ B) / ν.real B) * Real.negMulLog (ν.real B) +
            ν.real B * Real.negMulLog (ν.real (A ∩ B) / ν.real B) := by
        conv_lhs => rw [show ν.real (A ∩ B) = ν.real B * (ν.real (A ∩ B) / ν.real B) from
          (mul_div_cancel₀ _ hB0).symm]; exact Real.negMulLog_mul _ _
      rw [sum_congr rfl hexp, sum_add_distrib, ← sum_mul, ← sum_div,
        sum_measureReal_inter_parts' hP (hQ B hB), div_self hB0, one_mul]
  rw [sum_congr rfl hterm, sum_add_distrib, add_sub_cancel_left, sum_comm]; rfl

private lemma condPartTerm'_mono {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {Q R : Finpartition (Set.univ : Set Y)}
    {A : Set Y} (hA : MeasurableSet A)
    (hR : ∀ C ∈ R.parts, MeasurableSet C) (hRQ : R ≤ Q) :
    condPartTerm' ν A R ≤ condPartTerm' ν A Q := by
  classical
  have hbi : R.parts = Q.parts.biUnion fun B ↦ R.parts.filter (· ⊆ B) :=
    Finset.Subset.antisymm (fun C hC ↦ let ⟨B, hB, hCB⟩ := hRQ hC
      mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hC, hCB⟩⟩) (biUnion_subset.mpr fun _ _ ↦
        filter_subset _ _)
  have hdisj : (Q.parts : Set (Set Y)).PairwiseDisjoint fun B ↦ R.parts.filter (· ⊆ B) :=
    fun B₁ h₁ B₂ h₂ hne ↦ disjoint_left.mpr fun C hC₁ hC₂ ↦ R.ne_bot
      (mem_filter.mp hC₁).1 (Set.bot_eq_empty ▸ disjoint_self.mp ((Q.disjoint h₁ h₂ hne).mono
        (mem_filter.mp hC₁).2 (mem_filter.mp hC₂).2))
  dsimp only [condPartTerm']
  nth_rw 1 [hbi]; rw [sum_biUnion hdisj]; refine sum_le_sum fun B hB ↦ ?_
  let S := R.parts.filter (· ⊆ B); have hBM := Finpartition.measurableSet_of_mem_of_le hR hRQ hB
  have hsumD (D : Set Y) (hD : MeasurableSet D) : ∑ C ∈ S, ν.real (D ∩ C) = ν.real (D ∩ B) := by
    have hrest : ∑ C ∈ R.parts.filter (fun C ↦ ¬C ⊆ B), ν.real (C ∩ (D ∩ B)) = 0 :=
      sum_eq_zero fun C hC ↦ by
        rcases Finpartition.inter_part_eq_self_or_eq_empty_of_le hRQ (mem_filter.mp hC).1 hB with
          hCB | hCB
        · exact absurd (Set.inter_eq_left.mp hCB) (mem_filter.mp hC).2
        · rw [show C ∩ (D ∩ B) = D ∩ (C ∩ B) by ac_rfl, hCB, Set.inter_empty, measureReal_empty]
    have hfull : ∑ C ∈ R.parts, ν.real (C ∩ (D ∩ B)) = ν.real (D ∩ B) :=
      sum_measureReal_inter_parts' hR (hD.inter hBM)
    rw [← hfull, ← sum_filter_add_sum_filter_not R.parts (· ⊆ B), hrest, add_zero]
    refine sum_congr rfl fun C hC ↦ ?_
    have hsub_C : C ⊆ B := (mem_filter.mp hC).2
    have hset : D ∩ C = C ∩ (D ∩ B) := by
      ext y
      simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨hyD, hyC⟩ ↦ ⟨hyC, hyD, hsub_C hyC⟩, fun ⟨hyC, hyD, _⟩ ↦ ⟨hyD, hyC⟩⟩
    rw [hset]
  by_cases hB0 : ν.real B = 0
  · rw [Finset.sum_eq_zero fun C hC ↦ ?_, hB0, zero_mul]
    have hC0 : ν.real C = 0 := le_antisymm
      ((measureReal_mono (μ := ν) (Finset.mem_filter.mp hC).2).trans_eq hB0) measureReal_nonneg
    simp [hC0]
  · have h1 := hsumD Set.univ .univ
    simp only [Set.univ_inter] at h1
    have hsum1 : ∑ C ∈ S, ν.real C / ν.real B = 1 := by
      rw [← sum_div, h1, div_self hB0]
    have hconv := Real.concaveOn_negMulLog.le_map_sum
      (t := S) (w := fun C ↦ ν.real C / ν.real B) (p := fun C ↦ ν.real (A ∩ C) / ν.real C)
      (fun C _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hsum1
      (fun C _ ↦ show ν.real (A ∩ C) / ν.real C ∈ Set.Ici (0 : ℝ) from
        div_nonneg measureReal_nonneg measureReal_nonneg)
    have hmul : ∑ C ∈ S, (ν.real C / ν.real B) * (ν.real (A ∩ C) / ν.real C) =
        ν.real (A ∩ B) / ν.real B := by
      have hterm (C : Set Y) (_ : C ∈ S) :
          (ν.real C / ν.real B) * (ν.real (A ∩ C) / ν.real C) = ν.real (A ∩ C) / ν.real B := by
        by_cases hC0 : ν.real C = 0
        · have hAC0 : ν.real (A ∩ C) = 0 := le_antisymm
            ((measureReal_mono (μ := ν) Set.inter_subset_right).trans_eq hC0) measureReal_nonneg
          simp [hC0, hAC0]
        · field_simp [hB0, hC0]
      rw [sum_congr rfl hterm, ← sum_div, hsumD A hA]
    simp only [smul_eq_mul] at hconv
    rw [hmul] at hconv
    have hsc := mul_le_mul_of_nonneg_left hconv (measureReal_nonneg (μ := ν) (s := B))
    rw [mul_sum] at hsc
    refine (sum_congr rfl fun C _ ↦ ?_).trans_le hsc
    field_simp [hB0]

private lemma le_bipartition_of_measurableSet_generateFrom' {Y : Type*}
    {P : Finpartition (Set.univ : Set Y)} {A : Set Y}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set Y))] A) :
    P ≤ Finpartition.bipartition A := by
  classical
  rw [← P.comap_indexedPartition_index_top] at hA
  obtain ⟨S, -, rfl⟩ := hA
  intro C hC
  have hidx (x : Y) (hx : x ∈ C) : P.indexedPartition.index x = ⟨C, hC⟩ :=
    P.indexedPartition.mem_iff_index_eq.mp hx
  by_cases hmem : (⟨C, hC⟩ : P.parts) ∈ S
  · have hsub : C ⊆ P.indexedPartition.index ⁻¹' S := fun x hx ↦ by simpa [hidx x hx] using hmem
    exact ⟨_, Finpartition.mem_bipartition_of_ne_bot (ne_bot_of_le_ne_bot (P.ne_bot hC) hsub), hsub⟩
  · have hsub : C ⊆ (P.indexedPartition.index ⁻¹' S)ᶜ := fun x hx ↦ by simpa [hidx x hx] using hmem
    exact ⟨_, Finpartition.parts_bipartition (P.indexedPartition.index ⁻¹' S) ▸ mem_erase.mpr
      ⟨ne_bot_of_le_ne_bot (P.ne_bot hC) hsub, mem_insert_of_mem (mem_singleton_self _)⟩, hsub⟩

private lemma condPartTerm'_bipartition_le_of_prob {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {B A : Set Y} (hB : MeasurableSet B) :
    condPartTerm' ν B (Finpartition.bipartition A) ≤
      ν.real (B ∆ A) + Real.negMulLog (ν.real (B \ A)) := by
  classical
  let f (E : Set Y) : ℝ := ν.real E * Real.negMulLog (ν.real (B ∩ E) / ν.real E)
  have hf_nn (E : Set Y) : 0 ≤ f E := mul_nonneg measureReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono (μ := ν) Set.inter_subset_right) measureReal_nonneg))
  have hsum_le : condPartTerm' ν B (Finpartition.bipartition A) ≤ f A + f Aᶜ := by
    dsimp only [condPartTerm']
    refine (sum_le_sum_of_subset_of_nonneg
      (Finpartition.parts_bipartition A ▸ erase_subset _ _) fun E _ _ ↦ hf_nn E).trans ?_
    by_cases hAA : A = Aᶜ <;> [simp [← hAA, hf_nn A]; rw [sum_pair hAA]]
  have hfA : f A ≤ ν.real (B ∆ A) := by
    by_cases hA0 : ν.real A = 0; · simp [f, hA0]
    have hq_nn : 0 ≤ ν.real (B ∩ A) / ν.real A := div_nonneg measureReal_nonneg measureReal_nonneg
    have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hq_nn)
      (measureReal_nonneg (μ := ν) (s := A))
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hA0, show ν.real A - ν.real (B ∩ A) = ν.real (A \ B) by
      rw [← measureReal_inter_add_sdiff (μ := ν) hB (s := A), Set.inter_comm, add_sub_cancel_left]]
      at h1
    exact h1.trans (measureReal_mono (μ := ν) (fun _ hx ↦ Or.inr hx : A \ B ⊆ B ∆ A))
  have hfAc : f Aᶜ ≤ Real.negMulLog (ν.real (B \ A)) := by
    by_cases hAc0 : ν.real Aᶜ = 0
    · have hBA0 : ν.real (B \ A) = 0 := le_antisymm
        ((measureReal_mono (μ := ν) (s₁ := B \ A) (s₂ := Aᶜ) fun _ hx ↦ hx.2).trans_eq hAc0)
        measureReal_nonneg
      simp [f, hAc0, hBA0]
    · have hexp : Real.negMulLog (ν.real (B \ A)) =
          (ν.real (B \ A) / ν.real Aᶜ) * Real.negMulLog (ν.real Aᶜ) + f Aᶜ := by
        dsimp only [f]
        rw [show B ∩ Aᶜ = B \ A from rfl]
        conv_lhs =>
          rw [show ν.real (B \ A) = ν.real Aᶜ * (ν.real (B \ A) / ν.real Aᶜ) from
            (mul_div_cancel₀ _ hAc0).symm]
        exact Real.negMulLog_mul _ _
      linarith [mul_nonneg (div_nonneg (measureReal_nonneg (μ := ν) (s := B \ A))
        (measureReal_nonneg (μ := ν) (s := Aᶜ))) (Real.negMulLog_nonneg measureReal_nonneg
          (measureReal_le_one_of_prob' (ν := ν) Aᶜ))]
  linarith

private lemma condPartitionEntropy_lt_of_approx {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {R Q : Finpartition (Set.univ : Set Y)}
    (hR : ∀ B ∈ R.parts, MeasurableSet B) (hQ : ∀ A ∈ Q.parts, MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε)
    (happrox : ∀ B ∈ R.parts, ∃ A : Set Y,
      MeasurableSet[MeasurableSpace.generateFrom (Q.parts : Set (Set Y))] A ∧
        ν.real (B ∆ A) < min ((ε / (R.parts.card : ℝ)) / 2)
          (Classical.choose (Metric.continuousAt_iff.mp
            (Real.continuous_negMulLog.continuousAt (x := 0))
            ((ε / (R.parts.card : ℝ)) / 2)
            (half_pos (div_pos hε (Nat.cast_pos.mpr
              (R.parts_nonempty (univ_ne_bot_of_prob ν)).card_pos)))))) :
    condPartitionEntropy ν R Q < ε := by
  classical
  have huniv_ne := univ_ne_bot_of_prob ν
  have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let ε' : ℝ := ε / (R.parts.card : ℝ)
  have hε' : 0 < ε' := div_pos hε hcard_pos
  let δ₁ := Classical.choose (Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε'))
  have hδ₁ : 0 < δ₁ := (Classical.choose_spec (Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε'))).1
  have hη := (Classical.choose_spec (Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε'))).2
  have hlt_each : ∀ B ∈ R.parts, condPartTerm' ν B Q < ε' := by
    intro B hB
    obtain ⟨A, hA_meas, hA_lt⟩ := happrox B hB
    have href : Q ≤ Finpartition.bipartition A :=
      le_bipartition_of_measurableSet_generateFrom' hA_meas
    have hterm_le := (condPartTerm'_mono (ν := ν) (hR B hB) hQ href).trans
      (condPartTerm'_bipartition_le_of_prob (hR B hB))
    have hd := hη (x := ν.real (B \ A)) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact ((measureReal_mono (μ := ν) (s₁ := B \ A) (s₂ := B ∆ A)
        fun _ hx ↦ Or.inl hx).trans_lt hA_lt).trans_le (min_le_right _ _))
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
    linarith [(le_abs_self _).trans_lt hd, hA_lt.trans_le (min_le_left (ε' / 2) δ₁)]
  rw [condPartitionEntropy_eq_sum_condPartTerm' hR hQ]
  refine (Finset.sum_lt_sum_of_nonempty (R.parts_nonempty huniv_ne) hlt_each).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']

private noncomputable def cylPartition {Y : ℕ → Type*} (m : ℕ)
    (Qi : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i))) :
    Finpartition (Set.univ : Set (∀ i : ℕ, Y i)) :=
  (Finset.range m).inf fun i ↦ (Qi i).preimage (Function.eval i)

private lemma cylPartition_measurable {Y : ℕ → Type*} [∀ i : ℕ, MeasurableSpace (Y i)]
    (m : ℕ) (Qi : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i)))
    (hQi : ∀ i : ℕ, ∀ E ∈ (Qi i).parts, MeasurableSet E) :
    ∀ A ∈ (cylPartition m Qi).parts, MeasurableSet A := by
  dsimp only [cylPartition]
  induction m with
  | zero =>
      simp only [Finset.range_zero, Finset.inf_empty]
      intro A hA
      exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)).symm ▸ .univ
  | succ m ih =>
      rw [Finset.range_add_one, Finset.inf_insert]
      refine fun _ ↦ Finpartition.measurableSet_of_mem_inf
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hQi m) (measurable_pi_apply m)) ih

private lemma cylPartition_anti {Y : ℕ → Type*} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {Qi₁ Qi₂ : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i))} (hQi : ∀ i : ℕ, Qi₂ i ≤ Qi₁ i) :
    cylPartition m₂ Qi₂ ≤ cylPartition m₁ Qi₁ := by
  dsimp only [cylPartition]
  refine Finset.le_inf fun i hi ↦ ?_
  have hi₂ : i ∈ Finset.range m₂ := Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hm)
  exact (Finset.inf_le hi₂).trans (Finpartition.preimage_mono (hQi i) (Function.eval i))

private lemma generateFrom_parts_le_of_le {Z : Type*}
    {P Q : Finpartition (Set.univ : Set Z)} (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set Z)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set Z)) := by
  classical
  refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
  have hA_eq : A = ⋃ C ∈ Q.parts.filter (· ⊆ A), C := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
    refine ⟨fun hxA ↦ ?_, fun ⟨C, ⟨_, hCA⟩, hxC⟩ ↦ hCA hxC⟩
    have hx_univ : x ∈ ⋃ C ∈ (Q.parts : Set (Set Z)), C := by
      have h := Q.sup_parts
      rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion] at h
      exact h.symm ▸ Set.mem_univ x
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx_univ
    obtain ⟨A', hA', hCA'⟩ := hQP hC
    have hAA' : A = A' :=
      P.disjoint.elim (Finset.mem_coe.mp hA) hA' (Set.not_disjoint_iff.mpr ⟨x, hxA, hCA' hxC⟩)
    exact ⟨C, ⟨hC, hAA' ▸ hCA'⟩, hxC⟩
  rw [hA_eq]
  exact Finset.measurableSet_biUnion _ fun C hC ↦
    MeasurableSpace.measurableSet_generateFrom (Finset.mem_filter.mp hC).1

private lemma generateFrom_cylPartition_mono {Y : ℕ → Type*} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {Qi₁ Qi₂ : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i))} (hQi : ∀ i : ℕ, Qi₂ i ≤ Qi₁ i) :
    MeasurableSpace.generateFrom ((cylPartition m₁ Qi₁).parts : Set (Set (∀ i : ℕ, Y i))) ≤
      MeasurableSpace.generateFrom ((cylPartition m₂ Qi₂).parts : Set (Set (∀ i : ℕ, Y i))) :=
  generateFrom_parts_le_of_le (cylPartition_anti hm hQi)

private lemma exists_fin_cylPartition_approx {Y : ℕ → Type*} [∀ i : ℕ, MeasurableSpace (Y i)]
    {lam : Measure (∀ i : ℕ, Y i)} [IsProbabilityMeasure lam]
    (R : Finpartition (Set.univ : Set (∀ i : ℕ, Y i)))
    (hR : ∀ B ∈ R.parts, MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (Qi : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i))),
      (∀ i : ℕ, ∀ E ∈ (Qi i).parts, MeasurableSet E) ∧
      ∀ B ∈ R.parts, ∃ A : Set (∀ i : ℕ, Y i),
        MeasurableSet[MeasurableSpace.generateFrom
          ((cylPartition m Qi).parts : Set (Set (∀ i : ℕ, Y i)))] A ∧
        lam.real (B ∆ A) < δ := by
  classical
  let C : Set (Set (∀ i : ℕ, Y i)) :=
    {A : Set (∀ i : ℕ, Y i) |
      ∃ (m : ℕ) (Qi : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i))),
        (∀ i : ℕ, ∀ E ∈ (Qi i).parts, MeasurableSet E) ∧
        MeasurableSet[MeasurableSpace.generateFrom
          ((cylPartition m Qi).parts : Set (Set (∀ i : ℕ, Y i)))] A}
  have hop {op : Set (∀ i : ℕ, Y i) → Set (∀ i : ℕ, Y i) → Set (∀ i : ℕ, Y i)}
      (h : ∀ (m : ℕ) (Qi : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i))) (s t : Set (∀ i : ℕ, Y i)),
        MeasurableSet[MeasurableSpace.generateFrom
          ((cylPartition m Qi).parts : Set (Set (∀ i : ℕ, Y i)))] s →
        MeasurableSet[MeasurableSpace.generateFrom
          ((cylPartition m Qi).parts : Set (Set (∀ i : ℕ, Y i)))] t →
        MeasurableSet[MeasurableSpace.generateFrom
          ((cylPartition m Qi).parts : Set (Set (∀ i : ℕ, Y i)))] (op s t))
      ⦃s t : Set (∀ i : ℕ, Y i)⦄ (hs : s ∈ C) (ht : t ∈ C) : op s t ∈ C := by
    obtain ⟨m₁, Qi₁, hQi₁, hs₁⟩ := hs
    obtain ⟨m₂, Qi₂, hQi₂, ht₂⟩ := ht
    let m := max m₁ m₂
    let Qi : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i)) := fun i ↦ Qi₁ i ⊓ Qi₂ i
    refine ⟨m, Qi, fun i _ ↦ Finpartition.measurableSet_of_mem_inf (hQi₁ i) (hQi₂ i),
      h m Qi s t
        (generateFrom_cylPartition_mono (le_max_left m₁ m₂) (fun _ ↦ inf_le_left) s hs₁)
        (generateFrom_cylPartition_mono (le_max_right m₁ m₂) (fun _ ↦ inf_le_right) t ht₂)⟩
  have hC_ring : IsSetRing C :=
    { empty_mem := ⟨0, fun _ ↦ ⊤, fun _ _ hE ↦
        (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hE)).symm ▸ .univ,
        @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)⟩
      union_mem := hop fun _ _ _ _ ↦ MeasurableSet.union
      sdiff_mem := hop fun _ _ _ _ ↦ MeasurableSet.diff }
  have hC_cov : ∃ D : Set (Set (∀ i : ℕ, Y i)), D.Countable ∧ D ⊆ C ∧ lam (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      ⟨0, fun _ ↦ ⊤, fun _ _ hE ↦
        (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hE)).symm ▸ .univ,
        @MeasurableSet.univ _ (MeasurableSpace.generateFrom _)⟩, by simp⟩
  have hpi_C : (MeasurableSpace.pi : MeasurableSpace (∀ i : ℕ, Y i)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm
      (iSup_le fun i ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun E hE ↦
        MeasurableSpace.measurableSet_generateFrom ?_)
      (MeasurableSpace.generateFrom_le fun A ⟨m, Qi, hQi, hA⟩ ↦
        (MeasurableSpace.generateFrom_le (cylPartition_measurable m Qi hQi)) A hA)
    let Qi : ∀ j : ℕ, Finpartition (Set.univ : Set (Y j)) :=
      Function.update (fun j : ℕ ↦ (⊤ : Finpartition (Set.univ : Set (Y j)))) i
        (Finpartition.bipartition E)
    refine ⟨i + 1, Qi, fun j F hF ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        simp only [Qi, Function.update_self, Finpartition.parts_bipartition, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF.2 with rfl | rfl
        · exact hE
        · exact hE.compl
      · simp only [Qi, Function.update_of_ne hji] at hF
        exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hF)).symm ▸ .univ
    · have href : cylPartition (i + 1) Qi ≤ Finpartition.bipartition (Function.eval i ⁻¹' E) := by
        have hle_i : cylPartition (i + 1) Qi ≤ (Qi i).preimage (Function.eval i) :=
          Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self i))
        have hbip_eq : (Qi i).preimage (Function.eval i) =
            Finpartition.bipartition (Function.eval i ⁻¹' E) := by
          simp only [Qi, Function.update_self]
          ext S
          simp only [Finpartition.mem_parts_preimage_iff, Finpartition.parts_bipartition,
            Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨hS, A, ⟨_, hA⟩, rfl⟩
            refine ⟨hS, ?_⟩
            rcases hA with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr Set.preimage_compl
          · rintro ⟨hS, hS'⟩
            refine ⟨hS, ?_⟩
            rcases hS' with rfl | rfl
            · exact ⟨E, ⟨fun hE0 ↦ hS (by simp [hE0]), Or.inl rfl⟩, rfl⟩
            · exact ⟨Eᶜ, ⟨fun hEc0 ↦ hS (by rw [← Set.preimage_compl, hEc0]; rfl), Or.inr rfl⟩,
                Set.preimage_compl⟩
        exact hle_i.trans_eq hbip_eq
      refine generateFrom_parts_le_of_le href _ ?_
      by_cases hS0 : Function.eval i ⁻¹' E = ∅
      · rw [hS0]; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
      · exact @MeasurableSpace.measurableSet_generateFrom (∀ j : ℕ, Y j)
          ((Finpartition.bipartition (Function.eval i ⁻¹' E)).parts : Set (Set (∀ j : ℕ, Y j))) _
          (Finpartition.mem_bipartition_of_ne_bot (α := Set (∀ j : ℕ, Y j)) hS0)
  have hex_each : ∀ B : R.parts,
      ∃ (mB : ℕ) (QiB : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i))) (AB : Set (∀ i : ℕ, Y i)),
        (∀ i : ℕ, ∀ E ∈ (QiB i).parts, MeasurableSet E) ∧
        MeasurableSet[MeasurableSpace.generateFrom
          ((cylPartition mB QiB).parts : Set (Set (∀ i : ℕ, Y i)))] AB ∧
        lam.real (B.1 ∆ AB) < δ := by
    intro B
    obtain ⟨AB, ⟨mB, QiB, hQiB, hAB_meas⟩, hAB_lt⟩ :=
      exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hC_cov hpi_C
        (hR B.1 B.2) (ENNReal.ofReal_pos.mpr hδ)
    rw [symmDiff_comm] at hAB_lt
    exact ⟨mB, QiB, AB, hQiB, hAB_meas, ENNReal.toReal_lt_of_lt_ofReal hAB_lt⟩
  choose mB QiB AB hQiB hAB_meas hAB_lt using hex_each
  let m : ℕ := R.parts.attach.sup mB
  let Qi : ∀ i : ℕ, Finpartition (Set.univ : Set (Y i)) := fun i ↦
    R.parts.attach.inf fun B ↦ QiB B i
  refine ⟨m, Qi, fun i ↦ ?_, fun B hB ↦ ?_⟩
  · dsimp only [Qi]
    generalize R.parts.attach = s₀
    induction s₀ using Finset.induction_on with
    | empty =>
        simp only [Finset.inf_empty]
        intro E hE
        exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hE)).symm ▸ .univ
    | insert b s _ ih =>
        rw [Finset.inf_insert]
        exact fun _ ↦ Finpartition.measurableSet_of_mem_inf (hQiB b i) ih
  · let b : R.parts := ⟨B, hB⟩
    have hm_le : mB b ≤ m := Finset.le_sup (Finset.mem_attach _ b)
    have hQi_le : ∀ i : ℕ, Qi i ≤ QiB b i := fun i ↦ Finset.inf_le (Finset.mem_attach _ b)
    exact ⟨AB b, generateFrom_cylPartition_mono hm_le hQi_le _ (hAB_meas b), hAB_lt b⟩

end ShearerEntropy

/-- The class `zeroAmenableKSEntropyClass G` of measure-preserving `G`-systems with zero
amenable Kolmogorov–Sinai entropy (`amenableKSEntropy G S.measure = 0`). -/
def zeroAmenableKSEntropyClass (G : Type u) [Group G] : Set (MeasurePreservingGSystem G) :=
  {S : MeasurePreservingGSystem G | amenableKSEntropy G S.measure = 0}

theorem zeroAmenableKSEntropyClass_def (G : Type u) [Group G] :
    zeroAmenableKSEntropyClass G =
      {S : MeasurePreservingGSystem G | amenableKSEntropy G S.measure = 0} := rfl

@[simp, grind =]
theorem mem_zeroAmenableKSEntropyClass_iff {G : Type u} [Group G]
    {S : MeasurePreservingGSystem G} :
    S ∈ zeroAmenableKSEntropyClass G ↔ amenableKSEntropy G S.measure = 0 := Iff.rfl

/-- For any countable discrete amenable group `G` (admitting a left Følner sequence),
`zeroAmenableKSEntropyClass G` is a characteristic class. -/
theorem isCharacteristicClass_zeroAmenableKSEntropy (G : Type u) [Group G] [DecidableEq G]
    (hG : ∃ F : ℕ → Finset G, IsLeftFolnerSeq F) :
    IsCharacteristicClass G (zeroAmenableKSEntropyClass G) := by
  obtain ⟨F, hF⟩ := hG
  refine ⟨fun S T hS hfac ↦ ?_, fun S lam hS hprob hinv hmarg ↦ ?_⟩
  · have _ : MeasurableConstSMul G T.Carrier := T.measurableConstSMul
    exact le_antisymm
      ((amenableKSEntropy_le_of_isModZeroFactor hfac).trans_eq hS) bot_le
  · let Ω := ∀ i : ℕ, (S i).Carrier
    have _ : MeasurableConstSMul G Ω :=
      ⟨fun g ↦ measurable_pi_iff.mpr fun i ↦
        (S i).measurableConstSMul.measurable_const_smul g |>.comp (measurable_pi_apply i)⟩
    have hzero_lam : amenableKSEntropy G (μ := lam) = 0 := by
      refine le_antisymm (iSup₂_le fun R hR ↦ (ENNReal.ofReal_eq_zero.mpr
        (le_of_forall_pos_le_add fun ε hε ↦ ?_)).le) bot_le
      rw [zero_add]
      have huniv_ne := univ_ne_bot_of_prob lam
      have hcard_pos : 0 < (R.parts.card : ℝ) :=
        Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
      let ε' : ℝ := ε / (R.parts.card : ℝ)
      have hε' : 0 < ε' := div_pos hε hcard_pos
      let δ₁ := Classical.choose (Metric.continuousAt_iff.mp
        (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε'))
      have hδ₁ : 0 < δ₁ := (Classical.choose_spec (Metric.continuousAt_iff.mp
        (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε'))).1
      obtain ⟨m, Qi, hQi, happrox⟩ :=
        exists_fin_cylPartition_approx (lam := lam) R hR (lt_min (half_pos hε') hδ₁)
      have hcond_lt : condPartitionEntropy lam R (cylPartition m Qi) < ε :=
        condPartitionEntropy_lt_of_approx hR (cylPartition_measurable m Qi hQi) hε happrox
      have hcyl_zero : ∀ k : ℕ, amenablePartitionEntropy G lam (cylPartition k Qi) = 0 := by
        intro k
        refine le_antisymm ?_ (amenablePartitionEntropy_nonneg _)
        induction k with
        | zero =>
            dsimp only [cylPartition]
            simp only [Finset.range_zero, Finset.inf_empty]
            refine (amenablePartitionEntropy_le_partitionEntropy (μ := lam) _).trans_eq ?_
            simp
        | succ k ih =>
            change amenablePartitionEntropy G lam (cylPartition k Qi) ≤ 0 at ih
            dsimp only [cylPartition]
            rw [Finset.range_add_one, Finset.inf_insert]
            have hhead :
                amenablePartitionEntropy G lam ((Qi k).preimage (Function.eval k)) = 0 := by
              have hmp : MulAction.IsModZeroFactorMap G lam (S k).measure (Function.eval k) :=
                ⟨⟨measurable_pi_apply k, hmarg k⟩, fun _ ↦ Eventually.of_forall fun _ ↦ rfl⟩
              have _ : MeasurableConstSMul G (S k).Carrier := (S k).measurableConstSMul
              rw [amenablePartitionEntropy_preimage_eq hmp (hQi k)]
              have hle_ks := ofReal_amenablePartitionEntropy_le_amenableKSEntropy
                (G := G) (μ := (S k).measure) (hQi k)
              rw [hS k, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle_ks
              exact le_antisymm hle_ks (amenablePartitionEntropy_nonneg _)
            have hstep :
                amenablePartitionEntropy G lam
                  ((Qi k).preimage (Function.eval k) ⊓ cylPartition k Qi) ≤
                amenablePartitionEntropy G lam ((Qi k).preimage (Function.eval k)) +
                  amenablePartitionEntropy G lam (cylPartition k Qi) :=
              amenablePartitionEntropy_inf_le_add_of_folner (μ := lam) hF
                (fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hQi k) (measurable_pi_apply k))
                (cylPartition_measurable k Qi hQi)
            change amenablePartitionEntropy G lam
              ((Qi k).preimage (Function.eval k) ⊓ cylPartition k Qi) ≤ 0
            linarith
      linarith [amenablePartitionEntropy_le_add (G := G) (μ := lam)
        (cylPartition_measurable m Qi hQi) hR, hcyl_zero m]
    exact hzero_lam

end ZeroEntropyClass

/-! ### 3. Zero Entropy for Periodic / Finite-Orbit Invariant Measures -/

/-- A measure `μ` on a `G`-space `X` has a **finite-index almost-everywhere stabilizer** if there
exists a finite-index normal subgroup `H ≤ G` whose elements fix `μ`-almost every point of `X`. -/
def ExistsFiniteIndexStabilizerAE (G : Type*) [Group G] {X : Type*} [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) : Prop :=
  ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ᵐ x ∂μ, h • x = x

theorem existsFiniteIndexStabilizerAE_def (G : Type*) [Group G] {X : Type*} [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) :
    ExistsFiniteIndexStabilizerAE G μ ↔
      ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ᵐ x ∂μ, h • x = x := Iff.rfl

section PeriodicZeroEntropy

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]

private lemma partitionEntropy_groupRefinement_le_of_finiteIndex_stabilizer
    [MeasurableConstSMul G X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {H : Subgroup G} [H.FiniteIndex] (hH : ∀ h ∈ H, ∀ᵐ x ∂μ, h • x = x)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Finset G, partitionEntropy μ (P.groupRefinement F) ≤ C := by
  classical
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let reps : Finset G := (Finset.univ : Finset (G ⧸ H)).image Quotient.out
  let P_reps : Finset G := reps ∪ {1}
  let Q₁ := P.groupRefinement P_reps
  refine ⟨partitionEntropy μ Q₁, partitionEntropy_nonneg _, fun F ↦ ?_⟩
  let Q₂ := P.groupRefinement (F ∪ P_reps)
  have hQ₂_le : Q₂ ≤ Q₁ := Finset.le_inf fun g hg ↦ Finset.inf_le (Finset.mem_union_right _ hg)
  have hF_le : partitionEntropy μ (P.groupRefinement F) ≤ partitionEntropy μ Q₂ :=
    partitionEntropy_anti (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP (F ∪ P_reps))
      (Finset.le_inf fun g hg ↦ Finset.inf_le (Finset.mem_union_left _ hg))
  suffices hQ₂_eq : partitionEntropy μ Q₂ = partitionEntropy μ Q₁ from hQ₂_eq ▸ hF_le
  let r : G → G := fun g ↦ (QuotientGroup.mk g : G ⧸ H).out
  have hr_mem : ∀ g : G, r g ∈ P_reps := fun g ↦
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨QuotientGroup.mk g, Finset.mem_univ _, rfl⟩)
  have hr_coset : ∀ g : G, (r g)⁻¹ * g ∈ H := fun g ↦
    QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk g : G ⧸ H))
  let r' : G → G := fun g ↦ if g ∈ F then r g else g
  have hr'_mem : ∀ g ∈ F ∪ P_reps, r' g ∈ P_reps := by
    intro g hg
    dsimp only [r']
    split_ifs with hgF
    · exact hr_mem g
    · exact (Finset.mem_union.mp hg).resolve_left hgF
  let X₀ : Set X := {x : X | ∀ g ∈ F, g • x = r g • x}
  have hX₀_ae : ∀ᵐ x ∂μ, x ∈ X₀ := by
    refine (eventually_all_finset F).mpr fun g _ ↦ ?_
    filter_upwards [hH ((r g)⁻¹ * g) (hr_coset g)] with x hx
    calc g • x = (r g * ((r g)⁻¹ * g)) • x := by rw [mul_inv_cancel_left]
      _ = r g • (((r g)⁻¹ * g) • x) := mul_smul _ _ _
      _ = r g • x := by rw [hx]
  have hX₀_null : μ X₀ᶜ = 0 := ae_iff.mp hX₀_ae
  have hX₀_r' : ∀ x ∈ X₀, ∀ g ∈ F ∪ P_reps, g • x = r' g • x := by
    intro x hx g _
    dsimp only [r']
    split_ifs with hgF
    · exact hx g hgF
    · rfl
  have huniq_X₀ : ∀ {B₁ B₂ : Set X}, B₁ ∈ Q₂.parts → B₂ ∈ Q₂.parts →
      ∀ {A : Set X}, A ∈ Q₁.parts → B₁ ⊆ A → B₂ ⊆ A →
      (B₁ ∩ X₀).Nonempty → (B₂ ∩ X₀).Nonempty → B₁ = B₂ := by
    intro B₁ B₂ hB₁ hB₂ A hA hB₁A hB₂A ⟨x₁, hx₁B₁, hx₁X₀⟩ ⟨x₂, hx₂B₂, hx₂X₀⟩
    by_contra hne
    have hsep : ∃ g ∈ F ∪ P_reps, ∃ E ∈ P.parts,
        x₁ ∈ (g • ·) ⁻¹' E ∧ x₂ ∉ (g • ·) ⁻¹' E := by
      by_contra hall
      push Not at hall
      have hx₂_in_B₁ : x₂ ∈ B₁ := by
        have hle_g : ∀ g ∈ F ∪ P_reps, ∀ E ∈ P.parts, x₁ ∈ (g • ·) ⁻¹' E →
            B₁ ⊆ (g • ·) ⁻¹' E := by
          intro g hg E hE hx₁E
          have hsub_g : Q₂ ≤ P.preimage (g • ·) := P.groupRefinement_le_preimage hg
          obtain ⟨C, hC, hB₁C⟩ := hsub_g hB₁
          obtain ⟨_, E', hE', rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
          have hEE' : E = E' := by
            by_contra hEE'
            exact Set.disjoint_left.mp (P.disjoint hE hE' hEE') hx₁E (hB₁C hx₁B₁)
          exact hEE' ▸ hB₁C
        have hB₁_eq_inter : B₁ = ⋂ g ∈ F ∪ P_reps,
            ⋂ (E : Set X) (_ : E ∈ P.parts ∧ x₁ ∈ (g • ·) ⁻¹' E), (g • ·) ⁻¹' E := by
          refine le_antisymm (Set.subset_iInter₂ fun g hg ↦ Set.subset_iInter₂ fun E ⟨hE, hx₁E⟩ ↦
            hle_g g hg E hE hx₁E) ?_
          intro y hy
          have hy_univ : y ∈ ⋃ B ∈ (Q₂.parts : Set (Set X)), B := by
            have h := Q₂.sup_parts
            rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion] at h
            exact h.symm ▸ Set.mem_univ y
          obtain ⟨By, hBy, hyBy⟩ := Set.mem_iUnion₂.mp hy_univ
          suffices hBy_eq : By = B₁ from hBy_eq ▸ hyBy
          by_contra hBy_ne
          have hdiff : ∀ (S : Finset G) {C₁ C₂ : Set X},
              C₁ ∈ (P.groupRefinement S).parts → C₂ ∈ (P.groupRefinement S).parts →
              C₁ ≠ C₂ → ∃ g ∈ S, ∃ E ∈ P.parts,
                (C₁ ⊆ (g • ·) ⁻¹' E) ∧ Disjoint C₂ ((g • ·) ⁻¹' E) := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
                intro C₁ C₂ hC₁ hC₂ hCne
                rw [Finpartition.groupRefinement_empty] at hC₁ hC₂
                have h1 := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC₁)
                have h2 := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC₂)
                exact absurd (h1.trans h2.symm) hCne
            | insert a s ha ih =>
                intro C₁ C₂ hC₁ hC₂ hCne
                rw [Finpartition.groupRefinement_insert, Finpartition.parts_inf] at hC₁ hC₂
                obtain ⟨_, hmem₁⟩ := Finset.mem_erase.mp hC₁
                obtain ⟨_, hmem₂⟩ := Finset.mem_erase.mp hC₂
                obtain ⟨⟨A₁, D₁⟩, hAD₁, rfl⟩ := Finset.mem_image.mp hmem₁
                obtain ⟨⟨A₂, D₂⟩, hAD₂, rfl⟩ := Finset.mem_image.mp hmem₂
                obtain ⟨hA₁, hD₁⟩ := Finset.mem_product.mp hAD₁
                obtain ⟨hA₂, hD₂⟩ := Finset.mem_product.mp hAD₂
                by_cases hAA : A₁ = A₂
                · subst hAA
                  have hDne : D₁ ≠ D₂ := fun h ↦ hCne (by rw [h])
                  obtain ⟨g, hg, E, hE, hsub1, hdisj2⟩ := ih hD₁ hD₂ hDne
                  exact ⟨g, Finset.mem_insert_of_mem hg, E, hE,
                    Set.inter_subset_right.trans hsub1, hdisj2.mono_left Set.inter_subset_right⟩
                · obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA₁
                  obtain ⟨_, E₂, hE₂, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA₂
                  have hEE₂ : E ≠ E₂ := fun h ↦ hAA (by rw [h])
                  exact ⟨a, Finset.mem_insert_self a s, E, hE, Set.inter_subset_left,
                    ((P.disjoint hE hE₂ hEE₂).preimage (a • ·)).symm.mono_left
                      Set.inter_subset_left⟩
          obtain ⟨g, hg, E, hE, hB₁E, hBy_disj⟩ := hdiff (F ∪ P_reps) hB₁ hBy (Ne.symm hBy_ne)
          have hyE : y ∈ (g • ·) ⁻¹' E :=
            Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hy g hg) E ⟨hE, hB₁E hx₁B₁⟩
          exact Set.disjoint_left.mp hBy_disj hyBy hyE
        rw [hB₁_eq_inter]
        refine Set.mem_iInter₂.mpr fun g hg ↦ Set.mem_iInter₂.mpr fun E ⟨hE, hx₁E⟩ ↦ ?_
        exact hall g hg E hE hx₁E
      exact hne (Q₂.disjoint.elim hB₁ hB₂ (Set.not_disjoint_iff.mpr ⟨x₂, hx₂_in_B₁, hx₂B₂⟩))
    obtain ⟨g, hg, E, hE, hx₁E, hx₂E⟩ := hsep
    have hx₁r : x₁ ∈ (r' g • ·) ⁻¹' E := by
      simpa [Set.mem_preimage, hX₀_r' x₁ hx₁X₀ g hg] using hx₁E
    have hx₂r : x₂ ∉ (r' g • ·) ⁻¹' E := by
      simpa [Set.mem_preimage, hX₀_r' x₂ hx₂X₀ g hg] using hx₂E
    have hQ₁_le : Q₁ ≤ P.preimage (r' g • ·) := P.groupRefinement_le_preimage (hr'_mem g hg)
    obtain ⟨C, hC, hAC⟩ := hQ₁_le hA
    obtain ⟨_, E', hE', rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
    have hEE' : E = E' := by
      by_contra hEE'
      exact Set.disjoint_left.mp (P.disjoint hE hE' hEE') hx₁r (hAC (hB₁A hx₁B₁))
    exact hx₂r (hEE' ▸ hAC (hB₂A hx₂B₂))
  have hex_parent : ∀ B ∈ Q₂.parts, ∃ A ∈ Q₁.parts, B ⊆ A := fun _ hB ↦ hQ₂_le hB
  choose parent hparent_mem hparent_sub using hex_parent
  have hparent_uniq : ∀ {B : Set X} (hB : B ∈ Q₂.parts) {A : Set X} (hA : A ∈ Q₁.parts),
      B ⊆ A → parent B hB = A := by
    intro B hB A hA hBA
    obtain ⟨x, hxB⟩ := Set.nonempty_iff_ne_empty.mpr (Q₂.ne_bot hB)
    exact Q₁.disjoint.elim (hparent_mem B hB) hA
      (Set.not_disjoint_iff.mpr ⟨x, hparent_sub B hB hxB, hBA hxB⟩)
  have hsum_fiber :
      ∑ B ∈ Q₂.parts, Real.negMulLog (μ.real B) =
        ∑ A ∈ Q₁.parts, ∑ B ∈ Q₂.parts.filter (fun B ↦ B ⊆ A), Real.negMulLog (μ.real B) := by
    have h1 : ∀ B ∈ Q₂.parts,
        Real.negMulLog (μ.real B) =
          ∑ A ∈ Q₁.parts, (if B ⊆ A then Real.negMulLog (μ.real B) else 0) := by
      intro B hB
      rw [← Finset.sum_filter]
      have hfilt : Q₁.parts.filter (fun A ↦ B ⊆ A) = {parent B hB} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hA, hBA⟩ ↦ (hparent_uniq hB hA hBA).symm,
          fun h ↦ h ▸ ⟨hparent_mem B hB, hparent_sub B hB⟩⟩
      rw [hfilt, Finset.sum_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_filter]
  rw [partitionEntropy_def, partitionEntropy_def, hsum_fiber]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  let fib := Q₂.parts.filter fun B ↦ B ⊆ A
  by_cases hAX₀ : (A ∩ X₀).Nonempty
  · obtain ⟨x₀, hx₀A, hx₀X₀⟩ := hAX₀
    have hx₀_univ : x₀ ∈ ⋃ B ∈ (Q₂.parts : Set (Set X)), B := by
      have h := Q₂.sup_parts
      rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion] at h
      exact h.symm ▸ Set.mem_univ x₀
    obtain ⟨B₀, hB₀, hx₀B₀⟩ := Set.mem_iUnion₂.mp hx₀_univ
    have hB₀A : B₀ ⊆ A := by
      have hp_eq : parent B₀ hB₀ = A :=
        Q₁.disjoint.elim (hparent_mem B₀ hB₀) hA
          (Set.not_disjoint_iff.mpr ⟨x₀, hparent_sub B₀ hB₀ hx₀B₀, hx₀A⟩)
      exact hp_eq ▸ hparent_sub B₀ hB₀
    have hB₀_fib : B₀ ∈ fib := Finset.mem_filter.mpr ⟨hB₀, hB₀A⟩
    have hother_zero : ∀ B ∈ fib, B ≠ B₀ → Real.negMulLog (μ.real B) = 0 := by
      intro B hB hne
      obtain ⟨hBQ₂, hBA⟩ := Finset.mem_filter.mp hB
      have hdisj : Disjoint B X₀ := Set.disjoint_left.mpr fun x hxB hxX₀ ↦
        hne (huniq_X₀ hBQ₂ hB₀ hA hBA hB₀A ⟨x, hxB, hxX₀⟩ ⟨x₀, hx₀B₀, hx₀X₀⟩)
      have hsub_Xc : B ⊆ X₀ᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisj
      have hμB : μ B = 0 := measure_mono_null hsub_Xc hX₀_null
      simp [Measure.real, hμB]
    have hsum_eq : ∑ B ∈ fib, Real.negMulLog (μ.real B) = Real.negMulLog (μ.real B₀) :=
      Finset.sum_eq_single B₀ (fun B hB hne ↦ hother_zero B hB hne)
        (fun hnot ↦ absurd hB₀_fib hnot)
    have hA_diff : A \ B₀ ⊆ X₀ᶜ := by
      intro x ⟨hxA, hxB₀⟩ hxX₀
      have hx_univ : x ∈ ⋃ B ∈ (Q₂.parts : Set (Set X)), B := by
        have h := Q₂.sup_parts
        rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion] at h
        exact h.symm ▸ Set.mem_univ x
      obtain ⟨Bx, hBx, hxBx⟩ := Set.mem_iUnion₂.mp hx_univ
      have hBxA : Bx ⊆ A := by
        have hp_eq : parent Bx hBx = A :=
          Q₁.disjoint.elim (hparent_mem Bx hBx) hA
            (Set.not_disjoint_iff.mpr ⟨x, hparent_sub Bx hBx hxBx, hxA⟩)
        exact hp_eq ▸ hparent_sub Bx hBx
      have hBx_eq : Bx = B₀ :=
        huniq_X₀ hBx hB₀ hA hBxA hB₀A ⟨x, hxBx, hxX₀⟩ ⟨x₀, hx₀B₀, hx₀X₀⟩
      exact hxB₀ (hBx_eq ▸ hxBx)
    have hae_AB₀ : (A : Set X) =ᵐ[μ] B₀ := by
      have hnull1 : μ (A \ B₀) = 0 := measure_mono_null hA_diff hX₀_null
      have hnull2 : μ (B₀ \ A) = 0 := by simp [Set.sdiff_eq_empty.mpr hB₀A]
      exact ae_eq_set.mpr ⟨hnull1, hnull2⟩
    rw [hsum_eq, Measure.real, Measure.real, measure_congr hae_AB₀]
  · rw [Set.not_nonempty_iff_eq_empty] at hAX₀
    have hA_sub : A ⊆ X₀ᶜ := Set.subset_compl_iff_disjoint_right.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hAX₀)
    have hμA : μ A = 0 := measure_mono_null hA_sub hX₀_null
    have hzero_fib : ∀ B ∈ fib, Real.negMulLog (μ.real B) = 0 := by
      intro B hB
      have hBA : B ≤ A := (Finset.mem_filter.mp hB).2
      have hμB : μ B = 0 := measure_mono_null hBA hμA
      simp [Measure.real, hμB]
    rw [Finset.sum_eq_zero hzero_fib]
    simp [Measure.real, hμA]

/-- Any `G`-invariant probability measure on a space with an infinite countable group `G` that
admits a finite-index normal subgroup acting trivially almost everywhere has zero amenable
Kolmogorov–Sinai entropy. -/
theorem amenableKSEntropy_eq_zero_of_finiteIndex_stabilizer [Infinite G]
    [MeasurableConstSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hstab : ExistsFiniteIndexStabilizerAE G μ) :
    amenableKSEntropy G (μ := μ) = 0 := by
  obtain ⟨H, _, hH_fin, hH⟩ := hstab
  have _ : H.FiniteIndex := hH_fin
  refine le_antisymm (iSup₂_le fun P hP ↦ (ENNReal.ofReal_eq_zero.mpr ?_).le) bot_le
  obtain ⟨C, hC_nn, hC_le⟩ := partitionEntropy_groupRefinement_le_of_finiteIndex_stabilizer hH hP
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq G (N + 1)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hle := amenablePartitionEntropy_le_div (G := G) (μ := μ) P hFne
  have hdiv : partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ) ≤ C / ((N + 1 : ℕ) : ℝ) := by
    rw [hFcard]
    exact div_le_div_of_nonneg_right (hC_le F) (Nat.cast_nonneg _)
  refine (hle.trans hdiv).trans ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr ?_)
  have hlt : C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  push_cast
  nlinarith

end PeriodicZeroEntropy

end Papers.arxiv_2510_26572
