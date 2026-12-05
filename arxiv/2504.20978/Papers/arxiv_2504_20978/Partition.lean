module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2504_20978.ComponentPartition
public import Papers.arxiv_2504_20978.Reconstruction

import PaperLib.Combinatorics.SimpleGraph.Recoloring
import PaperLib.Combinatorics.SimpleGraph.RecoloringProduct
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Algorithm 2 Partition Extraction and Paw Graph Walkthrough (Section 4.3)

This module formalizes Algorithm 2 (`IsValidAlg2Partition`) from Shamil Asgarli, Sara Krehbiel,
and Howard W. Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`,
`paper.tex:961-1075`):

1. **Restricted component partitions**: `restrictedCompPartition` pulls `compPartition α c` back
   along the reconstruction isomorphism `reconstructedGraphAt_iso_of_isLinkColoring hk hα` to a
   `Setoid.IsPartition` of `↥comp` of cardinality `comp.toSimpleGraph.chromaticNumber`.
2. **Hypercube construction and soundness (`lem:extract-partition`)**:
   - `hypercubeOfColorClass`: explicit `indexedHypercubeGraph S ↪g G.recoloringGraph (Fin k)`
     recoloring each vertex in `S` to the common free color of `s`.
   - `restrictedCompPartition_isValidAlg2Partition`: `restrictedCompPartition hk hα comp`
     satisfies `IsValidAlg2Partition`.
3. **Hypercube rigidity and uniqueness (`lem:extract-partition`)**:
   - `isValidAlg2Partition_recoloringGraph_iff` and `existsUnique_isValidAlg2Partition`:
     `restrictedCompPartition hk hα comp` is the unique partition satisfying
     `IsValidAlg2Partition` at `α`, `comp`, and `s`.
4. **Paw graph walkthrough (`fig:paw-partition`)**:
   - Positive acceptance of `{{v₁, v₄}, {v₂}, {v₃}}` (`pawValidPartition`).
   - Step 4 failure of `{{v₂, v₃}, {v₁}, {v₄}}` (`pawBadPartitionAdj`).
   - Step 4 survival yet Step 5 failure (via both `γ = 1234` and `β = 4241`) of
     `{{v₁, v₃}, {v₂}, {v₄}}` (`pawBadPartitionAntipode`).

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section RestrictedComponentPartitions

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Restriction of `compPartition α c` along `reconstructedGraphAt_iso_of_isLinkColoring hk hα`
to the vertex subtype `↥comp` of a connected component `comp` of the reconstructed graph. -/
noncomputable def restrictedCompPartition (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent) :
    Set (Set ↥comp) :=
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  {S : Set ↥comp |
    ∃ S' ∈ compPartition α (eα.connectedComponentEquiv comp),
      S = (fun u : ↥comp ↦ (eα u.1 : V)) ⁻¹' S'}

theorem restrictedCompPartition_def (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent) :
    restrictedCompPartition hk hα comp =
      {S : Set ↥comp |
        ∃ S' ∈ compPartition α
            ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp),
          S = (fun u : ↥comp ↦ (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1 : V)) ⁻¹'
            S'} := by
  rfl

@[simp]
theorem mem_restrictedCompPartition (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    {S : Set ↥comp} :
    S ∈ restrictedCompPartition hk hα comp ↔
      ∃ S' ∈ compPartition α
          ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp),
        S = (fun u : ↥comp ↦ (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1 : V)) ⁻¹'
          S' := by
  rfl

theorem mem_restrictedCompPartition_iff_color (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    {S : Set ↥comp} :
    S ∈ restrictedCompPartition hk hα comp ↔
      ∃ a ∈ compColorImage α
          ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp),
        S = {u : ↥comp |
          α (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1) = a} := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let c := eα.connectedComponentEquiv comp
  rw [mem_restrictedCompPartition]
  constructor
  · rintro ⟨S', hS', rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_compPartition.mp hS'
    refine ⟨a, ha, Set.ext fun u ↦ ?_⟩
    simp only [Set.mem_preimage, mem_compColorClass, Set.mem_ofPred_eq]
    have hu : eα u.1 ∈ c := ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.2
    exact and_iff_right hu
  · rintro ⟨a, ha, rfl⟩
    refine ⟨compColorClass α c a, mem_compPartition.mpr ⟨a, ha, rfl⟩, Set.ext fun u ↦ ?_⟩
    simp only [Set.mem_preimage, mem_compColorClass, Set.mem_ofPred_eq]
    have hu : eα u.1 ∈ c := ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.2
    exact (and_iff_right hu).symm

/-- `restrictedCompPartition hk hα comp` is a partition of `↥comp`. -/
theorem restrictedCompPartition_isPartition (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent) :
    Setoid.IsPartition (restrictedCompPartition hk hα comp) := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let c := eα.connectedComponentEquiv comp
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro S₁ hS₁ S₂ hS₂ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨a₁, _, rfl⟩ := (mem_restrictedCompPartition_iff_color hk hα comp).mp hS₁
    obtain ⟨a₂, _, rfl⟩ := (mem_restrictedCompPartition_iff_color hk hα comp).mp hS₂
    have heq : a₁ = a₂ := hu₁.symm.trans hu₂
    subst heq
    exact hne rfl
  · intro u
    have hu : eα u.1 ∈ c := ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.2
    refine ⟨{w : ↥comp | α (eα w.1) = α (eα u.1)},
      (mem_restrictedCompPartition_iff_color hk hα comp).mpr
        ⟨α (eα u.1), mem_compColorImage.mpr ⟨eα u.1, hu, rfl⟩, rfl⟩,
      rfl⟩
  · intro hEmpty
    obtain ⟨a, ha, hEq⟩ := (mem_restrictedCompPartition_iff_color hk hα comp).mp hEmpty
    obtain ⟨v, hv, rfl⟩ := mem_compColorImage.mp ha
    have hv_mem : eα.symm v ∈ comp.supp :=
      ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hv
    have hmem : (⟨eα.symm v, hv_mem⟩ : ↥comp) ∈ {u : ↥comp | α (eα u.1) = α v} := by
      rw [Set.mem_ofPred_eq]
      dsimp only [eα]
      rw [RelIso.apply_symm_apply]
    rw [← hEq] at hmem
    exact hmem

/-- The number of parts in `restrictedCompPartition hk hα comp` equals `χ(comp)`. -/
theorem restrictedCompPartition_ncard (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent) :
    ((restrictedCompPartition hk hα comp).ncard : ℕ∞) =
      comp.toSimpleGraph.chromaticNumber := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let c := eα.connectedComponentEquiv comp
  let f : Fin k → Set ↥comp := fun a ↦ {u : ↥comp | α (eα u.1) = a}
  have heq : restrictedCompPartition hk hα comp = f '' (compColorImage α c : Set (Fin k)) := by
    ext S
    rw [mem_restrictedCompPartition_iff_color]
    simp only [Set.mem_image, Finset.mem_coe, f]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, rfl⟩
  have hinj : (compColorImage α c : Set (Fin k)).InjOn f := by
    intro a₁ ha₁ a₂ ha₂ hab
    obtain ⟨v, hv, rfl⟩ := mem_compColorImage.mp (Finset.mem_coe.mp ha₁)
    have hv_mem : eα.symm v ∈ comp.supp :=
      ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hv
    have hmem : (⟨eα.symm v, hv_mem⟩ : ↥comp) ∈ f a₂ := by
      rw [← hab, Set.mem_ofPred_eq]
      dsimp only [eα]
      rw [RelIso.apply_symm_apply]
    rw [Set.mem_ofPred_eq] at hmem
    dsimp only [eα] at hmem
    rw [RelIso.apply_symm_apply] at hmem
    exact hmem
  rw [heq, hinj.ncard_image, Set.ncard_coe_finset]
  have hlink : ((compColorImage α c).card : ℕ∞) = c.toSimpleGraph.chromaticNumber :=
    isLinkColoring_iff.mp hα c
  have hcongr : comp.toSimpleGraph ≃g c.toSimpleGraph :=
    eα.induce (by
      refine ⟨fun v hv ↦ ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hv,
        eα.injective.injOn, fun w hw ↦ ⟨eα.symm w, ?_, eα.apply_symm_apply w⟩⟩
      exact ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hw)
  rw [hlink, chromaticNumber_congr hcongr]

end RestrictedComponentPartitions

section ExtractPartitionSoundness

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- The single common free color chosen by a `ValidColorSelection` `s` on `comp`. -/
noncomputable def validColorSelectionColor {α : G.Coloring (Fin k)}
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp) : Fin k :=
  (cliqueColorEquiv G k α comp.out (s.1 ⟨comp.out, comp.out_eq⟩)).1

theorem validColorSelectionColor_def {α : G.Coloring (Fin k)}
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp) :
    validColorSelectionColor s =
      (cliqueColorEquiv G k α comp.out (s.1 ⟨comp.out, comp.out_eq⟩)).1 := by
  rfl

/-- All neighbors in `s` recolor their corresponding base vertex to `validColorSelectionColor s`,
and this color does not appear anywhere on `eα.connectedComponentEquiv comp` in `α`. -/
theorem validColorSelection_const_freeColor (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp) :
    let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
    let a₂ := validColorSelectionColor s
    a₂ ∉ compColorImage α (eα.connectedComponentEquiv comp) ∧
      ∀ u : ↥comp,
        (s.1 u).1.1 (eα u.1) = a₂ ∧
          ∀ w : V, w ≠ eα u.1 → (s.1 u).1.1 w = α w := by
  intro eα a₂
  obtain ⟨b, hb⟩ := validColorSelection_const_color s
  have ha₂ : ∀ u : ↥comp, (cliqueColorEquiv G k α u.1 (s.1 u)).1 = a₂ := fun u ↦
    (hb u).trans (hb ⟨comp.out, comp.out_eq⟩).symm
  refine ⟨?_, fun u ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
  · rw [mem_compColorImage]
    rintro ⟨v, hv, hαv⟩
    have hv_mem : eα.symm v ∈ comp.supp :=
      ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hv
    let u : ↥comp := ⟨eα.symm v, hv_mem⟩
    have hfree :
        a₂ ∈ freeColors G k α (neighborCliqueEquivFreeColors G k α u.1).1 := by
      rw [← ha₂ u]
      exact (cliqueColorEquiv G k α u.1 (s.1 u)).2
    have heq_v : (neighborCliqueEquivFreeColors G k α u.1).1 = v :=
      reconstructedGraphAt_iso_of_isLinkColoring_symm_apply hk hα v
    rw [heq_v, mem_freeColors] at hfree
    exact hfree.1 hαv.symm
  · have heq : eα u.1 = (neighborCliqueEquivFreeColors G k α u.1).1 :=
      reconstructedGraphAt_iso_of_isLinkColoring_apply hk hα u.1
    rw [heq, ← cliqueColorEquiv_apply_val]
    exact ha₂ u
  · have hw' : w ≠ (neighborCliqueEquivFreeColors G k α u.1).1 := by
      dsimp only [eα] at hw
      rwa [← reconstructedGraphAt_iso_of_isLinkColoring_apply hk hα u.1]
    have hsymm := cliqueColorEquiv_symm_apply_of_ne α u.1 (cliqueColorEquiv G k α u.1 (s.1 u)) hw'
    simpa only [Equiv.symm_apply_apply] using hsymm

private noncomputable def validColorSelectionOfFreeColorLink (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (a : Fin k)
    (ha : a ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp)) :
    ValidColorSelection (G.recoloringGraph (Fin k)) α comp := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let c := eα.connectedComponentEquiv comp
  have hfree : ∀ u : ↥comp,
      a ∈ freeColors G k α (neighborCliqueEquivFreeColors G k α u.1).1 := by
    intro u
    have hu : eα u.1 ∈ c := ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.2
    have hsub := compl_compColorImage_subset_freeColors α c hu (Finset.mem_compl.mpr ha)
    rwa [← reconstructedGraphAt_iso_of_isLinkColoring_apply hk hα u.1]
  refine ⟨fun u ↦ (cliqueColorEquiv G k α u.1).symm ⟨a, hfree u⟩, fun u₁ u₂ hadj ↦ ?_⟩
  have hne : u₁.1 ≠ u₂.1 := hadj.ne
  rw [exists_isSpanningSquare_iff hne]
  push Not
  have he := ((reconstructedGraphAt_recoloringGraph_adj α u₁.1 u₂.1).mp hadj).1
  refine ⟨he, ?_⟩
  simp only [Equiv.apply_symm_apply]

private lemma validColorSelectionOfFreeColorLink_color
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (a : Fin k)
    (ha : a ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp)) :
    validColorSelectionColor (validColorSelectionOfFreeColorLink hk hα comp a ha) = a := by
  dsimp [validColorSelectionColor, validColorSelectionOfFreeColorLink]
  simp

private lemma validColorSelectionOfFreeColorLink_apply_self
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (a : Fin k)
    (ha : a ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp))
    (u : ↥comp) :
    ((validColorSelectionOfFreeColorLink hk hα comp a ha).1 u).1.1
      (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1) = a := by
  dsimp [validColorSelectionOfFreeColorLink]
  rw [reconstructedGraphAt_iso_of_isLinkColoring_apply]
  exact cliqueColorEquiv_symm_apply_self α u.1 _

private lemma validColorSelectionOfFreeColorLink_apply_of_ne
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (a : Fin k)
    (ha : a ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp))
    (u : ↥comp) {w : V}
    (hw : w ≠ reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1) :
    ((validColorSelectionOfFreeColorLink hk hα comp a ha).1 u).1.1 w = α w := by
  dsimp [validColorSelectionOfFreeColorLink]
  rw [reconstructedGraphAt_iso_of_isLinkColoring_apply] at hw
  exact cliqueColorEquiv_symm_apply_of_ne α u.1 _ hw

private noncomputable def hypercubeColoring (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    {S : Set ↥comp} {a₂ : Fin k}
    (hindep : ∀ u u' : S,
      ¬ G.Adj (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u'.1.1))
    (ha₂ : a₂ ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp))
    (f : S → Bool) : G.Coloring (Fin k) := by
  classical
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let c := eα.connectedComponentEquiv comp
  refine Coloring.mk (fun v ↦ if ∃ u : S, eα u.1.1 = v ∧ f u = true then a₂ else α v) ?_
  intro v w hvw heq
  by_cases hv : ∃ u : S, eα u.1.1 = v ∧ f u = true <;>
    by_cases hw : ∃ u' : S, eα u'.1.1 = w ∧ f u' = true
  · rcases hv with ⟨u, rfl, _⟩
    rcases hw with ⟨u', rfl, _⟩
    exact hindep u u' hvw
  · simp only [hv, hw, ↓reduceIte] at heq
    rcases hv with ⟨u, rfl, _⟩
    have hu_c : eα u.1.1 ∈ c := ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.1.2
    exact ha₂ (mem_compColorImage.mpr ⟨w, (ConnectedComponent.mem_supp_congr_adj c hvw).mp hu_c,
      heq.symm⟩)
  · simp only [hv, hw, ↓reduceIte] at heq
    rcases hw with ⟨u', rfl, _⟩
    have hu'_c : eα u'.1.1 ∈ c :=
      ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u'.1.2
    exact ha₂ (mem_compColorImage.mpr ⟨v, (ConnectedComponent.mem_supp_congr_adj c hvw).mpr hu'_c,
      heq⟩)
  · simp only [hv, hw, ↓reduceIte] at heq
    exact α.valid hvw heq

private lemma hypercubeColoring_apply_true (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    {S : Set ↥comp} {a₂ : Fin k}
    (hindep : ∀ u u' : S,
      ¬ G.Adj (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u'.1.1))
    (ha₂ : a₂ ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp))
    (f : S → Bool) {u : S} (hu : f u = true) :
    hypercubeColoring hk hα hindep ha₂ f
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1) = a₂ := by
  classical
  dsimp [hypercubeColoring, Coloring.mk]
  exact ite_eq_left ⟨u, rfl, hu⟩

private lemma hypercubeColoring_apply_false (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    {S : Set ↥comp} {a₂ : Fin k}
    (hindep : ∀ u u' : S,
      ¬ G.Adj (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u'.1.1))
    (ha₂ : a₂ ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp))
    (f : S → Bool) {u : S} (hu : f u = false) :
    hypercubeColoring hk hα hindep ha₂ f
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1) =
      α (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1) := by
  classical
  dsimp [hypercubeColoring, Coloring.mk]
  refine ite_eq_right ?_
  rintro ⟨w, hweq, hwt⟩
  have hw : w = u := Subtype.ext (Subtype.ext
    ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).injective hweq))
  subst hw
  simp [hu] at hwt

private lemma hypercubeColoring_apply_of_notMem (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    {S : Set ↥comp} {a₂ : Fin k}
    (hindep : ∀ u u' : S,
      ¬ G.Adj (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u'.1.1))
    (ha₂ : a₂ ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp))
    (f : S → Bool) {v : V}
    (hv : ∀ u : S, reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1 ≠ v) :
    hypercubeColoring hk hα hindep ha₂ f v = α v := by
  classical
  dsimp [hypercubeColoring, Coloring.mk]
  refine ite_eq_right ?_
  rintro ⟨u, hueq, _⟩
  exact hv u hueq

private lemma hypercubeColoring_eq_at_iff (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    {S : Set ↥comp} {a₂ : Fin k}
    (hindep : ∀ u u' : S,
      ¬ G.Adj (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u'.1.1))
    (ha₂ : a₂ ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp))
    (f₁ f₂ : S → Bool) (u : S) :
    hypercubeColoring hk hα hindep ha₂ f₁
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1) =
      hypercubeColoring hk hα hindep ha₂ f₂
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1) ↔
      f₁ u = f₂ u := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  have hne : a₂ ≠ α (eα u.1.1) := fun heq ↦
    ha₂ (mem_compColorImage.mpr ⟨eα u.1.1,
      ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.1.2, heq.symm⟩)
  cases hf₁ : f₁ u <;> cases hf₂ : f₂ u
  · rw [hypercubeColoring_apply_false hk hα hindep ha₂ _ hf₁,
      hypercubeColoring_apply_false hk hα hindep ha₂ _ hf₂]
    simp
  · rw [hypercubeColoring_apply_false hk hα hindep ha₂ _ hf₁,
      hypercubeColoring_apply_true hk hα hindep ha₂ _ hf₂]
    simp only [Bool.false_eq_true, iff_false]
    exact hne.symm
  · rw [hypercubeColoring_apply_true hk hα hindep ha₂ _ hf₁,
      hypercubeColoring_apply_false hk hα hindep ha₂ _ hf₂]
    simp only [Bool.true_eq_false, iff_false]
    exact hne
  · rw [hypercubeColoring_apply_true hk hα hindep ha₂ _ hf₁,
      hypercubeColoring_apply_true hk hα hindep ha₂ _ hf₂]
    simp

private noncomputable def hypercubeOfColorClassAux (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    {S : Set ↥comp} {a₂ : Fin k}
    (hindep : ∀ u u' : S,
      ¬ G.Adj (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u'.1.1))
    (ha₂ : a₂ ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp)) :
    indexedHypercubeGraph S ↪g G.recoloringGraph (Fin k) := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let Q := hypercubeColoring hk hα hindep ha₂
  have hinj : Function.Injective Q := fun f₁ f₂ heq ↦ funext fun u ↦
    (hypercubeColoring_eq_at_iff hk hα hindep ha₂ f₁ f₂ u).mp (DFunLike.congr_fun heq (eα u.1.1))
  refine ⟨⟨Q, hinj⟩, @fun {f₁ f₂} ↦ ?_⟩
  change (G.recoloringGraph (Fin k)).Adj (Q f₁) (Q f₂) ↔ (indexedHypercubeGraph S).Adj f₁ f₂
  constructor
  · intro hadj
    rw [recoloringGraph_adj_iff_existsUnique] at hadj
    obtain ⟨v₀, hv₀_ne, hv₀_uniq⟩ := hadj
    have hex : ∃ u₀ : S, eα u₀.1.1 = v₀ ∧ f₁ u₀ ≠ f₂ u₀ := by
      by_contra hnot
      push Not at hnot
      have hf₁₂ : f₁ = f₂ := funext fun u ↦ by
        by_cases huv : eα u.1.1 = v₀
        · exact hnot u huv
        · exact (hypercubeColoring_eq_at_iff hk hα hindep ha₂ f₁ f₂ u).mp
            (by_contra fun hbad ↦ huv (hv₀_uniq (eα u.1.1) hbad))
      exact hv₀_ne (congrArg (fun g : G.Coloring (Fin k) ↦ g v₀) (congrArg Q hf₁₂))
    obtain ⟨u₀, rfl, hu₀_ne⟩ := hex
    refine ⟨u₀, hu₀_ne, fun u hu ↦ ?_⟩
    have hueq : eα u.1.1 ≠ eα u₀.1.1 := fun heq ↦ hu (Subtype.ext (Subtype.ext (eα.injective heq)))
    exact (hypercubeColoring_eq_at_iff hk hα hindep ha₂ f₁ f₂ u).mp
      (by_contra fun hbad ↦ hueq (hv₀_uniq (eα u.1.1) hbad))
  · rintro ⟨u₀, hu₀_ne, hu₀_eq⟩
    refine recoloringGraph_adj_of_ne (eα u₀.1.1) ?_ fun v hv ↦ ?_
    · intro hbad
      exact hu₀_ne ((hypercubeColoring_eq_at_iff hk hα hindep ha₂ f₁ f₂ u₀).mp hbad)
    · by_cases hex : ∃ u : S, eα u.1.1 = v
      · rcases hex with ⟨u, rfl⟩
        have hu_ne : u ≠ u₀ := fun h ↦ hv (congrArg (fun x : S ↦ eα x.1.1) h)
        exact (hypercubeColoring_eq_at_iff hk hα hindep ha₂ f₁ f₂ u).mpr (hu₀_eq u hu_ne)
      · push Not at hex
        rw [hypercubeColoring_apply_of_notMem hk hα hindep ha₂ f₁ hex,
          hypercubeColoring_apply_of_notMem hk hα hindep ha₂ f₂ hex]

private lemma hindep_of_mem_restrictedCompPartition (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    {S : Set ↥comp} (hS : S ∈ restrictedCompPartition hk hα comp) :
    ∀ u u' : S,
      ¬ G.Adj (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u'.1.1) := by
  intro u u' hadj
  obtain ⟨a₁, _, hS_eq⟩ := (mem_restrictedCompPartition_iff_color hk hα comp).mp hS
  have hu : u.1 ∈ {w : ↥comp |
      α (reconstructedGraphAt_iso_of_isLinkColoring hk hα w.1) = a₁} := hS_eq ▸ u.2
  have hu' : u'.1 ∈ {w : ↥comp |
      α (reconstructedGraphAt_iso_of_isLinkColoring hk hα w.1) = a₁} := hS_eq ▸ u'.2
  exact α.valid hadj (hu.trans hu'.symm)

/-- The induced hypercube embedding `Q : indexedHypercubeGraph S ↪g G.recoloringGraph (Fin k)`
associated with a color class `S ∈ restrictedCompPartition hk hα comp` and valid color selection
`s`. -/
noncomputable def hypercubeOfColorClass (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp)
    {S : Set ↥comp} (hS : S ∈ restrictedCompPartition hk hα comp) :
    indexedHypercubeGraph S ↪g G.recoloringGraph (Fin k) :=
  hypercubeOfColorClassAux hk hα (hindep_of_mem_restrictedCompPartition hk hα hS)
    (validColorSelection_const_freeColor hk hα s).1

theorem hypercubeOfColorClass_apply_true (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp)
    {S : Set ↥comp} (hS : S ∈ restrictedCompPartition hk hα comp)
    (f : S → Bool) {u : S} (hu : f u = true) :
    hypercubeOfColorClass hk hα comp s hS f
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1) =
      validColorSelectionColor s :=
  hypercubeColoring_apply_true hk hα (hindep_of_mem_restrictedCompPartition hk hα hS)
    (validColorSelection_const_freeColor hk hα s).1 f hu

theorem hypercubeOfColorClass_apply_false (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp)
    {S : Set ↥comp} (hS : S ∈ restrictedCompPartition hk hα comp)
    (f : S → Bool) {u : S} (hu : f u = false) :
    hypercubeOfColorClass hk hα comp s hS f
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1) =
      α (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1) :=
  hypercubeColoring_apply_false hk hα (hindep_of_mem_restrictedCompPartition hk hα hS)
    (validColorSelection_const_freeColor hk hα s).1 f hu

theorem hypercubeOfColorClass_apply_of_notMem (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp)
    {S : Set ↥comp} (hS : S ∈ restrictedCompPartition hk hα comp)
    (f : S → Bool) {v : V}
    (hv : ∀ u : S, reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1 ≠ v) :
    hypercubeOfColorClass hk hα comp s hS f v = α v :=
  hypercubeColoring_apply_of_notMem hk hα (hindep_of_mem_restrictedCompPartition hk hα hS)
    (validColorSelection_const_freeColor hk hα s).1 f hv

private lemma hypercubeOfColorClassAux_isHypercubeExtension (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp) {S : Set ↥comp}
    (hindep : ∀ u u' : S,
      ¬ G.Adj (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring hk hα u'.1.1))
    (ha₂ : validColorSelectionColor s ∉ compColorImage α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp)) :
    IsHypercubeExtension (G.recoloringGraph (Fin k)) α s S
      (hypercubeOfColorClassAux hk hα hindep ha₂) := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let Q := hypercubeOfColorClassAux hk hα hindep ha₂
  have hs_val := (validColorSelection_const_freeColor hk hα s).2
  rw [isHypercubeExtension_def]
  refine ⟨DFunLike.ext _ _ fun v ↦ ?_, fun u f hu hother ↦ DFunLike.ext _ _ fun v ↦ ?_⟩
  · by_cases hex : ∃ u : S, eα u.1.1 = v
    · rcases hex with ⟨u, rfl⟩
      exact hypercubeColoring_apply_false hk hα hindep ha₂ (fun _ ↦ false) rfl
    · push Not at hex
      exact hypercubeColoring_apply_of_notMem hk hα hindep ha₂ (fun _ ↦ false) hex
  · by_cases hv : v = eα u.1.1
    · subst hv
      change hypercubeColoring hk hα hindep ha₂ f _ = _
      rw [hypercubeColoring_apply_true hk hα hindep ha₂ f hu, (hs_val u.1).1]
    · have hex : ∀ w : S, eα w.1.1 = v → f w = false := fun w hweq ↦ by_contra fun hwt ↦ by
        have hwt' : f w = true := Bool.eq_true_of_not_eq_false hwt
        by_cases hwu : w = u
        · subst hwu; exact hv hweq.symm
        · exact absurd (hother w hwu) (by simp [hwt'])
      have hQ : Q f v = α v := by
        by_cases hmem : ∃ w : S, eα w.1.1 = v
        · rcases hmem with ⟨w, rfl⟩
          exact hypercubeColoring_apply_false hk hα hindep ha₂ f (hex w rfl)
        · push Not at hmem
          exact hypercubeColoring_apply_of_notMem hk hα hindep ha₂ f hmem
      rw [hQ, (hs_val u.1).2 v hv]

/-- `hypercubeOfColorClass` satisfies Step 4 (`IsHypercubeExtension`) of Algorithm 2. -/
theorem hypercubeOfColorClass_isHypercubeExtension (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp)
    {S : Set ↥comp} (hS : S ∈ restrictedCompPartition hk hα comp) :
    IsHypercubeExtension (G.recoloringGraph (Fin k)) α s S
      (hypercubeOfColorClass hk hα comp s hS) :=
  hypercubeOfColorClassAux_isHypercubeExtension hk hα s
    (hindep_of_mem_restrictedCompPartition hk hα hS)
    (validColorSelection_const_freeColor hk hα s).1

/-- `hypercubeOfColorClass` satisfies Step 5 (`IsConsistentHypercubeAntipode`) of Algorithm 2. -/
theorem hypercubeOfColorClass_isConsistentHypercubeAntipode [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp)
    {S : Set ↥comp} (hS : S ∈ restrictedCompPartition hk hα comp) :
    IsConsistentHypercubeAntipode (G.recoloringGraph (Fin k))
      (hypercubeOfColorClass hk hα comp s hS) := by
  classical
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let c := eα.connectedComponentEquiv comp
  let Q := hypercubeOfColorClass hk hα comp s hS
  let α' := Q (fun _ ↦ true)
  let _ : Nonempty V := ⟨eα comp.out⟩
  obtain ⟨a₁, ha₁_img, hS_eq⟩ := (mem_restrictedCompPartition_iff_color hk hα comp).mp hS
  have ha₂_notMem : validColorSelectionColor s ∉ compColorImage α c :=
    (validColorSelection_const_freeColor hk hα s).1
  have hα'_eq : α' =
      componentPermAct (Function.update (1 : G.ConnectedComponent → Equiv.Perm (Fin k))
        c (Equiv.swap a₁ (validColorSelectionColor s))) α := by
    refine DFunLike.ext _ _ fun v ↦ ?_
    rw [componentPermAct_apply]
    by_cases hvc : v ∈ c
    · have hmk : G.connectedComponentMk v = c := hvc
      rw [hmk, Function.update_self]
      by_cases hva : α v = a₁
      · have hv_mem : eα.symm v ∈ comp.supp :=
          ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hvc
        have huS : (⟨eα.symm v, hv_mem⟩ : ↥comp) ∈ S := by
          rw [hS_eq, Set.mem_ofPred_eq]
          dsimp only [eα]
          rw [RelIso.apply_symm_apply, hva]
        let u : S := ⟨⟨eα.symm v, hv_mem⟩, huS⟩
        have hueq : eα u.1.1 = v := eα.apply_symm_apply v
        have hQ : α' v = validColorSelectionColor s := by
          dsimp only [α', Q]
          rw [← hueq]
          exact hypercubeOfColorClass_apply_true hk hα comp s hS (fun _ ↦ true) rfl
        rw [hQ, hva, Equiv.swap_apply_left]
      · have hno : ∀ u : S, eα u.1.1 ≠ v := by
          intro u hueq
          have huS : u.1 ∈ {w : ↥comp | α (eα w.1) = a₁} := hS_eq ▸ u.2
          exact hva (hueq ▸ huS)
        rw [hypercubeOfColorClass_apply_of_notMem hk hα comp s hS (fun _ ↦ true) hno]
        have hne₂ : α v ≠ validColorSelectionColor s := fun h ↦
          ha₂_notMem (mem_compColorImage.mpr ⟨v, hvc, h⟩)
        exact (Equiv.swap_apply_of_ne_of_ne hva hne₂).symm
    · have hmk : G.connectedComponentMk v ≠ c := hvc
      rw [Function.update_of_ne hmk, Pi.one_apply, Equiv.Perm.one_apply]
      have hno : ∀ u : S, eα u.1.1 ≠ v := by
        intro u hueq
        have hu_c : eα u.1.1 ∈ c :=
          ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.1.2
        exact hvc (hueq ▸ hu_c)
      exact hypercubeOfColorClass_apply_of_notMem hk hα comp s hS (fun _ ↦ true) hno
  have hα'_link : IsLinkColoring α' := by
    rw [hα'_eq, isLinkColoring_componentPermAct]
    exact hα
  rw [isConsistentHypercubeAntipode_def]
  refine ⟨(isAbstractLinkVertex_iff_isLinkColoring hk α').mpr hα'_link, ?_⟩
  let eα' := reconstructedGraphAt_iso_of_isLinkColoring hk hα'_link
  let comp' := eα'.connectedComponentEquiv.symm c
  have hc' : eα'.connectedComponentEquiv comp' = c :=
    eα'.connectedComponentEquiv.apply_symm_apply c
  have ha₁_notMem : a₁ ∉ compColorImage α' (eα'.connectedComponentEquiv comp') := by
    rw [hc', hα'_eq, compColorImage_componentPermAct, Finset.mem_image, Function.update_self]
    rintro ⟨a, ha, heq⟩
    have hne₂ : a ≠ validColorSelectionColor s := fun h ↦ ha₂_notMem (h ▸ ha)
    by_cases ha₁ : a = a₁
    · subst ha₁
      rw [Equiv.swap_apply_left] at heq
      exact ha₂_notMem (heq.symm ▸ ha₁_img)
    · rw [Equiv.swap_apply_of_ne_of_ne ha₁ hne₂] at heq
      exact ha₁ heq
  let s' := validColorSelectionOfFreeColorLink hk hα'_link comp' a₁ ha₁_notMem
  refine ⟨comp', s', fun v f hfv hother ↦ ?_⟩
  have hv_c : eα v.1.1 ∈ c := ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr v.1.2
  have hv_comp' : eα'.symm (eα v.1.1) ∈ comp'.supp := by
    refine ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr ?_
    change eα v.1.1 ∈ eα'.connectedComponentEquiv comp'
    rw [hc']
    exact hv_c
  let u' : ↥comp' := ⟨eα'.symm (eα v.1.1), hv_comp'⟩
  refine ⟨u', DFunLike.ext _ _ fun x ↦ ?_⟩
  have hu'_eq : eα' u'.1 = eα v.1.1 := eα'.apply_symm_apply _
  by_cases hx : x = eα v.1.1
  · subst hx
    rw [hypercubeOfColorClass_apply_false hk hα comp s hS f hfv]
    have hvS : α (eα v.1.1) = a₁ := by
      have hmem : v.1 ∈ {w : ↥comp | α (eα w.1) = a₁} := by rw [← hS_eq]; exact v.2
      exact hmem
    rw [hvS, ← hu'_eq, validColorSelectionOfFreeColorLink_apply_self]
  · have hu'_ne : x ≠ eα' u'.1 := by rwa [hu'_eq]
    rw [validColorSelectionOfFreeColorLink_apply_of_ne hk hα'_link comp' a₁ ha₁_notMem u' hu'_ne]
    by_cases hex : ∃ w : S, eα w.1.1 = x
    · rcases hex with ⟨w, rfl⟩
      have hwv : w ≠ v := fun h ↦ hx (congrArg (fun z : S ↦ eα z.1.1) h)
      have hfw : f w = true := hother w hwv
      rw [hypercubeOfColorClass_apply_true hk hα comp s hS f hfw]
      exact (hypercubeOfColorClass_apply_true hk hα comp s hS (fun _ ↦ true) rfl (u := w)).symm
    · push Not at hex
      rw [hypercubeOfColorClass_apply_of_notMem hk hα comp s hS f hex]
      exact (hypercubeOfColorClass_apply_of_notMem hk hα comp s hS (fun _ ↦ true) hex).symm

/-- `restrictedCompPartition hk hα comp` satisfies `IsValidAlg2Partition`. -/
theorem restrictedCompPartition_isValidAlg2Partition [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp) :
    IsValidAlg2Partition (G.recoloringGraph (Fin k)) α comp s
      (restrictedCompPartition hk hα comp) := by
  rw [isValidAlg2Partition_def]
  refine ⟨restrictedCompPartition_isPartition hk hα comp,
    restrictedCompPartition_ncard hk hα comp, fun S hS ↦ ?_⟩
  exact ⟨hypercubeOfColorClass hk hα comp s hS,
    hypercubeOfColorClass_isHypercubeExtension hk hα comp s hS,
    hypercubeOfColorClass_isConsistentHypercubeAntipode hk hα comp s hS⟩

end ExtractPartitionSoundness

section ExtractPartitionUniqueness

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private lemma recoloringGraph_square_unique {z x₁ x₂ w : G.Coloring (Fin k)}
    {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    (hx₁_eq : ∀ v, v ≠ v₁ → x₁ v = z v) (hx₁_ne : x₁ v₁ ≠ z v₁)
    (hx₂_eq : ∀ v, v ≠ v₂ → x₂ v = z v)
    (hadj₁ : (G.recoloringGraph (Fin k)).Adj x₁ w)
    (hadj₂ : (G.recoloringGraph (Fin k)).Adj x₂ w)
    (hne : w ≠ z) (hnadj : ¬ (G.recoloringGraph (Fin k)).Adj z w) :
    (∀ v, v ≠ v₁ → v ≠ v₂ → w v = z v) ∧ w v₁ = x₁ v₁ ∧ w v₂ = x₂ v₂ := by
  obtain ⟨p₁, _, hp₁_uniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj₁
  obtain ⟨p₂, _, hp₂_uniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj₂
  have hoff : ∀ v, v ≠ v₁ → v ≠ v₂ → w v = z v := by
    intro v hv₁ hv₂
    by_contra hbad
    have hx₁w : x₁ v ≠ w v := by rwa [hx₁_eq v hv₁, ne_comm]
    have hx₂w : x₂ v ≠ w v := by rwa [hx₂_eq v hv₂, ne_comm]
    have hp₁ : p₁ = v := (hp₁_uniq v hx₁w).symm
    have hp₂ : p₂ = v := (hp₂_uniq v hx₂w).symm
    have hw₁ : w v₁ = x₁ v₁ := by
      by_contra hne₁
      exact hv₁ (hp₁ ▸ hp₁_uniq v₁ fun h ↦ hne₁ h.symm).symm
    have hw₂ : w v₁ = z v₁ := by
      rw [← hx₂_eq v₁ hv₁₂]
      by_contra hne₂
      exact hv₁ (hp₂ ▸ hp₂_uniq v₁ fun h ↦ hne₂ h.symm).symm
    exact hx₁_ne (hw₁.symm.trans hw₂)
  have hw₁_ne : w v₁ ≠ z v₁ := by
    intro heq
    apply hnadj
    refine recoloringGraph_adj_of_ne v₂ (fun heq₂ ↦ hne ?_) fun v hv ↦ ?_
    · refine DFunLike.ext _ _ fun v ↦ ?_
      by_cases hv₁ : v = v₁
      · exact hv₁ ▸ heq
      · by_cases hv₂ : v = v₂
        · exact (hv₂ ▸ heq₂).symm
        · exact hoff v hv₁ hv₂
    · by_cases hv₁ : v = v₁
      · exact (hv₁ ▸ heq).symm
      · exact (hoff v hv₁ hv).symm
  have hw₂_ne : w v₂ ≠ z v₂ := by
    intro heq
    apply hnadj
    refine recoloringGraph_adj_of_ne v₁ (fun heq₁ ↦ hne ?_) fun v hv ↦ ?_
    · refine DFunLike.ext _ _ fun v ↦ ?_
      by_cases hv₁ : v = v₁
      · exact (hv₁ ▸ heq₁).symm
      · by_cases hv₂ : v = v₂
        · exact hv₂ ▸ heq
        · exact hoff v hv₁ hv₂
    · by_cases hv₂ : v = v₂
      · exact (hv₂ ▸ heq).symm
      · exact (hoff v hv hv₂).symm
  have hw₁ : w v₁ = x₁ v₁ := by
    by_contra hbad
    have hp₁ : p₁ = v₁ := (hp₁_uniq v₁ (Ne.symm hbad)).symm
    have hwv₂ : w v₂ = x₁ v₂ := by
      by_contra hbad₂
      exact hv₁₂.symm (hp₁ ▸ hp₁_uniq v₂ (Ne.symm hbad₂))
    exact hw₂_ne (hwv₂.trans (hx₁_eq v₂ hv₁₂.symm))
  have hw₂ : w v₂ = x₂ v₂ := by
    by_contra hbad
    have hp₂ : p₂ = v₂ := (hp₂_uniq v₂ (Ne.symm hbad)).symm
    have hwv₁ : w v₁ = x₂ v₁ := by
      by_contra hbad₁
      exact hv₁₂ (hp₂ ▸ hp₂_uniq v₁ (Ne.symm hbad₁))
    exact hw₁_ne (hwv₁.trans (hx₂_eq v₁ hv₁₂))
  exact ⟨hoff, hw₁, hw₂⟩

private lemma card_filter_update_false {S : Type*} [Fintype S] [DecidableEq S]
    (g : S → Bool) (u : S) (hu : g u = true) :
    (Finset.univ.filter fun w : S ↦ Function.update g u false w = true).card + 1 =
      (Finset.univ.filter fun w : S ↦ g w = true).card := by
  have hsub : (Finset.univ.filter fun w : S ↦ Function.update g u false w = true) =
      (Finset.univ.filter fun w : S ↦ g w = true).erase u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hw : w = u <;> simp [hw]
  rw [hsub, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)]

/-- Any hypercube extension `Q` satisfying Step 4 (`IsHypercubeExtension`) agrees pointwise on
every Boolean vector `f : S → Bool` with recoloring the `true`-coordinates of `f` to
`validColorSelectionColor s`. -/
theorem hypercubeExtension_eval [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    {s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp}
    {S : Set ↥comp} {Q : indexedHypercubeGraph S ↪g G.recoloringGraph (Fin k)}
    (hExt : IsHypercubeExtension (G.recoloringGraph (Fin k)) α s S Q) (f : S → Bool) :
    let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
    (∀ u : S, f u = true → Q f (eα u.1.1) = validColorSelectionColor s) ∧
      (∀ u : S, f u = false → Q f (eα u.1.1) = α (eα u.1.1)) ∧
      (∀ v : V, (∀ u : S, eα u.1.1 ≠ v) → Q f v = α v) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite S
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let c := eα.connectedComponentEquiv comp
  have hs_free := validColorSelection_const_freeColor hk hα s
  have ha₂_notMem : validColorSelectionColor s ∉ compColorImage α c := hs_free.1
  have hs_val := hs_free.2
  rw [isHypercubeExtension_def] at hExt
  let Good (g' : S → Bool) : Prop :=
    (∀ u : S, g' u = true → Q g' (eα u.1.1) = validColorSelectionColor s) ∧
      (∀ u : S, g' u = false → Q g' (eα u.1.1) = α (eα u.1.1)) ∧
      (∀ v : V, (∀ u : S, eα u.1.1 ≠ v) → Q g' v = α v)
  suffices h : ∀ n : ℕ, ∀ g : S → Bool,
      (Finset.univ.filter fun u : S ↦ g u = true).card = n → Good g from h _ f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hcard
    rcases n with _ | _ | m
    · have hg : g = fun _ ↦ false := funext fun u ↦ by_contra fun hbad ↦ by
        have hpos : 0 < (Finset.univ.filter fun w : S ↦ g w = true).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            Bool.eq_true_of_not_eq_false hbad⟩⟩
        omega
      subst hg; dsimp only [Good]; rw [hExt.1]
      exact ⟨fun u h ↦ by simp at h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard
      have hu₀_mem : u₀ ∈ Finset.univ.filter (fun u : S ↦ g u = true) := by
        rw [hu₀]; exact Finset.mem_singleton_self u₀
      have hg_true : g u₀ = true := (Finset.mem_filter.mp hu₀_mem).2
      have hg_other : ∀ w : S, w ≠ u₀ → g w = false := fun w hw ↦ by_contra fun hbad ↦ by
        have hw_mem : w ∈ ({u₀} : Finset S) := by
          rw [← hu₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            Bool.eq_true_of_not_eq_false hbad⟩
        exact hw (Finset.mem_singleton.mp hw_mem)
      dsimp only [Good]; rw [hExt.2 u₀ g hg_true hg_other]
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · have heq : u = u₀ := by_contra fun hne ↦ by simp [hg_other u hne] at hu
        subst heq; exact (hs_val u.1).1
      · have hne : u ≠ u₀ := fun h ↦ by simp [h, hg_true] at hu
        exact (hs_val u₀.1).2 (eα u.1.1) (fun h ↦ hne (Subtype.ext (Subtype.ext (eα.injective h))))
      · exact (hs_val u₀.1).2 v (hv u₀).symm
    · have hge : 1 < (Finset.univ.filter fun u : S ↦ g u = true).card := by omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp hge
      have hg₁ : g u₁ = true := (Finset.mem_filter.mp hu₁).2
      have hg₂ : g u₂ = true := (Finset.mem_filter.mp hu₂).2
      let g₀ : S → Bool := Function.update (Function.update g u₁ false) u₂ false
      let g₁ : S → Bool := Function.update g u₂ false
      let g₂ : S → Bool := Function.update g u₁ false
      have hg₁_card : (Finset.univ.filter fun u : S ↦ g₁ u = true).card = m + 1 := by
        have hc := card_filter_update_false g u₂ hg₂; dsimp only [g₁]; omega
      have hg₂_card : (Finset.univ.filter fun u : S ↦ g₂ u = true).card = m + 1 := by
        have hc := card_filter_update_false g u₁ hg₁; dsimp only [g₂]; omega
      have hg₀_card : (Finset.univ.filter fun u : S ↦ g₀ u = true).card = m := by
        have hg₀_eq : g₀ = Function.update g₂ u₂ false := funext fun w ↦ by
          by_cases h2 : w = u₂ <;> simp [g₀, g₂, h2]
        have hc := card_filter_update_false g₂ u₂ (by simp [g₂, hu₁₂.symm, hg₂])
        rw [← hg₀_eq, hg₂_card] at hc; omega
      have ih₀ := ih m (by omega) g₀ hg₀_card
      have ih₁ := ih (m + 1) (by omega) g₁ hg₁_card
      have ih₂ := ih (m + 1) (by omega) g₂ hg₂_card
      have hadj₁ : (indexedHypercubeGraph S).Adj g₁ g :=
        ⟨u₂, by simp [g₁, hg₂], fun w hw ↦ by simp [g₁, hw]⟩
      have hadj₂ : (indexedHypercubeGraph S).Adj g₂ g :=
        ⟨u₁, by simp [g₂, hg₁], fun w hw ↦ by simp [g₂, hw]⟩
      have hne₀ : g ≠ g₀ := fun heq ↦ by
        have h1 := congrFun heq u₁; simp [g₀, hg₁, hu₁₂] at h1
      have hnadj₀ : ¬ (indexedHypercubeGraph S).Adj g₀ g := by
        rintro ⟨u, _, huniq⟩
        by_cases h1 : u = u₁
        · subst h1; exact absurd (huniq u₂ hu₁₂.symm) (by simp [g₀, hg₂])
        · exact absurd (huniq u₁ (Ne.symm h1)) (by simp [g₀, hg₁, hu₁₂])
      have hne_img : ∀ {a b : S}, a ≠ b → eα a.1.1 ≠ eα b.1.1 :=
        fun h h' ↦ h (Subtype.ext (Subtype.ext (eα.injective h')))
      have hagrees : ∀ (g' : S → Bool) (u₀ : S),
          (∀ v, v ≠ u₀ → g' v = g₀ v) → g' u₀ = true → g₀ u₀ = false → Good g' →
          (∀ v, v ≠ eα u₀.1.1 → Q g' v = Q g₀ v) ∧ Q g' (eα u₀.1.1) ≠ Q g₀ (eα u₀.1.1) := by
        intro g' u₀ hdiff hgt hg0f ih'
        refine ⟨fun v hv ↦ ?_, ?_⟩
        · by_cases hex : ∃ u : S, eα u.1.1 = v
          · rcases hex with ⟨u, rfl⟩
            have hu : u ≠ u₀ := fun h ↦ hv (congrArg (fun x : S ↦ eα x.1.1) h)
            cases hval : g₀ u
            · rw [ih'.2.1 u ((hdiff u hu).trans hval), ih₀.2.1 u hval]
            · rw [ih'.1 u ((hdiff u hu).trans hval), ih₀.1 u hval]
          · push Not at hex; rw [ih'.2.2 v hex, ih₀.2.2 v hex]
        · rw [ih'.1 u₀ hgt, ih₀.2.1 u₀ hg0f]
          intro heq
          exact ha₂_notMem (mem_compColorImage.mpr ⟨eα u₀.1.1,
            ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u₀.1.2, heq.symm⟩)
      have hx₁ := hagrees g₁ u₁ (fun v hv ↦ by
        by_cases h2 : v = u₂ <;> simp [g₀, g₁, hv, h2]) (by simp [g₁, hu₁₂, hg₁])
        (by simp [g₀, hu₁₂]) ih₁
      have hx₂ := hagrees g₂ u₂ (fun v hv ↦ by
        by_cases h1 : v = u₁ <;> simp [g₀, g₂, hv, h1, hu₁₂]) (by simp [g₂, hu₁₂.symm, hg₂])
        (by simp [g₀]) ih₂
      have hsq := recoloringGraph_square_unique (hne_img hu₁₂) hx₁.1 hx₁.2 hx₂.1
        (Q.map_rel_iff.mpr hadj₁) (Q.map_rel_iff.mpr hadj₂)
        (Q.injective.ne hne₀) (by rwa [Q.map_rel_iff])
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · by_cases hu1 : u = u₁
        · rw [hu1, hsq.2.1, ih₁.1 u₁ (by simp [g₁, hu₁₂, hg₁])]
        · by_cases hu2 : u = u₂
          · rw [hu2, hsq.2.2, ih₂.1 u₂ (by simp [g₂, hu₁₂.symm, hg₂])]
          · rw [hsq.1 (eα u.1.1) (hne_img hu1) (hne_img hu2),
              ih₀.1 u (by simp [g₀, hu1, hu2, hu])]
      · have hu1 : u ≠ u₁ := fun h ↦ by simp [h, hg₁] at hu
        have hu2 : u ≠ u₂ := fun h ↦ by simp [h, hg₂] at hu
        rw [hsq.1 (eα u.1.1) (hne_img hu1) (hne_img hu2), ih₀.2.1 u (by simp [g₀, hu1, hu2, hu])]
      · rw [hsq.1 v (hv u₁).symm (hv u₂).symm, ih₀.2.2 v hv]

private lemma partition_eq_of_refines_of_ncard_eq {α : Type*} [Finite α]
    {P Q : Set (Set α)} (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    (hcard : P.ncard = Q.ncard) (href : ∀ S ∈ P, ∃ T ∈ Q, S ⊆ T) : P = Q := by
  classical
  have hP_fin : P.Finite := Set.toFinite P
  have hmatch : ∀ T : Q, ∃ S : P, (S : Set α) ⊆ (T : Set α) ∧ (S : Set α).Nonempty := by
    rintro ⟨T, hT⟩
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr fun h ↦ hQ.1 (h ▸ hT)
    obtain ⟨S, ⟨hS, hxS⟩, _⟩ := hP.2 x
    obtain ⟨T', hT', hsub⟩ := href S hS
    have hTeq : T = T' := (hQ.2 x).unique ⟨hT, hx⟩ ⟨hT', hsub hxS⟩
    subst hTeq
    exact ⟨⟨S, hS⟩, hsub, ⟨x, hxS⟩⟩
  let φ : Q → P := fun T ↦ (hmatch T).choose
  have hφ_inj : Function.Injective φ := by
    intro T₁ T₂ heq
    obtain ⟨hsub₁, x, hx₁⟩ := (hmatch T₁).choose_spec
    have hx₂ : x ∈ (φ T₂ : Set α) := heq ▸ hx₁
    have hsub₂ := (hmatch T₂).choose_spec.1
    exact Subtype.ext ((hQ.2 x).unique ⟨T₁.2, hsub₁ hx₁⟩ ⟨T₂.2, hsub₂ hx₂⟩)
  have hrange_eq : Set.range (fun T : Q ↦ (φ T : Set α)) = P := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ hP_fin
    · rintro _ ⟨T, rfl⟩; exact (φ T).2
    · rw [← Set.image_univ,
        Set.ncard_image_of_injective _ (fun T₁ T₂ h ↦ hφ_inj (Subtype.ext h)),
        Set.ncard_univ, Nat.card_coe_set_eq, hcard]
  have hS_eq : ∀ T : Q, (φ T : Set α) = T.1 := fun T ↦
    Set.Subset.antisymm (hmatch T).choose_spec.1 fun x hx ↦ by
      obtain ⟨S, ⟨hS, hxS⟩, _⟩ := hP.2 x
      have hS_rng : S ∈ Set.range (fun T' : Q ↦ (φ T' : Set α)) := by rw [hrange_eq]; exact hS
      obtain ⟨T', hT'⟩ := hS_rng
      dsimp only at hT'
      have hxS' : x ∈ (φ T' : Set α) := by rw [hT']; exact hxS
      have hxT' : x ∈ T'.1 := (hmatch T').choose_spec.1 hxS'
      have heqT : T = T' := Subtype.ext ((hQ.2 x).unique ⟨T.2, hx⟩ ⟨T'.2, hxT'⟩)
      rw [heqT]; exact hxS'
  ext S
  rw [← hrange_eq]
  constructor
  · rintro ⟨T, rfl⟩; dsimp only; rw [hS_eq T]; exact T.2
  · intro hS; exact ⟨⟨S, hS⟩, hS_eq ⟨S, hS⟩⟩

/-- Partition extraction (`lem:extract-partition`), uniqueness direction: any candidate partition
satisfying Algorithm 2 at a link `k`-coloring `α` must equal
`restrictedCompPartition hk hα comp`. -/
theorem isValidAlg2Partition_recoloringGraph_iff [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp)
    (P : Set (Set ↥comp)) :
    IsValidAlg2Partition (G.recoloringGraph (Fin k)) α comp s P ↔
      P = restrictedCompPartition hk hα comp := by
  classical
  constructor
  · intro hP
    rw [isValidAlg2Partition_def] at hP
    rcases hP with ⟨hPart, hCard, hExtAnt⟩
    let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
    let c := eα.connectedComponentEquiv comp
    let _ : Nonempty V := ⟨eα comp.out⟩
    have href : ∀ S ∈ P, ∃ T ∈ restrictedCompPartition hk hα comp, S ⊆ T := by
      intro S hS
      obtain ⟨Q, hExt, hAnt⟩ := hExtAnt S hS
      rw [isConsistentHypercubeAntipode_def] at hAnt
      rcases hAnt with ⟨hLink, comp', s', hret⟩
      have hα'_link : IsLinkColoring (Q (fun _ ↦ true)) :=
        (isAbstractLinkVertex_iff_isLinkColoring hk _).mp hLink
      have hs'_free := validColorSelection_const_freeColor hk hα'_link s'
      let eα' := reconstructedGraphAt_iso_of_isLinkColoring hk hα'_link
      let b := validColorSelectionColor s'
      have hmono : ∀ u : S, α (eα u.1.1) = b := by
        intro u
        let f : S → Bool := fun w ↦ if w = u then false else true
        have hfu : f u = false := ite_eq_left rfl
        have hother : ∀ w : S, w ≠ u → f w = true := fun w hw ↦ ite_eq_right hw
        obtain ⟨u', hu'⟩ := hret u f hfu hother
        have heval_f := hypercubeExtension_eval hk hα hExt f
        have heval_t := hypercubeExtension_eval hk hα hExt (fun _ ↦ true)
        have hne_anti : Q f (eα u.1.1) ≠ Q (fun _ ↦ true) (eα u.1.1) := by
          rw [heval_f.2.1 u hfu, heval_t.1 u rfl]
          intro heq
          have hu_c : eα u.1.1 ∈ c :=
            ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.1.2
          exact (validColorSelection_const_freeColor hk hα s).1
            (mem_compColorImage.mpr ⟨eα u.1.1, hu_c, heq⟩)
        have hv_eq : eα u.1.1 = eα' u'.1 := by
          by_contra hne
          exact hne_anti (hu'.symm ▸ (hs'_free.2 u').2 (eα u.1.1) hne)
        rw [← heval_f.2.1 u hfu, hu', hv_eq]
        exact (hs'_free.2 u').1
      obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr fun h ↦ hPart.1 (h ▸ hS)
      have hu₀_c : eα u₀.1 ∈ c :=
        ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u₀.2
      have hb_img : b ∈ compColorImage α c :=
        mem_compColorImage.mpr ⟨eα u₀.1, hu₀_c, hmono ⟨u₀, hu₀⟩⟩
      refine ⟨{w : ↥comp | α (eα w.1) = b},
        (mem_restrictedCompPartition_iff_color hk hα comp).mpr ⟨b, hb_img, rfl⟩,
        fun u hu ↦ hmono ⟨u, hu⟩⟩
    have hCard_eq : P.ncard = (restrictedCompPartition hk hα comp).ncard :=
      Nat.cast_injective (hCard.trans (restrictedCompPartition_ncard hk hα comp).symm)
    exact partition_eq_of_refines_of_ncard_eq hPart
      (restrictedCompPartition_isPartition hk hα comp) hCard_eq href
  · rintro rfl
    exact restrictedCompPartition_isValidAlg2Partition hk hα comp s

/-- Existence and uniqueness of the valid Algorithm 2 partition for any link `k`-coloring `α`,
reconstructed component `comp`, and valid color selection `s`. -/
theorem existsUnique_isValidAlg2Partition [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp) :
    ∃! P : Set (Set ↥comp), IsValidAlg2Partition (G.recoloringGraph (Fin k)) α comp s P :=
  ⟨restrictedCompPartition hk hα comp,
    restrictedCompPartition_isValidAlg2Partition hk hα comp s,
    fun _ hP ↦ (isValidAlg2Partition_recoloringGraph_iff hk hα comp s _).mp hP⟩

end ExtractPartitionUniqueness

section PawWalkthrough

/-- `pawGraph` has chromatic number strictly less than `4`. -/
theorem pawGraph_chromaticNumber_lt_four : pawGraph.chromaticNumber < (4 : ℕ∞) := by
  rw [pawGraph_chromaticNumber]
  exact Nat.cast_lt.mpr (by decide)

private lemma pawAlpha_color3_notMem :
    (3 : Fin 4) ∉ compColorImage pawAlpha pawComp := by
  rw [mem_compColorImage]
  rintro ⟨v, _, hv⟩
  fin_cases v <;> simp at hv

/-- The unique connected component of `reconstructedGraphAt (pawGraph.recoloringGraph (Fin 4))
pawAlpha`. -/
noncomputable def pawReconComp :
    (reconstructedGraphAt (pawGraph.recoloringGraph (Fin 4)) pawAlpha).ConnectedComponent :=
  (reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
    pawAlpha_isLinkColoring).connectedComponentEquiv.symm pawComp

/-- The vertex in `↥pawReconComp` corresponding to `v : Fin 4` under the reconstruction
isomorphism at `pawAlpha`. -/
noncomputable def pawReconVertex (v : Fin 4) : ↥pawReconComp :=
  ⟨(reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring).symm v,
    ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr (by
      change v ∈ (reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
        pawAlpha_isLinkColoring).connectedComponentEquiv pawReconComp
      simp only [pawReconComp, Equiv.apply_symm_apply]
      exact pawGraph_mem_comp v)⟩

private lemma pawReconVertex_iso (v : Fin 4) :
    reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring (pawReconVertex v).1 = v :=
  (reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
    pawAlpha_isLinkColoring).apply_symm_apply v

private lemma pawReconVertex_injective : Function.Injective pawReconVertex := fun _ _ h ↦ by
  have := congrArg (fun w : ↥pawReconComp ↦
    reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring w.1) h
  simpa only [pawReconVertex_iso] using this

private lemma pawReconVertex_surjective : Function.Surjective pawReconVertex := fun u ↦
  ⟨reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
    pawAlpha_isLinkColoring u.1, Subtype.ext
    ((reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring).symm_apply_apply u.1)⟩

/-- The valid color selection at `pawAlpha` corresponding to free color `3` (color `4` in
1-based indexing in `fig:paw-partition`). -/
noncomputable def pawColorSel4 :
    ValidColorSelection (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawReconComp :=
  validColorSelectionOfFreeColorLink pawGraph_chromaticNumber_lt_four pawAlpha_isLinkColoring
    pawReconComp 3 (by
      simpa only [pawReconComp, Equiv.apply_symm_apply] using pawAlpha_color3_notMem)

private lemma pawColorSel4_color : validColorSelectionColor pawColorSel4 = 3 :=
  validColorSelectionOfFreeColorLink_color pawGraph_chromaticNumber_lt_four
    pawAlpha_isLinkColoring pawReconComp 3 _

/-- The valid partition `{{v₁, v₄}, {v₂}, {v₃}}` (`{0, 3}, {1}, {2}`) in `fig:paw-partition`. -/
noncomputable def pawValidPartition : Set (Set ↥pawReconComp) :=
  {{pawReconVertex 0, pawReconVertex 3}, {pawReconVertex 1}, {pawReconVertex 2}}

/-- The candidate partition `{{v₂, v₃}, {v₁}, {v₄}}` (`{1, 2}, {0}, {3}`) in `fig:paw-partition`
that fails Step 4 (`IsHypercubeExtension`). -/
noncomputable def pawBadPartitionAdj : Set (Set ↥pawReconComp) :=
  {{pawReconVertex 1, pawReconVertex 2}, {pawReconVertex 0}, {pawReconVertex 3}}

/-- The candidate partition `{{v₁, v₃}, {v₂}, {v₄}}` (`{0, 2}, {1}, {3}`) in `fig:paw-partition`
that survives Step 4 yet fails Step 5 (`IsConsistentHypercubeAntipode`). -/
noncomputable def pawBadPartitionAntipode : Set (Set ↥pawReconComp) :=
  {{pawReconVertex 0, pawReconVertex 2}, {pawReconVertex 1}, {pawReconVertex 3}}

/-- Antipodal coloring `β_G = 4241` (`![3, 1, 3, 0]`) for part `{v₁, v₃}` in `fig:paw-partition`.
-/
def pawBetaAntipode : pawGraph.Coloring (Fin 4) :=
  Coloring.mk ![3, 1, 3, 0] fun {u v} hadj huv ↦ by
    rw [pawGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp_all

/-- Antipodal coloring `γ_G = 1234` (`![0, 1, 2, 3]`) for part `{v₄}` in `fig:paw-partition`. -/
def pawGammaAntipode : pawGraph.Coloring (Fin 4) :=
  Coloring.mk ![0, 1, 2, 3] fun {u v} hadj huv ↦ by
    rw [pawGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp_all

@[simp]
theorem pawBetaAntipode_apply (v : Fin 4) : pawBetaAntipode v = ![3, 1, 3, 0] v := by rfl

@[simp]
theorem pawGammaAntipode_apply (v : Fin 4) : pawGammaAntipode v = ![0, 1, 2, 3] v := by rfl

private lemma pawComp_chromaticNumber_eq_three :
    pawComp.toSimpleGraph.chromaticNumber = 3 := by
  have hEq := SimpleGraph.chromaticNumber_eq_iSup_connectedComponent pawGraph
  rw [pawGraph_chromaticNumber] at hEq
  let uinst : Unique pawGraph.ConnectedComponent := ⟨⟨pawComp⟩, fun c ↦ by
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact pawGraph_mem_comp v⟩
  rw [iSup_unique] at hEq
  exact hEq.symm

theorem pawBetaAntipode_isAbstractLinkVertex :
    IsAbstractLinkVertex (pawGraph.recoloringGraph (Fin 4)) pawBetaAntipode := by
  have hlink : IsLinkColoring pawBetaAntipode := by
    rw [isLinkColoring_iff]
    intro c
    obtain rfl : c = pawComp := by obtain ⟨v, rfl⟩ := c.exists_rep; exact pawGraph_mem_comp v
    have himg : compColorImage pawBetaAntipode pawComp = ({0, 1, 3} : Finset (Fin 4)) := by
      ext a
      simp only [mem_compColorImage, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨v, _, rfl⟩; fin_cases v <;> simp
      · rintro (rfl | rfl | rfl)
        exacts [⟨3, pawGraph_mem_comp 3, by simp⟩, ⟨1, pawGraph_mem_comp 1, by simp⟩,
          ⟨0, pawGraph_mem_comp 0, by simp⟩]
    rw [himg, pawComp_chromaticNumber_eq_three]
    decide
  exact (isAbstractLinkVertex_iff_isLinkColoring pawGraph_chromaticNumber_lt_four _).mpr hlink

theorem pawGammaAntipode_not_isAbstractLinkVertex :
    ¬ IsAbstractLinkVertex (pawGraph.recoloringGraph (Fin 4)) pawGammaAntipode := by
  rw [isAbstractLinkVertex_iff_isLinkColoring pawGraph_chromaticNumber_lt_four]
  intro hlink
  have hc := isLinkColoring_iff.mp hlink pawComp
  have himg : compColorImage pawGammaAntipode pawComp = ({0, 1, 2, 3} : Finset (Fin 4)) := by
    ext a
    simp only [mem_compColorImage, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, _, rfl⟩; fin_cases v <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, pawGraph_mem_comp 0, by simp⟩, ⟨1, pawGraph_mem_comp 1, by simp⟩,
        ⟨2, pawGraph_mem_comp 2, by simp⟩, ⟨3, pawGraph_mem_comp 3, by simp⟩]
  rw [himg, pawComp_chromaticNumber_eq_three] at hc
  revert hc
  decide

/-- Positive Algorithm 2 walkthrough (`fig:paw-partition`): `{{v₁, v₄}, {v₂}, {v₃}}` equals the
restricted component partition and satisfies `IsValidAlg2Partition`. -/
theorem pawValidPartition_isValid :
    pawValidPartition =
      restrictedCompPartition pawGraph_chromaticNumber_lt_four pawAlpha_isLinkColoring
        pawReconComp ∧
    IsValidAlg2Partition (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawReconComp pawColorSel4
      pawValidPartition := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
    pawAlpha_isLinkColoring
  have hmem_c : ∀ v : Fin 4, v ∈ eα.connectedComponentEquiv pawReconComp := fun v ↦ by
    dsimp only [eα, pawReconComp]; rw [Equiv.apply_symm_apply]; exact pawGraph_mem_comp v
  have hpt : ∀ (a : Fin 4) (S : Set ↥pawReconComp),
      (∀ v : Fin 4, pawReconVertex v ∈ S ↔ pawAlpha v = a) →
      S = {u : ↥pawReconComp | pawAlpha (eα u.1) = a} := by
    intro a S hS
    ext u
    obtain ⟨v, rfl⟩ := pawReconVertex_surjective u
    change pawReconVertex v ∈ S ↔ pawAlpha (eα (pawReconVertex v).1) = a
    dsimp only [eα]; rw [pawReconVertex_iso]; exact hS v
  have heq : pawValidPartition =
      restrictedCompPartition pawGraph_chromaticNumber_lt_four pawAlpha_isLinkColoring
        pawReconComp := by
    ext S
    rw [mem_restrictedCompPartition_iff_color]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, mem_compColorImage.mpr ⟨0, hmem_c 0, by simp⟩,
          hpt 0 {pawReconVertex 0, pawReconVertex 3}
            fun v ↦ by fin_cases v <;> simp [pawReconVertex_injective.eq_iff]⟩
      · exact ⟨1, mem_compColorImage.mpr ⟨1, hmem_c 1, by simp⟩,
          hpt 1 {pawReconVertex 1}
            fun v ↦ by fin_cases v <;> simp [pawReconVertex_injective.eq_iff]⟩
      · exact ⟨2, mem_compColorImage.mpr ⟨2, hmem_c 2, by simp⟩,
          hpt 2 {pawReconVertex 2}
            fun v ↦ by fin_cases v <;> simp [pawReconVertex_injective.eq_iff]⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by
        obtain ⟨v, _, rfl⟩ := mem_compColorImage.mp ha
        fin_cases v <;> simp
      rcases ha' with rfl | rfl | rfl
      · exact Or.inl (hpt 0 {pawReconVertex 0, pawReconVertex 3}
          fun v ↦ by fin_cases v <;> simp [pawReconVertex_injective.eq_iff]).symm
      · exact Or.inr (Or.inl (hpt 1 {pawReconVertex 1}
          fun v ↦ by fin_cases v <;> simp [pawReconVertex_injective.eq_iff]).symm)
      · exact Or.inr (Or.inr (hpt 2 {pawReconVertex 2}
          fun v ↦ by fin_cases v <;> simp [pawReconVertex_injective.eq_iff]).symm)
  refine ⟨heq, heq ▸ restrictedCompPartition_isValidAlg2Partition
    pawGraph_chromaticNumber_lt_four pawAlpha_isLinkColoring pawReconComp pawColorSel4⟩

private lemma paw_partition_three_helper {a b c d : Fin 4}
    (hsurj : ∀ v : Fin 4, v = a ∨ v = b ∨ v = c ∨ v = d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let P : Set (Set ↥pawReconComp) :=
      {{pawReconVertex a, pawReconVertex b}, {pawReconVertex c}, {pawReconVertex d}}
    Setoid.IsPartition P ∧ (P.ncard : ℕ∞) = pawReconComp.toSimpleGraph.chromaticNumber := by
  classical
  intro P
  have hpair : ∀ {x y z : Fin 4}, x ≠ z → y ≠ z →
      Disjoint ({pawReconVertex x, pawReconVertex y} : Set ↥pawReconComp) {pawReconVertex z} :=
    fun hxz hyz ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rcases Set.mem_singleton_iff.mp hw₂ with rfl
      rcases hw₁ with h | h
      · exact hxz (pawReconVertex_injective h.symm)
      · exact hyz (pawReconVertex_injective h.symm)
  have h23 : Disjoint ({pawReconVertex c} : Set ↥pawReconComp) {pawReconVertex d} :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hcd (pawReconVertex_injective
      ((Set.mem_singleton_iff.mp hx₁).symm.trans (Set.mem_singleton_iff.mp hx₂)))
  have hPart : Setoid.IsPartition P := by
    refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
    · rintro S₁ (rfl | rfl | rfl) S₂ (rfl | rfl | rfl) hne <;>
        first
        | exact absurd rfl hne | exact hpair hac hbc | exact (hpair hac hbc).symm
        | exact hpair had hbd | exact (hpair had hbd).symm | exact h23 | exact h23.symm
    · intro u
      obtain ⟨v, rfl⟩ := pawReconVertex_surjective u
      rcases hsurj v with hv | hv | hv | hv <;> rw [hv]
      exacts [⟨{pawReconVertex a, pawReconVertex b}, Or.inl rfl, Or.inl rfl⟩,
        ⟨{pawReconVertex a, pawReconVertex b}, Or.inl rfl, Or.inr rfl⟩,
        ⟨{pawReconVertex c}, Or.inr (Or.inl rfl), rfl⟩,
        ⟨{pawReconVertex d}, Or.inr (Or.inr rfl), rfl⟩]
    · rintro (h | h | h)
      exacts [(Set.insert_nonempty _ _).ne_empty h.symm,
        (Set.singleton_nonempty _).ne_empty h.symm, (Set.singleton_nonempty _).ne_empty h.symm]
  have hne1 : ({pawReconVertex a, pawReconVertex b} : Set ↥pawReconComp) ≠ {pawReconVertex c} :=
    fun h ↦ hac (pawReconVertex_injective (Set.mem_singleton_iff.mp (h ▸ Set.mem_insert _ _)))
  have hne2 : ({pawReconVertex a, pawReconVertex b} : Set ↥pawReconComp) ≠ {pawReconVertex d} :=
    fun h ↦ had (pawReconVertex_injective (Set.mem_singleton_iff.mp (h ▸ Set.mem_insert _ _)))
  have hne3 : ({pawReconVertex c} : Set ↥pawReconComp) ≠ {pawReconVertex d} :=
    fun h ↦ hcd (pawReconVertex_injective (Set.mem_singleton_iff.mp (h ▸ Set.mem_singleton _)))
  have hncard : P.ncard = 3 := by
    dsimp [P]
    rw [Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
      Set.ncard_insert_of_notMem (by simp [hne3]), Set.ncard_singleton]
  have hchr : pawReconComp.toSimpleGraph.chromaticNumber = 3 := by
    let eα := reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring
    have hcongr : pawReconComp.toSimpleGraph ≃g pawComp.toSimpleGraph := by
      have hc : eα.connectedComponentEquiv pawReconComp = pawComp := by
        dsimp only [eα, pawReconComp]; exact Equiv.apply_symm_apply _ _
      rw [← hc]
      exact eα.induce ⟨fun _ hv ↦ ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hv,
        eα.injective.injOn, fun w hw ↦ ⟨eα.symm w,
          ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hw, eα.apply_symm_apply w⟩⟩
    rw [chromaticNumber_congr hcongr, pawComp_chromaticNumber_eq_three]
  exact ⟨hPart, by rw [hncard, hchr]; rfl⟩

private lemma paw_hypercube_ext_of_indep {S : Set ↥pawReconComp}
    (hindep : ∀ u u' : S,
      ¬ pawGraph.Adj (reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
          pawAlpha_isLinkColoring u.1.1)
        (reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
          pawAlpha_isLinkColoring u'.1.1)) :
    ∃ Q : indexedHypercubeGraph S ↪g pawGraph.recoloringGraph (Fin 4),
      IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4 S Q := by
  have ha3 : validColorSelectionColor pawColorSel4 ∉
      compColorImage pawAlpha
        ((reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
          pawAlpha_isLinkColoring).connectedComponentEquiv pawReconComp) := by
    rw [pawColorSel4_color]; dsimp only [pawReconComp]; rw [Equiv.apply_symm_apply]
    exact pawAlpha_color3_notMem
  exact ⟨hypercubeOfColorClassAux pawGraph_chromaticNumber_lt_four pawAlpha_isLinkColoring
      hindep ha3,
    hypercubeOfColorClassAux_isHypercubeExtension pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring pawColorSel4 hindep ha3⟩

/-- Negative Algorithm 2 walkthrough (`fig:paw-partition`), first bad partition
`{{v₂, v₃}, {v₁}, {v₄}}`: it is a valid `3`-part partition of `pawReconComp`, yet Step 4
(`IsHypercubeExtension`) fails on part `{v₂, v₃}` because `v₂` and `v₃` are adjacent in
`pawGraph`. -/
theorem pawBadPartitionAdj_fails_step4 :
    Setoid.IsPartition pawBadPartitionAdj ∧
    (pawBadPartitionAdj.ncard : ℕ∞) = pawReconComp.toSimpleGraph.chromaticNumber ∧
    (¬ ∃ Q : indexedHypercubeGraph
          ({pawReconVertex 1, pawReconVertex 2} : Set ↥pawReconComp) ↪g
          pawGraph.recoloringGraph (Fin 4),
        IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4
          {pawReconVertex 1, pawReconVertex 2} Q) ∧
    ¬ IsValidAlg2Partition (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawReconComp pawColorSel4
      pawBadPartitionAdj := by
  have hthree := paw_partition_three_helper (a := 1) (b := 2) (c := 0) (d := 3)
    (fun v ↦ by fin_cases v <;> tauto) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hno_ext : ¬ ∃ Q : indexedHypercubeGraph
      ({pawReconVertex 1, pawReconVertex 2} : Set ↥pawReconComp) ↪g
        pawGraph.recoloringGraph (Fin 4),
      IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4
        {pawReconVertex 1, pawReconVertex 2} Q := by
    rintro ⟨Q, hExt⟩
    have heval := hypercubeExtension_eval pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring hExt (fun _ ↦ true)
    have h1 := heval.1 ⟨pawReconVertex 1, Or.inl rfl⟩ rfl
    have h2 := heval.1 ⟨pawReconVertex 2, Or.inr rfl⟩ rfl
    rw [pawReconVertex_iso 1, pawColorSel4_color] at h1
    rw [pawReconVertex_iso 2, pawColorSel4_color] at h2
    exact (Q (fun _ ↦ true)).valid (by rw [pawGraph_adj]; decide) (h1.trans h2.symm)
  refine ⟨hthree.1, hthree.2, hno_ext, ?_⟩
  rw [isValidAlg2Partition_def]
  rintro ⟨_, _, hall⟩
  obtain ⟨Q, hExt, _⟩ := hall {pawReconVertex 1, pawReconVertex 2} (Or.inl rfl)
  exact hno_ext ⟨Q, hExt⟩

/-- Negative Algorithm 2 walkthrough (`fig:paw-partition`), second bad partition
`{{v₁, v₃}, {v₂}, {v₄}}`: every part survives Step 4 (`IsHypercubeExtension`), yet Step 5
(`IsConsistentHypercubeAntipode`) fails both on `{v₄}` (antipode `γ = 1234` is not an abstract
link vertex) and on `{v₁, v₃}` (antipode `β = 4241` is an abstract link vertex, yet its return
neighbors use distinct colors `0 ≠ 2`). -/
theorem pawBadPartitionAntipode_fails_step5 :
    Setoid.IsPartition pawBadPartitionAntipode ∧
    (pawBadPartitionAntipode.ncard : ℕ∞) = pawReconComp.toSimpleGraph.chromaticNumber ∧
    (∀ S ∈ pawBadPartitionAntipode,
      ∃ Q : indexedHypercubeGraph S ↪g pawGraph.recoloringGraph (Fin 4),
        IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4 S Q) ∧
    (∀ Q : indexedHypercubeGraph ({pawReconVertex 3} : Set ↥pawReconComp) ↪g
        pawGraph.recoloringGraph (Fin 4),
      IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4
        {pawReconVertex 3} Q →
      Q (fun _ ↦ true) = pawGammaAntipode ∧
        ¬ IsConsistentHypercubeAntipode (pawGraph.recoloringGraph (Fin 4)) Q) ∧
    (∀ Q : indexedHypercubeGraph ({pawReconVertex 0, pawReconVertex 2} : Set ↥pawReconComp) ↪g
        pawGraph.recoloringGraph (Fin 4),
      IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4
        {pawReconVertex 0, pawReconVertex 2} Q →
      Q (fun _ ↦ true) = pawBetaAntipode ∧
        ¬ IsConsistentHypercubeAntipode (pawGraph.recoloringGraph (Fin 4)) Q) ∧
    ¬ IsValidAlg2Partition (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawReconComp pawColorSel4
      pawBadPartitionAntipode := by
  classical
  have hthree := paw_partition_three_helper (a := 0) (b := 2) (c := 1) (d := 3)
    (fun v ↦ by fin_cases v <;> tauto) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hstep4 : ∀ S ∈ pawBadPartitionAntipode,
      ∃ Q : indexedHypercubeGraph S ↪g pawGraph.recoloringGraph (Fin 4),
        IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4 S Q := by
    rintro S (rfl | rfl | rfl)
    · refine paw_hypercube_ext_of_indep ?_
      rintro ⟨u, (rfl | rfl)⟩ ⟨u', (rfl | rfl)⟩ hadj <;> simp only [pawReconVertex_iso] at hadj <;>
        rw [pawGraph_adj] at hadj <;> revert hadj <;> decide
    · have hpart := pawValidPartition_isValid.2
      rw [isValidAlg2Partition_def] at hpart
      obtain ⟨Q, hExt, _⟩ := hpart.2.2 {pawReconVertex 1} (Or.inr (Or.inl rfl))
      exact ⟨Q, hExt⟩
    · refine paw_hypercube_ext_of_indep ?_
      rintro ⟨u, rfl⟩ ⟨u', rfl⟩ hadj
      exact pawGraph.ne_of_adj hadj rfl
  have hS3_fail : ∀ Q : indexedHypercubeGraph ({pawReconVertex 3} : Set ↥pawReconComp) ↪g
        pawGraph.recoloringGraph (Fin 4),
      IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4
        {pawReconVertex 3} Q →
      Q (fun _ ↦ true) = pawGammaAntipode ∧
        ¬ IsConsistentHypercubeAntipode (pawGraph.recoloringGraph (Fin 4)) Q := by
    intro Q hExt
    have heval := hypercubeExtension_eval pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring hExt (fun _ ↦ true)
    have hne3 : ∀ v : Fin 4, v ≠ 3 → ∀ u : ({pawReconVertex 3} : Set ↥pawReconComp),
        reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
          pawAlpha_isLinkColoring u.1.1 ≠ v := by
      rintro v hv ⟨_, rfl⟩; rw [pawReconVertex_iso]; exact hv.symm
    have hQ : Q (fun _ ↦ true) = pawGammaAntipode := DFunLike.ext _ _ fun v ↦ by
      fin_cases v <;> dsimp
      · exact (heval.2.2 0 (hne3 0 (by decide))).trans (by simp)
      · exact (heval.2.2 1 (hne3 1 (by decide))).trans (by simp)
      · exact (heval.2.2 2 (hne3 2 (by decide))).trans (by simp)
      · have h3 := heval.1 ⟨pawReconVertex 3, rfl⟩ rfl
        rw [pawReconVertex_iso 3, pawColorSel4_color] at h3; simpa using h3
    refine ⟨hQ, ?_⟩
    rw [isConsistentHypercubeAntipode_def, hQ]
    rintro ⟨hLink, _⟩
    exact pawGammaAntipode_not_isAbstractLinkVertex hLink
  have hS02_fail :
      ∀ Q : indexedHypercubeGraph ({pawReconVertex 0, pawReconVertex 2} : Set ↥pawReconComp) ↪g
        pawGraph.recoloringGraph (Fin 4),
      IsHypercubeExtension (pawGraph.recoloringGraph (Fin 4)) pawAlpha pawColorSel4
        {pawReconVertex 0, pawReconVertex 2} Q →
      Q (fun _ ↦ true) = pawBetaAntipode ∧
        ¬ IsConsistentHypercubeAntipode (pawGraph.recoloringGraph (Fin 4)) Q := by
    intro Q hExt
    have heval := hypercubeExtension_eval pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring hExt (fun _ ↦ true)
    let u0 : ({pawReconVertex 0, pawReconVertex 2} : Set ↥pawReconComp) :=
      ⟨pawReconVertex 0, Or.inl rfl⟩
    let u2 : ({pawReconVertex 0, pawReconVertex 2} : Set ↥pawReconComp) :=
      ⟨pawReconVertex 2, Or.inr rfl⟩
    have hne02 : ∀ v : Fin 4, v ≠ 0 → v ≠ 2 →
        ∀ u : ({pawReconVertex 0, pawReconVertex 2} : Set ↥pawReconComp),
          reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
            pawAlpha_isLinkColoring u.1.1 ≠ v := by
      rintro v hv0 hv2 ⟨_, (rfl | rfl)⟩ <;> rw [pawReconVertex_iso]
      exacts [hv0.symm, hv2.symm]
    have hQ : Q (fun _ ↦ true) = pawBetaAntipode := DFunLike.ext _ _ fun v ↦ by
      fin_cases v <;> dsimp
      · have h0 := heval.1 u0 rfl
        rw [pawReconVertex_iso 0, pawColorSel4_color] at h0; simpa using h0
      · exact (heval.2.2 1 (hne02 1 (by decide) (by decide))).trans (by simp)
      · have h2 := heval.1 u2 rfl
        rw [pawReconVertex_iso 2, pawColorSel4_color] at h2; simpa using h2
      · exact (heval.2.2 3 (hne02 3 (by decide) (by decide))).trans (by simp)
    refine ⟨hQ, ?_⟩
    rw [isConsistentHypercubeAntipode_def]
    rintro ⟨hLink, comp', s', hret⟩
    have hα'_link : IsLinkColoring (Q (fun _ ↦ true)) :=
      (isAbstractLinkVertex_iff_isLinkColoring pawGraph_chromaticNumber_lt_four _).mp hLink
    have hs'_free := validColorSelection_const_freeColor pawGraph_chromaticNumber_lt_four
      hα'_link s'
    let eα := reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four
      pawAlpha_isLinkColoring
    let eα' := reconstructedGraphAt_iso_of_isLinkColoring pawGraph_chromaticNumber_lt_four hα'_link
    let b := validColorSelectionColor s'
    have hret_val : ∀ u : ({pawReconVertex 0, pawReconVertex 2} : Set ↥pawReconComp),
        pawAlpha (eα u.1.1) = b := by
      intro u
      let f : ({pawReconVertex 0, pawReconVertex 2} : Set ↥pawReconComp) → Bool :=
        fun w ↦ if w = u then false else true
      obtain ⟨u', hu'⟩ := hret u f (ite_eq_left rfl) fun w hw ↦ ite_eq_right hw
      have heval_f := hypercubeExtension_eval pawGraph_chromaticNumber_lt_four
        pawAlpha_isLinkColoring hExt f
      have hne_anti : Q f (eα u.1.1) ≠ Q (fun _ ↦ true) (eα u.1.1) := by
        rw [heval_f.2.1 u (ite_eq_left rfl), hQ]
        rcases u with ⟨u, (rfl | rfl)⟩ <;> dsimp only [eα] <;> rw [pawReconVertex_iso] <;> simp
      have hv_eq : eα u.1.1 = eα' u'.1 :=
        by_contra fun hne ↦ hne_anti (hu'.symm ▸ (hs'_free.2 u').2 _ hne)
      rw [← heval_f.2.1 u (ite_eq_left rfl), hu', hv_eq]
      exact (hs'_free.2 u').1
    have h0 := hret_val u0
    have h2 := hret_val u2
    dsimp only [eα] at h0 h2
    rw [pawReconVertex_iso 0] at h0; rw [pawReconVertex_iso 2] at h2
    have h02 : pawAlpha 0 = pawAlpha 2 := h0.trans h2.symm
    simp at h02
  refine ⟨hthree.1, hthree.2, hstep4, hS3_fail, hS02_fail, ?_⟩
  rw [isValidAlg2Partition_def]
  rintro ⟨_, _, hall⟩
  obtain ⟨Q, hExt, hAnt⟩ := hall {pawReconVertex 3} (Or.inr (Or.inr rfl))
  exact (hS3_fail Q hExt).2 hAnt

end PawWalkthrough

end Papers.arxiv_2504_20978
