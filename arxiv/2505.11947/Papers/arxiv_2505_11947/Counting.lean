module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.TrailCounting
public import Papers.arxiv_2505_11947.ZigZag
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Closed-Form Product Counting and Asymptotics for Support Trees and Support Networks

Exact product formulas for `|𝒯|` (Eq. 2), `|𝒜_N|` (Theorem 9), `|ℬ_N|` (Theorem 11), and `|𝒞_N|`
(Theorem 13), explicit matching bijections for maximal zig-zag trails (Appendix A.1–A.2),
unconditional exponential upper bounds `|𝒜_N| ≤ φ ^ |E(N)|` and `|ℬ_N| ≤ ψ ^ |E(N)|`,
`d`-trail lower bounds, single-trail and bounded-`d` `Θ` asymptotics, and tree support-network
triviality (`arXiv:2505.11947v1`).

## Main declarations

- `IsRootedBinaryPhylogeneticNetwork.card_supportTrees_eq_prod`
- `IsRootedBinaryPhylogeneticNetwork.isAAdmissibleOn_fenceEquivPathMatching`,
  `IsRootedBinaryPhylogeneticNetwork.isAAdmissibleOn_crownEquivCycleMatching`,
  `IsRootedBinaryPhylogeneticNetwork.isBAdmissibleOn_fenceEquivMaximalPathMatching`,
  `IsRootedBinaryPhylogeneticNetwork.isBAdmissibleOn_crownEquivMaximalCycleMatching`
- `IsRootedBinaryPhylogeneticNetwork.card_supportNetworks_eq_prod`,
  `IsRootedBinaryPhylogeneticNetwork.card_supportNetworks_le_goldenRatio_pow`,
  `IsRootedBinaryPhylogeneticNetwork.goldenRatio_pow_le_card_supportNetworks`
- `IsRootedBinaryPhylogeneticNetwork.card_minimalSupportNetworks_eq_prod`,
  `IsRootedBinaryPhylogeneticNetwork.card_minimalSupportNetworks_le_plasticNumber_pow`,
  `IsRootedBinaryPhylogeneticNetwork.plasticNumber_pow_le_card_minimalSupportNetworks`
- `IsRootedBinaryPhylogeneticNetwork.card_minimumSupportNetworks_eq_prod`,
  `card_minimumSupportNetworks_le_minimal`, `card_minimalSupportNetworks_le_support`
- `isTheta_card_supportNetworks_of_bounded_trails`,
  `isTheta_card_minimalSupportNetworks_of_bounded_trails`,
  `IsRootedBinaryPhylogeneticTree.card_supportNetworks_eq_one`

## Source correspondence

- `takatora-counting.tex`:
  - Section 2.2, Eq. `(2)`
  - Section 4, Lemma 8
  - Section 4.1, Theorem 9 (, Eq. `(4)`) & Appendix A.1
  - Section 4.2, Theorem 11 (, Eq. `(6)`) & Appendix A.2
  - Section 4.3, Theorem 13
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function

section CountingFormulas
variable {V : Type*} [Fintype V] {N : Digraph V}

private noncomputable def trailBitSeqEquivSubset (Z : Subdigraph N)
    (e : Fin Z.edgeCount ≃ Z.edgeSet) (P : Set (V × V) → Prop) (Q : (Fin Z.edgeCount → Bool) → Prop)
    (hsub : ∀ {S}, P S → S ⊆ Z.edgeSet)
    (hiff : ∀ b : Fin Z.edgeCount → Bool,
      P ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔ Q b) :
    {S : Finset (V × V) // P (S : Set (V × V))} ≃ {b : Fin Z.edgeCount → Bool // Q b} := by
  classical
  refine
    { toFun := fun S ↦ ⟨(bitSeqEquivEdgeSubset e).symm ⟨S.1, hsub S.2⟩,
        (hiff _).mp (by
          have hcoe : ((bitSeqEquivEdgeSubset e ((bitSeqEquivEdgeSubset e).symm
              ⟨S.1, hsub S.2⟩)).1 : Set (V × V)) = S.1 := by
            simp
          rw [hcoe]
          exact S.2)⟩
      invFun := fun b ↦ ⟨(bitSeqEquivEdgeSubset e b.1).1, (hiff b.1).mpr b.2⟩
      left_inv := fun S ↦ Subtype.ext <| by simp
      right_inv := fun b ↦ Subtype.ext <| (bitSeqEquivEdgeSubset e).left_inv b.1 }

private lemma trailOrdering_of_isFence {Z : Subdigraph N} (hF : IsFence N Z) :
    ∃ e : Fin Z.edgeCount ≃ Z.edgeSet, ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1 :=
  hF.1.prop.2.2

private lemma filter_fence_eq_not_crown
    [dF : DecidablePred (IsFence N)] [dK : DecidablePred (IsCrown N)] :
    @Finset.filter (Subdigraph N) (IsFence N) dF (zigZagDecomp N) =
      @Finset.filter (Subdigraph N) (fun Z ↦ ¬ IsCrown N Z)
        (fun Z ↦ @instDecidableNot _ (dK Z)) (zigZagDecomp N) := by
  ext Z; simp only [Finset.mem_filter, isFence_iff]
  exact ⟨fun ⟨hZ, _, hnC⟩ ↦ ⟨hZ, hnC⟩, fun ⟨hZ, hnC⟩ ↦ ⟨hZ, mem_zigZagDecomp_iff.mp hZ, hnC⟩⟩

private lemma sum_edgeCount_fence_crown_le_arcCount
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let _ := Classical.propDecidable
    (∑ Z ∈ (zigZagDecomp N).filter (IsFence N), (Z.edgeCount - 1)) +
      ∑ Z ∈ (zigZagDecomp N).filter (IsCrown N), (Z.edgeCount + 1) ≤ N.arcCount := by
  classical
  let F := (zigZagDecomp N).filter (IsFence N)
  let K := (zigZagDecomp N).filter (IsCrown N)
  have hsum_F : (∑ Z ∈ F, (Z.edgeCount - 1)) + F.card = ∑ Z ∈ F, Z.edgeCount := by
    calc (∑ Z ∈ F, (Z.edgeCount - 1)) + F.card
        = ∑ Z ∈ F, ((Z.edgeCount - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ Z ∈ F, Z.edgeCount := Finset.sum_congr rfl fun Z hZ ↦
            Nat.sub_add_cancel (Finset.mem_filter.mp hZ).2.one_le_edgeCount
  have hsum_K : ∑ Z ∈ K, (Z.edgeCount + 1) = (∑ Z ∈ K, Z.edgeCount) + K.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_all : (∑ Z ∈ F, Z.edgeCount) + ∑ Z ∈ K, Z.edgeCount = N.arcCount := by
    rw [← hN.sum_edgeCount_zigZagDecomp,
      ← Finset.sum_filter_add_sum_filter_not (zigZagDecomp N) (IsCrown N), add_comm]
    congr 1; dsimp [F]; exact Finset.sum_congr filter_fence_eq_not_crown fun _ _ ↦ rfl
  have hKF : K.card ≤ F.card := hN.card_crowns_le_card_fences
  change (∑ Z ∈ F, (Z.edgeCount - 1)) + ∑ Z ∈ K, (Z.edgeCount + 1) ≤ N.arcCount
  omega

namespace IsRootedBinaryPhylogeneticNetwork

/-! ### 1. Coordinate Sequence Equivalences on Maximal Zig-Zag Trails -/

/-- Coordinate equivalence between `IsAdmissibleOn N Z` and `NFenceTreeSeq` on an `N`-fence. -/
noncomputable def isAdmissibleOnEquivNFenceTreeSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hNf : IsNFence N Z) :
    {S : Finset (V × V) // IsAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // NFenceTreeSeq Z.edgeCount b} := by
  classical
  let e := hNf.2.2.2.choose
  let he0 := hNf.2.2.2.choose_spec.choose_spec.1
  let he1 := hNf.2.2.2.choose_spec.choose_spec.2
  exact trailBitSeqEquivSubset Z e (IsAdmissibleOn N Z) (NFenceTreeSeq Z.edgeCount)
    (fun h ↦ h.subset_edgeSet) fun b ↦ by
      rw [hN.isAdmissibleOn_nFence_iff_bitSeq hNf.1 hNf.2.1 he0 he1 b, nFenceTreeSeq_def]

/-- Coordinate equivalence between `IsAdmissibleOn N Z` and `MFenceTreeSeq` on an `M`-fence. -/
noncomputable def isAdmissibleOnEquivMFenceTreeSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hMf : IsMFence N Z) :
    {S : Finset (V × V) // IsAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // MFenceTreeSeq Z.edgeCount b} := by
  classical
  let e := hMf.2.2.2.choose
  let he0 := hMf.2.2.2.choose_spec.choose_spec.1
  let he1 := hMf.2.2.2.choose_spec.choose_spec.2
  exact trailBitSeqEquivSubset Z e (IsAdmissibleOn N Z) (MFenceTreeSeq Z.edgeCount)
    (fun h ↦ h.subset_edgeSet) fun b ↦ by
      rw [hN.isAdmissibleOn_mFence_iff_bitSeq hMf.1 hMf.2.1 hMf.2.2.1 he0 he1 b,
        mFenceTreeSeq_iff hMf.2.1 hMf.2.2.1]

/-- Coordinate equivalence between `IsAdmissibleOn N Z` and `CrownTreeSeq` on a crown. -/
noncomputable def isAdmissibleOnEquivCrownTreeSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hC : IsCrown N Z) :
    {S : Finset (V × V) // IsAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // CrownTreeSeq Z.edgeCount b} := by
  classical
  let e := hC.2.2.2.choose
  let hcl := hC.2.2.2.choose_spec.choose_spec.1
  let he0 := hC.2.2.2.choose_spec.choose_spec.2.1
  let he1 := hC.2.2.2.choose_spec.choose_spec.2.2
  exact trailBitSeqEquivSubset Z e (IsAdmissibleOn N Z) (CrownTreeSeq Z.edgeCount)
    (fun h ↦ h.subset_edgeSet) fun b ↦ by
      rw [hN.isAdmissibleOn_crown_iff_bitSeq hC hcl he0 he1 b, crownTreeSeq_def]

/-- Coordinate equivalence between `IsAAdmissibleOn N Z` and `FenceASeq` on a fence. -/
noncomputable def isAAdmissibleOnEquivFenceASeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hF : IsFence N Z) :
    {S : Finset (V × V) // IsAAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // FenceASeq Z.edgeCount b} := by
  classical
  let e := (trailOrdering_of_isFence hF).choose
  let hchain := (trailOrdering_of_isFence hF).choose_spec
  exact trailBitSeqEquivSubset Z e (IsAAdmissibleOn N Z) (FenceASeq Z.edgeCount)
    (fun h ↦ h.subset_edgeSet) fun b ↦ by
      rw [hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b, fenceASeq_def]
      exact ⟨fun ⟨h0, hl, hc⟩ ↦ ⟨fun _ ↦ ⟨h0, hl⟩, hc⟩,
        fun ⟨ht, hc⟩ ↦ ⟨(ht hF.one_le_edgeCount).1, (ht hF.one_le_edgeCount).2, hc⟩⟩

/-- Coordinate equivalence between `IsAAdmissibleOn N Z` and `CrownASeq` on a crown. -/
noncomputable def isAAdmissibleOnEquivCrownASeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hC : IsCrown N Z) :
    {S : Finset (V × V) // IsAAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // CrownASeq Z.edgeCount b} := by
  classical
  let e := hC.2.2.2.choose
  let hcl := hC.2.2.2.choose_spec.choose_spec.1
  let he0 := hC.2.2.2.choose_spec.choose_spec.2.1
  let he1 := hC.2.2.2.choose_spec.choose_spec.2.2
  have hchain := chain_of_crownRep hC.2.1 hC.2.2.1 hcl he0 he1
  exact trailBitSeqEquivSubset Z e (IsAAdmissibleOn N Z) (CrownASeq Z.edgeCount)
    (fun h ↦ h.subset_edgeSet) fun b ↦ by
      rw [hN.isAAdmissibleOn_crown_iff_bitSeq hC e hchain b, crownASeq_def]

/-- Coordinate equivalence between `IsBAdmissibleOn N Z` and `FenceBSeq` on a fence. -/
noncomputable def isBAdmissibleOnEquivFenceBSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hF : IsFence N Z) :
    {S : Finset (V × V) // IsBAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // FenceBSeq Z.edgeCount b} := by
  classical
  let e := (trailOrdering_of_isFence hF).choose
  let hchain := (trailOrdering_of_isFence hF).choose_spec
  exact trailBitSeqEquivSubset Z e (IsBAdmissibleOn N Z) (FenceBSeq Z.edgeCount)
    (fun h ↦ h.isAAdmissibleOn.subset_edgeSet) fun b ↦ by
      rw [isBAdmissibleOn_iff_bitSeq e b, fenceBSeq_def, minimal_iff, minimal_iff]
      simp_rw [hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain, fenceASeq_def]
      exact and_congr
        ⟨fun ⟨h0, hl, hc⟩ ↦ ⟨fun _ ↦ ⟨h0, hl⟩, hc⟩,
          fun ⟨ht, hc⟩ ↦ ⟨(ht hF.one_le_edgeCount).1, (ht hF.one_le_edgeCount).2, hc⟩⟩
        ⟨fun h b' ⟨ht, hc⟩ hle ↦
          h ⟨(ht hF.one_le_edgeCount).1, (ht hF.one_le_edgeCount).2, hc⟩ hle,
          fun h b' ⟨h0, hl, hc⟩ hle ↦ h ⟨fun _ ↦ ⟨h0, hl⟩, hc⟩ hle⟩

/-- Coordinate equivalence between `IsBAdmissibleOn N Z` and `CrownBSeq` on a crown. -/
noncomputable def isBAdmissibleOnEquivCrownBSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hC : IsCrown N Z) :
    {S : Finset (V × V) // IsBAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // CrownBSeq Z.edgeCount b} := by
  classical
  let e := hC.2.2.2.choose
  let hcl := hC.2.2.2.choose_spec.choose_spec.1
  let he0 := hC.2.2.2.choose_spec.choose_spec.2.1
  let he1 := hC.2.2.2.choose_spec.choose_spec.2.2
  have hchain := chain_of_crownRep hC.2.1 hC.2.2.1 hcl he0 he1
  exact trailBitSeqEquivSubset Z e (IsBAdmissibleOn N Z) (CrownBSeq Z.edgeCount)
    (fun h ↦ h.isAAdmissibleOn.subset_edgeSet) fun b ↦ by
      rw [isBAdmissibleOn_iff_bitSeq e b, crownBSeq_def, minimal_iff, minimal_iff]
      simp_rw [hN.isAAdmissibleOn_crown_iff_bitSeq hC e hchain, crownASeq_def]

/-- Coordinate equivalence between `IsCAdmissibleOn N Z` and `FenceCSeq` on a fence. -/
noncomputable def isCAdmissibleOnEquivFenceCSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hF : IsFence N Z) :
    {S : Finset (V × V) // IsCAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // FenceCSeq Z.edgeCount b} := by
  classical
  let e := (trailOrdering_of_isFence hF).choose
  let hchain := (trailOrdering_of_isFence hF).choose_spec
  exact trailBitSeqEquivSubset Z e (IsCAdmissibleOn N Z) (FenceCSeq Z.edgeCount)
    (fun h ↦ h.isAAdmissibleOn.subset_edgeSet) fun b ↦ by
      rw [isCAdmissibleOn_iff_bitSeq e b, fenceCSeq_def]
      simp_rw [hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain, fenceASeq_def, bitWeight_def]
      exact and_congr
        ⟨fun ⟨h0, hl, hc⟩ ↦ ⟨fun _ ↦ ⟨h0, hl⟩, hc⟩,
          fun ⟨ht, hc⟩ ↦ ⟨(ht hF.one_le_edgeCount).1, (ht hF.one_le_edgeCount).2, hc⟩⟩
        ⟨fun h b' ⟨ht, hc⟩ ↦
          h b' ⟨(ht hF.one_le_edgeCount).1, (ht hF.one_le_edgeCount).2, hc⟩,
          fun h b' ⟨h0, hl, hc⟩ ↦ h b' ⟨fun _ ↦ ⟨h0, hl⟩, hc⟩⟩

/-- Coordinate equivalence between `IsCAdmissibleOn N Z` and `CrownCSeq` on a crown. -/
noncomputable def isCAdmissibleOnEquivCrownCSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hC : IsCrown N Z) :
    {S : Finset (V × V) // IsCAdmissibleOn N Z (S : Set (V × V))} ≃
      {b : Fin Z.edgeCount → Bool // CrownCSeq Z.edgeCount b} := by
  classical
  let e := hC.2.2.2.choose
  let hcl := hC.2.2.2.choose_spec.choose_spec.1
  let he0 := hC.2.2.2.choose_spec.choose_spec.2.1
  let he1 := hC.2.2.2.choose_spec.choose_spec.2.2
  have hchain := chain_of_crownRep hC.2.1 hC.2.2.1 hcl he0 he1
  exact trailBitSeqEquivSubset Z e (IsCAdmissibleOn N Z) (CrownCSeq Z.edgeCount)
    (fun h ↦ h.isAAdmissibleOn.subset_edgeSet) fun b ↦ by
      rw [isCAdmissibleOn_iff_bitSeq e b, crownCSeq_def]
      simp_rw [hN.isAAdmissibleOn_crown_iff_bitSeq hC e hchain, crownASeq_def, bitWeight_def]

/-! ### 2. Matching Bijections for Maximal Zig-Zag Trails (Appendix A.1–A.2) -/

/-- Order-reversing bijection between `IsAAdmissibleOn N Z` on a fence of size `3 ≤ Z.edgeCount`
and matchings of the `(Z.edgeCount - 2)`-edge path graph `pathSimpleGraph (Z.edgeCount - 1)`. -/
noncomputable def isAAdmissibleOn_fenceEquivPathMatching
    (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N} (hF : IsFence N Z)
    (hm3 : 3 ≤ Z.edgeCount) :
    {S : Finset (V × V) // IsAAdmissibleOn N Z (S : Set (V × V))} ≃
      {M : (pathSimpleGraph (Z.edgeCount - 1)).Subgraph // M.IsMatching} :=
  (hN.isAAdmissibleOnEquivFenceASeq hF).trans (fenceASeqEquivPathMatching hm3)

/-- Order-reversing bijection between `IsAAdmissibleOn N Z` on a crown and matchings of the
`Z.edgeCount`-edge cycle graph `cycleSimpleGraph Z.edgeCount`. -/
noncomputable def isAAdmissibleOn_crownEquivCycleMatching
    (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N} (hC : IsCrown N Z) :
    {S : Finset (V × V) // IsAAdmissibleOn N Z (S : Set (V × V))} ≃
      {M : (cycleSimpleGraph Z.edgeCount).Subgraph // M.IsMatching} :=
  (hN.isAAdmissibleOnEquivCrownASeq hC).trans (crownASeqEquivCycleMatching hC.2.2.1)

/-- Bijection between `IsBAdmissibleOn N Z` on a fence of size `3 ≤ Z.edgeCount` and maximal
matchings of the `(Z.edgeCount - 2)`-edge path graph `pathSimpleGraph (Z.edgeCount - 1)`. -/
noncomputable def isBAdmissibleOn_fenceEquivMaximalPathMatching
    (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N} (hF : IsFence N Z)
    (hm3 : 3 ≤ Z.edgeCount) :
    {S : Finset (V × V) // IsBAdmissibleOn N Z (S : Set (V × V))} ≃
      {M : (pathSimpleGraph (Z.edgeCount - 1)).Subgraph //
        Maximal SimpleGraph.Subgraph.IsMatching M} :=
  (hN.isBAdmissibleOnEquivFenceBSeq hF).trans (fenceBSeqEquivMaximalPathMatching hm3)

/-- Bijection between `IsBAdmissibleOn N Z` on a crown and maximal matchings of the
`Z.edgeCount`-edge cycle graph `cycleSimpleGraph Z.edgeCount`. -/
noncomputable def isBAdmissibleOn_crownEquivMaximalCycleMatching
    (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N} (hC : IsCrown N Z) :
    {S : Finset (V × V) // IsBAdmissibleOn N Z (S : Set (V × V))} ≃
      {M : (cycleSimpleGraph Z.edgeCount).Subgraph // Maximal SimpleGraph.Subgraph.IsMatching M} :=
  (hN.isBAdmissibleOnEquivCrownBSeq hC).trans (crownBSeqEquivMaximalCycleMatching hC.2.2.1)

/-! ### 3. Coordinate Cardinalities -/

lemma card_isAdmissibleOn_of_mem_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hZ : Z ∈ zigZagDecomp N)
    [DecidablePred (IsWFence N)] [DecidablePred (IsNFence N)] [DecidablePred (IsCrown N)] :
    Nat.card {S : Finset (V × V) // IsAdmissibleOn N Z (S : Set (V × V))} =
      if IsWFence N Z then 0 else if IsNFence N Z then 1
      else if IsCrown N Z then 2 else Z.edgeCount / 2 := by
  classical
  rcases hN.crown_or_mFence_or_nFence_or_wFence hZ with hC | hMf | hNf | hW
  · have hnW : ¬ IsWFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨hC, h⟩
    have hnN : ¬ IsNFence N Z := fun h ↦ hN.disjoint_trail_types.2.1 ⟨hC, h⟩
    simp only [hnW, ↓reduceIte, hnN, hC]
    rw [Nat.card_congr (hN.isAdmissibleOnEquivCrownTreeSeq hC), Nat.card_eq_fintype_card,
      card_crownTreeSeq (by have := hC.2.2.1; omega)]
  · have hnW : ¬ IsWFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.2.1 ⟨hMf, h⟩
    have hnN : ¬ IsNFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.1 ⟨hMf, h⟩
    have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.1 ⟨h, hMf⟩
    simp only [hnW, ↓reduceIte, hnN, hnC]
    rw [Nat.card_congr (hN.isAdmissibleOnEquivMFenceTreeSeq hMf), Nat.card_eq_fintype_card,
      card_mFenceTreeSeq hMf.2.1 hMf.2.2.1]
  · have hnW : ¬ IsWFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.2.2 ⟨hNf, h⟩
    simp only [hnW, ↓reduceIte, hNf]
    rw [Nat.card_congr (hN.isAdmissibleOnEquivNFenceTreeSeq hNf), Nat.card_eq_fintype_card,
      card_nFenceTreeSeq]
  · simp only [hW, ↓reduceIte]
    have : IsEmpty {S : Finset (V × V) // IsAdmissibleOn N Z (S : Set (V × V))} :=
      ⟨fun ⟨S, hS⟩ ↦ hN.not_exists_isAdmissibleOn_of_isWFence hW ⟨(S : Set (V × V)), hS⟩⟩
    exact Nat.card_eq_zero.mpr (.inl ‹_›)

lemma card_isAAdmissibleOn_fence (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hF : IsFence N Z) :
    Nat.card {S : Finset (V × V) // IsAAdmissibleOn N Z (S : Set (V × V))} =
      Nat.fib Z.edgeCount := by
  rw [Nat.card_congr (hN.isAAdmissibleOnEquivFenceASeq hF), Nat.card_eq_fintype_card,
    card_fenceASeq hF.one_le_edgeCount]

lemma card_isAAdmissibleOn_crown (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hC : IsCrown N Z) :
    Nat.card {S : Finset (V × V) // IsAAdmissibleOn N Z (S : Set (V × V))} =
      Nat.lucas Z.edgeCount := by
  rw [Nat.card_congr (hN.isAAdmissibleOnEquivCrownASeq hC), Nat.card_eq_fintype_card,
    card_crownASeq (by have := hC.2.2.1; omega)]

lemma card_isBAdmissibleOn_fence (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hF : IsFence N Z) :
    Nat.card {S : Finset (V × V) // IsBAdmissibleOn N Z (S : Set (V × V))} =
      padovanSeq Z.edgeCount := by
  rw [Nat.card_congr (hN.isBAdmissibleOnEquivFenceBSeq hF), Nat.card_eq_fintype_card,
    card_fenceBSeq hF.one_le_edgeCount]

lemma card_isBAdmissibleOn_crown (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hC : IsCrown N Z) :
    Nat.card {S : Finset (V × V) // IsBAdmissibleOn N Z (S : Set (V × V))} =
      Nat.perrin Z.edgeCount := by
  rw [Nat.card_congr (hN.isBAdmissibleOnEquivCrownBSeq hC), Nat.card_eq_fintype_card,
    card_crownBSeq hC.2.2.1]

lemma card_isCAdmissibleOn_of_mem_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hZ : Z ∈ zigZagDecomp N)
    [DecidablePred (IsCrown N)] [DecidablePred (IsNFence N)] :
    Nat.card {S : Finset (V × V) // IsCAdmissibleOn N Z (S : Set (V × V))} =
      if IsCrown N Z then 2 else if IsNFence N Z then 1 else Z.edgeCount / 2 := by
  classical
  rcases hN.crown_or_mFence_or_nFence_or_wFence hZ with hC | hMf | hNf | hW
  · simp only [hC, ↓reduceIte]
    rw [Nat.card_congr (hN.isCAdmissibleOnEquivCrownCSeq hC), Nat.card_eq_fintype_card,
      card_crownCSeq_of_even hC.2.1 hC.2.2.1]
  · have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.1 ⟨h, hMf⟩
    have hnN : ¬ IsNFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.1 ⟨hMf, h⟩
    simp only [hnC, ↓reduceIte, hnN]
    rw [Nat.card_congr (hN.isCAdmissibleOnEquivFenceCSeq hMf.1), Nat.card_eq_fintype_card,
      card_fenceCSeq_of_even hMf.2.1 hMf.2.2.1]
  · have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.2.1 ⟨h, hNf⟩
    simp only [hnC, ↓reduceIte, hNf]
    rw [Nat.card_congr (hN.isCAdmissibleOnEquivFenceCSeq hNf.1), Nat.card_eq_fintype_card,
      card_fenceCSeq_of_odd hNf.2.1]
  · have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨h, hW⟩
    have hnN : ¬ IsNFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.2.2 ⟨h, hW⟩
    simp only [hnC, ↓reduceIte, hnN]
    rw [Nat.card_congr (hN.isCAdmissibleOnEquivFenceCSeq hW.1), Nat.card_eq_fintype_card,
      card_fenceCSeq_of_even hW.2.1 hW.2.2.1]

/-! ### 4. Product Counting Formulas for `𝒯`, `𝒜_N`, `ℬ_N`, and `𝒞_N` -/

private lemma card_finset_eq_prod_zigZagDecomp
    (s : Finset (Digraph V)) (P : Subdigraph N → Set (V × V) → Prop)
    (e : {G : Digraph V // G ∈ s} ≃
      ∀ Z : zigZagDecomp N, {S : Finset (V × V) // P Z.1 (S : Set (V × V))}) :
    s.card = ∏ Z ∈ zigZagDecomp N, Nat.card {S : Finset (V × V) // P Z (S : Set (V × V))} := by
  classical
  have h1 : s.card = Nat.card {G : Digraph V // G ∈ s} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [h1, Nat.card_congr e, Nat.card_pi,
    Finset.prod_coe_sort (zigZagDecomp N)
      (fun Z ↦ Nat.card {S : Finset (V × V) // P Z (S : Set (V × V))})]

/-- Exact product formula for the number `|𝒯|` of support trees of `N`. -/
theorem card_supportTrees_eq_prod (hN : IsRootedBinaryPhylogeneticNetwork N)
    [DecidablePred (IsWFence N)] [DecidablePred (IsNFence N)] [DecidablePred (IsCrown N)] :
    (supportTrees N).card = ∏ Z ∈ zigZagDecomp N,
      (if IsWFence N Z then 0 else if IsNFence N Z then 1
        else if IsCrown N Z then 2 else Z.edgeCount / 2) := by
  rw [card_finset_eq_prod_zigZagDecomp (supportTrees N) (IsAdmissibleOn N) hN.supportTreesEquivPi]
  exact Finset.prod_congr rfl fun Z hZ ↦ hN.card_isAdmissibleOn_of_mem_zigZagDecomp hZ

/-- Closed-form product formula for the number `|𝒜_N|` of support networks of `N`:
`|𝒜_N| = (∏_{Z_i : fence} F_{|E(Z_i)|}) * (∏_{Z_i : crown} L_{|E(Z_i)|})`. -/
theorem card_supportNetworks_eq_prod (hN : IsRootedBinaryPhylogeneticNetwork N)
    [dF : DecidablePred (IsFence N)] [dK : DecidablePred (IsCrown N)] :
    (supportNetworks N).card =
      (∏ Z ∈ @Finset.filter (Subdigraph N) (IsFence N) dF (zigZagDecomp N),
          Nat.fib Z.edgeCount) *
        (∏ Z ∈ @Finset.filter (Subdigraph N) (IsCrown N) dK (zigZagDecomp N),
          Nat.lucas Z.edgeCount) := by
  rw [card_finset_eq_prod_zigZagDecomp (supportNetworks N) (IsAAdmissibleOn N)
      hN.supportNetworksEquivPi,
    ← Finset.prod_filter_mul_prod_filter_not (zigZagDecomp N) (IsCrown N), mul_comm,
    ← filter_fence_eq_not_crown]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun Z hZ ↦ ?_)
    (Finset.prod_congr rfl fun Z hZ ↦ ?_)
  · exact hN.card_isAAdmissibleOn_fence ((@Finset.mem_filter _ _ dF _ _).mp hZ).2
  · exact hN.card_isAAdmissibleOn_crown ((@Finset.mem_filter _ _ dK _ _).mp hZ).2

/-- Closed-form product formula for the number `|ℬ_N|` of minimal support networks of `N`:
`|ℬ_N| = (∏_{Z_i : fence} P_{|E(Z_i)|}) * (∏_{Z_i : crown} Q_{|E(Z_i)|})`. -/
theorem card_minimalSupportNetworks_eq_prod (hN : IsRootedBinaryPhylogeneticNetwork N)
    [dF : DecidablePred (IsFence N)] [dK : DecidablePred (IsCrown N)] :
    (minimalSupportNetworks N).card =
      (∏ Z ∈ @Finset.filter (Subdigraph N) (IsFence N) dF (zigZagDecomp N),
          padovanSeq Z.edgeCount) *
        (∏ Z ∈ @Finset.filter (Subdigraph N) (IsCrown N) dK (zigZagDecomp N),
          Nat.perrin Z.edgeCount) := by
  rw [card_finset_eq_prod_zigZagDecomp (minimalSupportNetworks N) (IsBAdmissibleOn N)
      hN.minimalSupportNetworksEquivPi,
    ← Finset.prod_filter_mul_prod_filter_not (zigZagDecomp N) (IsCrown N), mul_comm,
    ← filter_fence_eq_not_crown]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun Z hZ ↦ ?_)
    (Finset.prod_congr rfl fun Z hZ ↦ ?_)
  · exact hN.card_isBAdmissibleOn_fence ((@Finset.mem_filter _ _ dF _ _).mp hZ).2
  · exact hN.card_isBAdmissibleOn_crown ((@Finset.mem_filter _ _ dK _ _).mp hZ).2

/-- Closed-form product formula for the number `|𝒞_N|` of minimum support networks of `N`:
`|𝒞_N| = 2 ^ c * ∏_{Z_i ∈ 𝒵_{MW}} (|E(Z_i)| / 2)` where `c` is the number of crowns and
`𝒵_{MW}` is the set of `M`- and `W`-fences in `zigZagDecomp N`. -/
theorem card_minimumSupportNetworks_eq_prod (hN : IsRootedBinaryPhylogeneticNetwork N)
    [dK : DecidablePred (IsCrown N)]
    [dMW : DecidablePred fun Z ↦ IsMFence N Z ∨ IsWFence N Z] :
    (minimumSupportNetworks N).card =
      2 ^ (@Finset.filter (Subdigraph N) (IsCrown N) dK (zigZagDecomp N)).card *
        ∏ Z ∈ @Finset.filter (Subdigraph N) (fun Z ↦ IsMFence N Z ∨ IsWFence N Z)
            dMW (zigZagDecomp N), (Z.edgeCount / 2) := by
  classical
  let K := @Finset.filter (Subdigraph N) (IsCrown N) dK (zigZagDecomp N)
  let MW := @Finset.filter (Subdigraph N) (fun Z ↦ IsMFence N Z ∨ IsWFence N Z) dMW
    (zigZagDecomp N)
  let Nf := (zigZagDecomp N).filter (IsNFence N)
  have hK_MW : Disjoint K MW := Finset.disjoint_left.mpr fun Z hZK hZMW ↦ by
    have hC := ((@Finset.mem_filter _ _ dK _ _).mp hZK).2
    rcases ((@Finset.mem_filter _ _ dMW _ _).mp hZMW).2 with hM | hW
    exacts [hN.disjoint_trail_types.1 ⟨hC, hM⟩, hN.disjoint_trail_types.2.2.1 ⟨hC, hW⟩]
  have hKMW_N : Disjoint (K ∪ MW) Nf := Finset.disjoint_left.mpr fun Z hZ1 hZN ↦ by
    have hNf := (Finset.mem_filter.mp hZN).2
    rcases Finset.mem_union.mp hZ1 with hZK | hZMW
    · exact hN.disjoint_trail_types.2.1 ⟨((@Finset.mem_filter _ _ dK _ _).mp hZK).2, hNf⟩
    · rcases ((@Finset.mem_filter _ _ dMW _ _).mp hZMW).2 with hM | hW
      exacts [hN.disjoint_trail_types.2.2.2.1 ⟨hM, hNf⟩,
        hN.disjoint_trail_types.2.2.2.2.2 ⟨hNf, hW⟩]
  have hunion : (K ∪ MW) ∪ Nf = zigZagDecomp N := by
    ext Z; simp only [K, MW, Nf, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro ((⟨hZ, -⟩ | ⟨hZ, -⟩) | ⟨hZ, -⟩) <;> exact hZ, fun hZ ↦ ?_⟩
    rcases hN.crown_or_mFence_or_nFence_or_wFence hZ with hC | hM | hNf | hW
    · exact .inl (.inl ⟨hZ, hC⟩)
    · exact .inl (.inr ⟨hZ, .inl hM⟩)
    · exact .inr ⟨hZ, hNf⟩
    · exact .inl (.inr ⟨hZ, .inr hW⟩)
  have hprod : (∏ Z ∈ zigZagDecomp N,
        Nat.card {S : Finset (V × V) // IsCAdmissibleOn N Z (S : Set (V × V))}) =
      2 ^ K.card * ∏ Z ∈ MW, (Z.edgeCount / 2) := by
    rw [← hunion, Finset.prod_union hKMW_N, Finset.prod_union hK_MW]
    have hK_prod : (∏ Z ∈ K,
        Nat.card {S : Finset (V × V) // IsCAdmissibleOn N Z (S : Set (V × V))}) = 2 ^ K.card := by
      rw [← Finset.prod_const (b := 2)]
      exact Finset.prod_congr rfl fun Z hZ ↦ by
        obtain ⟨hZ_mem, hC⟩ := (@Finset.mem_filter _ _ dK _ _).mp hZ
        rw [hN.card_isCAdmissibleOn_of_mem_zigZagDecomp hZ_mem]; simp [hC]
    have hMW_prod : (∏ Z ∈ MW,
        Nat.card {S : Finset (V × V) // IsCAdmissibleOn N Z (S : Set (V × V))}) =
        ∏ Z ∈ MW, (Z.edgeCount / 2) := Finset.prod_congr rfl fun Z hZ ↦ by
      obtain ⟨hZ_mem, hMW⟩ := (@Finset.mem_filter _ _ dMW _ _).mp hZ
      rw [hN.card_isCAdmissibleOn_of_mem_zigZagDecomp hZ_mem]
      rcases hMW with hM | hW
      · have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.1 ⟨h, hM⟩
        have hnN : ¬ IsNFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.1 ⟨hM, h⟩
        simp [hnC, hnN]
      · have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨h, hW⟩
        have hnN : ¬ IsNFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.2.2 ⟨h, hW⟩
        simp [hnC, hnN]
    have hNf_prod : (∏ Z ∈ Nf,
        Nat.card {S : Finset (V × V) // IsCAdmissibleOn N Z (S : Set (V × V))}) = 1 :=
      Finset.prod_eq_one fun Z hZ ↦ by
        obtain ⟨hZ_mem, hNf⟩ := Finset.mem_filter.mp hZ
        rw [hN.card_isCAdmissibleOn_of_mem_zigZagDecomp hZ_mem]
        have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.2.1 ⟨h, hNf⟩
        simp [hnC, hNf]
    rw [hK_prod, hMW_prod, hNf_prod, mul_one]
  rw [card_finset_eq_prod_zigZagDecomp (minimumSupportNetworks N) (IsCAdmissibleOn N)
    hN.minimumSupportNetworksEquivPi, hprod]

/-! ### 5. Exponential Upper Bounds and Trail-Count Parameterized Lower Bounds -/

private lemma prod_fence_crown_le_pow (hN : IsRootedBinaryPhylogeneticNetwork N) {base : ℝ}
    (hb : 1 ≤ base) (fF fK : Subdigraph N → ℕ)
    (hfF : ∀ Z, IsFence N Z → (fF Z : ℝ) ≤ base ^ (Z.edgeCount - 1))
    (hfK : ∀ Z, IsCrown N Z → (fK Z : ℝ) ≤ base ^ (Z.edgeCount + 1)) :
    let _ := Classical.propDecidable
    ((∏ Z ∈ (zigZagDecomp N).filter (IsFence N), fF Z : ℕ) : ℝ) *
        ((∏ Z ∈ (zigZagDecomp N).filter (IsCrown N), fK Z : ℕ) : ℝ) ≤
      base ^ N.arcCount := by
  classical
  let F := (zigZagDecomp N).filter (IsFence N)
  let K := (zigZagDecomp N).filter (IsCrown N)
  have hb0 : 0 ≤ base := by linarith
  have hF : (∏ Z ∈ F, (fF Z : ℝ)) ≤ ∏ Z ∈ F, base ^ (Z.edgeCount - 1) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun Z hZ ↦
      hfF Z (Finset.mem_filter.mp hZ).2
  have hK : (∏ Z ∈ K, (fK Z : ℝ)) ≤ ∏ Z ∈ K, base ^ (Z.edgeCount + 1) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun Z hZ ↦
      hfK Z (Finset.mem_filter.mp hZ).2
  calc ((∏ Z ∈ F, fF Z : ℕ) : ℝ) * ((∏ Z ∈ K, fK Z : ℕ) : ℝ)
      = (∏ Z ∈ F, (fF Z : ℝ)) * (∏ Z ∈ K, (fK Z : ℝ)) := by push_cast; rfl
    _ ≤ (∏ Z ∈ F, base ^ (Z.edgeCount - 1)) * (∏ Z ∈ K, base ^ (Z.edgeCount + 1)) :=
        mul_le_mul hF hK (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hb0 _)
    _ = base ^ ((∑ Z ∈ F, (Z.edgeCount - 1)) + ∑ Z ∈ K, (Z.edgeCount + 1)) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add]
    _ ≤ base ^ N.arcCount := pow_le_pow_right₀ hb (sum_edgeCount_fence_crown_le_arcCount hN)

private lemma pow_le_prod_fence_crown (hN : IsRootedBinaryPhylogeneticNetwork N) {base : ℝ}
    (hb_pos : 0 < base) (k : ℕ) (fF fK : Subdigraph N → ℕ)
    (hfF : ∀ Z, IsFence N Z → base ^ Z.edgeCount * base⁻¹ ^ k ≤ (fF Z : ℝ))
    (hfK : ∀ Z, IsCrown N Z → base ^ Z.edgeCount * base⁻¹ ^ k ≤ (fK Z : ℝ)) :
    let _ := Classical.propDecidable
    base ^ N.arcCount * base⁻¹ ^ (k * (zigZagDecomp N).card) ≤
      ((∏ Z ∈ (zigZagDecomp N).filter (IsFence N), fF Z : ℕ) : ℝ) *
        ((∏ Z ∈ (zigZagDecomp N).filter (IsCrown N), fK Z : ℕ) : ℝ) := by
  classical
  let F := (zigZagDecomp N).filter (IsFence N)
  let K := (zigZagDecomp N).filter (IsCrown N)
  have hnn : ∀ Z : Subdigraph N, 0 ≤ base ^ Z.edgeCount * base⁻¹ ^ k :=
    fun Z ↦ mul_nonneg (pow_nonneg hb_pos.le _) (pow_nonneg (inv_nonneg.mpr hb_pos.le) _)
  have hF : (∏ Z ∈ F, base ^ Z.edgeCount * base⁻¹ ^ k) ≤ ∏ Z ∈ F, (fF Z : ℝ) :=
    Finset.prod_le_prod₀ (fun Z _ ↦ hnn Z) fun Z hZ ↦ hfF Z (Finset.mem_filter.mp hZ).2
  have hK : (∏ Z ∈ K, base ^ Z.edgeCount * base⁻¹ ^ k) ≤ ∏ Z ∈ K, (fK Z : ℝ) :=
    Finset.prod_le_prod₀ (fun Z _ ↦ hnn Z) fun Z hZ ↦ hfK Z (Finset.mem_filter.mp hZ).2
  have hprod : (∏ Z ∈ zigZagDecomp N, base ^ Z.edgeCount * base⁻¹ ^ k) =
      base ^ N.arcCount * base⁻¹ ^ (k * (zigZagDecomp N).card) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hN.sum_edgeCount_zigZagDecomp,
      Finset.prod_const, ← pow_mul]
  have hsplit : (∏ Z ∈ zigZagDecomp N, base ^ Z.edgeCount * base⁻¹ ^ k) =
      (∏ Z ∈ F, base ^ Z.edgeCount * base⁻¹ ^ k) * (∏ Z ∈ K, base ^ Z.edgeCount * base⁻¹ ^ k) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (zigZagDecomp N) (IsCrown N), mul_comm]
    congr 1; dsimp [F]; exact Finset.prod_congr (filter_fence_eq_not_crown).symm fun _ _ ↦ rfl
  calc base ^ N.arcCount * base⁻¹ ^ (k * (zigZagDecomp N).card)
      = (∏ Z ∈ F, base ^ Z.edgeCount * base⁻¹ ^ k) *
          (∏ Z ∈ K, base ^ Z.edgeCount * base⁻¹ ^ k) := hprod.symm.trans hsplit
    _ ≤ (∏ Z ∈ F, (fF Z : ℝ)) * (∏ Z ∈ K, (fK Z : ℝ)) :=
        mul_le_mul hF hK (Finset.prod_nonneg fun Z _ ↦ hnn Z)
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = ((∏ Z ∈ F, fF Z : ℕ) : ℝ) * ((∏ Z ∈ K, fK Z : ℕ) : ℝ) := by push_cast; rfl

/-- Unconditional exponential upper bound: for every rooted binary phylogenetic network `N`,
`|𝒜_N| ≤ φ ^ |E(N)|`, where `φ = Real.goldenRatio`. -/
theorem card_supportNetworks_le_goldenRatio_pow (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ((supportNetworks N).card : ℝ) ≤ Real.goldenRatio ^ N.arcCount := by
  classical
  rw [hN.card_supportNetworks_eq_prod, Nat.cast_mul]
  exact prod_fence_crown_le_pow hN Real.one_lt_goldenRatio.le
    (fun Z ↦ Nat.fib Z.edgeCount) (fun Z ↦ Nat.lucas Z.edgeCount)
    (fun Z hZ ↦ Nat.cast_fib_le_goldenRatio_pow hZ.one_le_edgeCount)
    (fun Z hZ ↦ Nat.cast_lucas_le_goldenRatio_pow hZ.1.one_le_edgeCount)

/-- Unconditional exponential upper bound: for every rooted binary phylogenetic network `N`,
`|ℬ_N| ≤ ψ ^ |E(N)|`, where `ψ = Real.plasticNumber`. -/
theorem card_minimalSupportNetworks_le_plasticNumber_pow
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ((minimalSupportNetworks N).card : ℝ) ≤ Real.plasticNumber ^ N.arcCount := by
  classical
  rw [hN.card_minimalSupportNetworks_eq_prod, Nat.cast_mul]
  exact prod_fence_crown_le_pow hN Real.one_lt_plasticNumber.le
    (fun Z ↦ padovanSeq Z.edgeCount) (fun Z ↦ Nat.perrin Z.edgeCount)
    (fun Z hZ ↦ cast_padovanSeq_le_plasticNumber_pow hZ.one_le_edgeCount)
    (fun Z hZ ↦ Nat.cast_perrin_le_plasticNumber_pow hZ.1.one_le_edgeCount)

/-- Trail-count parameterized lower bound: for any rooted binary phylogenetic network `N`,
`φ ^ |E(N)| * φ⁻¹ ^ (2 * d) ≤ |𝒜_N|` where `d = (zigZagDecomp N).card`. -/
theorem goldenRatio_pow_le_card_supportNetworks (hN : IsRootedBinaryPhylogeneticNetwork N) :
    Real.goldenRatio ^ N.arcCount * Real.goldenRatio⁻¹ ^ (2 * (zigZagDecomp N).card) ≤
      ((supportNetworks N).card : ℝ) := by
  classical
  rw [hN.card_supportNetworks_eq_prod, Nat.cast_mul]
  refine pow_le_prod_fence_crown hN Real.goldenRatio_pos 2
    (fun Z ↦ Nat.fib Z.edgeCount) (fun Z ↦ Nat.lucas Z.edgeCount)
    (fun Z hZ ↦ Nat.goldenRatio_pow_le_cast_fib hZ.one_le_edgeCount) fun Z hZ ↦ ?_
  have hm1 : 1 ≤ Z.edgeCount := hZ.1.one_le_edgeCount
  have hne := Real.goldenRatio_ne_zero
  have hinv_le : Real.goldenRatio⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
  refine le_trans ?_ (Nat.goldenRatio_pow_le_cast_lucas hm1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm1
  rw [hk]
  calc Real.goldenRatio ^ (k + 1) * Real.goldenRatio⁻¹ ^ 2
      = Real.goldenRatio ^ k * Real.goldenRatio⁻¹ := by rw [pow_succ]; field_simp
    _ ≤ Real.goldenRatio ^ k * 1 :=
        mul_le_mul_of_nonneg_left hinv_le (pow_nonneg Real.goldenRatio_pos.le _)
    _ = Real.goldenRatio ^ (k + 1 - 1) := by simp

/-- Trail-count parameterized lower bound: for any rooted binary phylogenetic network `N`,
`ψ ^ |E(N)| * ψ⁻¹ ^ (4 * d) ≤ |ℬ_N|` where `d = (zigZagDecomp N).card`. -/
theorem plasticNumber_pow_le_card_minimalSupportNetworks
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    Real.plasticNumber ^ N.arcCount * Real.plasticNumber⁻¹ ^ (4 * (zigZagDecomp N).card) ≤
      ((minimalSupportNetworks N).card : ℝ) := by
  classical
  rw [hN.card_minimalSupportNetworks_eq_prod, Nat.cast_mul]
  refine pow_le_prod_fence_crown hN Real.plasticNumber_pos 4
    (fun Z ↦ padovanSeq Z.edgeCount) (fun Z ↦ Nat.perrin Z.edgeCount)
    (fun Z hZ ↦ plasticNumber_pow_le_cast_padovanSeq hZ.one_le_edgeCount) fun Z hZ ↦ ?_
  have hpow4 : Real.plasticNumber⁻¹ ^ 4 ≤ Real.plasticNumber⁻¹ ^ 2 :=
    pow_le_pow_of_le_one Real.inv_plasticNumber_pos.le Real.inv_plasticNumber_lt_one.le (by decide)
  exact (mul_le_mul_of_nonneg_left hpow4 (pow_nonneg Real.plasticNumber_pos.le _)).trans
    (Nat.plasticNumber_pow_le_cast_perrin (by have := hZ.2.2.1; omega))

end IsRootedBinaryPhylogeneticNetwork

/-- Size containment `|𝒞_N| ≤ |ℬ_N|`. -/
theorem card_minimumSupportNetworks_le_minimal (N : Digraph V) :
    (minimumSupportNetworks N).card ≤ (minimalSupportNetworks N).card :=
  Finset.card_le_card (minimumSupportNetworks_subset_minimalSupportNetworks N)

/-- Size containment `|ℬ_N| ≤ |𝒜_N|`. -/
theorem card_minimalSupportNetworks_le_support (N : Digraph V) :
    (minimalSupportNetworks N).card ≤ (supportNetworks N).card :=
  Finset.card_le_card (minimalSupportNetworks_subset_supportNetworks N)

/-! ### 6. Bounded-`d` & Single-Trail Asymptotics and Rooted Binary Trees -/

private lemma isBigO_atTop_of_le {f g : ℕ → ℝ} {c : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (h : ∀ k, f k ≤ c * g k) :
    f =O[Filter.atTop] g :=
  Asymptotics.isBigO_iff.mpr ⟨c, Filter.Eventually.of_forall fun k ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf k), abs_of_nonneg (hg k)]
    exact h k⟩

private lemma isTheta_congr_left_atTop {f₁ f₂ g : ℕ → ℝ} (h : f₁ =Θ[Filter.atTop] g)
    (heq : f₁ =ᶠ[Filter.atTop] f₂) : f₂ =Θ[Filter.atTop] g :=
  (h.symm.trans_eventuallyEq heq).symm

private lemma pow_le_mul_of_inv_pow_le {base card_v : ℝ} {e d D : ℕ}
    (hb_pos : 0 < base) (hinv_le : base⁻¹ ≤ 1) (hd : d ≤ D)
    (hlo : base ^ e * base⁻¹ ^ d ≤ card_v) : base ^ e ≤ base ^ D * card_v := by
  have hpow : base⁻¹ ^ D ≤ base⁻¹ ^ d := pow_le_pow_of_le_one (inv_nonneg.mpr hb_pos.le) hinv_le hd
  have hle : base ^ e * base⁻¹ ^ D ≤ card_v :=
    (mul_le_mul_of_nonneg_left hpow (pow_nonneg hb_pos.le e)).trans hlo
  calc base ^ e = base ^ D * (base ^ e * base⁻¹ ^ D) := by
          rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hb_pos.ne', one_pow, mul_one]
    _ ≤ base ^ D * card_v := mul_le_mul_of_nonneg_left hle (pow_nonneg hb_pos.le D)

/-- For any family of rooted binary phylogenetic networks `N k` with uniformly bounded number of
maximal zig-zag trails `|(zigZagDecomp (N k)).card| ≤ D`, `|𝒜_{N k}| = Θ(φ ^ |E(N k)|)`. -/
theorem isTheta_card_supportNetworks_of_bounded_trails
    {V : ℕ → Type*} [∀ k, Fintype (V k)] {N : ∀ k, Digraph (V k)}
    (hN : ∀ k, IsRootedBinaryPhylogeneticNetwork (N k))
    {D : ℕ} (hd : ∀ k, (zigZagDecomp (N k)).card ≤ D) :
    (fun k : ℕ ↦ ((supportNetworks (N k)).card : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ Real.goldenRatio ^ (N k).arcCount) :=
  ⟨isBigO_atTop_of_le (c := 1) (fun _ ↦ Nat.cast_nonneg _)
      (fun _ ↦ pow_nonneg Real.goldenRatio_pos.le _)
      (fun k ↦ by simpa only [one_mul] using (hN k).card_supportNetworks_le_goldenRatio_pow),
    isBigO_atTop_of_le (c := Real.goldenRatio ^ (2 * D))
      (fun _ ↦ pow_nonneg Real.goldenRatio_pos.le _) (fun _ ↦ Nat.cast_nonneg _) fun k ↦
      pow_le_mul_of_inv_pow_le Real.goldenRatio_pos
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le (by have := hd k; omega)
        (hN k).goldenRatio_pow_le_card_supportNetworks⟩

/-- For any family of rooted binary phylogenetic networks `N k` with uniformly bounded number of
maximal zig-zag trails `|(zigZagDecomp (N k)).card| ≤ D`, `|ℬ_{N k}| = Θ(ψ ^ |E(N k)|)`. -/
theorem isTheta_card_minimalSupportNetworks_of_bounded_trails
    {V : ℕ → Type*} [∀ k, Fintype (V k)] {N : ∀ k, Digraph (V k)}
    (hN : ∀ k, IsRootedBinaryPhylogeneticNetwork (N k))
    {D : ℕ} (hd : ∀ k, (zigZagDecomp (N k)).card ≤ D) :
    (fun k : ℕ ↦ ((minimalSupportNetworks (N k)).card : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ Real.plasticNumber ^ (N k).arcCount) :=
  ⟨isBigO_atTop_of_le (c := 1) (fun _ ↦ Nat.cast_nonneg _)
      (fun _ ↦ pow_nonneg Real.plasticNumber_pos.le _)
      (fun k ↦ by
        simpa only [one_mul] using (hN k).card_minimalSupportNetworks_le_plasticNumber_pow),
    isBigO_atTop_of_le (c := Real.plasticNumber ^ (4 * D))
      (fun _ ↦ pow_nonneg Real.plasticNumber_pos.le _) (fun _ ↦ Nat.cast_nonneg _) fun k ↦
      pow_le_mul_of_inv_pow_le Real.plasticNumber_pos Real.inv_plasticNumber_lt_one.le
        (by have := hd k; omega) (hN k).plasticNumber_pow_le_card_minimalSupportNetworks⟩

/-- Along any single fence sequence of lengths `m k = k`, `|𝒮_𝒜|` has exact growth order
`Θ(φ ^ k)`. -/
theorem isTheta_card_fenceASeq :
    (fun k : ℕ ↦ (Fintype.card {b : Fin k → Bool // FenceASeq k b} : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ Real.goldenRatio ^ k) :=
  isTheta_congr_left_atTop Nat.isTheta_fib_goldenRatio_pow
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by dsimp only; rw [card_fenceASeq hk]⟩)

/-- Along any single crown sequence of lengths `m k = k`, `|𝒮_𝒜|` has exact growth order
`Θ(φ ^ k)`. -/
theorem isTheta_card_crownASeq :
    (fun k : ℕ ↦ (Fintype.card {b : Fin k → Bool // CrownASeq k b} : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ Real.goldenRatio ^ k) :=
  isTheta_congr_left_atTop Nat.isTheta_lucas_goldenRatio_pow
    (Filter.eventually_atTop.mpr ⟨3, fun k hk ↦ by dsimp only; rw [card_crownASeq hk]⟩)

/-- Along any single fence sequence of lengths `m k = k`, `|𝒮_ℬ|` has exact growth order
`Θ(ψ ^ k)`. -/
theorem isTheta_card_fenceBSeq :
    (fun k : ℕ ↦ (Fintype.card {b : Fin k → Bool // FenceBSeq k b} : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ Real.plasticNumber ^ k) :=
  isTheta_congr_left_atTop isTheta_padovanSeq_plasticNumber_pow
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by dsimp only; rw [card_fenceBSeq hk]⟩)

/-- Along any single crown sequence of lengths `m k = k`, `|𝒮_ℬ|` has exact growth order
`Θ(ψ ^ k)`. -/
theorem isTheta_card_crownBSeq :
    (fun k : ℕ ↦ (Fintype.card {b : Fin k → Bool // CrownBSeq k b} : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ Real.plasticNumber ^ k) :=
  isTheta_congr_left_atTop Nat.isTheta_perrin_plasticNumber_pow
    (Filter.eventually_atTop.mpr ⟨4, fun k hk ↦ by dsimp only; rw [card_crownBSeq hk]⟩)

/-- Every rooted binary phylogenetic tree `T` is its own unique support network, so
`|𝒜_T| = |ℬ_T| = |𝒞_T| = 1`. -/
theorem IsRootedBinaryPhylogeneticTree.card_supportNetworks_eq_one {T : Digraph V}
    (hT : IsRootedBinaryPhylogeneticTree T) :
    (supportNetworks T).card = 1 ∧ (minimalSupportNetworks T).card = 1 ∧
      (minimumSupportNetworks T).card = 1 := by
  have hsub := isRootedBinaryPhylogeneticTree_iff_isRootedTree.mp hT
  rw [isRootedBinaryPhylogeneticTree_def] at hT
  have hle1 : ∀ v : V, T.inDegree v ≤ 1 := fun v ↦
    (isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero.mp ⟨⟨hT.1.root⟩, hsub.2.1⟩).2.2 v
  have huniq : ∀ G : Digraph V, IsSupportNetwork T G → G = T := fun G hG ↦ by
    obtain ⟨hGT, -, -, -, hleaf_in, hint⟩ := hT.1.isSupportNetwork_iff_degrees.mp hG
    refine le_antisymm hGT fun u v huv ↦ ?_
    have hvin1 : T.inDegree v = 1 := by
      have hv_pos : 0 < T.inDegree v := inDegree_pos_iff.mpr ⟨u, huv⟩
      have := hle1 v; omega
    have hGin1 : G.inDegree v = 1 := by
      by_cases hvρ : v = hT.1.root
      · subst hvρ; have := hT.1.inDegree_root; omega
      · by_cases hvX : v ∈ leafSet T
        · exact hleaf_in v hvX
        · rcases hint v hvX hvρ with h | h | h
          · exact (Prod.mk.inj h).1
          · exact (Prod.mk.inj h).1
          · have hle := inDegree_mono hGT v; have ht1 := hle1 v
            have hv2 : G.inDegree v = 2 := (Prod.mk.inj h).1; omega
    have hsub_in : G.inNeighborSet v ⊆ T.inNeighborSet v := fun _ hw ↦ hGT hw
    have heq_in : G.inNeighborSet v = T.inNeighborSet v :=
      Set.eq_of_subset_of_ncard_le hsub_in
        (by rw [← inDegree_def, ← inDegree_def, hGin1, hvin1]) (Set.toFinite _)
    change u ∈ G.inNeighborSet v; rw [heq_in]; exact huv
  have hA1 : supportNetworks T = {T} := by
    ext G; simp only [mem_supportNetworks_iff, Finset.mem_singleton]
    exact ⟨huniq G, fun h ↦ h ▸ hT.1.self_isSupportNetwork⟩
  have hC_pos : 1 ≤ (minimumSupportNetworks T).card :=
    Finset.card_pos.mpr hT.1.minimumSupportNetworks_nonempty
  have hB_le : (minimalSupportNetworks T).card ≤ 1 :=
    (card_minimalSupportNetworks_le_support T).trans (by rw [hA1, Finset.card_singleton])
  have hC_le : (minimumSupportNetworks T).card ≤ (minimalSupportNetworks T).card :=
    card_minimumSupportNetworks_le_minimal T
  refine ⟨by rw [hA1, Finset.card_singleton], by omega, by omega⟩

end CountingFormulas

end Papers.arxiv_2505_11947
