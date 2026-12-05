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

public import Papers.arxiv_2505_11947.TrailStructure

/-!
# Direct-Product Characterizations and Bit-Sequence Encodings

Direct-product equivalences across `zigZagDecomp N` for support trees and support networks
(`𝒜_N`, `ℬ_N`, `𝒞_N`) and bit-sequence admissibility encodings (`arXiv:2505.11947v1`).

## Main declarations

- `bitSeqEquivEdgeSubset`, `headFinset`,
  `IsRootedBinaryPhylogeneticNetwork.isAdmissible_iff_forall_zigZagDecomp`,
  `IsRootedBinaryPhylogeneticNetwork.isAAdmissible_iff_forall_zigZagDecomp`,
  `IsRootedBinaryPhylogeneticNetwork.isBAdmissible_iff_forall_zigZagDecomp`,
  `IsRootedBinaryPhylogeneticNetwork.isCAdmissible_iff_forall_zigZagDecomp`,
  `IsRootedBinaryPhylogeneticNetwork.supportTreesEquivPi`,
  `IsRootedBinaryPhylogeneticNetwork.supportNetworksEquivPi`,
  `IsRootedBinaryPhylogeneticNetwork.minimalSupportNetworksEquivPi`,
  `IsRootedBinaryPhylogeneticNetwork.minimumSupportNetworksEquivPi`,
  `IsRootedBinaryPhylogeneticNetwork.isAAdmissibleOn_fence_iff_bitSeq`,
  `IsRootedBinaryPhylogeneticNetwork.isAAdmissibleOn_crown_iff_bitSeq`,
  `IsRootedBinaryPhylogeneticNetwork.isBAdmissibleOn_iff_bitSeq`,
  `IsRootedBinaryPhylogeneticNetwork.isCAdmissibleOn_iff_bitSeq`

## Source correspondence

- `takatora-counting.tex`: Lemma 8,
  Eq. `(3)`.
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

/-! ### 3. Direct-Product Characterizations, Bit-Sequence Encodings, and Base Tier `r*(N)` -/

section DirectProductAndBaseTier
variable {V : Type*} [Fintype V]

/-- Order isomorphism between 0-1 sequences `Fin Z.edgeCount → Bool` and arc finsets
`S ⊆ Z.edgeSet` along an arc ordering `e : Fin Z.edgeCount ≃ Z.edgeSet`. -/
noncomputable def bitSeqEquivEdgeSubset {N : Digraph V} {Z : Subdigraph N}
    (e : Fin Z.edgeCount ≃ Z.edgeSet) :
    (Fin Z.edgeCount → Bool) ≃o {S : Finset (V × V) // (S : Set (V × V)) ⊆ Z.edgeSet} := by
  classical
  let emb : Fin Z.edgeCount ↪ V × V := ⟨fun i ↦ (e i).1, Subtype.val_injective.comp e.injective⟩
  refine
    { toFun := fun b ↦ ⟨(Finset.univ.filter fun i ↦ b i = true).map emb, by
        rintro x hx; rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
        exact (e i).2⟩
      invFun := fun S i ↦ decide ((e i).1 ∈ S.1)
      left_inv := fun b ↦ funext fun i ↦ by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        change emb i ∈ (Finset.univ.filter fun j ↦ b j = true).map emb ↔ b i = true
        rw [Finset.mem_map', Finset.mem_filter]; simp
      right_inv := fun S ↦ Subtype.ext <| Finset.ext fun x ↦ by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, emb, Function.Embedding.coeFn_mk]
        refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ ?_⟩
        obtain ⟨i, hi⟩ := e.surjective ⟨x, S.2 hx⟩
        have hxi : (e i).1 = x := congrArg Subtype.val hi
        exact ⟨i, hxi.symm ▸ hx, hxi⟩
      map_rel_iff' := fun {b₁ b₂} ↦ by
        change ((Finset.univ.filter fun i ↦ b₁ i = true).map emb : Finset (V × V)) ⊆
          (Finset.univ.filter fun i ↦ b₂ i = true).map emb ↔ b₁ ≤ b₂
        refine ⟨fun h i ↦ ?_, fun h _ hx ↦ ?_⟩
        · by_cases hb : b₁ i = true
          · have hm := h (Finset.mem_map.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
            rw [Finset.mem_map', Finset.mem_filter] at hm; rw [hb, hm.2]
          · rw [Bool.not_eq_true] at hb; simp [hb]
        · rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
          have hb₁ := (Finset.mem_filter.mp hi).2
          have hb₂ : b₂ i = true := by
            have hi' := h i; revert hb₁ hi'; cases b₁ i <;> cases b₂ i <;> simp
          exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂⟩, rfl⟩ }

@[simp] theorem mem_bitSeqEquivEdgeSubset_iff {N : Digraph V} {Z : Subdigraph N}
    (e : Fin Z.edgeCount ≃ Z.edgeSet) (b : Fin Z.edgeCount → Bool) (i : Fin Z.edgeCount) :
    (e i).1 ∈ (bitSeqEquivEdgeSubset e b).1 ↔ b i = true := by
  let emb : Fin Z.edgeCount ↪ V × V := ⟨fun j ↦ (e j).1, Subtype.val_injective.comp e.injective⟩
  change emb i ∈ (Finset.univ.filter fun j ↦ b j = true).map emb ↔ b i = true
  rw [Finset.mem_map', Finset.mem_filter]; simp

theorem mem_coe_bitSeqEquivEdgeSubset_iff {N : Digraph V} {Z : Subdigraph N}
    (e : Fin Z.edgeCount ≃ Z.edgeSet) (b : Fin Z.edgeCount → Bool) (i : Fin Z.edgeCount) :
    (e i).1 ∈ ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔ b i = true :=
  mem_bitSeqEquivEdgeSubset_iff e b i

@[simp] theorem card_bitSeqEquivEdgeSubset {N : Digraph V} {Z : Subdigraph N}
    (e : Fin Z.edgeCount ≃ Z.edgeSet) (b : Fin Z.edgeCount → Bool) :
    (bitSeqEquivEdgeSubset e b).1.card = (Finset.univ.filter fun i ↦ b i = true).card :=
  Finset.card_map _

/-- The `Finset` of head vertices of all directed arcs in a subdigraph `Z`. -/
noncomputable def headFinset {N : Digraph V} (Z : Subdigraph N) : Finset V :=
  @Finset.image _ _ (Classical.decEq V) Prod.snd Z.edgeFinset
lemma headFinset_def {N : Digraph V} (Z : Subdigraph N) :
    headFinset Z = @Finset.image _ _ (Classical.decEq V) Prod.snd Z.edgeFinset := by rfl
@[simp, grind =] theorem mem_headFinset_iff {N : Digraph V} {Z : Subdigraph N} {v : V} :
    v ∈ headFinset Z ↔ ∃ u : V, (u, v) ∈ Z.edgeSet := by
  simp only [headFinset_def, Finset.mem_image, Subdigraph.mem_edgeFinset_iff,
    Subdigraph.mem_edgeSet_iff, Prod.exists, exists_eq_right]

namespace IsRootedBinaryPhylogeneticNetwork
variable {N : Digraph V}

lemma mem_same_trail_of_adj (hN : IsRootedBinaryPhylogeneticNetwork N) {e₁ e₂ : V × V}
    (h₁ : N.Adj e₁.1 e₁.2) (h₂ : N.Adj e₂.1 e₂.2) (hadj : AreZigZagAdj e₁ e₂) :
    ∀ Z ∈ zigZagDecomp N, e₁ ∈ Z.edgeSet ↔ e₂ ∈ Z.edgeSet := fun Z hZ ↦ by
  obtain ⟨c, rfl⟩ := hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mp
    (mem_zigZagDecomp_iff.mp hZ)
  rw [edgeSet_edgeInduce_of_subset (supp_val_sub c)]
  have hreach : (zigZagGraph N).Reachable ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ :=
    ((zigZagGraph_adj ⟨e₁, h₁⟩ ⟨e₂, h₂⟩).mpr hadj).reachable
  refine ⟨fun ⟨a, ha, heq⟩ ↦ ⟨⟨e₂, h₂⟩, ?_, rfl⟩, fun ⟨a, ha, heq⟩ ↦ ⟨⟨e₁, h₁⟩, ?_, rfl⟩⟩
  · have ha' : a = ⟨e₁, h₁⟩ := Subtype.ext heq; rw [ha'] at ha
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
      ← (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨e₁, h₁⟩).mp ha,
      SimpleGraph.ConnectedComponent.eq]
    exact hreach.symm
  · have ha' : a = ⟨e₂, h₂⟩ := Subtype.ext heq; rw [ha'] at ha
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
      ← (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨e₂, h₂⟩).mp ha,
      SimpleGraph.ConnectedComponent.eq]
    exact hreach

private lemma eq_biUnion_inter_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N)
    {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    S = ⋃ Z ∈ zigZagDecomp N, S ∩ Z.edgeSet := by
  ext e; simp only [Set.mem_iUnion, Set.mem_inter_iff]
  refine ⟨fun he ↦ ?_, fun ⟨Z, _, he, _⟩ ↦ he⟩
  obtain ⟨Z, ⟨hZ, heZ⟩, -⟩ := hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet (hS he)
  exact ⟨Z, hZ, he, heZ⟩

private lemma isAAdmissibleOn_edgeSet (Z : Subdigraph N) : IsAAdmissibleOn N Z Z.edgeSet :=
  isAAdmissibleOn_iff.mpr ⟨Set.Subset.rfl, fun _ _ h _ ↦ Z.mem_edgeSet_iff.mpr h,
    fun _ _ _ h _ _ ↦ .inl (Z.mem_edgeSet_iff.mpr h),
    fun _ _ _ h _ _ ↦ .inl (Z.mem_edgeSet_iff.mpr h)⟩

/-- Admissibility of `S ⊆ N.arcSet` decomposes coordinatewise across `zigZagDecomp N`. -/
theorem isAdmissible_iff_forall_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N)
    {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    IsAdmissible N S ↔ ∀ Z ∈ zigZagDecomp N, IsAdmissibleOn N Z (S ∩ Z.edgeSet) := by
  have hD := hN.isDecomposition_zigZagDecomp
  rw [isAdmissible_iff]
  refine ⟨fun ⟨_, hC1, hC2, hC3⟩ Z _ ↦ isAdmissibleOn_iff.mpr ⟨Set.inter_subset_right,
    fun u v huv hd ↦ ⟨hC1 u v (Z.adj_sub huv) hd, Z.mem_edgeSet_iff.mpr huv⟩,
    fun u v₁ v₂ h₁ h₂ hne ↦ (hC2 u v₁ v₂ (Z.adj_sub h₁) (Z.adj_sub h₂) hne).imp
      (fun h ↦ ⟨h, Z.mem_edgeSet_iff.mpr h₁⟩) (fun h ↦ ⟨h, Z.mem_edgeSet_iff.mpr h₂⟩),
    fun u₁ u₂ v h₁ h₂ hne ↦ (hC3 u₁ u₂ v (Z.adj_sub h₁) (Z.adj_sub h₂) hne).imp
      (fun ⟨hs, hns⟩ ↦ ⟨⟨hs, Z.mem_edgeSet_iff.mpr h₁⟩, fun h ↦ hns h.1⟩)
      (fun ⟨hs, hns⟩ ↦ ⟨⟨hs, Z.mem_edgeSet_iff.mpr h₂⟩, fun h ↦ hns h.1⟩)⟩,
    fun hall ↦ ⟨hS, ?_, ?_, ?_⟩⟩
  · intro u v huv hd
    obtain ⟨Z, ⟨hZ, heZ⟩, -⟩ := hD.existsUnique_mem_edgeSet (e := (u, v)) huv
    exact ((isAdmissibleOn_iff.mp (hall Z hZ)).2.1 u v (Z.mem_edgeSet_iff.mp heZ) hd).1
  · intro u v₁ v₂ h₁ h₂ hne
    obtain ⟨Z, ⟨hZ, he₁⟩, -⟩ := hD.existsUnique_mem_edgeSet (e := (u, v₁)) h₁
    have he₂ :=
      (hN.mem_same_trail_of_adj h₁ h₂ ⟨fun h ↦ hne (Prod.mk.inj h).2, .inl rfl⟩ Z hZ).mp he₁
    exact ((isAAdmissibleOn_iff.mp (hall Z hZ).isAAdmissibleOn).2.2.1 u v₁ v₂
      (Z.mem_edgeSet_iff.mp he₁) (Z.mem_edgeSet_iff.mp he₂) hne).imp And.left And.left
  · intro u₁ u₂ v h₁ h₂ hne
    obtain ⟨Z, ⟨hZ, he₁⟩, -⟩ := hD.existsUnique_mem_edgeSet (e := (u₁, v)) h₁
    have he₂ :=
      (hN.mem_same_trail_of_adj h₁ h₂ ⟨fun h ↦ hne (Prod.mk.inj h).1, .inr rfl⟩ Z hZ).mp he₁
    exact ((isAdmissibleOn_iff.mp (hall Z hZ)).2.2.2 u₁ u₂ v
      (Z.mem_edgeSet_iff.mp he₁) (Z.mem_edgeSet_iff.mp he₂) hne).imp
      (fun ⟨hs, hns⟩ ↦ ⟨hs.1, fun h ↦ hns ⟨h, he₂⟩⟩)
      (fun ⟨hs, hns⟩ ↦ ⟨hs.1, fun h ↦ hns ⟨h, he₁⟩⟩)

/-- `𝒜`-admissibility of `S ⊆ N.arcSet` decomposes coordinatewise across `zigZagDecomp N`. -/
theorem isAAdmissible_iff_forall_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N)
    {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    IsAAdmissible N S ↔ ∀ Z ∈ zigZagDecomp N, IsAAdmissibleOn N Z (S ∩ Z.edgeSet) := by
  have hD := hN.isDecomposition_zigZagDecomp
  rw [isAAdmissible_iff]
  refine ⟨fun ⟨_, hC1, hC2, hC3⟩ Z _ ↦ isAAdmissibleOn_iff.mpr ⟨Set.inter_subset_right,
    fun u v huv hd ↦ ⟨hC1 u v (Z.adj_sub huv) hd, Z.mem_edgeSet_iff.mpr huv⟩,
    fun u v₁ v₂ h₁ h₂ hne ↦ (hC2 u v₁ v₂ (Z.adj_sub h₁) (Z.adj_sub h₂) hne).imp
      (fun h ↦ ⟨h, Z.mem_edgeSet_iff.mpr h₁⟩) (fun h ↦ ⟨h, Z.mem_edgeSet_iff.mpr h₂⟩),
    fun u₁ u₂ v h₁ h₂ hne ↦ (hC3 u₁ u₂ v (Z.adj_sub h₁) (Z.adj_sub h₂) hne).imp
      (fun h ↦ ⟨h, Z.mem_edgeSet_iff.mpr h₁⟩) (fun h ↦ ⟨h, Z.mem_edgeSet_iff.mpr h₂⟩)⟩,
    fun hall ↦ ⟨hS, ?_, ?_, ?_⟩⟩
  · intro u v huv hd
    obtain ⟨Z, ⟨hZ, heZ⟩, -⟩ := hD.existsUnique_mem_edgeSet (e := (u, v)) huv
    exact ((isAAdmissibleOn_iff.mp (hall Z hZ)).2.1 u v (Z.mem_edgeSet_iff.mp heZ) hd).1
  · intro u v₁ v₂ h₁ h₂ hne
    obtain ⟨Z, ⟨hZ, he₁⟩, -⟩ := hD.existsUnique_mem_edgeSet (e := (u, v₁)) h₁
    have he₂ :=
      (hN.mem_same_trail_of_adj h₁ h₂ ⟨fun h ↦ hne (Prod.mk.inj h).2, .inl rfl⟩ Z hZ).mp he₁
    exact ((isAAdmissibleOn_iff.mp (hall Z hZ)).2.2.1 u v₁ v₂
      (Z.mem_edgeSet_iff.mp he₁) (Z.mem_edgeSet_iff.mp he₂) hne).imp And.left And.left
  · intro u₁ u₂ v h₁ h₂ hne
    obtain ⟨Z, ⟨hZ, he₁⟩, -⟩ := hD.existsUnique_mem_edgeSet (e := (u₁, v)) h₁
    have he₂ :=
      (hN.mem_same_trail_of_adj h₁ h₂ ⟨fun h ↦ hne (Prod.mk.inj h).1, .inr rfl⟩ Z hZ).mp he₁
    exact ((isAAdmissibleOn_iff.mp (hall Z hZ)).2.2.2 u₁ u₂ v
      (Z.mem_edgeSet_iff.mp he₁) (Z.mem_edgeSet_iff.mp he₂) hne).imp And.left And.left

lemma sum_ncard_inter_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N)
    {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    ∑ Z ∈ zigZagDecomp N, (S ∩ Z.edgeSet).ncard = S.ncard := by
  classical
  have hD := hN.isDecomposition_zigZagDecomp
  let SF : Finset (V × V) := (arcFinset N).filter (· ∈ S)
  have hSF : (SF : Set (V × V)) = S := by
    ext x; simp only [SF, Finset.mem_coe, Finset.mem_filter, mem_arcFinset_iff]
    exact ⟨And.right, fun hx ↦ ⟨hS hx, hx⟩⟩
  have hpart : ∀ Z : Subdigraph N, ((SF ∩ Z.edgeFinset : Finset (V × V)) : Set (V × V)) =
      S ∩ Z.edgeSet := fun Z ↦ by rw [Finset.coe_inter, hSF, Z.coe_edgeFinset]
  have hdisj : (zigZagDecomp N : Set (Subdigraph N)).PairwiseDisjoint
      (fun Z ↦ SF ∩ Z.edgeFinset) := fun Z₁ h₁ Z₂ h₂ hne ↦
    Finset.disjoint_coe.mp <| by
      rw [hpart, hpart]; exact (hD.pairwiseDisjoint_edgeSet h₁ h₂ hne).mono
        Set.inter_subset_right Set.inter_subset_right
  have hbi : (zigZagDecomp N).biUnion (fun Z ↦ SF ∩ Z.edgeFinset) = SF := by
    rw [← Finset.coe_inj, Finset.coe_biUnion, hSF]
    simp_rw [hpart]; exact (hN.eq_biUnion_inter_zigZagDecomp hS).symm
  have hcardS : S.ncard = SF.card := by rw [← hSF, Set.ncard_coe_finset]
  rw [hcardS, ← hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun Z _ ↦ by rw [← hpart, Set.ncard_coe_finset]

private lemma replace_coord_inter (hN : IsRootedBinaryPhylogeneticNetwork N)
    {S T : Set (V × V)} {Z : Subdigraph N} (hZ : Z ∈ zigZagDecomp N) (hT : T ⊆ Z.edgeSet) :
    (((S \ Z.edgeSet) ∪ T) ∩ Z.edgeSet = T) ∧
      ∀ W ∈ zigZagDecomp N, W ≠ Z → ((S \ Z.edgeSet) ∪ T) ∩ W.edgeSet = S ∩ W.edgeSet := by
  refine ⟨?_, fun W hW hWZ ↦ ?_⟩
  · ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    exact ⟨by rintro ⟨⟨-, hx⟩ | hx, hw⟩; exacts [(hx hw).elim, hx], fun hx ↦ ⟨.inr hx, hT hx⟩⟩
  · have hd := Set.disjoint_left.mp (hN.isDecomposition_zigZagDecomp.pairwiseDisjoint_edgeSet
      hZ hW (Ne.symm hWZ))
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    exact ⟨by rintro ⟨⟨hs, -⟩ | ht, hw⟩; exacts [⟨hs, hw⟩, (hd (hT ht) hw).elim],
      fun ⟨hs, hw⟩ ↦ ⟨.inl ⟨hs, fun hz ↦ hd hz hw⟩, hw⟩⟩

/-- `ℬ`-admissibility of `S ⊆ N.arcSet` decomposes coordinatewise across `zigZagDecomp N`. -/
theorem isBAdmissible_iff_forall_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N)
    {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    IsBAdmissible N S ↔ ∀ Z ∈ zigZagDecomp N, IsBAdmissibleOn N Z (S ∩ Z.edgeSet) := by
  rw [isBAdmissible_iff, minimal_iff]
  constructor
  · rintro ⟨hAA, hmin⟩ Z hZ
    have hall := (hN.isAAdmissible_iff_forall_zigZagDecomp hS).mp hAA
    refine isBAdmissibleOn_iff.mpr (minimal_iff.mpr ⟨hall Z hZ, fun T hT hTle ↦ ?_⟩)
    let S' : Set (V × V) := (S \ Z.edgeSet) ∪ T
    have hS'sub : S' ⊆ S := Set.union_subset Set.sdiff_subset (hTle.trans Set.inter_subset_left)
    obtain ⟨hiZ, hiW⟩ := hN.replace_coord_inter (S := S) hZ hT.subset_edgeSet
    have hS'AA : IsAAdmissible N S' :=
      (hN.isAAdmissible_iff_forall_zigZagDecomp (hS'sub.trans hS)).mpr fun W hW ↦ by
        by_cases hWZ : W = Z
        · subst hWZ; rwa [hiZ]
        · rw [hiW W hW hWZ]; exact hall W hW
    exact hiZ ▸ congrArg (· ∩ Z.edgeSet) (hmin hS'AA hS'sub)
  · intro hall
    refine ⟨(hN.isAAdmissible_iff_forall_zigZagDecomp hS).mpr
      fun Z hZ ↦ (hall Z hZ).isAAdmissibleOn, fun S' hS' hle ↦ ?_⟩
    have hall' := (hN.isAAdmissible_iff_forall_zigZagDecomp hS'.subset_arcSet).mp hS'
    have hcoord : ∀ Z ∈ zigZagDecomp N, S ∩ Z.edgeSet = S' ∩ Z.edgeSet := fun Z hZ ↦
      (minimal_iff.mp (isBAdmissibleOn_iff.mp (hall Z hZ))).2 (hall' Z hZ)
        (Set.inter_subset_inter_left _ hle)
    rw [hN.eq_biUnion_inter_zigZagDecomp hS, hN.eq_biUnion_inter_zigZagDecomp hS'.subset_arcSet]
    exact Set.iUnion₂_congr hcoord

/-- `𝒞`-admissibility of `S ⊆ N.arcSet` decomposes coordinatewise across `zigZagDecomp N`. -/
theorem isCAdmissible_iff_forall_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N)
    {S : Set (V × V)} (hS : S ⊆ N.arcSet) :
    IsCAdmissible N S ↔ ∀ Z ∈ zigZagDecomp N, IsCAdmissibleOn N Z (S ∩ Z.edgeSet) := by
  rw [isCAdmissible_iff]
  constructor
  · rintro ⟨hAA, hmin⟩ Z hZ
    have hall := (hN.isAAdmissible_iff_forall_zigZagDecomp hS).mp hAA
    refine isCAdmissibleOn_iff.mpr ⟨hall Z hZ, fun T hT ↦ ?_⟩
    let S' : Set (V × V) := (S \ Z.edgeSet) ∪ T
    have hS'arc : S' ⊆ N.arcSet := Set.union_subset (Set.sdiff_subset.trans hS)
      (hT.subset_edgeSet.trans Z.edgeSet_subset_arcSet)
    obtain ⟨hiZ, hiW⟩ := hN.replace_coord_inter (S := S) hZ hT.subset_edgeSet
    have hS'AA : IsAAdmissible N S' :=
      (hN.isAAdmissible_iff_forall_zigZagDecomp hS'arc).mpr fun W hW ↦ by
        by_cases hWZ : W = Z
        · subst hWZ; rwa [hiZ]
        · rw [hiW W hW hWZ]; exact hall W hW
    have hle := hmin S' hS'AA
    rw [← hN.sum_ncard_inter_zigZagDecomp hS, ← hN.sum_ncard_inter_zigZagDecomp hS'arc] at hle
    classical
    rw [← Finset.add_sum_erase _ _ hZ, ← Finset.add_sum_erase _ _ hZ] at hle
    have her : ∑ W ∈ (zigZagDecomp N).erase Z, (S' ∩ W.edgeSet).ncard =
        ∑ W ∈ (zigZagDecomp N).erase Z, (S ∩ W.edgeSet).ncard :=
      Finset.sum_congr rfl fun W hW ↦ by
        rw [hiW W (Finset.mem_of_mem_erase hW) (Finset.ne_of_mem_erase hW)]
    rw [hiZ, her] at hle; omega
  · intro hall
    refine ⟨(hN.isAAdmissible_iff_forall_zigZagDecomp hS).mpr
      fun Z hZ ↦ (hall Z hZ).isAAdmissibleOn, fun S' hS' ↦ ?_⟩
    have hall' := (hN.isAAdmissible_iff_forall_zigZagDecomp hS'.subset_arcSet).mp hS'
    rw [← hN.sum_ncard_inter_zigZagDecomp hS, ← hN.sum_ncard_inter_zigZagDecomp hS'.subset_arcSet]
    exact Finset.sum_le_sum fun Z hZ ↦ (isCAdmissibleOn_iff.mp (hall Z hZ)).2 _ (hall' Z hZ)

private noncomputable def coordSubsetEquivPi (hN : IsRootedBinaryPhylogeneticNetwork N)
    (P : Set (V × V) → Prop) (POn : Subdigraph N → Set (V × V) → Prop)
    (hsub : ∀ {Z S}, POn Z S → S ⊆ Z.edgeSet) (hsubG : ∀ {S}, P S → S ⊆ N.arcSet)
    (hiff : ∀ {S}, S ⊆ N.arcSet → (P S ↔ ∀ Z ∈ zigZagDecomp N, POn Z (S ∩ Z.edgeSet))) :
    {S : Finset (V × V) // P (S : Set (V × V))} ≃
      ∀ Z : zigZagDecomp N, {S : Finset (V × V) // POn Z.1 (S : Set (V × V))} := by
  classical
  have hD := hN.isDecomposition_zigZagDecomp
  refine
    { toFun := fun S Z ↦ ⟨S.1 ∩ Z.1.edgeFinset, by
        rw [Finset.coe_inter, Z.1.coe_edgeFinset]
        exact (hiff (hsubG S.2)).mp S.2 Z.1 Z.2⟩
      invFun := fun f ↦ ⟨Finset.univ.biUnion fun Z : zigZagDecomp N ↦ (f Z).1, by
        have hsubU : ((Finset.univ.biUnion fun Z : zigZagDecomp N ↦ (f Z).1 : Finset (V × V)) :
            Set (V × V)) ⊆ N.arcSet := fun x hx ↦ by
          rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨Z, -, hxZ⟩
          exact Subdigraph.edgeSet_subset_arcSet Z.1 (hsub (f Z).2 hxZ)
        refine (hiff hsubU).mpr fun Z hZ ↦ ?_
        have hinter : ((Finset.univ.biUnion fun W : zigZagDecomp N ↦ (f W).1 : Finset (V × V)) :
            Set (V × V)) ∩ Z.edgeSet = (f ⟨Z, hZ⟩).1 := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          refine ⟨fun ⟨⟨W, hxW⟩, hxZ⟩ ↦ ?_, fun hx ↦ ⟨⟨⟨Z, hZ⟩, hx⟩, hsub (f ⟨Z, hZ⟩).2 hx⟩⟩
          have hWZ : W.1 = Z := by_contra fun hne ↦ Set.disjoint_left.mp
            (hD.pairwiseDisjoint_edgeSet W.2 hZ hne) (hsub (f W).2 hxW) hxZ
          have hsub_eq : W = ⟨Z, hZ⟩ := Subtype.ext hWZ
          exact hsub_eq ▸ hxW
        rw [hinter]; exact (f ⟨Z, hZ⟩).2⟩
      left_inv := fun S ↦ Subtype.ext <| Finset.ext fun x ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
          Subdigraph.mem_edgeFinset_iff, ← Subdigraph.mem_edgeSet_iff]
        refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
        obtain ⟨Z, ⟨hZ, hxZ⟩, -⟩ := hD.existsUnique_mem_edgeSet (hsubG S.2 hx)
        exact ⟨⟨Z, hZ⟩, hx, hxZ⟩
      right_inv := fun f ↦ funext fun Z ↦ Subtype.ext <| Finset.ext fun x ↦ by
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Subdigraph.mem_edgeFinset_iff, ← Subdigraph.mem_edgeSet_iff]
        refine ⟨fun ⟨⟨W, hxW⟩, hxZ⟩ ↦ ?_, fun hx ↦ ⟨⟨Z, hx⟩, hsub (f Z).2 hx⟩⟩
        have hWZ : W = Z := Subtype.ext <| by_contra fun hne ↦ Set.disjoint_left.mp
          (hD.pairwiseDisjoint_edgeSet W.2 Z.2 hne) (hsub (f W).2 hxW) hxZ
        exact hWZ ▸ hxW }

/-- Direct-product bijection between `supportTrees N` (`𝒯`) and coordinatewise admissible arc
subsets across `zigZagDecomp N`. -/
noncomputable def supportTreesEquivPi (hN : IsRootedBinaryPhylogeneticNetwork N) :
    {T : Digraph V // T ∈ supportTrees N} ≃
      ∀ Z : zigZagDecomp N, {S : Finset (V × V) // IsAdmissibleOn N Z.1 (S : Set (V × V))} :=
  hN.admissibleEquivSupportTrees.symm.trans <|
    hN.coordSubsetEquivPi (IsAdmissible N) (IsAdmissibleOn N)
      (fun h ↦ h.subset_edgeSet) (fun h ↦ h.subset_arcSet) hN.isAdmissible_iff_forall_zigZagDecomp

/-- Direct-product bijection between `supportNetworks N` (`𝒜_N`) and coordinatewise `𝒜`-admissible
arc subsets across `zigZagDecomp N`. -/
noncomputable def supportNetworksEquivPi (hN : IsRootedBinaryPhylogeneticNetwork N) :
    {G : Digraph V // G ∈ supportNetworks N} ≃
      ∀ Z : zigZagDecomp N, {S : Finset (V × V) // IsAAdmissibleOn N Z.1 (S : Set (V × V))} :=
  hN.aAdmissibleEquivSupportNetworks.symm.trans <|
    hN.coordSubsetEquivPi (IsAAdmissible N) (IsAAdmissibleOn N) (fun h ↦ h.subset_edgeSet)
      (fun h ↦ h.subset_arcSet) hN.isAAdmissible_iff_forall_zigZagDecomp

/-- Direct-product bijection between `minimalSupportNetworks N` (`ℬ_N`) and coordinatewise
`ℬ`-admissible arc subsets across `zigZagDecomp N`. -/
noncomputable def minimalSupportNetworksEquivPi (hN : IsRootedBinaryPhylogeneticNetwork N) :
    {G : Digraph V // G ∈ minimalSupportNetworks N} ≃
      ∀ Z : zigZagDecomp N, {S : Finset (V × V) // IsBAdmissibleOn N Z.1 (S : Set (V × V))} :=
  hN.bAdmissibleEquivMinimalSupportNetworks.symm.trans <|
    hN.coordSubsetEquivPi (IsBAdmissible N) (IsBAdmissibleOn N)
      (fun h ↦ h.isAAdmissibleOn.subset_edgeSet) (fun h ↦ h.isAAdmissible.subset_arcSet)
      hN.isBAdmissible_iff_forall_zigZagDecomp

/-- Direct-product bijection between `minimumSupportNetworks N` (`𝒞_N`) and coordinatewise
`𝒞`-admissible arc subsets across `zigZagDecomp N`. -/
noncomputable def minimumSupportNetworksEquivPi (hN : IsRootedBinaryPhylogeneticNetwork N) :
    {G : Digraph V // G ∈ minimumSupportNetworks N} ≃
      ∀ Z : zigZagDecomp N, {S : Finset (V × V) // IsCAdmissibleOn N Z.1 (S : Set (V × V))} :=
  hN.cAdmissibleEquivMinimumSupportNetworks.symm.trans <|
    hN.coordSubsetEquivPi (IsCAdmissible N) (IsCAdmissibleOn N)
      (fun h ↦ h.isAAdmissibleOn.subset_edgeSet) (fun h ↦ h.isAAdmissible.subset_arcSet)
      hN.isCAdmissible_iff_forall_zigZagDecomp

@[simp] theorem minimumSupportNetworksEquivPi_apply_val [DecidableEq V]
    (hN : IsRootedBinaryPhylogeneticNetwork N)
    (G : {G : Digraph V // G ∈ minimumSupportNetworks N}) (Z : zigZagDecomp N) :
    (hN.minimumSupportNetworksEquivPi G Z).1 = arcFinset G.1 ∩ Z.1.edgeFinset := by
  ext e; simp [minimumSupportNetworksEquivPi, coordSubsetEquivPi]

private lemma isAAdmissibleOn_iff_adj_and_deg {Z : Subdigraph N} {S : Set (V × V)}
    (hS : S ⊆ Z.edgeSet) :
    IsAAdmissibleOn N Z S ↔
      (∀ d ∈ Z.edgeSet, N.outDegree d.1 = 1 ∨ N.inDegree d.2 = 1 → d ∈ S) ∧
      ∀ d₁ ∈ Z.edgeSet, ∀ d₂ ∈ Z.edgeSet, AreZigZagAdj d₁ d₂ → d₁ ∈ S ∨ d₂ ∈ S := by
  rw [isAAdmissibleOn_iff]
  refine ⟨fun ⟨_, hC1, hC2, hC3⟩ ↦ ⟨fun ⟨u, v⟩ h hd ↦ hC1 u v (Z.mem_edgeSet_iff.mp h) hd,
    fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ ⟨hne, hor⟩ ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hS, fun u v h hd ↦ h1 (u, v) (Z.mem_edgeSet_iff.mpr h) hd,
      fun u v₁ v₂ h₁ h₂ hne ↦ h2 (u, v₁) (Z.mem_edgeSet_iff.mpr h₁) (u, v₂)
        (Z.mem_edgeSet_iff.mpr h₂) ⟨fun h ↦ hne (Prod.mk.inj h).2, .inl rfl⟩,
      fun u₁ u₂ v h₁ h₂ hne ↦ h2 (u₁, v) (Z.mem_edgeSet_iff.mpr h₁) (u₂, v)
        (Z.mem_edgeSet_iff.mpr h₂) ⟨fun h ↦ hne (Prod.mk.inj h).1, .inr rfl⟩⟩⟩
  rcases hor with rfl | rfl
  · exact hC2 u₁ v₁ v₂ (Z.mem_edgeSet_iff.mp h₁) (Z.mem_edgeSet_iff.mp h₂)
      (fun h ↦ hne (Prod.ext rfl h))
  · exact hC3 u₁ u₂ v₁ (Z.mem_edgeSet_iff.mp h₁) (Z.mem_edgeSet_iff.mp h₂)
      (fun h ↦ hne (Prod.ext h rfl))

lemma fence_adj_and_deg_iff (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hF : IsFence N Z) (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (hchain : ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1) :
    (∀ i j : Fin Z.edgeCount,
      AreZigZagAdj (e i).1 (e j).1 ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧
    (∀ i : Fin Z.edgeCount, N.outDegree (e i).1.1 = 1 ∨ N.inDegree (e i).1.2 = 1 ↔
      i.1 = 0 ∨ i.1 = Z.edgeCount - 1) := by
  have hm : 1 ≤ Z.edgeCount := hF.one_le_edgeCount
  obtain ⟨c, hZc⟩ := hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mp hF.1
  have hedge : Z.edgeSet = Subtype.val '' c.supp :=
    hZc ▸ edgeSet_edgeInduce_of_subset (supp_val_sub c)
  let ec : Fin Z.edgeCount → N.arcSet := fun i ↦ ⟨(e i).1, Z.edgeSet_subset_arcSet (e i).2⟩
  have hec_inj : ∀ i j : Fin Z.edgeCount, ec i = ec j → i.1 = j.1 := fun _ _ h ↦
    congrArg Fin.val (e.injective (Subtype.ext (congrArg (fun x : N.arcSet ↦ x.1) h)))
  have hmem_c : ∀ i : Fin Z.edgeCount, ec i ∈ c.supp := fun i ↦ by
    have h : (e i).1 ∈ Subtype.val '' c.supp := hedge ▸ (e i).2
    obtain ⟨y, hy, heq⟩ := h; rwa [show ec i = y from Subtype.ext heq.symm]
  have hnb_sub : ∀ i : Fin Z.edgeCount, (zigZagGraph N).neighborSet (ec i) ⊆ Set.range ec :=
    fun i y hy ↦ by
      have hyc : y ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c y).mpr <| by
        rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff c (ec i)).mp (hmem_c i),
          SimpleGraph.ConnectedComponent.eq]
        exact SimpleGraph.Adj.reachable hy.symm
      have hyZ : y.1 ∈ Z.edgeSet := hedge ▸ ⟨y, hyc, rfl⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨y.1, hyZ⟩
      exact ⟨j, Subtype.ext (by simpa [ec] using congrArg Subtype.val hj)⟩
  have hint_deg2 : ∀ i : Fin Z.edgeCount, (hi0 : i.1 ≠ 0) → (hil : i.1 ≠ Z.edgeCount - 1) →
      (zigZagGraph N).neighborSet (ec i) =
        {ec ⟨i.1 - 1, by have := i.2; omega⟩, ec ⟨i.1 + 1, by have := i.2; omega⟩} := by
    intro i hi0 hil
    have hi_lt := i.2
    have h1 : (zigZagGraph N).Adj (ec i) (ec ⟨i.1 - 1, by have := i.2; omega⟩) :=
      (zigZagGraph_adj (ec i) (ec ⟨i.1 - 1, by have := i.2; omega⟩)).mpr <| by
        have h' := (hchain (i.1 - 1) (by omega)).symm
        have hie : (⟨i.1 - 1 + 1, by omega⟩ : Fin Z.edgeCount) = i := Fin.ext (by dsimp; omega)
        exact congrArg (fun x ↦ AreZigZagAdj (e x).1 (e ⟨i.1 - 1, by have := i.2; omega⟩).1)
          hie |>.mp h'
    have h2 : (zigZagGraph N).Adj (ec i) (ec ⟨i.1 + 1, by omega⟩) :=
      (zigZagGraph_adj (ec i) (ec ⟨i.1 + 1, by omega⟩)).mpr (hchain i.1 (by omega))
    have hne : ec ⟨i.1 - 1, by omega⟩ ≠ ec ⟨i.1 + 1, by omega⟩ := fun h ↦ by
      have hv := hec_inj _ _ h; dsimp at hv; omega
    exact (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [h1, h2])
      (by
        rw [SimpleGraph.ncard_neighborSet, Set.ncard_pair hne]
        exact hN.degree_zigZagGraph_le_two _)
      (Set.toFinite _)).symm
  have hno_close : ¬ (2 < Z.edgeCount ∧
      AreZigZagAdj (e ⟨Z.edgeCount - 1, by omega⟩).1 (e ⟨0, hm⟩).1) :=
    fun ⟨hm3, hcl⟩ ↦ hF.2 <| hN.isCrown_of_forall_deg_two hF.1 fun a ha ↦ by
      obtain ⟨i, hi⟩ := e.surjective ⟨a.1, ha⟩
      have hai : ec i = a := Subtype.ext (by simpa [ec] using congrArg Subtype.val hi)
      rw [← hai, ← SimpleGraph.ncard_neighborSet]
      by_cases hi0 : i.1 = 0
      · have h1 : (zigZagGraph N).Adj (ec ⟨0, hm⟩) (ec ⟨1, by omega⟩) :=
          (zigZagGraph_adj _ _).mpr (hchain 0 (by omega))
        have h2 : (zigZagGraph N).Adj (ec ⟨0, hm⟩) (ec ⟨Z.edgeCount - 1, by omega⟩) :=
          (zigZagGraph_adj _ _).mpr hcl.symm
        have hne : ec ⟨1, by omega⟩ ≠ ec ⟨Z.edgeCount - 1, by omega⟩ := fun h ↦ by
          have hv := hec_inj _ _ h; dsimp at hv; omega
        rw [show i = ⟨0, hm⟩ from Fin.ext hi0]
        exact le_antisymm
          (SimpleGraph.ncard_neighborSet (zigZagGraph N) (ec ⟨0, hm⟩) ▸
            hN.degree_zigZagGraph_le_two _)
          (Set.ncard_pair hne ▸ Set.ncard_le_ncard
            (by rintro _ (rfl | rfl); exacts [h1, h2]) (Set.toFinite _))
      · by_cases hil : i.1 = Z.edgeCount - 1
        · have h1 : (zigZagGraph N).Adj (ec ⟨Z.edgeCount - 1, by omega⟩)
              (ec ⟨Z.edgeCount - 2, by omega⟩) := (zigZagGraph_adj _ _).mpr <| by
            have h := (hchain (Z.edgeCount - 2) (by omega)).symm
            rwa [show (⟨Z.edgeCount - 2 + 1, by omega⟩ : Fin Z.edgeCount) =
              ⟨Z.edgeCount - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h
          have h2 : (zigZagGraph N).Adj (ec ⟨Z.edgeCount - 1, by omega⟩) (ec ⟨0, hm⟩) :=
            (zigZagGraph_adj _ _).mpr hcl
          have hne : ec ⟨Z.edgeCount - 2, by omega⟩ ≠ ec ⟨0, hm⟩ := fun h ↦ by
            have hv := hec_inj _ _ h; dsimp at hv; omega
          rw [show i = ⟨Z.edgeCount - 1, by omega⟩ from Fin.ext hil]
          exact le_antisymm
            (SimpleGraph.ncard_neighborSet (zigZagGraph N) (ec ⟨Z.edgeCount - 1, by omega⟩) ▸
              hN.degree_zigZagGraph_le_two _)
            (Set.ncard_pair hne ▸ Set.ncard_le_ncard
              (by rintro _ (rfl | rfl); exacts [h1, h2]) (Set.toFinite _))
        · rw [hint_deg2 i hi0 hil, Set.ncard_pair]; intro h
          have hv := hec_inj _ _ h; dsimp at hv; omega
  have hadj_iff : ∀ i j : Fin Z.edgeCount,
      AreZigZagAdj (e i).1 (e j).1 ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    have hfwd : ∀ i j : Fin Z.edgeCount,
        i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 → AreZigZagAdj (e i).1 (e j).1 := by
      rintro i j (h1 | h2)
      · have h := hchain i.1 (by omega)
        rwa [show (⟨i.1, _⟩ : Fin Z.edgeCount) = i from rfl,
          show (⟨i.1 + 1, _⟩ : Fin Z.edgeCount) = j from Fin.ext h1] at h
      · have h := (hchain j.1 (by omega)).symm
        rwa [show (⟨j.1, _⟩ : Fin Z.edgeCount) = j from rfl,
          show (⟨j.1 + 1, _⟩ : Fin Z.edgeCount) = i from Fin.ext h2] at h
    refine fun i j ↦ ⟨fun hadj ↦ ?_, hfwd i j⟩
    have hne : i ≠ j := fun h ↦ hadj.1 (congrArg (fun k ↦ (e k).1) h)
    by_cases hi_int : i.1 ≠ 0 ∧ i.1 ≠ Z.edgeCount - 1
    · have hm_nb : ec j ∈ (zigZagGraph N).neighborSet (ec i) := hadj
      rw [hint_deg2 i hi_int.1 hi_int.2] at hm_nb
      rcases hm_nb with h | h
      · have hv := hec_inj _ _ h; dsimp at hv; omega
      · have hv := hec_inj _ _ h; dsimp at hv; omega
    · by_cases hj_int : j.1 ≠ 0 ∧ j.1 ≠ Z.edgeCount - 1
      · have hm_nb : ec i ∈ (zigZagGraph N).neighborSet (ec j) := hadj.symm
        rw [hint_deg2 j hj_int.1 hj_int.2] at hm_nb
        rcases hm_nb with h | h
        · have hv := hec_inj _ _ h; dsimp at hv; omega
        · have hv := hec_inj _ _ h; dsimp at hv; omega
      · have hi_end : i.1 = 0 ∨ i.1 = Z.edgeCount - 1 := by omega
        have hj_end : j.1 = 0 ∨ j.1 = Z.edgeCount - 1 := by omega
        have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
        by_cases hm2 : Z.edgeCount ≤ 2
        · omega
        · exfalso; refine hno_close ⟨by omega, ?_⟩
          rcases hi_end with hi0 | hil <;> rcases hj_end with hj0 | hjl
          · omega
          · rw [← show i = ⟨0, hm⟩ from Fin.ext hi0,
              ← show j = ⟨Z.edgeCount - 1, by omega⟩ from Fin.ext hjl]
            exact hadj.symm
          · rw [← show i = ⟨Z.edgeCount - 1, by omega⟩ from Fin.ext hil,
              ← show j = ⟨0, hm⟩ from Fin.ext hj0]
            exact hadj
          · omega
  refine ⟨hadj_iff, fun i ↦ ?_⟩
  change (N.outDegree (ec i).1.1 = 1 ∨ N.inDegree (ec i).1.2 = 1) ↔ _
  rw [← hN.degree_zigZagGraph_le_one_iff (ec i), ← SimpleGraph.ncard_neighborSet]
  by_cases hi_end : i.1 = 0 ∨ i.1 = Z.edgeCount - 1
  · refine iff_of_true ?_ hi_end
    by_cases hm1 : Z.edgeCount = 1
    · refine le_trans (Set.ncard_le_ncard (t := ∅) (fun y hy ↦ ?_) (Set.toFinite _)) (by simp)
      obtain ⟨j, rfl⟩ := hnb_sub i hy
      have := (hadj_iff i j).mp hy; omega
    · rcases hi_end with hi0 | hil
      · refine le_trans (Set.ncard_le_ncard (t := {ec ⟨1, by omega⟩}) (fun y hy ↦ ?_)
          (Set.toFinite _)) (by simp)
        obtain ⟨j, rfl⟩ := hnb_sub i hy; have := (hadj_iff i j).mp hy
        exact Set.mem_singleton_iff.mpr (congrArg ec (Fin.ext (by dsimp; omega)))
      · refine le_trans (Set.ncard_le_ncard (t := {ec ⟨Z.edgeCount - 2, by omega⟩})
          (fun y hy ↦ ?_) (Set.toFinite _)) (by simp)
        obtain ⟨j, rfl⟩ := hnb_sub i hy; have := (hadj_iff i j).mp hy
        exact Set.mem_singleton_iff.mpr (congrArg ec (Fin.ext (by dsimp; omega)))
  · push Not at hi_end
    rw [hint_deg2 i hi_end.1 hi_end.2, Set.ncard_pair]
    · simp [hi_end.1, hi_end.2]
    · intro h; have hv := hec_inj _ _ h; dsimp at hv; omega

/-- Bit-sequence characterization of `IsAAdmissibleOn N Z` along any trail ordering `e` of a fence
`Z`: both terminal bits equal `true` and no two consecutive bits are both `false`. -/
theorem isAAdmissibleOn_fence_iff_bitSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hF : IsFence N Z) (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (hchain : ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1)
    (b : Fin Z.edgeCount → Bool) :
    IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      b ⟨0, hF.one_le_edgeCount⟩ = true ∧
      b ⟨Z.edgeCount - 1, Nat.sub_lt hF.one_le_edgeCount Nat.one_pos⟩ = true ∧
      ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
        b ⟨i, Nat.lt_of_succ_lt hi⟩ = true ∨ b ⟨i + 1, hi⟩ = true := by
  have hm : 1 ≤ Z.edgeCount := hF.one_le_edgeCount
  obtain ⟨hadj, hdeg⟩ := hN.fence_adj_and_deg_iff hF e hchain
  rw [isAAdmissibleOn_iff_adj_and_deg (bitSeqEquivEdgeSubset e b).2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [← mem_coe_bitSeqEquivEdgeSubset_iff e b]
      exact h1 _ (e ⟨0, hm⟩).2 ((hdeg ⟨0, hm⟩).mpr (.inl rfl))
    · rw [← mem_coe_bitSeqEquivEdgeSubset_iff e b]
      exact h1 _ (e ⟨Z.edgeCount - 1, _⟩).2 ((hdeg ⟨Z.edgeCount - 1, _⟩).mpr (.inr rfl))
    · rw [← mem_coe_bitSeqEquivEdgeSubset_iff e b, ← mem_coe_bitSeqEquivEdgeSubset_iff e b]
      exact h2 _ (e ⟨i, _⟩).2 _ (e ⟨i + 1, hi⟩).2 (hchain i hi)
  · rintro ⟨hb0, hbl, hcons⟩
    refine ⟨fun d hd hdeg_d ↦ ?_, fun d₁ hd₁ d₂ hd₂ hadj₁₂ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := e.surjective ⟨d, hd⟩
      have hdi : d = (e i).1 := (congrArg Subtype.val hi).symm
      rw [hdi] at hdeg_d ⊢; rw [mem_coe_bitSeqEquivEdgeSubset_iff]
      rcases (hdeg i).mp hdeg_d with hi0 | hil
      · rwa [show i = ⟨0, hm⟩ from Fin.ext hi0]
      · rwa [show i = ⟨Z.edgeCount - 1, _⟩ from Fin.ext hil]
    · obtain ⟨i, hi⟩ := e.surjective ⟨d₁, hd₁⟩; obtain ⟨j, hj⟩ := e.surjective ⟨d₂, hd₂⟩
      have hd₁i : d₁ = (e i).1 := (congrArg Subtype.val hi).symm
      have hd₂j : d₂ = (e j).1 := (congrArg Subtype.val hj).symm
      rw [hd₁i, hd₂j] at hadj₁₂ ⊢
      rw [mem_coe_bitSeqEquivEdgeSubset_iff, mem_coe_bitSeqEquivEdgeSubset_iff]
      rcases (hadj i j).mp hadj₁₂ with h1 | h2
      · have hc := hcons i.1 (by omega)
        rwa [show (⟨i.1 + 1, _⟩ : Fin Z.edgeCount) = j from Fin.ext h1] at hc
      · have hc := (hcons j.1 (by omega)).symm
        rwa [show (⟨j.1 + 1, _⟩ : Fin Z.edgeCount) = i from Fin.ext h2] at hc

lemma crown_adj_iff (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hC : IsCrown N Z) (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (hchain : ∀ i : Fin Z.edgeCount,
      AreZigZagAdj (e i).1 (e ⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩).1) :
    ∀ i j : Fin Z.edgeCount, AreZigZagAdj (e i).1 (e j).1 ↔
      (i.1 + 1) % Z.edgeCount = j.1 ∨ (j.1 + 1) % Z.edgeCount = i.1 := by
  have hm4 : 4 ≤ Z.edgeCount := hC.2.2.1
  let ec : Fin Z.edgeCount → N.arcSet := fun i ↦ ⟨(e i).1, Z.edgeSet_subset_arcSet (e i).2⟩
  have hec_inj : ∀ i j : Fin Z.edgeCount, ec i = ec j → i.1 = j.1 := fun _ _ h ↦
    congrArg Fin.val (e.injective (Subtype.ext (congrArg (fun x : N.arcSet ↦ x.1) h)))
  have hfwd : ∀ i j : Fin Z.edgeCount,
      (i.1 + 1) % Z.edgeCount = j.1 ∨ (j.1 + 1) % Z.edgeCount = i.1 →
      AreZigZagAdj (e i).1 (e j).1 := by
    rintro i j (h1 | h2)
    · have h := hchain i; rwa [show (⟨(i.1 + 1) % Z.edgeCount, _⟩ : Fin Z.edgeCount) = j from
        Fin.ext h1] at h
    · have h := (hchain j).symm
      rwa [show (⟨(j.1 + 1) % Z.edgeCount, _⟩ : Fin Z.edgeCount) = i from Fin.ext h2] at h
  intro i j; refine ⟨fun hadj ↦ ?_, hfwd i j⟩
  let jR : Fin Z.edgeCount := ⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (by omega)⟩
  let jL : Fin Z.edgeCount := ⟨(i.1 + Z.edgeCount - 1) % Z.edgeCount, Nat.mod_lt _ (by omega)⟩
  have hjL_mod : (jL.1 + 1) % Z.edgeCount = i.1 := by
    dsimp [jL]; by_cases hi0 : i.1 = 0
    · have hm : (0 + Z.edgeCount - 1) % Z.edgeCount = Z.edgeCount - 1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hi0, hm, show Z.edgeCount - 1 + 1 = Z.edgeCount by omega, Nat.mod_self]
    · have hm : (i.1 + Z.edgeCount - 1) % Z.edgeCount = i.1 - 1 := by
        rw [show i.1 + Z.edgeCount - 1 = (i.1 - 1) + Z.edgeCount by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hm, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
  have hLR : ec jL ≠ ec jR := fun h ↦ by
    have hv := hec_inj _ _ h; dsimp [jL, jR] at hv
    have hi_lt : i.1 < Z.edgeCount := i.2
    by_cases hi0 : i.1 = 0
    · have h1 : (i.1 + Z.edgeCount - 1) % Z.edgeCount = Z.edgeCount - 1 := by
        rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.1 + 1) % Z.edgeCount = 1 := by
        rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (i.1 + Z.edgeCount - 1) % Z.edgeCount = i.1 - 1 := by
        rw [show i.1 + Z.edgeCount - 1 = (i.1 - 1) + Z.edgeCount by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      by_cases hil : i.1 + 1 = Z.edgeCount
      · have h2 : (i.1 + 1) % Z.edgeCount = 0 := by rw [hil, Nat.mod_self]
        omega
      · have h2 : (i.1 + 1) % Z.edgeCount = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        omega
  have hnb : (zigZagGraph N).neighborSet (ec i) = {ec jL, ec jR} :=
    (Set.eq_of_subset_of_ncard_le
      (by rintro _ (rfl | rfl); exacts [hfwd i jL (.inr hjL_mod), hfwd i jR (.inl rfl)])
      (by rw [SimpleGraph.ncard_neighborSet, Set.ncard_pair hLR]
          exact hN.degree_zigZagGraph_le_two _) (Set.toFinite _)).symm
  have hm_nb : ec j ∈ (zigZagGraph N).neighborSet (ec i) := hadj
  rw [hnb] at hm_nb; rcases hm_nb with h | h
  · have hv := hec_inj _ _ h; exact .inr (hv ▸ hjL_mod)
  · have hv := hec_inj _ _ h; exact .inl hv.symm

/-- Bit-sequence characterization of `IsAAdmissibleOn N Z` along any cyclic ordering `e` of a
crown `Z`: no two cyclically consecutive bits are both `false`. -/
theorem isAAdmissibleOn_crown_iff_bitSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hC : IsCrown N Z) (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (hchain : ∀ i : Fin Z.edgeCount,
      AreZigZagAdj (e i).1 (e ⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩).1)
    (b : Fin Z.edgeCount → Bool) :
    IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      ∀ i : Fin Z.edgeCount,
        b i = true ∨ b ⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩ = true := by
  have hadj := hN.crown_adj_iff hC e hchain
  rw [isAAdmissibleOn_iff_adj_and_deg (bitSeqEquivEdgeSubset e b).2]
  constructor
  · rintro ⟨-, h2⟩ i
    rw [← mem_coe_bitSeqEquivEdgeSubset_iff e b, ← mem_coe_bitSeqEquivEdgeSubset_iff e b]
    exact h2 _ (e i).2 _ (e _).2 (hchain i)
  · intro hcons; refine ⟨fun d hd hdeg ↦ ?_, fun d₁ hd₁ d₂ hd₂ hadj₁₂ ↦ ?_⟩
    · have h2 := hN.degree_eq_two_of_isCrown hC (a := ⟨d, Z.edgeSet_subset_arcSet hd⟩) hd
      rcases hdeg with h | h <;> [rw [h2.1] at h; rw [h2.2.1] at h] <;> omega
    · obtain ⟨i, hi⟩ := e.surjective ⟨d₁, hd₁⟩; obtain ⟨j, hj⟩ := e.surjective ⟨d₂, hd₂⟩
      have hd₁i : d₁ = (e i).1 := (congrArg Subtype.val hi).symm
      have hd₂j : d₂ = (e j).1 := (congrArg Subtype.val hj).symm
      rw [hd₁i, hd₂j] at hadj₁₂ ⊢
      rw [mem_coe_bitSeqEquivEdgeSubset_iff, mem_coe_bitSeqEquivEdgeSubset_iff]
      rcases (hadj i j).mp hadj₁₂ with h1 | h2
      · have hc := hcons i
        rwa [show (⟨(i.1 + 1) % Z.edgeCount, _⟩ : Fin Z.edgeCount) = j from Fin.ext h1] at hc
      · have hc := (hcons j).symm
        rwa [show (⟨(j.1 + 1) % Z.edgeCount, _⟩ : Fin Z.edgeCount) = i from Fin.ext h2] at hc

lemma bitSeqOfSet_eq {Z : Subdigraph N} (e : Fin Z.edgeCount ≃ Z.edgeSet)
    {S : Set (V × V)} [DecidablePred (· ∈ S)] (hS : S ⊆ Z.edgeSet) :
    let b := (bitSeqEquivEdgeSubset e).symm
      ⟨Z.edgeFinset.filter (· ∈ S), fun _x hx ↦
        Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp (Finset.mem_filter.mp hx).1)⟩
    ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) = S := by
  dsimp only
  rw [congrArg Subtype.val ((bitSeqEquivEdgeSubset e).apply_symm_apply _)]
  ext x; simp only [Finset.mem_coe, Finset.mem_filter, Z.mem_edgeFinset_iff,
    ← Z.mem_edgeSet_iff, and_iff_right_iff_imp]
  exact fun hx ↦ hS hx

/-- Order-theoretic characterization of `IsBAdmissibleOn N Z` under `bitSeqEquivEdgeSubset`. -/
theorem isBAdmissibleOn_iff_bitSeq {Z : Subdigraph N} (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (b : Fin Z.edgeCount → Bool) :
    IsBAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      Minimal (fun b' ↦
        IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V))) b := by
  classical
  rw [isBAdmissibleOn_iff, minimal_iff, minimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h b' hb' hle ↦ ?_, fun h S' hS' hle ↦ ?_⟩
  · refine (bitSeqEquivEdgeSubset e).injective (Subtype.ext (Finset.coe_inj.mp ?_))
    exact h hb' ((bitSeqEquivEdgeSubset e).map_rel_iff.mpr hle)
  · let b' := (bitSeqEquivEdgeSubset e).symm
      ⟨Z.edgeFinset.filter (· ∈ S'), fun x hx ↦
        Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp (Finset.mem_filter.mp hx).1)⟩
    have hb'_set : ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) = S' :=
      bitSeqOfSet_eq e hS'.subset_edgeSet
    have hb'_le : b' ≤ b := (bitSeqEquivEdgeSubset e).map_rel_iff.mp <| by
      change (bitSeqEquivEdgeSubset e b').1 ⊆ (bitSeqEquivEdgeSubset e b).1
      rw [← Finset.coe_subset, hb'_set]; exact hle
    rw [← hb'_set, h (hb'_set.symm ▸ hS') hb'_le]

/-- Weight-minimization characterization of `IsCAdmissibleOn N Z` under `bitSeqEquivEdgeSubset`.
-/
theorem isCAdmissibleOn_iff_bitSeq {Z : Subdigraph N} (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (b : Fin Z.edgeCount → Bool) :
    IsCAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ∧
      ∀ b' : Fin Z.edgeCount → Bool,
        IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) →
        (Finset.univ.filter fun i ↦ b i = true).card ≤
          (Finset.univ.filter fun i ↦ b' i = true).card := by
  classical
  rw [isCAdmissibleOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h b' hb' ↦ ?_, fun h S' hS' ↦ ?_⟩
  · have hle := h _ hb'
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset, card_bitSeqEquivEdgeSubset,
      card_bitSeqEquivEdgeSubset] at hle
  · let b' := (bitSeqEquivEdgeSubset e).symm
      ⟨Z.edgeFinset.filter (· ∈ S'), fun x hx ↦
        Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp (Finset.mem_filter.mp hx).1)⟩
    have hb'_set : ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) = S' :=
      bitSeqOfSet_eq e hS'.subset_edgeSet
    rw [← hb'_set, Set.ncard_coe_finset, Set.ncard_coe_finset, card_bitSeqEquivEdgeSubset,
      card_bitSeqEquivEdgeSubset]
    exact h b' (hb'_set.symm ▸ hS')


end IsRootedBinaryPhylogeneticNetwork
end DirectProductAndBaseTier
end Papers.arxiv_2505_11947
