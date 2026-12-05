module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00281.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Clustering Operations: Restriction, Merging, and Combining (`arXiv:2503.00281`)

This module provides computable clustering restriction (`restrictClustering`), single-cluster
extension (`mergeCluster`), and partition-based combination (`combineClusterings`), together with
exact mistake decompositions used throughout the algorithm and approximation analysis.

## Main definitions

* `Papers.arxiv_2503_00281.restrictClustering`: restricts a clustering of `V` to a subset `U`.
* `Papers.arxiv_2503_00281.mergeCluster`: merges a cluster `S` with a clustering of `V \ S`.
* `Papers.arxiv_2503_00281.combineClusterings`: combines clusterings on the parts of a
  `Finpartition` of `V`.

## Main results

* `Papers.arxiv_2503_00281.SignedGraph.mistakes_restrictClustering_le`: restriction does not
  increase mistakes.
* `Papers.arxiv_2503_00281.SignedGraph.mistakes_mergeCluster`: exact mistake decomposition of
  `mergeCluster`.
* `Papers.arxiv_2503_00281.SignedGraph.mistakes_combineClusterings`: exact mistake decomposition
  of `combineClusterings`.
* `Papers.arxiv_2503_00281.SignedGraph.sum_mistakes_restrictClustering_le`: superadditivity of
  mistakes across pairwise disjoint induced subgraphs.
-/

public section

namespace Papers.arxiv_2503_00281

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restrict a clustering of `V` to a subset `U : Finset V`. -/
def restrictClustering (𝒞 : Clustering V) (U : Finset V) : Clustering U :=
  let raw : Finset (Finset U) :=
    (𝒞.parts.image fun C => Finset.univ.filter fun x : U => x.1 ∈ C).erase ∅
  Finpartition.ofExistsUnique raw
    (fun _ _ => Finset.subset_univ _)
    (fun x _ => by
      refine ⟨Finset.univ.filter fun y : U => y.1 ∈ 𝒞.part x.1, ?_, ?_⟩
      · refine ⟨?_, by simp [𝒞.mem_part (Finset.mem_univ x.1)]⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨𝒞.part x.1,
          𝒞.part_mem.mpr (Finset.mem_univ x.1), rfl⟩⟩
        exact Finset.Nonempty.ne_empty ⟨x, by simp [𝒞.mem_part (Finset.mem_univ x.1)]⟩
      · intro T ⟨hT, hxT⟩
        obtain ⟨_, hTim⟩ := Finset.mem_erase.mp hT
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hTim
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxT
        rw [𝒞.part_eq_of_mem hC hxT])
    (Finset.notMem_erase _ _)

/-- Two vertices in `U` are in the same cluster of `restrictClustering 𝒞 U` iff they are in the
same cluster of `𝒞`. -/
theorem restrictClustering_part_eq_iff (𝒞 : Clustering V) (U : Finset V) (x y : U) :
    (restrictClustering 𝒞 U).part x = (restrictClustering 𝒞 U).part y ↔
      𝒞.part x.1 = 𝒞.part y.1 := by
  have hpart : ∀ z : U,
      (restrictClustering 𝒞 U).part z = Finset.univ.filter fun w : U => w.1 ∈ 𝒞.part z.1 := by
    intro z
    refine Finpartition.part_eq_of_mem _ ?_ (by simp [𝒞.mem_part (Finset.mem_univ z.1)])
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨𝒞.part z.1,
      𝒞.part_mem.mpr (Finset.mem_univ z.1), rfl⟩⟩
    exact Finset.Nonempty.ne_empty ⟨z, by simp [𝒞.mem_part (Finset.mem_univ z.1)]⟩
  rw [hpart x, hpart y]
  constructor
  · intro heq
    have hy : y ∈ Finset.univ.filter fun w : U => w.1 ∈ 𝒞.part x.1 := by
      rw [heq]
      simp [𝒞.mem_part (Finset.mem_univ y.1)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ y.1) (Finset.mem_univ x.1)).mp hy).symm
  · intro heq
    ext w
    simp [heq]

/-- Restricting a clustering to an induced subgraph does not increase mistakes. -/
theorem SignedGraph.mistakes_restrictClustering_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (𝒞 : Clustering V) (U : Finset V) :
    (G.induceFinset U).mistakes (restrictClustering 𝒞 U) ≤ G.mistakes 𝒞 := by
  have hpos : (G.induceFinset U).posMistakes (restrictClustering 𝒞 U) ≤ G.posMistakes 𝒞 := by
    have h2 :
        2 * (G.induceFinset U).posMistakes (restrictClustering 𝒞 U) ≤ 2 * G.posMistakes 𝒞 := by
      rw [SignedGraph.two_mul_posMistakes, SignedGraph.two_mul_posMistakes]
      have hsub : ∑ x : U, ((G.induceFinset U).posNeighbors x \
          (restrictClustering 𝒞 U).part x).card ≤
          ∑ x : U, (G.posNeighbors x.1 \ 𝒞.part x.1).card := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_sdiff, mem_posNeighbors, induce_pos,
          SimpleGraph.induce_adj] at hy ⊢
        refine ⟨hy.1, fun hyC => hy.2 ?_⟩
        rw [Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ y) (Finset.mem_univ x),
          restrictClustering_part_eq_iff]
        exact (𝒞.mem_part_iff_part_eq_part (Finset.mem_univ y.1) (Finset.mem_univ x.1)).mp hyC
      refine hsub.trans ?_
      rw [Finset.sum_coe_sort U fun v => (G.posNeighbors v \ 𝒞.part v).card]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => Nat.zero_le _
    omega
  have hneg : (G.induceFinset U).negMistakes (restrictClustering 𝒞 U) ≤ G.negMistakes 𝒞 := by
    have h2 :
        2 * (G.induceFinset U).negMistakes (restrictClustering 𝒞 U) ≤ 2 * G.negMistakes 𝒞 := by
      rw [SignedGraph.two_mul_negMistakes, SignedGraph.two_mul_negMistakes]
      have hsub : ∑ x : U, ((G.induceFinset U).negNeighbors x ∩
          (restrictClustering 𝒞 U).part x).card ≤
          ∑ x : U, (G.negNeighbors x.1 ∩ 𝒞.part x.1).card := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_inter, mem_negNeighbors, induce_neg,
          SimpleGraph.induce_adj] at hy ⊢
        refine ⟨hy.1, ?_⟩
        have heq := (Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ y)
          (Finset.mem_univ x)).mp hy.2
        rw [restrictClustering_part_eq_iff] at heq
        exact (𝒞.mem_part_iff_part_eq_part (Finset.mem_univ y.1) (Finset.mem_univ x.1)).mpr heq
      refine hsub.trans ?_
      rw [Finset.sum_coe_sort U fun v => (G.negNeighbors v ∩ 𝒞.part v).card]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => Nat.zero_le _
    omega
  rw [SignedGraph.mistakes_eq_add, SignedGraph.mistakes_eq_add]
  omega

/-- Optimal mistakes on an induced subgraph are at most optimal mistakes on `G`. -/
theorem SignedGraph.optMistakes_induceFinset_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (U : Finset V) :
    (G.induceFinset U).optMistakes ≤ G.optMistakes := by
  obtain ⟨𝒞, h𝒞⟩ := G.exists_optClustering
  calc (G.induceFinset U).optMistakes
      ≤ (G.induceFinset U).mistakes (restrictClustering 𝒞 U) := (G.induceFinset U).optMistakes_le _
    _ ≤ G.mistakes 𝒞 := G.mistakes_restrictClustering_le 𝒞 U
    _ = G.optMistakes := h𝒞

/-- Optimal mistakes on an induced subgraph are at most optimal `B`-respecting mistakes on `G`. -/
theorem SignedGraph.optMistakes_induceFinset_le_optMistakesRespecting (G : SignedGraph V)
    [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] (B U : Finset V) :
    (G.induceFinset U).optMistakes ≤ G.optMistakesRespecting B :=
  (G.optMistakes_induceFinset_le U).trans (G.optMistakes_le_optMistakesRespecting B)

/-- Merge a cluster `S` with a clustering `𝒞'` of `V \ S` to form a clustering of `V`. -/
def mergeCluster (S : Finset V) (𝒞' : Clustering (Finset.univ \ S : Finset V)) : Clustering V :=
  let liftPart : Finset (Finset.univ \ S : Finset V) → Finset V := fun P => P.image Subtype.val
  let liftedParts : Finset (Finset V) := 𝒞'.parts.image liftPart
  let parts : Finset (Finset V) := if S.Nonempty then insert S liftedParts else liftedParts
  Finpartition.ofExistsUnique parts
    (fun _ _ => Finset.subset_univ _)
    (fun v _ => by
      by_cases hvS : v ∈ S
      · have hSne : S.Nonempty := ⟨v, hvS⟩
        refine ⟨S, ⟨by simp [parts, hSne], hvS⟩, ?_⟩
        intro T ⟨hT, hvT⟩
        simp only [parts, hSne, ↓reduceIte, Finset.mem_insert] at hT
        rcases hT with rfl | hTim
        · rfl
        · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hTim
          obtain ⟨⟨w, hw⟩, _, hweq⟩ := Finset.mem_image.mp hvT
          simp only at hweq
          subst hweq
          exact absurd hvS (Finset.mem_sdiff.mp hw).2
      · have hvU : v ∈ (Finset.univ \ S : Finset V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
        let xv : (Finset.univ \ S : Finset V) := ⟨v, hvU⟩
        refine ⟨liftPart (𝒞'.part xv), ⟨?_, ?_⟩, ?_⟩
        · have hmem : liftPart (𝒞'.part xv) ∈ liftedParts :=
            Finset.mem_image.mpr ⟨𝒞'.part xv, 𝒞'.part_mem.mpr (Finset.mem_univ xv), rfl⟩
          by_cases hSne : S.Nonempty
          · simp only [parts, hSne, ↓reduceIte, Finset.mem_insert]
            exact Or.inr hmem
          · simp only [parts, hSne, ↓reduceIte]
            exact hmem
        · exact Finset.mem_image.mpr ⟨xv, 𝒞'.mem_part (Finset.mem_univ xv), rfl⟩
        · intro T ⟨hT, hvT⟩
          have hTim : T ∈ liftedParts := by
            by_cases hSne : S.Nonempty
            · simp only [parts, hSne, ↓reduceIte, Finset.mem_insert] at hT
              exact hT.resolve_left fun hTS => hvS (hTS ▸ hvT)
            · simpa [parts, hSne] using hT
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hTim
          obtain ⟨⟨w, hw⟩, hwP, hweq⟩ := Finset.mem_image.mp hvT
          simp only at hweq
          have hwx : (⟨w, hw⟩ : (Finset.univ \ S : Finset V)) = xv := Subtype.ext hweq
          rw [hwx] at hwP
          rw [𝒞'.part_eq_of_mem hP hwP])
    (by
      intro hmem
      have hne_lifted : ∅ ∉ liftedParts := by
        intro him
        obtain ⟨P, hP, hPe⟩ := Finset.mem_image.mp him
        obtain ⟨x, hx⟩ := 𝒞'.nonempty_of_mem_parts hP
        have : x.1 ∈ liftPart P := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        rw [hPe] at this
        exact Finset.notMem_empty _ this
      by_cases hSne : S.Nonempty
      · simp only [parts, hSne, ↓reduceIte, Finset.mem_insert] at hmem
        exact hmem.elim (fun h => hSne.ne_empty h.symm) hne_lifted
      · exact hne_lifted (by simpa [parts, hSne] using hmem))

/-- Every vertex in `S` has part `S` in `mergeCluster S 𝒞'`. -/
theorem mergeCluster_part_of_mem {S : Finset V} (𝒞' : Clustering (Finset.univ \ S : Finset V))
    {v : V} (hv : v ∈ S) : (mergeCluster S 𝒞').part v = S := by
  have hSne : S.Nonempty := ⟨v, hv⟩
  refine Finpartition.part_eq_of_mem _ ?_ hv
  simp [mergeCluster, hSne]

/-- Every vertex outside `S` has part `(𝒞'.part ⟨v, _⟩).image Subtype.val` in
`mergeCluster S 𝒞'`. -/
theorem mergeCluster_part_of_notMem {S : Finset V} (𝒞' : Clustering (Finset.univ \ S : Finset V))
    {v : V} (hv : v ∉ S) :
    (mergeCluster S 𝒞').part v =
      (𝒞'.part ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).image Subtype.val := by
  let xv : (Finset.univ \ S : Finset V) := ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  refine Finpartition.part_eq_of_mem _ ?_
    (Finset.mem_image.mpr ⟨xv, 𝒞'.mem_part (Finset.mem_univ xv), rfl⟩)
  have hmem : (𝒞'.part xv).image Subtype.val ∈ 𝒞'.parts.image (fun P => P.image Subtype.val) :=
    Finset.mem_image.mpr ⟨𝒞'.part xv, 𝒞'.part_mem.mpr (Finset.mem_univ xv), rfl⟩
  by_cases hSne : S.Nonempty
  · simp only [mergeCluster, Finpartition.ofExistsUnique_parts, hSne, ↓reduceIte, Finset.mem_insert]
    exact Or.inr hmem
  · simp only [mergeCluster, Finpartition.ofExistsUnique_parts, hSne, ↓reduceIte]
    exact hmem

/-- If `B ⊆ S`, then `mergeCluster S 𝒞'` respects `B`. -/
theorem isRespecting_mergeCluster {B S : Finset V} (hBS : B ⊆ S)
    (𝒞' : Clustering (Finset.univ \ S : Finset V)) : IsRespecting B (mergeCluster S 𝒞') := by
  intro u hu v hv
  rw [mergeCluster_part_of_mem 𝒞' (hBS hu), mergeCluster_part_of_mem 𝒞' (hBS hv)]

/-- Exact mistake decomposition of `mergeCluster S 𝒞'`: negative mistakes within `S`, plus
positive edges between `S` and `V \ S`, plus mistakes of `𝒞'` on `G[V \ S]`. -/
theorem SignedGraph.mistakes_mergeCluster (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (S : Finset V) (𝒞' : Clustering (Finset.univ \ S : Finset V)) :
    G.mistakes (mergeCluster S 𝒞') =
      (G.negEdgesWithin S).card + (G.posEdgesBetween S (Finset.univ \ S)).card +
      (G.induceFinset (Finset.univ \ S)).mistakes 𝒞' := by
  have hneg : G.negMistakes (mergeCluster S 𝒞') =
      (G.negEdgesWithin S).card + (G.induceFinset (Finset.univ \ S)).negMistakes 𝒞' := by
    have h2 : 2 * G.negMistakes (mergeCluster S 𝒞') =
        2 * (G.negEdgesWithin S).card +
        2 * (G.induceFinset (Finset.univ \ S)).negMistakes 𝒞' := by
      rw [SignedGraph.two_mul_negMistakes, G.two_mul_card_negEdgesWithin S,
        G.card_negEdgesBetween_eq_sum_left, SignedGraph.two_mul_negMistakes]
      have hsplit : ∑ v : V, (G.negNeighbors v ∩ (mergeCluster S 𝒞').part v).card =
          ∑ v ∈ S, (G.negNeighbors v ∩ (mergeCluster S 𝒞').part v).card +
          ∑ v ∈ Finset.univ \ S, (G.negNeighbors v ∩ (mergeCluster S 𝒞').part v).card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        ext v; simp
      rw [hsplit]
      congr 1
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [mergeCluster_part_of_mem 𝒞' hv]
      · rw [← Finset.sum_coe_sort (Finset.univ \ S) fun v =>
          (G.negNeighbors v ∩ (mergeCluster S 𝒞').part v).card]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hxS : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
        rw [mergeCluster_part_of_notMem 𝒞' hxS]
        refine Finset.card_bij (fun w hw => ⟨w, by
            simp only [Finset.mem_inter, Finset.mem_image] at hw
            rcases hw.2 with ⟨y, _, rfl⟩
            exact y.2⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_inter, mem_negNeighbors, Finset.mem_image, induce_neg,
            SimpleGraph.induce_adj] at hw ⊢
          rcases hw.2 with ⟨y, hy, rfl⟩
          exact ⟨hw.1, hy⟩
        · intro w₁ _ w₂ _ h
          exact congrArg Subtype.val h
        · intro y hy
          simp only [Finset.mem_inter, mem_negNeighbors, induce_neg, SimpleGraph.induce_adj] at hy
          refine ⟨y.1, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_inter, mem_negNeighbors, Finset.mem_image]
          exact ⟨hy.1, y, hy.2, rfl⟩
    omega
  have hpos : G.posMistakes (mergeCluster S 𝒞') =
      (G.posEdgesBetween S (Finset.univ \ S)).card +
      (G.induceFinset (Finset.univ \ S)).posMistakes 𝒞' := by
    have h2 : 2 * G.posMistakes (mergeCluster S 𝒞') =
        2 * (G.posEdgesBetween S (Finset.univ \ S)).card +
        2 * (G.induceFinset (Finset.univ \ S)).posMistakes 𝒞' := by
      rw [SignedGraph.two_mul_posMistakes, SignedGraph.two_mul_posMistakes]
      have hsplit : ∑ v : V, (G.posNeighbors v \ (mergeCluster S 𝒞').part v).card =
          ∑ v ∈ S, (G.posNeighbors v \ (mergeCluster S 𝒞').part v).card +
          ∑ v ∈ Finset.univ \ S, (G.posNeighbors v \ (mergeCluster S 𝒞').part v).card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        ext v; simp
      rw [hsplit]
      have hS : ∑ v ∈ S, (G.posNeighbors v \ (mergeCluster S 𝒞').part v).card =
          (G.posEdgesBetween S (Finset.univ \ S)).card := by
        rw [G.card_posEdgesBetween_eq_sum_left]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [mergeCluster_part_of_mem 𝒞' hv]
        congr 1
        ext w
        simp [Finset.mem_inter, Finset.mem_sdiff]
      have hcomp : ∑ v ∈ Finset.univ \ S, (G.posNeighbors v \ (mergeCluster S 𝒞').part v).card =
          (G.posEdgesBetween S (Finset.univ \ S)).card +
          ∑ x : (Finset.univ \ S : Finset V),
            ((G.induceFinset (Finset.univ \ S)).posNeighbors x \ 𝒞'.part x).card := by
        rw [G.card_posEdgesBetween_eq_sum_right,
          ← Finset.sum_coe_sort (Finset.univ \ S) fun v =>
            (G.posNeighbors v \ (mergeCluster S 𝒞').part v).card,
          ← Finset.sum_coe_sort (Finset.univ \ S) fun v => (G.posNeighbors v ∩ S).card,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hxS : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
        rw [mergeCluster_part_of_notMem 𝒞' hxS]
        let A := G.posNeighbors x.1 \ (𝒞'.part x).image Subtype.val
        have hpart : A = (A \ S) ∪ (A ∩ S) := (Finset.sdiff_union_inter A S).symm
        have hdisj : Disjoint (A \ S) (A ∩ S) := Finset.disjoint_sdiff_inter A S
        rw [show (G.posNeighbors x.1 \ (𝒞'.part x).image Subtype.val).card = A.card from rfl,
          hpart, Finset.card_union_of_disjoint hdisj, add_comm]
        congr 1
        · congr 1
          ext w
          simp only [A, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro ⟨⟨hw, _⟩, hwS⟩
            exact ⟨hw, hwS⟩
          · rintro ⟨hw, hwS⟩
            refine ⟨⟨hw, ?_⟩, hwS⟩
            rintro ⟨y, _, rfl⟩
            exact (Finset.mem_sdiff.mp y.2).2 hwS
        · refine Finset.card_bij (fun w hw => ⟨w,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hw).2⟩⟩) ?_ ?_ ?_
          · intro w hw
            simp only [A, Finset.mem_sdiff, mem_posNeighbors, Finset.mem_image, induce_pos,
              SimpleGraph.induce_adj] at hw ⊢
            exact ⟨hw.1.1, fun hmem => hw.1.2 ⟨⟨w, _⟩, hmem, rfl⟩⟩
          · intro w₁ _ w₂ _ h
            exact congrArg Subtype.val h
          · intro y hy
            simp only [Finset.mem_sdiff, mem_posNeighbors, induce_pos,
              SimpleGraph.induce_adj] at hy
            refine ⟨y.1, ?_, Subtype.ext rfl⟩
            simp only [A, Finset.mem_sdiff, mem_posNeighbors, Finset.mem_image]
            refine ⟨⟨hy.1, ?_⟩, (Finset.mem_sdiff.mp y.2).2⟩
            rintro ⟨z, hz, hzy⟩
            exact hy.2 (Subtype.ext hzy ▸ hz)
      rw [hS, hcomp]
      omega
    omega
  rw [SignedGraph.mistakes_eq_add, SignedGraph.mistakes_eq_add]
  omega

/-- Combine a family of clusterings on the parts of a `Finpartition` of `Finset.univ` into a
single clustering of `V`. -/
def combineClusterings (P : Clustering V) (sub : ∀ U ∈ P.parts, Clustering U) : Clustering V :=
  let lifted (U : Finset V) (hU : U ∈ P.parts) : Finpartition U :=
    Finpartition.ofExistsUnique ((sub U hU).parts.image fun C => C.image Subtype.val)
      (fun C hC => by
        obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hC
        intro v hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
        exact x.2)
      (fun v hv => by
        let xv : U := ⟨v, hv⟩
        refine ⟨((sub U hU).part xv).image Subtype.val,
          ⟨Finset.mem_image.mpr ⟨(sub U hU).part xv, (sub U hU).part_mem.mpr (Finset.mem_univ xv),
            rfl⟩, Finset.mem_image.mpr ⟨xv, (sub U hU).mem_part (Finset.mem_univ xv), rfl⟩⟩, ?_⟩
        intro T ⟨hT, hvT⟩
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨x, hxD, hxv⟩ := Finset.mem_image.mp hvT
        have hxeq : x = xv := Subtype.ext hxv
        rw [hxeq] at hxD
        rw [(sub U hU).part_eq_of_mem hD hxD])
      (by
        intro hmem
        obtain ⟨D, hD, hDe⟩ := Finset.mem_image.mp hmem
        obtain ⟨x, hx⟩ := (sub U hU).nonempty_of_mem_parts hD
        have : x.1 ∈ D.image Subtype.val := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        rw [hDe] at this
        exact Finset.notMem_empty _ this)
  P.bind lifted

/-- Part characterization for `combineClusterings`. -/
theorem combineClusterings_part_eq (P : Clustering V) (sub : ∀ U ∈ P.parts, Clustering U)
    {U : Finset V} (hU : U ∈ P.parts) (x : U) :
    (combineClusterings P sub).part x.1 = ((sub U hU).part x).image Subtype.val := by
  refine Finpartition.part_eq_of_mem _ ?_
    (Finset.mem_image.mpr ⟨x, (sub U hU).mem_part (Finset.mem_univ x), rfl⟩)
  rw [combineClusterings, Finpartition.mem_bind]
  exact ⟨U, hU, Finset.mem_image.mpr ⟨(sub U hU).part x,
    (sub U hU).part_mem.mpr (Finset.mem_univ x), rfl⟩⟩

/-- Exact mistake decomposition of `combineClusterings`: the sum of internal mistakes on each
part `U ∈ P.parts` plus the positive edges of `G` crossing between distinct parts of `P`. -/
theorem SignedGraph.mistakes_combineClusterings (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (P : Clustering V) (sub : ∀ U ∈ P.parts, Clustering U) :
    G.mistakes (combineClusterings P sub) =
      G.posMistakes P + ∑ U ∈ P.parts.attach, (G.induceFinset U.1).mistakes (sub U.1 U.2) := by
  have hneg : G.negMistakes (combineClusterings P sub) =
      ∑ U ∈ P.parts.attach, (G.induceFinset U.1).negMistakes (sub U.1 U.2) := by
    have h2 : 2 * G.negMistakes (combineClusterings P sub) =
        2 * ∑ U ∈ P.parts.attach, (G.induceFinset U.1).negMistakes (sub U.1 U.2) := by
      rw [SignedGraph.two_mul_negMistakes, Finset.mul_sum, sum_univ_eq_sum_parts P,
        ← Finset.sum_attach P.parts]
      refine Finset.sum_congr rfl fun ⟨U, hU⟩ _ => ?_
      rw [SignedGraph.two_mul_negMistakes, ← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [combineClusterings_part_eq P sub hU x]
      refine Finset.card_bij (fun w hw => ⟨w, by
          simp only [Finset.mem_inter, Finset.mem_image] at hw
          rcases hw.2 with ⟨y, _, rfl⟩
          exact y.2⟩) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_inter, mem_negNeighbors, Finset.mem_image, induce_neg,
          SimpleGraph.induce_adj] at hw ⊢
        rcases hw.2 with ⟨y, hy, rfl⟩
        exact ⟨hw.1, hy⟩
      · intro w₁ _ w₂ _ h
        exact congrArg Subtype.val h
      · intro y hy
        simp only [Finset.mem_inter, mem_negNeighbors, induce_neg, SimpleGraph.induce_adj] at hy
        refine ⟨y.1, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_inter, mem_negNeighbors, Finset.mem_image]
        exact ⟨hy.1, y, hy.2, rfl⟩
    omega
  have hpos : G.posMistakes (combineClusterings P sub) =
      G.posMistakes P + ∑ U ∈ P.parts.attach, (G.induceFinset U.1).posMistakes (sub U.1 U.2) := by
    have h2 : 2 * G.posMistakes (combineClusterings P sub) =
        2 * G.posMistakes P +
        2 * ∑ U ∈ P.parts.attach, (G.induceFinset U.1).posMistakes (sub U.1 U.2) := by
      rw [SignedGraph.two_mul_posMistakes, SignedGraph.two_mul_posMistakes, Finset.mul_sum,
        sum_univ_eq_sum_parts P, ← Finset.sum_attach P.parts]
      have hR : ∑ v : V, (G.posNeighbors v \ P.part v).card =
          ∑ U ∈ P.parts.attach, ∑ x : U.1, (G.posNeighbors x.1 \ U.1).card := by
        rw [sum_univ_eq_sum_parts P, ← Finset.sum_attach P.parts]
        refine Finset.sum_congr rfl fun ⟨U, hU⟩ _ => ?_
        rw [← Finset.sum_coe_sort U]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [P.part_eq_of_mem hU x.2]
      rw [hR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨U, hU⟩ _ => ?_
      rw [SignedGraph.two_mul_posMistakes, ← Finset.sum_coe_sort U, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [combineClusterings_part_eq P sub hU x]
      let A := G.posNeighbors x.1 \ ((sub U hU).part x).image Subtype.val
      have hsplit : A = (A \ U) ∪ (A ∩ U) := (Finset.sdiff_union_inter A U).symm
      have hdisj : Disjoint (A \ U) (A ∩ U) := Finset.disjoint_sdiff_inter A U
      rw [show (G.posNeighbors x.1 \ ((sub U hU).part x).image Subtype.val).card = A.card from rfl,
        hsplit, Finset.card_union_of_disjoint hdisj]
      congr 1
      · congr 1
        ext w
        simp only [A, Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro ⟨⟨hw, _⟩, hwU⟩
          exact ⟨hw, hwU⟩
        · rintro ⟨hw, hwU⟩
          refine ⟨⟨hw, ?_⟩, hwU⟩
          rintro ⟨y, _, rfl⟩
          exact hwU y.2
      · refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
        · intro w hw
          simp only [A, Finset.mem_inter, Finset.mem_sdiff, mem_posNeighbors, Finset.mem_image,
            induce_pos, SimpleGraph.induce_adj] at hw ⊢
          exact ⟨hw.1.1, fun hm => hw.1.2 ⟨⟨w, hw.2⟩, hm, rfl⟩⟩
        · intro w₁ _ w₂ _ h
          exact congrArg Subtype.val h
        · intro y hy
          simp only [Finset.mem_sdiff, mem_posNeighbors, induce_pos, SimpleGraph.induce_adj] at hy
          refine ⟨y.1, ?_, Subtype.ext rfl⟩
          simp only [A, Finset.mem_inter, Finset.mem_sdiff, mem_posNeighbors, Finset.mem_image]
          refine ⟨⟨hy.1, ?_⟩, y.2⟩
          rintro ⟨z, hz, hzy⟩
          exact hy.2 (Subtype.ext hzy ▸ hz)
    omega
  simp only [SignedGraph.mistakes_eq_add, Finset.sum_add_distrib]
  omega

/-- Summing restricted mistakes over pairwise disjoint parts of `P` is bounded by `G.mistakes 𝒞`. -/
theorem SignedGraph.sum_mistakes_restrictClustering_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (P : Clustering V) (𝒞 : Clustering V) :
    ∑ U ∈ P.parts.attach, (G.induceFinset U.1).mistakes (restrictClustering 𝒞 U.1) ≤
      G.mistakes 𝒞 := by
  have hpos : ∑ U ∈ P.parts.attach,
      (G.induceFinset U.1).posMistakes (restrictClustering 𝒞 U.1) ≤ G.posMistakes 𝒞 := by
    have h2 : 2 * ∑ U ∈ P.parts.attach,
        (G.induceFinset U.1).posMistakes (restrictClustering 𝒞 U.1) ≤ 2 * G.posMistakes 𝒞 := by
      rw [Finset.mul_sum, SignedGraph.two_mul_posMistakes, sum_univ_eq_sum_parts P,
        ← Finset.sum_attach P.parts]
      refine Finset.sum_le_sum fun ⟨U, hU⟩ _ => ?_
      rw [SignedGraph.two_mul_posMistakes, ← Finset.sum_coe_sort U]
      refine Finset.sum_le_sum fun x _ => ?_
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro y hy
      simp only [Finset.mem_coe, Finset.mem_sdiff, mem_posNeighbors, induce_pos,
        SimpleGraph.induce_adj] at hy ⊢
      refine ⟨hy.1, fun hyC => hy.2 ?_⟩
      rw [Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ y) (Finset.mem_univ x),
        restrictClustering_part_eq_iff]
      exact (𝒞.mem_part_iff_part_eq_part (Finset.mem_univ y.1) (Finset.mem_univ x.1)).mp hyC
    omega
  have hneg : ∑ U ∈ P.parts.attach,
      (G.induceFinset U.1).negMistakes (restrictClustering 𝒞 U.1) ≤ G.negMistakes 𝒞 := by
    have h2 : 2 * ∑ U ∈ P.parts.attach,
        (G.induceFinset U.1).negMistakes (restrictClustering 𝒞 U.1) ≤ 2 * G.negMistakes 𝒞 := by
      rw [Finset.mul_sum, SignedGraph.two_mul_negMistakes, sum_univ_eq_sum_parts P,
        ← Finset.sum_attach P.parts]
      refine Finset.sum_le_sum fun ⟨U, hU⟩ _ => ?_
      rw [SignedGraph.two_mul_negMistakes, ← Finset.sum_coe_sort U]
      refine Finset.sum_le_sum fun x _ => ?_
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro y hy
      simp only [Finset.mem_coe, Finset.mem_inter, mem_negNeighbors, induce_neg,
        SimpleGraph.induce_adj] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have heq := (Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ y)
        (Finset.mem_univ x)).mp hy.2
      rw [restrictClustering_part_eq_iff] at heq
      exact (𝒞.mem_part_iff_part_eq_part (Finset.mem_univ y.1) (Finset.mem_univ x.1)).mpr heq
    omega
  simp only [SignedGraph.mistakes_eq_add, Finset.sum_add_distrib]
  omega

end Papers.arxiv_2503_00281
