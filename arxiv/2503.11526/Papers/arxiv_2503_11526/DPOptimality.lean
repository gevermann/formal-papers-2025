module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Dynamic-Programming Values and Optimality Equations

This module proves that the combinatorial optimal chain-partition cost `F[v]` (`dpVal`) and
constrained top-chain cost `cost(v, i)` (`dpCost`) satisfy the dynamic-programming equations
(`eqn:F-cost`), (`eq:F_pre`), (`eq:cost`), and (`eq:chainsum`) of Ruixi Luo, Taikun Zhu, and
Kai Jin, *Sum-of-Max Chain Partition of a Tree* (`arXiv:2503.11526`, Section 2 and Section 4).

## Main definitions

* `Papers.arxiv_2503_11526.dpVal`: minimum total chain-partition cost `F[v]` over all valid
  chain partitions of `T_v`.
* `Papers.arxiv_2503_11526.dpCost`: minimum total chain-partition cost `cost(v, i)` over all
  valid chain partitions of `T_v` containing the top chain `T[v, i]`.
* `Papers.arxiv_2503_11526.chainsum`: boundary sum `sum(v, i) = ∑_{j ∈ chainBoundary v i} F[j]`.
* `Papers.arxiv_2503_11526.assemblePartition`, `restrictPartition`: exact bijection between
  chain partitions of `T_v` containing `T[v, i]` and tuples of sub-partitions of the boundary
  subtrees `T_j`.

## Main results

* `Papers.arxiv_2503_11526.isLeast_dpVal_max`, `isLeast_dpVal_dominant`: `dpVal` attains the
  exact combinatorial minimum for Problem 1 (`rk = s`) and Problem 2 (`rk` injective).
* `Papers.arxiv_2503_11526.dpVal_eq_inf_dpCost`: Equations (`eqn:F-cost`) and (`eq:F_pre`).
* `Papers.arxiv_2503_11526.dpCost_of_mem_winStar`, `dpCost_of_mem_winMinus`, `dpCost_self`:
  Equations (`eq:cost`) and (`eq:chainsum`).
-/

public section

namespace Papers.arxiv_2503_11526

open SimpleGraph

section DPOptimality

variable {V W S R : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

private noncomputable def dpValRange (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) [AddCommMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v : V) : Set S :=
  Set.range (partitionRankMaxCost (hT := hT) (r := r) (w := w) (w₀ := w₀) (v := v) s rk)

private theorem dpValRange_finite (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) [AddCommMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v : V) :
    (dpValRange hT r w w₀ s rk v).Finite :=
  Set.finite_range _

private theorem dpValRange_nonempty (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀) [AddCommMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v : V) :
    (dpValRange_finite hT r w w₀ s rk v).toFinset.Nonempty := by
  rw [Set.Finite.toFinset_nonempty]
  have : Nonempty (ChainPartition hT r w w₀ v) := nonempty_chainPartition hT r w w₀ hw v
  exact Set.range_nonempty _

/-- The optimal total cost `F[v]` of a valid chain partition of `T_v` under the unified
`rankMaxChainCost` objective (`main.tex:192`). -/
noncomputable def dpVal (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v : V) : S :=
  (dpValRange_finite hT r w w₀ s rk v).toFinset.min'
    (dpValRange_nonempty hT r w w₀ hw s rk v)

/-- `F[v]` is a lower bound on the cost of every valid chain partition of `T_v`. -/
theorem dpVal_le_partitionCost {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) {v : V} (P : ChainPartition hT r w w₀ v) :
    dpVal hT r w w₀ hw s rk v ≤ partitionRankMaxCost s rk P := by
  unfold dpVal
  exact Finset.min'_le _ _
    ((Set.Finite.mem_toFinset (dpValRange_finite hT r w w₀ s rk v)).mpr ⟨P, rfl⟩)

/-- There exists an optimal chain partition of `T_v` attaining `F[v]`. -/
theorem exists_opt_chainPartition (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v : V) :
    ∃ P : ChainPartition hT r w w₀ v,
      partitionRankMaxCost s rk P = dpVal hT r w w₀ hw s rk v := by
  have hmem : dpVal hT r w w₀ hw s rk v ∈
      (dpValRange_finite hT r w w₀ s rk v).toFinset :=
    Finset.min'_mem _ (dpValRange_nonempty hT r w w₀ hw s rk v)
  exact (Set.Finite.mem_toFinset (dpValRange_finite hT r w w₀ s rk v)).mp hmem

/-- `dpVal` with `rk = s` is the exact optimal sum-of-max chain partition cost (Problem 1). -/
theorem isLeast_dpVal_max (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] (s : V → S) (v : V) :
    (∀ P : ChainPartition hT r w w₀ v, dpVal hT r w w₀ hw s s v ≤ partitionMaxCost s P) ∧
      ∃ P : ChainPartition hT r w w₀ v, partitionMaxCost s P = dpVal hT r w w₀ hw s s v := by
  refine ⟨fun P ↦ ?_, ?_⟩
  · rw [← partitionRankMaxCost_eq_max]
    exact dpVal_le_partitionCost hw s s P
  · obtain ⟨P, hP⟩ := exists_opt_chainPartition hT r w w₀ hw s s v
    exact ⟨P, (partitionRankMaxCost_eq_max s P).symm.trans hP⟩

/-- `dpVal` with injective `rk` is the exact optimal sum-of-dominant chain partition cost
(Problem 2). -/
theorem isLeast_dpVal_dominant (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) {rk : V → R} (hrk : Function.Injective rk) (v : V) :
    (∀ P : ChainPartition hT r w w₀ v,
        dpVal hT r w w₀ hw s rk v ≤ partitionDominantCost s rk P) ∧
      ∃ P : ChainPartition hT r w w₀ v,
        partitionDominantCost s rk P = dpVal hT r w w₀ hw s rk v := by
  refine ⟨fun P ↦ ?_, ?_⟩
  · rw [← partitionRankMaxCost_eq_dominant s hrk]
    exact dpVal_le_partitionCost hw s rk P
  · obtain ⟨P, hP⟩ := exists_opt_chainPartition hT r w w₀ hw s rk v
    exact ⟨P, (partitionRankMaxCost_eq_dominant s hrk P).symm.trans hP⟩

/-- Assemble a chain partition of `T_v` containing top chain `T[v, i]` from sub-partitions of
each boundary subtree `T_j` (`j ∈ chainBoundary hT r v i`). -/
noncomputable def assemblePartition {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v i : V}
    (hi : i ∈ window hT r w w₀ v)
    (sub : ∀ j ∈ chainBoundary hT r v i, ChainPartition hT r w w₀ j) :
    ChainPartition hT r w w₀ v where
  parts := insert (chainVertices hT r v i)
    ((chainBoundary hT r v i).attach.biUnion fun j ↦ (sub j.1 j.2).parts)
  all_chain C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact (isChain_iff_exists_chainVertices hT r _).mpr
        ⟨v, i, (mem_window.mp hi).1, rfl⟩
    · obtain ⟨j, _, hCj⟩ := Finset.mem_biUnion.mp hC'
      exact (sub j.1 j.2).all_chain C hCj
  weight_le C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact (chainWeight_eq_sum hT r w v i) ▸ (mem_window.mp hi).2
    · obtain ⟨j, _, hCj⟩ := Finset.mem_biUnion.mp hC'
      exact (sub j.1 j.2).weight_le C hCj
  pairwise_disjoint := by
    intro C₁ hC₁ C₂ hC₂ hne
    have hsub_part : ∀ (j : {x // x ∈ chainBoundary hT r v i}) {C},
        C ∈ (sub j.1 j.2).parts → C ⊆ subtreeFinset hT r j.1 := fun j C hC u hu ↦ by
      rw [← (sub j.1 j.2).biUnion_eq]
      exact Finset.mem_biUnion.mpr ⟨C, hC, hu⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hC₁) with rfl | hC₁' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hC₂) with rfl | hC₂'
    · exact (hne rfl).elim
    · obtain ⟨j, _, hCj⟩ := Finset.mem_biUnion.mp hC₂'
      exact (Disjoint.mono_left (hsub_part j hCj)
        (subtree_disjoint_chain_of_mem_chainBoundary j.2)).symm
    · obtain ⟨j, _, hCj⟩ := Finset.mem_biUnion.mp hC₁'
      exact Disjoint.mono_left (hsub_part j hCj)
        (subtree_disjoint_chain_of_mem_chainBoundary j.2)
    · obtain ⟨j₁, _, hCj₁⟩ := Finset.mem_biUnion.mp hC₁'
      obtain ⟨j₂, _, hCj₂⟩ := Finset.mem_biUnion.mp hC₂'
      by_cases hjeq : j₁ = j₂
      · subst hjeq
        exact (sub j₁.1 j₁.2).pairwise_disjoint hCj₁ hCj₂ hne
      · have hne' : j₁.1 ≠ j₂.1 := fun h ↦ hjeq (Subtype.ext h)
        exact Disjoint.mono (hsub_part j₁ hCj₁) (hsub_part j₂ hCj₂)
          (pairwiseDisjoint_subtree_chainBoundary hT r v i j₁.2 j₂.2 hne')
  biUnion_eq := by
    have hvi := (mem_window.mp hi).1
    ext u
    simp only [Finset.biUnion_insert, Finset.biUnion_biUnion, Finset.mem_union, id_eq]
    by_cases hu : u ∈ chainVertices hT r v i
    · simp [hu, chainVertices_subset_subtree hu]
    · simp only [hu, false_or]
      have hiff : u ∈ subtreeFinset hT r v ↔ u ∈ subtreeFinset hT r v \ chainVertices hT r v i :=
        by simp [hu]
      rw [hiff, subtree_sdiff_chainVertices_eq_biUnion hT hvi]
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, hj, C, hCj, huC⟩
        exact ⟨j, hj, (sub j hj).biUnion_eq ▸ Finset.mem_biUnion.mpr ⟨C, hCj, huC⟩⟩
      · rintro ⟨j, hj, huj⟩
        rw [← (sub j hj).biUnion_eq, Finset.mem_biUnion] at huj
        obtain ⟨C, hCj, huC⟩ := huj
        exact ⟨j, hj, C, hCj, huC⟩

/-- The cost of an assembled partition equals the top chain's cost plus the sum of the
boundary sub-partition costs. -/
theorem partitionRankMaxCost_assemblePartition {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v i : V}
    [AddCommMonoid S] [LinearOrder R] (s : V → S) (rk : V → R)
    (hi : i ∈ window hT r w w₀ v)
    (sub : ∀ j ∈ chainBoundary hT r v i, ChainPartition hT r w w₀ j) :
    partitionRankMaxCost s rk (assemblePartition hi sub) =
      rankMaxChainCost T r s rk (chainVertices hT r v i)
          (chainVertices_nonempty (mem_window.mp hi).1) +
        ∑ j ∈ (chainBoundary hT r v i).attach, partitionRankMaxCost s rk (sub j.1 j.2) := by
  classical
  let f : Finset V → S := fun C ↦
    if hC : C.Nonempty then rankMaxChainCost T r s rk C hC else 0
  have hcost_eq : ∀ {u} (Q : ChainPartition hT r w w₀ u),
      partitionRankMaxCost s rk Q = ∑ C ∈ Q.parts, f C := fun Q ↦
    partitionRankMaxCost_eq_sum_of_agree s rk Q f (fun C hC ↦ by simp [f, hC])
  rw [hcost_eq]
  have hsub_part : ∀ (j : {x // x ∈ chainBoundary hT r v i}) {C},
      C ∈ (sub j.1 j.2).parts → C ⊆ subtreeFinset hT r j.1 := fun j C hC u hu ↦ by
    rw [← (sub j.1 j.2).biUnion_eq]
    exact Finset.mem_biUnion.mpr ⟨C, hC, hu⟩
  have hnot_mem : chainVertices hT r v i ∉
      (chainBoundary hT r v i).attach.biUnion (fun j ↦ (sub j.1 j.2).parts) := by
    intro hmem
    obtain ⟨j, _, hCj⟩ := Finset.mem_biUnion.mp hmem
    have hv_in : v ∈ subtreeFinset hT r j.1 :=
      hsub_part j hCj (left_mem_chainVertices (mem_window.mp hi).1)
    exact Finset.disjoint_left.mp (subtree_disjoint_chain_of_mem_chainBoundary j.2)
      hv_in (left_mem_chainVertices (mem_window.mp hi).1)
  have hdisj :
      ((chainBoundary hT r v i).attach : Set {x // x ∈ chainBoundary hT r v i}).PairwiseDisjoint
        (fun j ↦ (sub j.1 j.2).parts) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    obtain ⟨x, hx⟩ := ((sub j₁.1 j₁.2).all_chain C hC₁).nonempty
    exact Finset.disjoint_left.mp
      (pairwiseDisjoint_subtree_chainBoundary hT r v i j₁.2 j₂.2 (fun h ↦ hne (Subtype.ext h)))
      (hsub_part j₁ hC₁ hx) (hsub_part j₂ hC₂ hx)
  change ∑ C ∈ insert (chainVertices hT r v i)
      ((chainBoundary hT r v i).attach.biUnion fun j ↦ (sub j.1 j.2).parts), f C = _
  rw [Finset.sum_insert hnot_mem, Finset.sum_biUnion hdisj]
  have htop : f (chainVertices hT r v i) =
      rankMaxChainCost T r s rk (chainVertices hT r v i)
        (chainVertices_nonempty (mem_window.mp hi).1) := by
    simp [f, chainVertices_nonempty (mem_window.mp hi).1]
  rw [htop]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hcost_eq (sub j.1 j.2)).symm

/-- Restrict a chain partition `P` of `T_v` containing `T[v, i]` to each boundary subtree `T_j`. -/
noncomputable def restrictPartition {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v i : V}
    (P : ChainPartition hT r w w₀ v) (htop : chainVertices hT r v i ∈ P.parts)
    {j : V} (hj : j ∈ chainBoundary hT r v i) : ChainPartition hT r w w₀ j where
  parts := P.parts.filter fun C ↦ C ⊆ subtreeFinset hT r j
  all_chain C hC := P.all_chain C (Finset.mem_filter.mp hC).1
  weight_le C hC := P.weight_le C (Finset.mem_filter.mp hC).1
  pairwise_disjoint := P.pairwise_disjoint.subset (Finset.filter_subset _ _)
  biUnion_eq := by
    have hvi : hT.IsAncestor r v i := by
      obtain ⟨x, hx⟩ := (P.all_chain _ htop).nonempty
      exact hT.isAncestor_trans (mem_chainVertices.mp hx).1 (mem_chainVertices.mp hx).2
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
    constructor
    · rintro ⟨C, ⟨_, hCsub⟩, huC⟩
      exact hCsub huC
    · intro huj
      have hu_sub : u ∈ subtreeFinset hT r v :=
        mem_subtreeFinset.mpr (hT.isAncestor_trans
          (mem_subtreeFinset.mp (chainBoundary_subset_subtree hj)) (mem_subtreeFinset.mp huj))
      rw [← P.biUnion_eq, Finset.mem_biUnion] at hu_sub
      obtain ⟨C, hC_mem, huC⟩ := hu_sub
      have hC_ne : C ≠ chainVertices hT r v i := by
        rintro rfl
        exact Finset.disjoint_left.mp (subtree_disjoint_chain_of_mem_chainBoundary hj) huj huC
      have hC_sub_sdiff : C ⊆ subtreeFinset hT r v \ chainVertices hT r v i := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [← P.biUnion_eq]
          exact Finset.mem_biUnion.mpr ⟨C, hC_mem, hx⟩
        · exact Finset.disjoint_left.mp (P.pairwise_disjoint hC_mem htop hC_ne) hx
      obtain ⟨j', ⟨hj', hC_j'⟩, _⟩ :=
        existsUnique_boundary_of_chain_subset_sdiff hT hvi (P.all_chain C hC_mem) hC_sub_sdiff
      have hjj' : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (pairwiseDisjoint_subtree_chainBoundary hT r v i hj' hj hne) (hC_j' huC) huj
      exact ⟨C, ⟨hC_mem, hjj' ▸ hC_j'⟩, huC⟩

/-- Reassembling the restrictions of `P` reproduces `P` identically. -/
theorem assemblePartition_restrictPartition {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v i : V}
    (P : ChainPartition hT r w w₀ v) (htop : chainVertices hT r v i ∈ P.parts)
    (hi : i ∈ window hT r w w₀ v) :
    assemblePartition hi (fun _ hj ↦ restrictPartition P htop hj) = P := by
  have hvi := (mem_window.mp hi).1
  ext C
  change C ∈ insert (chainVertices hT r v i)
      ((chainBoundary hT r v i).attach.biUnion fun j ↦ (restrictPartition P htop j.2).parts) ↔
    C ∈ P.parts
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    restrictPartition, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨_, _, hC, _⟩)
    · exact htop
    · exact hC
  · intro hC
    by_cases hEq : C = chainVertices hT r v i
    · exact Or.inl hEq
    · refine Or.inr ?_
      have hC_sub_sdiff : C ⊆ subtreeFinset hT r v \ chainVertices hT r v i := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [← P.biUnion_eq]
          exact Finset.mem_biUnion.mpr ⟨C, hC, hx⟩
        · exact Finset.disjoint_left.mp (P.pairwise_disjoint hC htop hEq) hx
      obtain ⟨j, ⟨hj, hCj⟩, _⟩ :=
        existsUnique_boundary_of_chain_subset_sdiff hT hvi (P.all_chain C hC) hC_sub_sdiff
      exact ⟨j, hj, hC, hCj⟩

/-- The boundary sum `sum(v, i) = ∑_{j ∈ chainBoundary v i} F[j]` (`eq:chainsum`,
`main.tex:234`). -/
noncomputable def chainsum (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v i : V) : S :=
  ∑ j ∈ chainBoundary hT r v i, dpVal hT r w w₀ hw s rk j

/-- Characterization of `chainsum` as the sum of `dpVal` over `chainBoundary`. -/
theorem chainsum_eq_sum (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v i : V) :
    chainsum hT r w w₀ hw s rk v i =
      ∑ j ∈ chainBoundary hT r v i, dpVal hT r w w₀ hw s rk j := by rfl

private def dpCostSet (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) [AddCommMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v i : V) : Set S :=
  {c | ∃ P : ChainPartition hT r w w₀ v,
    chainVertices hT r v i ∈ P.parts ∧ partitionRankMaxCost s rk P = c}

private theorem dpCostSet_finite (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) [AddCommMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v i : V) :
    (dpCostSet hT r w w₀ s rk v i).Finite :=
  (dpValRange_finite hT r w w₀ s rk v).subset (fun _ ⟨P, _, hP⟩ ↦ ⟨P, hP⟩)

private theorem dpCostSet_nonempty (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀) [AddCommMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) {v i : V} (hi : i ∈ window hT r w w₀ v) :
    (dpCostSet_finite hT r w w₀ s rk v i).toFinset.Nonempty := by
  rw [Set.Finite.toFinset_nonempty]
  let P0 := assemblePartition hi (fun j _ ↦ singletonPartition hT r w w₀ hw j)
  exact ⟨partitionRankMaxCost s rk P0, P0, Finset.mem_insert_self _ _, rfl⟩

/-- The minimum cost `cost(v, i)` to partition `T_v` into chains one of which equals `T[v, i]`
(`main.tex:197`). Defaults to `0` when `i ∉ win_v`. -/
noncomputable def dpCost (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v i : V) : S := by
  classical
  exact if hi : i ∈ window hT r w w₀ v then
    (dpCostSet_finite hT r w w₀ s rk v i).toFinset.min'
      (dpCostSet_nonempty hT r w w₀ hw s rk hi)
  else
    0

theorem dpCost_le_of_mem {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) {v i : V} (hi : i ∈ window hT r w w₀ v)
    (P : ChainPartition hT r w w₀ v) (htop : chainVertices hT r v i ∈ P.parts) :
    dpCost hT r w w₀ hw s rk v i ≤ partitionRankMaxCost s rk P := by
  classical
  simp only [dpCost, hi, ↓reduceDIte]
  exact Finset.min'_le _ _
    ((Set.Finite.mem_toFinset (dpCostSet_finite hT r w w₀ s rk v i)).mpr ⟨P, htop, rfl⟩)

theorem exists_opt_withTopChain {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) {v i : V} (hi : i ∈ window hT r w w₀ v) :
    ∃ P : ChainPartition hT r w w₀ v,
      chainVertices hT r v i ∈ P.parts ∧
      partitionRankMaxCost s rk P = dpCost hT r w w₀ hw s rk v i := by
  classical
  have hmem := Finset.min'_mem _ (dpCostSet_nonempty hT r w w₀ hw s rk hi)
  have hspec := (Set.Finite.mem_toFinset (dpCostSet_finite hT r w w₀ s rk v i)).mp hmem
  simpa only [dpCost, hi, ↓reduceDIte, dpCostSet, Set.mem_ofPred_eq] using hspec

/-- **Equations (`eqn:F-cost`) and (`eq:F_pre`)** (`main.tex:199-221`):
`F[v] = min_{i ∈ win_v} cost(v, i)`. -/
theorem dpVal_eq_inf_dpCost (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v : V) :
    dpVal hT r w w₀ hw s rk v =
      (window hT r w w₀ v).inf' (window_nonempty (hw v))
        (fun i ↦ dpCost hT r w w₀ hw s rk v i) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    obtain ⟨P, _, hP⟩ := exists_opt_withTopChain hw s rk hi
    exact hP ▸ dpVal_le_partitionCost hw s rk P
  · obtain ⟨P, hP⟩ := exists_opt_chainPartition hT r w w₀ hw s rk v
    obtain ⟨i, hvi, htop⟩ := exists_topChain_of_chainPartition P
    have hi : i ∈ window hT r w w₀ v :=
      mem_window.mpr ⟨hvi, (chainWeight_eq_sum hT r w v i).symm ▸ P.weight_le _ htop⟩
    calc (window hT r w w₀ v).inf' (window_nonempty (hw v))
            (fun i ↦ dpCost hT r w w₀ hw s rk v i)
        ≤ dpCost hT r w w₀ hw s rk v i := Finset.inf'_le _ hi
      _ ≤ partitionRankMaxCost s rk P := dpCost_le_of_mem hw s rk hi P htop
      _ = dpVal hT r w w₀ hw s rk v := hP

private theorem dpCost_eq_chainsum_add_rankMaxChainCost (hT : T.IsTree) (r : V)
    [AddCommMonoid W] [Preorder W] (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) {v i : V} (hi : i ∈ window hT r w w₀ v) :
    dpCost hT r w w₀ hw s rk v i =
      chainsum hT r w w₀ hw s rk v i +
        rankMaxChainCost T r s rk (chainVertices hT r v i)
          (chainVertices_nonempty (mem_window.mp hi).1) := by
  refine le_antisymm ?_ ?_
  · choose sub hsub using fun j : {x // x ∈ chainBoundary hT r v i} ↦
      exists_opt_chainPartition hT r w w₀ hw s rk j.1
    let P := assemblePartition hi (fun j hj ↦ sub ⟨j, hj⟩)
    have hle := dpCost_le_of_mem hw s rk hi P (Finset.mem_insert_self _ _)
    rw [partitionRankMaxCost_assemblePartition s rk hi, add_comm] at hle
    have hsum : ∑ j ∈ (chainBoundary hT r v i).attach,
        partitionRankMaxCost s rk (sub j) = chainsum hT r w w₀ hw s rk v i := by
      unfold chainsum
      rw [← Finset.sum_attach (chainBoundary hT r v i)]
      exact Finset.sum_congr rfl fun j _ ↦ hsub j
    rwa [hsum] at hle
  · obtain ⟨P, htop, hP⟩ := exists_opt_withTopChain hw s rk hi
    rw [← hP, ← assemblePartition_restrictPartition P htop hi,
      partitionRankMaxCost_assemblePartition s rk hi, add_comm]
    refine add_le_add_right ?_ _
    unfold chainsum
    rw [← Finset.sum_attach (chainBoundary hT r v i)]
    exact Finset.sum_le_sum fun j _ ↦ dpVal_le_partitionCost hw s rk _

/-- **Equation (`eq:cost`), case `i ∈ win*_v`** (`main.tex:227`):
`cost(v, i) = sum(v, i) + s_i`. -/
theorem dpCost_of_mem_winStar {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) {v i : V} (hi : i ∈ winStar hT r w w₀ rk v) :
    dpCost hT r w w₀ hw s rk v i = chainsum hT r w w₀ hw s rk v i + s i := by
  obtain ⟨hi_win, hi_max⟩ := mem_winStar.mp hi
  rw [dpCost_eq_chainsum_add_rankMaxChainCost hT r w w₀ hw s rk hi_win,
    rankMaxChainCost_eq, rankMaxVertex_chainVertices_of_isRankMaximal hT rk hi_max]

/-- **Equation (`eq:cost`), case `i ∈ win⁻_v`** (`main.tex:228`):
`cost(v, i) = sum(v, i) + s_{next_v(i)}`. -/
theorem dpCost_of_mem_winMinus {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) {v i : V} (hi : i ∈ winMinus hT r w w₀ rk v) :
    dpCost hT r w w₀ hw s rk v i =
      chainsum hT r w w₀ hw s rk v i + s (nextRankMax hT r rk v i) := by
  obtain ⟨hi_win, hi_not⟩ := mem_winMinus.mp hi
  rw [dpCost_eq_chainsum_add_rankMaxChainCost hT r w w₀ hw s rk hi_win,
    rankMaxChainCost_eq,
    rankMaxVertex_chainVertices_of_not_isRankMaximal hT rk (mem_window.mp hi_win).1 hi_not]

/-- At `i = v`, `cost(v, v) = (∑_{c ∈ Child(v)} F[c]) + s_v`. -/
theorem dpCost_self (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (v : V) :
    dpCost hT r w w₀ hw s rk v v =
      (∑ c ∈ childrenOf hT r v, dpVal hT r w w₀ hw s rk c) + s v := by
  rw [dpCost_of_mem_winStar hw s rk (self_mem_winStar (hw v)), chainsum, chainBoundary_self]

end DPOptimality

end Papers.arxiv_2503_11526
