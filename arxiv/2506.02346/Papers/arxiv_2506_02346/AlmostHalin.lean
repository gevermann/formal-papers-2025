module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Alejandro-Soto, Joel Antonio
   Trejo-Sanchez, Carlos Segura, "A Practical Linear Time Algorithm for Optimal Tree
   Decomposition of Halin Graphs", arXiv:2506.02346, https://arxiv.org/abs/2506.02346. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02346.AdjacencyOrder

/-!
# Almost Halin Subgraphs

This module formalizes Section 5 (Definitions 5–8) of Alejandro-Soto, Trejo-Sanchez, and Segura
(`arXiv:2506.02346`), defining Almost Halin subgraphs `AH_1(v, i, j)` and `AH_2(v, i, j)`,
their well-definedness characterization, their representative vertex sets, the `StrictlySmallerAH`
relation, and the exact vertex/edge decomposition identities underlying the recursive branches of
`Ah-Td`.

## Main definitions

- `Papers.arxiv_2506_02346.AHType`: Type 1 or Type 2 Almost Halin indicator.
- `Papers.arxiv_2506_02346.AdjacencyOrder.skeletonBlockVerts`: Skeleton vertex block
  `{v} ∪ ⋃_{k=i}^j V(T_{c_{v, k}})`.
- `Papers.arxiv_2506_02346.AdjacencyOrder.omegaVertex`: The third representative `ω_t(v, j)`.
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahVerts`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.ahSubgraph`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.ahGraph`: Definitions 5 and 6 (`AH_1`, `AH_2`).
- `Papers.arxiv_2506_02346.AdjacencyOrder.IsWellDefinedAH`: Well-definedness predicate.
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahReps`: Definition 7 (representatives).
- `Papers.arxiv_2506_02346.AdjacencyOrder.StrictlySmallerAH`: Definition 8.

## Main results

- `Papers.arxiv_2506_02346.AdjacencyOrder.ahSubgraph_ne_top_iff`: `AH_t(v, i, j) ≠ H` iff
  `IsWellDefinedAH t v i j`.
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahSubgraph_adj_one_dep` and
  `Papers.arxiv_2506_02346.AdjacencyOrder.ahSubgraph_adj_two_dep`: Exact edge decompositions
  for the 1-dependency and 2-dependency recursive calls of `Ah-Td`.
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahVerts_two_dep`: Exact vertex union and intersection
  `V(AH_1(v, i, i)) ∩ V(AH_t(v, i + 1, j)) = {v, l_{c_{v, i + 1}, 1}}`.
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahVerts_left_eq_of_leaf_next`: Exact equality of
  vertex sets when `t = type2`, `j = i + 1`, and `c_{v, i + 1}` is a leaf (Formalization Note 2).
-/

public section

namespace Papers.arxiv_2506_02346

open SimpleGraph

/-- Indicator distinguishing Almost Halin type 1 (`AH_1`) and type 2 (`AH_2`) subgraphs
(Definitions 5–6, `main.tex:350-357`). -/
inductive AHType where
  /-- Almost Halin type 1 (`AH_1`), including the extra leaf `ω_1(v, j) = l_{c_{v, j}, ∞}⁺` and
  the single edge connecting it to `l_{c_{v, j}, ∞}`. -/
  | type1
  /-- Almost Halin type 2 (`AH_2`), with `ω_2(v, j) = l_{c_{v, j}, ∞}` and no extra leaf. -/
  | type2
  deriving DecidableEq, Repr

namespace AdjacencyOrder

variable {V : Type*} [Fintype V] [DecidableEq V] {H : HalinGraph V}

/-! ### Skeleton Block Vertices and Interval Properties -/

/-- The skeleton vertex block `V_0(v, i, j) = {v} ∪ ⋃_{k=i}^j V(T_{c_{v, k}})` for children
`c_{v, i}, …, c_{v, j}` of `v`. -/
noncomputable def skeletonBlockVerts (O : AdjacencyOrder H) (v : V) (i j : ℕ) : Finset V := by
  classical
  exact insert v (((Finset.Icc i j).filter
    (fun k ↦ 1 ≤ k ∧ k ≤ childCount H.isTree O.root v)).biUnion fun k ↦
      if hk : 1 ≤ k ∧ k ≤ childCount H.isTree O.root v then
        subtreeFinset H.isTree O.root (O.childAt v k hk.1 hk.2)
      else ∅)

/-- Membership characterization for `O.skeletonBlockVerts v i j`. -/
theorem mem_skeletonBlockVerts_iff (O : AdjacencyOrder H) {v : V} {i j : ℕ} {u : V} :
    u ∈ O.skeletonBlockVerts v i j ↔
      u = v ∨ ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ childCount H.isTree O.root v),
        i ≤ k ∧ k ≤ j ∧ u ∈ subtreeFinset H.isTree O.root (O.childAt v k hk1 hk2) := by
  classical
  simp only [skeletonBlockVerts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_Icc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, ⟨⟨hik, hkj⟩, hk1, hk2⟩, hu⟩
    simp only [hk1, hk2, and_self, ↓reduceDIte] at hu
    exact ⟨k, hk1, hk2, hik, hkj, hu⟩
  · rintro ⟨k, hk1, hk2, hik, hkj, hu⟩
    refine ⟨k, ⟨⟨hik, hkj⟩, hk1, hk2⟩, ?_⟩
    simp only [hk1, hk2, and_self, ↓reduceDIte]
    exact hu

/-- Subtree finsets of distinct children of `v` are disjoint. -/
theorem disjoint_subtreeFinset_childAt (O : AdjacencyOrder H) (v : V) {k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁2 : k₁ ≤ childCount H.isTree O.root v)
    (hk₂1 : 1 ≤ k₂) (hk₂2 : k₂ ≤ childCount H.isTree O.root v) (hne : k₁ ≠ k₂) :
    Disjoint (subtreeFinset H.isTree O.root (O.childAt v k₁ hk₁1 hk₁2))
      (subtreeFinset H.isTree O.root (O.childAt v k₂ hk₂1 hk₂2)) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  exact Set.disjoint_left.mp
    (H.isTree.disjoint_sector_of_isChild_ne (O.isChild_childAt v k₁ hk₁1 hk₁2)
      (O.isChild_childAt v k₂ hk₂1 hk₂2) (O.childAt_ne_of_ne v hk₁1 hk₁2 hk₂1 hk₂2 hne))
    ((mem_subtreeFinset_iff H.isTree).mp hu₁) ((mem_subtreeFinset_iff H.isTree).mp hu₂)

/-- `v` never lies in the subtree of any of its children. -/
theorem notMem_subtreeFinset_childAt (O : AdjacencyOrder H) (v : V) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ childCount H.isTree O.root v) :
    v ∉ subtreeFinset H.isTree O.root (O.childAt v k hk1 hk2) := by
  rw [mem_subtreeFinset_iff]
  exact H.isTree.notMem_sector_of_isChild (O.isChild_childAt v k hk1 hk2)

/-- If `v` has a child (`0 < childCount v`), then `v` is an internal vertex of `H.skeleton`. -/
theorem isInternal_of_childCount_pos (O : AdjacencyOrder H) {v : V}
    (hpos : 0 < childCount H.isTree O.root v) : IsInternal H.skeleton v := by
  rw [isInternal_iff]
  intro hleaf
  by_cases hvr : v = O.root
  · exact isInternal_iff.mp O.root_internal (hvr ▸ hleaf)
  · have := (isLeaf_iff_childCount_eq_zero H.isTree hvr).mp hleaf
    omega

/-- A leaf belongs to `O.skeletonBlockVerts v i j` if and only if its `x`-value lies in the
contiguous interval `[xMin c_{v, i}, xMax c_{v, j}]`. -/
theorem mem_skeletonBlockVerts_of_isLeaf_iff (O : AdjacencyOrder H) {v : V} {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v)
    {u : V} (hu : IsLeaf H.skeleton u) :
    u ∈ O.skeletonBlockVerts v i j ↔
      O.xMin (O.childAt v i hi1 (by omega)) ≤ O.leafX u ∧
      O.leafX u ≤ O.xMax (O.childAt v j (by omega) hj) := by
  have hv_int : IsInternal H.skeleton v := O.isInternal_of_childCount_pos (by omega)
  have huv : u ≠ v := fun h ↦ isInternal_iff.mp hv_int (h ▸ hu)
  rw [O.mem_skeletonBlockVerts_iff]
  constructor
  · rintro (rfl | ⟨k, hk1, hk2, hik, hkj, hmem⟩)
    · exact absurd rfl huv
    · have hml : u ∈ subtreeLeaves H.isTree O.root (O.childAt v k hk1 hk2) :=
        (mem_subtreeLeaves_iff H.isTree).mpr ⟨(mem_subtreeFinset_iff H.isTree).mp hmem, hu⟩
      have hlo := (O.xMin_childAt_le v hi1 (by omega) hk1 hk2 hik).trans (O.xMin_le_leafX hml)
      have hhi := (O.leafX_le_xMax hml).trans (O.xMax_childAt_le v hk1 hk2 (by omega) hj hkj)
      exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hv_lo : O.xMin v ≤ O.leafX u := by
      rw [← O.xMin_childAt_one v (by omega)]
      exact (O.xMin_childAt_le v le_rfl (by omega) hi1 (by omega) hi1).trans hlo
    have hv_hi : O.leafX u ≤ O.xMax v := by
      rw [← O.xMax_childAt_last v (by omega)]
      exact hhi.trans (O.xMax_childAt_le v (by omega) hj (by omega) le_rfl hj)
    have hu_in_v : u ∈ subtreeLeaves H.isTree O.root v :=
      (O.mem_subtreeLeaves_iff_xMin_le_le_xMax v hu).mpr ⟨hv_lo, hv_hi⟩
    obtain ⟨c, ⟨hvc, huc⟩, -⟩ := O.existsUnique_child_of_mem_subtreeLeaves hv_int hu_in_v
    obtain ⟨k, hk1, hk2, rfl⟩ := O.exists_childAt_of_isChild hvc
    have hlo_c := O.xMin_le_leafX huc
    have hhi_c := O.leafX_le_xMax huc
    have hik : i ≤ k := by
      by_contra hlt
      have := O.xMax_childAt_lt_xMin_childAt v hk1 hk2 hi1 (by omega) (by omega)
      omega
    have hkj : k ≤ j := by
      by_contra hlt
      have := O.xMax_childAt_lt_xMin_childAt v (by omega) hj hk1 hk2 (by omega)
      omega
    exact Or.inr ⟨k, hk1, hk2, hik, hkj,
      (mem_subtreeFinset_iff H.isTree).mpr ((mem_subtreeLeaves_iff H.isTree).mp huc).1⟩

/-- The full block `skeletonBlockVerts v 1 (δ_c v)` equals `subtreeFinset H.isTree O.root v`. -/
theorem skeletonBlockVerts_full (O : AdjacencyOrder H) (v : V) :
    O.skeletonBlockVerts v 1 (childCount H.isTree O.root v) =
      subtreeFinset H.isTree O.root v := by
  ext u
  rw [O.mem_skeletonBlockVerts_iff, mem_subtreeFinset_iff]
  constructor
  · rintro (huv | ⟨k, hk1, hk2, _, _, hu⟩)
    · rw [huv]; exact H.isTree.isAncestor_refl O.root v
    · exact H.isTree.isAncestor_trans (O.isChild_childAt v k hk1 hk2).isAncestor
        ((mem_subtreeFinset_iff H.isTree).mp hu)
  · intro hanc
    by_cases huv : u = v
    · exact Or.inl huv
    · obtain ⟨c, ⟨hvc, hcu⟩, -⟩ :=
        (H.isTree.mem_sector_ne_iff_existsUnique_child (o := O.root) (u := v) (v := u)).mp
          ⟨hanc, huv⟩
      obtain ⟨k, hk1, hk2, rfl⟩ := O.exists_childAt_of_isChild hvc
      exact Or.inr ⟨k, hk1, hk2, hk1, hk2, (mem_subtreeFinset_iff H.isTree).mpr hcu⟩

/-- At the root `O.root`, `skeletonBlockVerts O.root 1 (δ_c O.root) = Finset.univ`. -/
theorem skeletonBlockVerts_root_full (O : AdjacencyOrder H) :
    O.skeletonBlockVerts O.root 1 (childCount H.isTree O.root O.root) = Finset.univ := by
  rw [O.skeletonBlockVerts_full O.root]
  ext u
  simp [mem_subtreeFinset_iff]

/-- Every vertex in `skeletonBlockVerts v i j` lies in `subtreeFinset H.isTree O.root v`. -/
theorem skeletonBlockVerts_subset_subtreeFinset (O : AdjacencyOrder H) (v : V) (i j : ℕ) :
    O.skeletonBlockVerts v i j ⊆ subtreeFinset H.isTree O.root v := by
  intro u hu
  rw [O.mem_skeletonBlockVerts_iff] at hu
  rw [mem_subtreeFinset_iff]
  rcases hu with huv | ⟨k, hk1, hk2, _, _, hku⟩
  · rw [huv]; exact H.isTree.isAncestor_refl O.root v
  · exact H.isTree.isAncestor_trans (O.isChild_childAt v k hk1 hk2).isAncestor
      ((mem_subtreeFinset_iff H.isTree).mp hku)

/-- The leaf interval `[xMin c_{v, i}, xMax c_{v, j}]` spans `[0, |V_C| - 1]` if and only if
`v = O.root`, `i = 1`, and `j = δ_c(O.root)`. -/
theorem block_spans_all_leaves_iff (O : AdjacencyOrder H) {v : V} {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    (O.xMin (O.childAt v i hi1 (by omega)) = 0 ∧
      O.xMax (O.childAt v j (by omega) hj) = O.leafOrder.length - 1) ↔
      (v = O.root ∧ i = 1 ∧ j = childCount H.isTree O.root O.root) := by
  constructor
  · rintro ⟨h0, hlast⟩
    have hfirst_in : O.leafOrder[0]'O.leafOrder_pos ∈ subtreeLeaves H.isTree O.root v := by
      have hmem : O.leafOrder[0]'O.leafOrder_pos ∈ O.skeletonBlockVerts v i j :=
        (O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 hij hj
          ((O.mem_leafOrder_iff _).mp (List.getElem_mem _))).mpr
          ⟨by rw [O.leafX_getElem, h0], by rw [O.leafX_getElem, hlast]; omega⟩
      exact (mem_subtreeLeaves_iff H.isTree).mpr
        ⟨(mem_subtreeFinset_iff H.isTree).mp (O.skeletonBlockVerts_subset_subtreeFinset v i j hmem),
         (O.mem_leafOrder_iff _).mp (List.getElem_mem _)⟩
    have hlast_lt : O.leafOrder.length - 1 < O.leafOrder.length := by
      have := O.leafOrder_pos; omega
    have hlast_in : O.leafOrder[O.leafOrder.length - 1]'hlast_lt ∈
        subtreeLeaves H.isTree O.root v := by
      have hmem : O.leafOrder[O.leafOrder.length - 1]'hlast_lt ∈ O.skeletonBlockVerts v i j :=
        (O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 hij hj
          ((O.mem_leafOrder_iff _).mp (List.getElem_mem _))).mpr
          ⟨by rw [O.leafX_getElem, h0]; omega, by rw [O.leafX_getElem, hlast]⟩
      exact (mem_subtreeLeaves_iff H.isTree).mpr
        ⟨(mem_subtreeFinset_iff H.isTree).mp (O.skeletonBlockVerts_subset_subtreeFinset v i j hmem),
         (O.mem_leafOrder_iff _).mp (List.getElem_mem _)⟩
    have hvr : v = O.root := O.endpoints_lca_root.eq_root
      ((mem_subtreeLeaves_iff H.isTree).mp hfirst_in).1
      ((mem_subtreeLeaves_iff H.isTree).mp hlast_in).1
    subst hvr
    have hi_eq : i = 1 := by
      by_contra hne
      have hlt := O.xMax_childAt_lt_xMin_childAt O.root le_rfl (by omega) hi1 (by omega) (by omega)
      omega
    have hj_eq : j = childCount H.isTree O.root O.root := by
      by_contra hne
      have hlt := O.xMax_childAt_lt_xMin_childAt O.root (by omega) hj (by omega) le_rfl (by omega)
      have hlt2 := O.xMin_lt_length (O.childAt O.root (childCount H.isTree O.root O.root)
        (by omega) le_rfl)
      omega
    exact ⟨rfl, hi_eq, hj_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by rw [O.xMin_childAt_one O.root (by omega), O.xMin_root],
      by rw [O.xMax_childAt_last O.root (by omega), O.xMax_root]⟩

/-! ### Definitions 5–8: Almost Halin Subgraphs, Well-Definedness, Representatives -/

/-- The third representative vertex `ω_t(v, j)` (Definitions 5–6, `main.tex:351, 356`):
`l_{c_{v, j}, ∞}⁺` for `type1` and `l_{c_{v, j}, ∞}` for `type2`. -/
noncomputable def omegaVertex (O : AdjacencyOrder H) (t : AHType) (v : V) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ childCount H.isTree O.root v) : V :=
  match t with
  | .type1 => O.nextLeaf (O.lastLeaf (O.childAt v j hj1 hj2))
  | .type2 => O.lastLeaf (O.childAt v j hj1 hj2)

theorem omegaVertex_isLeaf (O : AdjacencyOrder H) (t : AHType) (v : V) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ childCount H.isTree O.root v) :
    IsLeaf H.skeleton (O.omegaVertex t v j hj1 hj2) := by
  cases t with
  | type1 => exact O.nextLeaf_isLeaf _
  | type2 => exact O.lastLeaf_isLeaf _

/-- Well-definedness of `AH_t(v, i, j)` (`main.tex:360`): `1 ≤ i ≤ j ≤ δ_c(v)` and
`(t, v, i, j) ≠ (type1, r, 1, δ_c(r))`. -/
structure IsWellDefinedAH (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ) : Prop where
  /-- Lower bound `1 ≤ i`. -/
  hi1 : 1 ≤ i
  /-- Ordering `i ≤ j`. -/
  hij : i ≤ j
  /-- Upper bound `j ≤ δ_c(v)`. -/
  hj : j ≤ childCount H.isTree O.root v
  /-- Exclusion of the sole degenerate case `AH_1(r, 1, δ_c(r)) = H`. -/
  ne_full : ¬ (t = .type1 ∧ v = O.root ∧ i = 1 ∧ j = childCount H.isTree O.root O.root)

/-- Vertex finset of `AH_t(v, i, j)` (Definitions 5–6, `main.tex:350-357`). -/
noncomputable def ahVerts (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) : Finset V :=
  match t with
  | .type1 => insert (O.omegaVertex .type1 v j (by omega) hj) (O.skeletonBlockVerts v i j)
  | .type2 => O.skeletonBlockVerts v i j

theorem skeletonBlockVerts_subset_ahVerts (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    O.skeletonBlockVerts v i j ⊆ O.ahVerts t v i j hi1 hij hj := by
  cases t with
  | type1 => exact Finset.subset_insert _ _
  | type2 => exact Finset.Subset.refl _

theorem ahVerts_type2_eq (O : AdjacencyOrder H) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    O.ahVerts .type2 v i j hi1 hij hj = O.skeletonBlockVerts v i j := by
  rfl

theorem omegaVertex_type2_eq (O : AdjacencyOrder H) (v : V) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ childCount H.isTree O.root v) :
    O.omegaVertex .type2 v j hj1 hj2 = O.lastLeaf (O.childAt v j hj1 hj2) := by
  rfl

/-- For any well-defined `AH_1(v, i, j)`, the extra leaf `ω_1(v, j)` does not belong to
`skeletonBlockVerts v i j`. -/
theorem omegaVertex_type1_notMem_skeletonBlockVerts (O : AdjacencyOrder H) {v : V} {i j : ℕ}
    (hwf : O.IsWellDefinedAH .type1 v i j) :
    O.omegaVertex .type1 v j (by have := hwf.hi1; have := hwf.hij; omega) hwf.hj ∉
      O.skeletonBlockVerts v i j := by
  have hi1 := hwf.hi1
  have hij := hwf.hij
  have hj := hwf.hj
  have hne := hwf.ne_full
  rw [O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 hij hj (O.omegaVertex_isLeaf .type1 v j _ hj)]
  simp only [omegaVertex, O.leafX_nextLeaf, O.leafX_lastLeaf]
  have hlt := O.xMax_lt_length (O.childAt v j (by omega) hj)
  have hnot_span : ¬ (O.xMin (O.childAt v i hi1 (by omega)) = 0 ∧
      O.xMax (O.childAt v j (by omega) hj) = O.leafOrder.length - 1) := by
    rw [O.block_spans_all_leaves_iff hi1 hij hj]
    intro ⟨hv, hi, hj'⟩
    exact hne ⟨rfl, hv, hi, hj'⟩
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h1 | h2
  · rw [Nat.mod_eq_of_lt h1]
    omega
  · have h2' : O.xMax (O.childAt v j (by omega) hj) + 1 = O.leafOrder.length := h2
    rw [h2', Nat.mod_self]
    have hb : O.xMax (O.childAt v j (by omega) hj) = O.leafOrder.length - 1 := by omega
    have ha : O.xMin (O.childAt v i hi1 (by omega)) ≠ 0 := fun h0 ↦ hnot_span ⟨h0, hb⟩
    omega

/-- **Definitions 5 and 6** (`main.tex:350-357`): the Almost Halin subgraph `AH_t(v, i, j)` of
`H.graph`.
- For `type1`: the induced subgraph of `H` on `V_0(v, i, j)`, together with the vertex
  `ω_1(v, j) = l_{c_{v, j}, ∞}⁺` and the single edge `(l_{c_{v, j}, ∞}, ω_1(v, j))`.
- For `type2`: the induced subgraph of `H` on `V_0(v, i, j)`, excluding the wrap-around edge
  `(l_{r, 1}, l_{r, ∞})` in the special case `(v, i, j) = (r, 1, δ_c(r))`. -/
noncomputable def ahSubgraph (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) : H.graph.Subgraph where
  verts := (O.ahVerts t v i j hi1 hij hj : Set V)
  Adj u w :=
    match t with
    | .type1 =>
      let llast := O.lastLeaf (O.childAt v j (by omega) hj)
      let ω := O.omegaVertex .type1 v j (by omega) hj
      (u ∈ O.skeletonBlockVerts v i j ∧ w ∈ O.skeletonBlockVerts v i j ∧ H.graph.Adj u w) ∨
        ((u = llast ∧ w = ω) ∨ (u = ω ∧ w = llast))
    | .type2 =>
      let lfirst := O.firstLeaf (O.childAt v i hi1 (by omega))
      let llast := O.lastLeaf (O.childAt v j (by omega) hj)
      u ∈ O.skeletonBlockVerts v i j ∧ w ∈ O.skeletonBlockVerts v i j ∧ H.graph.Adj u w ∧
        ¬ (v = O.root ∧ i = 1 ∧ j = childCount H.isTree O.root O.root ∧
          ((u = lfirst ∧ w = llast) ∨ (u = llast ∧ w = lfirst)))
  adj_sub := by
    intro u w h
    cases t with
    | type1 =>
      rcases h with ⟨_, _, hadj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact H.graph_adj_iff.mpr (Or.inr (O.leafCycle_adj_nextLeaf (O.lastLeaf_isLeaf _)))
      · exact (H.graph_adj_iff.mpr
          (Or.inr (O.leafCycle_adj_nextLeaf (O.lastLeaf_isLeaf _)))).symm
    | type2 => exact h.2.2.1
  edge_vert := by
    intro u w h
    cases t with
    | type1 =>
      simp only [ahVerts, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      rcases h with ⟨hu, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr hu
      · right
        rw [O.mem_skeletonBlockVerts_iff]
        exact Or.inr ⟨j, by omega, hj, hij, le_rfl,
          (mem_subtreeFinset_iff H.isTree).mpr
            ((mem_subtreeLeaves_iff H.isTree).mp (O.lastLeaf_mem_subtreeLeaves _)).1⟩
      · exact Or.inl rfl
    | type2 => exact h.1
  symm := ⟨fun u w h ↦ by
    cases t with
    | type1 =>
      rcases h with ⟨hu, hw, hadj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hw, hu, hadj.symm⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | type2 =>
      refine ⟨h.2.1, h.1, h.2.2.1.symm, fun hbad ↦ h.2.2.2 ?_⟩
      rcases hbad with ⟨h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨h1, h2, h3, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨h1, h2, h3, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- The coerced `SimpleGraph` of `AH_t(v, i, j)`. -/
noncomputable abbrev ahGraph (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    SimpleGraph (O.ahSubgraph t v i j hi1 hij hj).verts :=
  (O.ahSubgraph t v i j hi1 hij hj).coe

theorem ahSubgraph_verts_eq (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    (O.ahSubgraph t v i j hi1 hij hj).verts = (O.ahVerts t v i j hi1 hij hj : Set V) := by
  rfl

theorem ahSubgraph_type2_adj_iff (O : AdjacencyOrder H) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) {u w : V} :
    (O.ahSubgraph .type2 v i j hi1 hij hj).Adj u w ↔
      u ∈ O.skeletonBlockVerts v i j ∧ w ∈ O.skeletonBlockVerts v i j ∧ H.graph.Adj u w ∧
        ¬ (v = O.root ∧ i = 1 ∧ j = childCount H.isTree O.root O.root ∧
          ((u = O.firstLeaf (O.childAt v i hi1 (by omega)) ∧
            w = O.lastLeaf (O.childAt v j (by omega) hj)) ∨
           (u = O.lastLeaf (O.childAt v j (by omega) hj) ∧
            w = O.firstLeaf (O.childAt v i hi1 (by omega))))) :=
  Iff.rfl

/-- **Well-definedness characterization (`main.tex:360`)**: for `1 ≤ i ≤ j ≤ δ_c(v)`,
`AH_t(v, i, j) ≠ H` if and only if `IsWellDefinedAH t v i j` (i.e., the sole degenerate case is
`AH_1(r, 1, δ_c(r)) = H`). -/
theorem ahSubgraph_ne_top_iff (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    O.ahSubgraph t v i j hi1 hij hj ≠ ⊤ ↔ O.IsWellDefinedAH t v i j := by
  constructor
  · intro hne
    refine ⟨hi1, hij, hj, ?_⟩
    rintro ⟨rfl, rfl, rfl, rfl⟩
    apply hne
    ext u w
    · simp only [ahSubgraph, ahVerts, O.skeletonBlockVerts_root_full, Finset.insert_eq_of_mem
        (Finset.mem_univ _), Finset.coe_univ, Subgraph.verts_top]
    · simp only [ahSubgraph, O.skeletonBlockVerts_root_full, Finset.mem_univ, true_and,
        Subgraph.top_adj]
      rw [or_iff_left_iff_imp]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact H.graph_adj_iff.mpr (Or.inr (O.leafCycle_adj_nextLeaf (O.lastLeaf_isLeaf _)))
      · exact (H.graph_adj_iff.mpr
          (Or.inr (O.leafCycle_adj_nextLeaf (O.lastLeaf_isLeaf _)))).symm
  · intro hwf htop
    cases t with
    | type1 =>
      set ω := O.omegaVertex .type1 v j (by omega) hj
      have hω_not : ω ∉ O.skeletonBlockVerts v i j :=
        O.omegaVertex_type1_notMem_skeletonBlockVerts hwf
      have hω_leaf : IsLeaf H.skeleton ω := O.omegaVertex_isLeaf .type1 v j (by omega) hj
      have hω_ne_r : ω ≠ O.root := fun h ↦ isInternal_iff.mp O.root_internal (h ▸ hω_leaf)
      set p := H.isTree.treeParent O.root ω
      have hp_int : IsInternal H.skeleton p := by
        classical
        have hpc : H.isTree.IsChild O.root p ω := H.isTree.isChild_treeParent hω_ne_r
        have hpos : 0 < childCount H.isTree O.root p := by
          rw [childCount_eq_card_childrenFinset]
          exact Finset.card_pos.mpr ⟨ω, (H.isTree.mem_childrenFinset_iff).mpr hpc⟩
        exact O.isInternal_of_childCount_pos hpos
      have hp_ne_llast : p ≠ O.lastLeaf (O.childAt v j (by omega) hj) := fun h ↦
        isInternal_iff.mp hp_int (h ▸ O.lastLeaf_isLeaf _)
      have hadj_H : H.graph.Adj ω p :=
        H.graph_adj_iff.mpr (Or.inl (H.isTree.isChild_treeParent hω_ne_r).adj.symm)
      have hadj_sub : (O.ahSubgraph .type1 v i j hi1 hij hj).Adj ω p := by
        rw [htop]; exact hadj_H
      rcases hadj_sub with ⟨hω_in, _, _⟩ | ⟨hEq, _⟩ | ⟨_, hEq⟩
      · exact hω_not hω_in
      · have h1 : O.lastLeaf (O.childAt v j (by omega) hj) ∈ O.skeletonBlockVerts v i j := by
          rw [O.mem_skeletonBlockVerts_iff]
          exact Or.inr ⟨j, by omega, hj, hij, le_rfl,
            (mem_subtreeFinset_iff H.isTree).mpr
              ((mem_subtreeLeaves_iff H.isTree).mp (O.lastLeaf_mem_subtreeLeaves _)).1⟩
        exact hω_not (hEq ▸ h1)
      · exact hp_ne_llast hEq
    | type2 =>
      by_cases hfull : v = O.root ∧ i = 1 ∧ j = childCount H.isTree O.root O.root
      · rcases hfull with ⟨rfl, rfl, rfl⟩
        set lfirst := O.firstLeaf (O.childAt O.root 1 le_rfl (by omega))
        set llast := O.lastLeaf (O.childAt O.root (childCount H.isTree O.root O.root) (by omega)
          le_rfl)
        have hxl_last : O.leafX llast = O.leafOrder.length - 1 := by
          rw [O.leafX_lastLeaf, O.xMax_childAt_last O.root (by omega), O.xMax_root]
        have hxl_first : O.leafX lfirst = 0 := by
          rw [O.leafX_firstLeaf, O.xMin_childAt_one O.root (by omega), O.xMin_root]
        have hnext_eq : O.nextLeaf llast = lfirst := by
          apply O.leafX_inj (O.nextLeaf_isLeaf _) (O.firstLeaf_isLeaf _)
          rw [O.leafX_nextLeaf, hxl_last, hxl_first]
          have hpos_l := O.leafOrder_pos
          have : O.leafOrder.length - 1 + 1 = O.leafOrder.length := by omega
          rw [this, Nat.mod_self]
        have hadj_H : H.graph.Adj lfirst llast :=
          (H.graph_adj_iff.mpr
            (Or.inr (hnext_eq ▸ O.leafCycle_adj_nextLeaf (O.lastLeaf_isLeaf _)))).symm
        have hadj_sub : (O.ahSubgraph .type2 O.root 1 (childCount H.isTree O.root O.root)
            le_rfl hij le_rfl).Adj lfirst llast := by
          rw [htop]; exact hadj_H
        exact hadj_sub.2.2.2 ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · have hwf1 : O.IsWellDefinedAH .type1 v i j :=
          ⟨hi1, hij, hj, fun ⟨_, hv, hi, hj'⟩ ↦ hfull ⟨hv, hi, hj'⟩⟩
        have hω_not : O.omegaVertex .type1 v j (by omega) hj ∉ O.skeletonBlockVerts v i j :=
          O.omegaVertex_type1_notMem_skeletonBlockVerts hwf1
        have hmem_top : O.omegaVertex .type1 v j (by omega) hj ∈
            (O.ahSubgraph .type2 v i j hi1 hij hj).verts := by
          rw [htop]; trivial
        exact hω_not hmem_top

/-- **Definition 7** (`main.tex:369-371`): the representative vertex set
`{v, l_{c_{v, i}, 1}, ω_t(v, j)}` of `AH_t(v, i, j)`. -/
noncomputable def ahReps (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) : Finset V :=
  {v, O.firstLeaf (O.childAt v i hi1 (by omega)), O.omegaVertex t v j (by omega) hj}

theorem mem_ahReps_iff (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) {u : V} :
    u ∈ O.ahReps t v i j hi1 hij hj ↔
      u = v ∨ u = O.firstLeaf (O.childAt v i hi1 (by omega)) ∨
        u = O.omegaVertex t v j (by omega) hj := by
  simp only [ahReps, Finset.mem_insert, Finset.mem_singleton]

theorem ahReps_subset_ahVerts (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    O.ahReps t v i j hi1 hij hj ⊆ O.ahVerts t v i j hi1 hij hj := by
  have hv_mem : v ∈ O.skeletonBlockVerts v i j :=
    O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl)
  have hl1_mem : O.firstLeaf (O.childAt v i hi1 (by omega)) ∈ O.skeletonBlockVerts v i j :=
    O.mem_skeletonBlockVerts_iff.mpr
      (Or.inr ⟨i, hi1, by omega, le_rfl, hij,
        (mem_subtreeFinset_iff H.isTree).mpr
          ((mem_subtreeLeaves_iff H.isTree).mp (O.firstLeaf_mem_subtreeLeaves _)).1⟩)
  have hll_mem : O.lastLeaf (O.childAt v j (by omega) hj) ∈ O.skeletonBlockVerts v i j :=
    O.mem_skeletonBlockVerts_iff.mpr
      (Or.inr ⟨j, by omega, hj, hij, le_rfl,
        (mem_subtreeFinset_iff H.isTree).mpr
          ((mem_subtreeLeaves_iff H.isTree).mp (O.lastLeaf_mem_subtreeLeaves _)).1⟩)
  intro u hu
  simp only [ahReps, Finset.mem_insert, Finset.mem_singleton] at hu
  cases t with
  | type1 =>
    simp only [ahVerts, Finset.mem_insert]
    rcases hu with rfl | rfl | rfl
    · exact Or.inr hv_mem
    · exact Or.inr hl1_mem
    · exact Or.inl rfl
  | type2 =>
    simp only [ahVerts]
    rcases hu with rfl | rfl | rfl
    · exact hv_mem
    · exact hl1_mem
    · exact hll_mem

theorem card_ahReps_le_three (O : AdjacencyOrder H) (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    (O.ahReps t v i j hi1 hij hj).card ≤ 3 := by
  unfold ahReps
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

/-- **Definition 8** (`main.tex:373-375`): `AH_s(w, k, l)` is strictly smaller than `AH_t(v, i, j)`
if its vertex set is a proper subset of the vertex set of `AH_t(v, i, j)`. -/
def StrictlySmallerAH (O : AdjacencyOrder H) (s : AHType) (w : V) (k l : ℕ)
    (hk1 : 1 ≤ k) (hkl : k ≤ l) (hl : l ≤ childCount H.isTree O.root w)
    (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) : Prop :=
  O.ahVerts s w k l hk1 hkl hl ⊂ O.ahVerts t v i j hi1 hij hj

theorem strictlySmallerAH_iff (O : AdjacencyOrder H) (s : AHType) (w : V) (k l : ℕ)
    (hk1 : 1 ≤ k) (hkl : k ≤ l) (hl : l ≤ childCount H.isTree O.root w)
    (t : AHType) (v : V) (i j : ℕ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ childCount H.isTree O.root v) :
    O.StrictlySmallerAH s w k l hk1 hkl hl t v i j hi1 hij hj ↔
      O.ahVerts s w k l hk1 hkl hl ⊂ O.ahVerts t v i j hi1 hij hj :=
  Iff.rfl

/-! ### Non-Wrap-Around Edge Characterization -/

/-- Any leaf-cycle edge between two vertices of `V_0(v, i, j)` in a well-defined `AH_t(v, i, j)`
connects leaves with consecutive `x`-values (never wrapping from `|V_C| - 1` back to `0`). -/
theorem leafCycle_adj_consecutive_in_ah (O : AdjacencyOrder H) {t : AHType} {v : V} {i j : ℕ}
    (hwf : O.IsWellDefinedAH t v i j) {u w : V}
    (hu : u ∈ O.skeletonBlockVerts v i j) (hw : w ∈ O.skeletonBlockVerts v i j)
    (hadj : H.leafCycle.Adj u w)
    (hnot_excl : t = .type2 → ¬ (v = O.root ∧ i = 1 ∧ j = childCount H.isTree O.root O.root ∧
      ((u = O.firstLeaf (O.childAt v i hwf.hi1 (by have := hwf.hij; have := hwf.hj; omega)) ∧
        w = O.lastLeaf (O.childAt v j (by have := hwf.hi1; have := hwf.hij; omega) hwf.hj)) ∨
       (u = O.lastLeaf (O.childAt v j (by have := hwf.hi1; have := hwf.hij; omega) hwf.hj) ∧
        w = O.firstLeaf (O.childAt v i hwf.hi1 (by have := hwf.hij; have := hwf.hj; omega)))))) :
    O.leafX w = O.leafX u + 1 ∨ O.leafX u = O.leafX w + 1 := by
  have hi1 := hwf.hi1
  have hij := hwf.hij
  have hj := hwf.hj
  have hne := hwf.ne_full
  have ⟨hu_leaf, hw_leaf⟩ := H.isLeaf_of_leafCycle_adj hadj
  have hu_int := (O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 hij hj hu_leaf).mp hu
  have hw_int := (O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 hij hj hw_leaf).mp hw
  have hcyc := cyclicAdj_iff.mp ((O.leafCycle_adj_iff u w).mp hadj)
  rcases hcyc with ⟨idx, hidx, ⟨hu_eq, hw_eq⟩ | ⟨hw_eq, hu_eq⟩⟩
  · have hxu : O.leafX u = idx := by rw [← hu_eq, O.leafX_getElem hidx]
    have hxw : O.leafX w = (idx + 1) % O.leafOrder.length := by rw [← hw_eq, O.leafX_getElem]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hidx) with hlt | hlast
    · rw [Nat.mod_eq_of_lt hlt] at hxw
      exact Or.inl (by omega)
    · exfalso
      have hidx_last : idx = O.leafOrder.length - 1 := by omega
      have hlast' : idx + 1 = O.leafOrder.length := hlast
      have hxw0 : O.leafX w = 0 := by rw [hxw, hlast', Nat.mod_self]
      have hspan : O.xMin (O.childAt v i hi1 (by omega)) = 0 ∧
          O.xMax (O.childAt v j (by omega) hj) = O.leafOrder.length - 1 := by
        have hmax_lt := O.xMax_lt_length (O.childAt v j (by omega) hj)
        omega
      obtain ⟨rfl, rfl, rfl⟩ := (O.block_spans_all_leaves_iff hi1 hij hj).mp hspan
      cases t with
      | type1 => exact hne ⟨rfl, rfl, rfl, rfl⟩
      | type2 =>
        have hw_f : w = O.firstLeaf (O.childAt O.root 1 le_rfl (by omega)) :=
          O.leafX_inj hw_leaf (O.firstLeaf_isLeaf _) (by rw [hxw0, O.leafX_firstLeaf, hspan.1])
        have hu_l : u = O.lastLeaf (O.childAt O.root (childCount H.isTree O.root O.root)
            (by omega) le_rfl) :=
          O.leafX_inj hu_leaf (O.lastLeaf_isLeaf _)
            (by rw [hxu, hidx_last, O.leafX_lastLeaf, hspan.2])
        exact hnot_excl rfl ⟨rfl, rfl, rfl, Or.inr ⟨hu_l, hw_f⟩⟩
  · have hxw : O.leafX w = idx := by rw [← hw_eq, O.leafX_getElem hidx]
    have hxu : O.leafX u = (idx + 1) % O.leafOrder.length := by rw [← hu_eq, O.leafX_getElem]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hidx) with hlt | hlast
    · rw [Nat.mod_eq_of_lt hlt] at hxu
      exact Or.inr (by omega)
    · exfalso
      have hidx_last : idx = O.leafOrder.length - 1 := by omega
      have hlast' : idx + 1 = O.leafOrder.length := hlast
      have hxu0 : O.leafX u = 0 := by rw [hxu, hlast', Nat.mod_self]
      have hspan : O.xMin (O.childAt v i hi1 (by omega)) = 0 ∧
          O.xMax (O.childAt v j (by omega) hj) = O.leafOrder.length - 1 := by
        have hmax_lt := O.xMax_lt_length (O.childAt v j (by omega) hj)
        omega
      obtain ⟨rfl, rfl, rfl⟩ := (O.block_spans_all_leaves_iff hi1 hij hj).mp hspan
      cases t with
      | type1 => exact hne ⟨rfl, rfl, rfl, rfl⟩
      | type2 =>
        have hu_f : u = O.firstLeaf (O.childAt O.root 1 le_rfl (by omega)) :=
          O.leafX_inj hu_leaf (O.firstLeaf_isLeaf _) (by rw [hxu0, O.leafX_firstLeaf, hspan.1])
        have hw_l : w = O.lastLeaf (O.childAt O.root (childCount H.isTree O.root O.root)
            (by omega) le_rfl) :=
          O.leafX_inj hw_leaf (O.lastLeaf_isLeaf _)
            (by rw [hxw, hidx_last, O.leafX_lastLeaf, hspan.2])
        exact hnot_excl rfl ⟨rfl, rfl, rfl, Or.inl ⟨hu_f, hw_l⟩⟩

/-! ### Base Case (`i = j`, `c_{v, i}` is a leaf — Appendix B) -/

theorem skeletonBlockVerts_singleton (O : AdjacencyOrder H) (v : V) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v) :
    O.skeletonBlockVerts v i i =
      insert v (subtreeFinset H.isTree O.root (O.childAt v i hi1 hi2)) := by
  ext u
  rw [O.mem_skeletonBlockVerts_iff, Finset.mem_insert]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, hk1, hk2, hik, hki, hu⟩
    have hki_eq : k = i := by omega
    subst hki_eq
    exact hu
  · intro hu
    exact ⟨i, hi1, hi2, le_rfl, le_rfl, hu⟩

/-- For a leaf `c ≠ root`, `subtreeFinset c = {c}`. -/
private theorem subtreeFinset_eq_singleton_of_isLeaf (O : AdjacencyOrder H) {c : V}
    (hcr : c ≠ O.root) (hleaf : IsLeaf H.skeleton c) :
    subtreeFinset H.isTree O.root c = {c} := by
  classical
  ext u
  rw [mem_subtreeFinset_iff, Finset.mem_singleton]
  constructor
  · intro hanc
    by_contra hne
    obtain ⟨c', ⟨hcc', -⟩, -⟩ :=
      (H.isTree.mem_sector_ne_iff_existsUnique_child (o := O.root) (u := c) (v := u)).mp
        ⟨hanc, hne⟩
    have hpos : 0 < childCount H.isTree O.root c := by
      rw [childCount_eq_card_childrenFinset]
      exact Finset.card_pos.mpr ⟨c', (H.isTree.mem_childrenFinset_iff).mpr hcc'⟩
    have h0 := (isLeaf_iff_childCount_eq_zero H.isTree hcr).mp hleaf
    omega
  · intro huc; rw [huc]; exact H.isTree.isAncestor_refl O.root c

/-- For a leaf child `c = c_{v, i}`, the vertex set of `AH_t(v, i, i)` coincides with its
representative set `ahReps t v i i` (Appendix B, `main.tex:657-660`). -/
theorem ahVerts_eq_ahReps_of_leaf (O : AdjacencyOrder H) (t : AHType) {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v)
    (hleaf : IsLeaf H.skeleton (O.childAt v i hi1 hi2)) :
    O.ahVerts t v i i hi1 le_rfl hi2 = O.ahReps t v i i hi1 le_rfl hi2 := by
  have hsub_c : subtreeFinset H.isTree O.root (O.childAt v i hi1 hi2) = {O.childAt v i hi1 hi2} :=
    O.subtreeFinset_eq_singleton_of_isLeaf (O.isChild_childAt v i hi1 hi2).ne_root hleaf
  have hblk : O.skeletonBlockVerts v i i = {v, O.childAt v i hi1 hi2} := by
    rw [O.skeletonBlockVerts_singleton v i hi1 hi2, hsub_c]
  have hf : O.firstLeaf (O.childAt v i hi1 hi2) = O.childAt v i hi1 hi2 :=
    O.firstLeaf_of_isLeaf hleaf
  have hl : O.lastLeaf (O.childAt v i hi1 hi2) = O.childAt v i hi1 hi2 :=
    O.lastLeaf_of_isLeaf hleaf
  cases t with
  | type1 =>
    simp only [ahVerts, ahReps, hblk]
    rw [hf]
    ext u; simp [or_comm, or_assoc]
  | type2 =>
    simp only [ahVerts, ahReps, hblk, omegaVertex]
    rw [hf, hl]
    ext u; simp

/-- Cardinality of `ahReps` in the base case: `3` for `type1` and `2` for `type2`. -/
theorem card_ahReps_of_leaf (O : AdjacencyOrder H) (t : AHType) {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v)
    (hleaf : IsLeaf H.skeleton (O.childAt v i hi1 hi2)) :
    (O.ahReps t v i i hi1 le_rfl hi2).card = match t with | .type1 => 3 | .type2 => 2 := by
  have hv_int : IsInternal H.skeleton v := O.isInternal_of_childCount_pos (by omega)
  have hvc : v ≠ O.childAt v i hi1 hi2 := fun h ↦ isInternal_iff.mp hv_int (h ▸ hleaf)
  have hf : O.firstLeaf (O.childAt v i hi1 hi2) = O.childAt v i hi1 hi2 :=
    O.firstLeaf_of_isLeaf hleaf
  have hl : O.lastLeaf (O.childAt v i hi1 hi2) = O.childAt v i hi1 hi2 :=
    O.lastLeaf_of_isLeaf hleaf
  cases t with
  | type1 =>
    have hω_leaf : IsLeaf H.skeleton (O.nextLeaf (O.childAt v i hi1 hi2)) := O.nextLeaf_isLeaf _
    have hvω : v ≠ O.nextLeaf (O.childAt v i hi1 hi2) :=
      fun h ↦ isInternal_iff.mp hv_int (h ▸ hω_leaf)
    have hcω : O.childAt v i hi1 hi2 ≠ O.nextLeaf (O.childAt v i hi1 hi2) := by
      intro h
      have hx := congrArg O.leafX h
      rw [O.leafX_nextLeaf] at hx
      have hlt := O.leafX_lt hleaf
      have h3 := O.three_le_length_leafOrder
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h1 | h2
      · rw [Nat.mod_eq_of_lt h1] at hx; omega
      · have h2' : O.leafX (O.childAt v i hi1 hi2) + 1 = O.leafOrder.length := h2
        rw [h2', Nat.mod_self] at hx; omega
    simp only [ahReps, omegaVertex]
    rw [hf, hl, Finset.card_insert_of_notMem (by simp [hvc, hvω]),
      Finset.card_insert_of_notMem (by simp [hcω]), Finset.card_singleton]
  | type2 =>
    simp only [ahReps, omegaVertex]
    rw [hf, hl, Finset.pair_eq_singleton, Finset.card_insert_of_notMem (by simp [hvc]),
      Finset.card_singleton]

/-! ### 1-Dependency Case (`i = j`, `c_{v, i}` is internal) -/

/-- Well-definedness of the recursive call `(t, c_{v, i}, 1, δ_c(c_{v, i}))` when `c_{v, i}` is
internal. -/
theorem isWellDefinedAH_one_dep (O : AdjacencyOrder H) (t : AHType) {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v)
    (hint : IsInternal H.skeleton (O.childAt v i hi1 hi2)) :
    O.IsWellDefinedAH t (O.childAt v i hi1 hi2) 1
      (childCount H.isTree O.root (O.childAt v i hi1 hi2)) := by
  have h2 := O.two_le_childCount_of_internal hint
  have hne_r : O.childAt v i hi1 hi2 ≠ O.root := (O.isChild_childAt v i hi1 hi2).ne_root
  exact ⟨le_rfl, by omega, le_rfl, fun ⟨_, hr, _, _⟩ ↦ hne_r hr⟩

theorem firstLeaf_first_child (O : AdjacencyOrder H) {c : V} (hc : IsInternal H.skeleton c) :
    O.firstLeaf (O.childAt c 1 le_rfl (by have := O.two_le_childCount_of_internal hc; omega)) =
      O.firstLeaf c := by
  have h2 := O.two_le_childCount_of_internal hc
  apply O.leafX_inj (O.firstLeaf_isLeaf _) (O.firstLeaf_isLeaf _)
  rw [O.leafX_firstLeaf, O.leafX_firstLeaf, O.xMin_childAt_one c (by omega)]

theorem lastLeaf_last_child (O : AdjacencyOrder H) {c : V} (hc : IsInternal H.skeleton c) :
    O.lastLeaf (O.childAt c (childCount H.isTree O.root c)
      (by have := O.two_le_childCount_of_internal hc; omega) le_rfl) = O.lastLeaf c := by
  have h2 := O.two_le_childCount_of_internal hc
  apply O.leafX_inj (O.lastLeaf_isLeaf _) (O.lastLeaf_isLeaf _)
  rw [O.leafX_lastLeaf, O.leafX_lastLeaf, O.xMax_childAt_last c (by omega)]

theorem omegaVertex_one_dep (O : AdjacencyOrder H) (t : AHType) {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v)
    (hint : IsInternal H.skeleton (O.childAt v i hi1 hi2)) :
    O.omegaVertex t (O.childAt v i hi1 hi2) (childCount H.isTree O.root (O.childAt v i hi1 hi2))
      (by have := O.two_le_childCount_of_internal hint; omega) le_rfl =
      O.omegaVertex t v i hi1 hi2 := by
  cases t with
  | type1 => simp only [omegaVertex, O.lastLeaf_last_child hint]
  | type2 => simp only [omegaVertex, O.lastLeaf_last_child hint]

/-- Vertex decomposition in the 1-dependency case:
`V(AH_t(v, i, i)) = insert v V(AH_t(c, 1, δ_c c))` with `v ∉ V(AH_t(c, 1, δ_c c))`. -/
theorem ahVerts_one_dep (O : AdjacencyOrder H) (t : AHType) {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v)
    (hint : IsInternal H.skeleton (O.childAt v i hi1 hi2)) :
    let c := O.childAt v i hi1 hi2
    have h2 : 1 ≤ childCount H.isTree O.root c :=
      le_trans (by decide : 1 ≤ 2) (O.two_le_childCount_of_internal hint)
    O.ahVerts t v i i hi1 le_rfl hi2 =
      insert v (O.ahVerts t c 1 (childCount H.isTree O.root c) le_rfl h2 le_rfl) ∧
    v ∉ O.ahVerts t c 1 (childCount H.isTree O.root c) le_rfl h2 le_rfl := by
  set c := O.childAt v i hi1 hi2
  have h2 : 1 ≤ childCount H.isTree O.root c := by
    have := O.two_le_childCount_of_internal hint; omega
  have hblk_v : O.skeletonBlockVerts v i i = insert v (subtreeFinset H.isTree O.root c) :=
    O.skeletonBlockVerts_singleton v i hi1 hi2
  have hblk_c : O.skeletonBlockVerts c 1 (childCount H.isTree O.root c) =
      subtreeFinset H.isTree O.root c := O.skeletonBlockVerts_full c
  have hv_not_c : v ∉ subtreeFinset H.isTree O.root c := O.notMem_subtreeFinset_childAt v i hi1 hi2
  have hv_int : IsInternal H.skeleton v := O.isInternal_of_childCount_pos (by omega)
  cases t with
  | type1 =>
    have hω := O.omegaVertex_one_dep .type1 hi1 hi2 hint
    have hvω : v ≠ O.omegaVertex .type1 c (childCount H.isTree O.root c) h2 le_rfl := fun h ↦
      isInternal_iff.mp hv_int (h ▸ O.omegaVertex_isLeaf .type1 c _ h2 le_rfl)
    refine ⟨?_, ?_⟩
    · simp only [ahVerts, hblk_v]
      rw [hblk_c, ← hω, Finset.insert_comm]
    · simp only [ahVerts, Finset.mem_insert, not_or]
      rw [hblk_c]
      exact ⟨hvω, hv_not_c⟩
  | type2 =>
    refine ⟨?_, ?_⟩
    · simp only [ahVerts, hblk_v]
      rw [hblk_c]
    · simp only [ahVerts]
      rw [hblk_c]
      exact hv_not_c

/-- Strict decrease of `skeletonBlockVerts.card` in the 1-dependency case. -/
theorem card_skeletonBlockVerts_one_dep_lt (O : AdjacencyOrder H) {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v)
    (_hint : IsInternal H.skeleton (O.childAt v i hi1 hi2)) :
    (O.skeletonBlockVerts (O.childAt v i hi1 hi2) 1
      (childCount H.isTree O.root (O.childAt v i hi1 hi2))).card <
      (O.skeletonBlockVerts v i i).card := by
  rw [O.skeletonBlockVerts_full _, O.skeletonBlockVerts_singleton v i hi1 hi2,
    Finset.card_insert_of_notMem (O.notMem_subtreeFinset_childAt v i hi1 hi2)]
  omega

/-- Edge decomposition in the 1-dependency case: every edge of `AH_t(v, i, i)` is either the
skeleton edge `{v, c_{v, i}}` or an edge of `AH_t(c_{v, i}, 1, δ_c(c_{v, i}))`. -/
theorem ahSubgraph_adj_one_dep (O : AdjacencyOrder H) {t : AHType} {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v)
    (hint : IsInternal H.skeleton (O.childAt v i hi1 hi2)) {u w : V}
    (hadj : (O.ahSubgraph t v i i hi1 le_rfl hi2).Adj u w) :
    let c := O.childAt v i hi1 hi2
    have h2 : 1 ≤ childCount H.isTree O.root c :=
      le_trans (by decide : 1 ≤ 2) (O.two_le_childCount_of_internal hint)
    ((u = v ∧ w = c) ∨ (u = c ∧ w = v)) ∨
      (O.ahSubgraph t c 1 (childCount H.isTree O.root c) le_rfl h2 le_rfl).Adj u w := by
  set c := O.childAt v i hi1 hi2
  have h2 : 1 ≤ childCount H.isTree O.root c :=
    le_trans (by decide : 1 ≤ 2) (O.two_le_childCount_of_internal hint)
  have hblk_v : O.skeletonBlockVerts v i i = insert v (subtreeFinset H.isTree O.root c) :=
    O.skeletonBlockVerts_singleton v i hi1 hi2
  have hblk_c : O.skeletonBlockVerts c 1 (childCount H.isTree O.root c) =
      subtreeFinset H.isTree O.root c := O.skeletonBlockVerts_full c
  have hv_int : IsInternal H.skeleton v := O.isInternal_of_childCount_pos (by omega)
  have hvc : H.isTree.IsChild O.root v c := O.isChild_childAt v i hi1 hi2
  have hcr : c ≠ O.root := hvc.ne_root
  have hadj_v_in_c : ∀ x ∈ subtreeFinset H.isTree O.root c, H.graph.Adj v x → x = c := by
    intro x hx hgx
    have hsk : H.skeleton.Adj v x := by
      rcases H.graph_adj_iff.mp hgx with hsk | hlc
      · exact hsk
      · exact absurd (H.isLeaf_of_leafCycle_adj hlc).1 (isInternal_iff.mp hv_int)
    have hx_anc : H.isTree.IsAncestor O.root c x := (mem_subtreeFinset_iff H.isTree).mp hx
    have hv_anc_x : H.isTree.IsAncestor O.root v x :=
      H.isTree.isAncestor_trans hvc.isAncestor hx_anc
    have hch_vx : H.isTree.IsChild O.root v x := by
      rcases (H.isTree.adj_iff_isChild_or_isChild (o := O.root)).mp hsk with h1 | h2'
      · exact h1
      · exfalso
        have h1 := H.isTree.vertexLength_le_of_isAncestor hv_anc_x
        have hpar : H.isTree.treeParent O.root v = x :=
          H.isTree.isAncestor_treeParent_of_isChild h2'
        have h2'' := H.isTree.vertexLength_treeParent_add_one h2'.ne_root
        rw [hpar] at h2''
        omega
    by_contra hxc
    exact Set.disjoint_left.mp (H.isTree.disjoint_sector_of_isChild_ne hvc hch_vx (Ne.symm hxc))
      hx_anc (H.isTree.isAncestor_refl O.root x)
  have hll : O.lastLeaf (O.childAt c (childCount H.isTree O.root c) h2 le_rfl) = O.lastLeaf c :=
    O.lastLeaf_last_child hint
  have hω1 : O.omegaVertex .type1 c (childCount H.isTree O.root c) h2 le_rfl =
      O.omegaVertex .type1 v i hi1 hi2 := O.omegaVertex_one_dep .type1 hi1 hi2 hint
  cases t with
  | type1 =>
    rcases hadj with ⟨hu, hw, hguw⟩ | h_extra
    · rw [hblk_v, Finset.mem_insert] at hu hw
      rcases hu with rfl | hu_c <;> rcases hw with rfl | hw_c
      · exact absurd hguw (H.graph.loopless.irrefl _)
      · exact Or.inl (Or.inl ⟨rfl, hadj_v_in_c w hw_c hguw⟩)
      · exact Or.inl (Or.inr ⟨hadj_v_in_c u hu_c hguw.symm, rfl⟩)
      · exact Or.inr (Or.inl ⟨hblk_c.symm ▸ hu_c, hblk_c.symm ▸ hw_c, hguw⟩)
    · refine Or.inr (Or.inr ?_)
      change (u = O.lastLeaf (O.childAt c (childCount H.isTree O.root c) h2 le_rfl) ∧
          w = O.omegaVertex .type1 c (childCount H.isTree O.root c) h2 le_rfl) ∨
        (u = O.omegaVertex .type1 c (childCount H.isTree O.root c) h2 le_rfl ∧
          w = O.lastLeaf (O.childAt c (childCount H.isTree O.root c) h2 le_rfl))
      rw [hll, hω1]
      exact h_extra
  | type2 =>
    rcases hadj with ⟨hu, hw, hguw, _⟩
    rw [hblk_v, Finset.mem_insert] at hu hw
    rcases hu with rfl | hu_c <;> rcases hw with rfl | hw_c
    · exact absurd hguw (H.graph.loopless.irrefl _)
    · exact Or.inl (Or.inl ⟨rfl, hadj_v_in_c w hw_c hguw⟩)
    · exact Or.inl (Or.inr ⟨hadj_v_in_c u hu_c hguw.symm, rfl⟩)
    · exact Or.inr ⟨hblk_c.symm ▸ hu_c, hblk_c.symm ▸ hw_c, hguw, fun hbad ↦ hcr hbad.1⟩

/-! ### 2-Dependency Case (`i < j`) -/

/-- Well-definedness of both recursive calls `AH_1(v, i, i)` and `AH_t(v, i + 1, j)` when
`i < j`. -/
theorem isWellDefinedAH_two_dep (O : AdjacencyOrder H) (t : AHType) {v : V} {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ childCount H.isTree O.root v) :
    O.IsWellDefinedAH .type1 v i i ∧ O.IsWellDefinedAH t v (i + 1) j := by
  refine ⟨⟨hi1, le_rfl, by omega, ?_⟩, ⟨by omega, by omega, hj, ?_⟩⟩
  · rintro ⟨_, rfl, _, hEq⟩; omega
  · rintro ⟨_, _, hEq, _⟩; omega

/-- The third representative of the left call `AH_1(v, i, i)` equals the first leaf of
`c_{v, i + 1}`. -/
theorem omegaVertex_left_two_dep (O : AdjacencyOrder H) {v : V} {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ childCount H.isTree O.root v) :
    O.omegaVertex .type1 v i hi1 (by omega) =
      O.firstLeaf (O.childAt v (i + 1) (by omega) (by omega)) :=
  O.nextLeaf_lastLeaf_childAt v i hi1 (by omega)

/-- Partition of `skeletonBlockVerts v i j` into `V_0(v, i, i)` and `V_0(v, i + 1, j)` with
intersection `{v}`. -/
theorem skeletonBlockVerts_two_dep (O : AdjacencyOrder H) {v : V} {i j : ℕ}
    (_hi1 : 1 ≤ i) (hij : i < j) (_hj : j ≤ childCount H.isTree O.root v) :
    O.skeletonBlockVerts v i j =
      O.skeletonBlockVerts v i i ∪ O.skeletonBlockVerts v (i + 1) j ∧
    O.skeletonBlockVerts v i i ∩ O.skeletonBlockVerts v (i + 1) j = {v} := by
  refine ⟨?_, ?_⟩
  · ext u
    rw [Finset.mem_union, O.mem_skeletonBlockVerts_iff, O.mem_skeletonBlockVerts_iff,
      O.mem_skeletonBlockVerts_iff]
    constructor
    · rintro (rfl | ⟨k, hk1, hk2, hik, hkj, hu⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases eq_or_lt_of_le hik with rfl | hlt
        · exact Or.inl (Or.inr ⟨i, hk1, hk2, le_rfl, le_rfl, hu⟩)
        · exact Or.inr (Or.inr ⟨k, hk1, hk2, by omega, hkj, hu⟩)
    · rintro ((rfl | ⟨k, hk1, hk2, hik, hki, hu⟩) | (rfl | ⟨k, hk1, hk2, hik, hkj, hu⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hk1, hk2, hik, by omega, hu⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hk1, hk2, by omega, hkj, hu⟩
  · ext u
    rw [Finset.mem_inter, Finset.mem_singleton, O.mem_skeletonBlockVerts_iff,
      O.mem_skeletonBlockVerts_iff]
    constructor
    · rintro ⟨hu1 | ⟨k₁, hk₁1, hk₁2, hi1k, hk1i, hu₁⟩,
        hu2 | ⟨k₂, hk₂1, hk₂2, hi2k, hk2j, hu₂⟩⟩
      · exact hu1
      · exact hu1
      · exact hu2
      · exfalso
        exact Finset.disjoint_left.mp
          (O.disjoint_subtreeFinset_childAt v hk₁1 hk₁2 hk₂1 hk₂2 (by omega)) hu₁ hu₂
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- Strict decrease of `skeletonBlockVerts.card` on both recursive calls when `i < j`. -/
theorem card_skeletonBlockVerts_two_dep_lt (O : AdjacencyOrder H) {v : V} {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ childCount H.isTree O.root v) :
    (O.skeletonBlockVerts v i i).card < (O.skeletonBlockVerts v i j).card ∧
    (O.skeletonBlockVerts v (i + 1) j).card < (O.skeletonBlockVerts v i j).card := by
  have ⟨hunion, hinter⟩ := O.skeletonBlockVerts_two_dep hi1 hij hj
  have hsub1 : O.skeletonBlockVerts v i i ⊆ O.skeletonBlockVerts v i j := by
    rw [hunion]; exact Finset.subset_union_left
  have hsub2 : O.skeletonBlockVerts v (i + 1) j ⊆ O.skeletonBlockVerts v i j := by
    rw [hunion]; exact Finset.subset_union_right
  have hc1_mem : O.childAt v i hi1 (by omega) ∈ O.skeletonBlockVerts v i i :=
    O.mem_skeletonBlockVerts_iff.mpr
      (Or.inr ⟨i, hi1, by omega, le_rfl, le_rfl,
        (mem_subtreeFinset_iff H.isTree).mpr (H.isTree.isAncestor_refl _ _)⟩)
  have hc2_mem : O.childAt v (i + 1) (by omega) (by omega) ∈ O.skeletonBlockVerts v (i + 1) j :=
    O.mem_skeletonBlockVerts_iff.mpr
      (Or.inr ⟨i + 1, by omega, by omega, le_rfl, by omega,
        (mem_subtreeFinset_iff H.isTree).mpr (H.isTree.isAncestor_refl _ _)⟩)
  have hc1_ne : O.childAt v i hi1 (by omega) ≠ v :=
    (O.isChild_childAt v i hi1 (by omega)).ne.symm
  have hc2_ne : O.childAt v (i + 1) (by omega) (by omega) ≠ v :=
    (O.isChild_childAt v (i + 1) (by omega) (by omega)).ne.symm
  have hc2_not1 : O.childAt v (i + 1) (by omega) (by omega) ∉ O.skeletonBlockVerts v i i := by
    intro h
    have hin : O.childAt v (i + 1) (by omega) (by omega) ∈ ({v} : Finset V) :=
      hinter ▸ Finset.mem_inter.mpr ⟨h, hc2_mem⟩
    exact hc2_ne (Finset.mem_singleton.mp hin)
  have hc1_not2 : O.childAt v i hi1 (by omega) ∉ O.skeletonBlockVerts v (i + 1) j := by
    intro h
    have hin : O.childAt v i hi1 (by omega) ∈ ({v} : Finset V) :=
      hinter ▸ Finset.mem_inter.mpr ⟨hc1_mem, h⟩
    exact hc1_ne (Finset.mem_singleton.mp hin)
  refine ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub1).mpr
    ⟨_, hsub2 hc2_mem, hc2_not1⟩),
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub2).mpr
    ⟨_, hsub1 hc1_mem, hc1_not2⟩)⟩

/-- Exact vertex union and intersection in the 2-dependency case (`main.tex:380, 469, 481`):
`V(AH_1(v, i, i)) ∪ V(AH_t(v, i + 1, j)) = V(AH_t(v, i, j))` and
`V(AH_1(v, i, i)) ∩ V(AH_t(v, i + 1, j)) = {v, l_{c_{v, i + 1}, 1}}`. -/
theorem ahVerts_two_dep (O : AdjacencyOrder H) {t : AHType} {v : V} {i j : ℕ}
    (hwf : O.IsWellDefinedAH t v i j) (hij : i < j) :
    let x := O.firstLeaf
      (O.childAt v (i + 1) (by have := hwf.hi1; omega) (by have := hwf.hj; omega))
    O.ahVerts .type1 v i i hwf.hi1 le_rfl (by have := hwf.hj; omega) ∪
      O.ahVerts t v (i + 1) j (by have := hwf.hi1; omega) (by omega) hwf.hj =
      O.ahVerts t v i j hwf.hi1 hwf.hij hwf.hj ∧
    O.ahVerts .type1 v i i hwf.hi1 le_rfl (by have := hwf.hj; omega) ∩
      O.ahVerts t v (i + 1) j (by have := hwf.hi1; omega) (by omega) hwf.hj = {v, x} := by
  have hi1 := hwf.hi1
  have hij_le := hwf.hij
  have hj := hwf.hj
  have hne := hwf.ne_full
  set x := O.firstLeaf (O.childAt v (i + 1) (by omega) (by omega))
  have hx_eq : O.omegaVertex .type1 v i hi1 (by omega) = x :=
    O.omegaVertex_left_two_dep hi1 hij hj
  have hx_in_R0 : x ∈ O.skeletonBlockVerts v (i + 1) j :=
    O.mem_skeletonBlockVerts_iff.mpr
      (Or.inr ⟨i + 1, by omega, by omega, le_rfl, by omega,
        (mem_subtreeFinset_iff H.isTree).mpr
          ((mem_subtreeLeaves_iff H.isTree).mp (O.firstLeaf_mem_subtreeLeaves _)).1⟩)
  have ⟨hunion, hinter⟩ := O.skeletonBlockVerts_two_dep hi1 hij hj
  cases t with
  | type1 =>
    have hω_not : O.omegaVertex .type1 v j (by omega) hj ∉ O.skeletonBlockVerts v i j :=
      O.omegaVertex_type1_notMem_skeletonBlockVerts ⟨hi1, hij_le, hj, hne⟩
    have hω_not_L0 : O.omegaVertex .type1 v j (by omega) hj ∉ O.skeletonBlockVerts v i i :=
      fun h ↦ hω_not (hunion ▸ Finset.mem_union_left _ h)
    refine ⟨?_, ?_⟩
    · ext u
      simp only [ahVerts, hx_eq, Finset.mem_union, Finset.mem_insert, hunion]
      constructor
      · rintro ((rfl | hu) | (rfl | hu))
        · exact Or.inr (Or.inr hx_in_R0)
        · exact Or.inr (Or.inl hu)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hu)
      · rintro (rfl | (hu | hu))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr hu)
        · exact Or.inr (Or.inr hu)
    · ext u
      simp only [ahVerts, hx_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | hu1, h2 | hu2⟩
        · exact Or.inr h1
        · exact Or.inr h1
        · exact absurd (h2 ▸ hu1) hω_not_L0
        · have hv_mem : u ∈ ({v} : Finset V) := hinter ▸ Finset.mem_inter.mpr ⟨hu1, hu2⟩
          exact Or.inl (Finset.mem_singleton.mp hv_mem)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl)),
            Or.inr (O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl))⟩
        · exact ⟨Or.inl rfl, Or.inr hx_in_R0⟩
  | type2 =>
    refine ⟨?_, ?_⟩
    · ext u
      simp only [ahVerts, hx_eq, Finset.mem_union, Finset.mem_insert, hunion]
      constructor
      · rintro ((rfl | hu) | hu)
        · exact Or.inr hx_in_R0
        · exact Or.inl hu
        · exact Or.inr hu
      · rintro (hu | hu)
        · exact Or.inl (Or.inr hu)
        · exact Or.inr hu
    · ext u
      simp only [ahVerts, hx_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hu1, hu2⟩
        · exact Or.inr rfl
        · have hv_mem : u ∈ ({v} : Finset V) := hinter ▸ Finset.mem_inter.mpr ⟨hu1, hu2⟩
          exact Or.inl (Finset.mem_singleton.mp hv_mem)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl)),
            O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl)⟩
        · exact ⟨Or.inl rfl, hx_in_R0⟩

/-- Edge decomposition in the 2-dependency case (`main.tex:471`): every edge of `AH_t(v, i, j)`
belongs to either `AH_1(v, i, i)` or `AH_t(v, i + 1, j)`. -/
theorem ahSubgraph_adj_two_dep (O : AdjacencyOrder H) {t : AHType} {v : V} {i j : ℕ}
    (hwf : O.IsWellDefinedAH t v i j) (hij : i < j) {u w : V}
    (hadj : (O.ahSubgraph t v i j hwf.hi1 hwf.hij hwf.hj).Adj u w) :
    (O.ahSubgraph .type1 v i i hwf.hi1 le_rfl (by have := hwf.hj; omega)).Adj u w ∨
      (O.ahSubgraph t v (i + 1) j (by have := hwf.hi1; omega) (by omega) hwf.hj).Adj u w := by
  have hi1 : 1 ≤ i := hwf.hi1
  have hj : j ≤ childCount H.isTree O.root v := hwf.hj
  have hmain : ∀ (hu : u ∈ O.skeletonBlockVerts v i j) (hw : w ∈ O.skeletonBlockVerts v i j)
      (hguw : H.graph.Adj u w)
      (hnot_excl : t = .type2 → ¬ (v = O.root ∧ i = 1 ∧ j = childCount H.isTree O.root O.root ∧
        ((u = O.firstLeaf (O.childAt v i hi1 (by omega)) ∧
          w = O.lastLeaf (O.childAt v j (by omega) hj)) ∨
         (u = O.lastLeaf (O.childAt v j (by omega) hj) ∧
          w = O.firstLeaf (O.childAt v i hi1 (by omega)))))),
      (O.ahSubgraph .type1 v i i hi1 le_rfl (by omega)).Adj u w ∨
        (O.ahSubgraph t v (i + 1) j (by omega) (by omega) hj).Adj u w := by
    intro hu hw hguw hnot_excl
    have hR_of_blk : ∀ (huR : u ∈ O.skeletonBlockVerts v (i + 1) j)
        (hwR : w ∈ O.skeletonBlockVerts v (i + 1) j),
        (O.ahSubgraph t v (i + 1) j (by omega) (by omega) hj).Adj u w := by
      intro huR hwR
      cases t with
      | type1 => exact Or.inl ⟨huR, hwR, hguw⟩
      | type2 => exact ⟨huR, hwR, hguw, fun hbad ↦ by omega⟩
    rcases H.graph_adj_iff.mp hguw with hsk | hlc
    · have hsame_block : (u ∈ O.skeletonBlockVerts v i i ∧ w ∈ O.skeletonBlockVerts v i i) ∨
          (u ∈ O.skeletonBlockVerts v (i + 1) j ∧ w ∈ O.skeletonBlockVerts v (i + 1) j) := by
        have ⟨hunion, _⟩ := O.skeletonBlockVerts_two_dep hi1 hij hj
        rw [hunion, Finset.mem_union] at hu hw
        rcases hu with huL | huR <;> rcases hw with hwL | hwR
        · exact Or.inl ⟨huL, hwL⟩
        · by_cases huv : u = v
          · exact Or.inr ⟨huv ▸ O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl), hwR⟩
          · by_cases hwv : w = v
            · exact Or.inl ⟨huL, hwv ▸ O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl)⟩
            · exfalso
              obtain ⟨k₁, hk₁1, hk₁2, hik₁, hk₁i, hu₁⟩ :=
                (O.mem_skeletonBlockVerts_iff.mp huL).resolve_left huv
              obtain ⟨k₂, hk₂1, hk₂2, hik₂, hk₂j, hw₂⟩ :=
                (O.mem_skeletonBlockVerts_iff.mp hwR).resolve_left hwv
              have hdisj := H.isTree.disjoint_sector_of_isChild_ne
                (O.isChild_childAt v k₁ hk₁1 hk₁2) (O.isChild_childAt v k₂ hk₂1 hk₂2)
                (O.childAt_ne_of_ne v hk₁1 hk₁2 hk₂1 hk₂2 (by omega))
              rcases (H.isTree.adj_iff_isChild_or_isChild (o := O.root)).mp hsk with hch | hch
              · exact Set.disjoint_left.mp hdisj
                  (H.isTree.isAncestor_trans ((mem_subtreeFinset_iff H.isTree).mp hu₁)
                    hch.isAncestor)
                  ((mem_subtreeFinset_iff H.isTree).mp hw₂)
              · exact Set.disjoint_left.mp hdisj ((mem_subtreeFinset_iff H.isTree).mp hu₁)
                  (H.isTree.isAncestor_trans ((mem_subtreeFinset_iff H.isTree).mp hw₂)
                    hch.isAncestor)
        · by_cases hwv : w = v
          · exact Or.inr ⟨huR, hwv ▸ O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl)⟩
          · by_cases huv : u = v
            · exact Or.inl ⟨huv ▸ O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl), hwL⟩
            · exfalso
              obtain ⟨k₁, hk₁1, hk₁2, hik₁, hk₁j, hu₁⟩ :=
                (O.mem_skeletonBlockVerts_iff.mp huR).resolve_left huv
              obtain ⟨k₂, hk₂1, hk₂2, hik₂, hk₂i, hw₂⟩ :=
                (O.mem_skeletonBlockVerts_iff.mp hwL).resolve_left hwv
              have hdisj := H.isTree.disjoint_sector_of_isChild_ne
                (O.isChild_childAt v k₁ hk₁1 hk₁2) (O.isChild_childAt v k₂ hk₂1 hk₂2)
                (O.childAt_ne_of_ne v hk₁1 hk₁2 hk₂1 hk₂2 (by omega))
              rcases (H.isTree.adj_iff_isChild_or_isChild (o := O.root)).mp hsk with hch | hch
              · exact Set.disjoint_left.mp hdisj
                  (H.isTree.isAncestor_trans ((mem_subtreeFinset_iff H.isTree).mp hu₁)
                    hch.isAncestor)
                  ((mem_subtreeFinset_iff H.isTree).mp hw₂)
              · exact Set.disjoint_left.mp hdisj ((mem_subtreeFinset_iff H.isTree).mp hu₁)
                  (H.isTree.isAncestor_trans ((mem_subtreeFinset_iff H.isTree).mp hw₂)
                    hch.isAncestor)
        · exact Or.inr ⟨huR, hwR⟩
      rcases hsame_block with ⟨huL, hwL⟩ | ⟨huR, hwR⟩
      · exact Or.inl (Or.inl ⟨huL, hwL, H.graph_adj_iff.mpr (Or.inl hsk)⟩)
      · exact Or.inr (hR_of_blk huR hwR)
    · have hconsec := O.leafCycle_adj_consecutive_in_ah hwf hu hw hlc hnot_excl
      have ⟨hu_leaf, hw_leaf⟩ := H.isLeaf_of_leafCycle_adj hlc
      have hu_int := (O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 hwf.hij hj hu_leaf).mp hu
      have hw_int := (O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 hwf.hij hj hw_leaf).mp hw
      have hgap := O.xMax_childAt_add_one_eq_xMin_childAt v i hi1 (by omega)
      set m := O.xMax (O.childAt v i hi1 (by omega))
      rcases le_or_gt (O.leafX u) m with hum | hum <;>
        rcases le_or_gt (O.leafX w) m with hwm | hwm
      · exact Or.inl (Or.inl
          ⟨(O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 le_rfl (by omega) hu_leaf).mpr
            ⟨hu_int.1, hum⟩,
           (O.mem_skeletonBlockVerts_of_isLeaf_iff hi1 le_rfl (by omega) hw_leaf).mpr
            ⟨hw_int.1, hwm⟩, H.graph_adj_iff.mpr (Or.inr hlc)⟩)
      · have hu_m : O.leafX u = m := by omega
        have hw_m1 : O.leafX w = m + 1 := by omega
        have hu_last : u = O.lastLeaf (O.childAt v i hi1 (by omega)) :=
          O.leafX_inj hu_leaf (O.lastLeaf_isLeaf _) (by rw [hu_m, O.leafX_lastLeaf])
        have hw_ω : w = O.omegaVertex .type1 v i hi1 (by omega) := by
          rw [O.omegaVertex_left_two_dep hi1 hij hj]
          exact O.leafX_inj hw_leaf (O.firstLeaf_isLeaf _)
            (by rw [hw_m1, O.leafX_firstLeaf, ← hgap])
        exact Or.inl (Or.inr (Or.inl ⟨hu_last, hw_ω⟩))
      · have hw_m : O.leafX w = m := by omega
        have hu_m1 : O.leafX u = m + 1 := by omega
        have hw_last : w = O.lastLeaf (O.childAt v i hi1 (by omega)) :=
          O.leafX_inj hw_leaf (O.lastLeaf_isLeaf _) (by rw [hw_m, O.leafX_lastLeaf])
        have hu_ω : u = O.omegaVertex .type1 v i hi1 (by omega) := by
          rw [O.omegaVertex_left_two_dep hi1 hij hj]
          exact O.leafX_inj hu_leaf (O.firstLeaf_isLeaf _)
            (by rw [hu_m1, O.leafX_firstLeaf, ← hgap])
        exact Or.inl (Or.inr (Or.inr ⟨hu_ω, hw_last⟩))
      · exact Or.inr (hR_of_blk
          ((O.mem_skeletonBlockVerts_of_isLeaf_iff (by omega) (by omega) hj hu_leaf).mpr
            ⟨by omega, hu_int.2⟩)
          ((O.mem_skeletonBlockVerts_of_isLeaf_iff (by omega) (by omega) hj hw_leaf).mpr
            ⟨by omega, hw_int.2⟩))
  cases t with
  | type1 =>
    rcases hadj with ⟨hu, hw, hguw⟩ | h_extra
    · exact hmain hu hw hguw (fun h ↦ by cases h)
    · exact Or.inr (Or.inr h_extra)
  | type2 =>
    rcases hadj with ⟨hu, hw, hguw, hnot_excl⟩
    exact hmain hu hw hguw (fun _ ↦ hnot_excl)

/-- **Formalization Note 2 structural lemma**: when `t = type2`, `j = i + 1`, and `c_{v, i + 1}` is
a leaf, the left recursive call `AH_1(v, i, i)` has the exact same vertex set as `AH_2(v, i, i + 1)`
(hence is not `StrictlySmallerAH` under Definition 8). -/
theorem ahVerts_left_eq_of_leaf_next (O : AdjacencyOrder H) {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ childCount H.isTree O.root v)
    (hleaf : IsLeaf H.skeleton (O.childAt v (i + 1) (by omega) hi2)) :
    O.ahVerts .type1 v i i hi1 le_rfl (by omega) =
      O.ahVerts .type2 v i (i + 1) hi1 (by omega) hi2 := by
  have hx : O.omegaVertex .type1 v i hi1 (by omega) = O.childAt v (i + 1) (by omega) hi2 := by
    rw [O.omegaVertex_left_two_dep hi1 (Nat.lt_succ_self i) hi2, O.firstLeaf_of_isLeaf hleaf]
  have hsub_leaf : subtreeFinset H.isTree O.root (O.childAt v (i + 1) (by omega) hi2) =
      {O.childAt v (i + 1) (by omega) hi2} :=
    O.subtreeFinset_eq_singleton_of_isLeaf
      (O.isChild_childAt v (i + 1) (by omega) hi2).ne_root hleaf
  have hunion := (O.skeletonBlockVerts_two_dep hi1 (Nat.lt_succ_self i) hi2).1
  have hblk_r := O.skeletonBlockVerts_singleton v (i + 1) (by omega) hi2
  simp only [ahVerts, hx, hunion, hblk_r, hsub_leaf]
  ext u
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  have hv_in : v ∈ O.skeletonBlockVerts v i i :=
    O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl)
  constructor
  · rintro (rfl | hu)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl hu
  · rintro (hu | (rfl | rfl))
    · exact Or.inr hu
    · exact Or.inr hv_in
    · exact Or.inl rfl

theorem ahReps_one_dep (O : AdjacencyOrder H) (t : AHType) {v : V} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v)
    (hint : IsInternal H.skeleton (O.childAt v i hi1 hi2)) :
    let ch := O.childAt v i hi1 hi2
    have h2 : 1 ≤ childCount H.isTree O.root ch :=
      le_trans (by decide : 1 ≤ 2) (O.two_le_childCount_of_internal hint)
    O.ahReps t ch 1 (childCount H.isTree O.root ch) le_rfl h2 le_rfl =
      {ch, O.firstLeaf ch, O.omegaVertex t v i hi1 hi2} := by
  simp only [ahReps]
  rw [O.firstLeaf_first_child hint, O.omegaVertex_one_dep t hi1 hi2 hint]

theorem ahReps_two_dep_left (O : AdjacencyOrder H) {v : V} {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ childCount H.isTree O.root v) :
    O.ahReps .type1 v i i hi1 le_rfl (by omega) =
      {v, O.firstLeaf (O.childAt v i hi1 (by omega)),
        O.firstLeaf (O.childAt v (i + 1) (by omega) (by omega))} := by
  simp only [ahReps]
  rw [O.omegaVertex_left_two_dep hi1 hij hj]

theorem ahReps_two_dep_right (O : AdjacencyOrder H) (t : AHType) {v : V} {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ childCount H.isTree O.root v) :
    O.ahReps t v (i + 1) j (by omega) (by omega) hj =
      {v, O.firstLeaf (O.childAt v (i + 1) (by omega) (by omega)),
        O.omegaVertex t v j (by omega) hj} := by
  rfl

end AdjacencyOrder

end Papers.arxiv_2506_02346
