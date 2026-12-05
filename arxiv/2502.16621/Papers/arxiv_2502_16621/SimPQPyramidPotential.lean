module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.SimPQPyramidValid

import Mathlib.Tactic.Linarith

/-!
# Pyramid Potential Monotonicity, Leaf Bounds, and Quadratic Cell-Time Caps

This module establishes the Bläsius–Rutter potential monotonicity and quadratic work bounds for
any partial normalization pyramid satisfying `PyramidPartialValid` (`SimPQPyramidValid.lean`):

* `sinkBound` and `sum_sinkBound_le_size`: sink leaf counts bounded by `S.size`.
* `cellPhi`, `cellLeaves`, and `cellPhi_le_min`: multi-child potential monotonicity
  $\Phi(\mathrm{cell}[l, r]) \le \min(m_l, m_r)$ proved via `sum_phi_le_of_disjoint_targets` and
  `NormalizedArc.pNode3_lifts`.
* `leafCap`, `cellLeaves_le_leafCap`, and `cellLen_le_leafCap_add_one`: uniform state-independent
  leaf-count and node-count caps for every pyramid cell.
* `cellTimeCap`, `buildCellM_time_le_cap`, and `sum_cellTimeCap_le`: pure state-independent
  per-cell time caps summing to $O(k^2 + (\sum_l m_l)^2)$ across all diagonals `d ≥ 2`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Sink/Source Leaf Bounds and Instance Size -/

/-- Every `PQTree` has at most as many leaves as nodes. -/
theorem PQTree.leavesList_length_le_nodeCount {α : Type*} (T : PQTree α) :
    T.leavesList.length ≤ T.nodeCount := by
  match T with
  | .null => simp
  | .empty => simp
  | .leaf _ => simp
  | .pNode cs =>
    rw [leavesList_pNode, nodeCount_pNode, List.length_flatMap]
    have hsum : ∀ ls : List (PQTree α),
        (∀ c ∈ ls, c.leavesList.length ≤ c.nodeCount) →
        (ls.map fun c ↦ c.leavesList.length).sum ≤ (ls.map PQTree.nodeCount).sum := by
      intro ls hl
      induction ls with
      | nil => simp
      | cons c rest ih =>
        have h1 := hl c List.mem_cons_self
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons]; omega
    have hle := hsum cs fun c hc ↦ c.leavesList_length_le_nodeCount
    omega
  | .qNode cs =>
    rw [leavesList_qNode, nodeCount_qNode, List.length_flatMap]
    have hsum : ∀ ls : List (PQTree α),
        (∀ c ∈ ls, c.leavesList.length ≤ c.nodeCount) →
        (ls.map fun c ↦ c.leavesList.length).sum ≤ (ls.map PQTree.nodeCount).sum := by
      intro ls hl
      induction ls with
      | nil => simp
      | cons c rest ih =>
        have h1 := hl c List.mem_cons_self
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons]; omega
    have hle := hsum cs fun c hc ↦ c.leavesList_length_le_nodeCount
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- For any non-null node `u` of a `SimPQInstance`, `S.leafBound u ≤ (S.tree u).nodeCount`. -/
theorem SimPQInstance.leafBound_le_nodeCount (S : SimPQInstance) (u : Fin S.numNodes)
    (hne : S.tree u ≠ .null) : S.leafBound u ≤ (S.tree u).nodeCount := by
  have hnd : (S.tree u).leavesList.Nodup := ((PQTree.wellFormed_iff _).mp (S.tree_wf u)).1
  have hlv : (S.tree u).leaves = Finset.univ := S.tree_leaves u hne
  have hcard : (S.tree u).leavesList.length = S.leafBound u := by
    have h1 : (S.tree u).leavesList.toFinset = (S.tree u).leaves := by
      ext x; simp [List.mem_toFinset, PQTree.mem_leaves]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, hlv, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  calc S.leafBound u = (S.tree u).leavesList.length := hcard.symm
    _ ≤ (S.tree u).nodeCount := (S.tree u).leavesList_length_le_nodeCount

/-- Leaf count of sink `i` (`0` out of range) for an alternating-path instance with `k` sinks. -/
def sinkBound (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes) (i : ℕ) : ℕ :=
  if hi : i < k then S.leafBound ⟨i, by omega⟩ else 0

/-- Unfolding equation for `sinkBound`. -/
theorem sinkBound_eq (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes) (i : ℕ) :
    sinkBound S k hk i = if hi : i < k then S.leafBound ⟨i, by omega⟩ else 0 := by rfl

/-- Sum of sink leaf counts is at most `S.size` when all trees are non-null. -/
theorem sum_sinkBound_le_size (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes)
    (hnn : ∀ u : Fin S.numNodes, S.tree u ≠ .null) :
    ((List.range k).map (sinkBound S k hk)).sum ≤ S.size := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hle_sum : ((List.range k).map (sinkBound S k hk)).sum ≤
      ∑ u : Fin S.numNodes, (S.tree u).nodeCount := by
    have h1 : ((List.range k).map (sinkBound S k hk)).sum =
        ∑ i ∈ Finset.range k, sinkBound S k hk i := by
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [h1]
    have hsn_pos : 0 < S.numNodes := by omega
    have hk_le : k ≤ S.numNodes := by omega
    have hinj : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k,
        (if ha : a < S.numNodes then (⟨a, ha⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩) =
        (if hb : b < S.numNodes then ⟨b, hb⟩ else ⟨0, hsn_pos⟩) → a = b := by
      intro a ha b hb heq
      have ha' : a < S.numNodes := lt_of_lt_of_le (Finset.mem_range.mp ha) hk_le
      have hb' : b < S.numNodes := lt_of_lt_of_le (Finset.mem_range.mp hb) hk_le
      simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at heq
      exact heq
    have hsub : (Finset.range k).image
        (fun a ↦ if ha : a < S.numNodes then (⟨a, ha⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩) ⊆
        Finset.univ := Finset.subset_univ _
    calc ∑ i ∈ Finset.range k, sinkBound S k hk i
        ≤ ∑ i ∈ Finset.range k,
            (S.tree (if hi : i < S.numNodes then ⟨i, hi⟩ else ⟨0, hsn_pos⟩)).nodeCount := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          have his : i < S.numNodes := by omega
          simp only [sinkBound_eq, hik, ↓reduceDIte]
          have hite : (if hi : i < S.numNodes then (⟨i, hi⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩) =
              ⟨i, his⟩ := by simp [his]
          rw [hite]
          exact S.leafBound_le_nodeCount ⟨i, his⟩ (hnn ⟨i, his⟩)
      _ = ∑ u ∈ (Finset.range k).image
            (fun a ↦ if ha : a < S.numNodes then (⟨a, ha⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩),
            (S.tree u).nodeCount := by
          rw [Finset.sum_image (fun a ha b hb heq ↦ hinj a ha b hb heq)]
      _ ≤ ∑ u : Fin S.numNodes, (S.tree u).nodeCount :=
          Finset.sum_le_sum_of_subset hsub
  have hsz : ∑ u : Fin S.numNodes, (S.tree u).nodeCount ≤ S.size := by
    rw [SimPQInstance.size_eq]; omega
  exact le_trans hle_sum hsz

/-- For each source `k + l` (`l + 1 < k`), its leaf bound is at most `min m_l m_{l + 1}`. -/
theorem srcBound_le_min {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    (harcs : S.arcs.length = 2 * (k - 1))
    (hep : ∀ j, j + 1 < k →
      ∀ (h1 : 2 * j < S.arcs.length) (h2 : 2 * j + 1 < S.arcs.length),
        (S.arcs[2 * j]'h1).src.1 = k + j ∧ (S.arcs[2 * j]'h1).tgt.1 = j ∧
        (S.arcs[2 * j + 1]'h2).src.1 = k + j ∧ (S.arcs[2 * j + 1]'h2).tgt.1 = j + 1)
    {l : ℕ} (hl : l + 1 < k) :
    S.leafBound ⟨k + l, by omega⟩ ≤ min (sinkBound S k hk l) (sinkBound S k hk (l + 1)) := by
  have h1 : 2 * l < S.arcs.length := by omega
  have h2 : 2 * l + 1 < S.arcs.length := by omega
  obtain ⟨hs1, ht1, hs2, ht2⟩ := hep l hl h1 h2
  have hL : S.leafBound ⟨k + l, by omega⟩ ≤ S.leafBound ⟨l, by omega⟩ := by
    have hc := Fintype.card_le_of_injective (S.arcs[2 * l]'h1).leafMap
      (S.arcs[2 * l]'h1).leafMap_inj
    simp only [Fintype.card_fin] at hc
    have hsrc : (S.arcs[2 * l]'h1).src = ⟨k + l, by omega⟩ := Fin.ext hs1
    have htgt : (S.arcs[2 * l]'h1).tgt = ⟨l, by omega⟩ := Fin.ext ht1
    rwa [hsrc, htgt] at hc
  have hR : S.leafBound ⟨k + l, by omega⟩ ≤ S.leafBound ⟨l + 1, by omega⟩ := by
    have hc := Fintype.card_le_of_injective (S.arcs[2 * l + 1]'h2).leafMap
      (S.arcs[2 * l + 1]'h2).leafMap_inj
    simp only [Fintype.card_fin] at hc
    have hsrc : (S.arcs[2 * l + 1]'h2).src = ⟨k + l, by omega⟩ := Fin.ext hs2
    have htgt : (S.arcs[2 * l + 1]'h2).tgt = ⟨l + 1, by omega⟩ := Fin.ext ht2
    rwa [hsrc, htgt] at hc
  simp only [sinkBound_eq, show l < k by omega, hl, ↓reduceDIte]
  exact le_min hL hR

/-! ### Cell Potential, Cell Leaf Counts, and Multi-Child Potential Monotonicity -/

/-- Total degree-`≥ 3` P-node potential `Φ` of cell `(l, r)`. -/
def cellPhi (k : ℕ) (cells : Array (List PyramidNode)) (l r : ℕ) : ℕ :=
  ((cellAt k cells l r).map fun N ↦ N.tree.phi).sum

/-- Unfolding equation for `cellPhi`. -/
theorem cellPhi_eq (k : ℕ) (cells : Array (List PyramidNode)) (l r : ℕ) :
    cellPhi k cells l r = ((cellAt k cells l r).map fun N ↦ N.tree.phi).sum := by rfl

/-- Total leaf count across all nodes in cell `(l, r)`. -/
def cellLeaves (k : ℕ) (cells : Array (List PyramidNode)) (l r : ℕ) : ℕ :=
  ((cellAt k cells l r).map PyramidNode.numLeaves).sum

/-- Unfolding equation for `cellLeaves`. -/
theorem cellLeaves_eq (k : ℕ) (cells : Array (List PyramidNode)) (l r : ℕ) :
    cellLeaves k cells l r = ((cellAt k cells l r).map PyramidNode.numLeaves).sum := by rfl

/-- Helper: partition a list sum by a key in `[0, m)` using `List.finRange`. -/
private theorem sum_map_eq_sum_range_filter_fin {α : Type*} (l : List α) (f : α → ℕ)
    (key : α → ℕ) (m : ℕ) (hkey : ∀ x ∈ l, key x < m) :
    (l.map f).sum =
      ((List.range m).map fun p ↦
        (((List.finRange l.length).filter fun idx ↦ decide (key (l[idx.1]'idx.2) = p)).map
          fun idx ↦ f (l[idx.1]'idx.2)).sum).sum := by
  have hpart : ∀ (idxs : List (Fin l.length)),
      (∀ idx ∈ idxs, key (l[idx.1]'idx.2) < m) →
      (idxs.map fun idx ↦ f (l[idx.1]'idx.2)).sum =
        ((List.range m).map fun p ↦
          ((idxs.filter fun idx ↦ decide (key (l[idx.1]'idx.2) = p)).map
            fun idx ↦ f (l[idx.1]'idx.2)).sum).sum := by
    intro idxs hidxs
    induction idxs with
    | nil => simp
    | cons a rest ih =>
      have ha : key (l[a.1]'a.2) < m := hidxs a List.mem_cons_self
      have hrest := ih fun x hx ↦ hidxs x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.sum_cons, hrest]
      have hadd : ∀ (ps : List ℕ), ps.Nodup → key (l[a.1]'a.2) ∈ ps →
          f (l[a.1]'a.2) +
            (ps.map fun p ↦
              ((rest.filter fun idx ↦ decide (key (l[idx.1]'idx.2) = p)).map
                fun idx ↦ f (l[idx.1]'idx.2)).sum).sum =
            (ps.map fun p ↦
              (((a :: rest).filter fun idx ↦ decide (key (l[idx.1]'idx.2) = p)).map
                fun idx ↦ f (l[idx.1]'idx.2)).sum).sum := by
        intro ps hnd hmem
        induction ps with
        | nil => simp at hmem
        | cons p ps' ihp =>
          rw [List.nodup_cons] at hnd
          rw [List.mem_cons] at hmem
          simp only [List.map_cons, List.sum_cons]
          rcases hmem with hpeq | hmem'
          · have hrest_eq : (ps'.map fun q ↦
                (((a :: rest).filter fun idx ↦ decide (key (l[idx.1]'idx.2) = q)).map
                  fun idx ↦ f (l[idx.1]'idx.2)).sum) =
                (ps'.map fun q ↦
                  ((rest.filter fun idx ↦ decide (key (l[idx.1]'idx.2) = q)).map
                    fun idx ↦ f (l[idx.1]'idx.2)).sum) := by
              refine List.map_congr_left fun q hq ↦ ?_
              have hne : key (l[a.1]'a.2) ≠ q := fun h ↦ hnd.1 (hpeq ▸ h ▸ hq)
              simp [hne]
            rw [hrest_eq, List.filter_cons, hpeq]
            simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
            omega
          · have hne : key (l[a.1]'a.2) ≠ p := fun h ↦ hnd.1 (h ▸ hmem')
            have hrec := ihp hnd.2 hmem'
            rw [List.filter_cons]
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
            omega
      exact hadd (List.range m) List.nodup_range (List.mem_range.mpr ha)
  have hfin : (l.map f).sum =
      ((List.finRange l.length).map fun idx ↦ f (l[idx.1]'idx.2)).sum := by
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
  rw [hfin]
  exact hpart (List.finRange l.length) fun idx _ ↦ hkey _ (List.getElem_mem idx.2)

/-- Helper: if `w ⊆ W.tree` maps via `W`'s parent map to a degree-`≥ 3` P-node `ν` of parent `U`,
and `U` has normalized arc `uMap` into middle node `M`, then `W.originPNode` is uniquely forced to
be the lift of `ν` in `M.tree`. -/
private theorem originPNode_eq_lift {M U W : PyramidNode} {wMap uMap : Array ℕ}
    {w ν μLift : PQTree ℕ}
    (hM : NodeBasicValid M) (hW : NodeBasicValid W)
    (hμ_sub : W.originPNode.IsSubtreeOf M.tree)
    (hidx_prop : ∀ idx, idx < W.numLeaves →
      ∃ hc : W.midChildIdx.getD idx 0 < W.originPNode.children.length,
        uMap.getD (wMap.getD idx 0) 0 ∈
          (W.originPNode.children[W.midChildIdx.getD idx 0]'hc).leavesList)
    (hstr : ∀ a b, a < W.numLeaves → b < W.numLeaves → a < b →
      W.midChildIdx.getD a 0 < W.midChildIdx.getD b 0)
    (hw_sub : w.IsSubtreeOf W.tree)
    (hmap : MapsToPNode3 (fun a ↦ wMap.getD a 0) U.tree w ν)
    (hlift_sub : μLift.IsSubtreeOf M.tree)
    (hlift_sp : ∀ (a b : ℕ) (ha : a < ν.children.length) (hb : b < ν.children.length), a ≠ b →
      ∀ x ∈ (ν.children[a]'ha).leavesList, ∀ y ∈ (ν.children[b]'hb).leavesList,
        IsSplitNode μLift (uMap.getD x 0) (uMap.getD y 0)) :
    W.originPNode = μLift := by
  obtain ⟨_, _, hw_p3, hw_sp⟩ := (mapsToPNode3_iff _ _ _ _).mp hmap
  obtain ⟨hM_can, _, _⟩ := (nodeBasicValid_iff M).mp hM
  obtain ⟨hW_can, hW_ne, hW_perm⟩ := (nodeBasicValid_iff W).mp hW
  rw [PQTree.isPNode3_iff] at hw_p3
  obtain ⟨ds, rfl, hds3⟩ := hw_p3
  have hWcan := (PQTree.isCanonical_iff W.tree).mp hW_can
  have hWcs : W.tree.IsCanonicalSubtree := by
    rcases hWcan.2 with hnull | hempty | hcs
    · exact absurd hnull hW_ne
    · rw [hempty, PQTree.isSubtreeOf_empty] at hw_sub; cases hw_sub
    · exact hcs
  have hwcs := hw_sub.isCanonicalSubtree hWcs
  rw [PQTree.isCanonicalSubtree_pNode] at hwcs
  obtain ⟨x₁, hx₁⟩ := List.exists_mem_of_length_pos
    (PQTree.length_leavesList_pos_of_isNonNullSubtree _
      (hwcs.2 _ (List.getElem_mem (by omega : 0 < ds.length))).isNonNullSubtree)
  obtain ⟨y₁, hy₁⟩ := List.exists_mem_of_length_pos
    (PQTree.length_leavesList_pos_of_isNonNullSubtree _
      (hwcs.2 _ (List.getElem_mem (by omega : 1 < ds.length))).isNonNullSubtree)
  have hsp_ν := hw_sp ds rfl hds3 0 1 (by omega) (by omega) (by omega) x₁ hx₁ y₁ hy₁
  obtain ⟨a, b, ha, hb, hab, hfx, hfy⟩ := (isSplitNode_iff _ _ _).mp hsp_ν
  have hsp_lift : IsSplitNode μLift (uMap.getD (wMap.getD x₁ 0) 0)
      (uMap.getD (wMap.getD y₁ 0) 0) :=
    hlift_sp a b ha hb hab _ hfx _ hfy
  have hx₁_W : x₁ ∈ W.tree.leavesList :=
    hw_sub.leavesList_subset x₁ (by
      rw [PQTree.leavesList_pNode, List.mem_flatMap]
      exact ⟨ds[0]'(by omega), List.getElem_mem _, hx₁⟩)
  have hy₁_W : y₁ ∈ W.tree.leavesList :=
    hw_sub.leavesList_subset y₁ (by
      rw [PQTree.leavesList_pNode, List.mem_flatMap]
      exact ⟨ds[1]'(by omega), List.getElem_mem _, hy₁⟩)
  have hx₁_lt : x₁ < W.numLeaves := List.mem_range.mp (hW_perm.subset hx₁_W)
  have hy₁_lt : y₁ < W.numLeaves := List.mem_range.mp (hW_perm.subset hy₁_W)
  have hxy_ne : x₁ ≠ y₁ := fun heq ↦ by
    subst heq
    have hnd := hw_sub.nodup hWcan.1
    rw [PQTree.leavesList_pNode] at hnd
    exact disjoint_getElem_leavesList hnd (by omega : 0 < ds.length) (by omega : 1 < ds.length)
      (by omega) hx₁ hy₁
  obtain ⟨hc1, hm1⟩ := hidx_prop x₁ hx₁_lt
  obtain ⟨hc2, hm2⟩ := hidx_prop y₁ hy₁_lt
  have hci_ne : W.midChildIdx.getD x₁ 0 ≠ W.midChildIdx.getD y₁ 0 := by
    rcases lt_or_gt_of_ne hxy_ne with h | h
    · exact Nat.ne_of_lt (hstr x₁ y₁ hx₁_lt hy₁_lt h)
    · exact Nat.ne_of_gt (hstr y₁ x₁ hy₁_lt hx₁_lt h)
  have hsp_orig : IsSplitNode W.originPNode (uMap.getD (wMap.getD x₁ 0) 0)
      (uMap.getD (wMap.getD y₁ 0) 0) :=
    (isSplitNode_iff _ _ _).mpr
      ⟨W.midChildIdx.getD x₁ 0, W.midChildIdx.getD y₁ 0, hc1, hc2, hci_ne, hm1, hm2⟩
  exact unique_splitNode ((PQTree.isCanonical_iff M.tree).mp hM_can).1
    hμ_sub hsp_orig hlift_sub hsp_lift

/-- **Multi-Child Potential Monotonicity (Left)**: `Φ(cell[l, r]) ≤ Φ(cell[l, r - 1])` for
`l + 2 ≤ r`. -/
theorem PyramidPartialValid.cellPhi_le_left {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l + 2 ≤ r) (hrk : r < k) (hd : r - l ≤ maxD) :
    cellPhi k cells l r ≤ cellPhi k cells l (r - 1) := by
  rw [cellPhi_eq, cellPhi_eq]
  set cur := cellAt k cells l r
  set leftCell := cellAt k cells l (r - 1)
  have hpart := sum_map_eq_sum_range_filter_fin cur (fun N ↦ N.tree.phi)
    PyramidNode.leftParentIdx leftCell.length fun W hW ↦ by
      obtain ⟨_, _, hlp, _⟩ := hv.level2_node l r hlr hrk hd W hW
      exact hlp
  rw [hpart]
  have hfin_left : (leftCell.map fun N ↦ N.tree.phi).sum =
      ((List.range leftCell.length).map fun p ↦
        if hp : p < leftCell.length then (leftCell[p]'hp).tree.phi else 0).sum := by
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by
      simp only [List.length_map] at hi1
      simp [hi1]
  rw [hfin_left]
  have hsum_le : ∀ (ps : List ℕ) (f g : ℕ → ℕ), (∀ p ∈ ps, f p ≤ g p) →
      (ps.map f).sum ≤ (ps.map g).sum := by
    intro ps f g hfg
    induction ps with
    | nil => simp
    | cons p rest ih =>
      have h1 := hfg p List.mem_cons_self
      have h2 := ih fun q hq ↦ hfg q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.sum_cons]; omega
  refine hsum_le (List.range leftCell.length) _ _ fun p hp ↦ ?_
  have hp_lt : p < leftCell.length := List.mem_range.mp hp
  simp only [hp_lt, ↓reduceDIte]
  set UL := leftCell[p]'hp_lt
  have hUL : NodeBasicValid UL := hv.basic l (r - 1) (by omega) (by omega) (by omega) UL
    (List.getElem_mem hp_lt)
  set idxs := (List.finRange cur.length).filter fun idx ↦
    decide ((cur[idx.1]'idx.2).leftParentIdx = p)
  set items : List (PQTree ℕ × (ℕ → ℕ)) := idxs.map fun idx ↦
    ((cur[idx.1]'idx.2).tree, fun a ↦ (cur[idx.1]'idx.2).leftMap.getD a 0)
  have hmap_eq : (idxs.map fun idx ↦ (cur[idx.1]'idx.2).tree.phi).sum =
      (items.map fun it ↦ it.1.phi).sum := by
    simp [items, List.map_map, Function.comp_def]
  rw [hmap_eq]
  obtain ⟨hUL_can, hUL_ne, _⟩ := (nodeBasicValid_iff UL).mp hUL
  refine sum_phi_le_of_disjoint_targets hUL_can hUL_ne items (fun it hit ↦ ?_)
    (fun i j hi hj ν w₁ w₂ hw₁ hw₂ hm₁ hm₂ ↦ ?_)
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hit
    have hp_eq : (cur[idx.1]'idx.2).leftParentIdx = p :=
      of_decide_eq_true (List.mem_filter.mp hidx).2
    obtain ⟨_, _, hlp, _, _, _, _, _, _, _, harcL, _⟩ :=
      hv.level2_node l r hlr hrk hd _ (List.getElem_mem idx.2)
    have hUL_eq : leftCell[(cur[idx.1]'idx.2).leftParentIdx]'hlp = UL := by
      simp only [hp_eq]; rfl
    exact hUL_eq ▸ harcL
  · simp only [items, List.length_map] at hi hj
    simp only [items, List.getElem_map] at hw₁ hw₂ hm₁ hm₂
    set idx₁ := idxs[i]'hi
    set idx₂ := idxs[j]'hj
    set W₁ := cur[idx₁.1]'idx₁.2
    set W₂ := cur[idx₂.1]'idx₂.2
    have hp₁ : W₁.leftParentIdx = p :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
    have hp₂ : W₂.leftParentIdx = p :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hj)).2
    obtain ⟨_, hm1, hlp1, _, hμ1, hUL_rp1, _, _, _, _, _, _, hidx1, hstr1⟩ :=
      hv.level2_node l r hlr hrk hd W₁ (List.getElem_mem idx₁.2)
    obtain ⟨_, hm2, hlp2, _, hμ2, hUL_rp2, _, _, _, _, _, _, hidx2, hstr2⟩ :=
      hv.level2_node l r hlr hrk hd W₂ (List.getElem_mem idx₂.2)
    have hUL_eq1 : (cellAt k cells l (r - 1))[W₁.leftParentIdx]'hlp1 = UL := by
      simp only [hp₁]; rfl
    have hUL_eq2 : (cellAt k cells l (r - 1))[W₂.leftParentIdx]'hlp2 = UL := by
      simp only [hp₂]; rfl
    have hUL_rp1' : UL.rightParentIdx = W₁.originMidIdx := hUL_eq1 ▸ hUL_rp1
    have hUL_rp2' : UL.rightParentIdx = W₂.originMidIdx := hUL_eq2 ▸ hUL_rp2
    have hmid_eq : W₁.originMidIdx = W₂.originMidIdx := hUL_rp1'.symm.trans hUL_rp2'
    obtain ⟨_, hULrp, _, _, _, harcUL, _, _⟩ :=
      hv.parent_arcs (by omega : l < r - 1) (by omega) (by omega) (List.getElem_mem hp_lt)
    set M := (cellAt k cells (l + 1) (r - 1))[UL.rightParentIdx]'hULrp
    have hM : NodeBasicValid M := hv.basic (l + 1) (r - 1) (by omega) (by omega) (by omega) M
      (List.getElem_mem hULrp)
    have hW₁ : NodeBasicValid W₁ := hv.basic l r (by omega) hrk hd W₁ (List.getElem_mem idx₁.2)
    have hW₂ : NodeBasicValid W₂ := hv.basic l r (by omega) hrk hd W₂ (List.getElem_mem idx₂.2)
    have hM_eq1 : (cellAt k cells (l + 1) (r - 1))[W₁.originMidIdx]'hm1 = M := by
      simp only [← hUL_rp1']; rfl
    have hM_eq2 : (cellAt k cells (l + 1) (r - 1))[W₂.originMidIdx]'hm2 = M := by
      simp only [← hUL_rp2']; rfl
    have hμ1_sub : W₁.originPNode.IsSubtreeOf M.tree :=
      ((PQTree.mem_pNodes3_iff _ _).mp (hM_eq1 ▸ hμ1)).1
    have hμ2_sub : W₂.originPNode.IsSubtreeOf M.tree :=
      ((PQTree.mem_pNodes3_iff _ _).mp (hM_eq2 ▸ hμ2)).1
    obtain ⟨hν_sub, hν_p3, _, _⟩ := (mapsToPNode3_iff _ _ _ _).mp hm₁
    rw [PQTree.isPNode3_iff] at hν_p3
    obtain ⟨cs, rfl, hcs3⟩ := hν_p3
    obtain ⟨csM, hcsM_sub, _, hcsM_sp⟩ := harcUL.pNode3_lifts hν_sub hcs3
    have horig1 : W₁.originPNode = .pNode csM :=
      originPNode_eq_lift (uMap := UL.rightMap) hM hW₁ hμ1_sub
        (fun idx hidx ↦ by
          obtain ⟨_, _, hc, hmL, _⟩ := hidx1 idx hidx
          exact ⟨hc, by simpa only [hUL_eq1] using hmL⟩)
        hstr1 hw₁ hm₁ hcsM_sub
        (fun a b ha hb hab x hx y hy ↦ by
          simp only [PQTree.children_pNode] at ha hb hx hy
          exact hcsM_sp a b ha hb hab x hx y hy)
    have horig2 : W₂.originPNode = .pNode csM :=
      originPNode_eq_lift (uMap := UL.rightMap) hM hW₂ hμ2_sub
        (fun idx hidx ↦ by
          obtain ⟨_, _, hc, hmL, _⟩ := hidx2 idx hidx
          exact ⟨hc, by simpa only [hUL_eq2] using hmL⟩)
        hstr2 hw₂ hm₂ hcsM_sub
        (fun a b ha hb hab x hx y hy ↦ by
          simp only [PQTree.children_pNode] at ha hb hx hy
          exact hcsM_sp a b ha hb hab x hx y hy)
    have hidx_eq : idx₁.1 = idx₂.1 :=
      hv.level2_uniq l r hlr hrk hd idx₁.1 idx₂.1 idx₁.2 idx₂.2 hmid_eq (horig1.trans horig2.symm)
    have hnd_idxs : idxs.Nodup := (List.nodup_finRange cur.length).filter _
    exact (List.Nodup.getElem_inj_iff hnd_idxs).mp (Fin.ext hidx_eq)

/-- **Multi-Child Potential Monotonicity (Right)**: `Φ(cell[l, r]) ≤ Φ(cell[l + 1, r])` for
`l + 2 ≤ r`. -/
theorem PyramidPartialValid.cellPhi_le_right {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l + 2 ≤ r) (hrk : r < k) (hd : r - l ≤ maxD) :
    cellPhi k cells l r ≤ cellPhi k cells (l + 1) r := by
  rw [cellPhi_eq, cellPhi_eq]
  set cur := cellAt k cells l r
  set rightCell := cellAt k cells (l + 1) r
  have hpart := sum_map_eq_sum_range_filter_fin cur (fun N ↦ N.tree.phi)
    PyramidNode.rightParentIdx rightCell.length fun W hW ↦ by
      obtain ⟨_, _, _, hrp, _⟩ := hv.level2_node l r hlr hrk hd W hW
      exact hrp
  rw [hpart]
  have hfin_right : (rightCell.map fun N ↦ N.tree.phi).sum =
      ((List.range rightCell.length).map fun p ↦
        if hp : p < rightCell.length then (rightCell[p]'hp).tree.phi else 0).sum := by
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by
      simp only [List.length_map] at hi1
      simp [hi1]
  rw [hfin_right]
  have hsum_le : ∀ (ps : List ℕ) (f g : ℕ → ℕ), (∀ p ∈ ps, f p ≤ g p) →
      (ps.map f).sum ≤ (ps.map g).sum := by
    intro ps f g hfg
    induction ps with
    | nil => simp
    | cons p rest ih =>
      have h1 := hfg p List.mem_cons_self
      have h2 := ih fun q hq ↦ hfg q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.sum_cons]; omega
  refine hsum_le (List.range rightCell.length) _ _ fun p hp ↦ ?_
  have hp_lt : p < rightCell.length := List.mem_range.mp hp
  simp only [hp_lt, ↓reduceDIte]
  set UR := rightCell[p]'hp_lt
  have hUR : NodeBasicValid UR := hv.basic (l + 1) r (by omega) hrk (by omega) UR
    (List.getElem_mem hp_lt)
  set idxs := (List.finRange cur.length).filter fun idx ↦
    decide ((cur[idx.1]'idx.2).rightParentIdx = p)
  set items : List (PQTree ℕ × (ℕ → ℕ)) := idxs.map fun idx ↦
    ((cur[idx.1]'idx.2).tree, fun a ↦ (cur[idx.1]'idx.2).rightMap.getD a 0)
  have hmap_eq : (idxs.map fun idx ↦ (cur[idx.1]'idx.2).tree.phi).sum =
      (items.map fun it ↦ it.1.phi).sum := by
    simp [items, List.map_map, Function.comp_def]
  rw [hmap_eq]
  obtain ⟨hUR_can, hUR_ne, _⟩ := (nodeBasicValid_iff UR).mp hUR
  refine sum_phi_le_of_disjoint_targets hUR_can hUR_ne items (fun it hit ↦ ?_)
    (fun i j hi hj ν w₁ w₂ hw₁ hw₂ hm₁ hm₂ ↦ ?_)
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hit
    have hp_eq : (cur[idx.1]'idx.2).rightParentIdx = p :=
      of_decide_eq_true (List.mem_filter.mp hidx).2
    obtain ⟨_, _, _, hrp, _, _, _, _, _, _, _, harcR, _⟩ :=
      hv.level2_node l r hlr hrk hd _ (List.getElem_mem idx.2)
    have hUR_eq : rightCell[(cur[idx.1]'idx.2).rightParentIdx]'hrp = UR := by
      simp only [hp_eq]; rfl
    exact hUR_eq ▸ harcR
  · simp only [items, List.length_map] at hi hj
    simp only [items, List.getElem_map] at hw₁ hw₂ hm₁ hm₂
    set idx₁ := idxs[i]'hi
    set idx₂ := idxs[j]'hj
    set W₁ := cur[idx₁.1]'idx₁.2
    set W₂ := cur[idx₂.1]'idx₂.2
    have hp₁ : W₁.rightParentIdx = p :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
    have hp₂ : W₂.rightParentIdx = p :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hj)).2
    obtain ⟨_, hm1, _, hrp1, hμ1, _, hUR_lp1, _, _, _, _, _, hidx1, hstr1⟩ :=
      hv.level2_node l r hlr hrk hd W₁ (List.getElem_mem idx₁.2)
    obtain ⟨_, hm2, _, hrp2, hμ2, _, hUR_lp2, _, _, _, _, _, hidx2, hstr2⟩ :=
      hv.level2_node l r hlr hrk hd W₂ (List.getElem_mem idx₂.2)
    have hUR_eq1 : (cellAt k cells (l + 1) r)[W₁.rightParentIdx]'hrp1 = UR := by
      simp only [hp₁]; rfl
    have hUR_eq2 : (cellAt k cells (l + 1) r)[W₂.rightParentIdx]'hrp2 = UR := by
      simp only [hp₂]; rfl
    have hUR_lp1' : UR.leftParentIdx = W₁.originMidIdx := hUR_eq1 ▸ hUR_lp1
    have hUR_lp2' : UR.leftParentIdx = W₂.originMidIdx := hUR_eq2 ▸ hUR_lp2
    have hmid_eq : W₁.originMidIdx = W₂.originMidIdx := hUR_lp1'.symm.trans hUR_lp2'
    obtain ⟨hURlp, _, _, _, harcUR, _, _, _⟩ :=
      hv.parent_arcs (by omega : l + 1 < r) hrk (by omega) (List.getElem_mem hp_lt)
    set M := (cellAt k cells (l + 1) (r - 1))[UR.leftParentIdx]'hURlp
    have hM : NodeBasicValid M := hv.basic (l + 1) (r - 1) (by omega) (by omega) (by omega) M
      (List.getElem_mem hURlp)
    have hW₁ : NodeBasicValid W₁ := hv.basic l r (by omega) hrk hd W₁ (List.getElem_mem idx₁.2)
    have hW₂ : NodeBasicValid W₂ := hv.basic l r (by omega) hrk hd W₂ (List.getElem_mem idx₂.2)
    have hM_eq1 : (cellAt k cells (l + 1) (r - 1))[W₁.originMidIdx]'hm1 = M := by
      simp only [← hUR_lp1']; rfl
    have hM_eq2 : (cellAt k cells (l + 1) (r - 1))[W₂.originMidIdx]'hm2 = M := by
      simp only [← hUR_lp2']; rfl
    have hμ1_sub : W₁.originPNode.IsSubtreeOf M.tree :=
      ((PQTree.mem_pNodes3_iff _ _).mp (hM_eq1 ▸ hμ1)).1
    have hμ2_sub : W₂.originPNode.IsSubtreeOf M.tree :=
      ((PQTree.mem_pNodes3_iff _ _).mp (hM_eq2 ▸ hμ2)).1
    obtain ⟨hν_sub, hν_p3, _, _⟩ := (mapsToPNode3_iff _ _ _ _).mp hm₁
    rw [PQTree.isPNode3_iff] at hν_p3
    obtain ⟨cs, rfl, hcs3⟩ := hν_p3
    obtain ⟨csM, hcsM_sub, _, hcsM_sp⟩ := harcUR.pNode3_lifts hν_sub hcs3
    have horig1 : W₁.originPNode = .pNode csM :=
      originPNode_eq_lift (uMap := UR.leftMap) hM hW₁ hμ1_sub
        (fun idx hidx ↦ by
          obtain ⟨_, _, hc, _, hmR⟩ := hidx1 idx hidx
          exact ⟨hc, by simpa only [hUR_eq1] using hmR⟩)
        hstr1 hw₁ hm₁ hcsM_sub
        (fun a b ha hb hab x hx y hy ↦ by
          simp only [PQTree.children_pNode] at ha hb hx hy
          exact hcsM_sp a b ha hb hab x hx y hy)
    have horig2 : W₂.originPNode = .pNode csM :=
      originPNode_eq_lift (uMap := UR.leftMap) hM hW₂ hμ2_sub
        (fun idx hidx ↦ by
          obtain ⟨_, _, hc, _, hmR⟩ := hidx2 idx hidx
          exact ⟨hc, by simpa only [hUR_eq2] using hmR⟩)
        hstr2 hw₂ hm₂ hcsM_sub
        (fun a b ha hb hab x hx y hy ↦ by
          simp only [PQTree.children_pNode] at ha hb hx hy
          exact hcsM_sp a b ha hb hab x hx y hy)
    have hidx_eq : idx₁.1 = idx₂.1 :=
      hv.level2_uniq l r hlr hrk hd idx₁.1 idx₂.1 idx₁.2 idx₂.2 hmid_eq (horig1.trans horig2.symm)
    have hnd_idxs : idxs.Nodup := (List.nodup_finRange cur.length).filter _
    exact (List.Nodup.getElem_inj_iff hnd_idxs).mp (Fin.ext hidx_eq)

/-- **Uniform Cell Potential Bound**: `Φ(cell[l, r]) ≤ min m_l m_r` for every built cell `(l, r)`.
-/
theorem PyramidPartialValid.cellPhi_le_min {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l ≤ r) (hrk : r < k) (hd : r - l ≤ maxD) :
    cellPhi k cells l r ≤ min (sinkBound S k hk l) (sinkBound S k hk r) := by
  have hgen : ∀ d l, l + d < k → d ≤ maxD →
      cellPhi k cells l (l + d) ≤ min (sinkBound S k hk l) (sinkBound S k hk (l + d)) := by
    intro d
    induction d with
    | zero =>
      intro l hl _
      obtain ⟨N, hcell, hnl, _⟩ := hv.level0 l (by omega)
      obtain ⟨hN_can, _, hN_perm⟩ := (nodeBasicValid_iff N).mp
        (hv.basic l l (le_refl l) (by omega) (by omega) N (by simp [hcell]))
      have hphi := PQTree.phi_le_leavesList_length hN_can
      rw [hN_perm.length_eq, List.length_range, hnl] at hphi
      simp only [cellPhi_eq, hcell, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, min_self, sinkBound_eq, show l < k by omega, ↓reduceDIte]
      exact hphi
    | succ d' ih =>
      intro l hl hd'
      cases d' with
      | zero =>
        obtain ⟨N, hcell, hnl, _⟩ := hv.level1 l (by omega) (by omega)
        obtain ⟨hN_can, _, hN_perm⟩ := (nodeBasicValid_iff N).mp
          (hv.basic l (l + 1) (by omega) (by omega) (by omega) N (by simp [hcell]))
        have hphi := PQTree.phi_le_leavesList_length hN_can
        rw [hN_perm.length_eq, List.length_range, hnl] at hphi
        have hsrc := srcBound_le_min (hk := hk) hv.arcs_len hv.arcs_endpoints (by omega : l + 1 < k)
        simp only [Nat.zero_add, cellPhi_eq, hcell, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        exact le_trans hphi hsrc
      | succ d'' =>
        have hL := hv.cellPhi_le_left (l := l) (r := l + (d'' + 2)) (by omega) hl (by omega)
        have hR := hv.cellPhi_le_right (l := l) (r := l + (d'' + 2)) (by omega) hl (by omega)
        have h1 := ih l (by omega) (by omega)
        have h2 := ih (l + 1) (by omega) (by omega)
        have heq1 : l + (d'' + 2) - 1 = l + (d'' + 1) := by omega
        have heq2 : l + 1 + (d'' + 1) = l + (d'' + 2) := by omega
        rw [heq1] at hL
        rw [heq2] at h2
        exact le_min (le_trans hL (le_trans h1 (min_le_left _ _)))
          (le_trans hR (le_trans h2 (min_le_right _ _)))
  have h1 := hgen (r - l) l (by omega) hd
  have hadd : l + (r - l) = r := by omega
  rwa [hadd] at h1

/-! ### Uniform Cell Leaf-Count and Node-Count Caps -/

/-- State-independent upper bound on `cellLeaves k cells l r` for every `l ≤ r < k`. -/
def leafCap (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes) (l r : ℕ) : ℕ :=
  if l = r then sinkBound S k hk l
  else if r = l + 1 then min (sinkBound S k hk l) (sinkBound S k hk r)
  else 3 * min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1))

/-- Unfolding equation for `leafCap`. -/
theorem leafCap_eq (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes) (l r : ℕ) :
    leafCap S k hk l r =
      if l = r then sinkBound S k hk l
      else if r = l + 1 then min (sinkBound S k hk l) (sinkBound S k hk r)
      else 3 * min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1)) := by rfl

/-- Helper: a strictly increasing map on `[0, n)` bounded above by `m` forces `n ≤ m`. -/
private theorem strictMono_le_bound (f : ℕ → ℕ) (n m : ℕ)
    (hstr : ∀ a b, a < n → b < n → a < b → f a < f b)
    (hbnd : ∀ a, a < n → f a < m) : n ≤ m := by
  have hge : ∀ i, i < n → i ≤ f i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i' ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstr i' (i' + 1) (by omega) hi (by omega)
      omega
  cases n with
  | zero => exact Nat.zero_le _
  | succ n' =>
    have h1 := hge n' (by omega)
    have h2 := hbnd n' (by omega)
    omega

/-- Helper: sum of a `flatMap` equals sum of mapped sums. -/
private theorem sum_flatMap_eq {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Helper: for any `Nodup` list `l₁` mapped into a list `l₂`, `∑ l₁ ≤ ∑ l₂` (with `w : α → ℕ`). -/
private theorem sum_map_le_of_subset_nodup {α : Type*}
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (w : α → ℕ) :
    (l₁.map w).sum ≤ (l₂.map w).sum := by
  classical
  have h1 : (l₁.map w).sum = ∑ x ∈ l₁.toFinset, w x := by
    rw [List.sum_toFinset _ hnd₁]
  have h2 : ∀ l : List α, ∑ x ∈ l.toFinset, w x ≤ (l.map w).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases ha : a ∈ rest.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        exact le_trans ih (Nat.le_add_left _ _)
      · rw [Finset.sum_insert ha]
        exact Nat.add_le_add_left ih (w a)
  have hsub' : l₁.toFinset ⊆ l₂.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  rw [h1]
  exact le_trans (Finset.sum_le_sum_of_subset hsub') (h2 l₂)

/-- Total leaf count of any cell `(l, r)` with `l + 2 ≤ r` is at most `3 * Φ(cell[l + 1, r - 1])`.
-/
theorem PyramidPartialValid.cellLeaves_level2_le_three_phi {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l + 2 ≤ r) (hrk : r < k) (hd : r - l ≤ maxD) :
    cellLeaves k cells l r ≤ 3 * cellPhi k cells (l + 1) (r - 1) := by
  rw [cellLeaves_eq, cellPhi_eq]
  set cur := cellAt k cells l r
  set mids := cellAt k cells (l + 1) (r - 1)
  have hW_le : ∀ W ∈ cur, W.numLeaves ≤ W.originPNode.children.length := fun W hW ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hidx, hstr⟩ :=
      hv.level2_node l r hlr hrk hd W hW
    exact strictMono_le_bound (fun i ↦ W.midChildIdx.getD i 0) W.numLeaves
      W.originPNode.children.length hstr fun i hi ↦ (hidx i hi).2.2.choose
  have hstep1 : (cur.map PyramidNode.numLeaves).sum ≤
      (cur.map fun W ↦ W.originPNode.children.length).sum := by
    have hgen : ∀ ls : List PyramidNode,
        (∀ W ∈ ls, W.numLeaves ≤ W.originPNode.children.length) →
        (ls.map PyramidNode.numLeaves).sum ≤
          (ls.map fun W ↦ W.originPNode.children.length).sum := by
      intro ls hl
      induction ls with
      | nil => simp
      | cons W rest ih =>
        have h1 := hl W List.mem_cons_self
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons]; omega
    exact hgen cur hW_le
  set keys : List (ℕ × PQTree ℕ) := cur.map fun W ↦ (W.originMidIdx, W.originPNode)
  set allKeys : List (ℕ × PQTree ℕ) :=
    (List.finRange mids.length).flatMap fun mIdx ↦
      (mids[mIdx.1]'mIdx.2).tree.pNodes3.map fun μ ↦ (mIdx.1, μ)
  have hkeys_nd : keys.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [Fin.mk.injEq]
    simp only [keys, List.length_map] at hi hj
    simp only [keys, List.getElem_map, Prod.mk.injEq] at heq
    exact hv.level2_uniq l r hlr hrk hd i j hi hj heq.1 heq.2
  have hkeys_sub : ∀ p ∈ keys, p ∈ allKeys := fun p hp ↦ by
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, hm, _, _, hμ, _⟩ := hv.level2_node l r hlr hrk hd W hW
    rw [List.mem_flatMap]
    refine ⟨⟨W.originMidIdx, hm⟩, List.mem_finRange _, List.mem_map.mpr ⟨W.originPNode, hμ, rfl⟩⟩
  have hcur_eq : (cur.map fun W ↦ W.originPNode.children.length).sum =
      (keys.map fun p ↦ p.2.children.length).sum := by
    simp [keys, List.map_map, Function.comp_def]
  have hstep2 : (keys.map fun p ↦ p.2.children.length).sum ≤
      (allKeys.map fun p ↦ p.2.children.length).sum :=
    sum_map_le_of_subset_nodup hkeys_nd hkeys_sub fun p ↦ p.2.children.length
  have hall_eq : (allKeys.map fun p ↦ p.2.children.length).sum =
      (mids.map fun M ↦ (M.tree.pNodes3.map fun μ ↦ μ.children.length).sum).sum := by
    simp only [allKeys, List.map_flatMap, sum_flatMap_eq, List.map_map, Function.comp_def]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
  have hdeg_le : ∀ M : PyramidNode,
      (M.tree.pNodes3.map fun μ ↦ μ.children.length).sum ≤ 3 * M.tree.phi := fun M ↦ by
    rw [← PQTree.sum_pNodes3_sub_two M.tree]
    have hgen : ∀ ls : List (PQTree ℕ), (∀ μ ∈ ls, μ.IsPNode3) →
        (ls.map fun μ ↦ μ.children.length).sum ≤
        3 * (ls.map fun μ ↦ μ.children.length - 2).sum := by
      intro ls hl
      induction ls with
      | nil => simp
      | cons μ rest ih =>
        obtain ⟨cs, rfl, h3⟩ := (PQTree.isPNode3_iff _).mp (hl μ List.mem_cons_self)
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, PQTree.children_pNode]
        omega
    exact hgen M.tree.pNodes3 fun μ hμ ↦ ((PQTree.mem_pNodes3_iff _ _).mp hμ).2
  have hstep3 : (mids.map fun M ↦ (M.tree.pNodes3.map fun μ ↦ μ.children.length).sum).sum ≤
      3 * (mids.map fun M ↦ M.tree.phi).sum := by
    have hgen : ∀ ls : List PyramidNode,
        (ls.map fun M ↦ (M.tree.pNodes3.map fun μ ↦ μ.children.length).sum).sum ≤
        3 * (ls.map fun M ↦ M.tree.phi).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons M rest ih =>
        have h1 := hdeg_le M
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hgen mids
  omega

/-- Every built cell `(l, r)` has total leaves at most `leafCap S k hk l r`. -/
theorem PyramidPartialValid.cellLeaves_le_leafCap {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l ≤ r) (hrk : r < k) (hd : r - l ≤ maxD) :
    cellLeaves k cells l r ≤ leafCap S k hk l r := by
  rw [leafCap_eq]
  by_cases h0 : l = r
  · subst h0
    simp only [↓reduceIte, sinkBound_eq, hrk, ↓reduceDIte]
    obtain ⟨N, hcell, hnl, _⟩ := hv.level0 l hrk
    simp [cellLeaves_eq, hcell, hnl]
  · by_cases h1 : r = l + 1
    · subst h1
      simp only [h0, ↓reduceIte]
      obtain ⟨N, hcell, hnl, _⟩ := hv.level1 l hrk (by omega)
      simp only [cellLeaves_eq, hcell, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hnl]
      exact srcBound_le_min hv.arcs_len hv.arcs_endpoints hrk
    · simp only [h0, h1, ↓reduceIte]
      have hge2 : l + 2 ≤ r := by omega
      have h3 := hv.cellLeaves_level2_le_three_phi hge2 hrk hd
      have hphi := hv.cellPhi_le_min (l := l + 1) (r := r - 1) (by omega) (by omega) (by omega)
      omega

/-- Every built cell `(l, r)` has length at most `cellLeaves k cells l r + 1` (and at most
`leafCap S k hk l r + 1`). -/
theorem PyramidPartialValid.cellLen_le_leafCap_add_one {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l ≤ r) (hrk : r < k) (hd : r - l ≤ maxD) :
    (cellAt k cells l r).length ≤ leafCap S k hk l r + 1 := by
  by_cases h0 : l = r
  · subst h0
    obtain ⟨N, hcell, _⟩ := hv.level0 l hrk
    rw [hcell]; simp
  · by_cases h1 : r = l + 1
    · subst h1
      obtain ⟨N, hcell, _⟩ := hv.level1 l hrk (by omega)
      rw [hcell]; simp
    · have hge2 : l + 2 ≤ r := by omega
      have hlen_le : (cellAt k cells l r).length ≤ cellLeaves k cells l r := by
        rw [cellLeaves_eq]
        have hgen : ∀ ls : List PyramidNode, (∀ W ∈ ls, 2 ≤ W.numLeaves) →
            ls.length ≤ (ls.map PyramidNode.numLeaves).sum := by
          intro ls hl
          induction ls with
          | nil => simp
          | cons W rest ih =>
            have hW := hl W List.mem_cons_self
            have hR := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        exact hgen _ fun W hW ↦ (hv.level2_node l r hge2 hrk hd W hW).1
      have hcap := hv.cellLeaves_le_leafCap hlr hrk hd
      omega

/-! ### State-Independent Cell Time Cap and `buildCellM` Time Bound -/

/-- Pure state-independent upper bound on `(buildCellM candsL candsR 0 mids []).time` for cell
`(l, r)` (`l + 2 ≤ r < k`). -/
def cellTimeCap (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes) (l r : ℕ) : ℕ :=
  let sM := leafCap S k hk (l + 1) (r - 1)
  let sL := leafCap S k hk l (r - 1)
  let sR := leafCap S k hk (l + 1) r
  let pM := min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1))
  8 * sM + 4 + 43 * pM + 5 * pM * sM + 15 * pM * (sL + sR) + 1216 * pM ^ 2

/-- Unfolding equation for `cellTimeCap`. -/
theorem cellTimeCap_eq (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes) (l r : ℕ) :
    cellTimeCap S k hk l r =
      let sM := leafCap S k hk (l + 1) (r - 1)
      let sL := leafCap S k hk l (r - 1)
      let sR := leafCap S k hk (l + 1) r
      let pM := min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1))
      8 * sM + 4 + 43 * pM + 5 * pM * sM + 15 * pM * (sL + sR) + 1216 * pM ^ 2 := by rfl

/-- Helper: sum of `(deg + 2)` over `T.pNodes3` is at most `5 * T.phi`. -/
private theorem sum_pNodes3_deg_add_two_le (T : PQTree ℕ) :
    (T.pNodes3.map fun μ ↦ μ.children.length + 2).sum ≤ 5 * T.phi := by
  rw [← PQTree.sum_pNodes3_sub_two T]
  have hgen : ∀ ls : List (PQTree ℕ), (∀ μ ∈ ls, μ.IsPNode3) →
      (ls.map fun μ ↦ μ.children.length + 2).sum ≤
      5 * (ls.map fun μ ↦ μ.children.length - 2).sum := by
    intro ls hl
    induction ls with
    | nil => simp
    | cons μ rest ih =>
      obtain ⟨cs, rfl, h3⟩ := (PQTree.isPNode3_iff _).mp (hl μ List.mem_cons_self)
      have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, PQTree.children_pNode]; omega
  exact hgen T.pNodes3 fun μ hμ ↦ ((PQTree.mem_pNodes3_iff _ _).mp hμ).2

/-- Helper: sum of squares is at most the square of the sum. -/
private theorem sum_sq_le_sq_sum (l : List ℕ) :
    (l.map fun x ↦ x ^ 2).sum ≤ l.sum ^ 2 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsq : (a + rest.sum) ^ 2 = a ^ 2 + 2 * a * rest.sum + rest.sum ^ 2 := by ring
    omega

/-- Helper: sum of `(deg + 1)^2` over `T.pNodes3` is at most `16 * T.phi ^ 2`. -/
private theorem sum_pNodes3_deg_add_one_sq_le (T : PQTree ℕ) :
    (T.pNodes3.map fun μ ↦ (μ.children.length + 1) ^ 2).sum ≤ 16 * T.phi ^ 2 := by
  have h1 : (T.pNodes3.map fun μ ↦ (μ.children.length + 1) ^ 2).sum ≤
      (T.pNodes3.map fun μ ↦ μ.children.length + 1).sum ^ 2 := by
    have := sum_sq_le_sq_sum (T.pNodes3.map fun μ ↦ μ.children.length + 1)
    simpa [List.map_map, Function.comp_def] using this
  have hlin : (T.pNodes3.map fun μ ↦ μ.children.length + 1).sum ≤ 4 * T.phi := by
    rw [← PQTree.sum_pNodes3_sub_two T]
    have hgen : ∀ ls : List (PQTree ℕ), (∀ μ ∈ ls, μ.IsPNode3) →
        (ls.map fun μ ↦ μ.children.length + 1).sum ≤
        4 * (ls.map fun μ ↦ μ.children.length - 2).sum := by
      intro ls hl
      induction ls with
      | nil => simp
      | cons μ rest ih =>
        obtain ⟨cs, rfl, h3⟩ := (PQTree.isPNode3_iff _).mp (hl μ List.mem_cons_self)
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, PQTree.children_pNode]; omega
    exact hgen T.pNodes3 fun μ hμ ↦ ((PQTree.mem_pNodes3_iff _ _).mp hμ).2
  have hsq : (T.pNodes3.map fun μ ↦ μ.children.length + 1).sum ^ 2 ≤ (4 * T.phi) ^ 2 :=
    Nat.pow_le_pow_left hlin 2
  have h16 : (4 * T.phi) ^ 2 = 16 * T.phi ^ 2 := by ring
  omega

/-- Time bound for `buildNodesForMidM`. -/
theorem buildNodesForMidM_time_le (midIdx : ℕ) (mid : PyramidNode)
    (candsL candsR acc : List PyramidNode) (hmid : NodeBasicValid mid)
    (hcandsL : ∀ U ∈ candsL, NodeBasicValid U ∧
      (U.rightParentIdx = midIdx →
        U.rightMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree mid.tree ∧
        ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < mid.numLeaves))
    (hcandsR : ∀ U ∈ candsR, NodeBasicValid U ∧
      (U.leftParentIdx = midIdx →
        U.leftMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree mid.tree ∧
        ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < mid.numLeaves)) :
    let sL := (candsL.map PyramidNode.numLeaves).sum
    let sR := (candsR.map PyramidNode.numLeaves).sum
    (buildNodesForMidM midIdx mid candsL candsR acc).time ≤
      4 * mid.numLeaves + 3 +
      mid.tree.phi * (5 * mid.numLeaves + 33 + 10 * (sL + sR) +
        5 * (candsL.length + candsR.length)) +
      1216 * mid.tree.phi ^ 2 := by
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (x : α), (pure x : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  dsimp only
  rw [buildNodesForMidM_eq, hbind_t]
  obtain ⟨hp3_ret, hp3_t⟩ := PQTree.pNodes3M_spec mid.tree
  rw [hp3_ret]
  obtain ⟨hmid_can, _, hmid_perm⟩ := (nodeBasicValid_iff mid).mp hmid
  have hmid_nc : mid.tree.nodeCount ≤ 2 * mid.numLeaves + 1 := by
    have h := hmid_can.nodeCount_le
    rw [hmid_perm.length_eq, List.length_range] at h; exact h
  set sL := (candsL.map PyramidNode.numLeaves).sum
  set sR := (candsR.map PyramidNode.numLeaves).sum
  set bnd : PQTree ℕ → ℕ := fun μ ↦
    5 * mid.numLeaves + 32 + (candsL.length + candsR.length) * (μ.children.length + 2) +
      10 * (sL + sR) + 76 * (μ.children.length + 1) ^ 2
  have hfold := (foldOptMTime_spec
    (fun μ cur ↦ do
      let r ← buildPNodeChildM midIdx mid μ candsL candsR
      match r with
      | Option.none => pure Option.none
      | some Option.none => pure (some cur)
      | some (some node) => pure (some (node :: cur)))
    (fun _ _ ↦ True) bnd mid.tree.pNodes3 acc trivial fun pre μ suf cur heq _ ↦ by
      refine ⟨fun _ _ ↦ trivial, ?_⟩
      have hμ : μ ∈ mid.tree.pNodes3 := by rw [← heq]; simp
      have ht := buildPNodeChildM_time_le midIdx mid μ candsL candsR hmid hμ hcandsL hcandsR
      rw [hbind_t]
      cases (buildPNodeChildM midIdx mid μ candsL candsR).ret with
      | none => simp only [hpure_t, add_zero]; dsimp only [bnd]; omega
      | some o => cases o <;> (simp only [hpure_t, add_zero]; dsimp only [bnd]; omega)).2
  have hsum_bnd : mid.tree.pNodes3.length + (mid.tree.pNodes3.map bnd).sum ≤
      mid.tree.pNodes3.length * (5 * mid.numLeaves + 33 + 10 * (sL + sR)) +
      (candsL.length + candsR.length) *
        (mid.tree.pNodes3.map fun μ ↦ μ.children.length + 2).sum +
      76 * (mid.tree.pNodes3.map fun μ ↦ (μ.children.length + 1) ^ 2).sum := by
    have hgen : ∀ ls : List (PQTree ℕ),
        ls.length + (ls.map bnd).sum =
        ls.length * (5 * mid.numLeaves + 33 + 10 * (sL + sR)) +
        (candsL.length + candsR.length) * (ls.map fun μ ↦ μ.children.length + 2).sum +
        76 * (ls.map fun μ ↦ (μ.children.length + 1) ^ 2).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons μ rest ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, bnd]
        linarith
    exact le_of_eq (hgen mid.tree.pNodes3)
  have hlen := PQTree.pNodes3_length_le_phi mid.tree
  have hdeg2 := sum_pNodes3_deg_add_two_le mid.tree
  have hsq := sum_pNodes3_deg_add_one_sq_le mid.tree
  have hmul1 : mid.tree.pNodes3.length * (5 * mid.numLeaves + 33 + 10 * (sL + sR)) ≤
      mid.tree.phi * (5 * mid.numLeaves + 33 + 10 * (sL + sR)) :=
    Nat.mul_le_mul_right _ hlen
  have hmul2 : (candsL.length + candsR.length) *
      (mid.tree.pNodes3.map fun μ ↦ μ.children.length + 2).sum ≤
      mid.tree.phi * (5 * (candsL.length + candsR.length)) := by
    have := Nat.mul_le_mul_left (candsL.length + candsR.length) hdeg2
    linarith
  have hgoal_expand : mid.tree.phi *
      (5 * mid.numLeaves + 33 + 10 * (sL + sR) + 5 * (candsL.length + candsR.length)) =
      mid.tree.phi * (5 * mid.numLeaves + 33 + 10 * (sL + sR)) +
      mid.tree.phi * (5 * (candsL.length + candsR.length)) := by ring
  rw [hgoal_expand]
  refine le_trans (Nat.add_le_add hp3_t hfold) ?_
  clear hmid hcandsL hcandsR hmid_can hmid_perm hlen hdeg2 hp3_ret hfold
  omega

/-- State-independent time bound for `buildCellM` at cell `(l, r)` (`l + 2 ≤ r < k`) on any
partial valid pyramid through diagonal `r - l - 1`. -/
theorem PyramidPartialValid.buildCellM_time_le_cap {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l + 2 ≤ r) (hrk : r < k) (hd : r - l - 1 ≤ maxD) :
    (buildCellM (cellAt k cells l (r - 1)) (cellAt k cells (l + 1) r) 0
      (cellAt k cells (l + 1) (r - 1)) []).time ≤ cellTimeCap S k hk l r := by
  set mids := cellAt k cells (l + 1) (r - 1)
  set candsL := cellAt k cells l (r - 1)
  set candsR := cellAt k cells (l + 1) r
  set sL := (candsL.map PyramidNode.numLeaves).sum
  set sR := (candsR.map PyramidNode.numLeaves).sum
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (x : α), (pure x : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  have htick_t : stepTick.time = 1 := rfl
  have hcandsL_ok : ∀ (midIdx : ℕ) (hm : midIdx < mids.length),
      ∀ U ∈ candsL, NodeBasicValid U ∧
        (U.rightParentIdx = midIdx →
          U.rightMap.size = U.numLeaves ∧
          NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree (mids[midIdx]'hm).tree ∧
          ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < (mids[midIdx]'hm).numLeaves) := by
    intro midIdx hm U hU
    refine ⟨hv.basic l (r - 1) (by omega) (by omega) (by omega) U hU, fun hp ↦ ?_⟩
    obtain ⟨_, hrp, _, hszR, _, harcR, _, hltR⟩ :=
      hv.parent_arcs (by omega : l < r - 1) (by omega) (by omega) hU
    have hM_eq : (cellAt k cells (l + 1) (r - 1))[U.rightParentIdx]'hrp = mids[midIdx]'hm := by
      simp only [hp]; rfl
    exact ⟨hszR, hM_eq ▸ harcR, hM_eq ▸ hltR⟩
  have hcandsR_ok : ∀ (midIdx : ℕ) (hm : midIdx < mids.length),
      ∀ U ∈ candsR, NodeBasicValid U ∧
        (U.leftParentIdx = midIdx →
          U.leftMap.size = U.numLeaves ∧
          NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree (mids[midIdx]'hm).tree ∧
          ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < (mids[midIdx]'hm).numLeaves) := by
    intro midIdx hm U hU
    refine ⟨hv.basic (l + 1) r (by omega) hrk (by omega) U hU, fun hp ↦ ?_⟩
    obtain ⟨hlp, _, hszL, _, harcL, _, hltL, _⟩ :=
      hv.parent_arcs (by omega : l + 1 < r) hrk (by omega) hU
    have hM_eq : (cellAt k cells (l + 1) (r - 1))[U.leftParentIdx]'hlp = mids[midIdx]'hm := by
      simp only [hp]; rfl
    exact ⟨hszL, hM_eq ▸ harcL, hM_eq ▸ hltL⟩
  have hrec : ∀ (midIdx : ℕ) (suf acc : List PyramidNode)
      (_hlen : midIdx + suf.length = mids.length),
      (∀ i (hi : i < suf.length), suf[i]'hi = mids[midIdx + i]'(by omega)) →
      (buildCellM candsL candsR midIdx suf acc).time ≤
        4 * (suf.map PyramidNode.numLeaves).sum + 4 * suf.length +
        (suf.map fun M ↦ M.tree.phi).sum *
          (5 * (suf.map PyramidNode.numLeaves).sum + 33 + 10 * (sL + sR) +
            5 * (candsL.length + candsR.length)) +
        1216 * (suf.map fun M ↦ M.tree.phi).sum ^ 2 := by
    intro midIdx suf
    induction suf generalizing midIdx with
    | nil =>
      intro acc _ _
      rw [buildCellM_nil, hpure_t]; exact Nat.zero_le _
    | cons mid rest ih =>
      intro acc hlen hget
      rw [buildCellM_cons, hbind_t, htick_t, hbind_t]
      have hm0 : midIdx < mids.length := by simp only [List.length_cons] at hlen; omega
      have hmid_eq : mid = mids[midIdx]'hm0 := by
        have h0 := hget 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        exact h0
      have hmid_v : NodeBasicValid mid := hv.basic (l + 1) (r - 1) (by omega) (by omega) (by omega)
        mid (hmid_eq ▸ List.getElem_mem hm0)
      have h1 := buildNodesForMidM_time_le midIdx mid candsL candsR acc hmid_v
        (hmid_eq ▸ hcandsL_ok midIdx hm0) (hmid_eq ▸ hcandsR_ok midIdx hm0)
      dsimp only at h1
      have h2_bound : ∀ acc₁, (buildCellM candsL candsR (midIdx + 1) rest acc₁).time ≤
          4 * (rest.map PyramidNode.numLeaves).sum + 4 * rest.length +
          (rest.map fun M ↦ M.tree.phi).sum *
            (5 * (rest.map PyramidNode.numLeaves).sum + 33 + 10 * (sL + sR) +
              5 * (candsL.length + candsR.length)) +
          1216 * (rest.map fun M ↦ M.tree.phi).sum ^ 2 := fun acc₁ ↦
        ih (midIdx + 1) acc₁ (by simp only [List.length_cons] at hlen; omega) fun i hi ↦ by
          have h := hget (i + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at h
          rw [h]; congr 1; omega
      have htail_t : (match (buildNodesForMidM midIdx mid candsL candsR acc).ret with
          | Option.none => pure Option.none
          | some acc₁ => buildCellM candsL candsR (midIdx + 1) rest acc₁).time ≤
          4 * (rest.map PyramidNode.numLeaves).sum + 4 * rest.length +
          (rest.map fun M ↦ M.tree.phi).sum *
            (5 * (rest.map PyramidNode.numLeaves).sum + 33 + 10 * (sL + sR) +
              5 * (candsL.length + candsR.length)) +
          1216 * (rest.map fun M ↦ M.tree.phi).sum ^ 2 := by
        cases (buildNodesForMidM midIdx mid candsL candsR acc).ret with
        | none => rw [hpure_t]; exact Nat.zero_le _
        | some acc₁ => exact h2_bound acc₁
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hcombine : ∀ (p₁ p₂ n₁ n₂ C : ℕ),
          p₁ * (5 * n₁ + C) + 1216 * p₁ ^ 2 + (p₂ * (5 * n₂ + C) + 1216 * p₂ ^ 2) ≤
          (p₁ + p₂) * (5 * (n₁ + n₂) + C) + 1216 * (p₁ + p₂) ^ 2 := fun p₁ p₂ n₁ n₂ C ↦ by
        nlinarith
      have hc := hcombine mid.tree.phi (rest.map fun M ↦ M.tree.phi).sum
        mid.numLeaves (rest.map PyramidNode.numLeaves).sum
        (33 + 10 * (sL + sR) + 5 * (candsL.length + candsR.length))
      have h1' : (buildNodesForMidM midIdx mid candsL candsR acc).time ≤
          4 * mid.numLeaves + 3 +
          mid.tree.phi * (5 * mid.numLeaves + (33 + 10 * (sL + sR) +
            5 * (candsL.length + candsR.length))) +
          1216 * mid.tree.phi ^ 2 := by
        simpa only [sL, sR, add_assoc] using h1
      have hadd_assoc : ∀ (x a b c : ℕ), x + a + b + c = x + (a + b + c) := fun _ _ _ _ ↦ by omega
      rw [hadd_assoc (5 * (rest.map PyramidNode.numLeaves).sum)] at htail_t
      rw [hadd_assoc (5 * (mid.numLeaves + (rest.map PyramidNode.numLeaves).sum))]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add h1' htail_t) 1) ?_
      clear h1 h1' htail_t h2_bound hcandsL_ok hcandsR_ok hmid_v hget ih hadd_assoc
      omega
  have hcell := hrec 0 mids [] (by simp) fun i hi ↦ by simp
  have hsM_le : (mids.map PyramidNode.numLeaves).sum ≤ leafCap S k hk (l + 1) (r - 1) := by
    rw [← cellLeaves_eq]
    exact hv.cellLeaves_le_leafCap (l := l + 1) (r := r - 1) (by omega) (by omega) (by omega)
  have hsL_le : sL ≤ leafCap S k hk l (r - 1) := by
    change cellLeaves k cells l (r - 1) ≤ _
    exact hv.cellLeaves_le_leafCap (l := l) (r := r - 1) (by omega) (by omega) (by omega)
  have hsR_le : sR ≤ leafCap S k hk (l + 1) r := by
    change cellLeaves k cells (l + 1) r ≤ _
    exact hv.cellLeaves_le_leafCap (l := l + 1) (r := r) (by omega) hrk (by omega)
  have hlM_le : mids.length ≤ leafCap S k hk (l + 1) (r - 1) + 1 :=
    hv.cellLen_le_leafCap_add_one (l := l + 1) (r := r - 1) (by omega) (by omega) (by omega)
  have hlL_le : candsL.length ≤ leafCap S k hk l (r - 1) + 1 :=
    hv.cellLen_le_leafCap_add_one (l := l) (r := r - 1) (by omega) (by omega) (by omega)
  have hlR_le : candsR.length ≤ leafCap S k hk (l + 1) r + 1 :=
    hv.cellLen_le_leafCap_add_one (l := l + 1) (r := r) (by omega) hrk (by omega)
  have hpM_le : (mids.map fun M ↦ M.tree.phi).sum ≤
      min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1)) := by
    rw [← cellPhi_eq]
    exact hv.cellPhi_le_min (l := l + 1) (r := r - 1) (by omega) (by omega) (by omega)
  rw [cellTimeCap_eq]
  dsimp only
  have hmul_pM : (mids.map fun M ↦ M.tree.phi).sum *
      (5 * (mids.map PyramidNode.numLeaves).sum + 33 + 10 * (sL + sR) +
        5 * (candsL.length + candsR.length)) ≤
      min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1)) *
        (5 * leafCap S k hk (l + 1) (r - 1) + 43 +
          15 * (leafCap S k hk l (r - 1) + leafCap S k hk (l + 1) r)) :=
    Nat.mul_le_mul hpM_le (by omega)
  have hsq_pM : (mids.map fun M ↦ M.tree.phi).sum ^ 2 ≤
      min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1)) ^ 2 :=
    Nat.pow_le_pow_left hpM_le 2
  have hexpand : min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1)) *
      (5 * leafCap S k hk (l + 1) (r - 1) + 43 +
        15 * (leafCap S k hk l (r - 1) + leafCap S k hk (l + 1) r)) =
      43 * min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1)) +
      5 * min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1)) *
        leafCap S k hk (l + 1) (r - 1) +
      15 * min (sinkBound S k hk (l + 1)) (sinkBound S k hk (r - 1)) *
        (leafCap S k hk l (r - 1) + leafCap S k hk (l + 1) r) := by ring
  clear hrec hcandsL_ok hcandsR_ok hv
  linarith

/-! ### Quadratic Double-Sum Bound for `cellTimeCap` -/

/-- Helper: `min a b ≤ a * b` for natural numbers. -/
private theorem min_le_mul (a b : ℕ) : min a b ≤ a * b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · calc min a b ≤ a := min_le_left a b
        _ = a * 1 := (Nat.mul_one a).symm
        _ ≤ a * b := Nat.mul_le_mul_left a (by omega)

/-- Helper: `(min a b) ^ 2 ≤ a * b` for natural numbers. -/
private theorem min_sq_le_mul (a b : ℕ) : min a b ^ 2 ≤ a * b := by
  rw [sq]
  exact Nat.mul_le_mul (min_le_left a b) (min_le_right a b)

/-- Pointwise bound on `cellTimeCap S k hk l (l + d + 2)` in terms of products of `sinkBound`. -/
private theorem cellTimeCap_pointwise (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes)
    (d l : ℕ) :
    let m := sinkBound S k hk
    let a := l + 1
    let b := l + d + 1
    cellTimeCap S k hk l (l + d + 2) ≤
      4 + 1370 * (m a * m b) +
      (if 2 ≤ d then 24 * (m (a + 1) * m (b - 1)) + 15 * (m a * m (b - 1)) else 0) +
      (if d = 0 then 15 * (m l * m a) + 15 * (m a * m (a + 1)) else 0) := by
  dsimp only
  rw [cellTimeCap_eq]
  set m := sinkBound S k hk
  set a := l + 1
  set b := l + d + 1
  have hrsub : l + d + 2 - 1 = b := by omega
  rw [hrsub]
  dsimp only
  have hp1 : min (m a) (m b) ≤ m a * m b := min_le_mul (m a) (m b)
  have hp2 : min (m a) (m b) ^ 2 ≤ m a * m b := min_sq_le_mul (m a) (m b)
  cases d with
  | zero =>
    simp only [Nat.add_zero, show ¬ (2 ≤ 0) by omega, ↓reduceIte]
    have hab : b = a := by omega
    have hsM : leafCap S k hk a b = m a := by rw [hab, leafCap_eq]; simp [m]
    have hsL : leafCap S k hk l b = min (m l) (m a) := by
      rw [hab, leafCap_eq]; simp [a, m]
    have hsR : leafCap S k hk a (l + 2) = min (m a) (m (a + 1)) := by
      rw [leafCap_eq]; simp [show l + 2 = a + 1 by omega, m]
    rw [hsM, hsL, hsR, hab]
    have hmin_self : min (m a) (m a) = m a := min_self _
    have hma_sq : m a ≤ m a * m a := by simpa using min_le_mul (m a) (m a)
    have hL_le : m a * min (m l) (m a) ≤ m l * m a := by
      have := Nat.mul_le_mul_left (m a) (min_le_left (m l) (m a)); linarith
    have hR_le : m a * min (m a) (m (a + 1)) ≤ m a * m (a + 1) :=
      Nat.mul_le_mul_left (m a) (min_le_right (m a) (m (a + 1)))
    rw [hmin_self] at hp1 hp2 ⊢
    nlinarith
  | succ d' =>
    cases d' with
    | zero =>
      simp only [show ¬ (2 ≤ 1) by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, add_zero]
      have hba : b = a + 1 := by omega
      have hsM : leafCap S k hk a b = min (m a) (m b) := by
        rw [leafCap_eq]; simp [hba, m]
      have hsL : leafCap S k hk l b = 3 * min (m a) (m a) := by
        rw [leafCap_eq]
        simp [show l ≠ b by omega, show b ≠ l + 1 by omega, show b - 1 = a by omega, a, m]
      have hsR : leafCap S k hk a (l + 1 + 2) = 3 * min (m (a + 1)) (m b) := by
        rw [leafCap_eq]
        simp [show a ≠ l + 1 + 2 by omega, show l + 1 + 2 ≠ a + 1 by omega,
          show l + 1 + 2 - 1 = b by omega, m]
      rw [hsM, hsL, hsR]
      have hL_le : min (m a) (m b) * (3 * min (m a) (m a)) ≤ 3 * (m a * m b) := by
        have h1 := min_le_right (m a) (m b)
        have h2 : min (m a) (m a) = m a := min_self _
        rw [h2]; nlinarith
      have hR_le : min (m a) (m b) * (3 * min (m (a + 1)) (m b)) ≤ 3 * (m a * m b) := by
        have h1 := min_le_left (m a) (m b)
        have h2 := min_le_right (m (a + 1)) (m b)
        nlinarith
      nlinarith
    | succ d'' =>
      simp only [show 2 ≤ d'' + 2 by omega, show d'' + 2 ≠ 0 by omega, ↓reduceIte, add_zero]
      have hsM : leafCap S k hk a b = 3 * min (m (a + 1)) (m (b - 1)) := by
        rw [leafCap_eq]
        simp [show a ≠ b by omega, show b ≠ a + 1 by omega, m]
      have hsL : leafCap S k hk l b = 3 * min (m a) (m (b - 1)) := by
        rw [leafCap_eq]
        simp [show l ≠ b by omega, show b ≠ l + 1 by omega, a, m]
      have hsR : leafCap S k hk a (l + (d'' + 2) + 2) = 3 * min (m (a + 1)) (m b) := by
        rw [leafCap_eq]
        simp [show a ≠ l + (d'' + 2) + 2 by omega, show l + (d'' + 2) + 2 ≠ a + 1 by omega,
          show l + (d'' + 2) + 2 - 1 = b by omega, m]
      rw [hsM, hsL, hsR]
      have hm1 : min (m (a + 1)) (m (b - 1)) ≤ m (a + 1) * m (b - 1) := min_le_mul _ _
      have hm2 : min (m a) (m b) * min (m (a + 1)) (m (b - 1)) ≤ m a * m (b - 1) :=
        Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
      have hL_le : min (m a) (m b) * (3 * min (m a) (m (b - 1))) ≤ 3 * (m a * m b) := by
        have h1 := min_le_right (m a) (m b)
        have h2 := min_le_left (m a) (m (b - 1))
        nlinarith
      have hR_le : min (m a) (m b) * (3 * min (m (a + 1)) (m b)) ≤ 3 * (m a * m b) := by
        have h1 := min_le_left (m a) (m b)
        have h2 := min_le_right (m (a + 1)) (m b)
        nlinarith
      nlinarith

/-- Generic filtered double-sum bound: an injective map from filtered diagonal pairs `(d, l)` into
`[0, k) × [0, k)` yields a sum at most `(∑_{i < k} f i) ^ 2`. -/
private theorem sum_diag_filtered_pair_le (k : ℕ) (f : ℕ → ℕ)
    (P : ℕ → Bool) (α β : ℕ → ℕ → ℕ)
    (hα : ∀ d l, d < k - 2 → l < k - (d + 2) → P d = true → α d l < k)
    (hβ : ∀ d l, d < k - 2 → l < k - (d + 2) → P d = true → β d l < k)
    (hinj : ∀ d₁ l₁ d₂ l₂, d₁ < k - 2 → l₁ < k - (d₁ + 2) → P d₁ = true →
      d₂ < k - 2 → l₂ < k - (d₂ + 2) → P d₂ = true →
      α d₁ l₁ = α d₂ l₂ → β d₁ l₁ = β d₂ l₂ → d₁ = d₂ ∧ l₁ = l₂) :
    ((List.range (k - 2)).map fun d ↦
      ((List.range (k - (d + 2))).map fun l ↦
        if P d then f (α d l) * f (β d l) else 0).sum).sum ≤
      ((List.range k).map f).sum ^ 2 := by
  set pairs : List (ℕ × ℕ) :=
    ((List.range (k - 2)).filter P).flatMap fun d ↦
      (List.range (k - (d + 2))).map fun l ↦ (α d l, β d l)
  set allPairs : List (ℕ × ℕ) :=
    (List.range k).flatMap fun a ↦ (List.range k).map fun b ↦ (a, b)
  have hlhs : ((List.range (k - 2)).map fun d ↦
      ((List.range (k - (d + 2))).map fun l ↦
        if P d then f (α d l) * f (β d l) else 0).sum).sum =
      (pairs.map fun p ↦ f p.1 * f p.2).sum := by
    simp only [pairs, List.map_flatMap, sum_flatMap_eq, List.map_map, Function.comp_def]
    have hgen : ∀ ds : List ℕ,
        (ds.map fun d ↦
          ((List.range (k - (d + 2))).map fun l ↦
            if P d then f (α d l) * f (β d l) else 0).sum).sum =
        ((ds.filter P).map fun d ↦
          ((List.range (k - (d + 2))).map fun l ↦ f (α d l) * f (β d l)).sum).sum := by
      intro ds
      induction ds with
      | nil => simp
      | cons d rest ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
        cases hPd : P d
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : ((List.range (k - (d + 2))).map fun _ ↦ (0 : ℕ)).sum = 0 := by simp
          rw [h0, zero_add]
        · simp
    exact hgen (List.range (k - 2))
  have hrhs : (allPairs.map fun p ↦ f p.1 * f p.2).sum = ((List.range k).map f).sum ^ 2 := by
    simp only [allPairs, List.map_flatMap, sum_flatMap_eq, List.map_map, Function.comp_def, sq]
    have hmul_sum : ∀ (c : ℕ) (ls : List ℕ),
        (ls.map fun b ↦ c * f b).sum = c * (ls.map f).sum := by
      intro c ls
      induction ls with
      | nil => simp
      | cons b rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum_mul : ∀ (ls : List ℕ) (S : ℕ),
        (ls.map fun a ↦ f a * S).sum = (ls.map f).sum * S := by
      intro ls S
      induction ls with
      | nil => simp
      | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have h1 : ((List.range k).map fun a ↦
        ((List.range k).map fun b ↦ f a * f b).sum).sum =
        ((List.range k).map fun a ↦ f a * ((List.range k).map f).sum).sum := by
      congr 1; exact List.map_congr_left fun a _ ↦ hmul_sum (f a) (List.range k)
    rw [h1, hsum_mul]
  have hnd_pairs : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun d hd ↦ ?_, ?_⟩
    · obtain ⟨hd_r, hd_P⟩ := List.mem_filter.mp hd
      have hd_lt : d < k - 2 := List.mem_range.mp hd_r
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro l₁ hl₁ l₂ hl₂ heq
      simp only [Prod.mk.injEq] at heq
      exact (hinj d l₁ d l₂ hd_lt (List.mem_range.mp hl₁) hd_P hd_lt (List.mem_range.mp hl₂)
        hd_P heq.1 heq.2).2
    · refine ((List.nodup_range.filter P).pairwise_of_forall_ne fun d₁ hd₁ d₂ hd₂ hne ↦ ?_)
      obtain ⟨hd1_r, hd1_P⟩ := List.mem_filter.mp hd₁
      obtain ⟨hd2_r, hd2_P⟩ := List.mem_filter.mp hd₂
      intro p hp1 hp2
      obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨l₂, hl₂, heq⟩ := List.mem_map.mp hp2
      simp only [Prod.mk.injEq] at heq
      exact hne (hinj d₁ l₁ d₂ l₂ (List.mem_range.mp hd1_r) (List.mem_range.mp hl₁) hd1_P
        (List.mem_range.mp hd2_r) (List.mem_range.mp hl₂) hd2_P heq.1.symm heq.2.symm).1
  have hsub_pairs : ∀ p ∈ pairs, p ∈ allPairs := fun p hp ↦ by
    obtain ⟨d, hd, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨hd_r, hd_P⟩ := List.mem_filter.mp hd
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp'
    rw [List.mem_flatMap]
    refine ⟨α d l, List.mem_range.mpr (hα d l (List.mem_range.mp hd_r) (List.mem_range.mp hl) hd_P),
      List.mem_map.mpr ⟨β d l,
        List.mem_range.mpr (hβ d l (List.mem_range.mp hd_r) (List.mem_range.mp hl) hd_P), rfl⟩⟩
  rw [hlhs, ← hrhs]
  exact sum_map_le_of_subset_nodup hnd_pairs hsub_pairs fun p ↦ f p.1 * f p.2

/-- Total quadratic work bound for all `d ≥ 2` pyramid diagonals:
`∑_{d=2}^{k-1} (1 + ∑_{l=0}^{k-d-1} (1 + cellTimeCap S k hk l (l + d))) ≤ 6 * k^2 + 1440 * M^2`.
-/
theorem sum_cellTimeCap_le (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes) :
    ((List.range (k - 2)).map fun d ↦
      1 + ((List.range (k - (d + 2))).map fun l ↦ 1 + cellTimeCap S k hk l (l + d + 2)).sum).sum ≤
      6 * k ^ 2 + 1440 * ((List.range k).map (sinkBound S k hk)).sum ^ 2 := by
  set m := sinkBound S k hk
  set M := ((List.range k).map m).sum
  have h1 := sum_diag_filtered_pair_le k m (fun _ ↦ true) (fun _ l ↦ l + 1) (fun d l ↦ l + d + 1)
    (fun d l hd hl _ ↦ by omega) (fun d l hd hl _ ↦ by omega)
    (fun d₁ l₁ d₂ l₂ _ _ _ _ _ _ h1 h2 ↦ by omega)
  have h2 := sum_diag_filtered_pair_le k m (fun d ↦ decide (2 ≤ d))
    (fun _ l ↦ l + 2) (fun d l ↦ l + d)
    (fun d l hd hl hP ↦ by simp only [decide_eq_true_eq] at hP; omega)
    (fun d l hd hl hP ↦ by simp only [decide_eq_true_eq] at hP; omega)
    (fun d₁ l₁ d₂ l₂ _ _ _ _ _ _ h1 h2 ↦ by omega)
  have h3 := sum_diag_filtered_pair_le k m (fun d ↦ decide (2 ≤ d))
    (fun _ l ↦ l + 1) (fun d l ↦ l + d)
    (fun d l hd hl hP ↦ by simp only [decide_eq_true_eq] at hP; omega)
    (fun d l hd hl hP ↦ by simp only [decide_eq_true_eq] at hP; omega)
    (fun d₁ l₁ d₂ l₂ _ _ _ _ _ _ h1 h2 ↦ by omega)
  have h4 := sum_diag_filtered_pair_le k m (fun d ↦ decide (d = 0))
    (fun _ l ↦ l) (fun _ l ↦ l + 1)
    (fun d l hd hl hP ↦ by simp only [decide_eq_true_eq] at hP; omega)
    (fun d l hd hl hP ↦ by simp only [decide_eq_true_eq] at hP; omega)
    (fun d₁ l₁ d₂ l₂ _ _ hP1 _ _ hP2 h1 _ ↦ by
      simp only [decide_eq_true_eq] at hP1 hP2; omega)
  have h5 := sum_diag_filtered_pair_le k m (fun d ↦ decide (d = 0))
    (fun _ l ↦ l + 1) (fun _ l ↦ l + 2)
    (fun d l hd hl hP ↦ by simp only [decide_eq_true_eq] at hP; omega)
    (fun d l hd hl hP ↦ by simp only [decide_eq_true_eq] at hP; omega)
    (fun d₁ l₁ d₂ l₂ _ _ hP1 _ _ hP2 h1 _ ↦ by
      simp only [decide_eq_true_eq] at hP1 hP2; omega)
  have hconst : ((List.range (k - 2)).map fun d ↦
      1 + ((List.range (k - (d + 2))).map fun _ ↦ (5 : ℕ)).sum).sum ≤ 6 * k ^ 2 := by
    have hstep : ∀ d ∈ List.range (k - 2),
        1 + ((List.range (k - (d + 2))).map fun _ ↦ (5 : ℕ)).sum ≤ 6 * k := fun d hd ↦ by
      have hd_lt : d < k - 2 := List.mem_range.mp hd
      have hs : ((List.range (k - (d + 2))).map fun _ ↦ (5 : ℕ)).sum = 5 * (k - (d + 2)) := by
        simp [List.sum_replicate, Nat.mul_comm]
      rw [hs]; omega
    have hgen : ∀ ls : List ℕ, (∀ d ∈ ls,
        1 + ((List.range (k - (d + 2))).map fun _ ↦ (5 : ℕ)).sum ≤ 6 * k) →
        (ls.map fun d ↦ 1 + ((List.range (k - (d + 2))).map fun _ ↦ (5 : ℕ)).sum).sum ≤
        ls.length * (6 * k) := by
      intro ls hl
      induction ls with
      | nil => simp
      | cons d rest ih =>
        have hd1 := hl d List.mem_cons_self
        have hr1 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith
    have hle := hgen (List.range (k - 2)) hstep
    rw [List.length_range] at hle
    have hk2 : (k - 2) * (6 * k) ≤ 6 * k ^ 2 := by
      have : k - 2 ≤ k := Nat.sub_le k 2
      have hsq : 6 * k ^ 2 = k * (6 * k) := by ring
      rw [hsq]; exact Nat.mul_le_mul_right _ this
    omega
  have hsplit : ∀ (ds : List ℕ),
      (ds.map fun d ↦
        1 + ((List.range (k - (d + 2))).map fun l ↦ 1 + cellTimeCap S k hk l (l + d + 2)).sum).sum ≤
      (ds.map fun d ↦ 1 + ((List.range (k - (d + 2))).map fun _ ↦ (5 : ℕ)).sum).sum +
      1370 * (ds.map fun d ↦ ((List.range (k - (d + 2))).map fun l ↦
        if true then m (l + 1) * m (l + d + 1) else 0).sum).sum +
      24 * (ds.map fun d ↦ ((List.range (k - (d + 2))).map fun l ↦
        if decide (2 ≤ d) then m (l + 2) * m (l + d) else 0).sum).sum +
      15 * (ds.map fun d ↦ ((List.range (k - (d + 2))).map fun l ↦
        if decide (2 ≤ d) then m (l + 1) * m (l + d) else 0).sum).sum +
      15 * (ds.map fun d ↦ ((List.range (k - (d + 2))).map fun l ↦
        if decide (d = 0) then m l * m (l + 1) else 0).sum).sum +
      15 * (ds.map fun d ↦ ((List.range (k - (d + 2))).map fun l ↦
        if decide (d = 0) then m (l + 1) * m (l + 2) else 0).sum).sum := by
    intro ds
    induction ds with
    | nil => simp
    | cons d rest ih =>
      have hinner : ∀ ls : List ℕ,
          (ls.map fun l ↦ 1 + cellTimeCap S k hk l (l + d + 2)).sum ≤
          (ls.map fun _ ↦ (5 : ℕ)).sum +
          1370 * (ls.map fun l ↦ if true then m (l + 1) * m (l + d + 1) else 0).sum +
          24 * (ls.map fun l ↦ if decide (2 ≤ d) then m (l + 2) * m (l + d) else 0).sum +
          15 * (ls.map fun l ↦ if decide (2 ≤ d) then m (l + 1) * m (l + d) else 0).sum +
          15 * (ls.map fun l ↦ if decide (d = 0) then m l * m (l + 1) else 0).sum +
          15 * (ls.map fun l ↦ if decide (d = 0) then m (l + 1) * m (l + 2) else 0).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons l ls' ihl =>
          have hpt := cellTimeCap_pointwise S k hk d l
          dsimp only at hpt
          have ha1 : l + 1 + 1 = l + 2 := by omega
          have hb1 : l + d + 1 - 1 = l + d := by omega
          rw [ha1, hb1] at hpt
          have hpt' : 1 + cellTimeCap S k hk l (l + d + 2) ≤
              5 + 1370 * (if true then m (l + 1) * m (l + d + 1) else 0) +
              24 * (if decide (2 ≤ d) then m (l + 2) * m (l + d) else 0) +
              15 * (if decide (2 ≤ d) then m (l + 1) * m (l + d) else 0) +
              15 * (if decide (d = 0) then m l * m (l + 1) else 0) +
              15 * (if decide (d = 0) then m (l + 1) * m (l + 2) else 0) := by
            change cellTimeCap S k hk l (l + d + 2) ≤
              4 + 1370 * (m (l + 1) * m (l + d + 1)) +
              (if 2 ≤ d then 24 * (m (l + 2) * m (l + d)) +
                15 * (m (l + 1) * m (l + d)) else 0) +
              (if d = 0 then 15 * (m l * m (l + 1)) + 15 * (m (l + 1) * m (l + 2)) else 0) at hpt
            simp only [↓reduceIte, decide_eq_true_eq]
            split_ifs at hpt ⊢ <;> omega
          simp only [List.map_cons, List.sum_cons]
          linarith
      have hi := hinner (List.range (k - (d + 2)))
      simp only [List.map_cons, List.sum_cons]
      linarith
  have hsp := hsplit (List.range (k - 2))
  simp only [↓reduceIte] at h1 hsp
  have hM0 : 0 ≤ M ^ 2 := Nat.zero_le _
  dsimp only [M] at h1 h2 h3 h4 h5 hM0 ⊢
  linarith

end Papers.arxiv_2502_16621
