module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_11656.Defs

import PaperLib.Combinatorics.SimpleGraph.TreeHelly
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Unrestricted Leaf-to-Leaf Path Lengths in Trees

This module formalizes Section 2.1 of Di Braccio, Katsamaktsis, Ma,
Malekshahian, and Zhao, *Leaf-to-leaf paths and cycles in degree-critical graphs*
(arXiv:2504.11656), establishing sharp logarithmic lower bounds on the number of distinct
leaf-to-leaf path lengths in finite trees of bounded maximum degree and in 1--3 trees:

1. **Same-depth leaf lemma**:
   - Case-1 helper `exists_leaf_card_witnessedPathLengthsIn_of_root_degree_lt`:
     when the root `r` has degree at most `Δ - 1` (`Δ ≥ 3`), any nonempty set `S` of leaves at
     common depth `a` from `r` contains a leaf witnessing at least `log_{Δ - 1}(|S|) + 1` distinct
     leaf-to-leaf path lengths in `[0, 2a]`.
   - Full lemma `exists_leaf_card_witnessedPathLengthsIn_same_depth`:
     for an arbitrary root `r` in a finite tree of maximum degree at most `Δ ≥ 3`, any nonempty set
     `S` of leaves at common depth `a` from `r` contains a leaf witnessing at least
     `log_{Δ - 1}(|S| / Δ) + 2` distinct leaf-to-leaf path lengths in `[0, 2a]`.
2. **Main unrestricted lower bound**:
   - `logb_le_card_leafToLeafPathLengths` and its exact-maximum-degree
     specialization `logb_le_card_leafToLeafPathLengths_of_maxDegree_eq`:
     every finite tree `T` with maximum degree at most `Δ ≥ 3` (respectively, equal to `Δ ≥ 3`)
     has at least `log_{Δ - 1}((Δ - 2) * |L(T)|)` distinct leaf-to-leaf path lengths.
3. **Resolution of Conjecture 6.3 of Narins–Pokrovskiy–Szabó**:
   - `IsOneThreeTree.logb_le_card_leafToLeafPathLengths`: every finite 1--3 tree on
     `n` vertices has at least `log₂(n + 2) - 1` distinct leaf-to-leaf path lengths.
4. **Diameter lower bound for 1--3 trees**:
   - `IsOneThreeTree.exists_dist_ge_logb_sub_two` and
     `IsOneThreeTree.exists_path_length_ge_logb_sub_two`: every finite 1--3 tree on
     `n` vertices has diameter (and a simple path of length) at least `log₂ n - 2`.

## Main declarations

- `exists_leaf_card_witnessedPathLengthsIn_of_root_degree_lt`
- `exists_leaf_card_witnessedPathLengthsIn_same_depth`
- `logb_le_card_leafToLeafPathLengths`
- `logb_le_card_leafToLeafPathLengths_of_maxDegree_eq`
- `IsOneThreeTree.logb_le_card_leafToLeafPathLengths`
- `IsOneThreeTree.exists_dist_ge_logb_sub_two`
- `IsOneThreeTree.exists_path_length_ge_logb_sub_two`

## Source correspondence

Corresponds to `main.tex`:
- Conjecture `\label{conj:anylengths}` (lines 139–141, 153):
  `IsOneThreeTree.logb_le_card_leafToLeafPathLengths`.
- Theorem `\label{anylengths}` (lines 149–152, 253–304):
  `logb_le_card_leafToLeafPathLengths`,
  `logb_le_card_leafToLeafPathLengths_of_maxDegree_eq`.
- Diameter remark on 1--3 trees (line 189):
  `IsOneThreeTree.exists_dist_ge_logb_sub_two`,
  `IsOneThreeTree.exists_path_length_ge_logb_sub_two`.
- Lemma `\label{lem:same_depth}` (lines 220–243):
  `exists_leaf_card_witnessedPathLengthsIn_of_root_degree_lt`,
  `exists_leaf_card_witnessedPathLengthsIn_same_depth`.

## Formalization Notes

In the proof of Lemma `\label{lem:same_depth}` (line 240), Case 2 states for the star on `Δ + 1`
vertices that each leaf witnesses lengths `0` and `1`; the actual witnessed lengths are `0` and
`2` (still two distinct lengths in `[0, 2]`). Lemma `\label{lem:same_depth}` also holds for
`a = 0` (where `S = {r}` and `log_{Δ - 1}(1 / Δ) + 2 < 1`), so we state it uniformly for all
`a : ℕ`.
-/

public section

namespace Papers.arxiv_2504_11656

open SimpleGraph

/-! ### 1. Branch-Subtree and Distance Helpers -/

section BranchHelpers

variable {V : Type*} {T : SimpleGraph V}

/-- The induced subgraph of `T` on the bridge branch `T.bridgeReachSet y x`. -/
private def branchSubgraph (T : SimpleGraph V) (x y : V) : T.Subgraph :=
  (⊤ : T.Subgraph).induce (T.bridgeReachSet y x)

private lemma isSubtree_branchSubgraph (hT : T.IsTree) (x y : V) :
    (branchSubgraph T x y).IsSubtree := by
  have h1 : (T.induce (T.bridgeReachSet y x)).IsTree := hT.isTree_induce_bridgeReachSet y x
  have heq : (branchSubgraph T x y).coe = T.induce (T.bridgeReachSet y x) := by
    ext u v
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨u.2, v.2, h⟩⟩
  rwa [Subgraph.isSubtree_def, heq]

private lemma dist_branchSubgraph_eq (hT : T.IsTree) (x y : V)
    (u v : (branchSubgraph T x y).verts) :
    (branchSubgraph T x y).coe.dist u v = T.dist u.1 v.1 :=
  hT.dist_coe_eq (isSubtree_branchSubgraph hT x y) u v

private lemma degree_coe_le_any [Fintype V] [DecidableRel T.Adj] (H : T.Subgraph)
    (u : H.verts) [Fintype (H.coe.neighborSet u)] :
    @SimpleGraph.degree H.verts H.coe u ‹_› ≤ T.degree u.1 := by
  classical
  convert Subgraph.degree_coe_le H u

private lemma degree_branchSubgraph_root_lt [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y)
    [Fintype ((branchSubgraph T x y).coe.neighborSet ⟨y, T.self_mem_bridgeReachSet y x⟩)] :
    @SimpleGraph.degree _ (branchSubgraph T x y).coe ⟨y, T.self_mem_bridgeReachSet y x⟩ ‹_› <
      T.degree y := by
  classical
  let H := branchSubgraph T x y
  let yr : H.verts := ⟨y, T.self_mem_bridgeReachSet y x⟩
  have hdeg_eq : @SimpleGraph.degree _ H.coe yr ‹_› = (H.coe.neighborFinset yr).card := by
    convert (H.coe.card_neighborFinset_eq_degree yr).symm
  rw [hdeg_eq, ← card_neighborFinset_eq_degree]
  let img : Finset V := (H.coe.neighborFinset yr).image Subtype.val
  have hcard_img : img.card = (H.coe.neighborFinset yr).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  rw [← hcard_img]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact (mem_neighborFinset T y z.1).mpr
      (H.coe_adj_sub yr z ((mem_neighborFinset H.coe yr z).mp hz))
  · intro heq
    have hx_mem : x ∈ img := by
      rw [heq]
      exact (mem_neighborFinset T y x).mpr hxy.symm
    obtain ⟨z, -, hzx⟩ := Finset.mem_image.mp hx_mem
    have hz2 : z.1 ∈ T.bridgeReachSet y x := z.2
    rw [hzx] at hz2
    exact (hT.isBridge_of_adj hxy).notMem_bridgeReachSet_swap hz2

private lemma dist_add_one_of_mem_bridgeReachSet (hT : T.IsTree) {r y v : V}
    (hry : T.Adj r y) (hv : v ∈ T.bridgeReachSet y r) :
    T.dist y v + 1 = T.dist r v := by
  have hanc : hT.IsAncestor r y v := by
    rw [← hT.mem_sector_iff, ← hT.bridgeReachSet_eq_sector hry]
    exact hv
  have hadd : T.dist r y + T.dist y v = T.dist r v := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
  rw [dist_eq_one_iff_adj.mpr hry] at hadd
  omega

private lemma exists_neighbor_mem_bridgeReachSet_of_ne (hT : T.IsTree) {r v : V}
    (hvr : v ≠ r) :
    ∃ y : V, T.Adj r y ∧ v ∈ T.bridgeReachSet y r := by
  have hv_compl : v ∈ ({r}ᶜ : Set V) := hvr
  rw [← hT.biUnion_bridgeReachSet_neighborSet r] at hv_compl
  simpa [Set.mem_iUnion, mem_neighborSet] using hv_compl

/-- Pigeonhole over the bridge branches incident to `r`: if `S` is a nonempty finset not containing
`r`, then some neighbor `y` of `r` has its branch intersection `S₁ = S ∩ bridgeReachSet y r`
satisfying `S.card ≤ T.degree r * S₁.card`. -/
private lemma exists_max_branch_inter [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) (S : Finset V) (hS : S.Nonempty) (hr : r ∉ S) :
    ∃ y : V, T.Adj r y ∧ ∃ S₁ : Finset V,
      (∀ z : V, z ∈ S₁ ↔ z ∈ S ∧ z ∈ T.bridgeReachSet y r) ∧
      S.card ≤ T.degree r * S₁.card := by
  classical
  let f : V → Finset V := fun y ↦ S.filter fun z ↦ z ∈ T.bridgeReachSet y r
  have hdisj : Set.PairwiseDisjoint (T.neighborFinset r : Set V) f := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 : T.Adj r y₁ := (mem_neighborFinset T r y₁).mp hy₁
    have h2 : T.Adj r y₂ := (mem_neighborFinset T r y₂).mp hy₂
    have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet r
      (i := ⟨y₁, h1⟩) (j := ⟨y₂, h2⟩) (fun h ↦ hne (congrArg Subtype.val h))
    exact Set.disjoint_left.mp hd (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2
  have hbi : (T.neighborFinset r).biUnion f = S := by
    ext z
    simp only [Finset.mem_biUnion, mem_neighborFinset, Finset.mem_filter, f]
    constructor
    · rintro ⟨_, -, hzS, -⟩
      exact hzS
    · intro hzS
      obtain ⟨y, hry, hzy⟩ :=
        exists_neighbor_mem_bridgeReachSet_of_ne hT (fun h : z = r ↦ hr (h ▸ hzS))
      exact ⟨y, hry, hzS, hzy⟩
  have hsum : (∑ y ∈ T.neighborFinset r, (f y).card) = S.card := by
    rw [← Finset.card_biUnion hdisj, hbi]
  have hnb_ne : (T.neighborFinset r).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨y, hry, -⟩ :=
      exists_neighbor_mem_bridgeReachSet_of_ne hT (fun h : x₀ = r ↦ hr (h ▸ hx₀))
    exact ⟨y, (mem_neighborFinset T r y).mpr hry⟩
  obtain ⟨y₁, hy₁_nb, hy₁_max⟩ :=
    Finset.exists_max_image (T.neighborFinset r) (fun y ↦ (f y).card) hnb_ne
  refine ⟨y₁, (mem_neighborFinset T r y₁).mp hy₁_nb, f y₁, fun z ↦ by simp [f], ?_⟩
  rw [← hsum, ← card_neighborFinset_eq_degree]
  calc
    ∑ y ∈ T.neighborFinset r, (f y).card
      ≤ ∑ _y ∈ T.neighborFinset r, (f y₁).card := Finset.sum_le_sum fun y hy ↦ hy₁_max y hy
    _ = (T.neighborFinset r).card * (f y₁).card := by simp

private lemma not_mem_uniquePath_of_mem_bridgeReachSet (hT : T.IsTree) {r y a b : V}
    (hry : T.Adj r y) (ha : a ∈ T.bridgeReachSet y r) (hb : b ∈ T.bridgeReachSet y r) :
    r ∉ (hT.uniquePath a b).support := fun hr ↦
  (hT.isBridge_of_adj hry).notMem_bridgeReachSet_swap
    ((hT.pathSubgraph_le_of_isSubtree (isSubtree_branchSubgraph hT r y) ha hb).1
      (hT.mem_verts_pathSubgraph_iff.mpr hr))

end BranchHelpers

/-! ### 2. Same-Depth Leaf Lemma -/

section SameDepthLemma

universe u

/-- Shared branch-splitting step for Lemma `\label{lem:same_depth}`. -/
private lemma same_depth_branch_step
    {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {Δ a : ℕ} (hdeg : ∀ v : V, T.degree v ≤ Δ)
    (r : V) {S : Finset V} (hS_ne : S.Nonempty) (hS : ∀ x ∈ S, T.dist r x = a + 1)
    (ih : ∀ {W : Type u} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
      (_hG : G.IsTree) (_hdegG : ∀ v : W, G.degree v ≤ Δ)
      (r' : W) (_hr' : G.degree r' ≤ Δ - 1) (S' : Finset W) (_hS'_ne : S'.Nonempty)
      (_hS' : ∀ x ∈ S', G.dist r' x = a),
      ∃ x ∈ S', Real.logb (Δ - 1 : ℝ) (S'.card : ℝ) + 1 ≤
        ((S'.image (G.dist x)).card : ℝ)) :
    (∃ x ∈ S, Real.logb (Δ - 1 : ℝ) (S.card : ℝ) + 1 ≤ ((S.image (T.dist x)).card : ℝ)) ∨
    (∃ x ∈ S, ∃ S₁ : Finset V, S₁.Nonempty ∧ S.card ≤ T.degree r * S₁.card ∧
      Real.logb (Δ - 1 : ℝ) (S₁.card : ℝ) + 2 ≤ ((S.image (T.dist x)).card : ℝ)) := by
  classical
  have hr_not : r ∉ S := by
    intro hrS
    have h0 := hS r hrS
    rw [dist_self] at h0
    omega
  obtain ⟨y₁, hry₁, S₁_amb, hS₁_iff, hcard_le⟩ := exists_max_branch_inter hT r S hS_ne hr_not
  have hS₁_sub : S₁_amb ⊆ S := fun z hz ↦ ((hS₁_iff z).mp hz).1
  have hS₁_pos : 0 < S₁_amb.card := by
    have hpos : 0 < S.card := hS_ne.card_pos
    by_contra h0
    have hz : S₁_amb.card = 0 := by omega
    rw [hz, mul_zero] at hcard_le
    omega
  let H := branchSubgraph T r y₁
  have hH : H.IsSubtree := isSubtree_branchSubgraph hT r y₁
  let S₁ : Finset H.verts := Finset.univ.filter fun z : H.verts ↦ z.1 ∈ S₁_amb
  have hS₁_card : S₁.card = S₁_amb.card := by
    refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    have hw_br : w ∈ H.verts := ((hS₁_iff w).mp hw).2
    exact ⟨⟨w, hw_br⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (hS₁_card.symm ▸ hS₁_pos)
  let yr : H.verts := ⟨y₁, T.self_mem_bridgeReachSet y₁ r⟩
  have hroot_H : H.coe.degree yr ≤ Δ - 1 := by
    have hlt : H.coe.degree yr < T.degree y₁ := degree_branchSubgraph_root_lt hT hry₁
    have hle := hdeg y₁
    omega
  have hdepth_H : ∀ z ∈ S₁, H.coe.dist yr z = a := by
    intro z hz
    rw [dist_branchSubgraph_eq hT r y₁]
    dsimp only [yr]
    have hzS : z.1 ∈ S := hS₁_sub (Finset.mem_filter.mp hz).2
    have hadd := dist_add_one_of_mem_bridgeReachSet hT hry₁ z.2
    have hdist := hS z.1 hzS
    omega
  obtain ⟨x₁, hx₁_S₁, hx₁_bound⟩ :=
    ih hH.isTree (fun u ↦ by convert (degree_coe_le_any H u).trans (hdeg u.1)) yr
      (by convert hroot_H) S₁ hS₁_ne hdepth_H
  have hx₁_amb : x₁.1 ∈ S₁_amb := (Finset.mem_filter.mp hx₁_S₁).2
  have hx₁_S : x₁.1 ∈ S := hS₁_sub hx₁_amb
  have himg_eq : S₁.image (H.coe.dist x₁) = S₁_amb.image (T.dist x₁.1) := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S₁]
    refine ⟨fun ⟨z, hz, hl⟩ ↦ ⟨z.1, hz, hl ▸ (dist_branchSubgraph_eq hT r y₁ x₁ z).symm⟩,
      fun ⟨w, hw, hl⟩ ↦ ?_⟩
    have hw_br : w ∈ H.verts := ((hS₁_iff w).mp hw).2
    exact ⟨⟨w, hw_br⟩, hw, hl ▸ dist_branchSubgraph_eq hT r y₁ x₁ ⟨w, hw_br⟩⟩
  rw [hS₁_card, himg_eq] at hx₁_bound
  by_cases hall : S₁_amb = S
  · left
    refine ⟨x₁.1, hx₁_S, ?_⟩
    rwa [hall] at hx₁_bound
  · right
    obtain ⟨x₂, hx₂_S, hx₂_not⟩ : ∃ x₂ ∈ S, x₂ ∉ S₁_amb := by
      by_contra hno
      push Not at hno
      exact hall (Finset.Subset.antisymm hS₁_sub hno)
    obtain ⟨y₂, hry₂, hx₂_br⟩ :=
      exists_neighbor_mem_bridgeReachSet_of_ne hT (fun h : x₂ = r ↦ hr_not (h ▸ hx₂_S))
    have hy₁₂ : y₁ ≠ y₂ := by rintro rfl; exact hx₂_not ((hS₁_iff x₂).mpr ⟨hx₂_S, hx₂_br⟩)
    have hdist_x₁x₂ : T.dist x₁.1 x₂ = 2 * a + 2 := by
      have h12 := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hry₁ hry₂ hy₁₂ x₁.2 hx₂_br
      have hd₁ : T.dist y₁ x₁.1 = a := by
        have := dist_add_one_of_mem_bridgeReachSet hT hry₁ x₁.2
        have := hS x₁.1 hx₁_S; omega
      have hd₂ : T.dist y₂ x₂ = a := by
        have := dist_add_one_of_mem_bridgeReachSet hT hry₂ hx₂_br
        have := hS x₂ hx₂_S; omega
      rw [T.dist_comm (u := x₁.1) (v := y₁)] at h12
      omega
    have hnot_mem : 2 * a + 2 ∉ S₁_amb.image (T.dist x₁.1) := by
      intro hmem
      obtain ⟨z, hz, hdist_z⟩ := Finset.mem_image.mp hmem
      have ⟨hzS, hz_br⟩ := (hS₁_iff z).mp hz
      have hd₁ : T.dist x₁.1 y₁ = a := by
        rw [T.dist_comm]
        have := dist_add_one_of_mem_bridgeReachSet hT hry₁ x₁.2
        have := hS x₁.1 hx₁_S; omega
      have hd₂ : T.dist y₁ z = a := by
        have := dist_add_one_of_mem_bridgeReachSet hT hry₁ hz_br
        have := hS z hzS; omega
      have htri : T.dist x₁.1 z ≤ T.dist x₁.1 y₁ + T.dist y₁ z := hT.connected.dist_triangle
      omega
    have hcard_succ : (S₁_amb.image (T.dist x₁.1)).card + 1 ≤ (S.image (T.dist x₁.1)).card := by
      have hsub_ins : insert (2 * a + 2) (S₁_amb.image (T.dist x₁.1)) ⊆ S.image (T.dist x₁.1) :=
        Finset.insert_subset (Finset.mem_image.mpr ⟨x₂, hx₂_S, hdist_x₁x₂⟩)
          (Finset.image_subset_image hS₁_sub)
      have := Finset.card_le_card hsub_ins
      rwa [Finset.card_insert_of_notMem hnot_mem] at this
    have hcard_succ_r : ((S₁_amb.image (T.dist x₁.1)).card : ℝ) + 1 ≤
        ((S.image (T.dist x₁.1)).card : ℝ) := by exact_mod_cast hcard_succ
    exact ⟨x₁.1, hx₁_S, S₁_amb, Finset.card_pos.mp hS₁_pos, hcard_le, by linarith⟩

/-- Distance-set form of Case 1 of Lemma `\label{lem:same_depth}`. -/
private lemma exists_mem_card_image_dist_of_root_degree_lt
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (a : ℕ) :
    ∀ {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
      (_hT : T.IsTree) (_hdeg : ∀ v : V, T.degree v ≤ Δ)
      (r : V) (_hr : T.degree r ≤ Δ - 1) (S : Finset V) (_hS_ne : S.Nonempty)
      (_hS : ∀ x ∈ S, T.dist r x = a),
      ∃ x ∈ S, Real.logb (Δ - 1 : ℝ) (S.card : ℝ) + 1 ≤ ((S.image (T.dist x)).card : ℝ) := by
  induction a with
  | zero =>
    intro V _ T _ hT _ r _ S hS_ne hS
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have hSeq : S = {r} := by
      ext z
      simp only [Finset.mem_singleton]
      refine ⟨fun hz ↦ (hT.connected.dist_eq_zero_iff.mp (hS z hz)).symm, fun hz ↦ ?_⟩
      have hx₀r : x₀ = r := (hT.connected.dist_eq_zero_iff.mp (hS x₀ hx₀)).symm
      exact hz ▸ hx₀r ▸ hx₀
    subst hSeq
    exact ⟨r, Finset.mem_singleton_self r, by simp⟩
  | succ a ih =>
    intro V _ T _ hT hdeg r hr S hS_ne hS
    rcases same_depth_branch_step hT hdeg r hS_ne hS ih with hdirect | ⟨x, hxS, S₁, _, hle, hbd⟩
    · exact hdirect
    · have hb_gt1 : (1 : ℝ) < (Δ - 1 : ℝ) := by
        have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
        linarith
      have hb_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by linarith
      have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
      have hcard_le_r : (S.card : ℝ) / (Δ - 1 : ℝ) ≤ (S₁.card : ℝ) := by
        rw [div_le_iff₀ hb_pos]
        have h1 : S.card ≤ (Δ - 1) * S₁.card := hle.trans (Nat.mul_le_mul_right _ hr)
        have h1r : (S.card : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) * (S₁.card : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h1r
        linarith
      have hlog_le : Real.logb (Δ - 1 : ℝ) (S.card : ℝ) - 1 ≤
          Real.logb (Δ - 1 : ℝ) (S₁.card : ℝ) := by
        have hdiv : Real.logb (Δ - 1 : ℝ) ((S.card : ℝ) / (Δ - 1 : ℝ)) =
            Real.logb (Δ - 1 : ℝ) (S.card : ℝ) - 1 := by
          rw [Real.logb_div hS_pos_r.ne' hb_pos.ne', Real.logb_self_eq_one hb_gt1]
        rw [← hdiv]
        exact Real.logb_le_logb_of_le hb_gt1 (div_pos hS_pos_r hb_pos) hcard_le_r
      exact ⟨x, hxS, by linarith⟩

private lemma image_dist_subset_witnessedPathLengthsIn
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {a : ℕ} {S : Finset V}
    (hS : ∀ x ∈ S, x ∈ (treeLeaves T) ∧ T.dist r x = a) {x : V} (hx : x ∈ S) :
    S.image (T.dist x) ⊆ witnessedPathLengthsIn T x (2 * a) := by
  intro l hl
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
  refine mem_witnessedPathLengthsIn_iff.mpr ⟨(mem_witnessedPathLengths_iff_dist hT).mpr
    ⟨(hS x hx).1, y, (hS y hy).1, rfl⟩, ?_⟩
  have htri : T.dist x y ≤ T.dist x r + T.dist r y := hT.connected.dist_triangle
  rw [T.dist_comm (u := x) (v := r), (hS x hx).2, (hS y hy).2] at htri
  omega

/-- **Case 1 of Lemma `\label{lem:same_depth}`**: in a finite tree `T` with maximum degree at most
`Δ ≥ 3` rooted at a vertex `r` of degree at most `Δ - 1`, any nonempty set `S` of leaves at common
distance `a` from `r` contains a leaf witnessing at least `log_{Δ - 1}(|S|) + 1` distinct
leaf-to-leaf path lengths in `[0, 2a]`. -/
theorem exists_leaf_card_witnessedPathLengthsIn_of_root_degree_lt
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ)
    (r : V) (hr : T.degree r ≤ Δ - 1) {a : ℕ} {S : Finset V} (hS_ne : S.Nonempty)
    (hS : ∀ x ∈ S, x ∈ (treeLeaves T) ∧ T.dist r x = a) :
    ∃ x ∈ S, Real.logb (Δ - 1 : ℝ) (S.card : ℝ) + 1 ≤
      ((witnessedPathLengthsIn T x (2 * a)).card : ℝ) := by
  obtain ⟨x, hxS, hbound⟩ :=
    exists_mem_card_image_dist_of_root_degree_lt hΔ a hT hdeg r hr S hS_ne fun z hz ↦ (hS z hz).2
  have hsub : ((S.image (T.dist x)).card : ℝ) ≤
      ((witnessedPathLengthsIn T x (2 * a)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (image_dist_subset_witnessedPathLengthsIn hT r hS hxS)
  exact ⟨x, hxS, hbound.trans hsub⟩

/-- **Lemma `\label{lem:same_depth}`**: in a finite tree `T` with maximum degree at most `Δ ≥ 3`
rooted at `r`, any nonempty set `S` of leaves at common distance `a` from `r` contains a leaf
witnessing at least `log_{Δ - 1}(|S| / Δ) + 2` distinct leaf-to-leaf path lengths in `[0, 2a]`. -/
theorem exists_leaf_card_witnessedPathLengthsIn_same_depth
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ)
    (r : V) {a : ℕ} {S : Finset V} (hS_ne : S.Nonempty)
    (hS : ∀ x ∈ S, x ∈ (treeLeaves T) ∧ T.dist r x = a) :
    ∃ x ∈ S, Real.logb (Δ - 1 : ℝ) ((S.card : ℝ) / (Δ : ℝ)) + 2 ≤
      ((witnessedPathLengthsIn T x (2 * a)).card : ℝ) := by
  have hb_gt1 : (1 : ℝ) < (Δ - 1 : ℝ) := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hb_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by linarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  have hlog_Δ_gt1 : (1 : ℝ) < Real.logb (Δ - 1 : ℝ) (Δ : ℝ) :=
    (Real.logb_self_eq_one hb_gt1).symm.trans_lt
      (Real.logb_lt_logb hb_gt1 hb_pos (by linarith : (Δ - 1 : ℝ) < (Δ : ℝ)))
  have hcase1_upgrade :
      Real.logb (Δ - 1 : ℝ) ((S.card : ℝ) / (Δ : ℝ)) + 2 ≤
        Real.logb (Δ - 1 : ℝ) (S.card : ℝ) + 1 := by
    rw [Real.logb_div hS_pos_r.ne' hΔ_pos.ne']
    linarith
  cases a with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have hSeq : S = {r} := by
      ext z
      simp only [Finset.mem_singleton]
      refine ⟨fun hz ↦ (hT.connected.dist_eq_zero_iff.mp (hS z hz).2).symm, fun hz ↦ ?_⟩
      have hx₀r : x₀ = r := (hT.connected.dist_eq_zero_iff.mp (hS x₀ hx₀).2).symm
      exact hz ▸ hx₀r ▸ hx₀
    subst hSeq
    refine ⟨r, Finset.mem_singleton_self r, ?_⟩
    have h0 : 0 ∈ witnessedPathLengthsIn T r (2 * 0) :=
      mem_witnessedPathLengthsIn_iff.mpr
        ⟨zero_mem_witnessedPathLengths (hS r (Finset.mem_singleton_self r)).1, Nat.zero_le _⟩
    have hcard_ge1 : (1 : ℝ) ≤ ((witnessedPathLengthsIn T r (2 * 0)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
    simp only [Finset.card_singleton, Nat.cast_one, Real.logb_one, zero_add] at hcase1_upgrade ⊢
    linarith
  | succ a =>
    rcases same_depth_branch_step hT hdeg r hS_ne (fun z hz ↦ (hS z hz).2)
        (fun hG hdegG r' hr' S' hS'_ne hS' ↦
          exists_mem_card_image_dist_of_root_degree_lt hΔ a hG hdegG r' hr' S' hS'_ne hS') with
      ⟨x, hxS, hbd⟩ | ⟨x, hxS, S₁, _, hle, hbd⟩
    · have hsub : ((S.image (T.dist x)).card : ℝ) ≤
          ((witnessedPathLengthsIn T x (2 * (a + 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (image_dist_subset_witnessedPathLengthsIn hT r hS hxS)
      exact ⟨x, hxS, (hcase1_upgrade.trans hbd).trans hsub⟩
    · have hcard_le_r : (S.card : ℝ) / (Δ : ℝ) ≤ (S₁.card : ℝ) := by
        rw [div_le_iff₀ hΔ_pos]
        have h1 : S.card ≤ Δ * S₁.card := hle.trans (Nat.mul_le_mul_right _ (hdeg r))
        have h1r : (S.card : ℝ) ≤ (Δ : ℝ) * (S₁.card : ℝ) := by exact_mod_cast h1
        linarith
      have hlog_le : Real.logb (Δ - 1 : ℝ) ((S.card : ℝ) / (Δ : ℝ)) ≤
          Real.logb (Δ - 1 : ℝ) (S₁.card : ℝ) :=
        Real.logb_le_logb_of_le hb_gt1 (div_pos hS_pos_r hΔ_pos) hcard_le_r
      have hsub : ((S.image (T.dist x)).card : ℝ) ≤
          ((witnessedPathLengthsIn T x (2 * (a + 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (image_dist_subset_witnessedPathLengthsIn hT r hS hxS)
      exact ⟨x, hxS, by linarith⟩

end SameDepthLemma

/-! ### 3. Main Unrestricted Lower Bound -/

section MainUnrestrictedBound

universe u

/-- Strong-induction reduction step via `T.subtreeHull R`. -/
private lemma subtreeHull_inductive_step
    {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {Δ m : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ)
    (hcard_V : 2 ≤ Fintype.card V) (hm_mem : m ∈ (leafToLeafPathLengths T))
    {R : Finset V} (hR_sub : R ⊆ (treeLeaves T)) (hR_two : 2 ≤ R.card)
    (hR_lt : R.card < (treeLeaves T).card) (hR_dist : ∀ a ∈ R, ∀ b ∈ R, T.dist a b < m)
    (hR_size : ((treeLeaves T).card : ℝ) / (Δ - 1 : ℝ) ≤ (R.card : ℝ))
    (ih : ∀ {W : Type u} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj],
      G.IsTree → (∀ u : W, G.degree u ≤ Δ) →
      (treeLeaves G).card < (treeLeaves T).card →
      Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) ≤
        ((leafToLeafPathLengths G).card : ℝ)) :
    Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves T).card : ℝ)) ≤
      ((leafToLeafPathLengths T).card : ℝ) := by
  classical
  let H : T.Subgraph := T.subtreeHull (R : Set V)
  have hR_ne : (R : Set V).Nonempty := Finset.card_pos.mp (by omega)
  have hH_sub : H.IsSubtree := hT.isSubtree_subtreeHull hR_ne
  have hH_tree : H.coe.IsTree := hH_sub.isTree
  have hR_ncard : 2 ≤ (R : Set V).ncard := by rwa [Set.ncard_coe_finset]
  have hR_leaf : ∀ z ∈ (R : Set V), T.degree z = 1 := by
    intro z hz
    have hzL : z ∈ (treeLeaves T) := hR_sub hz
    rwa [treeLeaves_eq_leaves_of_two_le_card hT hcard_V, mem_leaves_iff] at hzL
  have hH_card_ge2 : 2 ≤ Fintype.card H.verts := by
    have hsub_R : R ⊆ (Finset.univ : Finset H.verts).image Subtype.val := fun z hz ↦
      Finset.mem_image.mpr
        ⟨⟨z, T.subset_verts_subtreeHull (R : Set V) hz⟩, Finset.mem_univ _, rfl⟩
    have h1 := Finset.card_le_card hsub_R
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at h1
    exact hR_two.trans h1
  have hH_leaf_iff : ∀ u : H.verts, u ∈ (treeLeaves H.coe) ↔ u.1 ∈ R := by
    intro u
    rw [treeLeaves_eq_leaves_of_two_le_card hH_tree hH_card_ge2, mem_leaves_iff]
    convert hT.degree_coe_subtreeHull_eq_one_iff hR_ncard hR_leaf u
  have hH_leaves_card : (treeLeaves H.coe).card = R.card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ (hH_leaf_iff u).mp hu)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
    have hzH : z ∈ H.verts := T.subset_verts_subtreeHull (R : Set V) hz
    exact ⟨⟨z, hzH⟩, (hH_leaf_iff ⟨z, hzH⟩).mpr hz, rfl⟩
  have hih := ih hH_tree (fun u ↦ by convert (degree_coe_le_any H u).trans (hdeg u.1))
    (hH_leaves_card.symm ▸ hR_lt)
  rw [hH_leaves_card] at hih
  have hsub_len : (leafToLeafPathLengths H.coe) ⊆ (leafToLeafPathLengths T) := by
    intro l hl
    obtain ⟨u, hu, v, hv, hdist⟩ := (mem_leafToLeafPathLengths_iff_dist hH_tree).mp hl
    rw [hT.dist_coe_eq hH_sub u v] at hdist
    exact (mem_leafToLeafPathLengths_iff_dist hT).mpr
      ⟨u.1, hR_sub ((hH_leaf_iff u).mp hu), v.1, hR_sub ((hH_leaf_iff v).mp hv), hdist⟩
  have hm_not : m ∉ (leafToLeafPathLengths H.coe) := by
    intro hmH
    obtain ⟨u, hu, v, hv, hdist⟩ := (mem_leafToLeafPathLengths_iff_dist hH_tree).mp hmH
    rw [hT.dist_coe_eq hH_sub u v] at hdist
    have hlt := hR_dist u.1 ((hH_leaf_iff u).mp hu) v.1 ((hH_leaf_iff v).mp hv)
    omega
  have hcard_succ : (leafToLeafPathLengths H.coe).card + 1 ≤ (leafToLeafPathLengths T).card := by
    have := Finset.card_le_card (Finset.insert_subset hm_mem hsub_len)
    rwa [Finset.card_insert_of_notMem hm_not] at this
  have hb_gt1 : (1 : ℝ) < (Δ - 1 : ℝ) := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hb_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by linarith
  have hΔ2_pos : (0 : ℝ) < (Δ - 2 : ℝ) := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hL_pos : (0 : ℝ) < ((treeLeaves T).card : ℝ) := by
    exact_mod_cast (nonempty_treeLeaves_of_isTree hT).card_pos
  have hprod_le : ((Δ - 2 : ℝ) * ((treeLeaves T).card : ℝ)) / (Δ - 1 : ℝ) ≤
      (Δ - 2 : ℝ) * (R.card : ℝ) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hR_size hΔ2_pos.le
  have hlog_step : Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves T).card : ℝ)) - 1 ≤
      Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * (R.card : ℝ)) := by
    have hdiv : Real.logb (Δ - 1 : ℝ) (((Δ - 2 : ℝ) * ((treeLeaves T).card : ℝ)) / (Δ - 1 : ℝ)) =
        Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves T).card : ℝ)) - 1 := by
      rw [Real.logb_div (mul_pos hΔ2_pos hL_pos).ne' hb_pos.ne', Real.logb_self_eq_one hb_gt1]
    rw [← hdiv]
    exact Real.logb_le_logb_of_le hb_gt1 (div_pos (mul_pos hΔ2_pos hL_pos) hb_pos) hprod_le
  have hcard_succ_r : ((leafToLeafPathLengths H.coe).card : ℝ) + 1 ≤
      ((leafToLeafPathLengths T).card : ℝ) := by exact_mod_cast hcard_succ
  linarith

/-- In any finite tree with at least `3` vertices, the diameter is at least `2`. -/
private lemma two_le_max_dist_of_three_le_card
    {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {m : ℕ} (hmax : ∀ a b : V, T.dist a b ≤ m) :
    2 ≤ m := by
  classical
  by_contra hlt
  obtain ⟨s, -, hs_card⟩ := Finset.exists_subset_card_eq (by simpa using hcard :
    3 ≤ (Finset.univ : Finset V).card)
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := Finset.card_eq_three.mp hs_card
  have hadj : ∀ x y : V, x ≠ y → T.Adj x y := fun x y hxy ↦ by
    have := hT.connected.pos_dist_of_ne hxy
    have := hmax x y
    exact dist_eq_one_iff_adj.mp (by omega)
  exact hT.isAcyclic.cliqueFree_three {a, b, c}
    (is3Clique_triple_iff.mpr ⟨hadj a b hab, hadj a c hac, hadj b c hbc⟩)

/-- **Theorem `\label{anylengths}`** (bounded-maximum-degree form): every finite tree `T` with
maximum degree at most `Δ ≥ 3` has at least `log_{Δ - 1}((Δ - 2) * |L(T)|)` distinct leaf-to-leaf
path lengths. -/
theorem logb_le_card_leafToLeafPathLengths
    {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves T).card : ℝ)) ≤
      ((leafToLeafPathLengths T).card : ℝ) := by
  suffices h : ∀ ℓ : ℕ, ∀ {W : Type u} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj],
      G.IsTree → (∀ v : W, G.degree v ≤ Δ) → (treeLeaves G).card = ℓ →
      Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) ≤
        ((leafToLeafPathLengths G).card : ℝ) from
    h (treeLeaves T).card hT hdeg rfl
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro W _ G _ hG hdegG hℓ
    classical
    have hb_gt1 : (1 : ℝ) < (Δ - 1 : ℝ) := by
      have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have hb_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by linarith
    have hΔ2_pos : (0 : ℝ) < (Δ - 2 : ℝ) := by
      have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have hL_pos_nat : 1 ≤ (treeLeaves G).card := (nonempty_treeLeaves_of_isTree hG).card_pos
    by_cases h1 : (treeLeaves G).card = 1
    · have hcard1 : (1 : ℝ) ≤ ((leafToLeafPathLengths G).card : ℝ) := by
        exact_mod_cast
          Finset.card_pos.mpr ⟨0, zero_mem_leafToLeafPathLengths (nonempty_treeLeaves_of_isTree hG)⟩
      have hlt_b : (Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ) ≤ (Δ - 1 : ℝ) := by
        rw [h1, Nat.cast_one, mul_one]; linarith
      have hlog1 : Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) ≤ 1 :=
        (Real.logb_le_logb_of_le hb_gt1
          (by rw [h1, Nat.cast_one, mul_one]; exact hΔ2_pos) hlt_b).trans_eq
            (Real.logb_self_eq_one hb_gt1)
      linarith
    · by_cases hleΔ : (treeLeaves G).card ≤ Δ
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (treeLeaves G).card)
        have hd_pos : 0 < G.dist x y := hG.connected.pos_dist_of_ne hxy
        have hpair : ({0, G.dist x y} : Finset ℕ) ⊆ (leafToLeafPathLengths G) := by
          intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · exact zero_mem_leafToLeafPathLengths (nonempty_treeLeaves_of_isTree hG)
          · rw [Finset.mem_singleton.mp hl']
            exact (mem_leafToLeafPathLengths_iff_dist hG).mpr ⟨x, hx, y, hy, rfl⟩
        have hcard2 : (2 : ℝ) ≤ ((leafToLeafPathLengths G).card : ℝ) := by
          have hc := Finset.card_le_card hpair
          rw [Finset.card_pair (by omega)] at hc
          exact_mod_cast hc
        have hprod_le : (Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ) ≤ (Δ - 1 : ℝ) ^ 2 := by
          have hℓ_r : ((treeLeaves G).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hleΔ
          have := mul_le_mul_of_nonneg_left hℓ_r hΔ2_pos.le
          nlinarith
        have hpow : Real.logb (Δ - 1 : ℝ) ((Δ - 1 : ℝ) ^ 2) = 2 := by
          rw [Real.logb_pow, Real.logb_self_eq_one hb_gt1]; norm_num
        have hlog2 : Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) ≤ 2 :=
          (Real.logb_le_logb_of_le hb_gt1
            (mul_pos hΔ2_pos (by exact_mod_cast hL_pos_nat)) hprod_le).trans_eq hpow
        linarith
      · have hΔ_lt : Δ < (treeLeaves G).card := by omega
        have hcard_W_ge3 : 3 ≤ Fintype.card W := by
          have := Finset.card_le_univ (treeLeaves G); omega
        have hcard_W_ge2 : 2 ≤ Fintype.card W := by omega
        have hL_eq : (treeLeaves G) = G.leaves := treeLeaves_eq_leaves_of_two_le_card hG hcard_W_ge2
        have huniv_ne : (Finset.univ : Finset W).Nonempty :=
          Finset.univ_nonempty_iff.mpr hG.connected.nonempty
        obtain ⟨⟨u₀, w₀⟩, -, hmax_pair⟩ := Finset.exists_max_image
          (Finset.univ ×ˢ Finset.univ) (fun p : W × W ↦ G.dist p.1 p.2)
          (huniv_ne.product huniv_ne)
        let m : ℕ := G.dist u₀ w₀
        have hmax : ∀ a b : W, G.dist a b ≤ m := fun a b ↦
          hmax_pair (a, b) (Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩)
        have hm_ge2 : 2 ≤ m := two_le_max_dist_of_three_le_card hG hcard_W_ge3 hmax
        have huw₀_leaves : u₀ ∈ (treeLeaves G) ∧ w₀ ∈ (treeLeaves G) := by
          have hdeg1 := hG.degree_eq_one_of_max_dist (by omega) hmax (rfl : G.dist u₀ w₀ = m)
          rwa [hL_eq, mem_leaves_iff, mem_leaves_iff]
        have hm_mem : m ∈ (leafToLeafPathLengths G) :=
          (mem_leafToLeafPathLengths_iff_dist hG).mpr ⟨u₀, huw₀_leaves.1, w₀, huw₀_leaves.2, rfl⟩
        obtain ⟨v, hv_deg, hv_all⟩ :=
          hG.exists_nonleaf_mem_all_max_dist_paths hm_ge2 hmax ⟨u₀, w₀, rfl⟩
        have hv_notL : v ∉ (treeLeaves G) := by rw [hL_eq, mem_leaves_iff]; omega
        obtain ⟨x, hxL, hx_max⟩ :=
          Finset.exists_max_image (treeLeaves G) (fun z ↦ G.dist v z)
            (nonempty_treeLeaves_of_isTree hG)
        let d : ℕ := G.dist v x
        have hd_le_m : d ≤ m := hmax v x
        have hm_le_2d : m ≤ 2 * d := by
          have hadd : G.dist u₀ v + G.dist v w₀ = m :=
            hG.dist_add_dist_eq_of_mem_uniquePath_support (hv_all u₀ w₀ rfl)
          rw [G.dist_comm (u := u₀) (v := v)] at hadd
          have := hx_max u₀ huw₀_leaves.1
          have := hx_max w₀ huw₀_leaves.2
          omega
        have hih_sub : ∀ {W' : Type u} [Fintype W'] {G' : SimpleGraph W'} [DecidableRel G'.Adj],
            G'.IsTree → (∀ u : W', G'.degree u ≤ Δ) →
            (treeLeaves G').card < (treeLeaves G).card →
            Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves G').card : ℝ)) ≤
              ((leafToLeafPathLengths G').card : ℝ) := fun hGt hHd hHlt ↦
          ih _ (hℓ ▸ hHlt) hGt hHd rfl
        by_cases hcase : m < 2 * d
        · -- Case 1: `m < 2 * d`
          obtain ⟨u, hvu, hxu_br⟩ :=
            exists_neighbor_mem_bridgeReachSet_of_ne hG (fun h : x = v ↦ hv_notL (h ▸ hxL))
          have hout_le : ∀ y ∈ (treeLeaves G), y ∉ G.bridgeReachSet u v → G.dist v y ≤ m - d := by
            intro y hyL hy_not
            obtain ⟨u', hvu', hy_br⟩ :=
              exists_neighbor_mem_bridgeReachSet_of_ne hG (fun h : y = v ↦ hv_notL (h ▸ hyL))
            have huu' : u ≠ u' := by rintro rfl; exact hy_not hy_br
            have h12 := hG.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hvu hvu' huu'
              hxu_br hy_br
            have hx1 := dist_add_one_of_mem_bridgeReachSet hG hvu hxu_br
            have hy1 := dist_add_one_of_mem_bridgeReachSet hG hvu' hy_br
            have hle := hmax x y
            rw [G.dist_comm (u := x) (v := u)] at h12
            omega
          have hmax_endpoints : ∀ a ∈ (treeLeaves G), ∀ b ∈ (treeLeaves G), G.dist a b = m →
              (G.dist v a = d ∧ G.dist v b = m - d) ∨ (G.dist v a = m - d ∧ G.dist v b = d) := by
            intro a haL b hbL hab
            have hv_on : v ∈ (hG.uniquePath a b).support := hv_all a b hab
            have hadd : G.dist v a + G.dist v b = m := by
              have := hG.dist_add_dist_eq_of_mem_uniquePath_support hv_on
              rw [G.dist_comm (u := a) (v := v)] at this
              omega
            by_cases ha_br : a ∈ G.bridgeReachSet u v
            · have hb_not : b ∉ G.bridgeReachSet u v := fun hb_br ↦
                not_mem_uniquePath_of_mem_bridgeReachSet hG hvu ha_br hb_br hv_on
              have := hx_max a haL
              have := hout_le b hbL hb_not
              exact Or.inl ⟨by omega, by omega⟩
            · by_cases hb_br : b ∈ G.bridgeReachSet u v
              · have := hout_le a haL ha_br
                have := hx_max b hbL
                exact Or.inr ⟨by omega, by omega⟩
              · exfalso
                have := hout_le a haL ha_br
                have := hout_le b hbL hb_br
                omega
          let X₁ : Finset W := (treeLeaves G).filter fun z ↦ G.dist v z = d
          let X₂ : Finset W := (treeLeaves G).filter fun z ↦ G.dist v z = m - d
          have hX₁₂_disj : Disjoint X₁ X₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
            have := (Finset.mem_filter.mp hz₁).2
            have := (Finset.mem_filter.mp hz₂).2
            omega
          have hX₁_ne : X₁.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxL, rfl⟩⟩
          have hX₂_ne : X₂.Nonempty := by
            rcases hmax_endpoints u₀ huw₀_leaves.1 w₀ huw₀_leaves.2 rfl with ⟨_, hw⟩ | ⟨hu, _⟩
            · exact ⟨w₀, Finset.mem_filter.mpr ⟨huw₀_leaves.2, hw⟩⟩
            · exact ⟨u₀, Finset.mem_filter.mpr ⟨huw₀_leaves.1, hu⟩⟩
          have hsum_X : X₁.card + X₂.card ≤ (treeLeaves G).card := by
            rw [← Finset.card_union_of_disjoint hX₁₂_disj]
            exact Finset.card_le_card
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          let Xsmall : Finset W := if X₁.card ≤ X₂.card then X₁ else X₂
          have hXs_sub : Xsmall ⊆ (treeLeaves G) := by
            dsimp only [Xsmall]; split_ifs <;> exact Finset.filter_subset _ _
          have hXs_ne : Xsmall.Nonempty := by dsimp only [Xsmall]; split_ifs <;> assumption
          have hXs_half : 2 * Xsmall.card ≤ (treeLeaves G).card := by
            dsimp only [Xsmall]; split_ifs <;> omega
          let R : Finset W := (treeLeaves G) \ Xsmall
          have hR_card : R.card = (treeLeaves G).card - Xsmall.card :=
            Finset.card_sdiff_of_subset hXs_sub
          have hR_two : 2 ≤ R.card := by omega
          have hR_lt : R.card < (treeLeaves G).card := by have := hXs_ne.card_pos; omega
          have hR_dist : ∀ a ∈ R, ∀ b ∈ R, G.dist a b < m := by
            intro a ha b hb
            have hle := hmax a b
            by_contra hge
            have heq : G.dist a b = m := by omega
            have haL : a ∈ (treeLeaves G) := (Finset.mem_sdiff.mp ha).1
            have hbL : b ∈ (treeLeaves G) := (Finset.mem_sdiff.mp hb).1
            have ha_not : a ∉ Xsmall := (Finset.mem_sdiff.mp ha).2
            have hb_not : b ∉ Xsmall := (Finset.mem_sdiff.mp hb).2
            rcases hmax_endpoints a haL b hbL heq with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
            · dsimp only [Xsmall] at ha_not hb_not
              split_ifs at ha_not hb_not
              · exact ha_not (Finset.mem_filter.mpr ⟨haL, ha1⟩)
              · exact hb_not (Finset.mem_filter.mpr ⟨hbL, hb2⟩)
            · dsimp only [Xsmall] at ha_not hb_not
              split_ifs at ha_not hb_not
              · exact hb_not (Finset.mem_filter.mpr ⟨hbL, hb1⟩)
              · exact ha_not (Finset.mem_filter.mpr ⟨haL, ha2⟩)
          have hR_size : ((treeLeaves G).card : ℝ) / (Δ - 1 : ℝ) ≤ (R.card : ℝ) := by
            rw [div_le_iff₀ hb_pos]
            have h2 : ((treeLeaves G).card : ℝ) ≤ 2 * (R.card : ℝ) := by
              exact_mod_cast (by omega : (treeLeaves G).card ≤ 2 * R.card)
            have h3 : (2 : ℝ) ≤ (Δ - 1 : ℝ) := by
              have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
              linarith
            nlinarith
          exact subtreeHull_inductive_step hG hΔ hdegG hcard_W_ge2 hm_mem Finset.sdiff_subset
            hR_two hR_lt hR_dist hR_size hih_sub
        · -- Case 2: `m = 2 * d`
          have hm_eq : m = 2 * d := by omega
          let X : Finset W := (treeLeaves G).filter fun z ↦ G.dist v z = d
          have hX_max_endpoints : ∀ a ∈ (treeLeaves G), ∀ b ∈ (treeLeaves G), G.dist a b = m →
              a ∈ X ∧ b ∈ X := by
            intro a haL b hbL hab
            have hv_on : v ∈ (hG.uniquePath a b).support := hv_all a b hab
            have hadd : G.dist v a + G.dist v b = m := by
              have := hG.dist_add_dist_eq_of_mem_uniquePath_support hv_on
              rw [G.dist_comm (u := a) (v := v)] at this
              omega
            have := hx_max a haL
            have := hx_max b hbL
            exact ⟨Finset.mem_filter.mpr ⟨haL, by omega⟩, Finset.mem_filter.mpr ⟨hbL, by omega⟩⟩
          have huw₀_X : u₀ ∈ X ∧ w₀ ∈ X :=
            hX_max_endpoints u₀ huw₀_leaves.1 w₀ huw₀_leaves.2 rfl
          have hX_ne : X.Nonempty := ⟨u₀, huw₀_X.1⟩
          have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
          by_cases hX_small : (X.card : ℝ) < (1 - ((Δ - 1 : ℝ) ^ 2)⁻¹) * ((treeLeaves G).card : ℝ)
          · -- Case 2.1: `|X| < (1 - (Δ - 1)⁻²) * |L|`
            have hv_notX : v ∉ X := fun hvX ↦ hv_notL (Finset.mem_filter.mp hvX).1
            obtain ⟨u₁, hvu₁, branchX, hbrX_iff, hX_deg_le⟩ :=
              exists_max_branch_inter hG v X hX_ne hv_notX
            have hbrX_sub : branchX ⊆ X := fun z hz ↦ ((hbrX_iff z).mp hz).1
            have hX_card_le : X.card ≤ Δ * branchX.card :=
              hX_deg_le.trans (Nat.mul_le_mul_right _ (hdegG v))
            let X' : Finset W := X \ branchX
            have hX'_sub_L : X' ⊆ (treeLeaves G) :=
              Finset.sdiff_subset.trans (Finset.filter_subset _ _)
            have hX'_ne : X'.Nonempty := by
              by_cases hu₀_br : u₀ ∈ G.bridgeReachSet u₁ v
              · have hw₀_not : w₀ ∉ G.bridgeReachSet u₁ v := fun hw₀_br ↦
                  not_mem_uniquePath_of_mem_bridgeReachSet hG hvu₁ hu₀_br hw₀_br (hv_all u₀ w₀ rfl)
                exact ⟨w₀, Finset.mem_sdiff.mpr
                  ⟨huw₀_X.2, fun h ↦ hw₀_not ((hbrX_iff w₀).mp h).2⟩⟩
              · exact ⟨u₀, Finset.mem_sdiff.mpr
                  ⟨huw₀_X.1, fun h ↦ hu₀_br ((hbrX_iff u₀).mp h).2⟩⟩
            have hX'_card_le : (X'.card : ℝ) ≤ (1 - (Δ : ℝ)⁻¹) * (X.card : ℝ) := by
              have hsdiff_r : (X'.card : ℝ) + (branchX.card : ℝ) = (X.card : ℝ) := by
                exact_mod_cast Finset.card_sdiff_add_card_eq_card hbrX_sub
              have hdiv_r : (X.card : ℝ) / (Δ : ℝ) ≤ (branchX.card : ℝ) := by
                rw [div_le_iff₀ hΔ_pos]
                have : (X.card : ℝ) ≤ (Δ : ℝ) * (branchX.card : ℝ) := by
                  exact_mod_cast hX_card_le
                linarith
              have hinv : (1 - (Δ : ℝ)⁻¹) * (X.card : ℝ) =
                  (X.card : ℝ) - (X.card : ℝ) / (Δ : ℝ) := by ring
              linarith
            have halg : (1 - (Δ : ℝ)⁻¹) * (1 - ((Δ - 1 : ℝ) ^ 2)⁻¹) = 1 - (Δ - 1 : ℝ)⁻¹ := by
              field_simp; ring
            have h1_sub_pos : (0 : ℝ) < 1 - (Δ : ℝ)⁻¹ := by
              rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr (by linarith)
            have hX'_lt_L : (X'.card : ℝ) < (1 - (Δ - 1 : ℝ)⁻¹) * ((treeLeaves G).card : ℝ) := by
              calc
                (X'.card : ℝ) ≤ (1 - (Δ : ℝ)⁻¹) * (X.card : ℝ) := hX'_card_le
                _ < (1 - (Δ : ℝ)⁻¹) * ((1 - ((Δ - 1 : ℝ) ^ 2)⁻¹) * ((treeLeaves G).card : ℝ)) :=
                  mul_lt_mul_of_pos_left hX_small h1_sub_pos
                _ = ((1 - (Δ : ℝ)⁻¹) * (1 - ((Δ - 1 : ℝ) ^ 2)⁻¹)) * ((treeLeaves G).card : ℝ) := by
                  ring
                _ = (1 - (Δ - 1 : ℝ)⁻¹) * ((treeLeaves G).card : ℝ) := by rw [halg]
            let R : Finset W := (treeLeaves G) \ X'
            have hR_card_eq : R.card + X'.card = (treeLeaves G).card :=
              Finset.card_sdiff_add_card_eq_card hX'_sub_L
            have hR_size_strict : ((treeLeaves G).card : ℝ) / (Δ - 1 : ℝ) < (R.card : ℝ) := by
              have hsum_r : (R.card : ℝ) + (X'.card : ℝ) = ((treeLeaves G).card : ℝ) := by
                exact_mod_cast hR_card_eq
              have hrew : ((treeLeaves G).card : ℝ) -
                  (1 - (Δ - 1 : ℝ)⁻¹) * ((treeLeaves G).card : ℝ) =
                  ((treeLeaves G).card : ℝ) / (Δ - 1 : ℝ) := by ring
              linarith
            have hR_two : 2 ≤ R.card := by
              have hL_gt_Δ : (Δ : ℝ) < ((treeLeaves G).card : ℝ) := by exact_mod_cast hΔ_lt
              have hgt1 : (1 : ℝ) < (R.card : ℝ) := by
                have : (1 : ℝ) < ((treeLeaves G).card : ℝ) / (Δ - 1 : ℝ) := by
                  rw [one_lt_div hb_pos]; linarith
                linarith
              have hnat : 1 < R.card := by exact_mod_cast hgt1
              omega
            have hR_lt : R.card < (treeLeaves G).card := by have := hX'_ne.card_pos; omega
            have hR_dist : ∀ a ∈ R, ∀ b ∈ R, G.dist a b < m := by
              intro a ha b hb
              have hle := hmax a b
              by_contra hge
              have heq : G.dist a b = m := by omega
              have haL : a ∈ (treeLeaves G) := (Finset.mem_sdiff.mp ha).1
              have hbL : b ∈ (treeLeaves G) := (Finset.mem_sdiff.mp hb).1
              have ⟨haX, hbX⟩ := hX_max_endpoints a haL b hbL heq
              have ha_br : a ∈ G.bridgeReachSet u₁ v := by
                by_contra hnot
                exact (Finset.mem_sdiff.mp ha).2
                  (Finset.mem_sdiff.mpr ⟨haX, fun h ↦ hnot ((hbrX_iff a).mp h).2⟩)
              have hb_br : b ∈ G.bridgeReachSet u₁ v := by
                by_contra hnot
                exact (Finset.mem_sdiff.mp hb).2
                  (Finset.mem_sdiff.mpr ⟨hbX, fun h ↦ hnot ((hbrX_iff b).mp h).2⟩)
              exact not_mem_uniquePath_of_mem_bridgeReachSet hG hvu₁ ha_br hb_br (hv_all a b heq)
            exact subtreeHull_inductive_step hG hΔ hdegG hcard_W_ge2 hm_mem Finset.sdiff_subset
              hR_two hR_lt hR_dist hR_size_strict.le hih_sub
          · -- Case 2.2: `(1 - (Δ - 1)⁻²) * |L| ≤ |X|`
            push Not at hX_small
            obtain ⟨y, -, hy_bound⟩ :=
              exists_leaf_card_witnessedPathLengthsIn_same_depth hG hΔ hdegG v hX_ne
                (fun z hz ↦ Finset.mem_filter.mp hz)
            have hsub_len : witnessedPathLengthsIn G y (2 * d) ⊆ (leafToLeafPathLengths G) :=
              fun l hl ↦ witnessedPathLengths_subset_leafToLeafPathLengths y
                (mem_witnessedPathLengthsIn_iff.mp hl).1
            have hcard_le : ((witnessedPathLengthsIn G y (2 * d)).card : ℝ) ≤
                ((leafToLeafPathLengths G).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub_len
            have hL_pos_r : (0 : ℝ) < ((treeLeaves G).card : ℝ) := by exact_mod_cast hL_pos_nat
            have halg : ((1 - ((Δ - 1 : ℝ) ^ 2)⁻¹) * ((treeLeaves G).card : ℝ)) / (Δ : ℝ) =
                ((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) / (Δ - 1 : ℝ) ^ 2 := by
              field_simp; ring
            have hfrac_le : ((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) / (Δ - 1 : ℝ) ^ 2 ≤
                (X.card : ℝ) / (Δ : ℝ) := by
              rw [← halg]
              exact div_le_div_of_nonneg_right hX_small hΔ_pos.le
            have hlog_eq : Real.logb (Δ - 1 : ℝ)
                (((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) / (Δ - 1 : ℝ) ^ 2) + 2 =
                Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) := by
              rw [Real.logb_div (mul_pos hΔ2_pos hL_pos_r).ne' (pow_pos hb_pos 2).ne',
                Real.logb_pow, Real.logb_self_eq_one hb_gt1]
              ring
            have hlog_le : Real.logb (Δ - 1 : ℝ)
                (((Δ - 2 : ℝ) * ((treeLeaves G).card : ℝ)) / (Δ - 1 : ℝ) ^ 2) ≤
                Real.logb (Δ - 1 : ℝ) ((X.card : ℝ) / (Δ : ℝ)) :=
              Real.logb_le_logb_of_le hb_gt1
                (div_pos (mul_pos hΔ2_pos hL_pos_r) (pow_pos hb_pos 2)) hfrac_le
            linarith

/-- **Theorem `\label{anylengths}`** (exact-maximum-degree form): every finite tree `T` with
maximum degree `Δ ≥ 3` has at least `log_{Δ - 1}((Δ - 2) * |L(T)|)` distinct leaf-to-leaf path
lengths. -/
theorem logb_le_card_leafToLeafPathLengths_of_maxDegree_eq
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {Δ : ℕ} (hΔ : 3 ≤ Δ) (hmax : T.maxDegree = Δ) :
    Real.logb (Δ - 1 : ℝ) ((Δ - 2 : ℝ) * ((treeLeaves T).card : ℝ)) ≤
      ((leafToLeafPathLengths T).card : ℝ) :=
  logb_le_card_leafToLeafPathLengths hT hΔ fun v ↦ hmax ▸ T.degree_le_maxDegree v

end MainUnrestrictedBound

/-! ### 4. Conjecture `\label{conj:anylengths}` and Diameter Bound for 1--3 Trees -/

section OneThreeTreeCorollaries

/-- **Resolution of Conjecture `\label{conj:anylengths}`** (Narins–Pokrovskiy–Szabó, Conjecture
6.3, corrected version): every finite 1--3 tree on `n` vertices contains leaf-to-leaf paths of at
least `log₂(n + 2) - 1` distinct lengths. -/
theorem IsOneThreeTree.logb_le_card_leafToLeafPathLengths
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsOneThreeTree T) :
    Real.logb 2 (Fintype.card V + 2 : ℝ) - 1 ≤ ((leafToLeafPathLengths T).card : ℝ) := by
  have hmain := Papers.arxiv_2504_11656.logb_le_card_leafToLeafPathLengths hT.isTree
    (Δ := 3) (by decide) hT.degree_le_three
  push_cast at hmain
  have hleaf : 2 * (treeLeaves T).card = Fintype.card V + 2 :=
    hT.two_mul_card_treeLeaves_eq_card_add_two
  have hleaf_r : ((treeLeaves T).card : ℝ) = ((Fintype.card V : ℝ) + 2) / 2 := by
    have h1 : (2 : ℝ) * ((treeLeaves T).card : ℝ) = (Fintype.card V : ℝ) + 2 := by
      exact_mod_cast hleaf
    linarith
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) + 2 := by positivity
  have hlog : Real.logb (3 - 1 : ℝ) ((3 - 2 : ℝ) * ((treeLeaves T).card : ℝ)) =
      Real.logb 2 (Fintype.card V + 2 : ℝ) - 1 := by
    rw [show (3 - 1 : ℝ) = 2 by norm_num, show (3 - 2 : ℝ) = 1 by norm_num, one_mul, hleaf_r,
      Real.logb_div hpos.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.logb_self_eq_one (by norm_num)]
  rwa [hlog] at hmain

/-- **Diameter lower bound for 1--3 trees** (`main.tex` line 189): every finite 1--3 tree on `n`
vertices has two vertices at distance at least `log₂ n - 2`. -/
theorem IsOneThreeTree.exists_dist_ge_logb_sub_two
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsOneThreeTree T) :
    ∃ u v : V, Real.logb 2 (Fintype.card V : ℝ) - 2 ≤ (T.dist u v : ℝ) := by
  have hne : (leafToLeafPathLengths T).Nonempty :=
    ⟨0, zero_mem_leafToLeafPathLengths (nonempty_treeLeaves_of_isTree hT.isTree)⟩
  let M : ℕ := (leafToLeafPathLengths T).max' hne
  have hM_mem : M ∈ (leafToLeafPathLengths T) := Finset.max'_mem _ hne
  have hsub : (leafToLeafPathLengths T) ⊆ Finset.range (M + 1) := fun l hl ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ l hl))
  have hcard_le : (leafToLeafPathLengths T).card ≤ M + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hcard_le_r : ((leafToLeafPathLengths T).card : ℝ) ≤ (M : ℝ) + 1 := by
    exact_mod_cast hcard_le
  have hlog_card := hT.logb_le_card_leafToLeafPathLengths
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have := hT.two_le_card
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hlog_mono : Real.logb 2 (Fintype.card V : ℝ) ≤ Real.logb 2 (Fintype.card V + 2 : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hn_pos (by linarith)
  obtain ⟨u, -, v, -, huv⟩ := (mem_leafToLeafPathLengths_iff_dist hT.isTree).mp hM_mem
  refine ⟨u, v, ?_⟩
  rw [huv]
  linarith

/-- **Path-length lower bound for 1--3 trees** (`main.tex` line 189): every finite 1--3 tree on `n`
vertices contains a simple path of length at least `log₂ n - 2`. -/
theorem IsOneThreeTree.exists_path_length_ge_logb_sub_two
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsOneThreeTree T) :
    ∃ u v : V, ∃ p : T.Walk u v, p.IsPath ∧
      Real.logb 2 (Fintype.card V : ℝ) - 2 ≤ (p.length : ℝ) := by
  obtain ⟨u, v, huv⟩ := hT.exists_dist_ge_logb_sub_two
  exact ⟨u, v, hT.isTree.uniquePath u v, hT.isTree.uniquePath_isPath u v,
    by rwa [hT.isTree.uniquePath_length_eq_dist u v]⟩

end OneThreeTreeCorollaries

end Papers.arxiv_2504_11656
