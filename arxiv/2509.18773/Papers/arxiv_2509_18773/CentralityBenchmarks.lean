/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enide Andrade, Geir Dahl, "Doubly
   Stochastic Matrices and Modified Laplacian Matrices of Graphs", arXiv:2509.18773 (v1),
   https://arxiv.org/abs/2509.18773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18773.TreeAlgorithm

/-!
# Centrality Benchmark Tree and Degree-Three Double-Star Witness

This module formalizes the `10`-vertex centrality benchmark tree of Figure 5 and the `6`-vertex
degree-`3` double-star sharpness witness for Corollary 4.4 from Section 4 of Enide Andrade and Geir
Dahl, *Doubly Stochastic Matrices and Modified Laplacian Matrices of Graphs* (`arXiv:2509.18773v1`):

- **Example 9 (Figure 5 / `\label{ex:tree_dist_bii}`)**: The `10`-vertex centrality benchmark tree
  `fig5Tree`, proof that it is a tree (`isTree_fig5Tree`), exact diagonal entries
  `b_{33} = 48 / 137` and `b_{44} = 95 / 274` (in `1`-indexed paper notation), and strict
  remoteness ranking proving vertex `3` ($v_4$) is the unique least remote vertex and vertex `2`
  ($v_3$) is strictly second least remote.
- **Corollary 4.4 sharpness witness**: A `6`-vertex degree-`3` double
  star `doubleStarTree` witnessing `IsDegreeThreeTree`, achieving equality in the `etaHat` lower
  bound (`3 / 16`) and strictly violating the bound if `etaHat` were replaced by `etaTilde`
  (`3 / 16 < 1 / 5`).

## Source correspondence

- `DoublyStoch_ModLaplacianGraphs_V1.tex`:
  - Sec. 4, Example 9 (Figure 5): `fig5Tree`,
    `isTree_fig5Tree`, `doublyStochMatrix_fig5Tree_three_three`,
    `doublyStochMatrix_fig5Tree_two_two`, `doublyStochMatrix_fig5Tree_three_lt_diag`,
    `doublyStochMatrix_fig5Tree_two_lt_diag`, `modLapRemoteness_fig5Tree_three_lt`,
    `modLapRemoteness_fig5Tree_two_lt`.
  - Sec. 4, Corollary 4.4: `doubleStarTree`,
    `isDegreeThreeTree_doubleStarTree`, `doublyStochMatrix_doubleStarTree_zero_two_eq_etaHat`,
    `doublyStochMatrix_doubleStarTree_zero_two_lt_etaTilde`.
-/

public section

namespace Papers.arxiv_2509_18773

open Finset Matrix SimpleGraph

/-! ### Centrality benchmark tree of Figure 5 (`10` vertices, Example 9) -/

section Fig5Tree

/-- Vertex type of the `10`-vertex centrality benchmark tree of Figure 5 (`0`-indexed
vertices `0..9` corresponding to `1`-indexed labels `1..10`). -/
structure Fig5Vert : Type where
  /-- Underlying `Fin 10` index of a Figure 5 vertex. -/
  val : Fin 10
  deriving DecidableEq

/-- Extensionality for `Fig5Vert`. -/
@[ext]
theorem Fig5Vert.ext {a b : Fig5Vert} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- Numeric literal `OfNat` instances on `Fig5Vert` (`0..9`). -/
@[reducible] instance instOfNatFig5Vert0 : OfNat Fig5Vert 0 := ⟨⟨0⟩⟩
@[reducible] instance instOfNatFig5Vert1 : OfNat Fig5Vert 1 := ⟨⟨1⟩⟩
@[reducible] instance instOfNatFig5Vert2 : OfNat Fig5Vert 2 := ⟨⟨2⟩⟩
@[reducible] instance instOfNatFig5Vert3 : OfNat Fig5Vert 3 := ⟨⟨3⟩⟩
@[reducible] instance instOfNatFig5Vert4 : OfNat Fig5Vert 4 := ⟨⟨4⟩⟩
@[reducible] instance instOfNatFig5Vert5 : OfNat Fig5Vert 5 := ⟨⟨5⟩⟩
@[reducible] instance instOfNatFig5Vert6 : OfNat Fig5Vert 6 := ⟨⟨6⟩⟩
@[reducible] instance instOfNatFig5Vert7 : OfNat Fig5Vert 7 := ⟨⟨7⟩⟩
@[reducible] instance instOfNatFig5Vert8 : OfNat Fig5Vert 8 := ⟨⟨8⟩⟩
@[reducible] instance instOfNatFig5Vert9 : OfNat Fig5Vert 9 := ⟨⟨9⟩⟩

/-- Finite type instance on `Fig5Vert`, marked `@[irreducible]` so kernel/meta reduction
does not expand `10!` determinant permutations when reducing inequalities on `ℝ`. -/
@[irreducible]
instance instFintypeFig5Vert : Fintype Fig5Vert :=
  Fintype.ofEquiv (Fin 10) ⟨Fig5Vert.mk, Fig5Vert.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private lemma card_fig5Vert : Fintype.card Fig5Vert = 10 := by
  rw [Fintype.card_congr ⟨Fig5Vert.val, Fig5Vert.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_fin]

private lemma sum_fig5Vert {α : Type*} [AddCommMonoid α] (f : Fig5Vert → α) :
    ∑ v : Fig5Vert, f v = ∑ i : Fin 10, f ⟨i⟩ :=
  Fintype.sum_equiv ⟨Fig5Vert.val, Fig5Vert.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
    f (fun i ↦ f ⟨i⟩) (fun _ ↦ rfl)

private lemma fig5Vert_eq_iff (a b : Fig5Vert) : a = b ↔ a.val = b.val :=
  ⟨fun h ↦ h ▸ rfl, Fig5Vert.ext⟩

@[simp] private lemma fig5Vert_val_0 : (0 : Fig5Vert).val = 0 := rfl
@[simp] private lemma fig5Vert_val_1 : (1 : Fig5Vert).val = 1 := rfl
@[simp] private lemma fig5Vert_val_2 : (2 : Fig5Vert).val = 2 := rfl
@[simp] private lemma fig5Vert_val_3 : (3 : Fig5Vert).val = 3 := rfl
@[simp] private lemma fig5Vert_val_4 : (4 : Fig5Vert).val = 4 := rfl
@[simp] private lemma fig5Vert_val_5 : (5 : Fig5Vert).val = 5 := rfl
@[simp] private lemma fig5Vert_val_6 : (6 : Fig5Vert).val = 6 := rfl
@[simp] private lemma fig5Vert_val_7 : (7 : Fig5Vert).val = 7 := rfl
@[simp] private lemma fig5Vert_val_8 : (8 : Fig5Vert).val = 8 := rfl
@[simp] private lemma fig5Vert_val_9 : (9 : Fig5Vert).val = 9 := rfl

private lemma fig5Vert_cases (u : Fig5Vert) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨
    u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by
  rcases u with ⟨u⟩
  fin_cases u <;> simp [fig5Vert_eq_iff]

/-- The `10`-vertex tree of Figure 5 (`0`-indexed vertices `0..9` corresponding to `1`-indexed
labels `1..10`), with undirected edges
`{0, 1}, {0, 7}, {0, 2}, {2, 5}, {2, 3}, {3, 4}, {4, 6}, {3, 8}, {8, 9}`. -/
def fig5Tree : SimpleGraph Fig5Vert where
  Adj u v :=
    ((u.val == 0 && (v.val == 1 || v.val == 7 || v.val == 2)) ||
     (u.val == 1 && v.val == 0) ||
     (u.val == 2 && (v.val == 0 || v.val == 5 || v.val == 3)) ||
     (u.val == 3 && (v.val == 2 || v.val == 4 || v.val == 8)) ||
     (u.val == 4 && (v.val == 3 || v.val == 6)) ||
     (u.val == 5 && v.val == 2) ||
     (u.val == 6 && v.val == 4) ||
     (u.val == 7 && v.val == 0) ||
     (u.val == 8 && (v.val == 3 || v.val == 9)) ||
     (u.val == 9 && v.val == 8)) = true
  symm := ⟨by rintro ⟨u⟩ ⟨v⟩; revert u v; decide⟩
  loopless := ⟨by rintro ⟨u⟩; revert u; decide⟩

/-- Decidable adjacency on `fig5Tree`. -/
instance instDecidableRelFig5TreeAdj : DecidableRel fig5Tree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    ((u.val == 0 && (v.val == 1 || v.val == 7 || v.val == 2)) ||
     (u.val == 1 && v.val == 0) ||
     (u.val == 2 && (v.val == 0 || v.val == 5 || v.val == 3)) ||
     (u.val == 3 && (v.val == 2 || v.val == 4 || v.val == 8)) ||
     (u.val == 4 && (v.val == 3 || v.val == 6)) ||
     (u.val == 5 && v.val == 2) ||
     (u.val == 6 && v.val == 4) ||
     (u.val == 7 && v.val == 0) ||
     (u.val == 8 && (v.val == 3 || v.val == 9)) ||
     (u.val == 9 && v.val == 8)) = true))

private lemma neighborFinset_fig5Tree :
    fig5Tree.neighborFinset 0 = {1, 2, 7} ∧
    fig5Tree.neighborFinset 1 = {0} ∧
    fig5Tree.neighborFinset 2 = {0, 3, 5} ∧
    fig5Tree.neighborFinset 3 = {2, 4, 8} ∧
    fig5Tree.neighborFinset 4 = {3, 6} ∧
    fig5Tree.neighborFinset 5 = {2} ∧
    fig5Tree.neighborFinset 6 = {4} ∧
    fig5Tree.neighborFinset 7 = {0} ∧
    fig5Tree.neighborFinset 8 = {3, 9} ∧
    fig5Tree.neighborFinset 9 = {8} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext x
     simp only [mem_neighborFinset, mem_insert, mem_singleton, fig5Vert_eq_iff, Fin.ext_iff]
     rcases fig5Vert_cases x with
       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private lemma degree_fig5Tree (u : Fig5Vert) :
    fig5Tree.degree u = ![3, 1, 3, 3, 2, 1, 1, 1, 2, 1] u.val := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := neighborFinset_fig5Tree
  rw [← card_neighborFinset_eq_degree]
  rcases fig5Vert_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [h0, fig5Vert_eq_iff]
  · simp [h1]
  · simp [h2, fig5Vert_eq_iff]
  · simp [h3, fig5Vert_eq_iff]
  · simp [h4, fig5Vert_eq_iff]
  · simp [h5]
  · simp [h6]
  · simp [h7]
  · simp [h8, fig5Vert_eq_iff]
  · simp [h9]

/-- `fig5Tree` is a tree. -/
theorem isTree_fig5Tree : fig5Tree.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ v : Fig5Vert, fig5Tree.Reachable 0 v := by
    have h02 : fig5Tree.Reachable 0 2 := Adj.reachable (by decide)
    have h03 : fig5Tree.Reachable 0 3 := h02.trans (Adj.reachable (by decide))
    have h04 : fig5Tree.Reachable 0 4 := h03.trans (Adj.reachable (by decide))
    have h08 : fig5Tree.Reachable 0 8 := h03.trans (Adj.reachable (by decide))
    intro v
    rcases fig5Vert_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact h02
    · exact h03
    · exact h04
    · exact h02.trans (Adj.reachable (by decide))
    · exact h04.trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact h08
    · exact h08.trans (Adj.reachable (by decide))
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  have hhand := fig5Tree.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fig5Vert, fig5Tree.degree v = 18 := by
    rw [sum_fig5Vert]
    simp_rw [degree_fig5Tree]
    decide
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, fig5Tree.card_edgeSet, card_fig5Vert]
  omega

private lemma doublyStochMatrix_fig5Tree_col_three :
    (fun u : Fig5Vert ↦ fig5Tree.doublyStochMatrix u 3) =
      fun u ↦ ((1 / 274 : ℝ) • ![10, 5, 30, 95, 38, 15, 19, 5, 38, 19]) u.val := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := neighborFinset_fig5Tree
  symm
  rw [← fig5Tree.modLapMatrix_mulVec_eq_single_iff]
  ext k
  rw [fig5Tree.modLapMatrix_mulVec_apply, degree_fig5Tree k]
  rcases fig5Vert_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [h0, fig5Vert_eq_iff]; norm_num
  · simp [h1, fig5Vert_eq_iff]; norm_num
  · simp [h2, fig5Vert_eq_iff]; norm_num
  · simp [h3, fig5Vert_eq_iff]; norm_num
  · simp [h4, fig5Vert_eq_iff]; norm_num
  · simp [h5, fig5Vert_eq_iff]; norm_num
  · simp [h6, fig5Vert_eq_iff]; norm_num
  · simp [h7, fig5Vert_eq_iff]; norm_num
  · simp [h8, fig5Vert_eq_iff]; norm_num
  · simp [h9, fig5Vert_eq_iff]; norm_num

private lemma doublyStochMatrix_fig5Tree_col_two :
    (fun u : Fig5Vert ↦ fig5Tree.doublyStochMatrix u 2) =
      fun u ↦ ((1 / 137 : ℝ) • ![16, 8, 48, 15, 6, 24, 3, 8, 6, 3]) u.val := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := neighborFinset_fig5Tree
  symm
  rw [← fig5Tree.modLapMatrix_mulVec_eq_single_iff]
  ext k
  rw [fig5Tree.modLapMatrix_mulVec_apply, degree_fig5Tree k]
  rcases fig5Vert_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [h0, fig5Vert_eq_iff]; norm_num
  · simp [h1, fig5Vert_eq_iff]; norm_num
  · simp [h2, fig5Vert_eq_iff]; norm_num
  · simp [h3, fig5Vert_eq_iff]; norm_num
  · simp [h4, fig5Vert_eq_iff]; norm_num
  · simp [h5, fig5Vert_eq_iff]; norm_num
  · simp [h6, fig5Vert_eq_iff]; norm_num
  · simp [h7, fig5Vert_eq_iff]; norm_num
  · simp [h8, fig5Vert_eq_iff]; norm_num
  · simp [h9, fig5Vert_eq_iff]; norm_num

/-- Exact `(3, 3)` diagonal entry ($b_{44}$ in `1`-indexed notation) of
`fig5Tree.doublyStochMatrix`. -/
theorem doublyStochMatrix_fig5Tree_three_three :
    fig5Tree.doublyStochMatrix 3 3 = 95 / 274 := by
  have h : fig5Tree.doublyStochMatrix 3 3 = (1 / 274 : ℝ) * 95 := by
    simpa using congrFun doublyStochMatrix_fig5Tree_col_three 3
  norm_num at h ⊢
  exact h

/-- Exact `(2, 2)` diagonal entry ($b_{33}$ in `1`-indexed notation) of
`fig5Tree.doublyStochMatrix`. -/
theorem doublyStochMatrix_fig5Tree_two_two :
    fig5Tree.doublyStochMatrix 2 2 = 48 / 137 := by
  have h : fig5Tree.doublyStochMatrix 2 2 = (1 / 137 : ℝ) * 48 := by
    simpa using congrFun doublyStochMatrix_fig5Tree_col_two 2
  norm_num at h ⊢
  exact h

private lemma doublyStochMatrix_diag_ge_half_of_singleton_nb {u p : Fig5Vert}
    (hnb : fig5Tree.neighborFinset u = {p}) :
    (1 / 2 : ℝ) ≤ fig5Tree.doublyStochMatrix u u := by
  have hlap := fig5Tree.doublyStochMatrix_laplace_eq u u
  have hdeg : fig5Tree.degree u = 1 := by rw [← card_neighborFinset_eq_degree, hnb]; rfl
  rw [hdeg, Nat.cast_one, hnb, sum_singleton, ite_eq_left rfl] at hlap
  have hnonneg := fig5Tree.doublyStochMatrix_nonneg u p
  linarith

private lemma doublyStochMatrix_diag_ge_two_fifths_of_pendant_nb {v p u : Fig5Vert}
    (hpu : p ≠ u) (hvu : v ≠ u) (hnb_v : fig5Tree.neighborFinset v = {p, u})
    (hnb_u : fig5Tree.neighborFinset u = {v}) :
    (2 / 5 : ℝ) ≤ fig5Tree.doublyStochMatrix v v := by
  have hlap_vu := fig5Tree.doublyStochMatrix_laplace_eq v u
  have hdeg_u : fig5Tree.degree u = 1 := by rw [← card_neighborFinset_eq_degree, hnb_u]; rfl
  rw [hdeg_u, Nat.cast_one, hnb_u, sum_singleton, ite_eq_right hvu] at hlap_vu
  have hlap_vv := fig5Tree.doublyStochMatrix_laplace_eq v v
  have hdeg_v : fig5Tree.degree v = 2 := by
    rw [← card_neighborFinset_eq_degree, hnb_v, card_pair hpu]
  rw [hdeg_v, Nat.cast_ofNat, hnb_v, sum_pair hpu, ite_eq_left rfl] at hlap_vv
  have hnonneg := fig5Tree.doublyStochMatrix_nonneg v p
  linarith

private lemma doublyStochMatrix_fig5Tree_zero_zero :
    fig5Tree.doublyStochMatrix 0 0 = 51 / 137 := by
  obtain ⟨h0, h1, -, -, -, -, -, h7, -, -⟩ := neighborFinset_fig5Tree
  have hlap01 := fig5Tree.doublyStochMatrix_laplace_eq 0 1
  have hlap07 := fig5Tree.doublyStochMatrix_laplace_eq 0 7
  have hlap00 := fig5Tree.doublyStochMatrix_laplace_eq 0 0
  rw [degree_fig5Tree 1, h1, sum_singleton, ite_eq_right (by decide)] at hlap01
  rw [degree_fig5Tree 7, h7, sum_singleton, ite_eq_right (by decide)] at hlap07
  rw [degree_fig5Tree 0, h0, ite_eq_left rfl] at hlap00
  have hsum0 :
      ∑ w ∈ ({1, 2, 7} : Finset Fig5Vert), fig5Tree.doublyStochMatrix 0 w =
        fig5Tree.doublyStochMatrix 0 1 + fig5Tree.doublyStochMatrix 0 2 +
          fig5Tree.doublyStochMatrix 0 7 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, ← add_assoc]
  rw [hsum0] at hlap00
  have hb02 : fig5Tree.doublyStochMatrix 0 2 = (1 / 137 : ℝ) * 16 := by
    simpa using congrFun doublyStochMatrix_fig5Tree_col_two 0
  simp at hlap01 hlap07 hlap00
  norm_num at hlap01 hlap07 hlap00 hb02
  linarith

/-- Vertex `3` ($v_4$) is the unique strict minimizer of the diagonal of
`fig5Tree.doublyStochMatrix`. -/
theorem doublyStochMatrix_fig5Tree_three_lt_diag {i : Fig5Vert} (hi : i ≠ 3) :
    fig5Tree.doublyStochMatrix 3 3 < fig5Tree.doublyStochMatrix i i := by
  obtain ⟨-, h1, -, -, h4, h5, h6, h7, h8, h9⟩ := neighborFinset_fig5Tree
  rw [doublyStochMatrix_fig5Tree_three_three]
  rcases fig5Vert_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [doublyStochMatrix_fig5Tree_zero_zero]; norm_num
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h1]
  · rw [doublyStochMatrix_fig5Tree_two_two]; norm_num
  · exact absurd rfl hi
  · linarith [doublyStochMatrix_diag_ge_two_fifths_of_pendant_nb (by decide) (by decide) h4 h6]
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h5]
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h6]
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h7]
  · linarith [doublyStochMatrix_diag_ge_two_fifths_of_pendant_nb (by decide) (by decide) h8 h9]
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h9]

/-- Vertex `2` ($v_3$) achieves the unique strictly second-smallest diagonal entry of
`fig5Tree.doublyStochMatrix`. -/
theorem doublyStochMatrix_fig5Tree_two_lt_diag {i : Fig5Vert} (hi3 : i ≠ 3) (hi2 : i ≠ 2) :
    fig5Tree.doublyStochMatrix 2 2 < fig5Tree.doublyStochMatrix i i := by
  obtain ⟨-, h1, -, -, h4, h5, h6, h7, h8, h9⟩ := neighborFinset_fig5Tree
  rw [doublyStochMatrix_fig5Tree_two_two]
  rcases fig5Vert_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [doublyStochMatrix_fig5Tree_zero_zero]; norm_num
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h1]
  · exact absurd rfl hi2
  · exact absurd rfl hi3
  · linarith [doublyStochMatrix_diag_ge_two_fifths_of_pendant_nb (by decide) (by decide) h4 h6]
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h5]
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h6]
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h7]
  · linarith [doublyStochMatrix_diag_ge_two_fifths_of_pendant_nb (by decide) (by decide) h8 h9]
  · linarith [doublyStochMatrix_diag_ge_half_of_singleton_nb h9]

/-- Vertex `3` ($v_4$) is the unique least remote vertex of `fig5Tree`. -/
theorem modLapRemoteness_fig5Tree_three_lt {i : Fig5Vert} (hi : i ≠ 3) :
    fig5Tree.modLapRemoteness 3 < fig5Tree.modLapRemoteness i :=
  (lt_iff_lt_of_le_iff_le (fig5Tree.modLapRemoteness_le_iff i 3)).mpr
    (doublyStochMatrix_fig5Tree_three_lt_diag hi)

/-- Vertex `2` ($v_3$) has strictly smaller remoteness than every vertex of `fig5Tree`
other than `3` and `2`. -/
theorem modLapRemoteness_fig5Tree_two_lt {i : Fig5Vert} (hi3 : i ≠ 3) (hi2 : i ≠ 2) :
    fig5Tree.modLapRemoteness 2 < fig5Tree.modLapRemoteness i :=
  (lt_iff_lt_of_le_iff_le (fig5Tree.modLapRemoteness_le_iff i 2)).mpr
    (doublyStochMatrix_fig5Tree_two_lt_diag hi3 hi2)

end Fig5Tree

/-! ### Degree-`3` double-star sharpness and Corollary 4.4 witness -/

section DoubleStarTree

/-- Vertex type of the `6`-vertex degree-`3` double-star sharpness witness (`0`-indexed
vertices `0..5`). -/
structure DoubleStarVert : Type where
  /-- Underlying `Fin 6` index of a double-star vertex. -/
  val : Fin 6
  deriving DecidableEq

/-- Extensionality for `DoubleStarVert`. -/
@[ext]
theorem DoubleStarVert.ext {a b : DoubleStarVert} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- Numeric literal `OfNat` instances on `DoubleStarVert` (`0..5`). -/
@[reducible] instance instOfNatDoubleStarVert0 : OfNat DoubleStarVert 0 := ⟨⟨0⟩⟩
@[reducible] instance instOfNatDoubleStarVert1 : OfNat DoubleStarVert 1 := ⟨⟨1⟩⟩
@[reducible] instance instOfNatDoubleStarVert2 : OfNat DoubleStarVert 2 := ⟨⟨2⟩⟩
@[reducible] instance instOfNatDoubleStarVert3 : OfNat DoubleStarVert 3 := ⟨⟨3⟩⟩
@[reducible] instance instOfNatDoubleStarVert4 : OfNat DoubleStarVert 4 := ⟨⟨4⟩⟩
@[reducible] instance instOfNatDoubleStarVert5 : OfNat DoubleStarVert 5 := ⟨⟨5⟩⟩

/-- Finite type instance on `DoubleStarVert`, marked `@[irreducible]` so kernel/meta reduction
does not expand `6!` determinant permutations when reducing inequalities on `ℝ`. -/
@[irreducible]
instance instFintypeDoubleStarVert : Fintype DoubleStarVert :=
  Fintype.ofEquiv (Fin 6) ⟨DoubleStarVert.mk, DoubleStarVert.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private lemma card_doubleStarVert : Fintype.card DoubleStarVert = 6 := by
  rw [Fintype.card_congr ⟨DoubleStarVert.val, DoubleStarVert.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_fin]

private lemma sum_doubleStarVert {α : Type*} [AddCommMonoid α] (f : DoubleStarVert → α) :
    ∑ v : DoubleStarVert, f v = ∑ i : Fin 6, f ⟨i⟩ :=
  Fintype.sum_equiv ⟨DoubleStarVert.val, DoubleStarVert.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
    f (fun i ↦ f ⟨i⟩) (fun _ ↦ rfl)

private lemma doubleStarVert_eq_iff (a b : DoubleStarVert) : a = b ↔ a.val = b.val :=
  ⟨fun h ↦ h ▸ rfl, DoubleStarVert.ext⟩

@[simp] private lemma doubleStarVert_val_0 : (0 : DoubleStarVert).val = 0 := rfl
@[simp] private lemma doubleStarVert_val_1 : (1 : DoubleStarVert).val = 1 := rfl
@[simp] private lemma doubleStarVert_val_2 : (2 : DoubleStarVert).val = 2 := rfl
@[simp] private lemma doubleStarVert_val_3 : (3 : DoubleStarVert).val = 3 := rfl
@[simp] private lemma doubleStarVert_val_4 : (4 : DoubleStarVert).val = 4 := rfl
@[simp] private lemma doubleStarVert_val_5 : (5 : DoubleStarVert).val = 5 := rfl

private lemma doubleStarVert_cases (u : DoubleStarVert) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by
  rcases u with ⟨u⟩
  fin_cases u <;> simp [doubleStarVert_eq_iff]

/-- The `6`-vertex degree-`3` double-star tree with undirected edges
`{0, 1}, {0, 2}, {0, 3}, {1, 4}, {1, 5}`. -/
def doubleStarTree : SimpleGraph DoubleStarVert where
  Adj u v :=
    ((u.val == 0 && (v.val == 1 || v.val == 2 || v.val == 3)) ||
     (u.val == 1 && (v.val == 0 || v.val == 4 || v.val == 5)) ||
     ((u.val == 2 || u.val == 3) && v.val == 0) ||
     ((u.val == 4 || u.val == 5) && v.val == 1)) = true
  symm := ⟨by rintro ⟨u⟩ ⟨v⟩; revert u v; decide⟩
  loopless := ⟨by rintro ⟨u⟩; revert u; decide⟩

/-- Decidable adjacency on `doubleStarTree`. -/
instance instDecidableRelDoubleStarTreeAdj : DecidableRel doubleStarTree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    ((u.val == 0 && (v.val == 1 || v.val == 2 || v.val == 3)) ||
     (u.val == 1 && (v.val == 0 || v.val == 4 || v.val == 5)) ||
     ((u.val == 2 || u.val == 3) && v.val == 0) ||
     ((u.val == 4 || u.val == 5) && v.val == 1)) = true))

private lemma neighborFinset_doubleStarTree :
    doubleStarTree.neighborFinset 0 = {1, 2, 3} ∧
    doubleStarTree.neighborFinset 1 = {0, 4, 5} ∧
    doubleStarTree.neighborFinset 2 = {0} ∧
    doubleStarTree.neighborFinset 3 = {0} ∧
    doubleStarTree.neighborFinset 4 = {1} ∧
    doubleStarTree.neighborFinset 5 = {1} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext x
     simp only [mem_neighborFinset, mem_insert, mem_singleton, doubleStarVert_eq_iff, Fin.ext_iff]
     rcases doubleStarVert_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private lemma degree_doubleStarTree (u : DoubleStarVert) :
    doubleStarTree.degree u = ![3, 3, 1, 1, 1, 1] u.val := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := neighborFinset_doubleStarTree
  rw [← card_neighborFinset_eq_degree]
  rcases doubleStarVert_cases u with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [h0, doubleStarVert_eq_iff]
  · simp [h1, doubleStarVert_eq_iff]
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · simp [h5]

private lemma isTree_doubleStarTree : doubleStarTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ v : DoubleStarVert, doubleStarTree.Reachable 0 v := by
    have h01 : doubleStarTree.Reachable 0 1 := Adj.reachable (by decide)
    intro v
    rcases doubleStarVert_cases v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Reachable.rfl
    · exact h01
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact h01.trans (Adj.reachable (by decide))
    · exact h01.trans (Adj.reachable (by decide))
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  have hhand := doubleStarTree.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : DoubleStarVert, doubleStarTree.degree v = 10 := by
    rw [sum_doubleStarVert]
    simp_rw [degree_doubleStarTree]
    decide
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, doubleStarTree.card_edgeSet,
    card_doubleStarVert]
  omega

/-- `doubleStarTree` belongs to the degree-`3` tree class $\mathcal{T}^{(3)}_6$. -/
theorem isDegreeThreeTree_doubleStarTree : IsDegreeThreeTree doubleStarTree := by
  refine ⟨isTree_doubleStarTree, fun v hv ↦ ?_⟩
  rw [isPendant_iff] at hv
  rw [degree_doubleStarTree v] at hv ⊢
  rcases doubleStarVert_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma dist_doubleStarTree_zero (k : DoubleStarVert) :
    doubleStarTree.dist 0 k = ![0, 1, 1, 1, 2, 2] k.val := by
  have hconn := isTree_doubleStarTree.connected
  rcases doubleStarVert_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  · let w4 : doubleStarTree.Walk 0 4 :=
      Walk.cons (by decide : doubleStarTree.Adj 0 1)
        (Walk.cons (by decide : doubleStarTree.Adj 1 4) Walk.nil)
    have hle : doubleStarTree.dist 0 4 ≤ 2 := SimpleGraph.dist_le w4
    have hne0 : doubleStarTree.dist 0 4 ≠ 0 := by
      intro h; exact absurd (hconn.dist_eq_zero_iff.mp h) (by decide)
    have hne1 : doubleStarTree.dist 0 4 ≠ 1 := by
      intro h; exact absurd (SimpleGraph.dist_eq_one_iff_adj.mp h) (by decide)
    dsimp; omega
  · let w5 : doubleStarTree.Walk 0 5 :=
      Walk.cons (by decide : doubleStarTree.Adj 0 1)
        (Walk.cons (by decide : doubleStarTree.Adj 1 5) Walk.nil)
    have hle : doubleStarTree.dist 0 5 ≤ 2 := SimpleGraph.dist_le w5
    have hne0 : doubleStarTree.dist 0 5 ≠ 0 := by
      intro h; exact absurd (hconn.dist_eq_zero_iff.mp h) (by decide)
    have hne1 : doubleStarTree.dist 0 5 ≠ 1 := by
      intro h; exact absurd (SimpleGraph.dist_eq_one_iff_adj.mp h) (by decide)
    dsimp; omega

private lemma doublyStochMatrix_doubleStarTree_col_zero :
    (fun u : DoubleStarVert ↦ doubleStarTree.doublyStochMatrix u 0) =
      fun u ↦ ((1 / 16 : ℝ) • ![6, 2, 3, 3, 1, 1]) u.val := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := neighborFinset_doubleStarTree
  symm
  rw [← doubleStarTree.modLapMatrix_mulVec_eq_single_iff]
  ext k
  rw [doubleStarTree.modLapMatrix_mulVec_apply, degree_doubleStarTree k]
  rcases doubleStarVert_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [h0, doubleStarVert_eq_iff]; norm_num
  · simp [h1, doubleStarVert_eq_iff]; norm_num
  · simp [h2, doubleStarVert_eq_iff]; norm_num
  · simp [h3, doubleStarVert_eq_iff]; norm_num
  · simp [h4, doubleStarVert_eq_iff]; norm_num
  · simp [h5, doubleStarVert_eq_iff]; norm_num

/-- Exact `(0, 2)` entry of `doubleStarTree.doublyStochMatrix`: `3 / 16`. -/
theorem doublyStochMatrix_doubleStarTree_zero_two :
    doubleStarTree.doublyStochMatrix 0 2 = 3 / 16 := by
  rw [doubleStarTree.doublyStochMatrix_comm 0 2]
  have h : doubleStarTree.doublyStochMatrix 2 0 = (1 / 16 : ℝ) * 3 := by
    simpa using congrFun doublyStochMatrix_doubleStarTree_col_zero 2
  norm_num at h ⊢
  exact h

private lemma etaTilde_doubleStarTree_zero (k : DoubleStarVert) :
    etaTilde doubleStarTree 0 k = ![1, 1 / 4, 1 / 2, 1 / 2, 1 / 8, 1 / 8] k.val := by
  rw [etaTilde_def, dist_doubleStarTree_zero k]
  simp_rw [isPendant_iff, degree_doubleStarTree]
  rcases doubleStarVert_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma etaHat_doubleStarTree_zero (k : DoubleStarVert) :
    etaHat doubleStarTree 0 k = ![1, 1 / 3, 1 / 2, 1 / 2, 1 / 6, 1 / 6] k.val := by
  rw [etaHat_def, dist_doubleStarTree_zero k]
  simp_rw [isPendant_iff, degree_doubleStarTree]
  rcases doubleStarVert_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- On `doubleStarTree`, `b_{0,2} = 3 / 16` achieves exact equality in the Corollary 4.4 lower
bound with `etaHat` in the denominator. -/
theorem doublyStochMatrix_doubleStarTree_zero_two_eq_etaHat :
    doubleStarTree.doublyStochMatrix 0 2 =
      etaTilde doubleStarTree 0 2 *
        (1 + ∑ k ∈ Finset.univ.erase 0, etaHat doubleStarTree 0 k)⁻¹ := by
  have hsum :
      ∑ k ∈ Finset.univ.erase (0 : DoubleStarVert), etaHat doubleStarTree 0 k =
        (∑ k : DoubleStarVert, etaHat doubleStarTree 0 k) - etaHat doubleStarTree 0 0 :=
    Finset.sum_erase_eq_sub (Finset.mem_univ (0 : DoubleStarVert))
  rw [doublyStochMatrix_doubleStarTree_zero_two, hsum, sum_doubleStarVert, Fin.sum_univ_six]
  simp [etaTilde_doubleStarTree_zero, etaHat_doubleStarTree_zero]
  norm_num

/-- On `doubleStarTree`, replacing `etaHat` by `etaTilde` in the denominator of Corollary 4.4
yields `3 / 16 < 1 / 5`, proving that `\bar{\eta}` in Corollary 4.4 cannot be `\tilde{\eta}`. -/
theorem doublyStochMatrix_doubleStarTree_zero_two_lt_etaTilde :
    doubleStarTree.doublyStochMatrix 0 2 <
      etaTilde doubleStarTree 0 2 *
        (1 + ∑ k ∈ Finset.univ.erase 0, etaTilde doubleStarTree 0 k)⁻¹ := by
  have hsum :
      ∑ k ∈ Finset.univ.erase (0 : DoubleStarVert), etaTilde doubleStarTree 0 k =
        (∑ k : DoubleStarVert, etaTilde doubleStarTree 0 k) - etaTilde doubleStarTree 0 0 :=
    Finset.sum_erase_eq_sub (Finset.mem_univ (0 : DoubleStarVert))
  rw [doublyStochMatrix_doubleStarTree_zero_two, hsum, sum_doubleStarVert, Fin.sum_univ_six]
  simp [etaTilde_doubleStarTree_zero]
  norm_num

end DoubleStarTree

end Papers.arxiv_2509_18773
