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
# Closed-Form Tree Evaluations: Stars, Benchmark Tree, and Starlike Trees

This module formalizes the closed-form doubly stochastic inverse evaluations for star graphs, the
`6`-vertex benchmark tree of Figure 3, and general starlike trees from Section 4 of Enide Andrade
and Geir Dahl, *Doubly Stochastic Matrices and Modified Laplacian Matrices of Graphs*
(`arXiv:2509.18773v1`):

- **Example 6**: Closed-form entrywise formula for the doubly stochastic
  matrix $B_{S_n}$ of a star graph on any finite vertex type `V`
  (`doublyStochMatrix_starGraph_apply` and its center/leaf specializations).
- **Example 5 (Figure 3 / `\label{tree}`)**: The `6`-vertex tree `fig3Tree`, proof that it is a
  tree (`isTree_fig3Tree`), exact `6`-th column `(1 / 68) • ![6, 5, 5, 12, 10, 30]` of
  `fig3Tree.doublyStochMatrix`, and agreement with Algorithm $B_T$ (`algColumn_fig3Tree_five`).
- **Example 8 (Figure 4 / `\label{fig:starlike}`)**: General starlike trees $S(n_1, \dots, n_r)$
  (`StarlikeVert`, `starlikeTree`, `isTree_starlikeTree`), closed-form entries in the center column
  of `(starlikeTree n).doublyStochMatrix`, and the Figure 4 instance $S(3, 3, 4)$
  (`isTree_starlikeTree_fig4`).

## Source correspondence

- `DoublyStoch_ModLaplacianGraphs_V1.tex`:
  - Sec. 4, Example 5 (Figure 3): `fig3Tree`, `isTree_fig3Tree`,
    `doublyStochMatrix_fig3Tree_col_five`, `algColumn_fig3Tree_five`.
  - Sec. 4, Example 6: `doublyStochMatrix_starGraph_apply`,
    `doublyStochMatrix_starGraph_center_self`, `doublyStochMatrix_starGraph_ne_center_right`,
    `doublyStochMatrix_starGraph_ne_center_left`, `doublyStochMatrix_starGraph_diag_of_ne_center`,
    `doublyStochMatrix_starGraph_of_ne_center`.
  - Sec. 4, Example 8 (Figure 4): `StarlikeVert`, `starlikeTree`,
    `starlikeTree_def`, `isTree_starlikeTree`, `isTree_starlikeTree_fig4`,
    `doublyStochMatrix_starlikeTree_none_none`, `doublyStochMatrix_starlikeTree_branch_none`,
    `doublyStochMatrix_starlikeTree_leaf_none`.
-/

public section

namespace Papers.arxiv_2509_18773

open Finset Matrix SimpleGraph

/-! ### Closed-form inverse $B_{S_n}$ on star graphs (Example 6) -/

section StarGraphInverse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed-form `(u, v)`-entry of `(starGraph r).doublyStochMatrix` for any finite vertex type `V`
and center `r : V`. -/
theorem doublyStochMatrix_starGraph_apply (r u v : V) :
    (starGraph r).doublyStochMatrix u v =
      (if u = r then if v = r then 4 else 2
       else if v = r then 2
       else if u = v then (Fintype.card V : ℝ) + 2 else 1) /
        (2 * (Fintype.card V : ℝ) + 2) := by
  let n : ℝ := Fintype.card V
  let denom : ℝ := 2 * n + 2
  have hdenom : 0 < denom := by positivity
  let x : V → ℝ := fun w ↦
    (if w = r then if v = r then 4 else 2
     else if v = r then 2
     else if w = v then n + 2 else 1) / denom
  have hnb_center : (starGraph r).neighborFinset r = univ.erase r := by
    ext w; simp [mem_neighborFinset, eq_comm]
  have hnb_leaf : ∀ {w : V}, w ≠ r → (starGraph r).neighborFinset w = {r} := by
    intro w hwr; ext z; simp only [mem_neighborFinset, starGraph_adj, mem_singleton]; grind
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hsol : (starGraph r).modLapMatrix *ᵥ x = Pi.single v 1 := by
    ext k
    rw [(starGraph r).modLapMatrix_mulVec_apply x k]
    rcases eq_or_ne k r with rfl | hkr
    · have hdeg : ((starGraph k).degree k : ℝ) + 1 = n := by
        rw [degree_starGraph_center, Nat.cast_sub hcard_pos, Nat.cast_one]; dsimp [n]; ring
      rw [hdeg, hnb_center]
      rcases eq_or_ne v k with rfl | hvk
      · have hcongr : ∑ w ∈ univ.erase v, x w = ∑ _w ∈ univ.erase v, (2 / denom) :=
          sum_congr rfl fun w hw ↦ by simp [x, ne_of_mem_erase hw]
        rw [hcongr, sum_const, card_erase_of_mem (mem_univ v), card_univ, nsmul_eq_mul,
          Nat.cast_sub hcard_pos, Nat.cast_one, Pi.single_eq_same]
        have hxv : x v = 4 / denom := by simp [x]
        rw [hxv]
        have : n * (4 / denom) - (n - 1) * (2 / denom) = denom / denom := by dsimp [denom]; ring
        rw [this, div_self hdenom.ne']
      · have hv_mem : v ∈ univ.erase k := mem_erase.mpr ⟨hvk, mem_univ v⟩
        have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, k, hvk⟩
        have hcongr :
            ∑ w ∈ (univ.erase k).erase v, x w = ∑ _w ∈ (univ.erase k).erase v, (1 / denom) :=
          sum_congr rfl fun w hw ↦ by
            have hwv : w ≠ v := (mem_erase.mp hw).1
            have hwk : w ≠ k := (mem_erase.mp (mem_erase.mp hw).2).1
            simp [x, hwk, hvk, hwv]
        have hsum : ∑ w ∈ univ.erase k, x w = (n + 2) / denom + (n - 2) * (1 / denom) := by
          rw [← add_sum_erase _ _ hv_mem, hcongr, sum_const, card_erase_of_mem hv_mem,
            card_erase_of_mem (mem_univ k), card_univ, nsmul_eq_mul]
          have hsub2 : ((Fintype.card V - 1 - 1 : ℕ) : ℝ) = n - 2 := by
            change ((Fintype.card V - 2 : ℕ) : ℝ) = n - 2
            rw [Nat.cast_sub hcard2]; norm_num [n]
          rw [hsub2]; simp [x, hvk]
        have hxk : x k = 2 / denom := by simp [x, hvk]
        rw [hxk, hsum, Pi.single_eq_of_ne hvk.symm]; ring
    · rw [degree_starGraph_of_ne_center hkr, hnb_leaf hkr, sum_singleton, Nat.cast_one]
      have hxr : x r = (if v = r then 4 else 2) / denom := by simp [x]
      have hxk : x k = (if v = r then 2 else if k = v then n + 2 else 1) / denom := by
        simp [x, hkr]
      rw [hxk, hxr]
      rcases eq_or_ne v r with rfl | hvr
      · rw [Pi.single_eq_of_ne hkr]; simp only [↓reduceIte]; ring
      · simp only [hvr, ↓reduceIte]
        rcases eq_or_ne k v with rfl | hkv
        · simp only [↓reduceIte, Pi.single_eq_same]
          have : (1 + 1) * ((n + 2) / denom) - 2 / denom = denom / denom := by
            dsimp [denom]; ring
          rw [this, div_self hdenom.ne']
        · simp only [hkv, ↓reduceIte, Pi.single_eq_of_ne hkv]; ring
  exact (congrFun (((starGraph r).modLapMatrix_mulVec_eq_single_iff x v).mp hsol) u).symm

/-- Center diagonal entry `(starGraph r).doublyStochMatrix r r = 4 / (2 |V| + 2)`. -/
theorem doublyStochMatrix_starGraph_center_self (r : V) :
    (starGraph r).doublyStochMatrix r r = 4 / (2 * (Fintype.card V : ℝ) + 2) := by
  simp [doublyStochMatrix_starGraph_apply]

/-- Leaf-to-center entry `(starGraph r).doublyStochMatrix u r = 2 / (2 |V| + 2)` for `u ≠ r`. -/
theorem doublyStochMatrix_starGraph_ne_center_right {r u : V} (hu : u ≠ r) :
    (starGraph r).doublyStochMatrix u r = 2 / (2 * (Fintype.card V : ℝ) + 2) := by
  rw [doublyStochMatrix_starGraph_apply, ite_eq_right hu, ite_eq_left rfl]

/-- Center-to-leaf entry `(starGraph r).doublyStochMatrix r u = 2 / (2 |V| + 2)` for `u ≠ r`. -/
theorem doublyStochMatrix_starGraph_ne_center_left {r u : V} (hu : u ≠ r) :
    (starGraph r).doublyStochMatrix r u = 2 / (2 * (Fintype.card V : ℝ) + 2) := by
  rw [doublyStochMatrix_starGraph_apply, ite_eq_left rfl, ite_eq_right hu]

/-- Leaf diagonal entry `(starGraph r).doublyStochMatrix u u = (|V| + 2) / (2 |V| + 2)` for
`u ≠ r`. -/
theorem doublyStochMatrix_starGraph_diag_of_ne_center {r u : V} (hu : u ≠ r) :
    (starGraph r).doublyStochMatrix u u =
      ((Fintype.card V : ℝ) + 2) / (2 * (Fintype.card V : ℝ) + 2) := by
  rw [doublyStochMatrix_starGraph_apply, ite_eq_right hu, ite_eq_right hu, ite_eq_left rfl]

/-- Distinct-leaves off-diagonal entry `(starGraph r).doublyStochMatrix u v = 1 / (2 |V| + 2)` for
`u ≠ r`, `v ≠ r`, and `u ≠ v`. -/
theorem doublyStochMatrix_starGraph_of_ne_center {r u v : V} (hu : u ≠ r) (hv : v ≠ r)
    (huv : u ≠ v) :
    (starGraph r).doublyStochMatrix u v = 1 / (2 * (Fintype.card V : ℝ) + 2) := by
  rw [doublyStochMatrix_starGraph_apply, ite_eq_right hu, ite_eq_right hv, ite_eq_right huv]

end StarGraphInverse

/-! ### Benchmark tree of Figure 3 (`6` vertices, Example 5) -/

section Fig3Tree

/-- The `6`-vertex tree of Figure 3 (`0`-indexed vertices `0..5` corresponding to `1`-indexed
labels `1..6`), with undirected edges `{5, 4}, {5, 3}, {4, 1}, {4, 2}, {3, 0}`. -/
def fig3Tree : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u == 5 && (v == 4 || v == 3)) ||
     (u == 4 && (v == 5 || v == 1 || v == 2)) ||
     (u == 3 && (v == 5 || v == 0)) ||
     (u == 2 && v == 4) ||
     (u == 1 && v == 4) ||
     (u == 0 && v == 3)) = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency on `fig3Tree`. -/
instance instDecidableRelFig3TreeAdj : DecidableRel fig3Tree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    ((u == 5 && (v == 4 || v == 3)) ||
     (u == 4 && (v == 5 || v == 1 || v == 2)) ||
     (u == 3 && (v == 5 || v == 0)) ||
     (u == 2 && v == 4) ||
     (u == 1 && v == 4) ||
     (u == 0 && v == 3)) = true))

private lemma neighborFinset_fig3Tree :
    fig3Tree.neighborFinset 0 = {3} ∧
    fig3Tree.neighborFinset 1 = {4} ∧
    fig3Tree.neighborFinset 2 = {4} ∧
    fig3Tree.neighborFinset 3 = {0, 5} ∧
    fig3Tree.neighborFinset 4 = {1, 2, 5} ∧
    fig3Tree.neighborFinset 5 = {3, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext x; simp only [mem_neighborFinset]; fin_cases x <;> decide)

private lemma degree_fig3Tree (u : Fin 6) :
    fig3Tree.degree u = ![1, 1, 1, 2, 3, 2] u := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := neighborFinset_fig3Tree
  rw [← card_neighborFinset_eq_degree]
  fin_cases u <;> simp [h0, h1, h2, h3, h4, h5]

/-- `fig3Tree` is a tree. -/
theorem isTree_fig3Tree : fig3Tree.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ v : Fin 6, fig3Tree.Reachable 5 v := by
    have h54 : fig3Tree.Reachable 5 4 := Adj.reachable (by decide)
    have h53 : fig3Tree.Reachable 5 3 := Adj.reachable (by decide)
    intro v; fin_cases v
    · exact h53.trans (Adj.reachable (by decide))
    · exact h54.trans (Adj.reachable (by decide))
    · exact h54.trans (Adj.reachable (by decide))
    · exact h53
    · exact h54
    · exact Reachable.rfl
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  have hhand := fig3Tree.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin 6, fig3Tree.degree v = 10 := by
    simp_rw [degree_fig3Tree]; decide
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, fig3Tree.card_edgeSet, Fintype.card_fin]
  omega

/-- Exact `6`-th column (`i = 5`) of `fig3Tree.doublyStochMatrix`:
`(1 / 68) • ![6, 5, 5, 12, 10, 30]`. -/
theorem doublyStochMatrix_fig3Tree_col_five :
    (fun u ↦ fig3Tree.doublyStochMatrix u 5) = (1 / 68 : ℝ) • ![6, 5, 5, 12, 10, 30] := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := neighborFinset_fig3Tree
  symm
  rw [← fig3Tree.modLapMatrix_mulVec_eq_single_iff]
  ext k
  rw [fig3Tree.modLapMatrix_mulVec_apply, degree_fig3Tree k]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, h0]; norm_num
  · simp only [Fin.mk_one, Fin.isValue, h1]; norm_num
  · simp only [Fin.reduceFinMk, Fin.isValue, h2]; norm_num
  · simp only [Fin.reduceFinMk, Fin.isValue, h3]; norm_num
  · simp only [Fin.reduceFinMk, Fin.isValue, h4]; norm_num
  · simp only [Fin.reduceFinMk, Fin.isValue, h5]; norm_num

/-- Algorithm $B_T$ output on `fig3Tree` at root `5`: `(1 / 68) • ![6, 5, 5, 12, 10, 30]`. -/
theorem algColumn_fig3Tree_five :
    isTree_algColumn isTree_fig3Tree 5 = (1 / 68 : ℝ) • ![6, 5, 5, 12, 10, 30] := by
  ext k
  rw [isTree_algColumn_eq]
  exact congrFun doublyStochMatrix_fig3Tree_col_five k

/-- Entrywise evaluation of `algColumn_fig3Tree_five`. -/
@[simp]
theorem algColumn_fig3Tree_five_apply (k : Fin 6) :
    isTree_algColumn isTree_fig3Tree 5 k = (1 / 68 : ℝ) * ![6, 5, 5, 12, 10, 30] k := by
  rw [algColumn_fig3Tree_five]; rfl

end Fig3Tree

/-! ### Starlike trees $S(n_1, \dots, n_r)$ (Example 8) -/

section StarlikeTree

/-- Vertex carrier of the starlike tree $S(n_1, \dots, n_r)$: `none` represents the central vertex
`1`, `some ⟨i, none⟩` represents the `i`-th branch neighbor of `1`, and `some ⟨i, some l⟩`
represents the `l`-th pendant leaf attached to branch `i`. -/
abbrev StarlikeVert {r : ℕ} (n : Fin r → ℕ) : Type :=
  Option (Σ i : Fin r, Option (Fin (n i)))

private lemma starlikeBranch_injective {r : ℕ} (n : Fin r → ℕ) :
    Function.Injective (fun i : Fin r ↦ (some ⟨i, none⟩ : StarlikeVert n)) := by
  intro i j h; injection h with h'; exact (Sigma.mk.inj_iff.mp h').1

private lemma starlikeLeaf_injective {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    Function.Injective (fun l : Fin (n i) ↦ (some ⟨i, some l⟩ : StarlikeVert n)) := by
  intro l₁ l₂ h
  injection h with h'
  exact Option.some.inj (eq_of_heq (Sigma.mk.inj_iff.mp h').2)

/-- The starlike tree $S(n_1, \dots, n_r)$ obtained by joining the centers `some ⟨i, none⟩` of `r`
stars (with `n i` leaves `some ⟨i, some l⟩`) to an extra central vertex `none`. -/
def starlikeTree {r : ℕ} (n : Fin r → ℕ) : SimpleGraph (StarlikeVert n) where
  Adj x y :=
    match x, y with
    | none, some ⟨_, none⟩ => True
    | some ⟨_, none⟩, none => True
    | some ⟨i, none⟩, some ⟨j, some _⟩ => i = j
    | some ⟨j, some _⟩, some ⟨i, none⟩ => i = j
    | _, _ => False
  symm := ⟨fun x y ↦ by
    rcases x with _ | ⟨i, _ | l⟩ <;> rcases y with _ | ⟨j, _ | m⟩ <;> simp [eq_comm]⟩
  loopless := ⟨fun x ↦ by rcases x with _ | ⟨i, _ | l⟩ <;> simp⟩

/-- Definitional adjacency characterization of `starlikeTree`. -/
theorem starlikeTree_def {r : ℕ} (n : Fin r → ℕ) (x y : StarlikeVert n) :
    (starlikeTree n).Adj x y ↔
      match x, y with
      | none, some ⟨_, none⟩ => True
      | some ⟨_, none⟩, none => True
      | some ⟨i, none⟩, some ⟨j, some _⟩ => i = j
      | some ⟨j, some _⟩, some ⟨i, none⟩ => i = j
      | _, _ => False := Iff.rfl

/-- Applied adjacency characterization of `starlikeTree` for `simp` and `grind`. -/
@[simp, grind =]
theorem starlikeTree_adj_iff {r : ℕ} (n : Fin r → ℕ) (x y : StarlikeVert n) :
    (starlikeTree n).Adj x y ↔
      match x, y with
      | none, some ⟨_, none⟩ => True
      | some ⟨_, none⟩, none => True
      | some ⟨i, none⟩, some ⟨j, some _⟩ => i = j
      | some ⟨j, some _⟩, some ⟨i, none⟩ => i = j
      | _, _ => False := Iff.rfl

/-- Decidable adjacency on `starlikeTree`. -/
instance instDecidableRelStarlikeTreeAdj {r : ℕ} (n : Fin r → ℕ) :
    DecidableRel (starlikeTree n).Adj := by
  intro x y
  rw [starlikeTree_def]
  rcases x with _ | ⟨i, _ | l⟩ <;> rcases y with _ | ⟨j, _ | m⟩ <;>
    exact inferInstance

private lemma neighborFinset_starlikeTree_none {r : ℕ} (n : Fin r → ℕ) :
    (starlikeTree n).neighborFinset none =
      univ.image (fun i : Fin r ↦ (some ⟨i, none⟩ : StarlikeVert n)) := by
  ext v
  simp only [mem_neighborFinset, starlikeTree_def, mem_image, mem_univ, true_and]
  rcases v with _ | ⟨i, _ | l⟩
  · simp
  · simp
  · simp only [false_iff]; rintro ⟨j, ⟨⟩⟩

private lemma neighborFinset_starlikeTree_branch {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    (starlikeTree n).neighborFinset (some ⟨i, none⟩) =
      insert none (univ.image (fun l : Fin (n i) ↦ (some ⟨i, some l⟩ : StarlikeVert n))) := by
  ext v
  simp only [mem_neighborFinset, starlikeTree_def, mem_insert, mem_image, mem_univ, true_and]
  rcases v with _ | ⟨j, _ | l⟩
  · simp
  · simp only [reduceCtorEq, false_or, false_iff]; rintro ⟨l', ⟨⟩⟩
  · simp only [reduceCtorEq, false_or]
    exact ⟨by rintro rfl; exact ⟨l, rfl⟩, by rintro ⟨l', ⟨⟩⟩; rfl⟩

private lemma neighborFinset_starlikeTree_leaf {r : ℕ} (n : Fin r → ℕ) (i : Fin r)
    (l : Fin (n i)) :
    (starlikeTree n).neighborFinset (some ⟨i, some l⟩) = {some ⟨i, none⟩} := by
  ext v
  simp only [mem_neighborFinset, starlikeTree_def, mem_singleton]
  rcases v with _ | ⟨j, _ | m⟩
  · simp
  · exact ⟨fun hji ↦ hji ▸ rfl, fun h ↦ by injection h with h'; exact (Sigma.mk.inj_iff.mp h').1⟩
  · simp only [false_iff]; rintro ⟨⟩

/-- Every starlike graph `starlikeTree n` is a tree. -/
theorem isTree_starlikeTree {r : ℕ} (n : Fin r → ℕ) : (starlikeTree n).IsTree := by
  rw [isTree_iff_connected_and_card]
  have : Nonempty (StarlikeVert n) := ⟨none⟩
  have hreach : ∀ v : StarlikeVert n, (starlikeTree n).Reachable none v := by
    rintro (_ | ⟨i, _ | l⟩)
    · exact Reachable.rfl
    · exact Adj.reachable ((starlikeTree_def n none (some ⟨i, none⟩)).mpr trivial)
    · exact (Adj.reachable ((starlikeTree_def n none (some ⟨i, none⟩)).mpr trivial)).trans
        (Adj.reachable ((starlikeTree_def n (some ⟨i, none⟩) (some ⟨i, some l⟩)).mpr rfl))
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  have hdeg_none : (starlikeTree n).degree none = r := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_starlikeTree_none,
      card_image_of_injective _ (starlikeBranch_injective n), card_univ, Fintype.card_fin]
  have hdeg_branch : ∀ i : Fin r, (starlikeTree n).degree (some ⟨i, none⟩) = n i + 1 := by
    intro i
    rw [← card_neighborFinset_eq_degree, neighborFinset_starlikeTree_branch,
      card_insert_of_notMem (by simp),
      card_image_of_injective _ (starlikeLeaf_injective n i), card_univ, Fintype.card_fin, add_comm]
  have hdeg_leaf :
      ∀ (i : Fin r) (l : Fin (n i)), (starlikeTree n).degree (some ⟨i, some l⟩) = 1 := by
    intro i l
    rw [← card_neighborFinset_eq_degree, neighborFinset_starlikeTree_leaf, card_singleton]
  have hhand := (starlikeTree n).sum_degrees_eq_twice_card_edges
  have hsum_deg :
      ∑ v : StarlikeVert n, (starlikeTree n).degree v = 2 * (r + ∑ i : Fin r, n i) := by
    rw [Fintype.sum_option, hdeg_none, Fintype.sum_sigma]
    have hinner :
        ∀ i : Fin r,
          ∑ o : Option (Fin (n i)), (starlikeTree n).degree (some ⟨i, o⟩) = 2 * n i + 1 := by
      intro i
      rw [Fintype.sum_option, hdeg_branch i]
      have hleaves : ∑ l : Fin (n i), (starlikeTree n).degree (some ⟨i, some l⟩) = n i := by
        simp [hdeg_leaf i]
      rw [hleaves]; omega
    simp_rw [hinner]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hcard_vert : Fintype.card (StarlikeVert n) = r + (∑ i : Fin r, n i) + 1 := by
    simp only [StarlikeVert, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
      sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, (starlikeTree n).card_edgeSet, hcard_vert]
  omega

/-- Figure 4 witness: the starlike tree $S(3, 3, 4)$ is a tree. -/
theorem isTree_starlikeTree_fig4 : (starlikeTree ![3, 3, 4]).IsTree :=
  isTree_starlikeTree _

private lemma doublyStochMatrix_starlikeTree_col_none {r : ℕ} (n : Fin r → ℕ) :
    let γ : ℝ := ((r + 1 : ℝ) - ∑ i : Fin r, 2 / ((n i : ℝ) + 4))⁻¹
    (fun v ↦ (starlikeTree n).doublyStochMatrix v none) = fun v ↦
      match v with
      | none => γ
      | some ⟨i, none⟩ => (2 / ((n i : ℝ) + 4)) * γ
      | some ⟨i, some _⟩ => (1 / ((n i : ℝ) + 4)) * γ := by
  intro γ
  have hsum_le : ∑ i : Fin r, 2 / ((n i : ℝ) + 4) ≤ (r : ℝ) := by
    calc
      ∑ i : Fin r, 2 / ((n i : ℝ) + 4) ≤ ∑ _i : Fin r, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        have hni : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
        rw [div_le_one (by linarith)]; linarith
      _ = (r : ℝ) := by simp
  have hdenom_pos : 0 < (r + 1 : ℝ) - ∑ i : Fin r, 2 / ((n i : ℝ) + 4) := by linarith
  let x : StarlikeVert n → ℝ := fun v ↦
    match v with
    | none => γ
    | some ⟨i, none⟩ => (2 / ((n i : ℝ) + 4)) * γ
    | some ⟨i, some _⟩ => (1 / ((n i : ℝ) + 4)) * γ
  symm
  rw [← (starlikeTree n).modLapMatrix_mulVec_eq_single_iff x none]
  ext v
  rw [(starlikeTree n).modLapMatrix_mulVec_apply x v]
  rcases v with _ | ⟨i, _ | l⟩
  · have hdeg : ((starlikeTree n).degree none : ℝ) = r := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_starlikeTree_none,
        card_image_of_injective _ (starlikeBranch_injective n), card_univ, Fintype.card_fin]
    rw [hdeg, neighborFinset_starlikeTree_none,
      sum_image (fun a _ b _ h ↦ starlikeBranch_injective n h), Pi.single_eq_same]
    change ((r : ℝ) + 1) * γ - ∑ j : Fin r, (2 / ((n j : ℝ) + 4)) * γ = 1
    rw [← sum_mul, ← sub_mul]
    exact mul_inv_cancel₀ hdenom_pos.ne'
  · have hdeg : ((starlikeTree n).degree (some ⟨i, none⟩) : ℝ) = (n i : ℝ) + 1 := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_starlikeTree_branch,
        card_insert_of_notMem (by simp),
        card_image_of_injective _ (starlikeLeaf_injective n i), card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one, add_comm]
    rw [hdeg, neighborFinset_starlikeTree_branch, sum_insert (by simp),
      sum_image (fun a _ b _ h ↦ starlikeLeaf_injective n i h),
      Pi.single_eq_of_ne (by simp)]
    change ((n i : ℝ) + 1 + 1) * ((2 / ((n i : ℝ) + 4)) * γ) -
      (γ + ∑ _m : Fin (n i), (1 / ((n i : ℝ) + 4)) * γ) = 0
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hni4 : ((n i : ℝ) + 4) ≠ 0 := by positivity
    field_simp; ring
  · have hdeg : ((starlikeTree n).degree (some ⟨i, some l⟩) : ℝ) = 1 := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_starlikeTree_leaf, card_singleton,
        Nat.cast_one]
    rw [hdeg, neighborFinset_starlikeTree_leaf, sum_singleton, Pi.single_eq_of_ne (by simp)]
    change (1 + 1) * ((1 / ((n i : ℝ) + 4)) * γ) - (2 / ((n i : ℝ) + 4)) * γ = 0
    ring

/-- Center `(none, none)` entry of `(starlikeTree n).doublyStochMatrix`. -/
theorem doublyStochMatrix_starlikeTree_none_none {r : ℕ} (n : Fin r → ℕ) :
    (starlikeTree n).doublyStochMatrix none none =
      ((r + 1 : ℝ) - ∑ i : Fin r, 2 / ((n i : ℝ) + 4))⁻¹ :=
  congrFun (doublyStochMatrix_starlikeTree_col_none n) none

/-- Branch-to-center `(some ⟨i, none⟩, none)` entry of `(starlikeTree n).doublyStochMatrix`. -/
theorem doublyStochMatrix_starlikeTree_branch_none {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    (starlikeTree n).doublyStochMatrix (some ⟨i, none⟩) none =
      (2 / ((n i : ℝ) + 4)) * ((r + 1 : ℝ) - ∑ j : Fin r, 2 / ((n j : ℝ) + 4))⁻¹ :=
  congrFun (doublyStochMatrix_starlikeTree_col_none n) (some ⟨i, none⟩)

/-- Leaf-to-center `(some ⟨i, some l⟩, none)` entry of `(starlikeTree n).doublyStochMatrix`. -/
theorem doublyStochMatrix_starlikeTree_leaf_none {r : ℕ} (n : Fin r → ℕ) (i : Fin r)
    (l : Fin (n i)) :
    (starlikeTree n).doublyStochMatrix (some ⟨i, some l⟩) none =
      (1 / ((n i : ℝ) + 4)) * ((r + 1 : ℝ) - ∑ j : Fin r, 2 / ((n j : ℝ) + 4))⁻¹ :=
  congrFun (doublyStochMatrix_starlikeTree_col_none n) (some ⟨i, some l⟩)

end StarlikeTree

end Papers.arxiv_2509_18773
