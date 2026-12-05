/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, Gargi Lather, R. Balaji,
   "Trees with extremal Laplacian eigenvalue multiplicity", arXiv:2507.15472v1,
   https://arxiv.org/abs/2507.15472, DOI: https://doi.org/10.1016/j.disc.2026.115314.
   Original paper copyright (c) 2025 Vinayak Gupta, Gargi Lather, R. Balaji, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2507_15472.MainResults

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Errata Counterexamples and Concrete Extremal Trees (`arxiv-2507.15472`)

This module formalizes the compiling errata counterexamples, Example 1, and all extremal trees of
order $4 \le n \le 8$ depicted in Figure 1 (`\label{tabdiag}`) and Figure 2 (`\label{diagp}`) of
Vinayak Gupta, Gargi Lather, and R. Balaji, *Trees with extremal Laplacian eigenvalue multiplicity*
(`arXiv:2507.15472v1`):

1. **Errata counterexamples (`README.md#formalization-notes`)**:
   - `Papers.«arxiv-2507.15472».quartetTree_counterexample_unrestricted_q`: 6-vertex 4-leaf
     caterpillar `SimpleGraph.quartetTree` disproving unrestricted `q : ℤ` (`q = 0`) in Theorems
     `\label{main1}` and `\label{main}`.
   - `Papers.«arxiv-2507.15472».pathGraph_one_counterexample_subsingleton`: 1-vertex tree
     `SimpleGraph.pathGraph 1` disproving omission of `[Nontrivial V]` in Theorems `\label{main1}`
     and `\label{cor1}`.
   - `Papers.«arxiv-2507.15472».example_diag_counterexample_all_vertices`: 7-vertex tree
     `(pathGraph 6).adjoinLeaf (1 : Fin 6)` disproving `d(α, β) ≡ 2 [ZMOD 3]` on all distinct
     pairs.
2. **Concrete extremal trees (Figure 1 `\label{tabdiag}`, Figure 2 `\label{diagp}`, Example 1)**:
   - `Papers.«arxiv-2507.15472».pathGraph_laplacianMultiplicity_zero_eq_card_leaves_sub_one`:
     path trees $P_n$ ($2 \le n$) attaining multiplicity $|\mathbf{p}(P_n)| - 1 = 1$ at
     $\lambda = 0$.
   - `Papers.«arxiv-2507.15472».example_diag_leaves_and_laplacianMultiplicity_one`: 7-vertex
     spider $S(1, 1, 4)$ (`\label{diagp}`, Figure 1 (7a)) attaining multiplicity $2$ at
     $\lambda = 1$.
   - `Papers.«arxiv-2507.15472».spider_two_two_two_laplacianMultiplicity`: 7-vertex symmetric spider
     $S(2, 2, 2)$ (Figure 1 (7b)) attaining multiplicity $2$ at both $2(1 - \cos(\pi/5))$ and
     $2(1 - \cos(3\pi/5))$.
   - `Papers.«arxiv-2507.15472».spider_one_one_one_four_laplacianMultiplicity_one`: 8-vertex
     single-major spider $S(1, 1, 1, 4)$ (Figure 1 (8a)) attaining multiplicity $3$ at
     $\lambda = 1$.
   - `Papers.«arxiv-2507.15472».two_major_eight_tree_laplacianMultiplicity_one`: 8-vertex
     2-major-vertex double-Y tree (Figure 1 (8b)) attaining multiplicity $3$ at $\lambda = 1$.
   - `Papers.«arxiv-2507.15472».figure_one_extrema_summary`: joint verification of all trees in
     Figure 1 (`\label{tabdiag}`) for $4 \le n \le 8$.

## Source correspondence

Corresponds to `journal_submission.tex` (`arXiv:2507.15472v1`):
- Figure 1 (`\label{tabdiag}`, lines 251–255):
  `Papers.«arxiv-2507.15472».pathGraph_laplacianMultiplicity_zero_eq_card_leaves_sub_one`,
  `Papers.«arxiv-2507.15472».example_diag_leaves_and_laplacianMultiplicity_one`,
  `Papers.«arxiv-2507.15472».spider_two_two_two_laplacianMultiplicity`,
  `Papers.«arxiv-2507.15472».spider_one_one_one_four_laplacianMultiplicity_one`,
  `Papers.«arxiv-2507.15472».two_major_eight_tree_laplacianMultiplicity_one`,
  `Papers.«arxiv-2507.15472».figure_one_extrema_summary`.
- Figure 2 (`\label{diagp}`, lines 1077–1081) and Example 1 (lines 1084–1086):
  `Papers.«arxiv-2507.15472».example_diag_leaves_and_laplacianMultiplicity_one` and erratum
  counterexample `Papers.«arxiv-2507.15472».example_diag_counterexample_all_vertices`.
- Theorem `\label{main1}`, Theorem `\label{main}`, and Theorem `\label{cor1}` boundary errata:
  `Papers.«arxiv-2507.15472».quartetTree_counterexample_unrestricted_q` and
  `Papers.«arxiv-2507.15472».pathGraph_one_counterexample_subsingleton`.
-/

public section

namespace Papers.arxiv_2507_15472

open SimpleGraph

/-! ### 1. Distance and Degree Helpers for Concrete Attached Trees -/

section TreeExampleHelpers

private lemma dist_eq_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) :
    T.dist u v = p.length := by
  rw [← hT.uniquePath_length_eq_dist u v, hT.uniquePath_eq_of_isPath hp]

private lemma degree_attachLeaf_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) :
    (G.adjoinLeaf u).degree (some x) = G.degree x + if x = u then 1 else 0 := by
  let emb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
  rw [← (G.adjoinLeaf u).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  by_cases hxu : x = u
  · subst hxu
    have hnb : (G.adjoinLeaf x).neighborFinset (some x) =
        insert none ((G.neighborFinset x).map emb) := by
      ext z
      cases z <;> simp [emb]
    rw [hnb, Finset.card_insert_of_notMem (by simp [emb]), Finset.card_map]
    simp
  · have hnb : (G.adjoinLeaf u).neighborFinset (some x) = (G.neighborFinset x).map emb := by
      ext z
      cases z <;> simp [emb, hxu]
    rw [hnb, Finset.card_map]
    simp [hxu]

private lemma attachLeaf_dist_some_some {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u x y : V) :
    (T.adjoinLeaf u).dist (some x) (some y) = T.dist x y := by
  let hT' := isTree_attachLeaf hT u
  let f : T →g T.adjoinLeaf u := ⟨Option.some, fun h ↦ h⟩
  have hp : ((hT.uniquePath x y).map f).IsPath :=
    (hT.uniquePath_isPath x y).map (fun _ _ h ↦ Option.some.inj h)
  change (T.adjoinLeaf u).dist (f x) (f y) = T.dist x y
  rw [dist_eq_of_isPath hT' hp, Walk.length_map, hT.uniquePath_length_eq_dist]

private lemma attachLeaf_dist_none_some {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u y : V) :
    (T.adjoinLeaf u).dist none (some y) = T.dist u y + 1 := by
  let hT' := isTree_attachLeaf hT u
  let f : T →g T.adjoinLeaf u := ⟨Option.some, fun h ↦ h⟩
  have hp_some : ((hT.uniquePath u y).map f).IsPath :=
    (hT.uniquePath_isPath u y).map (fun _ _ h ↦ Option.some.inj h)
  have hnot_none : none ∉ ((hT.uniquePath u y).map f).support := by
    rw [Walk.support_map]
    simp [f]
  let w : (T.adjoinLeaf u).Walk none (some y) :=
    .cons ((attachLeaf_adj_none_some T u u).mpr rfl) ((hT.uniquePath u y).map f)
  have hw_path : w.IsPath := Walk.IsPath.cons hp_some hnot_none
  rw [dist_eq_of_isPath hT' hw_path]
  simp [w, Walk.length_map, hT.uniquePath_length_eq_dist, Nat.add_comm]

private lemma degree_pathGraph_five :
    (pathGraph 5).degree 0 = 1 ∧
      (pathGraph 5).degree 1 = 2 ∧
      (pathGraph 5).degree 2 = 2 ∧
      (pathGraph 5).degree 3 = 2 ∧
      (pathGraph 5).degree 4 = 1 := by
  decide

private lemma degree_pathGraph_six :
    (pathGraph 6).degree 0 = 1 ∧
      (pathGraph 6).degree 1 = 2 ∧
      (pathGraph 6).degree 2 = 2 ∧
      (pathGraph 6).degree 3 = 2 ∧
      (pathGraph 6).degree 4 = 2 ∧
      (pathGraph 6).degree 5 = 1 := by
  decide

end TreeExampleHelpers

/-! ### 2. Errata Counterexamples -/

section ErrataCounterexamples

/-- Counterexample on `SimpleGraph.quartetTree` showing that the positive-modulus condition `0 < q`
cannot be omitted from the pendant-distance congruence characterization of non-path trees:
`quartetTree` is a non-path finite tree satisfying the unrestricted congruence for `q = 0`, yet no
eigenvalue in `quartetTree.laplacianSpectrum` has multiplicity `quartetTree.leaves.card - 1`. -/
theorem quartetTree_counterexample_unrestricted_q :
    quartetTree.IsTree ∧
      ¬ quartetTree.IsFinitePathGraph ∧
      (∃ q : ℤ, ∀ α ∈ quartetTree.leaves, ∀ β ∈ quartetTree.leaves, α ≠ β →
        (quartetTree.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]) ∧
      ¬ (∃ μ ∈ quartetTree.laplacianSpectrum,
        quartetTree.laplacianMultiplicity μ = quartetTree.leaves.card - 1) := by
  have hT : quartetTree.IsTree := isTree_quartetTree
  have h0_maj : (0 : Fin 6) ∈ quartetTree.majorVertices := mem_majorVertices_iff.mpr (by decide)
  have hnp : ¬ quartetTree.IsFinitePathGraph :=
    hT.not_isFinitePathGraph_iff_majorVertices_nonempty.mpr ⟨0, h0_maj⟩
  refine ⟨hT, hnp, ⟨0, fun _ _ _ _ _ ↦ by simp [Int.modEq_one]⟩, fun hex ↦ ?_⟩
  obtain ⟨q, hq, hmod⟩ :=
    (exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff_nonpath hT hnp).mp hex
  have h2_leaf : (2 : Fin 6) ∈ quartetTree.leaves := mem_leaves_iff.mpr (by decide)
  have h3_leaf : (3 : Fin 6) ∈ quartetTree.leaves := mem_leaves_iff.mpr (by decide)
  have h4_leaf : (4 : Fin 6) ∈ quartetTree.leaves := mem_leaves_iff.mpr (by decide)
  let p₂₃ : quartetTree.Walk 2 3 :=
    .cons (quartetTree_def 2 0 |>.mpr (by decide))
      (.cons (quartetTree_def 0 3 |>.mpr (by decide)) .nil)
  have hd₂₃ : quartetTree.dist 2 3 = 2 :=
    dist_eq_of_isPath hT (Walk.isPath_def _ |>.mpr (by decide) : p₂₃.IsPath)
  let p₂₄ : quartetTree.Walk 2 4 :=
    .cons (quartetTree_def 2 0 |>.mpr (by decide))
      (.cons (quartetTree_def 0 1 |>.mpr (by decide))
        (.cons (quartetTree_def 1 4 |>.mpr (by decide)) .nil))
  have hd₂₄ : quartetTree.dist 2 4 = 3 :=
    dist_eq_of_isPath hT (Walk.isPath_def _ |>.mpr (by decide) : p₂₄.IsPath)
  have hm₂₃ := hmod 2 h2_leaf 3 h3_leaf (by decide)
  have hm₂₄ := hmod 2 h2_leaf 4 h4_leaf (by decide)
  rw [hd₂₃] at hm₂₃
  rw [hd₂₄] at hm₂₄
  obtain ⟨k₁, hk₁⟩ := Int.modEq_iff_dvd.mp hm₂₃
  obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.mp hm₂₄
  have hdvd1 : 2 * q + 1 ∣ (1 : ℤ) := ⟨k₁ - k₂, by linear_combination hk₁ - hk₂⟩
  have hle1 : 2 * q + 1 ≤ 1 := Int.le_of_dvd one_pos hdvd1
  omega

/-- Counterexample on `SimpleGraph.pathGraph 1` showing that `[Nontrivial V]` cannot be omitted
from the general-tree and eigenvalue-`1` characterizations: `pathGraph 1` is a path tree whose
empty leaf set vacuously satisfies `(dist α β : ℤ) ≡ 2 [ZMOD 3]`, yet no Laplacian eigenvalue has
multiplicity `leaves.card - 1`. -/
theorem pathGraph_one_counterexample_subsingleton :
    (pathGraph 1).IsTree ∧
      (pathGraph 1).IsFinitePathGraph ∧
      (∀ α ∈ (pathGraph 1).leaves, ∀ β ∈ (pathGraph 1).leaves, α ≠ β →
        ((pathGraph 1).dist α β : ℤ) ≡ 2 [ZMOD 3]) ∧
      ¬ (∃ μ ∈ (pathGraph 1).laplacianSpectrum,
        (pathGraph 1).laplacianMultiplicity μ = (pathGraph 1).leaves.card - 1) ∧
      ¬ ((1 : ℝ) ∈ (pathGraph 1).laplacianSpectrum ∧
        (pathGraph 1).laplacianMultiplicity 1 = (pathGraph 1).leaves.card - 1) := by
  have hT : (pathGraph 1).IsTree := isTree_pathGraph.mpr (by decide)
  have h0 : (pathGraph 1).leaves.card = 0 :=
    hT.card_leaves_eq_zero_iff_subsingleton.mpr inferInstance
  have hno : ¬ (∃ μ ∈ (pathGraph 1).laplacianSpectrum,
      (pathGraph 1).laplacianMultiplicity μ = (pathGraph 1).leaves.card - 1) := by
    rintro ⟨μ, hμ, hmult⟩
    have hpos := mem_laplacianSpectrum_iff_pos_laplacianMultiplicity.mp hμ
    omega
  refine ⟨hT, isFinitePathGraph_pathGraph 1, fun α _ β _ hne ↦ (hne (Subsingleton.elim α β)).elim,
    hno, fun ⟨h1, hm⟩ ↦ hno ⟨1, h1, hm⟩⟩

/-- On the 7-vertex tree `(pathGraph 6).adjoinLeaf (1 : Fin 6)`, the congruence
`(dist α β : ℤ) ≡ 2 [ZMOD 3]` does not hold across *all* pairs of distinct vertices, since the
adjacent vertices `none` and `some 1` lie at distance `1`. -/
theorem example_diag_counterexample_all_vertices :
    ¬ (∀ α β : Option (Fin 6), α ≠ β →
      (((pathGraph 6).adjoinLeaf (1 : Fin 6)).dist α β : ℤ) ≡ 2 [ZMOD 3]) := by
  intro hall
  have hadj : ((pathGraph 6).adjoinLeaf (1 : Fin 6)).Adj none (some 1) :=
    (attachLeaf_adj_none_some (pathGraph 6) 1 1).mpr rfl
  have hd : ((pathGraph 6).adjoinLeaf (1 : Fin 6)).dist none (some 1) = 1 :=
    dist_eq_one_iff_adj.mpr hadj
  have hmod := hall none (some 1) (Option.some_ne_none 1).symm
  rw [hd] at hmod
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  omega

end ErrataCounterexamples

/-! ### 3. Concrete Extremal Trees of Order `n = 4..8` (Figure 1, Figure 2, Example 1) -/

section ConcreteExtremalTrees

/-- For every `n ≥ 2`, the canonical path graph `SimpleGraph.pathGraph n` is a finite path tree
with `2` leaves and attains Laplacian eigenvalue `0` with multiplicity `leaves.card - 1 = 1`. -/
theorem pathGraph_laplacianMultiplicity_zero_eq_card_leaves_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsTree ∧
      (pathGraph n).IsFinitePathGraph ∧
      (pathGraph n).leaves.card = 2 ∧
      (0 : ℝ) ∈ (pathGraph n).laplacianSpectrum ∧
      (pathGraph n).laplacianMultiplicity 0 = (pathGraph n).leaves.card - 1 := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have hv : (0 : ℕ) = n - 1 := congrArg Fin.val h
    omega
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, h0_ne⟩⟩
  have hpath : (pathGraph n).IsFinitePathGraph := isFinitePathGraph_pathGraph n
  have hleaves : (pathGraph n).leaves.card = 2 := by
    rw [hT.card_leaves_eq_two_add_sum_majorVertices, hpath.majorVertices_eq_empty,
      Finset.sum_empty, add_zero]
  have h0_mult : (pathGraph n).laplacianMultiplicity 0 = 1 :=
    hT.connected.laplacianMultiplicity_zero
  have h0_spec : (0 : ℝ) ∈ (pathGraph n).laplacianSpectrum :=
    mem_laplacianSpectrum_iff_pos_laplacianMultiplicity.mpr (by omega)
  exact ⟨hT, hpath, hleaves, h0_spec, by omega⟩

/-- Example 1 (`\label{diagp}` and Figure 1 (7a)): the 7-vertex spider
`T := (pathGraph 6).adjoinLeaf (1 : Fin 6)` has unique major vertex `some 1`, `3` leaves,
pairwise leaf distances congruent to `2` modulo `3`, and Laplacian eigenvalue `1` of
multiplicity `2`. -/
theorem example_diag_leaves_and_laplacianMultiplicity_one :
    let T := (pathGraph 6).adjoinLeaf (1 : Fin 6)
    T.IsTree ∧
      T.majorVertices = {some 1} ∧
      T.leaves.card = 3 ∧
      (∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 2 [ZMOD 3]) ∧
      (1 : ℝ) ∈ T.laplacianSpectrum ∧
      T.laplacianMultiplicity 1 = 2 := by
  let T := (pathGraph 6).adjoinLeaf (1 : Fin 6)
  have hP6 : (pathGraph 6).IsTree := isTree_pathGraph.mpr (by decide)
  have hT : T.IsTree := isTree_attachLeaf hP6 1
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := degree_pathGraph_six
  have hmaj : T.majorVertices = {some 1} := by
    ext v
    rw [mem_majorVertices_iff, Finset.mem_singleton]
    rcases v with _ | x
    · simp [T]
    · fin_cases x <;> simp [T, degree_attachLeaf_some, hd0, hd1, hd2, hd3, hd4, hd5]
  have hleaves_eq : T.leaves = {none, some 0, some 5} := by
    ext v
    rw [mem_leaves_iff]
    rcases v with _ | x
    · simp [T]
    · fin_cases x <;> simp [T, degree_attachLeaf_some, hd0, hd1, hd2, hd3, hd4, hd5]
  have hleaves_card : T.leaves.card = 3 := by
    rw [hleaves_eq]
    decide
  have hm : T.majorVertices.Nonempty := by
    rw [hmaj]
    exact Finset.singleton_nonempty _
  have hdist : ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 2 [ZMOD 3] := by
    refine (forall_leaves_dist_modEq_iff_majorVertices hT hm 1).mpr fun u hu θ hθ ↦ ?_
    rw [hmaj, Finset.mem_singleton] at hθ
    subst hθ
    rw [hleaves_eq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rw [attachLeaf_dist_none_some hP6, dist_self]
      decide
    · rw [attachLeaf_dist_some_some hP6, dist_pathGraph]
      decide
    · rw [attachLeaf_dist_some_some hP6, dist_pathGraph]
      decide
  obtain ⟨h1_spec, h1_mult⟩ := (laplacianMultiplicity_one_eq_card_leaves_sub_one_iff hT).mpr hdist
  rw [hleaves_card] at h1_mult
  exact ⟨hT, hmaj, hleaves_card, hdist, h1_spec, h1_mult⟩

/-- Figure 1 (7b): the 7-vertex symmetric spider
`T := ((pathGraph 5).adjoinLeaf (2 : Fin 5)).adjoinLeaf (none : Option (Fin 5))` has unique
major vertex `some (some 2)`, `3` leaves, pairwise leaf distances congruent to `4` modulo `5`,
and both `2 * (1 - Real.cos (Real.pi / 5))` (mode `b = 0`) and
`2 * (1 - Real.cos (3 * Real.pi / 5))` (mode `b = 1`) as Laplacian eigenvalues of multiplicity
`2`. -/
theorem spider_two_two_two_laplacianMultiplicity :
    let T := ((pathGraph 5).adjoinLeaf (2 : Fin 5)).adjoinLeaf (none : Option (Fin 5))
    T.IsTree ∧
      T.majorVertices = {some (some 2)} ∧
      T.leaves.card = 3 ∧
      (∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 4 [ZMOD 5]) ∧
      ((2 * (1 - Real.cos (Real.pi / 5)) ∈ T.laplacianSpectrum ∧
        T.laplacianMultiplicity (2 * (1 - Real.cos (Real.pi / 5))) = 2) ∧
       (2 * (1 - Real.cos (3 * Real.pi / 5)) ∈ T.laplacianSpectrum ∧
        T.laplacianMultiplicity (2 * (1 - Real.cos (3 * Real.pi / 5))) = 2)) := by
  let T₆ := (pathGraph 5).adjoinLeaf (2 : Fin 5)
  let T := T₆.adjoinLeaf (none : Option (Fin 5))
  have hP5 : (pathGraph 5).IsTree := isTree_pathGraph.mpr (by decide)
  have hT₆ : T₆.IsTree := isTree_attachLeaf hP5 2
  have hT : T.IsTree := isTree_attachLeaf hT₆ none
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := degree_pathGraph_five
  have hmaj : T.majorVertices = {some (some 2)} := by
    ext v
    rw [mem_majorVertices_iff, Finset.mem_singleton]
    rcases v with _ | (_ | x)
    · simp [T]
    · simp [T, T₆, degree_attachLeaf_some]
    · fin_cases x <;> simp [T, T₆, degree_attachLeaf_some, hd0, hd1, hd2, hd3, hd4]
  have hleaves_eq : T.leaves = {none, some (some 0), some (some 4)} := by
    ext v
    rw [mem_leaves_iff]
    rcases v with _ | (_ | x)
    · simp [T]
    · simp [T, T₆, degree_attachLeaf_some]
    · fin_cases x <;> simp [T, T₆, degree_attachLeaf_some, hd0, hd1, hd2, hd3, hd4]
  have hleaves_card : T.leaves.card = 3 := by
    rw [hleaves_eq]
    decide
  have hm : T.majorVertices.Nonempty := by
    rw [hmaj]
    exact Finset.singleton_nonempty _
  have hdist : ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
      (T.dist α β : ℤ) ≡ 2 * (2 : ℤ) [ZMOD (2 * (2 : ℤ) + 1)] := by
    refine (forall_leaves_dist_modEq_iff_majorVertices hT hm 2).mpr fun u hu θ hθ ↦ ?_
    rw [hmaj, Finset.mem_singleton] at hθ
    subst hθ
    rw [hleaves_eq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rw [attachLeaf_dist_none_some hT₆, attachLeaf_dist_none_some hP5, dist_self]
      decide
    · rw [attachLeaf_dist_some_some hT₆, attachLeaf_dist_some_some hP5, dist_pathGraph]
      decide
    · rw [attachLeaf_dist_some_some hT₆, attachLeaf_dist_some_some hP5, dist_pathGraph]
      decide
  obtain ⟨h0_spec, h0_mult⟩ :=
    laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq hT hm hdist
      (b := 0) (le_refl 0) (by omega)
  obtain ⟨h1_spec, h1_mult⟩ :=
    laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq hT hm hdist
      (b := 1) (by omega) (by omega)
  have hμ₀ :
      2 * (1 - Real.cos (((2 * ((0 : ℤ) : ℝ) + 1) / (2 * ((2 : ℤ) : ℝ) + 1)) * Real.pi)) =
        2 * (1 - Real.cos (Real.pi / 5)) := by
    congr 2
    ring
  have hμ₁ :
      2 * (1 - Real.cos (((2 * ((1 : ℤ) : ℝ) + 1) / (2 * ((2 : ℤ) : ℝ) + 1)) * Real.pi)) =
        2 * (1 - Real.cos (3 * Real.pi / 5)) := by
    congr 2
    ring
  rw [hμ₀] at h0_spec h0_mult
  rw [hμ₁] at h1_spec h1_mult
  rw [hleaves_card] at h0_mult h1_mult
  exact ⟨hT, hmaj, hleaves_card, hdist, ⟨⟨h0_spec, h0_mult⟩, ⟨h1_spec, h1_mult⟩⟩⟩

/-- Figure 1 (8a): the 8-vertex single-major spider
`T := ((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf (some (1 : Fin 6))` has unique major
vertex `some (some 1)`, `4` leaves, pairwise leaf distances congruent to `2` modulo `3`, and
Laplacian eigenvalue `1` of multiplicity `3`. -/
theorem spider_one_one_one_four_laplacianMultiplicity_one :
    let T := ((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf (some (1 : Fin 6))
    T.IsTree ∧
      T.majorVertices = {some (some 1)} ∧
      T.leaves.card = 4 ∧
      (∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 2 [ZMOD 3]) ∧
      (1 : ℝ) ∈ T.laplacianSpectrum ∧
      T.laplacianMultiplicity 1 = 3 := by
  let T₇ := (pathGraph 6).adjoinLeaf (1 : Fin 6)
  let T := T₇.adjoinLeaf (some (1 : Fin 6))
  have hP6 : (pathGraph 6).IsTree := isTree_pathGraph.mpr (by decide)
  have hT₇ : T₇.IsTree := isTree_attachLeaf hP6 1
  have hT : T.IsTree := isTree_attachLeaf hT₇ (some 1)
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := degree_pathGraph_six
  have hmaj : T.majorVertices = {some (some 1)} := by
    ext v
    rw [mem_majorVertices_iff, Finset.mem_singleton]
    rcases v with _ | (_ | x)
    · simp [T]
    · simp [T, T₇, degree_attachLeaf_some]
    · fin_cases x <;> simp [T, T₇, degree_attachLeaf_some, hd0, hd1, hd2, hd3, hd4, hd5]
  have hleaves_eq : T.leaves = {none, some none, some (some 0), some (some 5)} := by
    ext v
    rw [mem_leaves_iff]
    rcases v with _ | (_ | x)
    · simp [T]
    · simp [T, T₇, degree_attachLeaf_some]
    · fin_cases x <;> simp [T, T₇, degree_attachLeaf_some, hd0, hd1, hd2, hd3, hd4, hd5]
  have hleaves_card : T.leaves.card = 4 := by
    rw [hleaves_eq]
    decide
  have hm : T.majorVertices.Nonempty := by
    rw [hmaj]
    exact Finset.singleton_nonempty _
  have hdist : ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 2 [ZMOD 3] := by
    refine (forall_leaves_dist_modEq_iff_majorVertices hT hm 1).mpr fun u hu θ hθ ↦ ?_
    rw [hmaj, Finset.mem_singleton] at hθ
    subst hθ
    rw [hleaves_eq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [attachLeaf_dist_none_some hT₇, dist_self]
      decide
    · rw [attachLeaf_dist_some_some hT₇, attachLeaf_dist_none_some hP6, dist_self]
      decide
    · rw [attachLeaf_dist_some_some hT₇, attachLeaf_dist_some_some hP6, dist_pathGraph]
      decide
    · rw [attachLeaf_dist_some_some hT₇, attachLeaf_dist_some_some hP6, dist_pathGraph]
      decide
  obtain ⟨h1_spec, h1_mult⟩ := (laplacianMultiplicity_one_eq_card_leaves_sub_one_iff hT).mpr hdist
  rw [hleaves_card] at h1_mult
  exact ⟨hT, hmaj, hleaves_card, hdist, h1_spec, h1_mult⟩

/-- Figure 1 (8b): the 8-vertex double-Y tree
`T := ((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf (some (4 : Fin 6))` has `2` major vertices,
`4` leaves, pairwise leaf distances congruent to `2` modulo `3`, and Laplacian eigenvalue `1` of
multiplicity `3`. -/
theorem two_major_eight_tree_laplacianMultiplicity_one :
    let T := ((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf (some (4 : Fin 6))
    T.IsTree ∧
      T.majorVertices.card = 2 ∧
      T.leaves.card = 4 ∧
      (∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 2 [ZMOD 3]) ∧
      (1 : ℝ) ∈ T.laplacianSpectrum ∧
      T.laplacianMultiplicity 1 = 3 := by
  let T₇ := (pathGraph 6).adjoinLeaf (1 : Fin 6)
  let T := T₇.adjoinLeaf (some (4 : Fin 6))
  have hP6 : (pathGraph 6).IsTree := isTree_pathGraph.mpr (by decide)
  have hT₇ : T₇.IsTree := isTree_attachLeaf hP6 1
  have hT : T.IsTree := isTree_attachLeaf hT₇ (some 4)
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := degree_pathGraph_six
  have hmaj : T.majorVertices = {some (some 1), some (some 4)} := by
    ext v
    rw [mem_majorVertices_iff]
    rcases v with _ | (_ | x)
    · simp [T]
    · simp [T, T₇, degree_attachLeaf_some]
    · fin_cases x <;> simp [T, T₇, degree_attachLeaf_some, hd0, hd1, hd2, hd3, hd4, hd5]
  have hmaj_card : T.majorVertices.card = 2 := by
    rw [hmaj]
    decide
  have hleaves_eq : T.leaves = {none, some none, some (some 0), some (some 5)} := by
    ext v
    rw [mem_leaves_iff]
    rcases v with _ | (_ | x)
    · simp [T]
    · simp [T, T₇, degree_attachLeaf_some]
    · fin_cases x <;> simp [T, T₇, degree_attachLeaf_some, hd0, hd1, hd2, hd3, hd4, hd5]
  have hleaves_card : T.leaves.card = 4 := by
    rw [hleaves_eq]
    decide
  have hm : T.majorVertices.Nonempty := by
    rw [hmaj]
    exact ⟨some (some 1), by simp⟩
  have hdist : ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 2 [ZMOD 3] := by
    refine (forall_leaves_dist_modEq_iff_majorVertices hT hm 1).mpr fun u hu θ hθ ↦ ?_
    rw [hmaj] at hθ
    rw [hleaves_eq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hθ
    rcases hu with rfl | rfl | rfl | rfl
    · rcases hθ with rfl | rfl
      · rw [attachLeaf_dist_none_some hT₇, attachLeaf_dist_some_some hP6, dist_pathGraph]
        decide
      · rw [attachLeaf_dist_none_some hT₇, dist_self]
        decide
    · rcases hθ with rfl | rfl
      · rw [attachLeaf_dist_some_some hT₇, attachLeaf_dist_none_some hP6, dist_self]
        decide
      · rw [attachLeaf_dist_some_some hT₇, attachLeaf_dist_none_some hP6, dist_pathGraph]
        decide
    · rcases hθ with rfl | rfl <;>
        (rw [attachLeaf_dist_some_some hT₇, attachLeaf_dist_some_some hP6, dist_pathGraph]; decide)
    · rcases hθ with rfl | rfl <;>
        (rw [attachLeaf_dist_some_some hT₇, attachLeaf_dist_some_some hP6, dist_pathGraph]; decide)
  obtain ⟨h1_spec, h1_mult⟩ := (laplacianMultiplicity_one_eq_card_leaves_sub_one_iff hT).mpr hdist
  rw [hleaves_card] at h1_mult
  exact ⟨hT, hmaj_card, hleaves_card, hdist, h1_spec, h1_mult⟩

/-- Summary verification for Figure 1 (`\label{tabdiag}`): every depicted extremal tree of order
`n ∈ {4, 5, 6, 7, 8}`—namely the stars `S_n = clawGraph (n - 1)` and paths `P_n = pathGraph n`
for `4 ≤ n ≤ 8`, together with the two 7-vertex trees (7a) `S(1, 1, 4)` and (7b) `S(2, 2, 2)` and
the two 8-vertex trees (8a) `S(1, 1, 1, 4)` and (8b) double-Y—admits a Laplacian eigenvalue of
multiplicity `T.leaves.card - 1`. -/
theorem figure_one_extrema_summary :
    (∀ n : ℕ, 4 ≤ n → n ≤ 8 →
      ((clawGraph (n - 1)).laplacianMultiplicity 1 : ℤ) =
        ((clawGraph (n - 1)).leaves.card : ℤ) - 1 ∧
      ((0 : ℝ) ∈ (pathGraph n).laplacianSpectrum ∧
        (pathGraph n).laplacianMultiplicity 0 = (pathGraph n).leaves.card - 1)) ∧
      ((1 : ℝ) ∈ ((pathGraph 6).adjoinLeaf (1 : Fin 6)).laplacianSpectrum ∧
        ((pathGraph 6).adjoinLeaf (1 : Fin 6)).laplacianMultiplicity 1 =
          ((pathGraph 6).adjoinLeaf (1 : Fin 6)).leaves.card - 1) ∧
      ((2 * (1 - Real.cos (Real.pi / 5)) ∈
          (((pathGraph 5).adjoinLeaf (2 : Fin 5)).adjoinLeaf
            (none : Option (Fin 5))).laplacianSpectrum ∧
        (((pathGraph 5).adjoinLeaf (2 : Fin 5)).adjoinLeaf
          (none : Option (Fin 5))).laplacianMultiplicity
            (2 * (1 - Real.cos (Real.pi / 5))) =
          (((pathGraph 5).adjoinLeaf (2 : Fin 5)).adjoinLeaf
            (none : Option (Fin 5))).leaves.card - 1) ∧
       (2 * (1 - Real.cos (3 * Real.pi / 5)) ∈
          (((pathGraph 5).adjoinLeaf (2 : Fin 5)).adjoinLeaf
            (none : Option (Fin 5))).laplacianSpectrum ∧
        (((pathGraph 5).adjoinLeaf (2 : Fin 5)).adjoinLeaf
          (none : Option (Fin 5))).laplacianMultiplicity
            (2 * (1 - Real.cos (3 * Real.pi / 5))) =
          (((pathGraph 5).adjoinLeaf (2 : Fin 5)).adjoinLeaf
            (none : Option (Fin 5))).leaves.card - 1)) ∧
      ((1 : ℝ) ∈
          (((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf
            (some (1 : Fin 6))).laplacianSpectrum ∧
        (((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf
          (some (1 : Fin 6))).laplacianMultiplicity 1 =
          (((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf
            (some (1 : Fin 6))).leaves.card - 1) ∧
      ((1 : ℝ) ∈
          (((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf
            (some (4 : Fin 6))).laplacianSpectrum ∧
        (((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf
          (some (4 : Fin 6))).laplacianMultiplicity 1 =
          (((pathGraph 6).adjoinLeaf (1 : Fin 6)).adjoinLeaf
            (some (4 : Fin 6))).leaves.card - 1) := by
  refine ⟨fun n hn _ ↦ ⟨laplacianMultiplicity_clawGraph_one (by omega), ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, h0_spec, h0_mult⟩ :=
      pathGraph_laplacianMultiplicity_zero_eq_card_leaves_sub_one (by omega : 2 ≤ n)
    exact ⟨h0_spec, h0_mult⟩
  · obtain ⟨-, -, hc, -, hs, hm⟩ := example_diag_leaves_and_laplacianMultiplicity_one
    exact ⟨hs, by omega⟩
  · obtain ⟨-, -, hc, -, ⟨⟨hs0, hm0⟩, ⟨hs1, hm1⟩⟩⟩ := spider_two_two_two_laplacianMultiplicity
    exact ⟨⟨hs0, by omega⟩, ⟨hs1, by omega⟩⟩
  · obtain ⟨-, -, hc, -, hs, hm⟩ := spider_one_one_one_four_laplacianMultiplicity_one
    exact ⟨hs, by omega⟩
  · obtain ⟨-, -, hc, -, hs, hm⟩ := two_major_eight_tree_laplacianMultiplicity_one
    exact ⟨hs, by omega⟩

end ConcreteExtremalTrees

end Papers.arxiv_2507_15472
