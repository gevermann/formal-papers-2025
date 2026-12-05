module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03789.Basic
public import Papers.arxiv_2512_03789.BalancedLabelings
public import Papers.arxiv_2512_03789.MedianControl
public import Papers.arxiv_2512_03789.MaximumDiameter
public import Papers.arxiv_2512_03789.MinimumDiameter
public import Papers.arxiv_2512_03789.StarDoubleStarDiameter
public import Papers.arxiv_2512_03789.SmallTrees
public import Papers.arxiv_2512_03789.SmallTreeClassification

import Mathlib.Tactic.Linarith

/-!
# Extremal Diameters of 3-Coloring Graphs of Trees

Complete Lean 4 formalization of *Extremal diameters of 3-coloring graphs of trees* by
Shamil Asgarli, Sara Krehbiel, Simon MacLean, and Gjergji Zaimi (`arXiv:2512.03789`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_03789.main_theorem`: Theorem 1.1 (`thm:main`) characterizing the
  maximum and minimum values of $\mathrm{diam}(\mathcal{C}_3(T))$ over all $n$-vertex trees
  for $n \ge 7$ and classifying the unique extremal trees.
- `Papers.arxiv_2512_03789.dist_threeColoringGraph_eq_sInf` and
  `Papers.arxiv_2512_03789.diam_threeColoringGraph_eq_sSup`: Section 2 distance and
  diameter characterizations via balanced labelings (`thm:labelings`, `cor:balanced`).
- `Papers.arxiv_2512_03789.lattice_min_attained_on_arithProg`,
  `Papers.arxiv_2512_03789.abs_labelMedian_mem_of_isMaxBalanced`, and
  `Papers.arxiv_2512_03789.labelMedian_mem_of_nonneg_of_isMaxBalanced`: Section 3 lattice
  restriction and median control for maximum-norm balanced labelings (`lem:lattice`,
  `lem:median-control`).
- `Papers.arxiv_2512_03789.diam_threeColoringGraph_eq_maxThreeColoringDiam_iff`: Section 4
  uniqueness of the path graph $P_n$ as the maximizer (`thm:path`).
- `Papers.arxiv_2512_03789.diam_threeColoringGraph_eq_min_iff`: Section 5 classification
  of stars and nearly symmetric double stars as minimizers (`cor:minimum-3-coloring-diameter`,
  `prop:star`, `prop:double-star`).
- `Papers.arxiv_2512_03789.diam_threeColoringGraph_eq_of_card_le_five`,
  `Papers.arxiv_2512_03789.diam_threeColoringGraph_card_six_max_iff`, and
  `Papers.arxiv_2512_03789.diam_threeColoringGraph_card_six_min_iff`: Appendix A complete
  classification and extremal characterization for $n \le 6$ (`sec:small-trees`).

## Source correspondence

- Section 1 (`thm:main`): `Papers.arxiv_2512_03789.main_theorem`.
- Section 2 (`sec:balanced-labelings`): `Papers.arxiv_2512_03789.BalancedLabelings`.
- Section 3 (`sec:median`): `Papers.arxiv_2512_03789.MedianControl`.
- Section 4 (`sec:maximum-3-coloring-diameter`): `Papers.arxiv_2512_03789.MaximumDiameter`.
- Section 5 (`sec:minimum-3-coloring-diameter`): `Papers.arxiv_2512_03789.MinimumDiameter`,
  `Papers.arxiv_2512_03789.StarDoubleStarDiameter`.
- Appendix A (`sec:small-trees`): `Papers.arxiv_2512_03789.SmallTrees`,
  `Papers.arxiv_2512_03789.SmallTreeClassification`.

## Formalization notes

- Lemma 3.3 (`lem:median-control`, `3-coloring-diameter-v2.tex:346`, `arXiv:2512.03789`):
  states $M \in \{1, \frac{3}{2}, 2\}$ without explicitly restricting to $M \ge 0$ (which the
  proof immediately assumes after replacing $h$ with $-h$); see
  `Papers/arxiv_2512_03789/README.md` (`## Formalization Notes`),
  `Papers.arxiv_2512_03789.neg_path7_median_counterexample`,
  `Papers.arxiv_2512_03789.abs_labelMedian_mem_of_isMaxBalanced`, and
  `Papers.arxiv_2512_03789.labelMedian_mem_of_nonneg_of_isMaxBalanced`.
-/

@[expose] public section

namespace Papers.arxiv_2512_03789

/-- Main theorem (`thm:main`): for every tree $T$ on $n \ge 7$ vertices:
1. $\mathrm{diam}(\mathcal{C}_3(T)) \le
   \binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2}$, with equality if and
   only if $T \simeq_g P_n$.
2. $\lfloor 3n/2 \rfloor \le \mathrm{diam}(\mathcal{C}_3(T))$, with equality if and only if
   $T \simeq_g K_{1, n-1}$ or $T \simeq_g S(a, b)$ for some $a, b \ge 1$ with $a + b + 2 = n$
   and $|a - b| \le 4$. -/
theorem main_theorem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 7 ≤ Fintype.card V) :
    (3 * Fintype.card V / 2 ≤ (threeColoringGraph T).diam ∧
      (threeColoringGraph T).diam ≤ maxThreeColoringDiam (Fintype.card V)) ∧
    ((threeColoringGraph T).diam = maxThreeColoringDiam (Fintype.card V) ↔
      Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))) ∧
    ((threeColoringGraph T).diam = 3 * Fintype.card V / 2 ↔
      Nonempty (T ≃g SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) ∨
        ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 2 = Fintype.card V ∧
          Int.natAbs ((a : ℤ) - b) ≤ 4 ∧ Nonempty (T ≃g SimpleGraph.doubleStar a b)) :=
  ⟨⟨three_mul_div_two_le_diam_threeColoringGraph hT,
    diam_threeColoringGraph_le_maxThreeColoringDiam hT hn⟩,
   diam_threeColoringGraph_eq_maxThreeColoringDiam_iff hT hn,
   diam_threeColoringGraph_eq_min_iff hT hn⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `main_theorem` on $n = 7$
vertices: $P_7$ is a 7-vertex tree attaining the maximum 3-coloring diameter $13$, while
$K_{1, 6}$ and $S(3, 2)$ are 7-vertex trees attaining the minimum 3-coloring diameter $10$. -/
theorem main_theorem_extremal_witness :
    ((SimpleGraph.pathGraph 7).IsTree ∧ Fintype.card (Fin 7) = 7 ∧
      (threeColoringGraph (SimpleGraph.pathGraph 7)).diam = 13 ∧
      maxThreeColoringDiam 7 = 13) ∧
    ((SimpleGraph.starGraph (0 : Fin 7)).IsTree ∧ Fintype.card (Fin 7) = 7 ∧
      (threeColoringGraph (SimpleGraph.starGraph (0 : Fin 7))).diam = 10) ∧
    ((SimpleGraph.doubleStar 3 2).IsTree ∧
      Fintype.card (Option (Fin 3) ⊕ Option (Fin 2)) = 7 ∧
      (threeColoringGraph (SimpleGraph.doubleStar 3 2)).diam = 10) := by
  refine ⟨⟨SimpleGraph.isTree_pathGraph.mpr (by decide), Fintype.card_fin 7, ?_, by decide⟩,
    ⟨SimpleGraph.isTree_starGraph (0 : Fin 7), Fintype.card_fin 7, ?_⟩,
    ⟨SimpleGraph.isTree_doubleStar 3 2, by simp, ?_⟩⟩
  · rw [diam_threeColoringGraph_pathGraph 7 (by decide)]; decide
  · simpa using diam_threeColoringGraph_starGraph (n := 7) (by decide)
  · simpa using diam_threeColoringGraph_doubleStar (a := 3) (b := 2) (by decide)

/-- Compiling counterexample for Lemma 3.3 (`lem:median-control`) without the $M \ge 0$
symmetry choice: on $P_7$, the negated extremal labeling $h(i) = 2 - i$ is balanced of
maximum $L_1$-norm $13$, yet its median is $M = -1 < 0$ and hence
$M \notin \{1, \frac{3}{2}, 2\}$. -/
theorem neg_path7_median_counterexample :
    let h : Fin 7 → ℤ := -(pathExtremalLabeling 7)
    IsMaxBalanced (SimpleGraph.pathGraph 7) h ∧
      l1Norm h = 13 ∧
      labelMedian h = -1 ∧
      labelMedian h ∉ ({1, 3 / 2, 2} : Set ℚ) := by
  intro h
  have hT : (SimpleGraph.pathGraph 7).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hb : IsBalanced (SimpleGraph.pathGraph 7) h :=
    (pathGraph_balanced_labeling 7 (by decide)).neg
  have hnorm : l1Norm h = 13 := by
    dsimp [h]
    rw [l1Norm_neg, l1Norm_pathExtremalLabeling 7 (by decide)]
    decide
  have hmax : IsMaxBalanced (SimpleGraph.pathGraph 7) h := by
    refine ⟨hb, fun h' hb' ↦ ?_⟩
    have hle := l1Norm_le_diam_of_isBalanced hT hb'
    rw [diam_threeColoringGraph_pathGraph 7 (by decide)] at hle
    have h13 : maxThreeColoringDiam 7 = 13 := by decide
    omega
  have hsorted : sortedLabels (pathExtremalLabeling 7) = [-2, -1, 0, 1, 2, 3, 4] := by
    have hperm : (sortedLabels (pathExtremalLabeling 7)).Perm [-2, -1, 0, 1, 2, 3, 4] := by
      rw [← Multiset.coe_eq_coe, sortedLabels_def, Multiset.sort_eq]
      decide
    exact hperm.eq_of_pairwise' (sortedLabels_pairwise _) (by decide)
  have hmed_pos : labelMedian (pathExtremalLabeling 7) = 1 := by
    rw [labelMedian_def]
    simp [hsorted]
  have hmed_neg : labelMedian h = -1 := by
    dsimp [h]
    rw [labelMedian_neg, hmed_pos]
  refine ⟨hmax, hnorm, hmed_neg, ?_⟩
  rw [hmed_neg]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  push Not
  exact ⟨by linarith, by linarith, by linarith⟩

end Papers.arxiv_2512_03789
