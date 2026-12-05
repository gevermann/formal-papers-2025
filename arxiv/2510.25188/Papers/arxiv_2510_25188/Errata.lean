module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "A Tight Lower Bound on Cubic
   Vertices and Upper Bounds on Thin and Non-thin edges in Planar Braces", arXiv:2510.25188,
   https://arxiv.org/abs/2510.25188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25188.PlanarBraces

import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2510.25188`

This module formalizes concrete counterexamples on canonical graphs (`cycleGraph 4`,
`hypercubeGraph 3`, and `boxGridGraph 6`) establishing the exact scope hypotheses required by
certain statements in Koustav De (`arXiv:2510.25188`), all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `erratum_brc_without_cubic_counterexample`: `cycleGraph 4` ($C_4$) is a finite planar brace
  with zero cubic vertices (`cubicVertices = ∅`), showing that `6 ≤ |V(G)|` (or `∀ v, 4 ≤ d(v)`)
  is required in `\label{thm:brc-without-cubic}`.
* `erratum_helu_thin_bound_small_counterexample`: `cycleGraph 4` has `n = 4`, `n_3 = 0 < 0.4 * 4`,
  and only `4` edges (`< 5 = 4 - 0 + 1`), confirming that `6 ≤ |V(G)|` is required in
  `\label{thm:lwr-bnd-thn-edg-brc}`.
* `erratum_nonthin_bound_counterexample`: `SimpleGraph.hypercubeGraph 3` ($Q_3$) is a finite
  planar brace on `8 ≥ 6` vertices with `S₁ = ∅`, so its nonthin non-cubic forest has `0` edges
  whereas `(8 : ℤ) - 9 = -1`, refuting `\label{cor:nonthin_bound}` when `S₁ = ∅` (`|V| = 8`).
* `erratum_thin_edge_upper_bound_counterexample`: `boxGridGraph 6` ($C_4 \mathbin{\square} P_6$)
  is a finite planar brace on `24 ≥ 6` vertices with `n_3 = 8 < 0.4 * 24` and at least `24` thin
  edges, refuting the claimed upper bound `|E_T| ≤ |V| - 19 = 5` in
  `\label{thm:thin_edge_analysis}`.
-/

public section

namespace Papers.arxiv_2510_25188

open SimpleGraph Set

private lemma cycleGraph_four_neighborSet_eq (v : Fin 4) :
    (cycleGraph 4).neighborSet v = {v + 1, v - 1} := by
  ext w
  simp only [mem_neighborSet, mem_insert_iff, mem_singleton_iff]
  fin_cases v <;> fin_cases w <;> decide

private lemma ncard_neighborSet_cycleGraph_four (v : Fin 4) :
    ((cycleGraph 4).neighborSet v).ncard = 2 := by
  rw [cycleGraph_four_neighborSet_eq, Set.ncard_pair (by fin_cases v <;> decide)]

/-- The 4-cycle `cycleGraph 4` ($C_4$) is a finite topologically planar brace with zero cubic
vertices (`cubicVertices = ∅`). This witnesses why `6 ≤ |V(G)|` (or minimum degree `≥ 4`) is
required for the non-existence of planar braces without cubic vertices. -/
theorem erratum_brc_without_cubic_counterexample :
    let C := cycleGraph 4
    C.IsBrace ∧ C.IsTopologicallyPlanar ∧ C.cubicVertices = ∅ ∧ C.cubicVertices.ncard = 0 := by
  intro C
  have hplan : C.IsTopologicallyPlanar :=
    isTopologicallyPlanar_of_card_le_four C (by rw [Nat.card_fin])
  have hcub : C.cubicVertices = ∅ := by
    ext v
    simp only [mem_cubicVertices_iff, mem_empty_iff_false, iff_false]
    rw [ncard_neighborSet_cycleGraph_four v]
    decide
  refine ⟨isBrace_cycleGraph_four, hplan, hcub, by rw [hcub, Set.ncard_empty]⟩

/-- On `cycleGraph 4` ($C_4$), `n_3 = 0 = 0 * 4` with `0 < 0.4`, yet `C_4` has `4` thin edges
(`4 < 5`), confirming why the He–Lu thin-edge lower bound requires `6 ≤ |V(G)|`. -/
theorem erratum_helu_thin_bound_small_counterexample :
    let C := cycleGraph 4
    C.IsBrace ∧ (C.cubicVertices.ncard : ℝ) = (0 : ℝ) * (Nat.card (Fin 4) : ℝ) ∧
      (0 : ℝ) < 0.4 ∧ (C.thinEdges.ncard : ℝ) < (2 - 5 * 0) / 2 * (Nat.card (Fin 4) : ℝ) + 1 := by
  intro C
  have hcub0 : C.cubicVertices.ncard = 0 := erratum_brc_without_cubic_counterexample.2.2.2
  have hthin_eq : C.thinEdges = C.edgeSet :=
    thinEdges_eq_edgeSet_of_card_le_six (G := C) (by rw [Nat.card_fin]; decide)
  have hedge4 : C.edgeSet.ncard = 4 := by
    classical
    rw [← C.coe_edgeFinset, Set.ncard_coe_finset]
    have h2m := C.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin 4, C.degree v = 2 := fun v ↦ by
      rw [← C.ncard_neighborSet v, ncard_neighborSet_cycleGraph_four]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2m
    omega
  refine ⟨isBrace_cycleGraph_four, by simp [hcub0], by norm_num, ?_⟩
  rw [hthin_eq, hedge4, Nat.card_fin]
  norm_num

/-- The 3-cube `SimpleGraph.hypercubeGraph 3` ($Q_3$) is a finite planar brace on `8 ≥ 6` vertices
whose nonthin non-cubic edge count is `0`, strictly exceeding `(8 : ℤ) - 9 = -1`. -/
theorem erratum_nonthin_bound_counterexample :
    let Q := SimpleGraph.hypercubeGraph 3
    Q.IsBrace ∧ Q.IsTopologicallyPlanar ∧ 6 ≤ Nat.card (Fin 3 → Bool) ∧
      Nat.card (Fin 3 → Bool) = 8 ∧
      ¬ (((nonthinNoncubicEdgeSet Q).ncard : ℤ) ≤ (Nat.card (Fin 3 → Bool) : ℤ) - 9) := by
  intro Q
  obtain ⟨h8, _, _, hplan, hbrace, _⟩ := hypercubeThree_planar_brace_eight_cubic
  have hempty : nonthinNoncubicEdgeSet Q = ∅ := by
    ext e
    simp only [mem_nonthinNoncubicEdgeSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro he h4
    induction e using Sym2.ind with | _ u v =>
    have h4u := h4 u (Sym2.mem_mk_left u v)
    have h3u : (Q.neighborSet u).ncard = 3 := ncard_neighborSet_hypercubeGraph_three u
    omega
  refine ⟨hbrace, hplan, by omega, h8, ?_⟩
  rw [hempty, Set.ncard_empty, h8]
  omega

/-- The prism grid `boxGridGraph 6` ($C_4 \mathbin{\square} P_6$) is a finite planar brace on
`24 ≥ 6` vertices with `8 < 0.4 * 24` cubic vertices and at least `24` thin edges, refuting
`|E_T| ≤ |V| - 19 = 5`. -/
theorem erratum_thin_edge_upper_bound_counterexample :
    let G := boxGridGraph 6
    G.IsBrace ∧ G.IsTopologicallyPlanar ∧ 6 ≤ Nat.card (Fin 4 × Fin 6) ∧
      (G.cubicVertices.ncard : ℝ) < 0.4 * (Nat.card (Fin 4 × Fin 6) : ℝ) ∧
      ¬ ((G.thinEdges.ncard : ℝ) ≤ (Nat.card (Fin 4 × Fin 6) : ℝ) - 19) := by
  intro G
  have hcard : Nat.card (Fin 4 × Fin 6) = 24 := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hcub : G.cubicVertices.ncard = 8 := ncard_cubicVertices_boxGridGraph (r := 6) (by omega)
  have hthin : 24 ≤ G.thinEdges.ncard := by
    simpa using four_mul_le_ncard_thinEdges_boxGridGraph (r := 6) (by omega)
  refine ⟨isBrace_boxGridGraph (by omega), isTopologicallyPlanar_boxGridGraph 6, by omega, ?_, ?_⟩
  · rw [hcub, hcard]
    norm_num
  · rw [hcard]
    intro hle
    have hthinR : (24 : ℝ) ≤ (G.thinEdges.ncard : ℝ) := by exact_mod_cast hthin
    norm_num at hle
    linarith

end Papers.arxiv_2510_25188
