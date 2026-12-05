module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.InducedTrees
public import Papers.arxiv_2512_08554.TreeSizeAndRemarks
public import Papers.arxiv_2512_08554.ChordalContraction
public import Papers.arxiv_2512_08554.ChordalPathPrelims
public import Papers.arxiv_2512_08554.ChordalPaths
public import Papers.arxiv_2512_08554.InducedPathsPolytope
public import Papers.arxiv_2512_08554.InducedPathsFacets
public import Papers.arxiv_2512_08554.InducedPathsRefutation
public import Papers.arxiv_2512_08554.PolyTimeTree
public import Papers.arxiv_2512_08554.PolyTimePath
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Tactic.FinCases

/-!
# Unconditional Non-Degenerate Non-Vacuity Witnesses

This module supplies concrete, non-degenerate finite-graph witnesses demonstrating joint
satisfiability of all hypotheses of the headline theorems in `Papers.arxiv_2512_08554`:

* `diamondGraph` (`K₄ - e` on `Fin 4`, non-empty, non-complete, 2 maximal cliques): jointly
  witnesses Theorems 1.1, 1.3, 2.11, 2.13, Corollaries 1.2, 1.4, 2.12, 2.14, Lemma 2.1 (with
  proper nonempty contracted edge set `{s(1, 2)}`), Claim 2.2, and Observation 2.3.
* `splitCounterexampleGraph 4` with nonempty clique `K = splitCliqueOfFinset 4 {0}` (`|K| = 1`):
  witnesses Theorem 2.15 (`pathInequality_isFacet_iff_inducedPathPolytope` and
  `pathInequality_isFacet_iff_pathPolytopeSystem`) in the positive facet-defining regime (paired
  with `figure6_orbitDefining_not_facet` in the non-facet orbit-defining regime).
* `clawWeightedInstance` (`K₁,₃` on `Fin 4` with signed vertex weights `(-1, 3, 3, 3)` and edge
  weights `2`): witnesses Corollaries 1.5 and 2.18, achieving exact maximum induced-tree weight
  `14` and strictly smaller maximum induced-path weight `9`.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph Cslib.Complexity

/-! ### Diamond Graph `K₄ - e` Witness (Theorems 1.1–1.4, 2.1–2.3, 2.11–2.14) -/

/-- The 4-vertex diamond graph `K₄ - e`, missing only the edge `{0, 3}`. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ¬(a = 0 ∧ b = 3) ∧ ¬(a = 3 ∧ b = 0)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, fun ⟨hb, ha⟩ ↦ h2 ⟨ha, hb⟩,
    fun ⟨hb, ha⟩ ↦ h1 ⟨ha, hb⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency relation for `diamondGraph`. -/
private local instance instDecidableRelDiamondGraph : DecidableRel diamondGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ¬(a = 0 ∧ b = 3) ∧ ¬(a = 3 ∧ b = 0)))

/-- `diamondGraph` is chordal (the identity ordering `0, 1, 2, 3` is a PEO), has at least one edge,
and is not complete. -/
theorem diamondGraph_isChordal : diamondGraph.IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  refine ⟨σ, SimpleGraph.isPerfectElimination_iff.mpr fun i j k hij hik hjk _ _ ↦ ?_⟩
  have hj0 : (σ j).val ≠ 0 := by
    change j.val ≠ 0; have : i.val < j.val := hij; omega
  have hk0 : (σ k).val ≠ 0 := by
    change k.val ≠ 0; have : i.val < k.val := hik; omega
  exact ⟨fun h ↦ hjk (σ.injective h),
    fun ⟨h, _⟩ ↦ hj0 (congrArg Fin.val h),
    fun ⟨_, h⟩ ↦ hk0 (congrArg Fin.val h)⟩

/-- Non-degenerate joint-hypothesis witness for Theorems 1.1, 1.3, 2.11, 2.13 and Corollaries 1.2,
1.4, 2.12, 2.14 on `diamondGraph` (`K₄ - e`). -/
theorem diamondGraph_polytope_witness :
    diamondGraph.IsChordal ∧
    diamondGraph.Adj 0 1 ∧ ¬ diamondGraph.Adj 0 3 ∧
    IsHilbertBasisOf (inducedTreeIntVectors diamondGraph) (treeCone diamondGraph) ∧
    HasIDP (inducedTreePolytope diamondGraph) ∧
    IsBinaryPolytope (treePolytopeSystem diamondGraph) ∧
    inducedTreePolytope diamondGraph = treePolytopeSystem diamondGraph ∧
    IsHilbertBasisOf (inducedPathIntVectors diamondGraph) (pathCone diamondGraph) ∧
    HasIDP (inducedPathPolytope diamondGraph) ∧
    IsBinaryPolytope (pathPolytopeSystem diamondGraph) ∧
    inducedPathPolytope diamondGraph = pathPolytopeSystem diamondGraph :=
  ⟨diamondGraph_isChordal,
    by decide, by decide,
    hilbertBasis_treeCone diamondGraph_isChordal,
    hasIDP_inducedTreePolytope diamondGraph_isChordal,
    (isChordal_iff_isBinaryPolytope_treePolytopeSystem diamondGraph).mp diamondGraph_isChordal,
    (inducedTreePolytope_eq_treePolytopeSystem_iff diamondGraph).mpr diamondGraph_isChordal,
    hilbertBasis_pathCone diamondGraph_isChordal,
    hasIDP_inducedPathPolytope diamondGraph_isChordal,
    (isChordal_iff_isBinaryPolytope_pathPolytopeSystem diamondGraph).mp diamondGraph_isChordal,
    (inducedPathPolytope_eq_pathPolytopeSystem_iff diamondGraph).mpr diamondGraph_isChordal⟩

/-- Non-degenerate witness for **Lemma 2.1 (`isChordal_contractEdges`)**: contracting the proper
nonempty edge set `{s(1, 2)}` in `diamondGraph` preserves chordality and yields a non-trivial
quotient graph with distinct vertices `⟦0⟧`, `⟦1⟧`, `⟦3⟧`. -/
theorem diamondGraph_contraction_witness :
    let F : Set (Sym2 (Fin 4)) := {s(1, 2)}
    (contractEdges diamondGraph F).IsChordal ∧
    Quotient.mk (edgeSetSetoid diamondGraph F) 0 ≠
      Quotient.mk (edgeSetSetoid diamondGraph F) 1 ∧
    Quotient.mk (edgeSetSetoid diamondGraph F) 0 ≠
      Quotient.mk (edgeSetSetoid diamondGraph F) 3 ∧
    Quotient.mk (edgeSetSetoid diamondGraph F) 1 =
      Quotient.mk (edgeSetSetoid diamondGraph F) 2 := by
  intro F
  have h12 : (edgeSetSetoid diamondGraph F).r 1 2 :=
    edgeSetSetoid_rel_iff.mpr (Relation.EqvGen.rel 1 2 ⟨by decide, Set.mem_singleton _⟩)
  have hne : ∀ {x y : Fin 4}, (edgeSetSetoid diamondGraph F).r x y →
      (x = 0 ↔ y = 0) ∧ (x = 3 ↔ y = 3) := by
    intro x y hr
    rw [edgeSetSetoid_rel_iff] at hr
    induction hr with
    | rel a b hab =>
      rcases hab with ⟨_, hmem⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | refl _ => exact ⟨Iff.rfl, Iff.rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  refine ⟨isChordal_contractEdges diamondGraph_isChordal F, ?_, ?_, Quotient.sound h12⟩
  · intro h
    have h01 := (hne (Quotient.exact h)).1.mp rfl
    exact absurd h01 (by decide)
  · intro h
    have h03 := (hne (Quotient.exact h)).1.mp rfl
    exact absurd h03 (by decide)

/-- Non-degenerate witness for **Claim 2.2 (`adj_or_isInducedPath_union`)** and **Observation 2.3
(`extIncidence_mem_pathCone`)** on `diamondGraph`: induced paths `{0, 1}` and `{1, 3}` meet at
their common extremity `1`, have non-adjacent endpoints `0` and `3`, and unite to the 3-vertex
induced path `{0, 1, 3}`, whose extended incidence vector lies in `pathCone diamondGraph`. -/
theorem diamondGraph_path_union_witness :
    IsInducedPath diamondGraph ({0, 1, 3} : Finset (Fin 4)) ∧
    extIncidence diamondGraph ({0, 1, 3} : Finset (Fin 4)) ∈ pathCone diamondGraph := by
  have hP1 : IsInducedPath diamondGraph ({0, 1} : Finset (Fin 4)) :=
    isInducedPath_pair (by decide)
  have hP2 : IsInducedPath diamondGraph ({1, 3} : Finset (Fin 4)) :=
    isInducedPath_pair (by decide)
  have hu1 : IsPathExtremity diamondGraph ({0, 1} : Finset (Fin 4)) 1 := by
    rw [isPathExtremity_iff]
    refine ⟨by simp, fun a ha b hb hadj1 hadj2 ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
  have hu2 : IsPathExtremity diamondGraph ({1, 3} : Finset (Fin 4)) 1 := by
    rw [isPathExtremity_iff]
    refine ⟨by simp, fun a ha b hb hadj1 hadj2 ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
  have hu1_adj : diamondGraph.Adj 1 0 := by decide
  have hu2_adj : diamondGraph.Adj 1 3 := by decide
  have hunion : ({0, 1} : Finset (Fin 4)) ∪ {1, 3} = {0, 1, 3} := by decide
  have hclaim := adj_or_isInducedPath_union diamondGraph_isChordal hP1 hP2 hu1 hu2
    (by simp) (by simp) hu1_adj hu2_adj (by decide)
  have hnotadj : ¬ diamondGraph.Adj 0 3 := by decide
  have hP13 : IsInducedPath diamondGraph ({0, 1, 3} : Finset (Fin 4)) := by
    rw [← hunion]
    exact hclaim.resolve_left hnotadj
  exact ⟨hP13, extIncidence_mem_pathCone hP13⟩

/-! ### Positive Non-Empty Clique Facet Witness for Theorem 2.15 -/

/-- Non-degenerate positive facet witness for **Theorem 2.15**
(`pathInequality_isFacet_iff_inducedPathPolytope` and
`pathInequality_isFacet_iff_pathPolytopeSystem`): on `splitCounterexampleGraph 4` (a 9-vertex
chordal graph), the nonempty clique `K = splitCliqueOfFinset 4 {0}` (`|K| = 1`) in `N(w)` is
orbit-defining and its inequality defines a facet of `inducedPathPolytope`. -/
theorem theorem215_nonempty_clique_facet_witness :
    let G := splitCounterexampleGraph 4
    let w := splitUnivVert 4
    let K := splitCliqueOfFinset 4 ({0} : Finset (Fin 4))
    G.IsChordal ∧ K.Nonempty ∧
    (K : Set (Fin 9)) ⊆ G.neighborSet w ∧
    G.IsClique (K : Set (Fin 9)) ∧
    IsFacetDefining (inducedPathPolytope G) (pathInequalityVec G w K) 0 ∧
    IsOrbitDefiningClique G w (K : Set (Fin 9)) := by
  intro G w K
  have hcard : 3 ≤ (Finset.univ \ ({0} : Finset (Fin 4))).card := by decide
  obtain ⟨hfac, horb⟩ := splitCounterexampleGraph_isFacet_of_card_compl_ge_three 4 {0} hcard
  have hne : K.Nonempty := splitCliqueOfFinset_nonempty (Finset.singleton_nonempty 0)
  exact ⟨splitCounterexampleGraph_isChordal 4, hne,
    splitCliqueOfFinset_subset_neighbor 4 {0},
    splitCliqueOfFinset_isClique 4 {0},
    hfac, horb⟩

/-! ### Signed-Weight Claw Graph Witness for Corollaries 1.5 and 2.18 -/

/-- The 4-vertex claw graph `K₁,₃` (`0` adjacent to `1, 2, 3`) as a `UGraphInstance`. -/
def clawUGraph : UGraphInstance where
  n := 4
  adj u v := decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))
  symm u v := by simp [or_comm]
  loopless u := by simp

/-- Signed-weight claw instance with vertex weights `(-1, 3, 3, 3)`, edge weights `2` on all three
star edges, and threshold `k`. Its maximum induced tree (`{0, 1, 2, 3}`) has weight `14`, while its
maximum induced path (any 3-vertex path `{i, 0, j}`) has strictly smaller weight `9`. -/
def clawWeightedInstance (k : ℤ) : WeightedGraphInstance where
  g := clawUGraph
  vWeight v := if v.val = 0 then -1 else 3
  eWeight u v := if (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0) then 2 else 0
  eWeight_symm u v := by simp [or_comm]
  target := k

/-- Unconditional separating witness for **Corollaries 1.5 and 2.18**
(`MaxWeightedInducedTreeChordal`, `MaxWeightedInducedPathChordal`, `maxWeightInducedTreeOpt`,
`maxWeightInducedPathOpt`): on the chordal claw graph with signed vertex weights `(-1, 3, 3, 3)`
and edge weights `2`, the exact maximum induced-tree weight is `14` and the exact maximum
induced-path weight is `9`, so `k = 14` lies in `MaxWeightedInducedTreeChordal` but not in
`MaxWeightedInducedPathChordal`, while `k = 9` lies in both. -/
theorem claw_corollaries_15_218_witness :
    clawUGraph.graph.IsChordal ∧
    maxWeightInducedTreeOpt (clawWeightedInstance 14) = some 14 ∧
    maxWeightInducedPathOpt (clawWeightedInstance 9) = some 9 ∧
    clawWeightedInstance 14 ∈ MaxWeightedInducedTreeChordal ∧
    clawWeightedInstance 14 ∉ MaxWeightedInducedPathChordal ∧
    clawWeightedInstance 9 ∈ MaxWeightedInducedPathChordal ∧
    clawWeightedInstance 15 ∉ MaxWeightedInducedTreeChordal := by
  have htree14 : maxWeightInducedTreeOpt (clawWeightedInstance 14) = some 14 := by decide
  have htree15 : maxWeightInducedTreeOpt (clawWeightedInstance 15) = some 14 := by decide
  have hpath14 : maxWeightInducedPathOpt (clawWeightedInstance 14) = some 9 := by decide
  have hpath9 : maxWeightInducedPathOpt (clawWeightedInstance 9) = some 9 := by decide
  have hst14 := maxWeightInducedTreeOpt_spec (clawWeightedInstance 14)
  rw [htree14] at hst14
  obtain ⟨hch, _, ⟨Wt, hWtt, hWtw⟩, _⟩ := hst14
  have hst15 := maxWeightInducedTreeOpt_spec (clawWeightedInstance 15)
  rw [htree15] at hst15
  obtain ⟨_, _, _, hmaxt15⟩ := hst15
  have hsp14 := maxWeightInducedPathOpt_spec (clawWeightedInstance 14)
  rw [hpath14] at hsp14
  obtain ⟨_, _, _, hmaxp14⟩ := hsp14
  have hsp9 := maxWeightInducedPathOpt_spec (clawWeightedInstance 9)
  rw [hpath9] at hsp9
  obtain ⟨_, _, ⟨Wp, hWpp, hWpw⟩, _⟩ := hsp9
  refine ⟨hch, htree14, hpath9, ?_, ?_, ?_, ?_⟩
  · refine ⟨hch, Wt, hWtt, ?_⟩
    change (14 : ℤ) ≤ inducedSubgraphWeight (clawWeightedInstance 14) Wt
    omega
  · rintro ⟨_, W, hWp, hle⟩
    have hle9 := hmaxp14 W hWp
    change (14 : ℤ) ≤ inducedSubgraphWeight (clawWeightedInstance 14) W at hle
    omega
  · refine ⟨hch, Wp, hWpp, ?_⟩
    change (9 : ℤ) ≤ inducedSubgraphWeight (clawWeightedInstance 9) Wp
    omega
  · rintro ⟨_, W, hWt, hle⟩
    have hle14 := hmaxt15 W hWt
    change (15 : ℤ) ≤ inducedSubgraphWeight (clawWeightedInstance 15) W at hle
    omega

end Papers.arxiv_2512_08554
