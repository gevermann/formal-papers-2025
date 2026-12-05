module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Treedepth
public import PaperLib.Combinatorics.SimpleGraph.TreeOrder
public import PaperLib.Combinatorics.SimpleGraph.PTreedepthColoring
public import Papers.arxiv_2511_10230.Defs
public import Papers.arxiv_2511_10230.FarnessAndCopies

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to Degree-Preserving Bounded-Treedepth Copy Subgraphs

This module formalizes the subgraph-reduction lemmas from Sections 3.1 and 3.2 (and Appendix A) of
Humeau, Kanté, Mock, Picavet, and Vigny, *"Testing $H$-freeness on sparse graphs, the case of
bounded expansion"* (`arXiv:2511.10230v1`):

1. **Active-vertex union graphs `activeCopyUnionGraph ℋ` and $\varepsilon'$-farness**:
   `card_edgeFinset_activeCopyUnionGraph`,
   `card_edgeFinset_copyUnionGraph_le_mul_card_copyUnionVerts`,
   `isEpsFarSubgraphFree_activeCopyUnionGraph_of_card_le`, and
   `isEpsFarSubgraphFree_activeCopyUnionGraph_of_mul_card_le`.
2. **Pruning low-degree vertices in degenerate graphs**:
   `div_four_mul_le_one_of_isEdgeDisjointFamily`, `exists_degreePreserving_subset`,
   `exists_degreePreservingCopySet_of_isSubgraphDegenerate`,
   `exists_degreePreservingCopySet_of_isDegenerate`,
   `exists_degreePreservingCopySet_of_isEpsFarSubgraphFree`, and
   `counterexample_lemma33_isolated_vertex`.
3. **Reduction to bounded treedepth via $p$-treedepth colorings**:
   `copyColorTuple`, `exists_colorTuple_fiber_card_le`,
   `exists_subset_treedepth_le_of_admitsPTreedepthColoring_copyUnionGraph`,
   `exists_subset_treedepth_le_of_admitsPTreedepthColoring`,
   `exists_edgeDisjoint_treedepth_le_of_admitsPTreedepthColoring`, and
   `IsBoundedExpansionClass.exists_edgeDisjoint_treedepth_le`.
4. **Combined bounded-expansion-to-bounded-treedepth reduction**:
   `exists_treedepth_le_and_degreePreservingCopySet_of_isEpsFarSubgraphFree`,
   `exists_treedepth_le_and_degreePreservingCopySet_of_admitsPTreedepthColoring`, and
   `IsBoundedExpansionClass.exists_treedepth_le_and_degreePreservingCopySet`.

## Main declarations

* `card_edgeFinset_activeCopyUnionGraph`,
  `card_edgeFinset_copyUnionGraph_le_mul_card_copyUnionVerts`,
  `isEpsFarSubgraphFree_activeCopyUnionGraph_of_card_le`,
  `isEpsFarSubgraphFree_activeCopyUnionGraph_of_mul_card_le`: active union graph edge counts,
  degeneracy edge bounds, and induced $\varepsilon'$-farness.
* `div_four_mul_le_one_of_isEdgeDisjointFamily`, `exists_degreePreserving_subset`,
  `exists_degreePreservingCopySet_of_isSubgraphDegenerate`,
  `exists_degreePreservingCopySet_of_isDegenerate`,
  `exists_degreePreservingCopySet_of_isEpsFarSubgraphFree`,
  `counterexample_lemma33_isolated_vertex`: low-degree vertex pruning and isolated-vertex
  counterexample.
* `copyColorTuple`, `exists_colorTuple_fiber_card_le`,
  `exists_subset_treedepth_le_of_admitsPTreedepthColoring_copyUnionGraph`,
  `exists_subset_treedepth_le_of_admitsPTreedepthColoring`,
  `exists_edgeDisjoint_treedepth_le_of_admitsPTreedepthColoring`,
  `IsBoundedExpansionClass.exists_edgeDisjoint_treedepth_le`: reduction to bounded treedepth via
  $p$-treedepth colorings.
* `exists_treedepth_le_and_degreePreservingCopySet_of_isEpsFarSubgraphFree`,
  `exists_treedepth_le_and_degreePreservingCopySet_of_admitsPTreedepthColoring`,
  `IsBoundedExpansionClass.exists_treedepth_le_and_degreePreservingCopySet`: combined
  bounded-expansion-to-bounded-treedepth reduction.

## Source correspondence

* Lemma 3.3 (`\label{lem:copy-high-degree}`, `3-graph-version.tex:87-92` &
  `6-conf-appendix.tex:46-84`) ↔ `exists_degreePreserving_subset`,
  `exists_degreePreservingCopySet_of_isSubgraphDegenerate`,
  `exists_degreePreservingCopySet_of_isDegenerate`, `div_four_mul_le_one_of_isEdgeDisjointFamily`,
  `counterexample_lemma33_isolated_vertex`.
* Corollary 3.5 copy-set construction (`\label{cor:sec31}`, `3-graph-version.tex:99-115`) ↔
  `exists_degreePreservingCopySet_of_isEpsFarSubgraphFree`.
* Lemma 3.6 (`\label{lem:sub-graph-bd-tree-depth}`, `3-graph-version.tex:137-164`) ↔
  `copyColorTuple`, `exists_colorTuple_fiber_card_le`,
  `exists_subset_treedepth_le_of_admitsPTreedepthColoring_copyUnionGraph`,
  `exists_subset_treedepth_le_of_admitsPTreedepthColoring`,
  `exists_edgeDisjoint_treedepth_le_of_admitsPTreedepthColoring`,
  `IsBoundedExpansionClass.exists_edgeDisjoint_treedepth_le`.
* Lemma 3.7 copy-set construction (`\label{lem:reduction_tree-depth}`,
  `3-graph-version.tex:167-184`) ↔
  `exists_treedepth_le_and_degreePreservingCopySet_of_isEpsFarSubgraphFree`,
  `exists_treedepth_le_and_degreePreservingCopySet_of_admitsPTreedepthColoring`,
  `IsBoundedExpansionClass.exists_treedepth_le_and_degreePreservingCopySet`.

## Formalization Notes

* In Lemma 3.3 (`3-graph-version.tex:87-92`, `6-conf-appendix.tex:63-65`), bounding the number of
  copies in $\mathcal{H}'$ incident to a removed vertex $v$ by $\deg^{G[\mathcal{H}']}(v)$
  requires the standing reduction (`2-prelim.tex:153, 158`, `3-graph-version.tex:94-95`) that $H$
  has no isolated vertices (`HasNoIsolatedVertices H`). Without `HasNoIsolatedVertices H`,
  Lemma 3.3 is false (`counterexample_lemma33_isolated_vertex`: $H = K_2 \sqcup K_1$,
  $G = K_{1,3} \sqcup K_2$, $\alpha = 1/2$, $d = 1$).
* In Lemma 3.6 (`3-graph-version.tex:137-164`), the active-vertex union graph
  `activeCopyUnionGraph ℋ'` has treedepth at most $|V(H)|$, whereas the ambient union graph
  `copyUnionGraph ℋ'` on all of $V(G)$ has treedepth at most $\max(|V(H)|, 1)$ (so
  `treedepth (copyUnionGraph ℋ') ≤ |V(H)|` whenever $V(H)$ is nonempty, e.g., when $E(H)$ is
  nonempty).
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

variable {W V : Type*}

/-! ### 1. Active-Vertex Union Graphs and Farness of Copy-Union Subgraphs -/

section ActiveUnionFarness

/-- Mapping an edge of `activeCopyUnionGraph ℋ` back into `copyUnionGraph ℋ` gives an edge
bijection between the active union graph and the ambient union graph. -/
theorem card_edgeFinset_activeCopyUnionGraph [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    (ℋ : Finset (SimpleGraph.Copy H G)) :
    (activeCopyUnionGraph ℋ).edgeFinset.card = (copyUnionGraph ℋ).edgeFinset.card := by
  let emb : Sym2 (copyUnionVerts ℋ) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hmap : (activeCopyUnionGraph ℋ).edgeFinset.map emb = (copyUnionGraph ℋ).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      rw [Finset.mem_map, mem_edgeFinset, mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ u' w' =>
          rw [mem_edgeFinset, mem_edgeSet, activeCopyUnionGraph_adj] at he'
          change s(u'.1, w'.1) = s(u, w) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm
      · intro huw
        obtain ⟨hu, hw⟩ := copyUnionGraph_adj_mem_copyUnionVerts huw
        refine ⟨s(⟨u, hu⟩, ⟨w, hw⟩), ?_, rfl⟩
        rw [mem_edgeFinset, mem_edgeSet, activeCopyUnionGraph_adj]
        exact huw
  rw [← hmap, Finset.card_map]

/-- If `G` is `d`-subgraph-degenerate, then the union subgraph `G[ℋ]` has at most
`d · |V(G[ℋ])|` edges. -/
theorem card_edgeFinset_copyUnionGraph_le_mul_card_copyUnionVerts [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {d : ℕ} (hdeg : G.IsSubgraphDegenerate d) (ℋ : Finset (SimpleGraph.Copy H G)) :
    (copyUnionGraph ℋ).edgeFinset.card ≤ d * (copyUnionVerts ℋ).card := by
  rw [← card_edgeFinset_activeCopyUnionGraph ℋ]
  have hact_deg : (activeCopyUnionGraph ℋ).IsSubgraphDegenerate d :=
    hdeg.of_hom_injective
      ⟨Subtype.val, fun hadj ↦ copyUnionGraph_le ℋ (activeCopyUnionGraph_adj.mp hadj)⟩
      Subtype.val_injective
  exact hact_deg.isDegenerate.card_edgeFinset_le.trans_eq
    (congrArg (d * ·) (Fintype.card_coe (copyUnionVerts ℋ)))

private theorem copyEdgeFinset_map_copyInActiveCopyUnionGraph [Fintype W] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {e : Sym2 (copyUnionVerts ℋ)} (he : e ∈ copyEdgeFinset (copyInActiveCopyUnionGraph hh)) :
    Sym2.map Subtype.val e ∈ copyEdgeFinset h := by
  rw [mem_copyEdgeFinset] at he
  rcases he with ⟨e', he', rfl⟩
  induction e' using Sym2.ind with
  | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet] at he'
    rw [copyEdgeEmbedding_mk]
    change s((copyInActiveCopyUnionGraph hh a : V), (copyInActiveCopyUnionGraph hh b : V)) ∈
      copyEdgeFinset h
    rw [coe_copyInActiveCopyUnionGraph_apply, coe_copyInActiveCopyUnionGraph_apply,
      mk_mem_copyEdgeFinset_iff]
    exact he'

/-- If `ℋ` is a nonempty pairwise edge-disjoint family of copies of `H` in `G` (where `H` has at
least one edge) satisfying `β · |copyUnionVerts ℋ| ≤ |ℋ|` for `β > 0`, then
`activeCopyUnionGraph ℋ` is `(β / 2)`-far from being `H`-free. -/
theorem isEpsFarSubgraphFree_activeCopyUnionGraph_of_card_le [Fintype W] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (hne : ℋ.Nonempty) (he : H.edgeFinset.Nonempty)
    (hdisj : IsEdgeDisjointFamily ℋ) {β : ℝ} (hβ : 0 < β)
    (hcard : β * ((copyUnionVerts ℋ).card : ℝ) ≤ (ℋ.card : ℝ)) :
    IsEpsFarSubgraphFree H (β / 2) (activeCopyUnionGraph ℋ) := by
  classical
  have hverts2 : 2 ≤ (copyUnionVerts ℋ).card := by
    rcases hne with ⟨h₀, hh₀⟩
    have hsub : copyVertexFinset h₀ ⊆ copyUnionVerts ℋ := by
      intro v hv
      rw [mem_copyVertexFinset] at hv
      rcases hv with ⟨a, rfl⟩
      exact mem_copyUnionVerts.mpr ⟨h₀, hh₀, a, rfl⟩
    calc
      2 ≤ Fintype.card W := two_le_card_of_edgeFinset_nonempty he
      _ = (copyVertexFinset h₀).card := (card_copyVertexFinset h₀).symm
      _ ≤ (copyUnionVerts ℋ).card := Finset.card_le_card hsub
  have hverts_pos_nat : 0 < (copyUnionVerts ℋ).card := lt_of_lt_of_le (by decide) hverts2
  have hverts_pos : (0 : ℝ) < ((copyUnionVerts ℋ).card : ℝ) := Nat.cast_pos.mpr hverts_pos_nat
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hverts_pos_nat
  rw [isEpsFarSubgraphFree_iff]
  intro F hF
  rw [Fintype.card_coe] at hF
  have hFlt_real : (F.card : ℝ) < (ℋ.card : ℝ) := by
    have hhalf : (β / 2) * ((copyUnionVerts ℋ).card : ℝ) <
        β * ((copyUnionVerts ℋ).card : ℝ) :=
      mul_lt_mul_of_pos_right (half_lt_self hβ) hverts_pos
    linarith
  have hFlt : F.card < ℋ.card := Nat.cast_lt.mp hFlt_real
  have hex_disj :
      ∃ h : SimpleGraph.Copy H G, ∃ hh : h ∈ ℋ,
        Disjoint (copyEdgeFinset (copyInActiveCopyUnionGraph hh)) F := by
    by_contra hnot
    have hex : ∀ h : SimpleGraph.Copy H G, ∃ e : Sym2 (copyUnionVerts ℋ),
        ∀ hh : h ∈ ℋ, e ∈ F ∧ e ∈ copyEdgeFinset (copyInActiveCopyUnionGraph hh) := by
      intro h
      by_cases hh : h ∈ ℋ
      · have hnd : ¬ Disjoint (copyEdgeFinset (copyInActiveCopyUnionGraph hh)) F :=
          fun hd ↦ hnot ⟨h, hh, hd⟩
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨e, he1, he2⟩
        exact ⟨e, fun _ ↦ ⟨he2, he1⟩⟩
      · exact ⟨s(⟨v₀, hv₀⟩, ⟨v₀, hv₀⟩), fun hh' ↦ False.elim (hh hh')⟩
    choose f hf using hex
    have hle_F : ℋ.card ≤ F.card := by
      refine Finset.card_le_card_of_injOn f (fun h hh ↦ (hf h hh).1) ?_
      intro h₁ hh₁ h₂ hh₂ hfeq
      by_contra hne_copy
      have he1 : Sym2.map Subtype.val (f h₁) ∈ copyEdgeFinset h₁ :=
        copyEdgeFinset_map_copyInActiveCopyUnionGraph hh₁ (hf h₁ hh₁).2
      have he2 : Sym2.map Subtype.val (f h₁) ∈ copyEdgeFinset h₂ :=
        hfeq ▸ copyEdgeFinset_map_copyInActiveCopyUnionGraph hh₂ (hf h₂ hh₂).2
      exact Finset.disjoint_left.mp
        (isEdgeDisjointFamily_iff.mp hdisj h₁ hh₁ h₂ hh₂ hne_copy) he1 he2
    omega
  rcases hex_disj with ⟨h, hh, hdisjF⟩
  rw [not_free]
  refine ⟨copyLiftOfSubset (copyInActiveCopyUnionGraph hh) (fun {a b} hadj ↦ ?_)⟩
  rw [deleteEdges_adj, Finset.mem_coe]
  refine ⟨(copyInActiveCopyUnionGraph hh).toHom.map_adj hadj, ?_⟩
  intro hmem
  exact Finset.disjoint_left.mp hdisjF
    ((mk_mem_copyEdgeFinset_iff (copyInActiveCopyUnionGraph hh)).mpr hadj) hmem

/-- Corollary of `isEpsFarSubgraphFree_activeCopyUnionGraph_of_card_le` when the cardinality lower
bound is given in terms of `|V(G)|` rather than `|copyUnionVerts ℋ|`. -/
theorem isEpsFarSubgraphFree_activeCopyUnionGraph_of_mul_card_le [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (he : H.edgeFinset.Nonempty)
    (hdisj : IsEdgeDisjointFamily ℋ) {α : ℝ} (hα : 0 < α) (hV : 0 < Fintype.card V)
    (hcard : α * (Fintype.card V : ℝ) ≤ (ℋ.card : ℝ)) :
    IsEpsFarSubgraphFree H (α / 2) (activeCopyUnionGraph ℋ) := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  have hcard_pos : (0 : ℝ) < (ℋ.card : ℝ) := lt_of_lt_of_le (mul_pos hα hV_pos) hcard
  have hne : ℋ.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  have hverts_le : ((copyUnionVerts ℋ).card : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ (copyUnionVerts ℋ))
  have hcard' : α * ((copyUnionVerts ℋ).card : ℝ) ≤ (ℋ.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hverts_le hα.le).trans hcard
  exact isEpsFarSubgraphFree_activeCopyUnionGraph_of_card_le hne he hdisj hα hcard'

end ActiveUnionFarness

/-! ### 2. Pruning Low-Degree Vertices in Degenerate Graphs -/

section DegreePruning

/-- If `ℋ` is an edge-disjoint family of copies of a nonempty-edge graph `H` in a `d`-subgraph-
degenerate graph `G` (`d > 0`, `|V(G)| > 0`) with `α · |V(G)| ≤ |ℋ|`, then `α / (4 d) ≤ 1`. -/
theorem div_four_mul_le_one_of_isEdgeDisjointFamily [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    (he : H.edgeFinset.Nonempty) {d : ℕ} (hd : 0 < d) (hdeg : G.IsSubgraphDegenerate d)
    (hV : 0 < Fintype.card V) {α : ℝ} {ℋ : Finset (SimpleGraph.Copy H G)}
    (hdisj : IsEdgeDisjointFamily ℋ)
    (hcard : α * (Fintype.card V : ℝ) ≤ (ℋ.card : ℝ)) :
    α / (4 * (d : ℝ)) ≤ 1 := by
  classical
  have hE_pos : 1 ≤ H.edgeFinset.card := he.card_pos
  have hℋ_le_union : ℋ.card ≤ (copyUnionGraph ℋ).edgeFinset.card := by
    rw [card_edgeFinset_copyUnionGraph_of_isEdgeDisjointFamily hdisj]
    exact Nat.le_mul_of_pos_right _ hE_pos
  have hunion_le_G : (copyUnionGraph ℋ).edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono (copyUnionGraph_le ℋ))
  have hG_le : G.edgeFinset.card ≤ d * Fintype.card V :=
    hdeg.isDegenerate.card_edgeFinset_le
  have hℋ_le : (ℋ.card : ℝ) ≤ (d : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast (hℋ_le_union.trans (hunion_le_G.trans hG_le))
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  have hα_le_d : α ≤ (d : ℝ) := le_of_mul_le_mul_right (hcard.trans hℋ_le) hV_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_one (by positivity)]
  linarith

/-- Iterative vertex-pruning procedure for edge-disjoint copy families: given a finite
edge-disjoint family `ℋ` of copies of a graph `H` with no isolated vertices and any threshold
`c : ℝ`, repeatedly removing all copies incident to a vertex `v ∈ copyUnionVerts ℋ'` violating
`deg^{G[ℋ']}(v) ≥ c · deg^G(v)` terminates at a subfamily `ℋ' ⊆ ℋ` and removed vertex set `R`
satisfying `|(ℋ \ ℋ')| ≤ ∑ v ∈ R, c · deg^G(v)` and `c`-degree preservation on
`copyUnionVerts ℋ'`. -/
theorem exists_degreePreserving_subset [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : HasNoIsolatedVertices H) {ℋ : Finset (SimpleGraph.Copy H G)}
    (hdisj : IsEdgeDisjointFamily ℋ) (c : ℝ) :
    ∃ (ℋ' : Finset (SimpleGraph.Copy H G)) (R : Finset V),
      ℋ' ⊆ ℋ ∧
      ((ℋ \ ℋ').card : ℝ) ≤ ∑ v ∈ R, c * (G.degree v : ℝ) ∧
      ∀ v ∈ copyUnionVerts ℋ', IsDegreePreservedVertex G (copyUnionGraph ℋ') c v := by
  classical
  have hind : ∀ (k : ℕ) (ℋ' : Finset (SimpleGraph.Copy H G)) (R : Finset V),
      ℋ'.card ≤ k →
      ℋ' ⊆ ℋ →
      (∀ v ∈ R, v ∉ copyUnionVerts ℋ') →
      ((ℋ \ ℋ').card : ℝ) ≤ ∑ v ∈ R, c * (G.degree v : ℝ) →
      ∃ (ℋ'' : Finset (SimpleGraph.Copy H G)) (R'' : Finset V),
        ℋ'' ⊆ ℋ ∧
        ((ℋ \ ℋ'').card : ℝ) ≤ ∑ v ∈ R'', c * (G.degree v : ℝ) ∧
        ∀ v ∈ copyUnionVerts ℋ'', IsDegreePreservedVertex G (copyUnionGraph ℋ'') c v := by
    intro k
    induction k with
    | zero =>
      intro ℋ' R hcard hsub _ hrem
      have hempty : ℋ' = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨ℋ', R, hsub, hrem, ?_⟩
      intro v hv
      rw [hempty, copyUnionVerts_def, Finset.biUnion_empty] at hv
      exact False.elim (Finset.notMem_empty v hv)
    | succ k ih =>
      intro ℋ' R hcard hsub hR hrem
      by_cases hall : ∀ v ∈ copyUnionVerts ℋ', IsDegreePreservedVertex G (copyUnionGraph ℋ') c v
      · exact ⟨ℋ', R, hsub, hrem, hall⟩
      · push Not at hall
        rcases hall with ⟨v, hv, hnotdeg⟩
        rw [isDegreePreservedVertex_iff, not_le] at hnotdeg
        have hvR : v ∉ R := fun hmem ↦ hR v hmem hv
        let ℋ₁ : Finset (SimpleGraph.Copy H G) := ℋ'.filter (fun h ↦ v ∉ copyVertexFinset h)
        let F_v : Finset (SimpleGraph.Copy H G) := ℋ'.filter (fun h ↦ v ∈ copyVertexFinset h)
        let R₁ : Finset V := insert v R
        have hℋ₁_sub_ℋ' : ℋ₁ ⊆ ℋ' := Finset.filter_subset _ ℋ'
        have hℋ₁_sub : ℋ₁ ⊆ ℋ := hℋ₁_sub_ℋ'.trans hsub
        have hcard₁ : ℋ₁.card ≤ k := by
          obtain ⟨h₀, hh₀, a, rfl⟩ := mem_copyUnionVerts.mp hv
          have hh₀_mem : h₀ a ∈ copyVertexFinset h₀ := apply_mem_copyVertexFinset h₀ a
          have hh₀_not : h₀ ∉ ℋ₁ := by
            rw [Finset.mem_filter, not_and]
            exact fun _ hnot ↦ hnot hh₀_mem
          have hssub : ℋ₁ ⊂ ℋ' :=
            Finset.ssubset_iff_of_subset hℋ₁_sub_ℋ' |>.mpr ⟨h₀, hh₀, hh₀_not⟩
          have hlt : ℋ₁.card < ℋ'.card := Finset.card_lt_card hssub
          omega
        have hR₁ : ∀ u ∈ R₁, u ∉ copyUnionVerts ℋ₁ := by
          intro u hu
          rw [Finset.mem_insert] at hu
          rcases hu with rfl | huR
          · intro hmem
            obtain ⟨h, hh, a, rfl⟩ := mem_copyUnionVerts.mp hmem
            have hh' := Finset.mem_filter.mp hh
            exact hh'.2 (apply_mem_copyVertexFinset h a)
          · exact fun hmem ↦ hR u huR (copyUnionVerts_mono hℋ₁_sub_ℋ' hmem)
        have hrem₁ : ((ℋ \ ℋ₁).card : ℝ) ≤ ∑ u ∈ R₁, c * (G.degree u : ℝ) := by
          have hsdiff_sub : ℋ \ ℋ₁ ⊆ (ℋ \ ℋ') ∪ F_v := by
            intro h hh
            rw [Finset.mem_sdiff] at hh
            rw [Finset.mem_union, Finset.mem_sdiff]
            by_cases hh' : h ∈ ℋ'
            · right
              rw [Finset.mem_filter]
              refine ⟨hh', ?_⟩
              by_contra hnotv
              exact hh.2 (Finset.mem_filter.mpr ⟨hh', hnotv⟩)
            · left
              exact ⟨hh.1, hh'⟩
          have hcard_sdiff : (ℋ \ ℋ₁).card ≤ (ℋ \ ℋ').card + F_v.card :=
            (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
          have hFv_le : F_v.card ≤ (copyUnionGraph ℋ').degree v :=
            card_filter_mem_le_degree_copyUnionGraph hno (hdisj.subset hsub) v
          have hcard_sdiff_real :
              ((ℋ \ ℋ₁).card : ℝ) ≤ ((ℋ \ ℋ').card : ℝ) + (F_v.card : ℝ) := by
            exact_mod_cast hcard_sdiff
          have hFv_real : (F_v.card : ℝ) ≤ c * (G.degree v : ℝ) :=
            (Nat.cast_le.mpr hFv_le).trans hnotdeg.le
          rw [Finset.sum_insert hvR]
          linarith
        exact ih ℋ₁ R₁ hcard₁ hℋ₁_sub hR₁ hrem₁
  refine hind ℋ.card ℋ ∅ le_rfl (Finset.Subset.refl ℋ)
    (fun _ hv ↦ False.elim (Finset.notMem_empty _ hv)) ?_
  simp

/-- Pruning low-degree vertices in a `d`-subgraph-degenerate graph (`d > 0`): if `H` has at least
one edge and no isolated vertices and `ℋ` is an edge-disjoint family of copies of `H` in `G` with
`|ℋ| ≥ α |V(G)|`, then there exists an edge-disjoint subfamily `ℋ' ⊆ ℋ` with
`|ℋ'| ≥ α |V(G)| / 2` such that `G[ℋ']` is `(α / (4 d))`-degree preserving in `G`. -/
theorem exists_degreePreservingCopySet_of_isSubgraphDegenerate [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H)
    {d : ℕ} (hd : 0 < d) (hdeg : G.IsSubgraphDegenerate d)
    {α : ℝ} {ℋ : Finset (SimpleGraph.Copy H G)} (hdisj : IsEdgeDisjointFamily ℋ)
    (hcard : α * (Fintype.card V : ℝ) ≤ (ℋ.card : ℝ)) :
    ∃ ℋ' : Finset (SimpleGraph.Copy H G),
      ℋ' ⊆ ℋ ∧
      IsEdgeDisjointFamily ℋ' ∧
      α * (Fintype.card V : ℝ) / 2 ≤ (ℋ'.card : ℝ) ∧
      IsDegreePreservingCopySet G ℋ' (α / (4 * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hα : 0 ≤ α
  · obtain ⟨ℋ', R, hsub, hrem, hpres⟩ :=
      exists_degreePreserving_subset (G := G) hno hdisj (α / (4 * (d : ℝ)))
    have hdisj' : IsEdgeDisjointFamily ℋ' := hdisj.subset hsub
    have hR_le_univ :
        ∑ v ∈ R, (α / (4 * (d : ℝ))) * (G.degree v : ℝ) ≤
          ∑ v : V, (α / (4 * (d : ℝ))) * (G.degree v : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
    have hsum_deg :
        ∑ v : V, (α / (4 * (d : ℝ))) * (G.degree v : ℝ) =
          (α / (4 * (d : ℝ))) * (2 * (G.edgeFinset.card : ℝ)) := by
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hedges_G : (G.edgeFinset.card : ℝ) ≤ (d : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hdeg.isDegenerate.card_edgeFinset_le
    have hrem_bound : ((ℋ \ ℋ').card : ℝ) ≤ α * (Fintype.card V : ℝ) / 2 := by
      have h1 : (α / (4 * (d : ℝ))) * (2 * (G.edgeFinset.card : ℝ)) ≤
          (α / (4 * (d : ℝ))) * (2 * ((d : ℝ) * (Fintype.card V : ℝ))) := by
        have hcoef : 0 ≤ (α / (4 * (d : ℝ))) * 2 := by positivity
        nlinarith
      have h2 : (α / (4 * (d : ℝ))) * (2 * ((d : ℝ) * (Fintype.card V : ℝ))) =
          α * (Fintype.card V : ℝ) / 2 := by
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hEq : (α / (4 * (d : ℝ))) * (2 * ((d : ℝ) * (Fintype.card V : ℝ))) =
            (α * (Fintype.card V : ℝ) / 2) * ((d : ℝ) / (d : ℝ)) := by ring
        rw [hEq, div_self hd_ne, mul_one]
      linarith
    have hcard_split : (ℋ.card : ℝ) ≤ ((ℋ \ ℋ').card : ℝ) + (ℋ'.card : ℝ) := by
      have hnat : ℋ.card ≤ (ℋ \ ℋ').card + ℋ'.card := by
        simpa [Finset.sdiff_union_of_subset hsub] using Finset.card_union_le (ℋ \ ℋ') ℋ'
      exact_mod_cast hnat
    have hcard' : α * (Fintype.card V : ℝ) / 2 ≤ (ℋ'.card : ℝ) := by linarith
    have hverts_card :
        (α / (4 * (d : ℝ))) * (Fintype.card V : ℝ) ≤ ((copyUnionVerts ℋ').card : ℝ) := by
      have hE_pos : 1 ≤ H.edgeFinset.card := he.card_pos
      have h1 : ℋ'.card ≤ (copyUnionGraph ℋ').edgeFinset.card := by
        rw [card_edgeFinset_copyUnionGraph_of_isEdgeDisjointFamily hdisj']
        exact Nat.le_mul_of_pos_right _ hE_pos
      have h2 : (copyUnionGraph ℋ').edgeFinset.card ≤ d * (copyUnionVerts ℋ').card :=
        card_edgeFinset_copyUnionGraph_le_mul_card_copyUnionVerts hdeg ℋ'
      have h12 : (ℋ'.card : ℝ) ≤ (d : ℝ) * ((copyUnionVerts ℋ').card : ℝ) := by
        exact_mod_cast h1.trans h2
      have h3 : α * (Fintype.card V : ℝ) / (2 * (d : ℝ)) ≤ ((copyUnionVerts ℋ').card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        calc α * (Fintype.card V : ℝ)
            ≤ 2 * (ℋ'.card : ℝ) := by linarith
          _ ≤ 2 * ((d : ℝ) * ((copyUnionVerts ℋ').card : ℝ)) := by linarith
          _ = ((copyUnionVerts ℋ').card : ℝ) * (2 * (d : ℝ)) := by ring
      have h4 : (α / (4 * (d : ℝ))) * (Fintype.card V : ℝ) ≤
          α * (Fintype.card V : ℝ) / (2 * (d : ℝ)) := by
        have hnonneg : 0 ≤ α * (Fintype.card V : ℝ) / (2 * (d : ℝ)) := by positivity
        have hEq : (α / (4 * (d : ℝ))) * (Fintype.card V : ℝ) =
            (α * (Fintype.card V : ℝ) / (2 * (d : ℝ))) / 2 := by ring
        linarith
      exact h4.trans h3
    exact ⟨ℋ', hsub, hdisj', hcard', isDegreePreservingCopySet_iff.mpr ⟨hpres, hverts_card⟩⟩
  · push Not at hα
    refine ⟨ℋ, Finset.Subset.refl ℋ, hdisj, ?_, isDegreePreservingCopySet_iff.mpr ⟨?_, ?_⟩⟩
    · have h0 : α * (Fintype.card V : ℝ) / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hα.le (Nat.cast_nonneg _))
          (by norm_num)
      exact h0.trans (Nat.cast_nonneg _)
    · intro v _
      rw [isDegreePreservedVertex_iff]
      have h0 : (α / (4 * (d : ℝ))) * (G.degree v : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg hα.le (by positivity)) (Nat.cast_nonneg _)
      exact h0.trans (Nat.cast_nonneg _)
    · have h0 : (α / (4 * (d : ℝ))) * (Fintype.card V : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg hα.le (by positivity)) (Nat.cast_nonneg _)
      exact h0.trans (Nat.cast_nonneg _)

/-- Low-degree vertex pruning stated in terms of `G.IsDegenerate d`. -/
theorem exists_degreePreservingCopySet_of_isDegenerate [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H)
    {d : ℕ} (hd : 0 < d) (hdeg : G.IsDegenerate d)
    {α : ℝ} {ℋ : Finset (SimpleGraph.Copy H G)} (hdisj : IsEdgeDisjointFamily ℋ)
    (hcard : α * (Fintype.card V : ℝ) ≤ (ℋ.card : ℝ)) :
    ∃ ℋ' : Finset (SimpleGraph.Copy H G),
      ℋ' ⊆ ℋ ∧
      IsEdgeDisjointFamily ℋ' ∧
      α * (Fintype.card V : ℝ) / 2 ≤ (ℋ'.card : ℝ) ∧
      IsDegreePreservingCopySet G ℋ' (α / (4 * (d : ℝ))) :=
  exists_degreePreservingCopySet_of_isSubgraphDegenerate he hno hd hdeg.isSubgraphDegenerate
    hdisj hcard

private theorem card_pos_of_isEpsFarSubgraphFree [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {ε : ℝ} {G : SimpleGraph V}
    (he : H.edgeFinset.Nonempty) (hfar : IsEpsFarSubgraphFree H ε G) :
    0 < Fintype.card V := by
  classical
  by_contra hV0
  have hVeq : Fintype.card V = 0 := Nat.eq_zero_of_not_pos hV0
  have h0 : ((∅ : Finset (Sym2 V)).card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    simp [hVeq]
  have hnot := (isEpsFarSubgraphFree_iff.mp hfar) ∅ h0
  rw [Finset.coe_empty, deleteEdges_empty, not_free] at hnot
  rcases hnot with ⟨h⟩
  have hle : Fintype.card W ≤ Fintype.card V := Fintype.card_le_of_injective h h.injective
  have h2 : 2 ≤ Fintype.card W := two_le_card_of_edgeFinset_nonempty he
  omega

/-- Copy-set extraction for degenerate graphs that are `ε`-far from being `H`-free: if `H` has at
least one edge and no isolated vertices, and `G` is `d`-subgraph-degenerate (`d > 0`) and `ε`-far
from being `H`-free, then there exists an edge-disjoint family `ℋ` of at least
`ε |V(G)| / (2 |E(H)|)` copies of `H` in `G` such that `G[ℋ]` is `(ε / (4 d |E(H)|))`-degree
preserving in `G`, with `ε / (4 d |E(H)|) ≤ 1`, and whenever `0 < ε`, `activeCopyUnionGraph ℋ` is
`(ε / (4 |E(H)|))`-far from being `H`-free. -/
theorem exists_degreePreservingCopySet_of_isEpsFarSubgraphFree [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H)
    {d : ℕ} (hd : 0 < d) (hdeg : G.IsSubgraphDegenerate d)
    {ε : ℝ} (hfar : IsEpsFarSubgraphFree H ε G) :
    ∃ ℋ : Finset (SimpleGraph.Copy H G),
      IsEdgeDisjointFamily ℋ ∧
      ε * (Fintype.card V : ℝ) / (2 * (H.edgeFinset.card : ℝ)) ≤ (ℋ.card : ℝ) ∧
      IsDegreePreservingCopySet G ℋ (ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ))) ∧
      ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ)) ≤ 1 ∧
      (0 < ε →
        IsEpsFarSubgraphFree H (ε / (4 * (H.edgeFinset.card : ℝ))) (activeCopyUnionGraph ℋ)) := by
  obtain ⟨ℋ₀, hdisj₀, hcard₀⟩ := exists_edgeDisjoint_copies_of_isEpsFarSubgraphFree hfar he
  have hcard₀' : (ε / (H.edgeFinset.card : ℝ)) * (Fintype.card V : ℝ) ≤ (ℋ₀.card : ℝ) := by
    rwa [div_mul_eq_mul_div]
  obtain ⟨ℋ, _, hdisj, hcard, hpres⟩ :=
    exists_degreePreservingCopySet_of_isSubgraphDegenerate he hno hd hdeg hdisj₀ hcard₀'
  have hV_pos : 0 < Fintype.card V := card_pos_of_isEpsFarSubgraphFree he hfar
  have hcard_eq : (ε / (H.edgeFinset.card : ℝ)) * (Fintype.card V : ℝ) / 2 =
      ε * (Fintype.card V : ℝ) / (2 * (H.edgeFinset.card : ℝ)) := by ring
  have hpres_eq : (ε / (H.edgeFinset.card : ℝ)) / (4 * (d : ℝ)) =
      ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ)) := by ring
  have hc_le_one : ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ)) ≤ 1 := by
    rw [← hpres_eq]
    exact div_four_mul_le_one_of_isEdgeDisjointFamily he hd hdeg hV_pos hdisj₀ hcard₀'
  refine ⟨ℋ, hdisj, hcard_eq ▸ hcard, hpres_eq ▸ hpres, hc_le_one, fun hε ↦ ?_⟩
  have hE_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  let β : ℝ := ε / (2 * (H.edgeFinset.card : ℝ))
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_card : β * (Fintype.card V : ℝ) ≤ (ℋ.card : ℝ) := by
    have hEq : β * (Fintype.card V : ℝ) =
        ε * (Fintype.card V : ℝ) / (2 * (H.edgeFinset.card : ℝ)) := by dsimp [β]; ring
    rw [hEq, ← hcard_eq]
    exact hcard
  have hβ_half : β / 2 = ε / (4 * (H.edgeFinset.card : ℝ)) := by dsimp [β]; ring
  rw [← hβ_half]
  exact isEpsFarSubgraphFree_activeCopyUnionGraph_of_mul_card_le he hdisj hβ_pos hV_pos hβ_card

private def counterexampleH : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h0, h1⟩ ↦ Or.inr ⟨h1, h0⟩)
    (fun ⟨h1, h0⟩ ↦ Or.inl ⟨h0, h1⟩)⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance instDecidableRelCounterexampleHAdj : DecidableRel counterexampleH.Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)))

private def counterexampleGDir (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) || (u == 4 && v == 5)

private def counterexampleG : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun u v ↦ counterexampleGDir u v = true)

private lemma counterexampleG_adj {u v : Fin 6} :
    counterexampleG.Adj u v ↔
      counterexampleGDir u v = true ∨ counterexampleGDir v u = true := by
  unfold counterexampleG
  rw [fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  fin_cases u <;> simp [counterexampleGDir] at h

private instance instDecidableRelCounterexampleGAdj : DecidableRel counterexampleG.Adj :=
  fun u v ↦ decidable_of_iff
    (counterexampleGDir u v = true ∨ counterexampleGDir v u = true) counterexampleG_adj.symm

private def counterexampleCopyFun (i : Fin 3) : Fin 3 → Fin 6
  | 0 => 0
  | 1 => ⟨i.val + 1, by omega⟩
  | 2 => 4

private def counterexampleCopy (i : Fin 3) :
    SimpleGraph.Copy counterexampleH counterexampleG where
  toHom :=
    { toFun := counterexampleCopyFun i
      map_rel' := by
        intro a b hadj
        fin_cases a <;> fin_cases b <;> fin_cases i <;> revert hadj <;> decide }
  injective' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> fin_cases i <;> revert hab <;> decide

private lemma counterexampleCopy_apply (i a : Fin 3) :
    counterexampleCopy i a = counterexampleCopyFun i a := rfl

private lemma counterexampleCopy_injective : Function.Injective counterexampleCopy := by
  intro i j hij
  have h1 := DFunLike.congr_fun hij 1
  rw [counterexampleCopy_apply, counterexampleCopy_apply] at h1
  fin_cases i <;> fin_cases j <;> revert h1 <;> decide

/-- Counterexample showing that degree-preserving copy-set pruning fails when `H` contains an
isolated vertex: `H = K₂ ⊔ K₁` on `Fin 3`, `G = K₁,₃ ⊔ K₂` on `Fin 6` (`1`-degenerate), and
`ℋ` consists of 3 pairwise edge-disjoint copies mapping the isolated vertex of `H` to vertex `4`
of `G`. Every nonempty subfamily `ℋ' ⊆ ℋ` covers vertex `4`, which has degree `1` in `G` but
degree `0` in `G[ℋ']`. -/
theorem counterexample_lemma33_isolated_vertex :
    ∃ (H : SimpleGraph (Fin 3)) (_ : DecidableRel H.Adj)
      (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj)
      (ℋ : Finset (SimpleGraph.Copy H G)),
      H.edgeFinset.Nonempty ∧
      ¬ HasNoIsolatedVertices H ∧
      G.IsDegenerate 1 ∧
      G.IsSubgraphDegenerate 1 ∧
      IsEdgeDisjointFamily ℋ ∧
      ((1 / 2 : ℝ) * (Fintype.card (Fin 6) : ℝ) ≤ (ℋ.card : ℝ)) ∧
      ¬ ∃ ℋ' : Finset (SimpleGraph.Copy H G),
          ℋ' ⊆ ℋ ∧
          (1 / 2 : ℝ) * (Fintype.card (Fin 6) : ℝ) / 2 ≤ (ℋ'.card : ℝ) ∧
          IsDegreePreservingCopySet G ℋ' ((1 / 2 : ℝ) / (4 * 1)) := by
  classical
  let ℋ : Finset (SimpleGraph.Copy counterexampleH counterexampleG) :=
    Finset.univ.image counterexampleCopy
  refine ⟨counterexampleH, instDecidableRelCounterexampleHAdj,
    counterexampleG, instDecidableRelCounterexampleGAdj, ℋ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨s(0, 1), by decide⟩
  · intro hno
    obtain ⟨b, hb⟩ := (hasNoIsolatedVertices_iff.mp hno) 2
    fin_cases b <;> revert hb <;> decide
  · exact isDegenerate_iff_exists_equiv_fin.mpr
      ⟨6, Equiv.refl (Fin 6),
        (counterexampleG.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le).mpr (by decide)⟩
  · have hord : counterexampleG.IsDegeneracyOrdering 1 (Equiv.refl (Fin 6)) :=
      (counterexampleG.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le).mpr (by decide)
    exact hord.isSubgraphDegenerate
  · rw [isEdgeDisjointFamily_iff]
    intro h₁ hh₁ h₂ hh₂ hne
    rcases Finset.mem_image.mp hh₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hh₂ with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg counterexampleCopy h)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_copyEdgeFinset] at he₁ he₂
    rcases he₁ with ⟨e₁, he₁, rfl⟩
    rcases he₂ with ⟨e₂, he₂, heq⟩
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        rw [mem_edgeFinset, mem_edgeSet] at he₁ he₂
        rw [copyEdgeEmbedding_mk, copyEdgeEmbedding_mk, Sym2.eq_iff] at heq
        simp only [counterexampleCopy_apply] at heq
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
          fin_cases i <;> fin_cases j <;> revert he₁ he₂ heq hij <;> decide
  · have hcard : ℋ.card = 3 := by
      rw [Finset.card_image_of_injective _ counterexampleCopy_injective, Finset.card_univ,
        Fintype.card_fin]
    rw [hcard, Fintype.card_fin]
    norm_num
  · rintro ⟨ℋ', hsub, hcard', hpres⟩
    have hcard_pos : (0 : ℝ) < (ℋ'.card : ℝ) := by
      rw [Fintype.card_fin] at hcard'
      linarith
    obtain ⟨h, hh⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hh)
    have h4_mem : (4 : Fin 6) ∈ copyUnionVerts ℋ' :=
      mem_copyUnionVerts.mpr ⟨counterexampleCopy i, hh, 2, rfl⟩
    have hdeg4_pres := (isDegreePreservingCopySet_iff.mp hpres).1 4 h4_mem
    rw [isDegreePreservedVertex_iff] at hdeg4_pres
    have hG_deg4 : counterexampleG.degree 4 = 1 := by decide
    have hUnion_deg4 : (copyUnionGraph ℋ').degree 4 = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_neighborFinset, copyUnionGraph_adj] at hw
      rcases hw with ⟨h', hh', a, b, hadj, ha4, _⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub hh')
      fin_cases a <;> fin_cases b <;> fin_cases j <;> revert hadj ha4 <;> decide
    rw [hG_deg4, hUnion_deg4] at hdeg4_pres
    norm_num at hdeg4_pres

end DegreePruning

/-! ### 3. Reduction to Bounded Treedepth via $p$-Treedepth Colorings -/

section BoundedTreedepthReduction

/-- The tuple of vertex colors `w ↦ c (h w)` assigned to a copy `h : SimpleGraph.Copy H G` by a
coloring `c : V → α` of `G`. -/
def copyColorTuple {H : SimpleGraph W} {G : SimpleGraph V} {α : Type*}
    (c : V → α) (h : SimpleGraph.Copy H G) : W → α :=
  fun w ↦ c (h w)

/-- Definitional expansion of `copyColorTuple`. -/
theorem copyColorTuple_def {H : SimpleGraph W} {G : SimpleGraph V} {α : Type*}
    (c : V → α) (h : SimpleGraph.Copy H G) :
    copyColorTuple c h = fun w ↦ c (h w) := by
  unfold copyColorTuple; rfl

/-- Pointwise evaluation of `copyColorTuple`. -/
@[simp]
theorem copyColorTuple_apply {H : SimpleGraph W} {G : SimpleGraph V} {α : Type*}
    (c : V → α) (h : SimpleGraph.Copy H G) (w : W) :
    copyColorTuple c h w = c (h w) := by
  unfold copyColorTuple; rfl

/-- Pigeonhole principle over color tuples `W → Fin ℓ`: for any nonempty finite family `ℋ` of
copies of `H` in `G` and any vertex coloring `c : V → Fin ℓ`, there exists a color tuple
`t : W → Fin ℓ` whose fiber `ℋ.filter (fun h ↦ copyColorTuple c h = t)` has cardinality at least
`|ℋ| / ℓ ^ |V(H)|`. -/
theorem exists_colorTuple_fiber_card_le [Fintype W] {H : SimpleGraph W} {G : SimpleGraph V}
    {ℓ : ℕ} (c : V → Fin ℓ) {ℋ : Finset (SimpleGraph.Copy H G)} (hne : ℋ.Nonempty) :
    ∃ t : W → Fin ℓ,
      ℋ.card ≤ (ℋ.filter (fun h ↦ copyColorTuple c h = t)).card * ℓ ^ Fintype.card W := by
  classical
  rcases hne with ⟨h₀, _⟩
  have huniv_ne : (Finset.univ : Finset (W → Fin ℓ)).Nonempty :=
    ⟨copyColorTuple c h₀, Finset.mem_univ _⟩
  have hsum : ℋ.card =
      ∑ t : W → Fin ℓ, (ℋ.filter (fun h ↦ copyColorTuple c h = t)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun h : SimpleGraph.Copy H G ↦ copyColorTuple c h)
      (s := ℋ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
  let L : Finset ℕ :=
    (Finset.univ : Finset (W → Fin ℓ)).image
      (fun t ↦ (ℋ.filter (fun h ↦ copyColorTuple c h = t)).card)
  obtain ⟨t, _, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem L (huniv_ne.image _))
  refine ⟨t, ?_⟩
  have hle_max : ∀ t' : W → Fin ℓ,
      (ℋ.filter (fun h ↦ copyColorTuple c h = t')).card ≤
        (ℋ.filter (fun h ↦ copyColorTuple c h = t)).card := by
    intro t'
    rw [hmax]
    exact Finset.le_max' L _ (Finset.mem_image_of_mem _ (Finset.mem_univ t'))
  calc ℋ.card
      = ∑ t' : W → Fin ℓ, (ℋ.filter (fun h ↦ copyColorTuple c h = t')).card := hsum
    _ ≤ ∑ _t' : W → Fin ℓ, (ℋ.filter (fun h ↦ copyColorTuple c h = t)).card :=
        Finset.sum_le_sum (fun t' _ ↦ hle_max t')
    _ = Fintype.card (W → Fin ℓ) * (ℋ.filter (fun h ↦ copyColorTuple c h = t)).card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (ℋ.filter (fun h ↦ copyColorTuple c h = t)).card * ℓ ^ Fintype.card W := by
        rw [mul_comm, Fintype.card_fun, Fintype.card_fin]

/-- Given a `|V(H)|`-treedepth coloring of `copyUnionGraph ℋ` with `ℓ` colors, there exists a
subfamily `ℋ' ⊆ ℋ` with `|ℋ| ≤ |ℋ'| · ℓ ^ |V(H)|` such that `activeCopyUnionGraph ℋ'` has
treedepth at most `|V(H)|` and `copyUnionGraph ℋ'` has treedepth at most `max |V(H)| 1`. -/
theorem exists_subset_treedepth_le_of_admitsPTreedepthColoring_copyUnionGraph
    [Fintype W] [Finite V] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    (ℋ : Finset (SimpleGraph.Copy H G)) {ℓ : ℕ}
    (hcol : AdmitsPTreedepthColoring (copyUnionGraph ℋ) (Fintype.card W) ℓ) :
    ∃ ℋ' : Finset (SimpleGraph.Copy H G),
      ℋ' ⊆ ℋ ∧
      ℋ.card ≤ ℋ'.card * ℓ ^ Fintype.card W ∧
      (ℋ.card : ℝ) / ((ℓ : ℝ) ^ Fintype.card W) ≤ (ℋ'.card : ℝ) ∧
      HasTreedepthLe (activeCopyUnionGraph ℋ') (Fintype.card W) ∧
      treedepth (activeCopyUnionGraph ℋ') ≤ Fintype.card W ∧
      treedepth (copyUnionGraph ℋ') ≤ max (Fintype.card W) 1 := by
  classical
  rcases admitsPTreedepthColoring_iff.mp hcol with ⟨c, hc⟩
  by_cases hne : ℋ.Nonempty
  · obtain ⟨t, htcard⟩ := exists_colorTuple_fiber_card_le c hne
    let ℋ' : Finset (SimpleGraph.Copy H G) := ℋ.filter (fun h ↦ copyColorTuple c h = t)
    have hsub : ℋ' ⊆ ℋ := Finset.filter_subset _ ℋ
    let S : Finset (Fin ℓ) := Finset.univ.image t
    have hScard : S.card ≤ Fintype.card W := by
      calc S.card
          ≤ (Finset.univ : Finset W).card := Finset.card_image_le
        _ = Fintype.card W := Finset.card_univ
    have hverts_in_S : ∀ v ∈ copyUnionVerts ℋ', c v ∈ S := by
      intro v hv
      obtain ⟨h, hh, a, rfl⟩ := mem_copyUnionVerts.mp hv
      have hht : copyColorTuple c h = t := (Finset.mem_filter.mp hh).2
      have hca : c (h a) = t a := (copyColorTuple_apply c h a).symm.trans (congrFun hht a)
      rw [hca]
      exact Finset.mem_image_of_mem t (Finset.mem_univ a)
    have hHasTd_S :
        HasTreedepthLe ((copyUnionGraph ℋ').induce {v : V | c v ∈ S}) (Fintype.card W) := by
      have hmono : (copyUnionGraph ℋ').induce {v : V | c v ∈ S} ≤
          (copyUnionGraph ℋ).induce {v : V | c v ∈ S} :=
        fun _ _ hadj ↦ copyUnionGraph_mono hsub hadj
      exact HasTreedepthLe.anti hmono ((isPTreedepthColoring_iff.mp hc S hScard).mono hScard)
    let f : activeCopyUnionGraph ℋ' →g (copyUnionGraph ℋ').induce {v : V | c v ∈ S} :=
      { toFun := fun v ↦ ⟨v.1, hverts_in_S v.1 v.2⟩
        map_rel' := fun hadj ↦ activeCopyUnionGraph_adj.mp hadj }
    have hf_inj : Function.Injective f :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {v : V | c v ∈ S} → V) h)
    have hHasTd_act : HasTreedepthLe (activeCopyUnionGraph ℋ') (Fintype.card W) :=
      hHasTd_S.of_hom_injective f hf_inj
    have htd_act : treedepth (activeCopyUnionGraph ℋ') ≤ Fintype.card W :=
      treedepth_le_iff.mpr hHasTd_act
    have hHasTd_ind :
        HasTreedepthLe ((copyUnionGraph ℋ').induce (copyUnionVerts ℋ' : Set V))
          (Fintype.card W) := by
      rw [← activeCopyUnionGraph_def ℋ']
      exact hHasTd_act
    have htd_full : treedepth (copyUnionGraph ℋ') ≤ max (Fintype.card W) 1 := by
      have hadj : ∀ ⦃u w : V⦄, (copyUnionGraph ℋ').Adj u w →
          u ∈ (copyUnionVerts ℋ' : Set V) ∧ w ∈ (copyUnionVerts ℋ' : Set V) :=
        fun _ _ hadj ↦ copyUnionGraph_adj_mem_copyUnionVerts hadj
      exact treedepth_le_iff.mpr (hHasTd_ind.of_induce_of_adj_mem hadj)
    have hdiv : (ℋ.card : ℝ) / ((ℓ : ℝ) ^ Fintype.card W) ≤ (ℋ'.card : ℝ) := by
      by_cases hpow : ((ℓ : ℝ) ^ Fintype.card W) = 0
      · rw [hpow, div_zero]
        exact Nat.cast_nonneg _
      · have hpow_pos : 0 < (ℓ : ℝ) ^ Fintype.card W :=
          lt_of_le_of_ne (by positivity) (Ne.symm hpow)
        rw [div_le_iff₀ hpow_pos]
        exact_mod_cast htcard
    exact ⟨ℋ', hsub, htcard, hdiv, hHasTd_act, htd_act, htd_full⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hempty : IsEmpty (copyUnionVerts (∅ : Finset (SimpleGraph.Copy H G))) := by
      refine ⟨fun ⟨v, hv⟩ ↦ ?_⟩
      rw [copyUnionVerts_def, Finset.biUnion_empty] at hv
      exact Finset.notMem_empty v hv
    have htd_act :
        treedepth (activeCopyUnionGraph (∅ : Finset (SimpleGraph.Copy H G))) ≤ Fintype.card W :=
      (@treedepth_of_isEmpty _ hempty _).le.trans (Nat.zero_le _)
    have hHasTd_act :
        HasTreedepthLe (activeCopyUnionGraph (∅ : Finset (SimpleGraph.Copy H G)))
          (Fintype.card W) :=
      treedepth_le_iff.mp htd_act
    have hbot : copyUnionGraph (∅ : Finset (SimpleGraph.Copy H G)) = ⊥ := by
      ext u v
      simp
    refine ⟨∅, Finset.Subset.refl ∅, by simp, by simp, hHasTd_act, htd_act, ?_⟩
    rw [hbot]
    exact (treedepth_le_one_iff_eq_bot.mpr rfl).trans (le_max_right _ _)

/-- Version of `exists_subset_treedepth_le_of_admitsPTreedepthColoring_copyUnionGraph` taking a
`|V(H)|`-treedepth coloring of the ambient graph `G`. -/
theorem exists_subset_treedepth_le_of_admitsPTreedepthColoring
    [Fintype W] [Finite V] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    (ℋ : Finset (SimpleGraph.Copy H G)) {ℓ : ℕ}
    (hcol : AdmitsPTreedepthColoring G (Fintype.card W) ℓ) :
    ∃ ℋ' : Finset (SimpleGraph.Copy H G),
      ℋ' ⊆ ℋ ∧
      ℋ.card ≤ ℋ'.card * ℓ ^ Fintype.card W ∧
      (ℋ.card : ℝ) / ((ℓ : ℝ) ^ Fintype.card W) ≤ (ℋ'.card : ℝ) ∧
      HasTreedepthLe (activeCopyUnionGraph ℋ') (Fintype.card W) ∧
      treedepth (activeCopyUnionGraph ℋ') ≤ Fintype.card W ∧
      treedepth (copyUnionGraph ℋ') ≤ max (Fintype.card W) 1 :=
  exists_subset_treedepth_le_of_admitsPTreedepthColoring_copyUnionGraph ℋ
    (hcol.mono_graph (copyUnionGraph_le ℋ))

/-- Specialization of `exists_subset_treedepth_le_of_admitsPTreedepthColoring` for a nonempty
pattern vertex type `[Nonempty W]` and an edge-disjoint family `ℋ`, yielding an edge-disjoint
subfamily `ℋ' ⊆ ℋ` whose active and ambient union subgraphs both have treedepth at most `|V(H)|`.
-/
theorem exists_edgeDisjoint_treedepth_le_of_admitsPTreedepthColoring
    [Fintype W] [Nonempty W] [Finite V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (hdisj : IsEdgeDisjointFamily ℋ) {ℓ : ℕ}
    (hcol : AdmitsPTreedepthColoring G (Fintype.card W) ℓ) :
    ∃ ℋ' : Finset (SimpleGraph.Copy H G),
      ℋ' ⊆ ℋ ∧
      IsEdgeDisjointFamily ℋ' ∧
      ℋ.card ≤ ℋ'.card * ℓ ^ Fintype.card W ∧
      (ℋ.card : ℝ) / ((ℓ : ℝ) ^ Fintype.card W) ≤ (ℋ'.card : ℝ) ∧
      HasTreedepthLe (activeCopyUnionGraph ℋ') (Fintype.card W) ∧
      treedepth (activeCopyUnionGraph ℋ') ≤ Fintype.card W ∧
      treedepth (copyUnionGraph ℋ') ≤ Fintype.card W := by
  obtain ⟨ℋ', hsub, hcard_nat, hcard_real, hHasTd_act, htd_act, htd_max⟩ :=
    exists_subset_treedepth_le_of_admitsPTreedepthColoring ℋ hcol
  have hmax : max (Fintype.card W) 1 = Fintype.card W :=
    max_eq_left Fintype.card_pos
  exact ⟨ℋ', hsub, hdisj.subset hsub, hcard_nat, hcard_real, hHasTd_act, htd_act, hmax ▸ htd_max⟩

/-- Bounded-expansion class version: for any bounded-expansion class `𝒞` and finite nonempty
vertex type `W`, there exists a constant `ℓ > 0` depending only on `𝒞` and `|W|` such that every
edge-disjoint family `ℋ` of copies of `H : SimpleGraph W` in any `G ∈ 𝒞` has an edge-disjoint
subfamily `ℋ' ⊆ ℋ` of size at least `|ℋ| / ℓ ^ |W|` with treedepth at most `|W|`. -/
theorem IsBoundedExpansionClass.exists_edgeDisjoint_treedepth_le.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h𝒞 : IsBoundedExpansionClass 𝒞)
    (W : Type w) [Fintype W] [Nonempty W] :
    ∃ ℓ : ℕ, 0 < ℓ ∧
      ∀ {V : Type u} [Finite V] [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
        {G : SimpleGraph V}, 𝒞 G →
        ∀ {ℋ : Finset (SimpleGraph.Copy H G)}, IsEdgeDisjointFamily ℋ →
          ∃ ℋ' : Finset (SimpleGraph.Copy H G),
            ℋ' ⊆ ℋ ∧
            IsEdgeDisjointFamily ℋ' ∧
            ℋ.card ≤ ℋ'.card * ℓ ^ Fintype.card W ∧
            (ℋ.card : ℝ) / ((ℓ : ℝ) ^ Fintype.card W) ≤ (ℋ'.card : ℝ) ∧
            HasTreedepthLe (activeCopyUnionGraph ℋ') (Fintype.card W) ∧
            treedepth (activeCopyUnionGraph ℋ') ≤ Fintype.card W ∧
            treedepth (copyUnionGraph ℋ') ≤ Fintype.card W := by
  obtain ⟨f, hf⟩ := isBoundedExpansionClass_iff.mp h𝒞
  refine ⟨max (f (Fintype.card W)) 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), ?_⟩
  intro V _ _ H _ G hG ℋ hdisj
  have hcol : AdmitsPTreedepthColoring G (Fintype.card W) (max (f (Fintype.card W)) 1) :=
    (hf G (Fintype.card W) hG).mono_colors (le_max_left _ _)
  exact exists_edgeDisjoint_treedepth_le_of_admitsPTreedepthColoring hdisj hcol

end BoundedTreedepthReduction

/-! ### 4. Combined Bounded-Expansion-to-Bounded-Treedepth Reduction -/

section CombinedReduction

private theorem admitsPTreedepthColoring_pos_of_nonempty [Finite V] [Nonempty V]
    {G : SimpleGraph V} {p ℓ : ℕ} (hcol : AdmitsPTreedepthColoring G p ℓ) : 0 < ℓ := by
  rcases admitsPTreedepthColoring_iff.mp hcol with ⟨c, _⟩
  exact Fin.pos (c (Classical.arbitrary V))

/-- Combined bounded-expansion-to-bounded-treedepth reduction: given a graph `H` with at least one
edge and no isolated vertices, and a `d`-subgraph-degenerate graph `G` (`d > 0`) admitting a
`|V(H)|`-treedepth coloring with `ℓ` colors that is `ε`-far from being `H`-free, chaining greedy
edge-disjoint packing, treedepth color-tuple pruning, and low-degree vertex pruning yields an
edge-disjoint family `ℋ₃` of copies of `H` in `G` such that:
1. `activeCopyUnionGraph ℋ₃` has treedepth at most `|V(H)|` (both `HasTreedepthLe` and
   `treedepth ≤`) and `copyUnionGraph ℋ₃` has treedepth at most `|V(H)|`,
2. `|ℋ₃| ≥ ε |V(G)| / (2 |E(H)| ℓ ^ |V(H)|)`,
3. `G[ℋ₃]` is `c`-degree preserving in `G` with `c = ε / (4 d |E(H)| ℓ ^ |V(H)|) ≤ 1`, and
4. when `0 < ε` and `0 < |V(G)|`, `activeCopyUnionGraph ℋ₃` is
   `(ε / (4 |E(H)| ℓ ^ |V(H)|))`-far from being `H`-free. -/
theorem exists_treedepth_le_and_degreePreservingCopySet_of_isEpsFarSubgraphFree
    [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H)
    {d : ℕ} (hd : 0 < d) (hdeg : G.IsSubgraphDegenerate d)
    {ℓ : ℕ} (hcol : AdmitsPTreedepthColoring G (Fintype.card W) ℓ)
    {ε : ℝ} (hfar : IsEpsFarSubgraphFree H ε G) :
    ∃ ℋ₃ : Finset (SimpleGraph.Copy H G),
      IsEdgeDisjointFamily ℋ₃ ∧
      HasTreedepthLe (activeCopyUnionGraph ℋ₃) (Fintype.card W) ∧
      treedepth (activeCopyUnionGraph ℋ₃) ≤ Fintype.card W ∧
      treedepth (copyUnionGraph ℋ₃) ≤ Fintype.card W ∧
      ε * (Fintype.card V : ℝ) /
          (2 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W) ≤
        (ℋ₃.card : ℝ) ∧
      IsDegreePreservingCopySet G ℋ₃
        (ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W)) ∧
      ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W) ≤ 1 ∧
      (0 < ε → 0 < Fintype.card V →
        IsEpsFarSubgraphFree H
          (ε / (4 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W))
          (activeCopyUnionGraph ℋ₃)) := by
  have hW2 : 2 ≤ Fintype.card W := two_le_card_of_edgeFinset_nonempty he
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hV_pos : 0 < Fintype.card V := card_pos_of_isEpsFarSubgraphFree he hfar
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp hV_pos
  have hℓ_pos : 0 < ℓ := admitsPTreedepthColoring_pos_of_nonempty hcol
  obtain ⟨ℋ₁, hdisj₁, hcard₁⟩ := exists_edgeDisjoint_copies_of_isEpsFarSubgraphFree hfar he
  obtain ⟨ℋ₂, _, hdisj₂, _, hcard₂, _, _, htd₂⟩ :=
    exists_edgeDisjoint_treedepth_le_of_admitsPTreedepthColoring hdisj₁ hcol
  let α : ℝ := ε / ((H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W)
  have hcard₂_α : α * (Fintype.card V : ℝ) ≤ (ℋ₂.card : ℝ) := by
    have h1 : ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ) / ((ℓ : ℝ) ^ Fintype.card W) ≤
        (ℋ₁.card : ℝ) / ((ℓ : ℝ) ^ Fintype.card W) :=
      div_le_div_of_nonneg_right hcard₁ (by positivity)
    have hEq : α * (Fintype.card V : ℝ) =
        ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ) / ((ℓ : ℝ) ^ Fintype.card W) := by
      dsimp [α]
      ring
    linarith
  obtain ⟨ℋ₃, hsub₃, hdisj₃, hcard₃, hpres₃⟩ :=
    exists_degreePreservingCopySet_of_isSubgraphDegenerate he hno hd hdeg hdisj₂ hcard₂_α
  have htd₃ : treedepth (copyUnionGraph ℋ₃) ≤ Fintype.card W :=
    (treedepth_mono (copyUnionGraph_mono hsub₃)).trans htd₂
  have hHasTd_full : HasTreedepthLe (copyUnionGraph ℋ₃) (Fintype.card W) :=
    treedepth_le_iff.mp htd₃
  have hHasTd_act : HasTreedepthLe (activeCopyUnionGraph ℋ₃) (Fintype.card W) := by
    rw [activeCopyUnionGraph_def]
    exact hHasTd_full.induce (copyUnionVerts ℋ₃ : Set V)
  have htd₃_act : treedepth (activeCopyUnionGraph ℋ₃) ≤ Fintype.card W :=
    treedepth_le_iff.mpr hHasTd_act
  have hcard_eq : α * (Fintype.card V : ℝ) / 2 =
      ε * (Fintype.card V : ℝ) /
        (2 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W) := by
    dsimp [α]; ring
  have hpres_eq : α / (4 * (d : ℝ)) =
      ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W) := by
    dsimp [α]; ring
  have hc_le_one :
      ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W) ≤ 1 := by
    rw [← hpres_eq]
    exact div_four_mul_le_one_of_isEdgeDisjointFamily he hd hdeg hV_pos hdisj₂ hcard₂_α
  refine ⟨ℋ₃, hdisj₃, hHasTd_act, htd₃_act, htd₃, hcard_eq ▸ hcard₃, hpres_eq ▸ hpres₃,
    hc_le_one, fun hε hV ↦ ?_⟩
  have hE_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  let β : ℝ := ε / (2 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W)
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_card : β * (Fintype.card V : ℝ) ≤ (ℋ₃.card : ℝ) := by
    have hEq : β * (Fintype.card V : ℝ) = α * (Fintype.card V : ℝ) / 2 := by
      dsimp [β, α]; ring
    rw [hEq]
    exact hcard₃
  have hβ_half : β / 2 = ε / (4 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W) := by
    dsimp [β]; ring
  rw [← hβ_half]
  exact isEpsFarSubgraphFree_activeCopyUnionGraph_of_mul_card_le he hdisj₃ hβ_pos hV hβ_card

/-- Combined reduction using `AdmitsPTreedepthColoring.isSubgraphDegenerate_of_two` to derive the
degeneracy bound `d = 2 * ℓ ^ 2` directly from a `|V(H)|`-treedepth coloring of `G` with `ℓ`
colors. -/
theorem exists_treedepth_le_and_degreePreservingCopySet_of_admitsPTreedepthColoring
    [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H)
    {ℓ : ℕ} (hcol : AdmitsPTreedepthColoring G (Fintype.card W) ℓ)
    {ε : ℝ} (hfar : IsEpsFarSubgraphFree H ε G) :
    ∃ ℋ₃ : Finset (SimpleGraph.Copy H G),
      IsEdgeDisjointFamily ℋ₃ ∧
      HasTreedepthLe (activeCopyUnionGraph ℋ₃) (Fintype.card W) ∧
      treedepth (activeCopyUnionGraph ℋ₃) ≤ Fintype.card W ∧
      treedepth (copyUnionGraph ℋ₃) ≤ Fintype.card W ∧
      ε * (Fintype.card V : ℝ) /
          (2 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W) ≤
        (ℋ₃.card : ℝ) ∧
      IsDegreePreservingCopySet G ℋ₃
        (ε / (4 * ((2 * ℓ ^ 2 : ℕ) : ℝ) * (H.edgeFinset.card : ℝ) *
          (ℓ : ℝ) ^ Fintype.card W)) ∧
      ε / (4 * ((2 * ℓ ^ 2 : ℕ) : ℝ) * (H.edgeFinset.card : ℝ) *
        (ℓ : ℝ) ^ Fintype.card W) ≤ 1 ∧
      (0 < ε → 0 < Fintype.card V →
        IsEpsFarSubgraphFree H
          (ε / (4 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W))
          (activeCopyUnionGraph ℋ₃)) := by
  have hW2 : 2 ≤ Fintype.card W := two_le_card_of_edgeFinset_nonempty he
  have hV_pos : 0 < Fintype.card V := card_pos_of_isEpsFarSubgraphFree he hfar
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp hV_pos
  have hℓ : 0 < ℓ := admitsPTreedepthColoring_pos_of_nonempty hcol
  have hcol2 : AdmitsPTreedepthColoring G 2 ℓ := hcol.mono_p hW2
  have hdeg : G.IsSubgraphDegenerate (2 * ℓ ^ 2) := hcol2.isSubgraphDegenerate_of_two
  have hd : 0 < 2 * ℓ ^ 2 := by positivity
  exact exists_treedepth_le_and_degreePreservingCopySet_of_isEpsFarSubgraphFree
    he hno hd hdeg hcol hfar

/-- Bounded-expansion class version of the combined reduction: for any bounded-expansion class
`𝒞` and finite pattern vertex type `W`, there exists a constant `ℓ > 0` depending only on `𝒞`
and `|W|` such that for any graph `H : SimpleGraph W` with at least one edge and no isolated
vertices, and any `G ∈ 𝒞` that is `ε`-far from being `H`-free, there exists an edge-disjoint
family `ℋ₃` of copies of `H` in `G` whose active union graph has treedepth at most `|W|`, is
`c`-degree preserving with `c ≤ 1`, and is `ε'`-far from being `H`-free when `0 < ε`. -/
theorem IsBoundedExpansionClass.exists_treedepth_le_and_degreePreservingCopySet.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h𝒞 : IsBoundedExpansionClass 𝒞)
    (W : Type w) [Fintype W] :
    ∃ ℓ : ℕ, 0 < ℓ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
        {G : SimpleGraph V} [DecidableRel G.Adj],
        H.edgeFinset.Nonempty → HasNoIsolatedVertices H → 𝒞 G →
        ∀ {ε : ℝ}, IsEpsFarSubgraphFree H ε G →
          ∃ ℋ₃ : Finset (SimpleGraph.Copy H G),
            IsEdgeDisjointFamily ℋ₃ ∧
            HasTreedepthLe (activeCopyUnionGraph ℋ₃) (Fintype.card W) ∧
            treedepth (activeCopyUnionGraph ℋ₃) ≤ Fintype.card W ∧
            treedepth (copyUnionGraph ℋ₃) ≤ Fintype.card W ∧
            ε * (Fintype.card V : ℝ) /
                (2 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W) ≤
              (ℋ₃.card : ℝ) ∧
            IsDegreePreservingCopySet G ℋ₃
              (ε / (4 * ((2 * ℓ ^ 2 : ℕ) : ℝ) * (H.edgeFinset.card : ℝ) *
                (ℓ : ℝ) ^ Fintype.card W)) ∧
            ε / (4 * ((2 * ℓ ^ 2 : ℕ) : ℝ) * (H.edgeFinset.card : ℝ) *
              (ℓ : ℝ) ^ Fintype.card W) ≤ 1 ∧
            (0 < ε → 0 < Fintype.card V →
              IsEpsFarSubgraphFree H
                (ε / (4 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W))
                (activeCopyUnionGraph ℋ₃)) := by
  obtain ⟨f, hf⟩ := isBoundedExpansionClass_iff.mp h𝒞
  refine ⟨max (f (Fintype.card W)) 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), ?_⟩
  intro V _ _ H _ G _ he hno hG ε hfar
  have hcol : AdmitsPTreedepthColoring G (Fintype.card W) (max (f (Fintype.card W)) 1) :=
    (hf G (Fintype.card W) hG).mono_colors (le_max_left _ _)
  exact exists_treedepth_le_and_degreePreservingCopySet_of_admitsPTreedepthColoring
    he hno hcol hfar

end CombinedReduction

end Papers.arxiv_2511_10230
