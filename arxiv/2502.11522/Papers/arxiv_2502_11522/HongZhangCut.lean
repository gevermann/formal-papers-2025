module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11522.Section3Setup
public import Papers.arxiv_2502_11522.ArakiEquivalence
public import Mathlib.Basic.Real.Basic

/-!
# Extremal Nonadjacent Pairs, Cut Supergraphs, and Empty-Exterior Branch

This module formalizes the connectivity foundation, extremal nonadjacent pair selection, complete
bipartite cut analysis, and empty-exterior branch for graphs whose distinct nonadjacent vertex
pairs satisfy the neighborhood-union lower bound $|N(u) \cup N(v)| \ge |V(G)| / 2$ and the
common-neighborhood lower bound $|N(u) \cap N(v)| \ge 3$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_11522.card_le_two_mul_iff_div_two_le`,
  `Papers.arxiv_2502_11522.forall_card_le_two_mul_union_iff`:
  equivalence between the natural-number bound $|V| \le 2 |N(u) \cup N(v)|$ and the real-division
  inequality $|V| / 2 \le |N(u) \cup N(v)|$.
* `Papers.arxiv_2502_11522.edist_eq_two_of_not_adj_of_inter_ge_three`,
  `Papers.arxiv_2502_11522.connected_of_inter_ge_three`,
  `Papers.arxiv_2502_11522.muTwo_eq_sigmaTwo_of_inter_ge_three`,
  `Papers.arxiv_2502_11522.five_le_card_of_ne_top_of_inter_ge_three`,
  `Papers.arxiv_2502_11522.isVertexConnected_three_of_inter_ge_three`:
  diameter-two, connectedness, invariant-equality $\mu_2(G) = \sigma_2(G)$, order lower bound, and
  $3$-vertex-connectivity consequences of $|N(u) \cap N(v)| \ge 3$ on nonadjacent vertex pairs.
* `Papers.arxiv_2502_11522.IsMinCommonNonadjPair`,
  `Papers.arxiv_2502_11522.exists_isMinCommonNonadjPair`,
  `Papers.arxiv_2502_11522.isVertexConnected_card_partM_of_minCommon`,
  `Papers.arxiv_2502_11522.card_partM_le_degree_of_minCommon`:
  extremal nonadjacent pairs $(x, y)$ minimizing $m = |N(x) \cap N(y)|$ and, subject to that
  minimum, minimizing $d(x) + d(y)$ with $d(x) \le d(y)$, together with existence in non-complete
  graphs and $m$-vertex-connectivity.
* `Papers.arxiv_2502_11522.adj_sdiff_of_minCommon_of_card_eq_cut`,
  `Papers.arxiv_2502_11522.adj_sdiff_partM_of_minCommon_of_not_preconnected`,
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_completeBetween_of_union_ge`,
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_minCommon_of_card_eq_cut`,
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_minCommon_of_not_preconnected_partM`:
  complete bipartite structure across any $m$-vertex cut (in particular when $G - M$ is
  disconnected) and existence of a $2$-CIST-partition for $|V(G)| \ge 8$.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_minCommon_of_partD_eq_empty`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_minCommon_of_partD_eq_empty`:
  existence of a $2$-CIST-partition and two completely independent spanning trees in the
  empty-exterior branch $D = \varnothing$ when $|V(G)| \ge 8$.

## Source correspondence

* Theorem 1.5 (`\label{th3}`, citing X. Hong and H. Zhang with the corrected order bound $n \ge 8$
  noted by X. Qin et al.) of Jie Ma and Junqing Cai, *Fan's condition for completely independent
  spanning trees*, `arXiv:2502.11522v1` (`CIST.tex`, lines 122–124): connectivity setup, extremal
  pair choice, disconnected $G - M$ branch, and $D = \varnothing$ branch.

## Formalization Notes

None.
-/

public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Real-division bridge and basic consequences of the common-neighborhood bound -/

/-- Natural-number multiplication equivalence for a half-order lower bound
`(Fintype.card V : ℝ) / 2 ≤ k`. -/
theorem card_le_two_mul_iff_div_two_le {V : Type*} [Fintype V] {k : ℕ} :
    Fintype.card V ≤ 2 * k ↔ (Fintype.card V : ℝ) / 2 ≤ (k : ℝ) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (k : ℝ) 2]
  exact_mod_cast Iff.rfl

/-- Quantified equivalence between the natural-number and real-division forms of the
neighborhood-union hypothesis $|N(u) \cup N(v)| \ge |V| / 2$ over distinct nonadjacent pairs. -/
theorem forall_card_le_two_mul_union_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset v).card) ↔
    (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      (Fintype.card V : ℝ) / 2 ≤ ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ)) := by
  simp_rw [card_le_two_mul_iff_div_two_le]

/-- If every pair of distinct nonadjacent vertices in `G` has at least `3` common neighbors, then
every pair of distinct nonadjacent vertices lies at graph distance `2`. -/
theorem edist_eq_two_of_not_adj_of_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.edist u v = 2 := by
  have hpos : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card :=
    Nat.lt_of_lt_of_le (by decide : 0 < 3) (hinter huv hnadj)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_inter, mem_neighborFinset] at hw
  exact edist_eq_two_iff_exists_common_neighbor.mpr ⟨huv, hnadj, w, hw.1, hw.2.symm⟩

/-- Every nonempty finite graph in which distinct nonadjacent vertices share at least `3` common
neighbors is connected. -/
theorem connected_of_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  refine ⟨fun u v => ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact Reachable.rfl
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · obtain ⟨_, _, w, huw, hwv⟩ := edist_eq_two_iff_exists_common_neighbor.mp
        (edist_eq_two_of_not_adj_of_inter_ge_three hinter huv hadj)
      exact huw.reachable.trans hwv.reachable

/-- When every pair of distinct nonadjacent vertices shares at least `3` common neighbors, the
distance-two and nonadjacent minimum degree-sum invariants coincide: `muTwo G = sigmaTwo G`. -/
theorem muTwo_eq_sigmaTwo_of_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    muTwo G = sigmaTwo G := by
  refine le_antisymm ?_ (sigmaTwo_le_muTwo G)
  refine le_iInf₂ fun u v => le_iInf₂ fun huv hnadj => ?_
  exact iInf₂_le_of_le u v (iInf_le _ (edist_eq_two_of_not_adj_of_inter_ge_three hinter huv hnadj))

/-- Any non-complete finite graph in which distinct nonadjacent vertices share at least `3` common
neighbors has at least `5` vertices. -/
theorem five_le_card_of_ne_top_of_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊤)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    5 ≤ Fintype.card V := by
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    apply hne
    ext u v
    exact ⟨fun h => G.ne_of_adj h, fun h => hall u v h⟩
  obtain ⟨u, v, huv, hnadj⟩ := hex
  have hge3 : 3 ≤ (partM G u v).card := hinter huv hnadj
  have hdisj : Disjoint ({u, v} : Finset V) (partM G u v) := disjoint_pair_partM G u v
  have hle : (({u, v} : Finset V) ∪ partM G u v).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv] at hle
  omega

/-- General vertex-connectivity criterion from common neighborhoods: if `|V| ≥ k + 1` and every
pair of distinct nonadjacent vertices shares at least `k` common neighbors, then `G` is
`k`-vertex-connected. -/
private lemma isVertexConnected_of_forall_inter_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hn : k + 1 ≤ Fintype.card V)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      k ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    G.IsVertexConnected k := by
  refine isVertexConnected_iff.mpr ⟨?_, fun s hs => ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, ← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast hn
  · classical
    by_contra hcut
    let U : Finset V := s.toFinset
    have hU_eq : (U : Set V) = s := Set.coe_toFinset s
    have hU_lt : U.card < k := by
      have : (U.card : ℕ∞) < (k : ℕ) := by
        rwa [← Set.encard_coe_eq_coe_finsetCard, hU_eq]
      exact_mod_cast this
    have hcutU : ¬ (G.induce (U : Set V)ᶜ).Preconnected := by
      rwa [hU_eq]
    obtain ⟨C₁, C₂, hne⟩ := exists_distinct_components_of_not_preconnected (by omega) hcutU
    let z₁ : ↥(U : Set V)ᶜ := C₁.out
    let z₂ : ↥(U : Set V)ᶜ := C₂.out
    have hz₁ : z₁ ∈ C₁.supp := C₁.out_eq
    have hz₂ : z₂ ∈ C₂.supp := C₂.out_eq
    have hz_ne : z₁.1 ≠ z₂.1 := fun h =>
      hne (ConnectedComponent.eq_of_common_vertex hz₁ ((Subtype.ext h : z₁ = z₂) ▸ hz₂))
    have hz_nadj : ¬ G.Adj z₁.1 z₂.1 := fun hadj =>
      hne (ConnectedComponent.eq_of_common_vertex hz₁
        ((C₂.mem_supp_congr_adj (G := G.induce (U : Set V)ᶜ) hadj).mpr hz₂))
    have hsub : G.neighborFinset z₁.1 ∩ G.neighborFinset z₂.1 ⊆ U := by
      intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      by_contra hwU
      let w' : ↥(U : Set V)ᶜ := ⟨w, hwU⟩
      have hw₁ : w' ∈ C₁.supp :=
        C₁.mem_supp_of_adj_mem_supp hz₁ (hw.1 : (G.induce (U : Set V)ᶜ).Adj z₁ w')
      have hw₂ : w' ∈ C₂.supp :=
        C₂.mem_supp_of_adj_mem_supp hz₂ (hw.2 : (G.induce (U : Set V)ᶜ).Adj z₂ w')
      exact hne (ConnectedComponent.eq_of_common_vertex hw₁ hw₂)
    have hle : (G.neighborFinset z₁.1 ∩ G.neighborFinset z₂.1).card ≤ U.card :=
      Finset.card_le_card hsub
    have hge := hinter hz_ne hz_nadj
    omega

/-- Any finite graph of order at least `4` in which distinct nonadjacent vertices share at least
`3` common neighbors is `3`-vertex-connected. -/
theorem isVertexConnected_three_of_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    G.IsVertexConnected 3 :=
  isVertexConnected_of_forall_inter_ge hn hinter

/-! ### Minimum common-neighborhood nonadjacent pairs -/

/-- An ordered pair `(x, y)` of distinct nonadjacent vertices in `G` with `G.degree x ≤ G.degree y`
that minimizes `|N(u) ∩ N(v)|` among all distinct nonadjacent pairs `(u, v)` and, subject to that
minimum common-neighborhood size, minimizes `G.degree u + G.degree v`. -/
@[expose]
def IsMinCommonNonadjPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Prop :=
  x ≠ y ∧
    ¬ G.Adj x y ∧
    G.degree x ≤ G.degree y ∧
    (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      (partM G x y).card ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) ∧
    (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      (G.neighborFinset u ∩ G.neighborFinset v).card = (partM G x y).card →
      G.degree x + G.degree y ≤ G.degree u + G.degree v)

/-- Unfolded characterization of `IsMinCommonNonadjPair`. -/
theorem isMinCommonNonadjPair_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} :
    IsMinCommonNonadjPair G x y ↔
      x ≠ y ∧
        ¬ G.Adj x y ∧
        G.degree x ≤ G.degree y ∧
        (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
          (partM G x y).card ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) ∧
        (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
          (G.neighborFinset u ∩ G.neighborFinset v).card = (partM G x y).card →
          G.degree x + G.degree y ≤ G.degree u + G.degree v) :=
  Iff.rfl

/-- Distinctness of the vertices in a minimum common-neighborhood nonadjacent pair. -/
theorem IsMinCommonNonadjPair.ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsMinCommonNonadjPair G x y) : x ≠ y :=
  h.1

/-- Nonadjacency of the vertices in a minimum common-neighborhood nonadjacent pair. -/
theorem IsMinCommonNonadjPair.not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsMinCommonNonadjPair G x y) : ¬ G.Adj x y :=
  h.2.1

/-- Degree ordering `d(x) ≤ d(y)` for a minimum common-neighborhood nonadjacent pair. -/
theorem IsMinCommonNonadjPair.degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsMinCommonNonadjPair G x y) : G.degree x ≤ G.degree y :=
  h.2.2.1

/-- Minimality of `|partM G x y|` among all distinct nonadjacent vertex pairs. -/
theorem IsMinCommonNonadjPair.card_partM_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsMinCommonNonadjPair G x y) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (partM G x y).card ≤ (G.neighborFinset u ∩ G.neighborFinset v).card :=
  h.2.2.2.1 huv hnadj

/-- Minimality of `d(x) + d(y)` among all distinct nonadjacent pairs achieving `|partM G x y|`. -/
theorem IsMinCommonNonadjPair.le_degree_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsMinCommonNonadjPair G x y) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hcard : (G.neighborFinset u ∩ G.neighborFinset v).card = (partM G x y).card) :
    G.degree x + G.degree y ≤ G.degree u + G.degree v :=
  h.2.2.2.2 huv hnadj hcard

/-- Secondary degree-sum minimality from an upper bound `|N(u) ∩ N(v)| ≤ |partM G x y|`. -/
theorem IsMinCommonNonadjPair.le_degree_add_degree_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsMinCommonNonadjPair G x y) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hle : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ (partM G x y).card) :
    G.degree x + G.degree y ≤ G.degree u + G.degree v :=
  h.le_degree_add_degree huv hnadj (le_antisymm hle (h.card_partM_le huv hnadj))

/-- Every non-complete finite simple graph admits a minimum common-neighborhood nonadjacent pair. -/
theorem exists_isMinCommonNonadjPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊤) :
    ∃ x y : V, IsMinCommonNonadjPair G x y := by
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    apply hne
    ext u v
    exact ⟨fun h => G.ne_of_adj h, fun h => hall u v h⟩
  obtain ⟨u₀, v₀, huv₀, hnadj₀⟩ := hex
  let S : Finset (V × V) := Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  have hS : S.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀, hnadj₀⟩⟩
  let commonCard : V × V → ℕ := fun p => (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
  obtain ⟨p₁, hp₁S, hp₁min⟩ := Finset.exists_min_image S commonCard hS
  let S' : Finset (V × V) := S.filter fun p => commonCard p = commonCard p₁
  have hS' : S'.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁S, rfl⟩⟩
  obtain ⟨p₂, hp₂S', hp₂min⟩ :=
    Finset.exists_min_image S' (fun p => G.degree p.1 + G.degree p.2) hS'
  obtain ⟨hp₂S, hp₂eq⟩ := Finset.mem_filter.mp hp₂S'
  obtain ⟨hp₂_ne, hp₂_nadj⟩ := (Finset.mem_filter.mp hp₂S).2
  have hmin_card : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → commonCard p₂ ≤ commonCard (u, v) := by
    intro u v huv hnadj
    rw [hp₂eq]
    exact hp₁min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hnadj⟩)
  have hmin_deg : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → commonCard (u, v) = commonCard p₂ →
      G.degree p₂.1 + G.degree p₂.2 ≤ G.degree u + G.degree v := by
    intro u v huv hnadj hcard
    refine hp₂min (u, v) (Finset.mem_filter.mpr ⟨?_, hcard.trans hp₂eq⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hnadj⟩
  rcases le_total (G.degree p₂.1) (G.degree p₂.2) with hdeg | hdeg
  · exact ⟨p₂.1, p₂.2, hp₂_ne, hp₂_nadj, hdeg, hmin_card, hmin_deg⟩
  · refine ⟨p₂.2, p₂.1, hp₂_ne.symm, fun h => hp₂_nadj h.symm, hdeg, ?_, ?_⟩
    · intro u v huv hnadj
      simpa [partM_def, commonCard, Finset.inter_comm] using hmin_card huv hnadj
    · intro u v huv hnadj hcard
      have hcard' : commonCard (u, v) = commonCard p₂ := by
        simpa [partM_def, commonCard, Finset.inter_comm] using hcard
      simpa [add_comm] using hmin_deg huv hnadj hcard'

/-- Because `x` and `y` are distinct and disjoint from `partM G x y`, the graph has at least
`|partM G x y| + 2` vertices. -/
theorem card_partM_add_two_le_card_of_minCommon {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : IsMinCommonNonadjPair G x y) :
    (partM G x y).card + 2 ≤ Fintype.card V := by
  have huniv := card_univ_eq_part_sum hxy.ne hxy.not_adj
  omega

/-- For any minimum common-neighborhood nonadjacent pair `(x, y)`, the graph `G` is
`|partM G x y|`-vertex-connected. -/
theorem isVertexConnected_card_partM_of_minCommon {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : IsMinCommonNonadjPair G x y) :
    G.IsVertexConnected (partM G x y).card := by
  have hn := card_partM_add_two_le_card_of_minCommon hxy
  exact isVertexConnected_of_forall_inter_ge (by omega) fun _ _ huv hnadj =>
    hxy.card_partM_le huv hnadj

/-- Every vertex in `G` has degree at least `|partM G x y|` when `(x, y)` is a minimum
common-neighborhood nonadjacent pair. -/
theorem card_partM_le_degree_of_minCommon {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : IsMinCommonNonadjPair G x y)
    (v : V) :
    (partM G x y).card ≤ G.degree v :=
  le_degree_of_isVertexConnected (isVertexConnected_card_partM_of_minCommon hxy) v

/-! ### Complete-bipartite supergraph structure across `m`-cuts and 2-CIST-partitions -/

/-- If `(x, y)` is a minimum common-neighborhood nonadjacent pair and `U` is a vertex cut of size
`|partM G x y|`, then `V \ U` has at least `2` vertices and `G` contains all edges between `U` and
`V \ U`. -/
theorem adj_sdiff_of_minCommon_of_card_eq_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : IsMinCommonNonadjPair G x y)
    {U : Finset V} (hU : U.card = (partM G x y).card)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    2 ≤ (Finset.univ \ U).card ∧ ∀ u ∈ U, ∀ w ∈ Finset.univ \ U, G.Adj u w := by
  have hn := card_partM_add_two_le_card_of_minCommon hxy
  have hW_card : 2 ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
    omega
  refine ⟨hW_card, fun u hu w hw => ?_⟩
  have hwU : w ∉ (U : Set V) := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_coe.mp h)
  let w' : ↥(U : Set V)ᶜ := ⟨w, hwU⟩
  let C₁ := (G.induce (U : Set V)ᶜ).connectedComponentMk w'
  have hw₁ : w' ∈ C₁.supp := by simp [C₁]
  have hex : ∃ z' : ↥(U : Set V)ᶜ, z' ∉ C₁.supp := by
    by_contra! hall
    apply hcut
    intro a b
    exact C₁.reachable_of_mem_supp (hall a) (hall b)
  obtain ⟨z', hz'⟩ := hex
  have hwz_ne : w'.1 ≠ z'.1 := fun h => hz' ((Subtype.ext h : w' = z') ▸ hw₁)
  have hwz_nadj : ¬ G.Adj w'.1 z'.1 := fun hadj =>
    hz' (C₁.mem_supp_of_adj_mem_supp hw₁ (hadj : (G.induce (U : Set V)ᶜ).Adj w' z'))
  have hsub : G.neighborFinset w'.1 ∩ G.neighborFinset z'.1 ⊆ U := by
    intro t ht
    simp only [Finset.mem_inter, mem_neighborFinset] at ht
    by_contra htU
    let t' : ↥(U : Set V)ᶜ := ⟨t, htU⟩
    have ht₁ : t' ∈ C₁.supp :=
      C₁.mem_supp_of_adj_mem_supp hw₁ (ht.1 : (G.induce (U : Set V)ᶜ).Adj w' t')
    exact hz' (C₁.mem_supp_of_adj_mem_supp ht₁ (ht.2.symm : (G.induce (U : Set V)ᶜ).Adj t' z'))
  have heq : G.neighborFinset w'.1 ∩ G.neighborFinset z'.1 = U := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hU]
    exact hxy.card_partM_le hwz_ne hwz_nadj
  have hu_mem : u ∈ G.neighborFinset w'.1 ∩ G.neighborFinset z'.1 := by rwa [heq]
  exact ((G.mem_neighborFinset w u).mp (Finset.mem_inter.mp hu_mem).1).symm

/-- Specialized complete-bipartite cut lemma for `M = partM G x y`: if `G - M` is disconnected,
then `V \ M` has at least `2` vertices and every vertex of `M` is adjacent to every vertex outside
`M`. -/
theorem adj_sdiff_partM_of_minCommon_of_not_preconnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : IsMinCommonNonadjPair G x y)
    (hcut : ¬ (G.induce ((partM G x y : Finset V) : Set V)ᶜ).Preconnected) :
    2 ≤ (Finset.univ \ partM G x y).card ∧
      ∀ u ∈ partM G x y, ∀ w ∈ Finset.univ \ partM G x y, G.Adj u w :=
  adj_sdiff_of_minCommon_of_card_eq_cut hxy rfl hcut

/-- Helper for complete bipartite blocks `B({a₁, a₂}, S, G)` with `|S| ≥ 2`: establishes both
connectedness and existence of a `4`-cycle. -/
private lemma connected_and_fourCycle_pair_block {V : Type*} {G : SimpleGraph V}
    {a₁ a₂ : V} {S : Finset V} (ha : a₁ ≠ a₂) (hdisj : Disjoint ({a₁, a₂} : Set V) (S : Set V))
    (hS : 2 ≤ S.card) (hadj : ∀ a ∈ ({a₁, a₂} : Set V), ∀ b ∈ S, G.Adj a b) :
    (bipartiteCutGraph G ({a₁, a₂} : Set V) (S : Set V)).Connected ∧
      ∃ (u : ↥(({a₁, a₂} : Set V) ∪ (S : Set V)))
        (c : (bipartiteCutGraph G ({a₁, a₂} : Set V) (S : Set V)).Walk u u), c.IsCycle := by
  classical
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨b₁, b₂, hb₁₂, rfl⟩ := Finset.card_eq_two.mp hTcard
  have hb₁S : b₁ ∈ S := hTS (Finset.mem_insert_self b₁ {b₂})
  have hb₂S : b₂ ∈ S := hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
  let A : Set V := {a₁, a₂}
  let B : Set V := (S : Set V)
  have ha₁A : a₁ ∈ A := Set.mem_insert a₁ {a₂}
  have ha₂A : a₂ ∈ A := Set.mem_insert_of_mem a₁ (Set.mem_singleton a₂)
  have hb₁B : b₁ ∈ B := hb₁S
  have hb₂B : b₂ ∈ B := hb₂S
  let a₁₀ : ↥(A ∪ B) := ⟨a₁, Set.mem_union_left B ha₁A⟩
  let b₁₀ : ↥(A ∪ B) := ⟨b₁, Set.mem_union_right A hb₁B⟩
  let a₂₀ : ↥(A ∪ B) := ⟨a₂, Set.mem_union_left B ha₂A⟩
  have e₁ : (bipartiteCutGraph G A B).Adj a₁₀ b₁₀ := ⟨hadj a₁ ha₁A b₁ hb₁S, .inl ⟨ha₁A, hb₁B⟩⟩
  have e₂ : (bipartiteCutGraph G A B).Adj b₁₀ a₂₀ :=
    ⟨(hadj a₂ ha₂A b₁ hb₁S).symm, .inr ⟨hb₁B, ha₂A⟩⟩
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨a₁₀, fun ⟨z, hz⟩ => ?_⟩, ?_⟩
  · rcases hz with hzA | hzB
    · rcases hzA with rfl | hza₂
      · exact Reachable.rfl
      · obtain rfl := Set.mem_singleton_iff.mp hza₂
        exact e₁.reachable.trans e₂.reachable
    · have ez : (bipartiteCutGraph G A B).Adj a₁₀ ⟨z, Set.mem_union_right A hzB⟩ :=
        ⟨hadj a₁ ha₁A z hzB, .inl ⟨ha₁A, hzB⟩⟩
      exact ez.reachable
  · obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj ha₁A ha₂A ha hb₁B hb₂B hb₁₂
      (hadj a₁ ha₁A b₁ hb₁S) (hadj a₂ ha₂A b₁ hb₁S).symm
      (hadj a₂ ha₂A b₂ hb₂S) (hadj a₁ ha₁A b₂ hb₂S).symm
    exact ⟨a₁₀, c, hc⟩

/-- Subcase `|M| ≥ 4` and `|V \ M| ≥ 4` of the complete-bipartite supergraph construction, using
two disjoint complete bipartite blocks in `B(V₁, V₂, G)`. -/
private lemma hasCISTPartition_two_of_completeBetween_ge_four {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : Finset V}
    (hM : 4 ≤ M.card) (hW : 4 ≤ (Finset.univ \ M).card)
    (hcomp : ∀ u ∈ M, ∀ w ∈ Finset.univ \ M, G.Adj u w) :
    HasCISTPartition G 2 := by
  let W : Finset V := Finset.univ \ M
  have hW4 : 4 ≤ W.card := hW
  have hdisjMW : Disjoint M W := Finset.disjoint_sdiff
  have hunivMW : M ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ M)
  obtain ⟨P, hPM, hPcard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ M.card)
  obtain ⟨u₁, u₂, hu₁₂, rfl⟩ := Finset.card_eq_two.mp hPcard
  have hu₁M : u₁ ∈ M := hPM (Finset.mem_insert_self u₁ {u₂})
  have hu₂M : u₂ ∈ M := hPM (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
  obtain ⟨Q, hQW, hQcard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ W.card)
  obtain ⟨w₁, w₂, hw₁₂, rfl⟩ := Finset.card_eq_two.mp hQcard
  have hw₁W : w₁ ∈ W := hQW (Finset.mem_insert_self w₁ {w₂})
  have hw₂W : w₂ ∈ W := hQW (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
  let M' : Finset V := M \ {u₁, u₂}
  let W' : Finset V := W \ {w₁, w₂}
  have hM'_card : 2 ≤ M'.card := by
    rw [Finset.card_sdiff_of_subset hPM, Finset.card_pair hu₁₂]
    omega
  have hW'_card : 2 ≤ W'.card := by
    rw [Finset.card_sdiff_of_subset hQW, Finset.card_pair hw₁₂]
    omega
  obtain ⟨u₃, hu₃M'⟩ := Finset.card_pos.mp (by omega : 0 < M'.card)
  obtain ⟨w₃, hw₃W'⟩ := Finset.card_pos.mp (by omega : 0 < W'.card)
  let V₁f : Finset V := {u₁, u₂, w₁, w₂}
  let V₁ : Set V := (V₁f : Set V)
  let V₂ : Set V := V₁ᶜ
  have hu₁V₁ : u₁ ∈ V₁ := by simp [V₁, V₁f]
  have hu₂V₁ : u₂ ∈ V₁ := by simp [V₁, V₁f]
  have hw₁V₁ : w₁ ∈ V₁ := by simp [V₁, V₁f]
  have hw₂V₁ : w₂ ∈ V₁ := by simp [V₁, V₁f]
  have hM'_sub : (M' : Set V) ⊆ V₂ := by
    intro z hz
    obtain ⟨hzM, hzu⟩ := Finset.mem_sdiff.mp hz
    have hzw : z ∉ W := Finset.disjoint_left.mp hdisjMW hzM
    simp only [V₂, V₁, V₁f, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, fun h => hzw (h ▸ hw₁W), fun h => hzw (h ▸ hw₂W)⟩
    · exact fun h => hzu (Finset.mem_insert.mpr (.inl h))
    · exact fun h => hzu (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h)))
  have hW'_sub : (W' : Set V) ⊆ V₂ := by
    intro z hz
    obtain ⟨hzW, hzw⟩ := Finset.mem_sdiff.mp hz
    have hzM : z ∉ M := Finset.disjoint_right.mp hdisjMW hzW
    simp only [V₂, V₁, V₁f, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨fun h => hzM (h ▸ hu₁M), fun h => hzM (h ▸ hu₂M), ?_, ?_⟩
    · exact fun h => hzw (Finset.mem_insert.mpr (.inl h))
    · exact fun h => hzw (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h)))
  have hconn₁ : (G.induce V₁).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u₁, hu₁V₁⟩, fun ⟨z, hz⟩ => ?_⟩
    have ew₁ : (G.induce V₁).Adj ⟨u₁, hu₁V₁⟩ ⟨w₁, hw₁V₁⟩ := hcomp u₁ hu₁M w₁ hw₁W
    have eu₂ : (G.induce V₁).Adj ⟨w₁, hw₁V₁⟩ ⟨u₂, hu₂V₁⟩ := (hcomp u₂ hu₂M w₁ hw₁W).symm
    have ew₂ : (G.induce V₁).Adj ⟨u₁, hu₁V₁⟩ ⟨w₂, hw₂V₁⟩ := hcomp u₁ hu₁M w₂ hw₂W
    simp only [V₁, V₁f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Reachable.rfl
    · exact (Adj.reachable (G := G.induce V₁) ew₁).trans (Adj.reachable (G := G.induce V₁) eu₂)
    · exact Adj.reachable (G := G.induce V₁) ew₁
    · exact Adj.reachable (G := G.induce V₁) ew₂
  have hconn₂ : (G.induce V₂).Connected := by
    have hu₃V₂ : u₃ ∈ V₂ := hM'_sub hu₃M'
    have hw₃V₂ : w₃ ∈ V₂ := hW'_sub hw₃W'
    have eu₃w₃ : (G.induce V₂).Adj ⟨u₃, hu₃V₂⟩ ⟨w₃, hw₃V₂⟩ :=
      hcomp u₃ (Finset.mem_sdiff.mp hu₃M').1 w₃ (Finset.mem_sdiff.mp hw₃W').1
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u₃, hu₃V₂⟩, fun ⟨z, hz⟩ => ?_⟩
    have hz_univ : z ∈ M ∪ W := hunivMW.symm ▸ Finset.mem_univ z
    rcases Finset.mem_union.mp hz_univ with hzM | hzW
    · have ez : (G.induce V₂).Adj ⟨w₃, hw₃V₂⟩ ⟨z, hz⟩ :=
        (hcomp z hzM w₃ (Finset.mem_sdiff.mp hw₃W').1).symm
      exact (Adj.reachable (G := G.induce V₂) eu₃w₃).trans (Adj.reachable (G := G.induce V₂) ez)
    · have ez : (G.induce V₂).Adj ⟨u₃, hu₃V₂⟩ ⟨z, hz⟩ :=
        hcomp u₃ (Finset.mem_sdiff.mp hu₃M').1 z hzW
      exact Adj.reachable (G := G.induce V₂) ez
  let A₁ : Set V := {u₁, u₂}
  let B₁ : Set V := (W' : Set V)
  let A₂ : Set V := {w₁, w₂}
  let B₂ : Set V := (M' : Set V)
  have hA₁ : A₁ ⊆ V₁ := by
    rintro z (rfl | h)
    · exact hu₁V₁
    · exact Set.mem_singleton_iff.mp h ▸ hu₂V₁
  have hA₂ : A₂ ⊆ V₁ := by
    rintro z (rfl | h)
    · exact hw₁V₁
    · exact Set.mem_singleton_iff.mp h ▸ hw₂V₁
  have hdisj₁ : Disjoint A₁ B₁ := Disjoint.mono hA₁ hW'_sub disjoint_compl_right
  have hdisj₂ : Disjoint A₂ B₂ := Disjoint.mono hA₂ hM'_sub disjoint_compl_right
  obtain ⟨hconnB₁, hcyc₁⟩ := connected_and_fourCycle_pair_block hu₁₂ hdisj₁ hW'_card
    (fun a ha b hb => by
      have haM : a ∈ M := by
        rcases ha with rfl | h
        · exact hu₁M
        · exact Set.mem_singleton_iff.mp h ▸ hu₂M
      exact hcomp a haM b (Finset.mem_sdiff.mp hb).1)
  obtain ⟨hconnB₂, hcyc₂⟩ := connected_and_fourCycle_pair_block hw₁₂ hdisj₂ hM'_card
    (fun a ha b hb => by
      have haW : a ∈ W := by
        rcases ha with rfl | h
        · exact hw₁W
        · exact Set.mem_singleton_iff.mp h ▸ hw₂W
      exact (hcomp b (Finset.mem_sdiff.mp hb).1 a haW).symm)
  refine hasCISTPartition_two_of_two_blocks disjoint_compl_right (Set.union_compl_self V₁)
    hconn₁ hconn₂ hA₁ hW'_sub hA₂ hM'_sub ?_ hconnB₁ hcyc₁ hconnB₂ hcyc₂
  intro z _
  have hz_univ : z ∈ M ∪ W := hunivMW.symm ▸ Finset.mem_univ z
  rcases Finset.mem_union.mp hz_univ with hzM | hzW
  · by_cases hzu : z ∈ ({u₁, u₂} : Finset V)
    · exact .inl (.inl (by simpa [A₁] using hzu))
    · exact .inr (.inr (Finset.mem_sdiff.mpr ⟨hzM, hzu⟩))
  · by_cases hzw : z ∈ ({w₁, w₂} : Finset V)
    · exact .inr (.inl (by simpa [A₂] using hzw))
    · exact .inl (.inr (Finset.mem_sdiff.mpr ⟨hzW, hzw⟩))

/-- Symmetric subcase where one side `B` of a complete bipartite cover `(A, B)` has cardinality `3`
and `|V| ≥ 8` under the neighborhood-union condition (handles both `|V \ M| = 3` and `|M| = 3`). -/
private lemma hasCISTPartition_two_of_completeBetween_card_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hn : 8 ≤ Fintype.card V) (hdisjAB : Disjoint A B) (hunivAB : A ∪ B = Finset.univ)
    (hB : B.card = 3) (hcomp : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hunion : ∀ ⦃x y : V⦄, x ≠ y → ¬ G.Adj x y →
      Fintype.card V ≤ 2 * (G.neighborFinset x ∪ G.neighborFinset y).card) :
    HasCISTPartition G 2 := by
  have hsum_card : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisjAB, hunivAB, Finset.card_univ]
  have hA_card : 5 ≤ A.card := by omega
  have hex_edge : ∃ u₁ ∈ A, ∃ u₃ ∈ A, G.Adj u₁ u₃ := by
    by_contra! hno
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hnadj : ¬ G.Adj u₁ u₂ := hno u₁ hu₁ u₂ hu₂
    have hsub : G.neighborFinset u₁ ∪ G.neighborFinset u₂ ⊆ B := by
      intro z hz
      have hz_univ : z ∈ A ∪ B := hunivAB.symm ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hz_univ with hzA | hzB
      · rcases Finset.mem_union.mp hz with hz₁ | hz₂
        · exact (hno u₁ hu₁ z hzA ((G.mem_neighborFinset u₁ z).mp hz₁)).elim
        · exact (hno u₂ hu₂ z hzA ((G.mem_neighborFinset u₂ z).mp hz₂)).elim
      · exact hzB
    have hle : (G.neighborFinset u₁ ∪ G.neighborFinset u₂).card ≤ 3 :=
      hB ▸ Finset.card_le_card hsub
    have hge := hunion hu₁₂ hnadj
    omega
  obtain ⟨u₁, hu₁A, u₃, hu₃A, hadj₁₃⟩ := hex_edge
  have hu₁₃ : u₁ ≠ u₃ := G.ne_of_adj hadj₁₃
  have hsub₁₃ : ({u₁, u₃} : Finset V) ⊆ A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact hu₁A
    · exact Finset.mem_singleton.mp h ▸ hu₃A
  have hdiff_pos : 0 < (A \ {u₁, u₃}).card := by
    rw [Finset.card_sdiff_of_subset hsub₁₃, Finset.card_pair hu₁₃]
    omega
  obtain ⟨u₂, hu₂_mem⟩ := Finset.card_pos.mp hdiff_pos
  obtain ⟨hu₂A, hu₂_not⟩ := Finset.mem_sdiff.mp hu₂_mem
  have hu₁₂ : u₁ ≠ u₂ := fun h => hu₂_not (Finset.mem_insert.mpr (.inl h.symm))
  have hu₂₃ : u₂ ≠ u₃ := fun h =>
    hu₂_not (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h)))
  obtain ⟨w₁, w₂, w₃, hw₁₂, hw₁₃, hw₂₃, hB_eq⟩ := Finset.card_eq_three.mp hB
  have hw₁B : w₁ ∈ B := hB_eq ▸ by simp
  have hw₂B : w₂ ∈ B := hB_eq ▸ by simp
  have hw₃B : w₃ ∈ B := hB_eq ▸ by simp
  have ne_AB : ∀ {a b : V}, a ∈ A → b ∈ B → a ≠ b :=
    fun ha hb h => Finset.disjoint_left.mp hdisjAB ha (h ▸ hb)
  let V₁f : Finset V := {u₁, u₂, w₁}
  let V₁ : Set V := (V₁f : Set V)
  let V₂ : Set V := V₁ᶜ
  have hu₁V₁ : u₁ ∈ V₁ := by simp [V₁, V₁f]
  have hu₂V₁ : u₂ ∈ V₁ := by simp [V₁, V₁f]
  have hw₁V₁ : w₁ ∈ V₁ := by simp [V₁, V₁f]
  have hu₃V₂ : u₃ ∈ V₂ := by
    simp [V₂, V₁, V₁f, hu₁₃.symm, hu₂₃.symm, ne_AB hu₃A hw₁B]
  have hw₂V₂ : w₂ ∈ V₂ := by
    simp [V₂, V₁, V₁f, (ne_AB hu₁A hw₂B).symm, (ne_AB hu₂A hw₂B).symm, hw₁₂.symm]
  have hw₃V₂ : w₃ ∈ V₂ := by
    simp [V₂, V₁, V₁f, (ne_AB hu₁A hw₃B).symm, (ne_AB hu₂A hw₃B).symm, hw₁₃.symm]
  have hconn₁ : (G.induce V₁).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨w₁, hw₁V₁⟩, fun ⟨z, hz⟩ => ?_⟩
    simp only [V₁, V₁f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · have e : (G.induce V₁).Adj ⟨w₁, hw₁V₁⟩ ⟨z, hu₁V₁⟩ := (hcomp z hu₁A w₁ hw₁B).symm
      exact Adj.reachable (G := G.induce V₁) e
    · have e : (G.induce V₁).Adj ⟨w₁, hw₁V₁⟩ ⟨z, hu₂V₁⟩ := (hcomp z hu₂A w₁ hw₁B).symm
      exact Adj.reachable (G := G.induce V₁) e
    · exact Reachable.rfl
  have hconn₂ : (G.induce V₂).Connected := by
    have ew₂u₃ : (G.induce V₂).Adj ⟨w₂, hw₂V₂⟩ ⟨u₃, hu₃V₂⟩ := (hcomp u₃ hu₃A w₂ hw₂B).symm
    have eu₃w₃ : (G.induce V₂).Adj ⟨u₃, hu₃V₂⟩ ⟨w₃, hw₃V₂⟩ := hcomp u₃ hu₃A w₃ hw₃B
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨w₂, hw₂V₂⟩, fun ⟨z, hz⟩ => ?_⟩
    have hz_univ : z ∈ A ∪ B := hunivAB.symm ▸ Finset.mem_univ z
    rcases Finset.mem_union.mp hz_univ with hzA | hzB
    · have e : (G.induce V₂).Adj ⟨w₂, hw₂V₂⟩ ⟨z, hz⟩ := (hcomp z hzA w₂ hw₂B).symm
      exact Adj.reachable (G := G.induce V₂) e
    · rw [hB_eq] at hzB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
      rcases hzB with rfl | rfl | rfl
      · exact (hz hw₁V₁).elim
      · exact Reachable.rfl
      · exact (Adj.reachable (G := G.induce V₂) ew₂u₃).trans
          (Adj.reachable (G := G.induce V₂) eu₃w₃)
  let BG := bipartiteCutGraph G V₁ V₂
  let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_left V₂ hu₁V₁⟩
  let u₂B : ↥(V₁ ∪ V₂) := ⟨u₂, Set.mem_union_left V₂ hu₂V₁⟩
  let w₁B : ↥(V₁ ∪ V₂) := ⟨w₁, Set.mem_union_left V₂ hw₁V₁⟩
  let u₃B : ↥(V₁ ∪ V₂) := ⟨u₃, Set.mem_union_right V₁ hu₃V₂⟩
  let w₂B : ↥(V₁ ∪ V₂) := ⟨w₂, Set.mem_union_right V₁ hw₂V₂⟩
  let w₃B : ↥(V₁ ∪ V₂) := ⟨w₃, Set.mem_union_right V₁ hw₃V₂⟩
  have r_w₂ : BG.Reachable u₁B w₂B :=
    ((bipartiteCutGraph_adj u₁B w₂B).mpr ⟨hcomp u₁ hu₁A w₂ hw₂B, .inl ⟨hu₁V₁, hw₂V₂⟩⟩).reachable
  have r_w₃ : BG.Reachable u₁B w₃B :=
    ((bipartiteCutGraph_adj u₁B w₃B).mpr ⟨hcomp u₁ hu₁A w₃ hw₃B, .inl ⟨hu₁V₁, hw₃V₂⟩⟩).reachable
  have r_u₂ : BG.Reachable u₁B u₂B :=
    r_w₂.trans (((bipartiteCutGraph_adj w₂B u₂B).mpr
      ⟨(hcomp u₂ hu₂A w₂ hw₂B).symm, .inr ⟨hw₂V₂, hu₂V₁⟩⟩).reachable)
  have r_u₃ : BG.Reachable u₁B u₃B :=
    ((bipartiteCutGraph_adj u₁B u₃B).mpr ⟨hadj₁₃, .inl ⟨hu₁V₁, hu₃V₂⟩⟩).reachable
  have r_w₁ : BG.Reachable u₁B w₁B :=
    r_u₃.trans (((bipartiteCutGraph_adj u₃B w₁B).mpr
      ⟨hcomp u₃ hu₃A w₁ hw₁B, .inr ⟨hu₃V₂, hw₁V₁⟩⟩).reachable)
  have hconnB : BG.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨u₁B, fun ⟨z, hz⟩ => ?_⟩
    rcases hz with hz₁ | hz₂
    · simp only [V₁, V₁f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz₁
      rcases hz₁ with rfl | rfl | rfl
      · exact Reachable.rfl
      · exact r_u₂
      · exact r_w₁
    · have hz_univ : z ∈ A ∪ B := hunivAB.symm ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hz_univ with hzA | hzB
      · have ez : BG.Adj w₁B ⟨z, Set.mem_union_right V₁ hz₂⟩ :=
          (bipartiteCutGraph_adj _ _).mpr ⟨(hcomp z hzA w₁ hw₁B).symm, .inl ⟨hw₁V₁, hz₂⟩⟩
        exact r_w₁.trans ez.reachable
      · rw [hB_eq] at hzB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with rfl | rfl | rfl
        · exact (hz₂ hw₁V₁).elim
        · exact r_w₂
        · exact r_w₃
  obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph disjoint_compl_right
    hu₁V₁ hu₂V₁ hu₁₂ hw₂V₂ hw₃V₂ hw₂₃
    (hcomp u₁ hu₁A w₂ hw₂B) (hcomp u₂ hu₂A w₂ hw₂B).symm
    (hcomp u₂ hu₂A w₃ hw₃B) (hcomp u₁ hu₁A w₃ hw₃B).symm
  exact hasCISTPartition_two_of_connected_of_exists_cycle disjoint_compl_right
    (Set.union_compl_self V₁) hconn₁ hconn₂ hconnB ⟨u₁B, c, hc⟩

/-- Subcase `|V \ M| = 2` (with `|V| ≥ 8`, hence `|M| ≥ 6`) of the complete-bipartite supergraph
construction, splitting on whether `G[M]` has maximum degree at least `2` or at most `1`. -/
private lemma hasCISTPartition_two_of_completeBetween_card_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset V}
    (hn : 8 ≤ Fintype.card V) (hW : (Finset.univ \ M).card = 2)
    (hcomp : ∀ u ∈ M, ∀ w ∈ Finset.univ \ M, G.Adj u w)
    (hunion : ∀ ⦃x y : V⦄, x ≠ y → ¬ G.Adj x y →
      Fintype.card V ≤ 2 * (G.neighborFinset x ∪ G.neighborFinset y).card) :
    HasCISTPartition G 2 := by
  let W : Finset V := Finset.univ \ M
  have hW2 : W.card = 2 := hW
  have hdisjMW : Disjoint M W := Finset.disjoint_sdiff
  have hunivMW : M ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ M)
  have hsum_card : M.card + W.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisjMW, hunivMW, Finset.card_univ]
  have hM_card : 6 ≤ M.card := by omega
  obtain ⟨w₁, w₂, hw₁₂, hW_eq⟩ := Finset.card_eq_two.mp hW2
  have hw₁W : w₁ ∈ W := hW_eq ▸ by simp
  have hw₂W : w₂ ∈ W := hW_eq ▸ by simp
  have ne_MW : ∀ {u w : V}, u ∈ M → w ∈ W → u ≠ w :=
    fun hu hw h => Finset.disjoint_left.mp hdisjMW hu (h ▸ hw)
  by_cases hex2 : ∃ u₁ ∈ M, 2 ≤ (G.neighborFinset u₁ ∩ M).card
  · obtain ⟨u₁, hu₁M, hu₁_deg⟩ := hex2
    obtain ⟨u₂, hu₂_mem, u₃, hu₃_mem, hu₂₃⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u₁ ∩ M).card)
    obtain ⟨hu₂N, hu₂M⟩ := Finset.mem_inter.mp hu₂_mem
    obtain ⟨hu₃N, hu₃M⟩ := Finset.mem_inter.mp hu₃_mem
    have hadj₁₂ : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp hu₂N
    have hadj₁₃ : G.Adj u₁ u₃ := (G.mem_neighborFinset u₁ u₃).mp hu₃N
    let V₁f : Finset V := {u₁, w₁}
    let V₁ : Set V := (V₁f : Set V)
    let V₂ : Set V := V₁ᶜ
    have hu₁V₁ : u₁ ∈ V₁ := by simp [V₁, V₁f]
    have hw₁V₁ : w₁ ∈ V₁ := by simp [V₁, V₁f]
    have hu₂V₂ : u₂ ∈ V₂ := by
      simp [V₂, V₁, V₁f, (G.ne_of_adj hadj₁₂).symm, ne_MW hu₂M hw₁W]
    have hu₃V₂ : u₃ ∈ V₂ := by
      simp [V₂, V₁, V₁f, (G.ne_of_adj hadj₁₃).symm, ne_MW hu₃M hw₁W]
    have hw₂V₂ : w₂ ∈ V₂ := by
      simp [V₂, V₁, V₁f, (ne_MW hu₁M hw₂W).symm, hw₁₂.symm]
    have hconn₁ : (G.induce V₁).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u₁, hu₁V₁⟩, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₁, V₁f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Reachable.rfl
      · have e : (G.induce V₁).Adj ⟨u₁, hu₁V₁⟩ ⟨z, hw₁V₁⟩ := hcomp u₁ hu₁M z hw₁W
        exact Adj.reachable (G := G.induce V₁) e
    have hconn₂ : (G.induce V₂).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨w₂, hw₂V₂⟩, fun ⟨z, hz⟩ => ?_⟩
      have hz_univ : z ∈ M ∪ W := hunivMW.symm ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hz_univ with hzM | hzW
      · have e : (G.induce V₂).Adj ⟨w₂, hw₂V₂⟩ ⟨z, hz⟩ := (hcomp z hzM w₂ hw₂W).symm
        exact Adj.reachable (G := G.induce V₂) e
      · rw [hW_eq] at hzW
        rcases Finset.mem_insert.mp hzW with rfl | hzw₂
        · exact (hz hw₁V₁).elim
        · obtain rfl := Finset.mem_singleton.mp hzw₂
          exact Reachable.rfl
    let BG := bipartiteCutGraph G V₁ V₂
    let w₁B : ↥(V₁ ∪ V₂) := ⟨w₁, Set.mem_union_left V₂ hw₁V₁⟩
    let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_left V₂ hu₁V₁⟩
    let u₂B : ↥(V₁ ∪ V₂) := ⟨u₂, Set.mem_union_right V₁ hu₂V₂⟩
    let w₂B : ↥(V₁ ∪ V₂) := ⟨w₂, Set.mem_union_right V₁ hw₂V₂⟩
    have r_u₂ : BG.Reachable w₁B u₂B :=
      ((bipartiteCutGraph_adj w₁B u₂B).mpr
        ⟨(hcomp u₂ hu₂M w₁ hw₁W).symm, .inl ⟨hw₁V₁, hu₂V₂⟩⟩).reachable
    have r_u₁ : BG.Reachable w₁B u₁B :=
      r_u₂.trans (((bipartiteCutGraph_adj u₂B u₁B).mpr
        ⟨hadj₁₂.symm, .inr ⟨hu₂V₂, hu₁V₁⟩⟩).reachable)
    have r_w₂ : BG.Reachable w₁B w₂B :=
      r_u₁.trans (((bipartiteCutGraph_adj u₁B w₂B).mpr
        ⟨hcomp u₁ hu₁M w₂ hw₂W, .inl ⟨hu₁V₁, hw₂V₂⟩⟩).reachable)
    have hconnB : BG.Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨w₁B, fun ⟨z, hz⟩ => ?_⟩
      rcases hz with hz₁ | hz₂
      · simp only [V₁, V₁f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz₁
        rcases hz₁ with rfl | rfl
        · exact r_u₁
        · exact Reachable.rfl
      · have hz_univ : z ∈ M ∪ W := hunivMW.symm ▸ Finset.mem_univ z
        rcases Finset.mem_union.mp hz_univ with hzM | hzW
        · have ez : BG.Adj w₁B ⟨z, Set.mem_union_right V₁ hz₂⟩ :=
            (bipartiteCutGraph_adj _ _).mpr ⟨(hcomp z hzM w₁ hw₁W).symm, .inl ⟨hw₁V₁, hz₂⟩⟩
          exact ez.reachable
        · rw [hW_eq] at hzW
          rcases Finset.mem_insert.mp hzW with rfl | hzw₂
          · exact (hz₂ hw₁V₁).elim
          · obtain rfl := Finset.mem_singleton.mp hzw₂
            exact r_w₂
    obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph disjoint_compl_right
      hu₁V₁ hw₁V₁ (ne_MW hu₁M hw₁W) hu₂V₂ hu₃V₂ hu₂₃
      hadj₁₂ (hcomp u₂ hu₂M w₁ hw₁W) (hcomp u₃ hu₃M w₁ hw₁W).symm hadj₁₃.symm
    exact hasCISTPartition_two_of_connected_of_exists_cycle disjoint_compl_right
      (Set.union_compl_self V₁) hconn₁ hconn₂ hconnB ⟨u₁B, c, hc⟩
  · push Not at hex2
    have hle1 : ∀ u ∈ M, (G.neighborFinset u ∩ M).card ≤ 1 := fun u hu => by
      have := hex2 u hu
      omega
    have h_not_two_iso : ∀ ⦃x₁ x₂ : V⦄, x₁ ∈ M → x₂ ∈ M → x₁ ≠ x₂ →
        0 < (G.neighborFinset x₁ ∩ M).card ∨ 0 < (G.neighborFinset x₂ ∩ M).card := by
      intro x₁ x₂ hx₁ hx₂ hx₁₂
      by_contra! hzero
      have h0₁ : G.neighborFinset x₁ ∩ M = ∅ := Finset.card_eq_zero.mp (by omega)
      have h0₂ : G.neighborFinset x₂ ∩ M = ∅ := Finset.card_eq_zero.mp (by omega)
      have hnadj : ¬ G.Adj x₁ x₂ := fun h => by
        have : x₂ ∈ G.neighborFinset x₁ ∩ M :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₁ x₂).mpr h, hx₂⟩
        rw [h0₁] at this
        exact Finset.notMem_empty x₂ this
      have hsub : G.neighborFinset x₁ ∪ G.neighborFinset x₂ ⊆ W := by
        intro z hz
        have hz_univ : z ∈ M ∪ W := hunivMW.symm ▸ Finset.mem_univ z
        rcases Finset.mem_union.mp hz_univ with hzM | hzW
        · rcases Finset.mem_union.mp hz with hz₁ | hz₂
          · have : z ∈ G.neighborFinset x₁ ∩ M := Finset.mem_inter.mpr ⟨hz₁, hzM⟩
            rw [h0₁] at this
            exact (Finset.notMem_empty z this).elim
          · have : z ∈ G.neighborFinset x₂ ∩ M := Finset.mem_inter.mpr ⟨hz₂, hzM⟩
            rw [h0₂] at this
            exact (Finset.notMem_empty z this).elim
        · exact hzW
      have hle : (G.neighborFinset x₁ ∪ G.neighborFinset x₂).card ≤ 2 :=
        hW2 ▸ Finset.card_le_card hsub
      have hge := hunion hx₁₂ hnadj
      omega
    have hex_e₁ : ∃ a₁ ∈ M, 0 < (G.neighborFinset a₁ ∩ M).card := by
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
      rcases h_not_two_iso hp₁ hp₂ hp₁₂ with h₁ | h₂
      · exact ⟨p₁, hp₁, h₁⟩
      · exact ⟨p₂, hp₂, h₂⟩
    obtain ⟨a₁, ha₁M, ha₁_pos⟩ := hex_e₁
    obtain ⟨b₁, hb₁_mem⟩ := Finset.card_pos.mp ha₁_pos
    obtain ⟨hb₁N, hb₁M⟩ := Finset.mem_inter.mp hb₁_mem
    have hadj₁ : G.Adj a₁ b₁ := (G.mem_neighborFinset a₁ b₁).mp hb₁N
    have ha₁b₁ : a₁ ≠ b₁ := G.ne_of_adj hadj₁
    let M' : Finset V := M \ {a₁, b₁}
    have hsub_ab₁ : ({a₁, b₁} : Finset V) ⊆ M := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact ha₁M
      · exact Finset.mem_singleton.mp h ▸ hb₁M
    have hM'_card : 4 ≤ M'.card := by
      rw [Finset.card_sdiff_of_subset hsub_ab₁, Finset.card_pair ha₁b₁]
      omega
    have hex_e₂ : ∃ a₂ ∈ M', 0 < (G.neighborFinset a₂ ∩ M).card := by
      obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < M'.card)
      rcases h_not_two_iso (Finset.mem_sdiff.mp hq₁).1 (Finset.mem_sdiff.mp hq₂).1 hq₁₂ with
        h₁ | h₂
      · exact ⟨q₁, hq₁, h₁⟩
      · exact ⟨q₂, hq₂, h₂⟩
    obtain ⟨a₂, ha₂M', ha₂_pos⟩ := hex_e₂
    obtain ⟨ha₂M, ha₂_not⟩ := Finset.mem_sdiff.mp ha₂M'
    have ha₂_ne_a₁ : a₂ ≠ a₁ := fun h => ha₂_not (Finset.mem_insert.mpr (.inl h))
    have ha₂_ne_b₁ : a₂ ≠ b₁ := fun h =>
      ha₂_not (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h)))
    obtain ⟨b₂, hb₂_mem⟩ := Finset.card_pos.mp ha₂_pos
    obtain ⟨hb₂N, hb₂M⟩ := Finset.mem_inter.mp hb₂_mem
    have hadj₂ : G.Adj a₂ b₂ := (G.mem_neighborFinset a₂ b₂).mp hb₂N
    have ha₂b₂ : a₂ ≠ b₂ := G.ne_of_adj hadj₂
    have hb₂_ne_a₁ : b₂ ≠ a₁ := by
      intro heq
      have hadj₂' : G.Adj a₂ a₁ := heq ▸ hadj₂
      have hsub2 : ({b₁, a₂} : Finset V) ⊆ G.neighborFinset a₁ ∩ M := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ z).mpr hadj₁, hb₁M⟩
        · obtain rfl := Finset.mem_singleton.mp h
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ z).mpr hadj₂'.symm, ha₂M⟩
      have hcard2 : 2 ≤ (G.neighborFinset a₁ ∩ M).card := by
        rw [← Finset.card_pair ha₂_ne_b₁.symm]
        exact Finset.card_le_card hsub2
      have := hle1 a₁ ha₁M
      omega
    have hb₂_ne_b₁ : b₂ ≠ b₁ := by
      intro heq
      have hadj₂' : G.Adj a₂ b₁ := heq ▸ hadj₂
      have hsub2 : ({a₁, a₂} : Finset V) ⊆ G.neighborFinset b₁ ∩ M := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b₁ z).mpr hadj₁.symm, ha₁M⟩
        · obtain rfl := Finset.mem_singleton.mp h
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b₁ z).mpr hadj₂'.symm, ha₂M⟩
      have hcard2 : 2 ≤ (G.neighborFinset b₁ ∩ M).card := by
        rw [← Finset.card_pair ha₂_ne_a₁.symm]
        exact Finset.card_le_card hsub2
      have := hle1 b₁ hb₁M
      omega
    let V₁f : Finset V := {w₁, a₁, a₂}
    let V₁ : Set V := (V₁f : Set V)
    let V₂ : Set V := V₁ᶜ
    have hw₁V₁ : w₁ ∈ V₁ := by simp [V₁, V₁f]
    have ha₁V₁ : a₁ ∈ V₁ := by simp [V₁, V₁f]
    have ha₂V₁ : a₂ ∈ V₁ := by simp [V₁, V₁f]
    have hb₁V₂ : b₁ ∈ V₂ := by
      simp [V₂, V₁, V₁f, ne_MW hb₁M hw₁W, ha₁b₁.symm, ha₂_ne_b₁.symm]
    have hb₂V₂ : b₂ ∈ V₂ := by
      simp [V₂, V₁, V₁f, ne_MW hb₂M hw₁W, hb₂_ne_a₁, ha₂b₂.symm]
    have hw₂V₂ : w₂ ∈ V₂ := by
      simp [V₂, V₁, V₁f, hw₁₂.symm, (ne_MW ha₁M hw₂W).symm, (ne_MW ha₂M hw₂W).symm]
    have hconn₁ : (G.induce V₁).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨w₁, hw₁V₁⟩, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₁, V₁f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Reachable.rfl
      · have e : (G.induce V₁).Adj ⟨w₁, hw₁V₁⟩ ⟨z, ha₁V₁⟩ := (hcomp z ha₁M w₁ hw₁W).symm
        exact Adj.reachable (G := G.induce V₁) e
      · have e : (G.induce V₁).Adj ⟨w₁, hw₁V₁⟩ ⟨z, ha₂V₁⟩ := (hcomp z ha₂M w₁ hw₁W).symm
        exact Adj.reachable (G := G.induce V₁) e
    have hconn₂ : (G.induce V₂).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨w₂, hw₂V₂⟩, fun ⟨z, hz⟩ => ?_⟩
      have hz_univ : z ∈ M ∪ W := hunivMW.symm ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hz_univ with hzM | hzW
      · have e : (G.induce V₂).Adj ⟨w₂, hw₂V₂⟩ ⟨z, hz⟩ := (hcomp z hzM w₂ hw₂W).symm
        exact Adj.reachable (G := G.induce V₂) e
      · rw [hW_eq] at hzW
        rcases Finset.mem_insert.mp hzW with rfl | hzw₂
        · exact (hz hw₁V₁).elim
        · obtain rfl := Finset.mem_singleton.mp hzw₂
          exact Reachable.rfl
    let BG := bipartiteCutGraph G V₁ V₂
    let w₁B : ↥(V₁ ∪ V₂) := ⟨w₁, Set.mem_union_left V₂ hw₁V₁⟩
    let a₁B : ↥(V₁ ∪ V₂) := ⟨a₁, Set.mem_union_left V₂ ha₁V₁⟩
    let a₂B : ↥(V₁ ∪ V₂) := ⟨a₂, Set.mem_union_left V₂ ha₂V₁⟩
    let b₁B : ↥(V₁ ∪ V₂) := ⟨b₁, Set.mem_union_right V₁ hb₁V₂⟩
    let w₂B : ↥(V₁ ∪ V₂) := ⟨w₂, Set.mem_union_right V₁ hw₂V₂⟩
    have r_b₁ : BG.Reachable w₁B b₁B :=
      ((bipartiteCutGraph_adj w₁B b₁B).mpr
        ⟨(hcomp b₁ hb₁M w₁ hw₁W).symm, .inl ⟨hw₁V₁, hb₁V₂⟩⟩).reachable
    have r_a₁ : BG.Reachable w₁B a₁B :=
      r_b₁.trans (((bipartiteCutGraph_adj b₁B a₁B).mpr
        ⟨hadj₁.symm, .inr ⟨hb₁V₂, ha₁V₁⟩⟩).reachable)
    have r_w₂ : BG.Reachable w₁B w₂B :=
      r_a₁.trans (((bipartiteCutGraph_adj a₁B w₂B).mpr
        ⟨hcomp a₁ ha₁M w₂ hw₂W, .inl ⟨ha₁V₁, hw₂V₂⟩⟩).reachable)
    have r_a₂ : BG.Reachable w₁B a₂B :=
      r_w₂.trans (((bipartiteCutGraph_adj w₂B a₂B).mpr
        ⟨(hcomp a₂ ha₂M w₂ hw₂W).symm, .inr ⟨hw₂V₂, ha₂V₁⟩⟩).reachable)
    have hconnB : BG.Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨w₁B, fun ⟨z, hz⟩ => ?_⟩
      rcases hz with hz₁ | hz₂
      · simp only [V₁, V₁f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz₁
        rcases hz₁ with rfl | rfl | rfl
        · exact Reachable.rfl
        · exact r_a₁
        · exact r_a₂
      · have hz_univ : z ∈ M ∪ W := hunivMW.symm ▸ Finset.mem_univ z
        rcases Finset.mem_union.mp hz_univ with hzM | hzW
        · have ez : BG.Adj w₁B ⟨z, Set.mem_union_right V₁ hz₂⟩ :=
            (bipartiteCutGraph_adj _ _).mpr ⟨(hcomp z hzM w₁ hw₁W).symm, .inl ⟨hw₁V₁, hz₂⟩⟩
          exact ez.reachable
        · rw [hW_eq] at hzW
          rcases Finset.mem_insert.mp hzW with rfl | hzw₂
          · exact (hz₂ hw₁V₁).elim
          · obtain rfl := Finset.mem_singleton.mp hzw₂
            exact r_w₂
    obtain ⟨c, hc⟩ := exists_sixCycle_bipartiteCutGraph disjoint_compl_right
      hw₁V₁ ha₁V₁ ha₂V₁ (ne_MW ha₁M hw₁W).symm (ne_MW ha₂M hw₁W).symm ha₂_ne_a₁.symm
      hb₁V₂ hw₂V₂ hb₂V₂ (ne_MW hb₁M hw₂W) hb₂_ne_b₁.symm (ne_MW hb₂M hw₂W).symm
      (hcomp b₁ hb₁M w₁ hw₁W).symm hadj₁.symm (hcomp a₁ ha₁M w₂ hw₂W)
      (hcomp a₂ ha₂M w₂ hw₂W).symm hadj₂ (hcomp b₂ hb₂M w₁ hw₁W)
    exact hasCISTPartition_two_of_connected_of_exists_cycle disjoint_compl_right
      (Set.union_compl_self V₁) hconn₁ hconn₂ hconnB ⟨w₁B, c, hc⟩

/-- If `G` of order at least `8` contains every edge between `M` (`|M| ≥ 3`) and `V \ M`
(`|V \ M| ≥ 2`) and satisfies the neighborhood-union bound `|V| ≤ 2 |N(a) ∪ N(b)|` on distinct
nonadjacent pairs, then `G` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_completeBetween_of_union_ge {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset V}
    (hn : 8 ≤ Fintype.card V) (hM : 3 ≤ M.card) (hW : 2 ≤ (Finset.univ \ M).card)
    (hcomp : ∀ u ∈ M, ∀ w ∈ Finset.univ \ M, G.Adj u w)
    (hunion : ∀ ⦃a b : V⦄, a ≠ b → ¬ G.Adj a b →
      Fintype.card V ≤ 2 * (G.neighborFinset a ∪ G.neighborFinset b).card) :
    HasCISTPartition G 2 := by
  let W : Finset V := Finset.univ \ M
  have hdisjMW : Disjoint M W := Finset.disjoint_sdiff
  have hunivMW : M ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ M)
  rcases eq_or_lt_of_le hM with hM3 | hM4
  · exact hasCISTPartition_two_of_completeBetween_card_three hn hdisjMW.symm
      (Finset.union_comm M W ▸ hunivMW) hM3.symm (fun w hw u hu => (hcomp u hu w hw).symm) hunion
  · rcases eq_or_lt_of_le hW with hW2 | hW3
    · exact hasCISTPartition_two_of_completeBetween_card_two hn hW2.symm hcomp hunion
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hW3 : 3 ≤ W.card) with hW3_eq | hW4
      · exact hasCISTPartition_two_of_completeBetween_card_three hn hdisjMW hunivMW hW3_eq.symm
          hcomp hunion
      · exact hasCISTPartition_two_of_completeBetween_ge_four hM4 hW4 hcomp

/-- General `m`-cut CIST-partition theorem: for an extremal pair `(x, y)` with `|partM G x y| ≥ 3`
in a graph of order at least `8` satisfying `|V| ≤ 2 |N(u) ∪ N(v)|` on distinct nonadjacent pairs,
if any `U` of size `|partM G x y|` disconnects `G`, then `G` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_minCommon_of_card_eq_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset v).card)
    {x y : V} (hxy : IsMinCommonNonadjPair G x y) (hm : 3 ≤ (partM G x y).card)
    {U : Finset V} (hU : U.card = (partM G x y).card)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    HasCISTPartition G 2 := by
  obtain ⟨hW, hcomp⟩ := adj_sdiff_of_minCommon_of_card_eq_cut hxy hU hcut
  exact hasCISTPartition_two_of_completeBetween_of_union_ge hn (hU ▸ hm) hW hcomp hunion

/-- Disconnected `G - partM G x y` branch: if `|V| ≥ 8`, both union and intersection conditions
hold on distinct nonadjacent pairs, `(x, y)` is a minimum common-neighborhood nonadjacent pair, and
`G - partM G x y` is not preconnected, then `G` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_minCommon_of_not_preconnected_partM {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset v).card)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {x y : V} (hxy : IsMinCommonNonadjPair G x y)
    (hcut : ¬ (G.induce ((partM G x y : Finset V) : Set V)ᶜ).Preconnected) :
    HasCISTPartition G 2 :=
  hasCISTPartition_two_of_minCommon_of_card_eq_cut hn hunion hxy (hinter hxy.ne hxy.not_adj) rfl
    hcut

/-- Spanning-tree corollary of the disconnected `G - partM G x y` branch: `G` has two completely
independent spanning trees. -/
theorem hasCISTs_two_of_minCommon_of_not_preconnected_partM {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset v).card)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {x y : V} (hxy : IsMinCommonNonadjPair G x y)
    (hcut : ¬ (G.induce ((partM G x y : Finset V) : Set V)ᶜ).Preconnected) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition (connected_of_inter_ge_three (by omega) hinter) (by decide)
    (hasCISTPartition_two_of_minCommon_of_not_preconnected_partM hn hunion hinter hxy hcut)

/-! ### Empty-exterior branch (`partD G x y = ∅`) -/

/-- Empty-exterior branch: if `|V| ≥ 8`, the union and common-neighborhood bounds hold on distinct
nonadjacent pairs, `(x, y)` is a minimum common-neighborhood nonadjacent pair, and
`partD G x y = ∅`, then `G` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_minCommon_of_partD_eq_empty {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset v).card)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {x y : V} (hxy : IsMinCommonNonadjPair G x y) (hD : partD G x y = ∅) :
    HasCISTPartition G 2 := by
  let M : Finset V := partM G x y
  have hm : 3 ≤ M.card := hinter hxy.ne hxy.not_adj
  obtain ⟨R, hRM, hRcard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ M.card)
  obtain ⟨u₁, u₂, hu₁₂, rfl⟩ := Finset.card_eq_two.mp hRcard
  have hu₁M : u₁ ∈ M := hRM (Finset.mem_insert_self u₁ {u₂})
  have hu₂M : u₂ ∈ M := hRM (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
  let S₀ : Finset V := M \ {u₁, u₂}
  have hS₀_sub : S₀ ⊆ M := Finset.sdiff_subset
  have hS₀_card : S₀.card = M.card - 2 := by
    rw [Finset.card_sdiff_of_subset hRM, Finset.card_pair hu₁₂]
  obtain ⟨s₀, hs₀S₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  have hs₀M : s₀ ∈ M := hS₀_sub hs₀S₀
  let V₁F : Finset V := insert x (insert y S₀)
  have hdisj_xy_M : Disjoint ({x, y} : Finset V) M := disjoint_pair_partM G x y
  have hx_not_S₀ : x ∉ S₀ := fun h =>
    Finset.disjoint_left.mp hdisj_xy_M (Finset.mem_insert_self x {y}) (hS₀_sub h)
  have hy_not_S₀ : y ∉ S₀ := fun h =>
    Finset.disjoint_left.mp hdisj_xy_M
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) (hS₀_sub h)
  have hx_not_ins : x ∉ insert y S₀ := by
    simp [hxy.ne, hx_not_S₀]
  have hV₁F_card : V₁F.card = M.card := by
    rw [Finset.card_insert_of_notMem hx_not_ins, Finset.card_insert_of_notMem hy_not_S₀, hS₀_card]
    omega
  by_cases hpre : (G.induce (V₁F : Set V)ᶜ).Preconnected
  · let V₁ : Set V := (V₁F : Set V)
    let V₂ : Set V := V₁ᶜ
    have hxV₁ : x ∈ V₁ := by simp [V₁, V₁F]
    have hyV₁ : y ∈ V₁ := by simp [V₁, V₁F]
    have hs₀V₁ : s₀ ∈ V₁ := by simp [V₁, V₁F, hs₀S₀]
    have hu₁_not_xy : u₁ ≠ x ∧ u₁ ≠ y := by
      refine ⟨fun h => Finset.disjoint_right.mp hdisj_xy_M hu₁M (h ▸ by simp),
        fun h => Finset.disjoint_right.mp hdisj_xy_M hu₁M (h ▸ by simp)⟩
    have hu₂_not_xy : u₂ ≠ x ∧ u₂ ≠ y := by
      refine ⟨fun h => Finset.disjoint_right.mp hdisj_xy_M hu₂M (h ▸ by simp),
        fun h => Finset.disjoint_right.mp hdisj_xy_M hu₂M (h ▸ by simp)⟩
    have hu₁V₂ : u₁ ∈ V₂ := by
      simp [V₂, V₁, V₁F, S₀, hu₁_not_xy.1, hu₁_not_xy.2]
    have hu₂V₂ : u₂ ∈ V₂ := by
      simp [V₂, V₁, V₁F, S₀, hu₂_not_xy.1, hu₂_not_xy.2]
    have hconn₁ : (G.induce V₁).Connected := by
      have exs₀ : (G.induce V₁).Adj ⟨x, hxV₁⟩ ⟨s₀, hs₀V₁⟩ := (mem_partM.mp hs₀M).1
      have es₀y : (G.induce V₁).Adj ⟨s₀, hs₀V₁⟩ ⟨y, hyV₁⟩ := (mem_partM.mp hs₀M).2.symm
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, hxV₁⟩, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₁, V₁F, Finset.mem_coe, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hzS₀
      · exact Reachable.rfl
      · exact (Adj.reachable (G := G.induce V₁) exs₀).trans
          (Adj.reachable (G := G.induce V₁) es₀y)
      · have e : (G.induce V₁).Adj ⟨x, hxV₁⟩ ⟨z, by simp [V₁, V₁F, hzS₀]⟩ :=
          (mem_partM.mp (hS₀_sub hzS₀)).1
        exact Adj.reachable (G := G.induce V₁) e
    have hconn₂ : (G.induce V₂).Connected := by
      have : Nonempty ↥V₂ := ⟨⟨u₁, hu₁V₂⟩⟩
      exact ⟨hpre⟩
    let BG := bipartiteCutGraph G V₁ V₂
    let xB : ↥(V₁ ∪ V₂) := ⟨x, Set.mem_union_left V₂ hxV₁⟩
    let yB : ↥(V₁ ∪ V₂) := ⟨y, Set.mem_union_left V₂ hyV₁⟩
    let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_right V₁ hu₁V₂⟩
    have r_u₁ : BG.Reachable xB u₁B :=
      ((bipartiteCutGraph_adj xB u₁B).mpr ⟨(mem_partM.mp hu₁M).1, .inl ⟨hxV₁, hu₁V₂⟩⟩).reachable
    have r_y : BG.Reachable xB yB :=
      r_u₁.trans (((bipartiteCutGraph_adj u₁B yB).mpr
        ⟨(mem_partM.mp hu₁M).2.symm, .inr ⟨hu₁V₂, hyV₁⟩⟩).reachable)
    have r_V₂ : ∀ ⦃z : V⦄ (hz : z ∈ V₂), BG.Reachable xB ⟨z, Set.mem_union_right V₁ hz⟩ := by
      intro z hz
      rcases eq_or_mem_part G x y z with rfl | rfl | hzM | hzX | hzY | hzD
      · exact (hz hxV₁).elim
      · exact (hz hyV₁).elim
      · exact ((bipartiteCutGraph_adj xB _).mpr
          ⟨(mem_partM.mp hzM).1, .inl ⟨hxV₁, hz⟩⟩).reachable
      · exact ((bipartiteCutGraph_adj xB _).mpr
          ⟨(mem_partX.mp hzX).1, .inl ⟨hxV₁, hz⟩⟩).reachable
      · exact r_y.trans (((bipartiteCutGraph_adj yB _).mpr
          ⟨(mem_partY.mp hzY).1, .inl ⟨hyV₁, hz⟩⟩).reachable)
      · rw [hD] at hzD
        exact (Finset.notMem_empty z hzD).elim
    have hconnB : BG.Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨xB, fun ⟨z, hz⟩ => ?_⟩
      rcases hz with hz₁ | hz₂
      · simp only [V₁, V₁F, Finset.mem_coe, Finset.mem_insert] at hz₁
        rcases hz₁ with rfl | rfl | hzS₀
        · exact Reachable.rfl
        · exact r_y
        · have hz_deg : M.card ≤ G.degree z := card_partM_le_degree_of_minCommon hxy z
          have hnot_sub : ¬ G.neighborFinset z ⊆ V₁F := by
            intro hsub
            have hsub_er : G.neighborFinset z ⊆ V₁F.erase z := by
              intro w hw
              exact Finset.mem_erase.mpr
                ⟨fun h => G.loopless.irrefl z (h ▸ (G.mem_neighborFinset z w).mp hw), hsub hw⟩
            have hle_er : G.degree z ≤ (V₁F.erase z).card := by
              rw [← G.card_neighborFinset_eq_degree z]
              exact Finset.card_le_card hsub_er
            have hzV₁F : z ∈ V₁F := by simp [V₁F, hzS₀]
            have her_card : (V₁F.erase z).card + 1 = M.card := by
              rw [← hV₁F_card]
              exact Finset.card_erase_add_one hzV₁F
            omega
          obtain ⟨w, hwN, hw_not⟩ := Finset.not_subset.mp hnot_sub
          have hwV₂ : w ∈ V₂ := hw_not
          have hzV₁ : z ∈ V₁ := by simp [V₁, V₁F, hzS₀]
          have ezw : BG.Adj ⟨w, Set.mem_union_right V₁ hwV₂⟩ ⟨z, Set.mem_union_left V₂ hzV₁⟩ :=
            (bipartiteCutGraph_adj _ _).mpr
              ⟨((G.mem_neighborFinset z w).mp hwN).symm, .inr ⟨hwV₂, hzV₁⟩⟩
          exact (r_V₂ hwV₂).trans ezw.reachable
      · exact r_V₂ hz₂
    obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph disjoint_compl_right
      hxV₁ hyV₁ hxy.ne hu₁V₂ hu₂V₂ hu₁₂
      (mem_partM.mp hu₁M).1 (mem_partM.mp hu₁M).2.symm
      (mem_partM.mp hu₂M).2 (mem_partM.mp hu₂M).1.symm
    exact hasCISTPartition_two_of_connected_of_exists_cycle disjoint_compl_right
      (Set.union_compl_self V₁) hconn₁ hconn₂ hconnB ⟨xB, c, hc⟩
  · exact hasCISTPartition_two_of_minCommon_of_card_eq_cut hn hunion hxy hm hV₁F_card hpre

/-- Spanning-tree corollary of the empty-exterior branch: when `partD G x y = ∅` and `|V| ≥ 8`,
`G` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_minCommon_of_partD_eq_empty {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset v).card)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {x y : V} (hxy : IsMinCommonNonadjPair G x y) (hD : partD G x y = ∅) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition (connected_of_inter_ge_three (by omega) hinter) (by decide)
    (hasCISTPartition_two_of_minCommon_of_partD_eq_empty hn hunion hinter hxy hD)

end Papers.arxiv_2502_11522
