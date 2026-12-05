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

public import Papers.arxiv_2502_11522.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Preliminary Structural Lemmas for Fan's CIST Condition

This module establishes the vertex-cut, common-neighbor, and small-connectivity results needed for
Fan's distance-two degree-sum condition for two completely independent spanning trees in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2502_11522.exists_neighbor_in_component_of_isVertexConnected`,
  `Papers.arxiv_2502_11522.exists_edist_eq_two_mem_supp_of_isVertexConnected`,
  `Papers.arxiv_2502_11522.card_induce_compl_eq_sub`,
  `Papers.arxiv_2502_11522.sum_connectedComponent_ncard_compl`:
  in a $|U|$-vertex-connected graph separated by $U$, every vertex of $U$ has a neighbor in every
  component of $G - U$, yielding distance-two vertex pairs across distinct components, together
  with component cardinality identities and degree bounds for $G - U$.
* `Papers.arxiv_2502_11522.exists_commonNeighbors_card_ge_two`,
  `Papers.arxiv_2502_11522.neighborFinset_union_eq_of_commonNeighbors_card_eq_two`:
  for any distance-two pair $x, y$ in a graph with $\mu_2(G) \ge n$, $|N(x) \cap N(y)| \ge 2$, and
  equality forces $N(x) \cup N(y) = V(G) \setminus \{x, y\}$.
* `Papers.arxiv_2502_11522.isVertexConnected_two_of_muTwo_ge`,
  `Papers.arxiv_2502_11522.card_connectedComponent_induce_compl_eq_two_of_cut`:
  every connected graph of order $n \ge 3$ with $\mu_2(G) \ge n$ is $2$-connected, and deleting any
  $2$-vertex cut leaves exactly two connected components.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_vertexConnectivity_eq_two`:
  every connected graph of order $n \ge 7$ with $\mu_2(G) \ge n$ and $\kappa(G) = 2$ admits a
  $2$-CIST-partition.

## Source correspondence

* Section 2 (Lemmas 2.1, 2.2, and 2.3) of Jie Ma and Junqing Cai,
  *Fan's condition for completely independent spanning trees*, `arXiv:2502.11522v1`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Vertex cuts, components, and distance-two pairs -/

private lemma walk_exit_mem_supp {V : Type*} {G : SimpleGraph V} {U : Finset V} {u : V}
    {C : (G.induce (U : Set V)ᶜ).ConnectedComponent} {b : ↥(U : Set V)ᶜ} (hb : b ∉ C.supp)
    {z₀ b₀ : V} (hb₀ : b₀ = b.1) (p : G.Walk z₀ b₀)
    (hp : ∀ w ∈ p.support, w ∉ ((U : Set V) \ {u}))
    (hz₀ : ∃ z : ↥(U : Set V)ᶜ, z ∈ C.supp ∧ z.1 = z₀) :
    ∃ x ∈ C.supp, G.Adj u x.1 := by
  induction p with
  | nil =>
    obtain ⟨z, hz, hzb⟩ := hz₀
    have : z = b := Subtype.ext (hzb.trans hb₀)
    exact (hb (this ▸ hz)).elim
  | @cons z₀ w _ hadj q ih =>
    obtain ⟨z, hz, rfl⟩ := hz₀
    by_cases hw : w ∈ (U : Set V)
    · have hnw : w ∉ ((U : Set V) \ {u}) :=
        hp w (List.mem_cons_of_mem z.1 q.start_mem_support)
      have hwu : w = u := by
        by_contra hne
        exact hnw ⟨hw, hne⟩
      exact ⟨z, hz, hwu ▸ hadj.symm⟩
    · let w' : ↥(U : Set V)ᶜ := ⟨w, hw⟩
      have hadj' : (G.induce (U : Set V)ᶜ).Adj z w' := hadj
      have hwC : w' ∈ C.supp := C.mem_supp_of_adj_mem_supp hz hadj'
      exact ih hb₀ (fun y hy => hp y (List.mem_cons_of_mem z.1 hy)) ⟨w', hwC, rfl⟩

/-- If `G` is `|U|`-vertex-connected and `G - U` is disconnected, then every vertex `u ∈ U` has a
neighbor in every connected component `C` of `G - U`. -/
theorem exists_neighbor_in_component_of_isVertexConnected {V : Type*} {G : SimpleGraph V}
    {U : Finset V} (hconn : G.IsVertexConnected U.card)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected)
    (C : (G.induce (U : Set V)ᶜ).ConnectedComponent) {u : V} (hu : u ∈ U) :
    ∃ x ∈ C.supp, G.Adj u x.1 := by
  have hex : ∃ b : ↥(U : Set V)ᶜ, b ∉ C.supp := by
    by_contra! hall
    apply hcut
    intro x y
    exact C.reachable_of_mem_supp (hall x) (hall y)
  obtain ⟨b, hb⟩ := hex
  let a : ↥(U : Set V)ᶜ := C.out
  have ha : a ∈ C.supp := C.out_eq
  let s : Set V := (U : Set V) \ {u}
  have hs : s.encard < (U.card : ℕ∞) := by
    have hfin : (U : Set V).Finite := U.finite_toSet
    have hsfin : s.Finite := hfin.sdiff
    rw [← Set.encard_coe_eq_coe_finsetCard,
      ← Set.encard_sdiff_singleton_add_one (by exact hu : u ∈ (U : Set V)),
      ← hsfin.cast_ncard_eq]
    norm_cast
    exact Nat.lt_succ_self _
  have ha_s : a.1 ∉ s := fun h => a.2 h.1
  have hb_s : b.1 ∉ s := fun h => b.2 h.1
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (hconn.isVertexReachable a.1 b.1)
    hs ha_s hb_s
  exact walk_exit_mem_supp hb rfl p hp ⟨a, ha, rfl⟩

/-- Any two vertices in distinct connected components of `G - U` with a common neighbor in `U` are
at distance `2` in `G`. -/
theorem edist_eq_two_of_mem_supp_ne_of_adj {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {C₁ C₂ : (G.induce (U : Set V)ᶜ).ConnectedComponent} (hne : C₁ ≠ C₂)
    {x y : ↥(U : Set V)ᶜ} (hx : x ∈ C₁.supp) (hy : y ∈ C₂.supp)
    {u : V} (hux : G.Adj u x.1) (huy : G.Adj u y.1) :
    G.edist x.1 y.1 = 2 := by
  refine edist_eq_two_iff_exists_common_neighbor.mpr ⟨?_, ?_, u, hux.symm, huy⟩
  · intro heq
    have hxy : x = y := Subtype.ext heq
    exact hne (ConnectedComponent.eq_of_common_vertex hx (hxy ▸ hy))
  · intro hadj
    have hadj' : (G.induce (U : Set V)ᶜ).Adj x y := hadj
    exact hne (ConnectedComponent.eq_of_common_vertex hx
      ((C₂.mem_supp_congr_adj hadj').mpr hy))

/-- If `G` is `|U|`-vertex-connected and `C₁ ≠ C₂` are distinct connected components of `G - U`,
then every `u ∈ U` has neighbors `x ∈ C₁` and `y ∈ C₂` with `G.edist x y = 2`. -/
theorem exists_edist_eq_two_mem_supp_of_isVertexConnected {V : Type*} {G : SimpleGraph V}
    {U : Finset V} (hconn : G.IsVertexConnected U.card)
    {C₁ C₂ : (G.induce (U : Set V)ᶜ).ConnectedComponent} (hne : C₁ ≠ C₂)
    {u : V} (hu : u ∈ U) :
    ∃ x ∈ C₁.supp, ∃ y ∈ C₂.supp, G.Adj u x.1 ∧ G.Adj u y.1 ∧ G.edist x.1 y.1 = 2 := by
  have hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected := by
    intro hpre
    have := hpre.subsingleton_connectedComponent
    exact hne (Subsingleton.elim C₁ C₂)
  obtain ⟨x, hx, hux⟩ := exists_neighbor_in_component_of_isVertexConnected hconn hcut C₁ hu
  obtain ⟨y, hy, huy⟩ := exists_neighbor_in_component_of_isVertexConnected hconn hcut C₂ hu
  exact ⟨x, hx, y, hy, hux, huy, edist_eq_two_of_mem_supp_ne_of_adj hne hx hy hux huy⟩

/-- If `U` is strictly smaller than `V` and `G - U` is not preconnected, then `G - U` has at
least two distinct connected components. -/
theorem exists_distinct_components_of_not_preconnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {U : Finset V} (hcard : U.card < Fintype.card V)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    ∃ C₁ C₂ : (G.induce (U : Set V)ᶜ).ConnectedComponent, C₁ ≠ C₂ := by
  classical
  have hne_compl : (U : Set V)ᶜ.Nonempty := by
    by_contra! hemp
    have hU : (U : Set V) = Set.univ := compl_empty_iff.mp hemp
    have : U = Finset.univ := Finset.coe_injective (by simpa using hU)
    rw [this, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  have : Nonempty ↥(U : Set V)ᶜ := Set.nonempty_coe_sort.mpr hne_compl
  have hnot_sub : ¬ Subsingleton (G.induce (U : Set V)ᶜ).ConnectedComponent := by
    rwa [subsingleton_connectedComponent_iff]
  have : Nontrivial (G.induce (U : Set V)ᶜ).ConnectedComponent :=
    not_subsingleton_iff_nontrivial.mp hnot_sub
  exact exists_pair_ne _

/-- The vertex count of `G - U` equals `|V| - |U|`. -/
theorem card_induce_compl_eq_sub {V : Type*} [Fintype V] (U : Finset V) :
    Nat.card ↥(U : Set V)ᶜ = Fintype.card V - U.card := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun x => x ∈ U)).trans (by simp [Fintype.card_coe])

/-- The component sizes of `G - U` sum to `|V| - |U|`. -/
theorem sum_connectedComponent_ncard_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (U : Finset V)
    [Fintype (G.induce (U : Set V)ᶜ).ConnectedComponent] :
    ∑ C : (G.induce (U : Set V)ᶜ).ConnectedComponent, C.supp.ncard = Fintype.card V - U.card := by
  rw [sum_connectedComponent_ncard_supp, card_induce_compl_eq_sub]

/-- Every vertex `v` in a connected component `C` of `G - U` has degree bounded by
`(|C| - 1) + |U|`, written without truncated subtraction as `G.degree v + 1 ≤ |C| + |U|`. -/
theorem degree_add_one_le_ncard_supp_add_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {C : (G.induce (U : Set V)ᶜ).ConnectedComponent}
    {v : ↥(U : Set V)ᶜ} (hv : v ∈ C.supp) :
    G.degree v.1 + 1 ≤ C.supp.ncard + U.card := by
  let S : Set V := Subtype.val '' (C.supp \ {v}) ∪ (U : Set V)
  have hsub : G.neighborSet v.1 ⊆ S := by
    intro w hw
    rw [mem_neighborSet] at hw
    by_cases hwU : w ∈ (U : Set V)
    · exact Or.inr hwU
    · let w' : ↥(U : Set V)ᶜ := ⟨w, hwU⟩
      have hadj' : (G.induce (U : Set V)ᶜ).Adj v w' := hw
      have hwC : w' ∈ C.supp := C.mem_supp_of_adj_mem_supp hv hadj'
      have hne : w' ≠ v := fun h => G.ne_of_adj hw (congrArg Subtype.val h).symm
      exact Or.inl ⟨w', ⟨hwC, hne⟩, rfl⟩
  have hdeg : G.degree v.1 ≤ (C.supp \ {v}).ncard + U.card := by
    calc G.degree v.1
        = (G.neighborSet v.1).ncard := G.ncard_neighborSet v.1 |>.symm
      _ ≤ S.ncard := Set.ncard_le_ncard hsub S.toFinite
      _ ≤ (Subtype.val '' (C.supp \ {v})).ncard + (U : Set V).ncard := Set.ncard_union_le _ _
      _ = (C.supp \ {v}).ncard + U.card := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hdiff : (C.supp \ {v}).ncard + 1 = C.supp.ncard :=
    Set.ncard_sdiff_singleton_add_one hv C.supp.toFinite
  omega

/-- Degree-sum upper bound for two vertices `v₁ ∈ C₁` and `v₂ ∈ C₂` in distinct connected
components of `G - U`. -/
theorem degree_add_degree_add_two_le_ncard_add_ncard {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    {C₁ C₂ : (G.induce (U : Set V)ᶜ).ConnectedComponent}
    {v₁ v₂ : ↥(U : Set V)ᶜ} (hv₁ : v₁ ∈ C₁.supp) (hv₂ : v₂ ∈ C₂.supp) :
    G.degree v₁.1 + G.degree v₂.1 + 2 ≤ C₁.supp.ncard + C₂.supp.ncard + 2 * U.card := by
  have h₁ := degree_add_one_le_ncard_supp_add_card hv₁
  have h₂ := degree_add_one_le_ncard_supp_add_card hv₂
  omega

/-- If `G` is `2`-vertex-connected, `G - U` is disconnected, and `C` is a component of `G - U`
with at least `2` vertices, then any given vertex `x₁ ∈ C` leaves another vertex `x₂ ∈ C \ {x₁}`
adjacent to some vertex of `U`. -/
theorem exists_mem_supp_ne_and_adj_mem_of_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) {U : Finset V}
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected)
    {C : (G.induce (U : Set V)ᶜ).ConnectedComponent}
    {x₁ : ↥(U : Set V)ᶜ} (hx₁ : x₁ ∈ C.supp) (hcard : 2 ≤ C.supp.ncard) :
    ∃ x₂ ∈ C.supp, x₂ ≠ x₁ ∧ ∃ u ∈ U, G.Adj x₂.1 u := by
  have hdiff_pos : 0 < (C.supp \ {x₁}).ncard := by
    have hdiff := Set.ncard_sdiff_singleton_add_one hx₁ C.supp.toFinite
    omega
  obtain ⟨a, ha_mem⟩ := (Set.ncard_pos (C.supp \ {x₁}).toFinite).mp hdiff_pos
  have haC : a ∈ C.supp := ha_mem.1
  have hax₁ : a ≠ x₁ := ha_mem.2
  have hex : ∃ b : ↥(U : Set V)ᶜ, b ∉ C.supp := by
    by_contra! hall
    apply hcut
    intro z₁ z₂
    exact C.reachable_of_mem_supp (hall z₁) (hall z₂)
  obtain ⟨b, hb⟩ := hex
  have ha_ne : a.1 ≠ x₁.1 := fun h => hax₁ (Subtype.ext h)
  have hb_ne : b.1 ≠ x₁.1 := fun h => hb ((Subtype.ext h : b = x₁) ▸ hx₁)
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable a.1 b.1)
    (s := {x₁.1}) (by simp) ha_ne hb_ne
  have haux : ∀ {z₀ b₀ : V}, b₀ = b.1 → ∀ (q : G.Walk z₀ b₀),
      (∀ w ∈ q.support, w ∉ ({x₁.1} : Set V)) →
      (∃ z : ↥(U : Set V)ᶜ, z ∈ C.supp ∧ z ≠ x₁ ∧ z.1 = z₀) →
      ∃ x₂ ∈ C.supp, x₂ ≠ x₁ ∧ ∃ u ∈ U, G.Adj x₂.1 u := by
    intro z₀ b₀ hb₀ q hq hz₀
    induction q with
    | nil =>
      obtain ⟨z, hz, _, hzb⟩ := hz₀
      have : z = b := Subtype.ext (hzb.trans hb₀)
      exact (hb (this ▸ hz)).elim
    | @cons z₀ w _ hadj q' ih =>
      obtain ⟨z, hz, hzx, rfl⟩ := hz₀
      by_cases hwU : w ∈ U
      · exact ⟨z, hz, hzx, w, hwU, hadj⟩
      · let w' : ↥(U : Set V)ᶜ := ⟨w, hwU⟩
        have hadj' : (G.induce (U : Set V)ᶜ).Adj z w' := hadj
        have hwC : w' ∈ C.supp := C.mem_supp_of_adj_mem_supp hz hadj'
        have hwx : w' ≠ x₁ := by
          intro h
          have hw_eq : w = x₁.1 := congrArg Subtype.val h
          exact hq w (List.mem_cons_of_mem z.1 q'.start_mem_support) (by simp [hw_eq])
        exact ih hb₀ (fun y hy => hq y (List.mem_cons_of_mem z.1 hy)) ⟨w', hwC, hwx, rfl⟩
  exact haux rfl p hp ⟨a, haC, hax₁, rfl⟩

/-! ### Common neighbors of distance-two pairs -/

private lemma neighborFinset_union_subset_sdiff_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hnadj : ¬ G.Adj x y) :
    G.neighborFinset x ∪ G.neighborFinset y ⊆ Finset.univ \ {x, y} := by
  intro z hz
  simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hz ⊢
  rcases hz with hxz | hyz
  · refine ⟨fun h => G.loopless.irrefl x (h ▸ hxz), fun h => hnadj (h ▸ hxz)⟩
  · refine ⟨fun h => hnadj (h ▸ hyz.symm), fun h => G.loopless.irrefl y (h ▸ hyz)⟩

/-- For any two vertices `x, y` at distance `2` in a graph satisfying `muTwo G ≥ |V|`, their common
neighborhood has cardinality at least `2`. -/
theorem exists_commonNeighbors_card_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hd : G.edist x y = 2) :
    2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  obtain ⟨hxy, hnadj, _⟩ := edist_eq_two_iff_exists_common_neighbor.mp hd
  have hsum : Fintype.card V ≤ G.degree x + G.degree y := le_muTwo_iff.mp hmu hd
  have hsub := neighborFinset_union_subset_sdiff_pair (G := G) hnadj
  have hunion : (G.neighborFinset x ∪ G.neighborFinset y).card ≤ Fintype.card V - 2 := by
    calc (G.neighborFinset x ∪ G.neighborFinset y).card
        ≤ (Finset.univ \ ({x, y} : Finset V)).card := Finset.card_le_card hsub
      _ = Fintype.card V - ({x, y} : Finset V).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      _ = Fintype.card V - 2 := by rw [Finset.card_pair hxy]
  have hinc := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  simp only [card_neighborFinset_eq_degree] at hinc
  have hcard2 : 2 ≤ Fintype.card V := by
    have hpair : ({x, y} : Finset V).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hxy, Finset.card_univ] at hpair
    exact hpair
  omega

/-- If `x, y` are at distance `2` in a graph with `muTwo G ≥ |V|` and have exactly `2` common
neighbors, then their neighborhoods cover `V \ {x, y}`. -/
theorem neighborFinset_union_eq_of_commonNeighbors_card_eq_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hd : G.edist x y = 2)
    (hcard : (G.neighborFinset x ∩ G.neighborFinset y).card = 2) :
    G.neighborFinset x ∪ G.neighborFinset y = Finset.univ \ {x, y} := by
  obtain ⟨hxy, hnadj, _⟩ := edist_eq_two_iff_exists_common_neighbor.mp hd
  have hsum : Fintype.card V ≤ G.degree x + G.degree y := le_muTwo_iff.mp hmu hd
  have hsub := neighborFinset_union_subset_sdiff_pair (G := G) hnadj
  have hinc := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  simp only [card_neighborFinset_eq_degree, hcard] at hinc
  have hsdiff : (Finset.univ \ ({x, y} : Finset V)).card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hxy]
  refine Finset.eq_of_subset_of_card_le hsub ?_
  omega

/-- Membership consequence of the equality case: any vertex `z` distinct from `x` and `y` is
adjacent to at least one of `x` or `y`. -/
theorem adj_or_adj_of_commonNeighbors_card_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hd : G.edist x y = 2)
    (hcard : (G.neighborFinset x ∩ G.neighborFinset y).card = 2)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    G.Adj x z ∨ G.Adj y z := by
  have hunion := neighborFinset_union_eq_of_commonNeighbors_card_eq_two hmu hd hcard
  have hz : z ∈ G.neighborFinset x ∪ G.neighborFinset y := by
    rw [hunion]
    simp [hzx, hzy]
  simpa [Finset.mem_union, mem_neighborFinset] using hz

/-- If the common neighborhood of a distance-two pair `(x, y)` is contained in a set `S` of size at
most `2` (under `muTwo G ≥ |V|`), then `N(x) ∩ N(y) = S`, `|N(x) ∩ N(y)| = 2`, and `|S| = 2`. -/
theorem commonNeighbors_eq_of_subset_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hd : G.edist x y = 2)
    {S : Finset V} (hsub : G.neighborFinset x ∩ G.neighborFinset y ⊆ S) (hS : S.card ≤ 2) :
    G.neighborFinset x ∩ G.neighborFinset y = S ∧
      (G.neighborFinset x ∩ G.neighborFinset y).card = 2 ∧ S.card = 2 := by
  have hge := exists_commonNeighbors_card_ge_two hmu hd
  have hle : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ S.card := Finset.card_le_card hsub
  have heq : G.neighborFinset x ∩ G.neighborFinset y = S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨heq, by omega, by omega⟩

/-- When `U` has size `2` and `x ∈ C₁`, `y ∈ C₂` lie in distinct components of `G - U` at
distance `2`, their common neighborhood equals `U` and `N(x) ∪ N(y) = V \ {x, y}`. -/
theorem commonNeighbors_eq_of_mem_supp_ne_card_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    {U : Finset V} (hU : U.card = 2) {C₁ C₂ : (G.induce (U : Set V)ᶜ).ConnectedComponent}
    (hne : C₁ ≠ C₂) {x y : ↥(U : Set V)ᶜ} (hx : x ∈ C₁.supp) (hy : y ∈ C₂.supp)
    (hd : G.edist x.1 y.1 = 2) :
    (∀ u ∈ U, G.Adj x.1 u ∧ G.Adj y.1 u) ∧
      G.neighborFinset x.1 ∪ G.neighborFinset y.1 = Finset.univ \ {x.1, y.1} := by
  have hsub : G.neighborFinset x.1 ∩ G.neighborFinset y.1 ⊆ U := by
    intro w hw
    simp only [Finset.mem_inter, mem_neighborFinset] at hw
    by_contra hwU
    let w' : ↥(U : Set V)ᶜ := ⟨w, hwU⟩
    have hw₁ : w' ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp hx hw.1
    have hw₂ : w' ∈ C₂.supp := C₂.mem_supp_of_adj_mem_supp hy hw.2
    exact hne (ConnectedComponent.eq_of_common_vertex hw₁ hw₂)
  obtain ⟨hinter, hcard, _⟩ := commonNeighbors_eq_of_subset_of_card_le_two hmu hd hsub hU.le
  refine ⟨fun u hu => ?_, neighborFinset_union_eq_of_commonNeighbors_card_eq_two hmu hd hcard⟩
  have hu' : u ∈ G.neighborFinset x.1 ∩ G.neighborFinset y.1 := by
    rw [hinter]
    exact hu
  simpa [Finset.mem_inter, mem_neighborFinset] using hu'

/-- If `U` has size `2` and `x ∈ C₁`, `y ∈ C₂` lie in distinct components of `G - U` at
distance `2`, then `x` is adjacent to every other vertex in `C₁` and `y` is adjacent to every other
vertex in `C₂`. -/
theorem adj_of_mem_supp_of_edist_eq_two_two_components {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    {U : Finset V} (hU : U.card = 2) {C₁ C₂ : (G.induce (U : Set V)ᶜ).ConnectedComponent}
    (hne : C₁ ≠ C₂) {x y : ↥(U : Set V)ᶜ} (hx : x ∈ C₁.supp) (hy : y ∈ C₂.supp)
    (hd : G.edist x.1 y.1 = 2) :
    (∀ z ∈ C₁.supp, z ≠ x → G.Adj x.1 z.1) ∧
      (∀ z ∈ C₂.supp, z ≠ y → G.Adj y.1 z.1) := by
  classical
  have hsub : G.neighborFinset x.1 ∩ G.neighborFinset y.1 ⊆ U := by
    intro w hw
    simp only [Finset.mem_inter, mem_neighborFinset] at hw
    by_contra hwU
    let w' : ↥(U : Set V)ᶜ := ⟨w, hwU⟩
    have hadj₁ : (G.induce (U : Set V)ᶜ).Adj x w' := hw.1
    have hadj₂ : (G.induce (U : Set V)ᶜ).Adj y w' := hw.2
    exact hne (ConnectedComponent.eq_of_common_vertex
      (C₁.mem_supp_of_adj_mem_supp hx hadj₁) (C₂.mem_supp_of_adj_mem_supp hy hadj₂))
  obtain ⟨_, hcard, _⟩ := commonNeighbors_eq_of_subset_of_card_le_two hmu hd hsub hU.le
  refine ⟨fun z hz hzx => ?_, fun z hz hzy => ?_⟩
  · have hzx' : z.1 ≠ x.1 := fun h => hzx (Subtype.ext h)
    have hzy' : z.1 ≠ y.1 := fun h =>
      hne (ConnectedComponent.eq_of_common_vertex hz ((Subtype.ext h : z = y) ▸ hy))
    rcases adj_or_adj_of_commonNeighbors_card_eq_two hmu hd hcard hzx' hzy' with hxz | hyz
    · exact hxz
    · have hz₂ : z ∈ C₂.supp := C₂.mem_supp_of_adj_mem_supp hy hyz
      exact (hne (ConnectedComponent.eq_of_common_vertex hz hz₂)).elim
  · have hzx' : z.1 ≠ x.1 := fun h =>
      hne (ConnectedComponent.eq_of_common_vertex ((Subtype.ext h : z = x) ▸ hx) hz)
    have hzy' : z.1 ≠ y.1 := fun h => hzy (Subtype.ext h)
    rcases adj_or_adj_of_commonNeighbors_card_eq_two hmu hd hcard hzx' hzy' with hxz | hyz
    · have hz₁ : z ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp hx hxz
      exact (hne (ConnectedComponent.eq_of_common_vertex hz₁ hz)).elim
    · exact hyz

/-! ### Two-connectivity and two-vertex cuts -/

/-- A connected graph of order at least `3` with `muTwo G ≥ |V|` is `2`-vertex-connected. -/
theorem isVertexConnected_two_of_muTwo_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) :
    G.IsVertexConnected 2 := by
  classical
  refine isVertexConnected_two_iff.mpr ⟨?_, hconn, fun u hcut => ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hn
  · have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have h1conn : G.IsVertexConnected ({u} : Finset V).card := by
      simpa using isVertexConnected_one.mpr ⟨hconn, hnontriv⟩
    have hnot_pre : ¬ (G.induce (({u} : Finset V) : Set V)ᶜ).Preconnected := by
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
      obtain ⟨a, b, hau, hbu, -, hall⟩ := hcut
      intro hpre
      have ha : a ∈ (({u} : Finset V) : Set V)ᶜ := by simpa using hau
      have hb : b ∈ (({u} : Finset V) : Set V)ᶜ := by simpa using hbu
      obtain ⟨p⟩ := hpre ⟨a, ha⟩ ⟨b, hb⟩
      have huq : u ∈ (p.map (Embedding.induce (({u} : Finset V) : Set V)ᶜ).toHom).support :=
        hall (p.map (Embedding.induce (({u} : Finset V) : Set V)ᶜ).toHom)
      rw [Walk.support_map, List.mem_map] at huq
      obtain ⟨w, -, hwu⟩ := huq
      exact w.2 (by simpa using hwu)
    obtain ⟨C₁, C₂, hne⟩ := exists_distinct_components_of_not_preconnected
      (by simpa using (by omega : 1 < Fintype.card V)) hnot_pre
    obtain ⟨x, hx, y, hy, _, _, hd⟩ :=
      exists_edist_eq_two_mem_supp_of_isVertexConnected h1conn hne (Finset.mem_singleton_self u)
    have hsum := le_muTwo_iff.mp hmu hd
    have hdeg := degree_add_degree_add_two_le_ncard_add_ncard hx hy
    have hU1 : ({u} : Finset V).card = 1 := Finset.card_singleton u
    have hdisj : Disjoint C₁.supp C₂.supp :=
      (G.induce (({u} : Finset V) : Set V)ᶜ).pairwise_disjoint_supp_connectedComponent hne
    have hcard_union : (C₁.supp ∪ C₂.supp).ncard ≤ Fintype.card V - 1 := by
      calc (C₁.supp ∪ C₂.supp).ncard
          ≤ Nat.card ↥(({u} : Finset V) : Set V)ᶜ := Set.ncard_le_card _
        _ = Fintype.card V - 1 := by rw [card_induce_compl_eq_sub, hU1]
    rw [Set.ncard_union_eq hdisj C₁.supp.toFinite C₂.supp.toFinite] at hcard_union
    omega

/-- Deleting any `2`-vertex cut from a connected graph of order at least `3` with `muTwo G ≥ |V|`
leaves exactly `2` connected components. -/
theorem card_connectedComponent_induce_compl_eq_two_of_cut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {U : Finset V} (hU : U.card = 2)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    Nat.card (G.induce (U : Set V)ᶜ).ConnectedComponent = 2 := by
  classical
  let := Fintype.ofFinite (G.induce (U : Set V)ᶜ).ConnectedComponent
  have h2conn : G.IsVertexConnected U.card := by
    rw [hU]
    exact isVertexConnected_two_of_muTwo_ge hconn hn hmu
  obtain ⟨C₁, C₂, hne⟩ := exists_distinct_components_of_not_preconnected (by omega) hcut
  have hle : 2 ≤ Nat.card (G.induce (U : Set V)ᶜ).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    have hpair : ({C₁, C₂} : Finset _).card ≤ Fintype.card _ := Finset.card_le_univ _
    rwa [Finset.card_pair hne] at hpair
  by_contra hne2
  have hge3 : 3 ≤ Fintype.card (G.induce (U : Set V)ᶜ).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card] at hle hne2
    omega
  have hdiff_nonempty :
      ((Finset.univ : Finset (G.induce (U : Set V)ᶜ).ConnectedComponent) \ {C₁, C₂}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hne]
    omega
  obtain ⟨C₃, hC₃⟩ := hdiff_nonempty
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hC₃
  obtain ⟨hC₃₁, hC₃₂⟩ := hC₃
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨x, hx, y, hy, _, _, hd⟩ :=
    exists_edist_eq_two_mem_supp_of_isVertexConnected h2conn hne hu
  have hsum := le_muTwo_iff.mp hmu hd
  have hdeg := degree_add_degree_add_two_le_ncard_add_ncard hx hy
  have hC₃_pos : 1 ≤ C₃.supp.ncard := (Set.ncard_pos C₃.supp.toFinite).mpr C₃.nonempty_supp
  have hsum_comp := sum_connectedComponent_ncard_compl G U
  have hsub : ({C₁, C₂, C₃} : Finset (G.induce (U : Set V)ᶜ).ConnectedComponent) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum_three : C₁.supp.ncard + C₂.supp.ncard + C₃.supp.ncard ≤
      ∑ C : (G.induce (U : Set V)ᶜ).ConnectedComponent, C.supp.ncard := by
    calc C₁.supp.ncard + C₂.supp.ncard + C₃.supp.ncard
        = ∑ C ∈ ({C₁, C₂, C₃} : Finset _), C.supp.ncard := by
            rw [Finset.sum_insert (by simp [hne, Ne.symm hC₃₁]),
              Finset.sum_insert (by simp [Ne.symm hC₃₂]), Finset.sum_singleton, add_assoc]
      _ ≤ ∑ C : (G.induce (U : Set V)ᶜ).ConnectedComponent, C.supp.ncard :=
            Finset.sum_le_sum_of_subset hsub
  omega

/-- If `G.vertexConnectivity = 2` on a finite graph with at least `4` vertices and `muTwo G ≥ |V|`,
then `G` admits a `2`-vertex cut `U`. -/
theorem exists_cut_finset_card_two_of_vertexConnectivity_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (hkap : G.vertexConnectivity = 2) :
    ∃ U : Finset V, U.card = 2 ∧ ¬ (G.induce (U : Set V)ᶜ).Preconnected := by
  classical
  have : Nonempty V := hconn.nonempty
  have hnot3 : ¬ G.IsVertexConnected (3 : ℕ) := by
    rw [isVertexConnected_iff_le_vertexConnectivity, hkap]
    norm_cast
  rw [isVertexConnected_iff, not_and_or] at hnot3
  have hcard4 : ((3 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
    omega
  have hcut_set : ∃ s : Set V, s.encard < ((3 : ℕ) : ℕ∞) ∧ ¬ (G.induce sᶜ).Preconnected := by
    rcases hnot3 with hbad | hbad
    · exact (hbad hcard4).elim
    · push Not at hbad
      exact hbad
  obtain ⟨s, hs_lt, hcut⟩ := hcut_set
  let U : Finset V := s.toFinset
  have hU_eq : (U : Set V) = s := Set.coe_toFinset s
  have hU_lt : U.card < 3 := by
    have : (U.card : ℕ∞) < (3 : ℕ) := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, hU_eq]
    exact_mod_cast this
  have h2conn : G.IsVertexConnected 2 := isVertexConnected_two_of_muTwo_ge hconn (by omega) hmu
  have hnot_lt2 : ¬ U.card < 2 := by
    intro hlt
    have hpre := (isVertexConnected_iff.mp h2conn).2 (s := (U : Set V)) (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt)
    rw [hU_eq] at hpre
    exact hcut hpre
  refine ⟨U, by omega, ?_⟩
  rwa [hU_eq]

/-! ### Two-CIST-partitions at vertex connectivity two -/

private lemma hasCISTPartition_two_of_two_components {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (h2conn : G.IsVertexConnected 2)
    {u v : V} (huv : u ≠ v) (hcut : ¬ (G.induce (({u, v} : Finset V) : Set V)ᶜ).Preconnected)
    {C₁ C₂ : (G.induce (({u, v} : Finset V) : Set V)ᶜ).ConnectedComponent} (hne : C₁ ≠ C₂)
    (hcov : ∀ C : (G.induce (({u, v} : Finset V) : Set V)ᶜ).ConnectedComponent,
      C = C₁ ∨ C = C₂)
    (hle : C₁.supp.ncard ≤ C₂.supp.ncard) :
    HasCISTPartition G 2 := by
  classical
  let U : Finset V := {u, v}
  let := Fintype.ofFinite (G.induce (({u, v} : Finset V) : Set V)ᶜ).ConnectedComponent
  have hU : U.card = 2 := Finset.card_pair huv
  have huU : u ∈ U := Finset.mem_insert_self u {v}
  have hvU : v ∈ U := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have h2U : G.IsVertexConnected U.card := by simpa [hU] using h2conn
  have hsum_comp : C₁.supp.ncard + C₂.supp.ncard = Fintype.card V - 2 := by
    have hsum := sum_connectedComponent_ncard_compl G ({u, v} : Finset V)
    rw [Finset.card_pair huv] at hsum
    have huniv :
        (Finset.univ :
          Finset (G.induce (({u, v} : Finset V) : Set V)ᶜ).ConnectedComponent) = {C₁, C₂} := by
      ext C
      simp [hcov C]
    rw [huniv, Finset.sum_pair hne] at hsum
    exact hsum
  obtain ⟨x₁, hx₁, y₁, hy₁, hux₁, huy₁, hd₁₁⟩ :=
    exists_edist_eq_two_mem_supp_of_isVertexConnected h2U hne huU
  obtain ⟨hx₁y₁_adjU, _⟩ := commonNeighbors_eq_of_mem_supp_ne_card_two hmu hU hne hx₁ hy₁ hd₁₁
  have hx₁u : G.Adj x₁.1 u := (hx₁y₁_adjU u huU).1
  have hx₁v : G.Adj x₁.1 v := (hx₁y₁_adjU v hvU).1
  have hy₁u : G.Adj y₁.1 u := (hx₁y₁_adjU u huU).2
  have hy₁v : G.Adj y₁.1 v := (hx₁y₁_adjU v hvU).2
  obtain ⟨hx₁_adjC, hy₁_adjC⟩ :=
    adj_of_mem_supp_of_edist_eq_two_two_components hmu hU hne hx₁ hy₁ hd₁₁
  let C₁Set : Set V := Subtype.val '' C₁.supp
  let C₂Set : Set V := Subtype.val '' C₂.supp
  have hnotU₁ : ∀ {z : V}, z ∈ C₁Set → z ∉ (U : Set V) := by
    rintro z ⟨z', _, rfl⟩
    exact z'.2
  have hnotU₂ : ∀ {z : V}, z ∈ C₂Set → z ∉ (U : Set V) := by
    rintro z ⟨z', _, rfl⟩
    exact z'.2
  have hdisjC : Disjoint C₁Set C₂Set := by
    rw [Set.disjoint_left]
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have : a = b := Subtype.ext hab.symm
    exact hne (ConnectedComponent.eq_of_common_vertex ha (this ▸ hb))
  have hmem_or : ∀ {z : V}, z ∉ (U : Set V) → z ∈ C₁Set ∨ z ∈ C₂Set := by
    intro z hz
    let z' : ↥(U : Set V)ᶜ := ⟨z, hz⟩
    rcases hcov ((G.induce (U : Set V)ᶜ).connectedComponentMk z') with hC | hC
    · exact Or.inl ⟨z', by simpa [ConnectedComponent.mem_supp_iff] using hC, rfl⟩
    · exact Or.inr ⟨z', by simpa [ConnectedComponent.mem_supp_iff] using hC, rfl⟩
  have hux₁_ne : u ≠ x₁.1 := hx₁u.ne.symm
  have huy₁_ne : u ≠ y₁.1 := hy₁u.ne.symm
  have hvx₁_ne : v ≠ x₁.1 := hx₁v.ne.symm
  have hvy₁_ne : v ≠ y₁.1 := hy₁v.ne.symm
  have hx₁y₁_ne : x₁.1 ≠ y₁.1 := fun h =>
    Set.disjoint_left.mp hdisjC ⟨x₁, hx₁, rfl⟩ (h ▸ ⟨y₁, hy₁, rfl⟩)
  by_cases hC₁_ge : 2 ≤ C₁.supp.ncard
  · have hC₂_ge : 2 ≤ C₂.supp.ncard := hC₁_ge.trans hle
    obtain ⟨x₂, hx₂, hx₂_ne, w₁, hw₁U, hx₂w₁⟩ :=
      exists_mem_supp_ne_and_adj_mem_of_isVertexConnected_two h2conn hcut hx₁ hC₁_ge
    have hd₂₁ : G.edist x₂.1 y₁.1 = 2 :=
      edist_eq_two_of_mem_supp_ne_of_adj hne hx₂ hy₁ hx₂w₁.symm (hx₁y₁_adjU w₁ hw₁U).2.symm
    obtain ⟨hx₂y₁_adjU, _⟩ :=
      commonNeighbors_eq_of_mem_supp_ne_card_two hmu hU hne hx₂ hy₁ hd₂₁
    have hx₂u : G.Adj x₂.1 u := (hx₂y₁_adjU u huU).1
    have hx₂v : G.Adj x₂.1 v := (hx₂y₁_adjU v hvU).1
    obtain ⟨hx₂_adjC, _⟩ :=
      adj_of_mem_supp_of_edist_eq_two_two_components hmu hU hne hx₂ hy₁ hd₂₁
    obtain ⟨y₂, hy₂, hy₂_ne, w₂, hw₂U, hy₂w₂⟩ :=
      exists_mem_supp_ne_and_adj_mem_of_isVertexConnected_two h2conn hcut hy₁ hC₂_ge
    have hd₁₂ : G.edist x₁.1 y₂.1 = 2 :=
      edist_eq_two_of_mem_supp_ne_of_adj hne hx₁ hy₂ (hx₁y₁_adjU w₂ hw₂U).1.symm hy₂w₂.symm
    obtain ⟨hx₁y₂_adjU, _⟩ :=
      commonNeighbors_eq_of_mem_supp_ne_card_two hmu hU hne hx₁ hy₂ hd₁₂
    have hy₂u : G.Adj y₂.1 u := (hx₁y₂_adjU u huU).2
    have hy₂v : G.Adj y₂.1 v := (hx₁y₂_adjU v hvU).2
    obtain ⟨_, hy₂_adjC⟩ :=
      adj_of_mem_supp_of_edist_eq_two_two_components hmu hU hne hx₁ hy₂ hd₁₂
    let V₁ : Set V := {u, y₁.1} ∪ (C₁Set \ {x₁.1})
    let V₂ : Set V := {v, x₁.1} ∪ (C₂Set \ {y₁.1})
    have hx₂V₁ : x₂.1 ∈ V₁ := Or.inr ⟨⟨x₂, hx₂, rfl⟩, fun h => hx₂_ne (Subtype.ext h)⟩
    have huV₁ : u ∈ V₁ := Or.inl (Or.inl rfl)
    have hy₁V₁ : y₁.1 ∈ V₁ := Or.inl (Or.inr rfl)
    have hvV₂ : v ∈ V₂ := Or.inl (Or.inl rfl)
    have hx₁V₂ : x₁.1 ∈ V₂ := Or.inl (Or.inr rfl)
    have hy₂V₂ : y₂.1 ∈ V₂ := Or.inr ⟨⟨y₂, hy₂, rfl⟩, fun h => hy₂_ne (Subtype.ext h)⟩
    have hdisj : Disjoint V₁ V₂ := by
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      simp only [V₁, V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ hz₂
      rcases hz₁ with (hzu | hzy) | ⟨hz₁, hzx₁⟩ <;>
        rcases hz₂ with (hzv | hzx) | ⟨hz₂, hzy₁⟩
      · exact huv (hzu.symm.trans hzv)
      · exact hux₁_ne (hzu.symm.trans hzx)
      · exact hnotU₂ hz₂ (hzu ▸ huU)
      · exact hvy₁_ne (hzv.symm.trans hzy)
      · exact hx₁y₁_ne (hzx.symm.trans hzy)
      · exact hzy₁ hzy
      · exact hnotU₁ hz₁ (hzv ▸ hvU)
      · exact hzx₁ hzx
      · exact Set.disjoint_left.mp hdisjC hz₁ hz₂
    have huniv : V₁ ∪ V₂ = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hzu : z = u
      · exact Or.inl (hzu ▸ huV₁)
      by_cases hzv : z = v
      · exact Or.inr (hzv ▸ hvV₂)
      have hzU : z ∉ (U : Set V) := by simp [U, hzu, hzv]
      rcases hmem_or hzU with hz₁ | hz₂
      · by_cases hzx₁ : z = x₁.1
        · exact Or.inr (hzx₁ ▸ hx₁V₂)
        · exact Or.inl (Or.inr ⟨hz₁, hzx₁⟩)
      · by_cases hzy₁ : z = y₁.1
        · exact Or.inl (hzy₁ ▸ hy₁V₁)
        · exact Or.inr (Or.inr ⟨hz₂, hzy₁⟩)
    have hconn₁ : (G.induce V₁).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, huV₁⟩, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with (hzu | hzy) | ⟨⟨z', hz', rfl⟩, hzx₁⟩
      · subst z; exact Reachable.rfl
      · subst z; exact Adj.reachable (by simpa using huy₁)
      · have hex₂ : (G.induce V₁).Adj ⟨u, huV₁⟩ ⟨x₂.1, hx₂V₁⟩ := by simpa using hx₂u.symm
        by_cases hzx₂ : z' = x₂
        · subst hzx₂; exact hex₂.reachable
        · have ez : (G.induce V₁).Adj ⟨x₂.1, hx₂V₁⟩ ⟨z'.1, Or.inr ⟨⟨z', hz', rfl⟩, hzx₁⟩⟩ := by
            simpa using hx₂_adjC z' hz' hzx₂
          exact hex₂.reachable.trans ez.reachable
    have hconn₂ : (G.induce V₂).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v, hvV₂⟩, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with (hzv | hzx) | ⟨⟨z', hz', rfl⟩, hzy₁⟩
      · subst z; exact Reachable.rfl
      · subst z; exact Adj.reachable (by simpa using hx₁v.symm)
      · have hey₂ : (G.induce V₂).Adj ⟨v, hvV₂⟩ ⟨y₂.1, hy₂V₂⟩ := by simpa using hy₂v.symm
        by_cases hzy₂ : z' = y₂
        · subst hzy₂; exact hey₂.reachable
        · have ez : (G.induce V₂).Adj ⟨y₂.1, hy₂V₂⟩ ⟨z'.1, Or.inr ⟨⟨z', hz', rfl⟩, hzy₁⟩⟩ := by
            simpa using hy₂_adjC z' hz' hzy₂
          exact hey₂.reachable.trans ez.reachable
    let B := bipartiteCutGraph G V₁ V₂
    let uB : ↥(V₁ ∪ V₂) := ⟨u, Set.mem_union_left V₂ huV₁⟩
    let x₁B : ↥(V₁ ∪ V₂) := ⟨x₁.1, Set.mem_union_right V₁ hx₁V₂⟩
    let x₂B : ↥(V₁ ∪ V₂) := ⟨x₂.1, Set.mem_union_left V₂ hx₂V₁⟩
    let vB : ↥(V₁ ∪ V₂) := ⟨v, Set.mem_union_right V₁ hvV₂⟩
    let y₁B : ↥(V₁ ∪ V₂) := ⟨y₁.1, Set.mem_union_left V₂ hy₁V₁⟩
    have r_x₁ : B.Reachable uB x₁B :=
      (bipartiteCutGraph_adj uB x₁B).mpr ⟨hux₁, .inl ⟨huV₁, hx₁V₂⟩⟩ |>.reachable
    have r_x₂ : B.Reachable uB x₂B :=
      r_x₁.trans ((bipartiteCutGraph_adj x₁B x₂B).mpr
        ⟨hx₁_adjC x₂ hx₂ hx₂_ne, .inr ⟨hx₁V₂, hx₂V₁⟩⟩ |>.reachable)
    have r_v : B.Reachable uB vB :=
      r_x₂.trans ((bipartiteCutGraph_adj x₂B vB).mpr ⟨hx₂v, .inl ⟨hx₂V₁, hvV₂⟩⟩ |>.reachable)
    have r_y₁ : B.Reachable uB y₁B :=
      r_v.trans ((bipartiteCutGraph_adj vB y₁B).mpr ⟨hy₁v.symm, .inr ⟨hvV₂, hy₁V₁⟩⟩ |>.reachable)
    have hconnB : B.Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨uB, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₁, V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with ((hzu | hzy) | ⟨⟨z', hz', rfl⟩, hzx₁⟩) |
          ((hzv | hzx) | ⟨⟨z', hz', rfl⟩, hzy₁⟩)
      · subst z; exact Reachable.rfl
      · subst z; exact r_y₁
      · have hne_x₁ : z' ≠ x₁ := fun h => hzx₁ (congrArg Subtype.val h)
        have ez : B.Adj x₁B ⟨z'.1, Set.mem_union_left V₂ (Or.inr ⟨⟨z', hz', rfl⟩, hzx₁⟩)⟩ :=
          (bipartiteCutGraph_adj _ _).mpr
            ⟨hx₁_adjC z' hz' hne_x₁, .inr ⟨hx₁V₂, Or.inr ⟨⟨z', hz', rfl⟩, hzx₁⟩⟩⟩
        exact r_x₁.trans ez.reachable
      · subst z; exact r_v
      · subst z; exact r_x₁
      · have hne_y₁ : z' ≠ y₁ := fun h => hzy₁ (congrArg Subtype.val h)
        have ez : B.Adj y₁B ⟨z'.1, Set.mem_union_right V₁ (Or.inr ⟨⟨z', hz', rfl⟩, hzy₁⟩)⟩ :=
          (bipartiteCutGraph_adj _ _).mpr
            ⟨hy₁_adjC z' hz' hne_y₁, .inl ⟨hy₁V₁, Or.inr ⟨⟨z', hz', rfl⟩, hzy₁⟩⟩⟩
        exact r_y₁.trans ez.reachable
    have hx₂y₁_ne : x₂.1 ≠ y₁.1 := fun h =>
      Set.disjoint_left.mp hdisjC ⟨x₂, hx₂, rfl⟩ (h ▸ ⟨y₁, hy₁, rfl⟩)
    have hux₂_ne : u ≠ x₂.1 := hx₂u.ne.symm
    have hx₁y₂_ne : x₁.1 ≠ y₂.1 := fun h =>
      Set.disjoint_left.mp hdisjC ⟨x₁, hx₁, rfl⟩ (h ▸ ⟨y₂, hy₂, rfl⟩)
    have hvy₂_ne : v ≠ y₂.1 := hy₂v.ne.symm
    obtain ⟨c, hc⟩ := exists_sixCycle_bipartiteCutGraph hdisj huV₁ hx₂V₁ hy₁V₁
      hux₂_ne huy₁_ne hx₂y₁_ne hx₁V₂ hvV₂ hy₂V₂ hvx₁_ne.symm hx₁y₂_ne hvy₂_ne
      hux₁ (hx₁_adjC x₂ hx₂ hx₂_ne) hx₂v hy₁v.symm (hy₁_adjC y₂ hy₂ hy₂_ne) hy₂u
    exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
      ⟨uB, c, hc⟩
  · have hC₁_pos : 1 ≤ C₁.supp.ncard := (Set.ncard_pos C₁.supp.toFinite).mpr C₁.nonempty_supp
    have hC₁_eq : C₁.supp.ncard = 1 := by omega
    have hC₁_sing : ∀ z ∈ C₁.supp, z = x₁ := by
      intro z hz
      have hdiff := Set.ncard_sdiff_singleton_add_one hx₁ C₁.supp.toFinite
      have hemp : (C₁.supp \ {x₁}).ncard = 0 := by omega
      rw [Set.ncard_eq_zero (C₁.supp \ {x₁}).toFinite, Set.sdiff_eq_empty] at hemp
      exact Set.mem_singleton_iff.mp (hemp hz)
    have hC₂_ge : 2 ≤ C₂.supp.ncard := by omega
    obtain ⟨y₂, hy₂, hy₂_ne, w₂, hw₂U, hy₂w₂⟩ :=
      exists_mem_supp_ne_and_adj_mem_of_isVertexConnected_two h2conn hcut hy₁ hC₂_ge
    have hd₁₂ : G.edist x₁.1 y₂.1 = 2 :=
      edist_eq_two_of_mem_supp_ne_of_adj hne hx₁ hy₂ (hx₁y₁_adjU w₂ hw₂U).1.symm hy₂w₂.symm
    obtain ⟨hx₁y₂_adjU, _⟩ :=
      commonNeighbors_eq_of_mem_supp_ne_card_two hmu hU hne hx₁ hy₂ hd₁₂
    have hy₂u : G.Adj y₂.1 u := (hx₁y₂_adjU u huU).2
    have hy₂v : G.Adj y₂.1 v := (hx₁y₂_adjU v hvU).2
    obtain ⟨_, hy₂_adjC⟩ :=
      adj_of_mem_supp_of_edist_eq_two_two_components hmu hU hne hx₁ hy₂ hd₁₂
    let V₁ : Set V := {u, x₁.1, y₁.1}
    let V₂ : Set V := {v} ∪ (C₂Set \ {y₁.1})
    have huV₁ : u ∈ V₁ := Or.inl rfl
    have hx₁V₁ : x₁.1 ∈ V₁ := Or.inr (Or.inl rfl)
    have hy₁V₁ : y₁.1 ∈ V₁ := Or.inr (Or.inr rfl)
    have hvV₂ : v ∈ V₂ := Or.inl rfl
    have hy₂V₂ : y₂.1 ∈ V₂ := Or.inr ⟨⟨y₂, hy₂, rfl⟩, fun h => hy₂_ne (Subtype.ext h)⟩
    have hdisj : Disjoint V₁ V₂ := by
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      simp only [V₁, V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ hz₂
      rcases hz₁ with hzu | hzx | hzy <;> rcases hz₂ with hzv | ⟨hz₂, hzy₁⟩
      · exact huv (hzu.symm.trans hzv)
      · exact hnotU₂ hz₂ (hzu ▸ huU)
      · exact hvx₁_ne (hzv.symm.trans hzx)
      · exact Set.disjoint_left.mp hdisjC (hzx ▸ ⟨x₁, hx₁, rfl⟩) hz₂
      · exact hvy₁_ne (hzv.symm.trans hzy)
      · exact hzy₁ hzy
    have huniv : V₁ ∪ V₂ = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hzu : z = u
      · exact Or.inl (hzu ▸ huV₁)
      by_cases hzv : z = v
      · exact Or.inr (hzv ▸ hvV₂)
      have hzU : z ∉ (U : Set V) := by simp [U, hzu, hzv]
      rcases hmem_or hzU with ⟨z', hz', rfl⟩ | hz₂
      · have hzx : z' = x₁ := hC₁_sing z' hz'
        exact Or.inl (hzx ▸ hx₁V₁)
      · by_cases hzy₁ : z = y₁.1
        · exact Or.inl (hzy₁ ▸ hy₁V₁)
        · exact Or.inr (Or.inr ⟨hz₂, hzy₁⟩)
    have hconn₁ : (G.induce V₁).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, huV₁⟩, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hzu | hzx | hzy
      · subst z; exact Reachable.rfl
      · subst z; exact Adj.reachable (by simpa using hux₁)
      · subst z; exact Adj.reachable (by simpa using huy₁)
    have hconn₂ : (G.induce V₂).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v, hvV₂⟩, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₂, Set.mem_union, Set.mem_singleton_iff] at hz
      rcases hz with hzv | ⟨⟨z', hz', rfl⟩, hzy₁⟩
      · subst z; exact Reachable.rfl
      · have hey₂ : (G.induce V₂).Adj ⟨v, hvV₂⟩ ⟨y₂.1, hy₂V₂⟩ := by simpa using hy₂v.symm
        by_cases hzy₂ : z' = y₂
        · subst hzy₂; exact hey₂.reachable
        · have ez : (G.induce V₂).Adj ⟨y₂.1, hy₂V₂⟩ ⟨z'.1, Or.inr ⟨⟨z', hz', rfl⟩, hzy₁⟩⟩ := by
            simpa using hy₂_adjC z' hz' hzy₂
          exact hey₂.reachable.trans ez.reachable
    let B := bipartiteCutGraph G V₁ V₂
    let y₁B : ↥(V₁ ∪ V₂) := ⟨y₁.1, Set.mem_union_left V₂ hy₁V₁⟩
    let vB : ↥(V₁ ∪ V₂) := ⟨v, Set.mem_union_right V₁ hvV₂⟩
    let y₂B : ↥(V₁ ∪ V₂) := ⟨y₂.1, Set.mem_union_right V₁ hy₂V₂⟩
    have r_v : B.Reachable y₁B vB :=
      (bipartiteCutGraph_adj y₁B vB).mpr ⟨hy₁v, .inl ⟨hy₁V₁, hvV₂⟩⟩ |>.reachable
    have r_y₂ : B.Reachable y₁B y₂B :=
      (bipartiteCutGraph_adj y₁B y₂B).mpr
        ⟨hy₁_adjC y₂ hy₂ hy₂_ne, .inl ⟨hy₁V₁, hy₂V₂⟩⟩ |>.reachable
    have hconnB : B.Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨y₁B, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₁, V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with (hzu | hzx | hzy) | (hzv | ⟨⟨z', hz', rfl⟩, hzy₁⟩)
      · subst z
        exact r_y₂.trans ((bipartiteCutGraph_adj y₂B ⟨u, Set.mem_union_left V₂ huV₁⟩).mpr
          ⟨hy₂u, .inr ⟨hy₂V₂, huV₁⟩⟩ |>.reachable)
      · subst z
        exact r_v.trans ((bipartiteCutGraph_adj vB ⟨x₁.1, Set.mem_union_left V₂ hx₁V₁⟩).mpr
          ⟨hx₁v.symm, .inr ⟨hvV₂, hx₁V₁⟩⟩ |>.reachable)
      · subst z; exact Reachable.rfl
      · subst z; exact r_v
      · have hne_y₁ : z' ≠ y₁ := fun h => hzy₁ (congrArg Subtype.val h)
        exact ((bipartiteCutGraph_adj y₁B
          ⟨z'.1, Set.mem_union_right V₁ (Or.inr ⟨⟨z', hz', rfl⟩, hzy₁⟩)⟩).mpr
            ⟨hy₁_adjC z' hz' hne_y₁, .inl ⟨hy₁V₁, Or.inr ⟨⟨z', hz', rfl⟩, hzy₁⟩⟩⟩).reachable
    have hvy₂_ne : v ≠ y₂.1 := hy₂v.ne.symm
    by_cases huv_adj : G.Adj u v
    · obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj huV₁ hy₁V₁ huy₁_ne
        hy₂V₂ hvV₂ hvy₂_ne.symm hy₂u.symm (hy₁_adjC y₂ hy₂ hy₂_ne).symm hy₁v huv_adj.symm
      exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
        ⟨⟨u, Set.mem_union_left V₂ huV₁⟩, c, hc⟩
    · have huv_edist : G.edist u v = 2 :=
        edist_eq_two_iff_exists_common_neighbor.mpr ⟨huv, huv_adj, x₁.1, hux₁, hx₁v⟩
      have hdeg_sum : Fintype.card V ≤ G.degree u + G.degree v := le_muTwo_iff.mp hmu huv_edist
      have hex_y₃ : ∃ y₃ ∈ C₂.supp, y₃ ≠ y₁ ∧ y₃ ≠ y₂ ∧ (G.Adj u y₃.1 ∨ G.Adj v y₃.1) := by
        by_contra! hno
        have hsub_u : G.neighborFinset u ⊆ {x₁.1, y₁.1, y₂.1} := by
          intro w hw
          rw [mem_neighborFinset] at hw
          have hwu : w ≠ u := G.ne_of_adj hw |>.symm
          have hwv : w ≠ v := fun h => huv_adj (h ▸ hw)
          have hwU : w ∉ (U : Set V) := by simp [U, hwu, hwv]
          rcases hmem_or hwU with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
          · simp [hC₁_sing w' hw']
          · by_cases hw₁ : w' = y₁
            · simp [hw₁]
            · by_cases hw₂ : w' = y₂
              · simp [hw₂]
              · exact (hno w' hw' hw₁ hw₂).1 hw |>.elim
        have hsub_v : G.neighborFinset v ⊆ {x₁.1, y₁.1, y₂.1} := by
          intro w hw
          rw [mem_neighborFinset] at hw
          have hwu : w ≠ u := fun h => huv_adj (h ▸ hw.symm)
          have hwv : w ≠ v := G.ne_of_adj hw |>.symm
          have hwU : w ∉ (U : Set V) := by simp [U, hwu, hwv]
          rcases hmem_or hwU with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
          · simp [hC₁_sing w' hw']
          · by_cases hw₁ : w' = y₁
            · simp [hw₁]
            · by_cases hw₂ : w' = y₂
              · simp [hw₂]
              · exact (hno w' hw' hw₁ hw₂).2 hw |>.elim
        have hdu : G.degree u ≤ 3 :=
          (Finset.card_le_card hsub_u).trans (Finset.card_le_three)
        have hdv : G.degree v ≤ 3 :=
          (Finset.card_le_card hsub_v).trans (Finset.card_le_three)
        omega
      obtain ⟨y₃, hy₃, hy₃₁, hy₃₂, hy₃_adj⟩ := hex_y₃
      have hd₁₃ : G.edist x₁.1 y₃.1 = 2 := by
        rcases hy₃_adj with huy₃ | hvy₃
        · exact edist_eq_two_of_mem_supp_ne_of_adj hne hx₁ hy₃ hux₁ huy₃
        · exact edist_eq_two_of_mem_supp_ne_of_adj hne hx₁ hy₃ hx₁v.symm hvy₃
      obtain ⟨hx₁y₃_adjU, _⟩ :=
        commonNeighbors_eq_of_mem_supp_ne_card_two hmu hU hne hx₁ hy₃ hd₁₃
      have hy₃u : G.Adj y₃.1 u := (hx₁y₃_adjU u huU).2
      have hy₃V₂ : y₃.1 ∈ V₂ := Or.inr ⟨⟨y₃, hy₃, rfl⟩, fun h => hy₃₁ (Subtype.ext h)⟩
      have hy₂₃_ne : y₂.1 ≠ y₃.1 := fun h => hy₃₂ (Subtype.ext h.symm)
      obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj huV₁ hy₁V₁ huy₁_ne
        hy₂V₂ hy₃V₂ hy₂₃_ne hy₂u.symm (hy₁_adjC y₂ hy₂ hy₂_ne).symm (hy₁_adjC y₃ hy₃ hy₃₁) hy₃u
      exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
        ⟨⟨u, Set.mem_union_left V₂ huV₁⟩, c, hc⟩

/-- Every connected graph of order at least `7` with `muTwo G ≥ |V|` and `G.vertexConnectivity = 2`
admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_vertexConnectivity_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (hkap : G.vertexConnectivity = 2) :
    HasCISTPartition G 2 := by
  classical
  have hn3 : 3 ≤ Fintype.card V := by omega
  have h2conn : G.IsVertexConnected 2 := isVertexConnected_two_of_muTwo_ge hconn hn3 hmu
  obtain ⟨U, hU, hcut⟩ :=
    exists_cut_finset_card_two_of_vertexConnectivity_eq_two hconn (by omega) hmu hkap
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hU
  let := Fintype.ofFinite (G.induce (({u, v} : Finset V) : Set V)ᶜ).ConnectedComponent
  have hcard_comp := card_connectedComponent_induce_compl_eq_two_of_cut hconn hn3 hmu hU hcut
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hcard_comp
  obtain ⟨C₁, C₂, hne, huniv⟩ := Finset.card_eq_two.mp hcard_comp
  have hcov : ∀ C : (G.induce (({u, v} : Finset V) : Set V)ᶜ).ConnectedComponent,
      C = C₁ ∨ C = C₂ := by
    intro C
    have : C ∈ ({C₁, C₂} : Finset _) := by rw [← huniv]; exact Finset.mem_univ C
    simpa using this
  rcases le_total C₁.supp.ncard C₂.supp.ncard with hle | hle
  · exact hasCISTPartition_two_of_two_components hn hmu h2conn huv hcut hne hcov hle
  · exact hasCISTPartition_two_of_two_components hn hmu h2conn huv hcut hne.symm
      (fun C => (hcov C).symm) hle

end Papers.arxiv_2502_11522
