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

public import Papers.arxiv_2502_11522.Preliminary

/-!
# Extremal Distance-Two Pairs, Neighborhood Partitions, and Three-Cut Structure

This module establishes the extremal setup for non-complete $3$-connected graphs under Fan's
distance-two degree-sum condition $\mu_2(G) \ge |V(G)|$ in Lean with standard axioms. Given an
extremal distance-two pair $(x, y)$ minimizing $|N(x) \cap N(y)|$ and, subject to that minimum,
maximizing $d(x) + d(y)$ with $d(x) \le d(y)$, we partition $V(G) \setminus \{x, y\}$ into
$M = N(x) \cap N(y)$, $X = N(x) \setminus M$, $Y = N(y) \setminus M$, and
$D = V(G) \setminus (\{x, y\} \cup M \cup X \cup Y)$, prove the associated cardinality and
adjacency bounds, show that every vertex of $D$ has a neighbor in $M \cup Y$, and prove that
deleting any $3$-vertex cut in a $3$-connected graph of order $n \ge 7$ with $\mu_2(G) \ge n$
leaves exactly two connected components.

## Main declarations

* `Papers.arxiv_2502_11522.IsExtremalDistTwoPair`,
  `Papers.arxiv_2502_11522.exists_isExtremalDistTwoPair`:
  extremal distance-two vertex pairs $(x, y)$ satisfying $d(x, y) = 2$, $d(x) \le d(y)$,
  $|N(x) \cap N(y)|$ minimal among all distance-two pairs, and $d(x) + d(y)$ maximal among all
  distance-two pairs achieving that minimum common-neighborhood size, together with existence in
  every finite connected non-complete graph.
* `Papers.arxiv_2502_11522.partM`, `Papers.arxiv_2502_11522.partX`,
  `Papers.arxiv_2502_11522.partY`, `Papers.arxiv_2502_11522.partD`:
  the four-part partition $(M, X, Y, D)$ of $V(G) \setminus \{x, y\}$, pairwise disjointness,
  exhaustiveness, degree decompositions $d(x) = |X| + |M|$ and $d(y) = |Y| + |M|$, and the
  inequalities $|X| \le |Y|$, $2 \le |M|$, and $|D| + 2 \le |M|$.
* `Papers.arxiv_2502_11522.exists_adj_partM_union_partY_of_mem_partD`,
  `Papers.arxiv_2502_11522.forall_mem_partD_exists_adj_partM_union_partY`:
  every vertex of $D$ is adjacent to at least one vertex in $M \cup Y$ (and hence lies at distance
  two from $y$).
* `Papers.arxiv_2502_11522.card_connectedComponent_induce_compl_eq_two_of_card_three_cut`,
  `Papers.arxiv_2502_11522.exists_eq_or_eq_connectedComponent_of_card_three_cut`:
  in a $3$-vertex-connected graph of order $n \ge 7$ with $\mu_2(G) \ge n$, deleting any $3$-vertex
  cut produces exactly two connected components.

## Source correspondence

* Section 3 (opening setup, conditions (C1)–(C2), partition $(M, X, Y, D)$, and Claims 3.1 and 3.2)
  of Jie Ma and Junqing Cai, *Fan's condition for completely independent spanning trees*,
  `arXiv:2502.11522v1`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Connectivity threshold and degree helpers -/

/-- Every vertex in a finite `k`-vertex-connected graph has degree at least `k`. -/
theorem le_degree_of_isVertexConnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.IsVertexConnected k) (v : V) :
    k ≤ G.degree v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · have hcard : 1 < Fintype.card V := by
      have hnat := hconn.add_one_le_natCard
      rw [Nat.card_eq_fintype_card] at hnat
      omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
    have hdeg : (k : ℕ∞) ≤ (G.degree v : ℕ∞) := hconn.isEdgeConnected.le_degree
    exact_mod_cast hdeg

/-- A connected graph of order at least `3` with `muTwo G ≥ |V|` either has vertex connectivity
equal to `2` or is `3`-vertex-connected. -/
theorem vertexConnectivity_eq_two_or_isVertexConnected_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 3 ≤ Fintype.card V) (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) :
    G.vertexConnectivity = 2 ∨ G.IsVertexConnected 3 := by
  have : Nonempty V := hconn.nonempty
  have h2conn : G.IsVertexConnected 2 := isVertexConnected_two_of_muTwo_ge hconn hn hmu
  have h2le : ((2 : ℕ) : ℕ∞) ≤ G.vertexConnectivity :=
    (isVertexConnected_iff_le_vertexConnectivity 2).mp h2conn
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
  rw [← hk] at h2le
  have hk2 : 2 ≤ k := Nat.cast_le.mp h2le
  rcases eq_or_lt_of_le hk2 with rfl | hlt
  · exact Or.inl hk.symm
  · refine Or.inr ((isVertexConnected_iff_le_vertexConnectivity 3).mpr ?_)
    rw [← hk]
    exact_mod_cast hlt

/-! ### Extremal distance-two pairs `(C1)–(C2)` -/

/-- An ordered pair `(x, y)` of vertices in a finite simple graph `G` is an extremal distance-two
pair if `G.edist x y = 2`, `G.degree x ≤ G.degree y`, `(x, y)` minimizes `|N(u) ∩ N(v)|` over all
distance-two pairs `(u, v)`, and `(x, y)` maximizes `G.degree u + G.degree v` over all distance-two
pairs `(u, v)` achieving that minimum common-neighborhood cardinality. -/
def IsExtremalDistTwoPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Prop :=
  G.edist x y = 2 ∧
    G.degree x ≤ G.degree y ∧
    (∀ ⦃u v : V⦄, G.edist u v = 2 →
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤
        (G.neighborFinset u ∩ G.neighborFinset v).card) ∧
    (∀ ⦃u v : V⦄, G.edist u v = 2 →
      (G.neighborFinset u ∩ G.neighborFinset v).card =
        (G.neighborFinset x ∩ G.neighborFinset y).card →
      G.degree u + G.degree v ≤ G.degree x + G.degree y)

theorem isExtremalDistTwoPair_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} :
    IsExtremalDistTwoPair G x y ↔
      G.edist x y = 2 ∧
        G.degree x ≤ G.degree y ∧
        (∀ ⦃u v : V⦄, G.edist u v = 2 →
          (G.neighborFinset x ∩ G.neighborFinset y).card ≤
            (G.neighborFinset u ∩ G.neighborFinset v).card) ∧
        (∀ ⦃u v : V⦄, G.edist u v = 2 →
          (G.neighborFinset u ∩ G.neighborFinset v).card =
            (G.neighborFinset x ∩ G.neighborFinset y).card →
          G.degree u + G.degree v ≤ G.degree x + G.degree y) :=
  Iff.rfl

theorem IsExtremalDistTwoPair.edist_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) : G.edist x y = 2 :=
  h.1

theorem IsExtremalDistTwoPair.ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) : x ≠ y :=
  (edist_eq_two_iff_exists_common_neighbor.mp h.1).1

theorem IsExtremalDistTwoPair.not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) : ¬ G.Adj x y :=
  (edist_eq_two_iff_exists_common_neighbor.mp h.1).2.1

theorem IsExtremalDistTwoPair.degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) : G.degree x ≤ G.degree y :=
  h.2.1

theorem IsExtremalDistTwoPair.card_commonNeighbors_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) {u v : V} (hd : G.edist u v = 2) :
    (G.neighborFinset x ∩ G.neighborFinset y).card ≤
      (G.neighborFinset u ∩ G.neighborFinset v).card :=
  h.2.2.1 hd

theorem IsExtremalDistTwoPair.degree_add_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) {u v : V} (hd : G.edist u v = 2)
    (hcard : (G.neighborFinset u ∩ G.neighborFinset v).card =
      (G.neighborFinset x ∩ G.neighborFinset y).card) :
    G.degree u + G.degree v ≤ G.degree x + G.degree y :=
  h.2.2.2 hd hcard

theorem IsExtremalDistTwoPair.degree_add_degree_le_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) {u v : V} (hd : G.edist u v = 2)
    (hle : (G.neighborFinset u ∩ G.neighborFinset v).card ≤
      (G.neighborFinset x ∩ G.neighborFinset y).card) :
    G.degree u + G.degree v ≤ G.degree x + G.degree y :=
  h.degree_add_degree_le hd (le_antisymm hle (h.card_commonNeighbors_le hd))

/-- Every finite connected non-complete graph admits an extremal distance-two pair `(x, y)`. -/
theorem exists_isExtremalDistTwoPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hne : G ≠ ⊤) :
    ∃ x y : V, IsExtremalDistTwoPair G x y := by
  classical
  obtain ⟨u₀, v₀, hd₀⟩ := exists_edist_eq_two_of_connected_of_ne_top hconn hne
  let S : Finset (V × V) := Finset.univ.filter fun p => G.edist p.1 p.2 = 2
  have hS : S.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩⟩
  let commonCard : V × V → ℕ := fun p => (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
  obtain ⟨p₁, hp₁S, hp₁min⟩ := Finset.exists_min_image S commonCard hS
  let S' : Finset (V × V) := S.filter fun p => commonCard p = commonCard p₁
  have hS' : S'.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁S, rfl⟩⟩
  obtain ⟨p₂, hp₂S', hp₂max⟩ :=
    Finset.exists_max_image S' (fun p => G.degree p.1 + G.degree p.2) hS'
  obtain ⟨hp₂S, hp₂eq⟩ := Finset.mem_filter.mp hp₂S'
  have hd₂ : G.edist p₂.1 p₂.2 = 2 := (Finset.mem_filter.mp hp₂S).2
  have hmin : ∀ ⦃u v : V⦄, G.edist u v = 2 → commonCard p₂ ≤ commonCard (u, v) := by
    intro u v huv
    rw [hp₂eq]
    exact hp₁min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  have hmax : ∀ ⦃u v : V⦄, G.edist u v = 2 → commonCard (u, v) = commonCard p₂ →
      G.degree u + G.degree v ≤ G.degree p₂.1 + G.degree p₂.2 := by
    intro u v huv hcard
    refine hp₂max (u, v) (Finset.mem_filter.mpr ⟨?_, hcard.trans hp₂eq⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  rcases le_total (G.degree p₂.1) (G.degree p₂.2) with hdeg | hdeg
  · exact ⟨p₂.1, p₂.2, hd₂, hdeg, hmin, hmax⟩
  · refine ⟨p₂.2, p₂.1, ?_, hdeg, ?_, ?_⟩
    · rwa [edist_comm]
    · intro u v huv
      simpa [commonCard, Finset.inter_comm] using hmin huv
    · intro u v huv hcard
      have hcard' : commonCard (u, v) = commonCard p₂ := by
        simpa [commonCard, Finset.inter_comm] using hcard
      simpa [add_comm] using hmax huv hcard'

/-! ### Four-part neighborhood partition `(M, X, Y, D)` -/

/-- Common neighborhood $M = N(x) \cap N(y)$ of a pair of vertices `(x, y)` in `G`. -/
def partM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  G.neighborFinset x ∩ G.neighborFinset y

/-- Private neighborhood $X = N(x) \setminus M$ of `x` outside `N(y)`. -/
def partX {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  G.neighborFinset x \ partM G x y

/-- Private neighborhood $Y = N(y) \setminus M$ of `y` outside `N(x)`. -/
def partY {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  G.neighborFinset y \ partM G x y

/-- Exterior set $D = V(G) \setminus (\{x, y\} \cup M \cup X \cup Y)$ of vertices distinct from
`x` and `y` and non-adjacent to both `x` and `y`. -/
def partD {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  Finset.univ \ ({x, y} ∪ partM G x y ∪ partX G x y ∪ partY G x y)

theorem partM_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partM G x y = G.neighborFinset x ∩ G.neighborFinset y :=
  rfl

theorem partX_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partX G x y = G.neighborFinset x \ partM G x y :=
  rfl

theorem partY_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partY G x y = G.neighborFinset y \ partM G x y :=
  rfl

theorem partD_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partD G x y = Finset.univ \ ({x, y} ∪ partM G x y ∪ partX G x y ∪ partY G x y) :=
  rfl

theorem IsExtremalDistTwoPair.card_partM_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) {u v : V} (hd : G.edist u v = 2) :
    (partM G x y).card ≤ (G.neighborFinset u ∩ G.neighborFinset v).card :=
  h.card_commonNeighbors_le hd

theorem IsExtremalDistTwoPair.degree_add_degree_le_of_card_le_partM {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : IsExtremalDistTwoPair G x y) {u v : V} (hd : G.edist u v = 2)
    (hle : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ (partM G x y).card) :
    G.degree u + G.degree v ≤ G.degree x + G.degree y :=
  h.degree_add_degree_le_of_le hd hle

@[simp, grind =]
theorem mem_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} :
    z ∈ partM G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [partM]

@[simp, grind =]
theorem mem_partX {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} :
    z ∈ partX G x y ↔ G.Adj x z ∧ ¬ G.Adj y z := by
  simp only [partX, Finset.mem_sdiff, mem_neighborFinset, mem_partM, not_and]
  exact ⟨fun ⟨hx, hy⟩ => ⟨hx, hy hx⟩, fun ⟨hx, hy⟩ => ⟨hx, fun _ => hy⟩⟩

@[simp, grind =]
theorem mem_partY {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} :
    z ∈ partY G x y ↔ G.Adj y z ∧ ¬ G.Adj x z := by
  simp only [partY, Finset.mem_sdiff, mem_neighborFinset, mem_partM, not_and]
  exact ⟨fun ⟨hy, hx⟩ => ⟨hy, fun h => hx h hy⟩, fun ⟨hy, hx⟩ => ⟨hy, fun h _ => hx h⟩⟩

@[simp, grind =]
theorem mem_partD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} :
    z ∈ partD G x y ↔ z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  simp only [partD, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, mem_partM, mem_partX, mem_partY]
  grind

theorem partM_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partM G x y = partM G y x :=
  Finset.inter_comm _ _

theorem partY_eq_partX_swap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partY G x y = partX G y x := by
  ext z
  simp

theorem partD_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partD G x y = partD G y x := by
  ext z
  simp [and_left_comm, and_comm]

theorem partX_eq_sdiff_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partX G x y = G.neighborFinset x \ G.neighborFinset y := by
  ext z
  simp

theorem partY_eq_sdiff_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partY G x y = G.neighborFinset y \ G.neighborFinset x := by
  ext z
  simp

theorem partX_union_partM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partX G x y ∪ partM G x y = G.neighborFinset x :=
  Finset.sdiff_union_of_subset Finset.inter_subset_left

theorem partM_union_partX {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partM G x y ∪ partX G x y = G.neighborFinset x := by
  rw [Finset.union_comm, partX_union_partM]

theorem partY_union_partM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partY G x y ∪ partM G x y = G.neighborFinset y :=
  Finset.sdiff_union_of_subset Finset.inter_subset_right

theorem partM_union_partY {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partM G x y ∪ partY G x y = G.neighborFinset y := by
  rw [Finset.union_comm, partY_union_partM]

theorem partM_union_partX_union_partY {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    partM G x y ∪ partX G x y ∪ partY G x y =
      G.neighborFinset x ∪ G.neighborFinset y := by
  ext z
  simp only [Finset.mem_union, mem_partM, mem_partX, mem_partY, mem_neighborFinset]
  grind

theorem disjoint_partX_partM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Disjoint (partX G x y) (partM G x y) :=
  Finset.sdiff_disjoint

theorem disjoint_partY_partM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Disjoint (partY G x y) (partM G x y) :=
  Finset.sdiff_disjoint

theorem disjoint_partX_partY {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Disjoint (partX G x y) (partY G x y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact (mem_partY.mp hzy).2 (mem_partX.mp hzx).1

theorem disjoint_partX_partD {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Disjoint (partX G x y) (partD G x y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzd
  exact (mem_partD.mp hzd).2.2.1 (mem_partX.mp hzx).1

theorem disjoint_partY_partD {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Disjoint (partY G x y) (partD G x y) := by
  rw [Finset.disjoint_left]
  intro z hzy hzd
  exact (mem_partD.mp hzd).2.2.2 (mem_partY.mp hzy).1

theorem disjoint_partM_partD {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Disjoint (partM G x y) (partD G x y) := by
  rw [Finset.disjoint_left]
  intro z hzm hzd
  exact (mem_partD.mp hzd).2.2.1 (mem_partM.mp hzm).1

theorem disjoint_pair_partM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Disjoint ({x, y} : Finset V) (partM G x y) := by
  rw [Finset.disjoint_left]
  rintro z hz hzm
  rcases Finset.mem_insert.mp hz with rfl | hzy
  · exact G.loopless.irrefl z (mem_partM.mp hzm).1
  · rw [Finset.mem_singleton.mp hzy] at hzm
    exact G.loopless.irrefl y (mem_partM.mp hzm).2

theorem disjoint_pair_partD {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Disjoint ({x, y} : Finset V) (partD G x y) := by
  rw [Finset.disjoint_left]
  rintro z hz hzd
  rcases Finset.mem_insert.mp hz with rfl | hzy
  · exact (mem_partD.mp hzd).1 rfl
  · exact (mem_partD.mp hzd).2.1 (Finset.mem_singleton.mp hzy)

theorem disjoint_pair_partX {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hnadj : ¬ G.Adj x y) :
    Disjoint ({x, y} : Finset V) (partX G x y) := by
  rw [Finset.disjoint_left]
  rintro z hz hzx
  rcases Finset.mem_insert.mp hz with rfl | hzy
  · exact G.loopless.irrefl z (mem_partX.mp hzx).1
  · exact hnadj (Finset.mem_singleton.mp hzy ▸ (mem_partX.mp hzx).1)

theorem disjoint_pair_partY {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hnadj : ¬ G.Adj x y) :
    Disjoint ({x, y} : Finset V) (partY G x y) := by
  rw [Finset.disjoint_left]
  rintro z hz hzy
  rcases Finset.mem_insert.mp hz with rfl | hzy'
  · exact hnadj (mem_partY.mp hzy).1.symm
  · exact G.loopless.irrefl y (Finset.mem_singleton.mp hzy' ▸ (mem_partY.mp hzy).1)

/-- The four finsets `partX`, `partY`, `partM`, and `partD` are always pairwise disjoint, and for
non-adjacent `x, y` they are also disjoint from `{x, y}`. -/
theorem pairwise_disjoint_partXYMD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hnadj : ¬ G.Adj x y) :
    ([({x, y} : Finset V), partX G x y, partY G x y, partM G x y, partD G x y]).Pairwise
      Disjoint := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨disjoint_pair_partX hnadj, disjoint_pair_partY hnadj, disjoint_pair_partM G x y,
      disjoint_pair_partD G x y⟩,
    ⟨disjoint_partX_partY G x y, disjoint_partX_partM G x y, disjoint_partX_partD G x y⟩,
    ⟨disjoint_partY_partM G x y, disjoint_partY_partD G x y⟩,
    disjoint_partM_partD G x y, fun _ h => h.elim⟩

/-- Exhaustiveness of the five-way decomposition `{x, y} ∪ M ∪ X ∪ Y ∪ D = V`. -/
theorem part_union_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    ({x, y} : Finset V) ∪ partM G x y ∪ partX G x y ∪ partY G x y ∪ partD G x y =
      Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Every vertex of `V` equals `x` or `y`, or belongs to one of `M`, `X`, `Y`, `D`. -/
theorem eq_or_mem_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    z = x ∨ z = y ∨ z ∈ partM G x y ∨ z ∈ partX G x y ∨ z ∈ partY G x y ∨ z ∈ partD G x y := by
  have hz : z ∈ ({x, y} : Finset V) ∪ partM G x y ∪ partX G x y ∪ partY G x y ∪ partD G x y := by
    rw [part_union_eq_univ]
    exact Finset.mem_univ z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
  tauto

/-- For non-adjacent `x` and `y`, `M ∪ X ∪ Y ∪ D` equals `V \ {x, y}`. -/
theorem sdiff_pair_eq_part_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hnadj : ¬ G.Adj x y) :
    Finset.univ \ ({x, y} : Finset V) =
      partM G x y ∪ partX G x y ∪ partY G x y ∪ partD G x y := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    not_or, Finset.mem_union, mem_partM, mem_partX, mem_partY, mem_partD]
  constructor
  · rintro ⟨hzx, hzy⟩
    by_cases hxz : G.Adj x z <;> by_cases hyz : G.Adj y z <;> tauto
  · rintro (((⟨hxz, _⟩ | ⟨hxz, _⟩) | ⟨hyz, _⟩) | ⟨hzx, hzy, _, _⟩)
    · exact ⟨fun h => G.loopless.irrefl x (h ▸ hxz), fun h => hnadj (h ▸ hxz)⟩
    · exact ⟨fun h => G.loopless.irrefl x (h ▸ hxz), fun h => hnadj (h ▸ hxz)⟩
    · exact ⟨fun h => hnadj (h ▸ hyz).symm, fun h => G.loopless.irrefl y (h ▸ hyz)⟩
    · exact ⟨hzx, hzy⟩

/-! ### Degree decompositions, cardinalities, and distance-two lemmas -/

/-- Decomposition of `d(x)` as `|X| + |M|`. -/
theorem degree_eq_card_partX_add_partM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    G.degree x = (partX G x y).card + (partM G x y).card := by
  rw [← card_neighborFinset_eq_degree, ← partX_union_partM G x y,
    Finset.card_union_of_disjoint (disjoint_partX_partM G x y)]

/-- Decomposition of `d(y)` as `|Y| + |M|`. -/
theorem degree_eq_card_partY_add_partM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    G.degree y = (partY G x y).card + (partM G x y).card := by
  rw [← card_neighborFinset_eq_degree, ← partY_union_partM G x y,
    Finset.card_union_of_disjoint (disjoint_partY_partM G x y)]

/-- When `G.degree x ≤ G.degree y`, the private neighborhood `X` is no larger than `Y`. -/
theorem card_partX_le_card_partY {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hdeg : G.degree x ≤ G.degree y) :
    (partX G x y).card ≤ (partY G x y).card := by
  have hx := degree_eq_card_partX_add_partM G x y
  have hy := degree_eq_card_partY_add_partM G x y
  omega

/-- Vertex-count decomposition `|V| = 2 + |M| + |X| + |Y| + |D|` for distinct non-adjacent
vertices `x` and `y`. -/
theorem card_univ_eq_part_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    Fintype.card V =
      2 + (partM G x y).card + (partX G x y).card + (partY G x y).card + (partD G x y).card := by
  have huniv := congrArg Finset.card (part_union_eq_univ G x y).symm
  rw [Finset.card_univ] at huniv
  have hd_D : Disjoint (({x, y} : Finset V) ∪ partM G x y ∪ partX G x y ∪ partY G x y)
      (partD G x y) := by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨disjoint_pair_partD G x y, disjoint_partM_partD G x y⟩, disjoint_partX_partD G x y⟩,
      disjoint_partY_partD G x y⟩
  have hd_Y : Disjoint (({x, y} : Finset V) ∪ partM G x y ∪ partX G x y) (partY G x y) := by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨disjoint_pair_partY hnadj, (disjoint_partY_partM G x y).symm⟩,
      disjoint_partX_partY G x y⟩
  have hd_X : Disjoint (({x, y} : Finset V) ∪ partM G x y) (partX G x y) := by
    simp only [Finset.disjoint_union_left]
    exact ⟨disjoint_pair_partX hnadj, (disjoint_partX_partM G x y).symm⟩
  rw [Finset.card_union_of_disjoint hd_D, Finset.card_union_of_disjoint hd_Y,
    Finset.card_union_of_disjoint hd_X, Finset.card_union_of_disjoint (disjoint_pair_partM G x y),
    Finset.card_pair hxy] at huniv
  exact huniv

/-- For any distance-two pair `(x, y)` under `muTwo G ≥ |V|`, the common neighborhood `M` has size
at least `2`. -/
theorem two_le_card_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hd : G.edist x y = 2) :
    2 ≤ (partM G x y).card :=
  exists_commonNeighbors_card_ge_two hmu hd

/-- For any distance-two pair `(x, y)` under `muTwo G ≥ |V|`, `|D| + 2 ≤ |M|`. -/
theorem card_partD_add_two_le_card_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hd : G.edist x y = 2) :
    (partD G x y).card + 2 ≤ (partM G x y).card := by
  obtain ⟨hxy, hnadj, _⟩ := edist_eq_two_iff_exists_common_neighbor.mp hd
  have hsum : Fintype.card V ≤ G.degree x + G.degree y := le_muTwo_iff.mp hmu hd
  have hx := degree_eq_card_partX_add_partM G x y
  have hy := degree_eq_card_partY_add_partM G x y
  have huniv := card_univ_eq_part_sum hxy hnadj
  omega

/-- When `|M| = 2` for a distance-two pair `(x, y)` under `muTwo G ≥ |V|`, the exterior set `D` is
empty. -/
theorem partD_eq_empty_of_card_partM_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hd : G.edist x y = 2)
    (hcard : (partM G x y).card = 2) :
    partD G x y = ∅ := by
  have hle := card_partD_add_two_le_card_partM hmu hd
  exact Finset.card_eq_zero.mp (by omega)

/-- In a `3`-vertex-connected graph, `|M| = 2` forces `X` to be nonempty. -/
theorem partX_nonempty_of_card_partM_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h3conn : G.IsVertexConnected 3)
    {x y : V} (hcard : (partM G x y).card = 2) :
    (partX G x y).Nonempty := by
  have hdeg : 3 ≤ G.degree x := le_degree_of_isVertexConnected h3conn x
  have hx := degree_eq_card_partX_add_partM G x y
  exact Finset.card_pos.mp (by omega)

/-- Any vertex `v ∈ D` adjacent to a neighbor `u` of `x` lies at distance `2` from `x`. -/
theorem edist_x_mem_partD_eq_two_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u v : V}
    (hv : v ∈ partD G x y) (hxu : G.Adj x u) (hvu : G.Adj v u) :
    G.edist x v = 2 := by
  obtain ⟨hvx, _, hnxv, _⟩ := mem_partD.mp hv
  exact edist_eq_two_iff_exists_common_neighbor.mpr ⟨hvx.symm, hnxv, u, hxu, hvu.symm⟩

/-- Any vertex `v ∈ D` adjacent to a vertex `u ∈ X` lies at distance `2` from `x`. -/
theorem edist_x_mem_partD_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u v : V}
    (hv : v ∈ partD G x y) (hu : u ∈ partX G x y) (hvu : G.Adj v u) :
    G.edist x v = 2 :=
  edist_x_mem_partD_eq_two_of_adj hv (mem_partX.mp hu).1 hvu

/-- Any vertex `v ∈ D` adjacent to a neighbor `u` of `y` lies at distance `2` from `y`. -/
theorem edist_y_mem_partD_eq_two_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u v : V}
    (hv : v ∈ partD G x y) (hyu : G.Adj y u) (hvu : G.Adj v u) :
    G.edist y v = 2 := by
  obtain ⟨_, hvy, _, hnyv⟩ := mem_partD.mp hv
  exact edist_eq_two_iff_exists_common_neighbor.mpr ⟨hvy.symm, hnyv, u, hyu, hvu.symm⟩

/-- Any vertex `v ∈ D` adjacent to a vertex `u ∈ M ∪ Y` lies at distance `2` from `y`. -/
theorem edist_y_mem_partD_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u v : V}
    (hv : v ∈ partD G x y) (hu : u ∈ partM G x y ∪ partY G x y) (hvu : G.Adj v u) :
    G.edist y v = 2 := by
  rw [partM_union_partY, mem_neighborFinset] at hu
  exact edist_y_mem_partD_eq_two_of_adj hv hu hvu

/-! ### Neighborhood of `D` in `M ∪ Y` -/

/-- If `v ∈ D` has no neighbor in `M ∪ Y`, then `v` also has no neighbor in `X`, so all neighbors
of `v` belong to `D \ {v}`. -/
private lemma neighborFinset_subset_partD_of_forall_not_adj {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V}
    (hd : G.edist x y = 2) (hdeg : G.degree x ≤ G.degree y)
    {v : V} (hv : v ∈ partD G x y)
    (hno : ∀ w ∈ partM G x y ∪ partY G x y, ¬ G.Adj v w) :
    G.neighborFinset v ⊆ partD G x y \ {v} := by
  obtain ⟨hxy, hnadj, _⟩ := edist_eq_two_iff_exists_common_neighbor.mp hd
  have hsub_XD : G.neighborFinset v ⊆ partX G x y ∪ (partD G x y \ {v}) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨_, _, hnxv, hnyv⟩ := mem_partD.mp hv
    rcases eq_or_mem_part G x y w with rfl | rfl | hwM | hwX | hwY | hwD
    · exact (hnxv hw.symm).elim
    · exact (hnyv hw.symm).elim
    · exact (hno w (Finset.mem_union_left _ hwM) hw).elim
    · exact Finset.mem_union_left _ hwX
    · exact (hno w (Finset.mem_union_right _ hwY) hw).elim
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨hwD, fun h => hw.ne.symm (Finset.mem_singleton.mp h)⟩)
  have hno_X : ∀ u ∈ partX G x y, ¬ G.Adj v u := by
    intro u hu hvu
    have hdxv : G.edist x v = 2 := edist_x_mem_partD_eq_two hv hu hvu
    have hsum : Fintype.card V ≤ G.degree x + G.degree v := le_muTwo_iff.mp hmu hdxv
    have hdv_le : G.degree v ≤ (partX G x y).card + (partD G x y \ {v}).card := by
      calc G.degree v
          = (G.neighborFinset v).card := (card_neighborFinset_eq_degree _ _).symm
        _ ≤ (partX G x y ∪ (partD G x y \ {v})).card := Finset.card_le_card hsub_XD
        _ ≤ (partX G x y).card + (partD G x y \ {v}).card := Finset.card_union_le _ _
    have hsdiff : (partD G x y \ {v}).card + 1 = (partD G x y).card := by
      have hv_sub : ({v} : Finset V) ⊆ partD G x y := Finset.singleton_subset_iff.mpr hv
      rw [Finset.card_sdiff_of_subset hv_sub, Finset.card_singleton]
      have : 1 ≤ (partD G x y).card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    have hx := degree_eq_card_partX_add_partM G x y
    have hXY := card_partX_le_card_partY hdeg
    have huniv := card_univ_eq_part_sum hxy hnadj
    omega
  intro w hw
  rcases Finset.mem_union.mp (hsub_XD hw) with hwX | hwD
  · exact (hno_X w hwX ((G.mem_neighborFinset v w).mp hw)).elim
  · exact hwD

/-- For an extremal distance-two pair `(x, y)` in a connected graph with `muTwo G ≥ |V|`, every
vertex `v ∈ D` has at least one neighbor in `M ∪ Y`. -/
theorem exists_adj_partM_union_partY_of_mem_partD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hxy : IsExtremalDistTwoPair G x y)
    {v : V} (hv : v ∈ partD G x y) :
    ∃ w ∈ partM G x y ∪ partY G x y, G.Adj v w := by
  by_contra! hno
  obtain ⟨p⟩ := hconn.preconnected v x
  have hwalk : ∀ {u t : V} (q : G.Walk u t), t = x → u ∈ partD G x y →
      (∀ z ∈ partM G x y ∪ partY G x y, ¬ G.Adj u z) → False := by
    intro u t q ht hu hno_u
    induction q with
    | nil => exact (mem_partD.mp hu).1 ht
    | @cons u w _ hadj q' ih =>
      have hsub_u := neighborFinset_subset_partD_of_forall_not_adj
        hmu hxy.edist_eq_two hxy.degree_le hu hno_u
      have hwD : w ∈ partD G x y :=
        (Finset.mem_sdiff.mp (hsub_u ((G.mem_neighborFinset u w).mpr hadj))).1
      by_cases hex : ∃ z ∈ partM G x y ∪ partY G x y, G.Adj w z
      · obtain ⟨z, hz, hwz⟩ := hex
        have hzu : z ≠ u := by
          rintro rfl
          rcases Finset.mem_union.mp hz with hzM | hzY
          · exact (mem_partD.mp hu).2.2.1 (mem_partM.mp hzM).1
          · exact (mem_partD.mp hu).2.2.2 (mem_partY.mp hzY).1
        have hnadj_zu : ¬ G.Adj z u := fun h => hno_u z hz h.symm
        have hd_zu : G.edist z u = 2 :=
          edist_eq_two_iff_exists_common_neighbor.mpr ⟨hzu, hnadj_zu, w, hwz.symm, hadj.symm⟩
        have hmin := hxy.card_partM_le hd_zu
        have hinter_sub : G.neighborFinset z ∩ G.neighborFinset u ⊆ partD G x y :=
          Finset.inter_subset_right.trans (hsub_u.trans Finset.sdiff_subset)
        have hcard_le : (G.neighborFinset z ∩ G.neighborFinset u).card ≤ (partD G x y).card :=
          Finset.card_le_card hinter_sub
        have hDM := card_partD_add_two_le_card_partM hmu hxy.edist_eq_two
        omega
      · push Not at hex
        exact ih ht hwD hex
  exact hwalk p rfl hv hno

/-- Quantified `3`-vertex-connected form: every vertex of `D` has a neighbor in `M ∪ Y`. -/
theorem forall_mem_partD_exists_adj_partM_union_partY {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h3conn : G.IsVertexConnected 3)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hxy : IsExtremalDistTwoPair G x y) :
    ∀ v ∈ partD G x y, ∃ w ∈ partM G x y ∪ partY G x y, G.Adj v w :=
  fun _ hv => exists_adj_partM_union_partY_of_mem_partD (h3conn.connected (by simp)) hmu hxy hv

/-- For an extremal distance-two pair `(x, y)` in a connected graph with `muTwo G ≥ |V|`, every
vertex `v ∈ D` lies at distance `2` from `y`. -/
theorem edist_y_eq_two_of_mem_partD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hxy : IsExtremalDistTwoPair G x y)
    {v : V} (hv : v ∈ partD G x y) :
    G.edist y v = 2 := by
  obtain ⟨w, hw, hvw⟩ := exists_adj_partM_union_partY_of_mem_partD hconn hmu hxy hv
  exact edist_y_mem_partD_eq_two hv hw hvw

/-- When `Y = ∅` for an extremal distance-two pair `(x, y)` in a connected graph with
`muTwo G ≥ |V|`, every vertex `v ∈ D` lies at distance `2` from `x`. -/
theorem edist_x_eq_two_of_mem_partD_of_partY_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hxy : IsExtremalDistTwoPair G x y)
    (hY : partY G x y = ∅) {v : V} (hv : v ∈ partD G x y) :
    G.edist x v = 2 := by
  obtain ⟨w, hw, hvw⟩ := exists_adj_partM_union_partY_of_mem_partD hconn hmu hxy hv
  rw [hY, Finset.union_empty] at hw
  exact edist_x_mem_partD_eq_two_of_adj hv (mem_partM.mp hw).1 hvw

/-! ### Component count of three-vertex cuts -/

/-- Deleting any `3`-vertex cut `U` in a `3`-vertex-connected graph of order at least `7` with
`muTwo G ≥ |V|` leaves exactly `2` connected components. -/
theorem card_connectedComponent_induce_compl_eq_two_of_card_three_cut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (h3conn : G.IsVertexConnected 3)
    {U : Finset V} (hU : U.card = 3) (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    Nat.card (G.induce (U : Set V)ᶜ).ConnectedComponent = 2 := by
  classical
  let := Fintype.ofFinite (G.induce (U : Set V)ᶜ).ConnectedComponent
  have h3U : G.IsVertexConnected U.card := by simpa [hU] using h3conn
  obtain ⟨K₁, K₂, hKne⟩ := exists_distinct_components_of_not_preconnected (by omega) hcut
  have hle : 2 ≤ Nat.card (G.induce (U : Set V)ᶜ).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    have hpair : ({K₁, K₂} : Finset _).card ≤ Fintype.card _ := Finset.card_le_univ _
    rwa [Finset.card_pair hKne] at hpair
  by_contra hne2
  have hge3 : 3 ≤ Fintype.card (G.induce (U : Set V)ᶜ).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card] at hle hne2
    omega
  obtain ⟨C₃, -, hC₃max⟩ := Finset.exists_max_image
    (Finset.univ : Finset (G.induce (U : Set V)ᶜ).ConnectedComponent)
    (fun C => C.supp.ncard) ⟨K₁, Finset.mem_univ K₁⟩
  have hsdiff_card :
      1 < ((Finset.univ : Finset (G.induce (U : Set V)ᶜ).ConnectedComponent) \ {C₃}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton]
    omega
  obtain ⟨C₁, hC₁mem, C₂, hC₂mem, hC₁₂⟩ := Finset.one_lt_card.mp hsdiff_card
  have hC₁₃ : C₁ ≠ C₃ := fun h => (Finset.mem_sdiff.mp hC₁mem).2 (Finset.mem_singleton.mpr h)
  have hC₂₃ : C₂ ≠ C₃ := fun h => (Finset.mem_sdiff.mp hC₂mem).2 (Finset.mem_singleton.mpr h)
  have hle₁₃ : C₁.supp.ncard ≤ C₃.supp.ncard := hC₃max C₁ (Finset.mem_univ C₁)
  have hle₂₃ : C₂.supp.ncard ≤ C₃.supp.ncard := hC₃max C₂ (Finset.mem_univ C₂)
  have hC₁pos : 1 ≤ C₁.supp.ncard := (Set.ncard_pos C₁.supp.toFinite).mpr C₁.nonempty_supp
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨z₁, hz₁, z₂, hz₂, _, _, hd⟩ :=
    exists_edist_eq_two_mem_supp_of_isVertexConnected h3U hC₁₂ hu
  have hsum : Fintype.card V ≤ G.degree z₁.1 + G.degree z₂.1 := le_muTwo_iff.mp hmu hd
  have hdeg := degree_add_degree_add_two_le_ncard_add_ncard hz₁ hz₂
  have hsum_comp := sum_connectedComponent_ncard_compl G U
  have hsub :
      ({C₁, C₂, C₃} : Finset (G.induce (U : Set V)ᶜ).ConnectedComponent) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum_three : C₁.supp.ncard + C₂.supp.ncard + C₃.supp.ncard ≤
      ∑ C : (G.induce (U : Set V)ᶜ).ConnectedComponent, C.supp.ncard := by
    calc C₁.supp.ncard + C₂.supp.ncard + C₃.supp.ncard
        = ∑ C ∈ ({C₁, C₂, C₃} : Finset _), C.supp.ncard := by
            rw [Finset.sum_insert (by simp [hC₁₂, hC₁₃]),
              Finset.sum_insert (by simp [hC₂₃]), Finset.sum_singleton, add_assoc]
      _ ≤ ∑ C : (G.induce (U : Set V)ᶜ).ConnectedComponent, C.supp.ncard :=
            Finset.sum_le_sum_of_subset hsub
  omega

/-- Version of the `3`-cut component count stated in terms of `G.vertexConnectivity = 3`. -/
theorem card_connectedComponent_induce_compl_eq_two_of_vertexConnectivity_eq_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    (hkap : G.vertexConnectivity = 3) {U : Finset V} (hU : U.card = 3)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    Nat.card (G.induce (U : Set V)ᶜ).ConnectedComponent = 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h3conn : G.IsVertexConnected 3 :=
    (isVertexConnected_iff_le_vertexConnectivity 3).mpr (by simp [hkap])
  exact card_connectedComponent_induce_compl_eq_two_of_card_three_cut hn hmu h3conn hU hcut

/-- Explicit two-component witness for any `3`-vertex cut `U` in a `3`-vertex-connected graph of
order at least `7` with `muTwo G ≥ |V|`. -/
theorem exists_eq_or_eq_connectedComponent_of_card_three_cut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (h3conn : G.IsVertexConnected 3)
    {U : Finset V} (hU : U.card = 3) (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    ∃ C₁ C₂ : (G.induce (U : Set V)ᶜ).ConnectedComponent,
      C₁ ≠ C₂ ∧ ∀ C : (G.induce (U : Set V)ᶜ).ConnectedComponent, C = C₁ ∨ C = C₂ := by
  classical
  let := Fintype.ofFinite (G.induce (U : Set V)ᶜ).ConnectedComponent
  have hcard :=
    card_connectedComponent_induce_compl_eq_two_of_card_three_cut hn hmu h3conn hU hcut
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hcard
  obtain ⟨C₁, C₂, hne, huniv⟩ := Finset.card_eq_two.mp hcard
  refine ⟨C₁, C₂, hne, fun C => ?_⟩
  have hmem : C ∈ ({C₁, C₂} : Finset _) := by
    rw [← huniv]
    exact Finset.mem_univ C
  simpa using hmem

end Papers.arxiv_2502_11522
