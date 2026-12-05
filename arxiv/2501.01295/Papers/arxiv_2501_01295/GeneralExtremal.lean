module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hicham Saber, Tariq Alraqad, Akbar Ali,
   Abdulaziz M. Alanazi, Zahid Raza, "On a Conjecture Concerning the Complementary Second Zagreb
   Index", arXiv:2501.01295 (v1), https://arxiv.org/abs/2501.01295. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Papers.arxiv_2501_01295.Defs

/-!
# General Extremal Properties of Connected $cM_2$-Maximizers

General structural properties and maximum-degree cardinality bounds (under standard Lean axioms)
for graphs maximizing the complementary second Zagreb index $cM_2$ among all connected $n$-order
graphs (`arXiv:2501.01295v1`, Section 2, lines 209–302):

1. **Single-edge addition and deletion perturbations**: preservation of connectedness under
   `G ⊔ SimpleGraph.edge u v` and under deleting an edge disjoint from a universal vertex,
   exact vertex-degree formulas under single-edge addition and deletion, and general edge-sum
   perturbation identities for `complementarySecondZagrebIndex`.
2. **Universal maximum degree**: exact evaluation of $cM_2(G + uv) - cM_2(G)$ when $v$ has maximum
   degree $\Delta(G)$, strict increase whenever $\Delta(G) \ge 1$, and proof that every connected
   $cM_2$-maximizer of order $n \ge 4$ satisfies $\Delta(G) = n - 1$.
3. **Positivity, non-regularity, and independent minimum-degree fiber**: strict positivity
   $cM_2(G) > 0$ and non-regularity of connected $cM_2$-maximizers of order $n \ge 3$, exact
   edge-deletion gain $2(\delta - 1)(2\delta - 1)$ across adjacent minimum-degree vertices, and
   proof that no two minimum-degree vertices in a connected $cM_2$-maximizer of order $n \ge 4$
   are adjacent (`G.IsIndepSet (degreeFiber G G.minDegree : Set V)`).
4. **Upper bounds on $|M(G)|$**: exact edge-deletion identity across an edge joining a universal
   vertex to a minimum-degree vertex, the quadratic inequality
   $3k^2 + (4n - 9)k - 3n^2 + 5n \le 0$ for $k = |M(G)|$, the radical bound
   $|M(G)| \le -\frac{2}{3}n + \frac{3}{2} + \frac{1}{6}\sqrt{52n^2 - 132n + 81}$, and the linear
   rational bound $|M(G)| < \frac{5352}{10000}n$ for $n \ge 4$.
5. **Concrete order-$4$ non-vacuity witness**: proof that the star split join
   $K_1 + \overline{K}_3$ (`splitCliqueIndepJoin 4 1`, with $cM_2 = 24$) is a connected
   $cM_2$-maximizer of order $4$ witnessing all general extremal bounds simultaneously.

## Main declarations

- `Papers.arxiv_2501_01295.connected_sup_edge`,
  `Papers.arxiv_2501_01295.connected_deleteEdges_singleton_of_isUniversal`,
  `Papers.arxiv_2501_01295.degree_sup_edge_left`,
  `Papers.arxiv_2501_01295.degree_sup_edge_right`,
  `Papers.arxiv_2501_01295.degree_sup_edge_of_ne`
- `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_sup_edge_sub_of_degree_eq_maxDegree`,
  `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_lt_sup_edge_of_degree_eq_maxDegree`,
  `Papers.arxiv_2501_01295.maxDegree_eq_card_sub_one_of_isConnectedCM2Maximizer`
- `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_pos_of_isConnectedCM2Maximizer`,
  `Papers.arxiv_2501_01295.not_isRegular_of_isConnectedCM2Maximizer`,
  `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_deleteEdges_sub_of_degree_eq_minDegree`,
  `Papers.arxiv_2501_01295.not_adj_of_degree_eq_minDegree_of_isConnectedCM2Maximizer`,
  `Papers.arxiv_2501_01295.isIndepSet_degreeFiber_minDegree_of_isConnectedCM2Maximizer`
- `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_deleteEdges_sub_of_maxDegree_eq`,
  `Papers.arxiv_2501_01295.three_mul_sq_card_maxDegreeVerts_le_zero_of_isConnectedCM2Maximizer`,
  `Papers.arxiv_2501_01295.discriminant_maxDegreeVerts_pos`,
  `Papers.arxiv_2501_01295.card_maxDegreeVerts_le_of_isConnectedCM2Maximizer`,
  `Papers.arxiv_2501_01295.maxDegreeVerts_upper_bound_lt_rational`,
  `Papers.arxiv_2501_01295.card_maxDegreeVerts_lt_mul_of_isConnectedCM2Maximizer`
- `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_le_twenty_four_of_connected_card_four`,
  `Papers.arxiv_2501_01295.isConnectedCM2Maximizer_splitCliqueIndepJoin_four_one`,
  `Papers.arxiv_2501_01295.splitCliqueIndepJoin_four_one_extremal_witness`

## Source correspondence

- Section 2, `\label{Eq-001}` and `\label{l01}` (Proposition 1, lines 209–238):
  `complementarySecondZagrebIndex_sup_edge_sub_of_degree_eq_maxDegree`,
  `complementarySecondZagrebIndex_lt_sup_edge_of_degree_eq_maxDegree`,
  `maxDegree_eq_card_sub_one_of_isConnectedCM2Maximizer`,
  `maxDegree_eq_sub_one_of_isConnectedCM2Maximizer`.
- Section 2, `\label{l02}` (Proposition 2, lines 240–251):
  `complementarySecondZagrebIndex_pos_of_isConnectedCM2Maximizer`,
  `not_isRegular_of_isConnectedCM2Maximizer`,
  `complementarySecondZagrebIndex_deleteEdges_sub_of_degree_eq_minDegree`,
  `not_adj_of_degree_eq_minDegree_of_isConnectedCM2Maximizer`,
  `isIndepSet_degreeFiber_minDegree_of_isConnectedCM2Maximizer`.
- Section 2, `\label{Eq-002}` and `\label{l03}` (Proposition 3, lines 257–288):
  `complementarySecondZagrebIndex_deleteEdges_sub_of_maxDegree_eq`,
  `three_mul_sq_card_maxDegreeVerts_le_zero_of_isConnectedCM2Maximizer`,
  `three_mul_sq_card_maxDegreeVerts_int_le_zero_of_isConnectedCM2Maximizer`,
  `discriminant_maxDegreeVerts_pos`,
  `card_maxDegreeVerts_le_of_isConnectedCM2Maximizer`,
  `card_maxDegreeVerts_le_of_isConnectedCM2Maximizer_card`.
- Section 2, algebraic bound and Corollary 1 (lines 290–299):
  `maxDegreeVerts_upper_bound_lt_rational`,
  `card_maxDegreeVerts_lt_mul_of_isConnectedCM2Maximizer`,
  `card_maxDegreeVerts_lt_mul_card_of_isConnectedCM2Maximizer`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_01295

/-! ### 1. Single-Edge Addition and Deletion Perturbation Lemmas -/

section EdgePerturbations
variable {V : Type*}

private lemma sym2_mk_left_injective (a : V) : Function.Injective (fun w : V ↦ s(a, w)) := by
  intro w₁ w₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma connected_of_isUniversal {G : SimpleGraph V} {w : V}
    (hw : G.IsUniversal w) : G.Connected := by
  have : Nonempty V := ⟨w⟩
  have hreach : ∀ z : V, G.Reachable w z := fun z ↦ by
    by_cases hzw : w = z
    · subst hzw; exact SimpleGraph.Reachable.refl w
    · exact (hw hzw).reachable
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Adding a single edge `SimpleGraph.edge u v` to a connected graph preserves connectedness. -/
theorem connected_sup_edge {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    (G ⊔ SimpleGraph.edge u v).Connected :=
  hconn.mono le_sup_left

/-- Deleting a single edge `s(x, y)` from `G` preserves connectedness whenever `G` has a universal
vertex `w` distinct from both `x` and `y`. -/
theorem connected_deleteEdges_singleton_of_isUniversal {G : SimpleGraph V} {w x y : V}
    (hw : G.IsUniversal w) (hwx : w ≠ x) (hwy : w ≠ y) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Connected := by
  refine connected_of_isUniversal (w := w) fun z hzw ↦ ?_
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hw hzw, fun heq ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hwx rfl
  · exact hwy rfl

private lemma deleteEdges_singleton_sup_edge (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    G.deleteEdges ({s(x, y)} : Finset (Sym2 V)) ⊔ SimpleGraph.edge x y = G := by
  ext u v
  rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
    Finset.mem_singleton, SimpleGraph.adj_edge]
  refine ⟨?_, fun huv ↦ ?_⟩
  · rintro (⟨huv, _⟩ | ⟨heq, _⟩)
    · exact huv
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  · by_cases heq : s(u, v) = s(x, y)
    · exact Or.inr ⟨heq.symm, huv.ne⟩
    · exact Or.inl ⟨huv, heq⟩

private lemma one_le_degree_of_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

private lemma two_le_degree_of_adj_pair [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b) : 2 ≤ G.degree v := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with hza | hzb
    · rw [hza]; exact (G.mem_neighborFinset v a).mpr hva
    · rw [Finset.mem_singleton.mp hzb]; exact (G.mem_neighborFinset v b).mpr hvb
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_pair hab, G.card_neighborFinset_eq_degree] at hcard

private lemma one_le_degree_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (u : V) : 1 ≤ G.degree u := by
  classical
  have hcard : 0 < #(Finset.univ.erase u) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  obtain ⟨p⟩ := hconn.preconnected u w
  cases p with
  | nil => exact absurd rfl (Finset.mem_erase.mp hw).1.symm
  | @cons _ _ _ hab _ => exact one_le_degree_of_adj hab

private lemma one_le_maxDegree_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) : 1 ≤ G.maxDegree := by
  have : Nonempty V := hconn.nonempty
  exact (G.le_minDegree_of_forall_le_degree 1 (one_le_degree_of_connected hconn hn)).trans
    G.minDegree_le_maxDegree

private lemma complementarySecondZagrebIndex_congr_eq [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    complementarySecondZagrebIndex G₁ = complementarySecondZagrebIndex G₂ := by
  subst h; exact complementarySecondZagrebIndex_congr_decidable G₁ _ _

section FiniteEdgePerturbations
variable [Fintype V] [DecidableEq V]

private lemma neighborFinset_sup_edge_left (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv_ne : u ≠ v) :
    (G ⊔ SimpleGraph.edge u v).neighborFinset u = insert v (G.neighborFinset u) := by
  ext z
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · rintro (hadj | ⟨⟨_, hzv⟩ | ⟨_, hzu⟩, hne⟩)
    · exact Or.inr hadj
    · exact Or.inl hzv
    · exact absurd hzu.symm hne
  · rintro (rfl | hadj)
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv_ne⟩
    · exact Or.inl hadj

private lemma neighborFinset_sup_edge_right (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv_ne : u ≠ v) :
    (G ⊔ SimpleGraph.edge u v).neighborFinset v = insert u (G.neighborFinset v) := by
  have heq : G ⊔ SimpleGraph.edge u v = G ⊔ SimpleGraph.edge v u := by rw [SimpleGraph.edge_comm]
  ext z
  have hmem : z ∈ (G ⊔ SimpleGraph.edge u v).neighborFinset v ↔
      z ∈ (G ⊔ SimpleGraph.edge v u).neighborFinset v := by
    simp only [SimpleGraph.mem_neighborFinset, heq]
  rw [hmem, neighborFinset_sup_edge_left G huv_ne.symm]

private lemma neighborFinset_sup_edge_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (G ⊔ SimpleGraph.edge u v).neighborFinset w = G.neighborFinset w := by
  ext z
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    SimpleGraph.mem_neighborFinset]
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with hadj | ⟨⟨hwu', _⟩ | ⟨hwv', _⟩, _⟩
  · exact hadj
  · exact absurd hwu' hwu
  · exact absurd hwv' hwv

/-- Adding a missing edge `SimpleGraph.edge u v` (`u ≠ v`, `¬ G.Adj u v`) increases the degree of
`u` by `1`. -/
theorem degree_sup_edge_left (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv_ne : u ≠ v)
    (huv_nadj : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.edge u v).degree u = G.degree u + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_sup_edge_left G huv_ne,
    Finset.card_insert_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using huv_nadj),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Adding a missing edge `SimpleGraph.edge u v` (`u ≠ v`, `¬ G.Adj u v`) increases the degree of
`v` by `1`. -/
theorem degree_sup_edge_right (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv_ne : u ≠ v)
    (huv_nadj : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.edge u v).degree v = G.degree v + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_sup_edge_right G huv_ne,
    Finset.card_insert_of_notMem
      (by simpa [SimpleGraph.mem_neighborFinset] using fun h ↦ huv_nadj h.symm),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Adding an edge `SimpleGraph.edge u v` leaves the degree of every vertex `w ∉ {u, v}`
unchanged. -/
theorem degree_sup_edge_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (G ⊔ SimpleGraph.edge u v).degree w = G.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_sup_edge_of_ne G hwu hwv,
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma complementarySecondZagrebIndex_sup_edge_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab_ne : a ≠ b) (hab_nadj : ¬ G.Adj a b) :
    complementarySecondZagrebIndex (G ⊔ SimpleGraph.edge a b) - complementarySecondZagrebIndex G =
      |((G.degree a + 1 : ℕ) : ℝ) ^ 2 - ((G.degree b + 1 : ℕ) : ℝ) ^ 2| +
        (∑ w ∈ G.neighborFinset a,
          (|((G.degree a + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
            |(G.degree a : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|)) +
        (∑ w ∈ G.neighborFinset b,
          (|((G.degree b + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
            |(G.degree b : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|)) := by
  let H : SimpleGraph V := G ⊔ SimpleGraph.edge a b
  let wG : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2|, fun _ _ ↦ abs_sub_comm _ _⟩
  let wH : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ |(H.degree u : ℝ) ^ 2 - (H.degree v : ℝ) ^ 2|, fun _ _ ↦ abs_sub_comm _ _⟩
  have hnotmem : s(a, b) ∉ G.edgeFinset := by rw [G.mem_edgeFinset]; exact hab_nadj
  have hinst : H.fintypeEdgeSet = G.fintypeEdgeSetSup (SimpleGraph.edge a b) :=
    Subsingleton.elim _ _
  have hedge_eq : @SimpleGraph.edgeFinset V H H.fintypeEdgeSet =
      G.edgeFinset.cons s(a, b) hnotmem := by
    rw [hinst]; exact G.edgeFinset_sup_edge hab_nadj hab_ne
  rw [complementarySecondZagrebIndex_eq_sum_edgeFinset H,
    complementarySecondZagrebIndex_eq_sum_edgeFinset G, hedge_eq, Finset.sum_cons,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  change wH s(a, b) + ∑ e ∈ G.edgeFinset, (wH e - wG e) = _
  have hwH_ab : wH s(a, b) =
      |((G.degree a + 1 : ℕ) : ℝ) ^ 2 - ((G.degree b + 1 : ℕ) : ℝ) ^ 2| := by
    change |(H.degree a : ℝ) ^ 2 - (H.degree b : ℝ) ^ 2| = _
    rw [degree_sup_edge_left G hab_ne hab_nadj, degree_sup_edge_right G hab_ne hab_nadj]
  let fa : V ↪ Sym2 V := ⟨fun w ↦ s(a, w), sym2_mk_left_injective a⟩
  let fb : V ↪ Sym2 V := ⟨fun w ↦ s(b, w), sym2_mk_left_injective b⟩
  let Ea : Finset (Sym2 V) := (G.neighborFinset a).map fa
  let Eb : Finset (Sym2 V) := (G.neighborFinset b).map fb
  have hEa_sub : Ea ⊆ G.edgeFinset := fun e he ↦ by
    rcases Finset.mem_map.mp he with ⟨w, hw, rfl⟩
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset a w).mp hw)
  have hEb_sub : Eb ⊆ G.edgeFinset := fun e he ↦ by
    rcases Finset.mem_map.mp he with ⟨w, hw, rfl⟩
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset b w).mp hw)
  have hdisj : Disjoint Ea Eb := Finset.disjoint_left.mpr fun e hea heb ↦ by
    rcases Finset.mem_map.mp hea with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_map.mp heb with ⟨_, _, heq⟩
    rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact hab_ne rfl
    · exact hab_nadj ((G.mem_neighborFinset a w₁).mp hw₁)
  have hrest : ∑ e ∈ G.edgeFinset, (wH e - wG e) = ∑ e ∈ Ea ∪ Eb, (wH e - wG e) := by
    symm
    refine Finset.sum_subset (Finset.union_subset hEa_sub hEb_sub) fun e he hnot ↦ ?_
    rw [Finset.mem_union, not_or] at hnot
    induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeFinset.mp he
      have hxa : x ≠ a := fun h ↦ by
        subst h; exact hnot.1 (Finset.mem_map.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy, rfl⟩)
      have hya : y ≠ a := fun h ↦ by
        subst h
        exact hnot.1 (Finset.mem_map.mpr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm, Sym2.eq_swap⟩)
      have hxb : x ≠ b := fun h ↦ by
        subst h; exact hnot.2 (Finset.mem_map.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy, rfl⟩)
      have hyb : y ≠ b := fun h ↦ by
        subst h
        exact hnot.2 (Finset.mem_map.mpr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm, Sym2.eq_swap⟩)
      change |(H.degree x : ℝ) ^ 2 - (H.degree y : ℝ) ^ 2| -
        |(G.degree x : ℝ) ^ 2 - (G.degree y : ℝ) ^ 2| = 0
      rw [degree_sup_edge_of_ne G hxa hxb, degree_sup_edge_of_ne G hya hyb, sub_self]
  have hsum_a : ∑ e ∈ Ea, (wH e - wG e) = ∑ w ∈ G.neighborFinset a,
      (|((G.degree a + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
        |(G.degree a : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hw
    have hwb : w ≠ b := fun h ↦ by subst h; exact hab_nadj haw
    change |(H.degree a : ℝ) ^ 2 - (H.degree w : ℝ) ^ 2| -
      |(G.degree a : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| = _
    rw [degree_sup_edge_left G hab_ne hab_nadj, degree_sup_edge_of_ne G haw.ne.symm hwb]
  have hsum_b : ∑ e ∈ Eb, (wH e - wG e) = ∑ w ∈ G.neighborFinset b,
      (|((G.degree b + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
        |(G.degree b : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
    have hwa : w ≠ a := fun h ↦ by subst h; exact hab_nadj hbw.symm
    change |(H.degree b : ℝ) ^ 2 - (H.degree w : ℝ) ^ 2| -
      |(G.degree b : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| = _
    rw [degree_sup_edge_right G hab_ne hab_nadj, degree_sup_edge_of_ne G hwa hbw.ne.symm]
  rw [hwH_ab, hrest, Finset.sum_union hdisj, hsum_a, hsum_b, add_assoc]

private lemma neighborFinset_deleteEdges_singleton_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hxy : x ≠ y) :
    (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))).neighborFinset x =
      (G.neighborFinset x).erase y := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
    Finset.mem_singleton, Finset.mem_erase, SimpleGraph.mem_neighborFinset, Sym2.eq_iff]
  refine ⟨fun ⟨hxw, hne⟩ ↦ ⟨fun hwy ↦ hne (Or.inl ⟨rfl, hwy⟩), hxw⟩,
    fun ⟨hwy, hxw⟩ ↦ ⟨hxw, ?_⟩⟩
  rintro (⟨_, hwy'⟩ | ⟨hx, _⟩)
  · exact hwy hwy'
  · exact hxy hx

private lemma neighborFinset_deleteEdges_singleton_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y w : V} (hwx : w ≠ x) (hwy : w ≠ y) :
    (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))).neighborFinset w = G.neighborFinset w := by
  ext z
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
    Finset.mem_singleton, SimpleGraph.mem_neighborFinset, Sym2.eq_iff]
  refine ⟨fun h ↦ h.1, fun hwz ↦ ⟨hwz, ?_⟩⟩
  rintro (⟨hwx', _⟩ | ⟨hwy', _⟩)
  · exact hwx hwx'
  · exact hwy hwy'

private lemma degree_deleteEdges_singleton_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hxy : G.Adj x y) :
    (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))).degree x = G.degree x - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_deleteEdges_singleton_left G hxy.ne,
    Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma degree_deleteEdges_singleton_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y w : V} (hwx : w ≠ x) (hwy : w ≠ y) :
    (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))).degree w = G.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_deleteEdges_singleton_of_ne G hwx hwy,
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma complementarySecondZagrebIndex_deleteEdges_singleton_sub (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    complementarySecondZagrebIndex (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))) -
        complementarySecondZagrebIndex G =
      -|(G.degree x : ℝ) ^ 2 - (G.degree y : ℝ) ^ 2| +
        (∑ w ∈ (G.neighborFinset x).erase y,
          (|((G.degree x - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
            |(G.degree x : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|)) +
        (∑ w ∈ (G.neighborFinset y).erase x,
          (|((G.degree y - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
            |(G.degree y : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|)) := by
  let G' : SimpleGraph V := G.deleteEdges ({s(x, y)} : Finset (Sym2 V))
  have hnadj : ¬ G'.Adj x y := by simp [G', SimpleGraph.deleteEdges_adj]
  have heq_sym2 : ({s(x, y)} : Finset (Sym2 V)) = {s(y, x)} := by rw [Sym2.eq_swap]
  have hdx' : G'.degree x = G.degree x - 1 := degree_deleteEdges_singleton_left G hxy
  have hdy' : G'.degree y = G.degree y - 1 := by
    change (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))).degree y = G.degree y - 1
    rw [heq_sym2]; exact degree_deleteEdges_singleton_left G hxy.symm
  have hnx' : G'.neighborFinset x = (G.neighborFinset x).erase y :=
    neighborFinset_deleteEdges_singleton_left G hxy.ne
  have hny' : G'.neighborFinset y = (G.neighborFinset y).erase x := by
    change (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))).neighborFinset y = _
    rw [heq_sym2]; exact neighborFinset_deleteEdges_singleton_left G hxy.ne.symm
  have hsup := complementarySecondZagrebIndex_sup_edge_sub G' hxy.ne hnadj
  rw [complementarySecondZagrebIndex_congr_eq (deleteEdges_singleton_sup_edge G hxy),
    hdx', hdy', Nat.sub_add_cancel (one_le_degree_of_adj hxy),
    Nat.sub_add_cancel (one_le_degree_of_adj hxy.symm), hnx', hny'] at hsup
  have hsum_x : ∑ w ∈ (G.neighborFinset x).erase y,
      (|(G.degree x : ℝ) ^ 2 - (G'.degree w : ℝ) ^ 2| -
        |((G.degree x - 1 : ℕ) : ℝ) ^ 2 - (G'.degree w : ℝ) ^ 2|) =
      -(∑ w ∈ (G.neighborFinset x).erase y,
        (|((G.degree x - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
          |(G.degree x : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
    have hwx : w ≠ x := ((G.mem_neighborFinset x w).mp (Finset.mem_erase.mp hw).2).ne.symm
    rw [degree_deleteEdges_singleton_of_ne G hwx hwy]; ring
  have hsum_y : ∑ w ∈ (G.neighborFinset y).erase x,
      (|(G.degree y : ℝ) ^ 2 - (G'.degree w : ℝ) ^ 2| -
        |((G.degree y - 1 : ℕ) : ℝ) ^ 2 - (G'.degree w : ℝ) ^ 2|) =
      -(∑ w ∈ (G.neighborFinset y).erase x,
        (|((G.degree y - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
          |(G.degree y : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
    have hwy : w ≠ y := ((G.mem_neighborFinset y w).mp (Finset.mem_erase.mp hw).2).ne.symm
    rw [degree_deleteEdges_singleton_of_ne G hwx hwy]; ring
  rw [hsum_x, hsum_y] at hsup
  linarith

private lemma sum_erase_sub_sq_of_forall_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b) (hle : ∀ w : V, G.degree a ≤ G.degree w) :
    ∑ w ∈ (G.neighborFinset a).erase b,
        (|((G.degree a - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
          |(G.degree a : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|) =
      ((G.degree a : ℝ) - 1) * (2 * (G.degree a : ℝ) - 1) := by
  have hda_pos : 1 ≤ G.degree a := one_le_degree_of_adj hab
  have hconst : ∀ w ∈ (G.neighborFinset a).erase b,
      |((G.degree a - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
        |(G.degree a : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| =
      2 * (G.degree a : ℝ) - 1 := fun w _ ↦ by
    have hdw : G.degree a ≤ G.degree w := hle w
    have hsq₁ : ((G.degree a - 1 : ℕ) : ℝ) ^ 2 ≤ (G.degree w : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    have hsq₂ : (G.degree a : ℝ) ^ 2 ≤ (G.degree w : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hdw 2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq₁),
      abs_sub_comm ((G.degree a : ℝ) ^ 2), abs_of_nonneg (sub_nonneg.mpr hsq₂),
      Nat.cast_sub hda_pos, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr hab),
    G.card_neighborFinset_eq_degree, nsmul_eq_mul, Nat.cast_sub hda_pos, Nat.cast_one]

end FiniteEdgePerturbations

end EdgePerturbations

/-! ### 2. Universal Maximum Degree of Connected $cM_2$-Maximizers (Proposition 1) -/

section UniversalMaxDegree

/-- Perturbation identity for $cM_2$ upon adding an edge `uv` between a vertex `v` of maximum
degree $\Delta = \Delta(G)$ and a non-adjacent vertex `u ≠ v`:
$cM_2(G + uv) - cM_2(G) = \Delta(2\Delta + 1) + (d_u - 2|N_1|)(2d_u + 1)
+ (\Delta + 1)^2 - (d_u + 1)^2$, where $N_1 = \{y \in N_G(u) : d_y(G) > d_u(G)\}$. -/
theorem complementarySecondZagrebIndex_sup_edge_sub_of_degree_eq_maxDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v) (hv : G.degree v = G.maxDegree) :
    complementarySecondZagrebIndex (G ⊔ SimpleGraph.edge u v) - complementarySecondZagrebIndex G =
      (G.maxDegree : ℝ) * (2 * (G.maxDegree : ℝ) + 1) +
        ((G.degree u : ℝ) -
          2 * (#((G.neighborFinset u).filter fun y ↦ G.degree u < G.degree y) : ℝ)) *
          (2 * (G.degree u : ℝ) + 1) +
        ((G.maxDegree : ℝ) + 1) ^ 2 - ((G.degree u : ℝ) + 1) ^ 2 := by
  rw [complementarySecondZagrebIndex_sup_edge_sub G huv_ne huv_nadj]
  have hdu_le : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
  have hterm_uv : |((G.degree u + 1 : ℕ) : ℝ) ^ 2 - ((G.degree v + 1 : ℕ) : ℝ) ^ 2| =
      ((G.maxDegree : ℝ) + 1) ^ 2 - ((G.degree u : ℝ) + 1) ^ 2 := by
    have hsq : ((G.degree u + 1 : ℕ) : ℝ) ^ 2 ≤ ((G.maxDegree + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_right hdu_le 1) 2
    rw [hv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq)]; push_cast; rfl
  have hsum_v : ∑ w ∈ G.neighborFinset v,
      (|((G.degree v + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
        |(G.degree v : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|) =
      (G.maxDegree : ℝ) * (2 * (G.maxDegree : ℝ) + 1) := by
    have hconst : ∀ w ∈ G.neighborFinset v,
        |((G.degree v + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
          |(G.degree v : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| =
        2 * (G.maxDegree : ℝ) + 1 := fun w _ ↦ by
      have hdw : G.degree w ≤ G.maxDegree := G.degree_le_maxDegree w
      have hsq₁ : (G.degree w : ℝ) ^ 2 ≤ ((G.maxDegree + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left (by omega) 2
      have hsq₂ : (G.degree w : ℝ) ^ 2 ≤ (G.maxDegree : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left hdw 2
      rw [hv, abs_of_nonneg (sub_nonneg.mpr hsq₁), abs_of_nonneg (sub_nonneg.mpr hsq₂)]
      push_cast; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree, hv,
      nsmul_eq_mul]
  let p : V → Prop := fun y ↦ G.degree u < G.degree y
  let N₁ : Finset V := (G.neighborFinset u).filter p
  let N₂ : Finset V := (G.neighborFinset u).filter (fun y ↦ ¬ p y)
  have hsum_u : ∑ w ∈ G.neighborFinset u,
      (|((G.degree u + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
        |(G.degree u : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|) =
      ((G.degree u : ℝ) - 2 * (#N₁ : ℝ)) * (2 * (G.degree u : ℝ) + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset u) p]
    change (∑ w ∈ N₁, _) + (∑ w ∈ N₂, _) = _
    have hN₁ : ∀ w ∈ N₁,
        |((G.degree u + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
          |(G.degree u : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| =
        -(2 * (G.degree u : ℝ) + 1) := fun w hw ↦ by
      have hlt : G.degree u < G.degree w := (Finset.mem_filter.mp hw).2
      have hsq₁ : ((G.degree u + 1 : ℕ) : ℝ) ^ 2 ≤ (G.degree w : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left (by omega) 2
      have hsq₂ : (G.degree u : ℝ) ^ 2 ≤ (G.degree w : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left (le_of_lt hlt) 2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq₁),
        abs_sub_comm ((G.degree u : ℝ) ^ 2), abs_of_nonneg (sub_nonneg.mpr hsq₂)]
      push_cast; ring
    have hN₂ : ∀ w ∈ N₂,
        |((G.degree u + 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
          |(G.degree u : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| =
        2 * (G.degree u : ℝ) + 1 := fun w hw ↦ by
      have hle : G.degree w ≤ G.degree u := not_lt.mp (Finset.mem_filter.mp hw).2
      have hsq₁ : (G.degree w : ℝ) ^ 2 ≤ ((G.degree u + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left (by omega) 2
      have hsq₂ : (G.degree w : ℝ) ^ 2 ≤ (G.degree u : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left hle 2
      rw [abs_of_nonneg (sub_nonneg.mpr hsq₁), abs_of_nonneg (sub_nonneg.mpr hsq₂)]
      push_cast; ring
    have hcards : (#N₁ : ℝ) + (#N₂ : ℝ) = (G.degree u : ℝ) := by
      simpa [N₁, N₂, G.card_neighborFinset_eq_degree] using
        Finset.sum_filter_add_sum_filter_not (G.neighborFinset u) p (fun _ ↦ (1 : ℝ))
    rw [Finset.sum_congr rfl hN₁, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl hN₂, Finset.sum_const, nsmul_eq_mul]
    have hN₂_card : (#N₂ : ℝ) = (G.degree u : ℝ) - (#N₁ : ℝ) := by linarith
    rw [hN₂_card]; ring
  rw [hterm_uv, hsum_u, hsum_v]; ring

/-- Whenever `1 ≤ G.maxDegree`, adding an edge between a maximum-degree vertex `v` and any
non-adjacent vertex `u ≠ v` strictly increases `complementarySecondZagrebIndex`. -/
theorem complementarySecondZagrebIndex_lt_sup_edge_of_degree_eq_maxDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax_pos : 1 ≤ G.maxDegree) {u v : V} (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hv : G.degree v = G.maxDegree) :
    complementarySecondZagrebIndex G <
      complementarySecondZagrebIndex (G ⊔ SimpleGraph.edge u v) := by
  suffices 0 < complementarySecondZagrebIndex (G ⊔ SimpleGraph.edge u v) -
      complementarySecondZagrebIndex G by linarith
  rw [complementarySecondZagrebIndex_sup_edge_sub_of_degree_eq_maxDegree G huv_ne huv_nadj hv]
  let N₁ := (G.neighborFinset u).filter fun y ↦ G.degree u < G.degree y
  have hΔ : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hmax_pos
  have hdu0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
  have hn1_0 : (0 : ℝ) ≤ (#N₁ : ℝ) := Nat.cast_nonneg _
  have hn1_le : (#N₁ : ℝ) ≤ (G.degree u : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree u)
  rcases eq_or_lt_of_le (G.degree_le_maxDegree u) with heq | hlt
  · have hN₁_empty : N₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have := (Finset.mem_filter.mp hy).2; have := G.degree_le_maxDegree y; omega
    have hn1_zero : (#N₁ : ℝ) = 0 := by simp [hN₁_empty]
    have hdu_eq : (G.degree u : ℝ) = (G.maxDegree : ℝ) := by exact_mod_cast heq
    change 0 < (G.maxDegree : ℝ) * (2 * (G.maxDegree : ℝ) + 1) +
      ((G.degree u : ℝ) - 2 * (#N₁ : ℝ)) * (2 * (G.degree u : ℝ) + 1) +
      ((G.maxDegree : ℝ) + 1) ^ 2 - ((G.degree u : ℝ) + 1) ^ 2
    rw [hn1_zero, hdu_eq]; nlinarith
  · have hdu_lt : (G.degree u : ℝ) + 1 ≤ (G.maxDegree : ℝ) := by exact_mod_cast hlt
    change 0 < (G.maxDegree : ℝ) * (2 * (G.maxDegree : ℝ) + 1) +
      ((G.degree u : ℝ) - 2 * (#N₁ : ℝ)) * (2 * (G.degree u : ℝ) + 1) +
      ((G.maxDegree : ℝ) + 1) ^ 2 - ((G.degree u : ℝ) + 1) ^ 2
    nlinarith

/-- Every graph `G` attaining the maximum value of $cM_2$ among connected graphs of order
`Fintype.card V ≥ 4` has maximum degree `Fintype.card V - 1`. -/
theorem maxDegree_eq_card_sub_one_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) :
    G.maxDegree = Fintype.card V - 1 := by
  classical
  have : Nonempty V := hG.connected.nonempty
  have hmax_le : G.maxDegree ≤ Fintype.card V - 1 :=
    G.maxDegree_le_of_forall_degree_le (Fintype.card V - 1) fun w ↦
      Nat.le_sub_one_of_lt (G.degree_lt_card_verts w)
  rcases eq_or_lt_of_le hmax_le with heq | hlt
  · exact heq
  · exfalso
    obtain ⟨v, hv_mem⟩ := maxDegreeVerts_nonempty G
    have hv : G.degree v = G.maxDegree := (mem_maxDegreeVerts_iff G v).mp hv_mem
    have hnot_sub : ¬ Finset.univ.erase v ⊆ G.neighborFinset v := fun hsub ↦ by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        G.card_neighborFinset_eq_degree, hv] at hcard
      omega
    obtain ⟨u, hu_erase, hu_not_mem⟩ := Finset.not_subset.mp hnot_sub
    have huv_ne : u ≠ v := (Finset.mem_erase.mp hu_erase).1
    have huv_nadj : ¬ G.Adj u v := fun hadj ↦
      hu_not_mem ((G.mem_neighborFinset v u).mpr hadj.symm)
    have hlt_cm2 := complementarySecondZagrebIndex_lt_sup_edge_of_degree_eq_maxDegree
      G (one_le_maxDegree_of_connected hG.connected (by omega)) huv_ne huv_nadj hv
    have hle_cm2 := hG.le (G ⊔ SimpleGraph.edge u v) (connected_sup_edge hG.connected u v)
    linarith

/-- Order-parameterized form: every connected $cM_2$-maximizer `G` of order `n ≥ 4` satisfies
`G.maxDegree = n - 1`. -/
theorem maxDegree_eq_sub_one_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n)
    (hcard : Fintype.card V = n) (hG : IsConnectedCM2Maximizer G) :
    G.maxDegree = n - 1 := by
  rw [← hcard]; exact maxDegree_eq_card_sub_one_of_isConnectedCM2Maximizer G (by omega) hG

/-- Every vertex in `maxDegreeVerts G` of a connected $cM_2$-maximizer of order `≥ 4` has degree
`Fintype.card V - 1`. -/
theorem degree_eq_card_sub_one_of_mem_maxDegreeVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) {u : V} (hu : u ∈ maxDegreeVerts G) :
    G.degree u = Fintype.card V - 1 :=
  ((mem_maxDegreeVerts_iff G u).mp hu).trans
    (maxDegree_eq_card_sub_one_of_isConnectedCM2Maximizer G hn hG)

end UniversalMaxDegree

/-! ### 3. Positivity, Non-Regularity, and Independent Minimum-Degree Set (Proposition 2) -/

section MinDegreeIndepSet

/-- Every connected $cM_2$-maximizer of order `≥ 3` has strictly positive complementary second
Zagreb index. -/
theorem complementarySecondZagrebIndex_pos_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) :
    0 < complementarySecondZagrebIndex G := by
  let n := Fintype.card V
  have hn1 : 1 ≤ n := by omega
  have hle := hG.le_of_card_eq (splitCliqueIndepJoin n 1)
    (card_verts_splitCliqueIndepJoin hn1) (connected_splitCliqueIndepJoin (le_refl 1))
  have hpos : 0 < complementarySecondZagrebIndex (splitCliqueIndepJoin n 1) := by
    rw [complementarySecondZagrebIndex_splitCliqueIndepJoin hn1]
    simp only [Nat.cast_one, one_pow, one_mul]
    have hsub : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    nlinarith
  exact lt_of_lt_of_le hpos hle

/-- No connected $cM_2$-maximizer of order `≥ 3` is regular. -/
theorem not_isRegular_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) :
    ¬ G.IsRegular := fun hreg ↦ by
  have hpos := complementarySecondZagrebIndex_pos_of_isConnectedCM2Maximizer G hn hG
  rw [complementarySecondZagrebIndex_eq_zero_of_isRegular G hreg] at hpos
  exact lt_irrefl 0 hpos

/-- Every connected $cM_2$-maximizer of order `≥ 3` satisfies `G.minDegree < G.maxDegree`. -/
theorem minDegree_lt_maxDegree_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) :
    G.minDegree < G.maxDegree :=
  lt_of_le_of_ne G.minDegree_le_maxDegree fun heq ↦
    not_isRegular_of_isConnectedCM2Maximizer G hn hG
      (G.isRegular_iff_minDegree_eq_maxDegree.mpr heq)

/-- Every connected $cM_2$-maximizer of order `≥ 4` satisfies `G.minDegree < Fintype.card V - 1`. -/
theorem minDegree_lt_card_sub_one_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) :
    G.minDegree < Fintype.card V - 1 :=
  (minDegree_lt_maxDegree_of_isConnectedCM2Maximizer G (by omega) hG).trans_eq
    (maxDegree_eq_card_sub_one_of_isConnectedCM2Maximizer G hn hG)

/-- Deleting an edge `xy` joining two vertices `x` and `y` of minimum degree $\delta = \delta(G)$
changes $cM_2$ by $2(\delta - 1)(2\delta - 1)$. -/
theorem complementarySecondZagrebIndex_deleteEdges_sub_of_degree_eq_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = G.minDegree)
    (hy : G.degree y = G.minDegree) :
    complementarySecondZagrebIndex (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))) -
        complementarySecondZagrebIndex G =
      2 * ((G.minDegree : ℝ) - 1) * (2 * (G.minDegree : ℝ) - 1) := by
  rw [complementarySecondZagrebIndex_deleteEdges_singleton_sub G hxy,
    sum_erase_sub_sq_of_forall_le G hxy (fun w ↦ hx ▸ G.minDegree_le_degree w),
    sum_erase_sub_sq_of_forall_le G hxy.symm (fun w ↦ hy ▸ G.minDegree_le_degree w),
    hx, hy, sub_self, abs_zero, neg_zero]
  ring

/-- In any connected $cM_2$-maximizer `G` of order `≥ 4`, no two vertices of minimum degree are
adjacent. -/
theorem not_adj_of_degree_eq_minDegree_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) {x y : V}
    (hx : G.degree x = G.minDegree) (hy : G.degree y = G.minDegree) :
    ¬ G.Adj x y := by
  intro hxy; classical
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨w, hw_mem⟩ := maxDegreeVerts_nonempty G
  have hw_deg : G.degree w = Fintype.card V - 1 :=
    degree_eq_card_sub_one_of_mem_maxDegreeVerts G hn hG hw_mem
  have hw_univ : G.IsUniversal w := (G.degree_eq_card_sub_one w).mp hw_deg
  have hmin_lt : G.minDegree < Fintype.card V - 1 :=
    minDegree_lt_card_sub_one_of_isConnectedCM2Maximizer G hn hG
  have hwx : w ≠ x := fun h ↦ by subst h; omega
  have hwy : w ≠ y := fun h ↦ by subst h; omega
  have hδ_two : 2 ≤ G.minDegree :=
    hx ▸ two_le_degree_of_adj_pair hwy.symm hxy (hw_univ hwx).symm
  let G' : SimpleGraph V := G.deleteEdges ({s(x, y)} : Finset (Sym2 V))
  have hG'_conn : G'.Connected := by
    change (G.deleteEdges (({s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V))).Connected
    rw [Finset.coe_singleton]
    exact connected_deleteEdges_singleton_of_isUniversal hw_univ hwx hwy
  have hle := hG.le G' hG'_conn
  have hdiff := complementarySecondZagrebIndex_deleteEdges_sub_of_degree_eq_minDegree G hxy hx hy
  have hδ_real : (2 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hδ_two
  nlinarith

/-- The minimum-degree vertex fiber `degreeFiber G G.minDegree` of any connected $cM_2$-maximizer
of order `≥ 4` is an independent set in `G`. -/
theorem isIndepSet_degreeFiber_minDegree_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) :
    G.IsIndepSet (degreeFiber G G.minDegree : Set V) := by
  intro x hx y hy _
  rw [Finset.mem_coe, mem_degreeFiber_iff] at hx hy
  exact not_adj_of_degree_eq_minDegree_of_isConnectedCM2Maximizer G hn hG hx hy

end MinDegreeIndepSet

/-! ### 4. Upper Bounds on Maximum-Degree Vertices $|M(G)|$ (Proposition 3 and Corollary 1) -/

section MaxDegreeVertsBounds

/-- Whenever `G.maxDegree = Fintype.card V - 1` and `G.minDegree < Fintype.card V - 1`, every
vertex outside `maxDegreeVerts G` is adjacent to all of `maxDegreeVerts G`, so
`#(maxDegreeVerts G) ≤ G.minDegree`. -/
theorem card_maxDegreeVerts_le_minDegree_of_maxDegree_eq_card_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : G.maxDegree = Fintype.card V - 1)
    (hmin_lt : G.minDegree < Fintype.card V - 1) :
    #(maxDegreeVerts G) ≤ G.minDegree := by
  classical
  have : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have := Fintype.card_eq_zero (α := V); omega
  obtain ⟨y, hy⟩ := G.exists_minimal_degree_vertex
  have hsub : maxDegreeVerts G ⊆ G.neighborFinset y := fun u hu ↦ by
    have hu_deg : G.degree u = Fintype.card V - 1 := ((mem_maxDegreeVerts_iff G u).mp hu).trans hmax
    have huy : u ≠ y := fun h ↦ by subst h; omega
    exact (G.mem_neighborFinset y u).mpr (((G.degree_eq_card_sub_one u).mp hu_deg) huy).symm
  exact (Finset.card_le_card hsub).trans_eq ((G.card_neighborFinset_eq_degree y).trans hy.symm)

/-- Perturbation identity for $cM_2$ upon deleting the edge `xy` joining a universal maximum-degree
vertex `x ∈ maxDegreeVerts G` (`G.maxDegree = n - 1`) to a minimum-degree vertex `y`
(`G.degree y = G.minDegree < n - 1`) in an `n`-order graph (`n ≥ 3`):
$cM_2(G - xy) - cM_2(G) = (2k - n)(2n - 3) + (d_y - 1)(2d_y - 1) + d_y^2 - (n - 1)^2$, where
$k = |M(G)|$. -/
theorem complementarySecondZagrebIndex_deleteEdges_sub_of_maxDegree_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hn : 3 ≤ n) (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1) {x y : V}
    (hx : x ∈ maxDegreeVerts G) (hy : G.degree y = G.minDegree)
    (hmin_lt : G.minDegree < n - 1) :
    complementarySecondZagrebIndex (G.deleteEdges ({s(x, y)} : Finset (Sym2 V))) -
        complementarySecondZagrebIndex G =
      (2 * (#(maxDegreeVerts G) : ℝ) - (n : ℝ)) * (2 * (n : ℝ) - 3) +
        ((G.degree y : ℝ) - 1) * (2 * (G.degree y : ℝ) - 1) +
        (G.degree y : ℝ) ^ 2 - ((n : ℝ) - 1) ^ 2 := by
  have hx_deg : G.degree x = n - 1 := ((mem_maxDegreeVerts_iff G x).mp hx).trans hmax
  have hx_univ : G.IsUniversal x :=
    (G.degree_eq_card_sub_one x).mp (hx_deg.trans (congrArg (· - 1) hcard.symm))
  have hxy_ne : x ≠ y := fun h ↦ by subst h; omega
  have hxy : G.Adj x y := hx_univ hxy_ne
  rw [complementarySecondZagrebIndex_deleteEdges_singleton_sub G hxy,
    sum_erase_sub_sq_of_forall_le G hxy.symm (fun w ↦ hy ▸ G.minDegree_le_degree w)]
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hdx_sub : G.degree x - 1 = n - 2 := by omega
  have hterm_xy : -|(G.degree x : ℝ) ^ 2 - (G.degree y : ℝ) ^ 2| =
      (G.degree y : ℝ) ^ 2 - ((n : ℝ) - 1) ^ 2 := by
    have hsq : (G.degree y : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    rw [hx_deg, abs_of_nonneg (sub_nonneg.mpr hsq), Nat.cast_sub hn1, Nat.cast_one]; ring
  let S : Finset V := (G.neighborFinset x).erase y
  have hnx_eq : G.neighborFinset x = Finset.univ.erase x := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.ne.symm, fun hwx ↦ hx_univ hwx.symm⟩
  have hS_card : #S = n - 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
      G.card_neighborFinset_eq_degree, hx_deg]; omega
  let p : V → Prop := fun w ↦ w ∈ maxDegreeVerts G
  have hS_pos_eq : S.filter p = (maxDegreeVerts G).erase x := by
    ext w
    simp only [S, p, hnx_eq, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨⟨_, hwx⟩, hwM⟩ ↦ ⟨hwx, hwM⟩, fun ⟨hwx, hwM⟩ ↦ ⟨⟨?_, hwx⟩, hwM⟩⟩
    intro hwy; subst hwy
    have := ((mem_maxDegreeVerts_iff G w).mp hwM).trans hmax; omega
  have hk_pos : 1 ≤ #(maxDegreeVerts G) := Finset.one_le_card.mpr ⟨x, hx⟩
  have hsum_x : ∑ w ∈ S,
      (|((G.degree x - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
        |(G.degree x : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|) =
      (2 * (#(maxDegreeVerts G) : ℝ) - (n : ℝ)) * (2 * (n : ℝ) - 3) := by
    rw [← Finset.sum_filter_add_sum_filter_not S p]
    have hpos_sum : ∀ w ∈ S.filter p,
        |((G.degree x - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
          |(G.degree x : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| =
        2 * (n : ℝ) - 3 := fun w hw ↦ by
      have hdw : G.degree w = n - 1 :=
        ((mem_maxDegreeVerts_iff G w).mp (Finset.mem_filter.mp hw).2).trans hmax
      have hsq : ((n - 2 : ℕ) : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left (by omega) 2
      rw [hdx_sub, hx_deg, hdw, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq),
        sub_self, abs_zero, sub_zero, Nat.cast_sub hn1, Nat.cast_sub hn2]; push_cast; ring
    have hneg_sum : ∀ w ∈ S.filter (fun w ↦ ¬ p w),
        |((G.degree x - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
          |(G.degree x : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| =
        3 - 2 * (n : ℝ) := fun w hw ↦ by
      have hnotM : w ∉ maxDegreeVerts G := (Finset.mem_filter.mp hw).2
      have hne_max : G.degree w ≠ n - 1 := fun heq ↦
        hnotM ((mem_maxDegreeVerts_iff G w).mpr (heq.trans hmax.symm))
      have hle_max : G.degree w ≤ n - 1 := hmax ▸ G.degree_le_maxDegree w
      have hsq₁ : (G.degree w : ℝ) ^ 2 ≤ ((n - 2 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left (by omega : G.degree w ≤ n - 2) 2
      have hsq₂ : (G.degree w : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left hle_max 2
      rw [hdx_sub, hx_deg, abs_of_nonneg (sub_nonneg.mpr hsq₁),
        abs_of_nonneg (sub_nonneg.mpr hsq₂), Nat.cast_sub hn1, Nat.cast_sub hn2]; push_cast; ring
    have hcards : (#(S.filter p) : ℝ) + (#(S.filter (fun w ↦ ¬ p w)) : ℝ) = (n : ℝ) - 2 := by
      have h1 := Finset.sum_filter_add_sum_filter_not S p (fun _ ↦ (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hS_card, Nat.cast_sub hn2] at h1
      simpa using h1
    have hpos_card : (#(S.filter p) : ℝ) = (#(maxDegreeVerts G) : ℝ) - 1 := by
      rw [hS_pos_eq, Finset.card_erase_of_mem hx, Nat.cast_sub hk_pos, Nat.cast_one]
    have hneg_card :
        (#(S.filter (fun w ↦ ¬ p w)) : ℝ) = (n : ℝ) - (#(maxDegreeVerts G) : ℝ) - 1 := by linarith
    rw [Finset.sum_congr rfl hpos_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl hneg_sum, Finset.sum_const, nsmul_eq_mul, hpos_card, hneg_card]
    ring
  change -|(G.degree x : ℝ) ^ 2 - (G.degree y : ℝ) ^ 2| +
    (∑ w ∈ S, (|((G.degree x - 1 : ℕ) : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2| -
      |(G.degree x : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2|)) +
    ((G.degree y : ℝ) - 1) * (2 * (G.degree y : ℝ) - 1) = _
  rw [hterm_xy, hsum_x]; ring

/-- Quadratic inequality $3k^2 + (4n - 9)k - 3n^2 + 5n \le 0$ in `ℝ` for $k = |M(G)|$ in any
connected $cM_2$-maximizer `G` of order `n ≥ 4`. -/
theorem three_mul_sq_card_maxDegreeVerts_le_zero_of_isConnectedCM2Maximizer
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n)
    (hcard : Fintype.card V = n) (hG : IsConnectedCM2Maximizer G) :
    3 * (#(maxDegreeVerts G) : ℝ) ^ 2 + (4 * (n : ℝ) - 9) * (#(maxDegreeVerts G) : ℝ) -
      3 * (n : ℝ) ^ 2 + 5 * (n : ℝ) ≤ 0 := by
  classical
  have : Nonempty V := hG.connected.nonempty
  let k := #(maxDegreeVerts G)
  have hk_pos : 1 ≤ k := one_le_card_maxDegreeVerts G
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le hk_pos with hk1 | hk2
  · have hk_real : (k : ℝ) = 1 := by exact_mod_cast hk1.symm
    change 3 * (k : ℝ) ^ 2 + (4 * (n : ℝ) - 9) * (k : ℝ) - 3 * (n : ℝ) ^ 2 + 5 * (n : ℝ) ≤ 0
    rw [hk_real]; nlinarith
  · have hmax : G.maxDegree = n - 1 :=
      maxDegree_eq_sub_one_of_isConnectedCM2Maximizer G hn hcard hG
    have hmin_lt : G.minDegree < n - 1 := by
      have hlt := minDegree_lt_card_sub_one_of_isConnectedCM2Maximizer G (by omega) hG
      rwa [hcard] at hlt
    obtain ⟨x, hx⟩ := maxDegreeVerts_nonempty G
    obtain ⟨y, hy_eq⟩ := G.exists_minimal_degree_vertex
    have hy : G.degree y = G.minDegree := hy_eq.symm
    have herase_pos : 0 < #((maxDegreeVerts G).erase x) := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨z, hz_erase⟩ := Finset.card_pos.mp herase_pos
    have hzx : z ≠ x := (Finset.mem_erase.mp hz_erase).1
    have hz_deg : G.degree z = Fintype.card V - 1 :=
      degree_eq_card_sub_one_of_mem_maxDegreeVerts G (by omega) hG (Finset.mem_erase.mp hz_erase).2
    have hz_univ : G.IsUniversal z := (G.degree_eq_card_sub_one z).mp hz_deg
    have hzy : z ≠ y := fun h ↦ by subst h; omega
    let G' : SimpleGraph V := G.deleteEdges ({s(x, y)} : Finset (Sym2 V))
    have hG'_conn : G'.Connected := by
      change (G.deleteEdges (({s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V))).Connected
      rw [Finset.coe_singleton]
      exact connected_deleteEdges_singleton_of_isUniversal hz_univ hzx hzy
    have hle_cm2 := hG.le G' hG'_conn
    have hdiff := complementarySecondZagrebIndex_deleteEdges_sub_of_maxDegree_eq
      G (by omega) hcard hmax hx hy hmin_lt
    have hk_le_dy : k ≤ G.degree y := hy ▸
      card_maxDegreeVerts_le_minDegree_of_maxDegree_eq_card_sub_one G
        (hmax.trans (congrArg (· - 1) hcard.symm)) (by omega)
    have hk_le_dy_real : (k : ℝ) ≤ (G.degree y : ℝ) := by exact_mod_cast hk_le_dy
    have hk_ge_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    change 3 * (k : ℝ) ^ 2 + (4 * (n : ℝ) - 9) * (k : ℝ) - 3 * (n : ℝ) ^ 2 + 5 * (n : ℝ) ≤ 0
    nlinarith

/-- Integer-valued quadratic inequality $3k^2 + (4n - 9)k - 3n^2 + 5n \le 0$ for $k = |M(G)|$ in
any connected $cM_2$-maximizer `G` of order `n ≥ 4`. -/
theorem three_mul_sq_card_maxDegreeVerts_int_le_zero_of_isConnectedCM2Maximizer
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n)
    (hcard : Fintype.card V = n) (hG : IsConnectedCM2Maximizer G) :
    3 * (#(maxDegreeVerts G) : ℤ) ^ 2 + (4 * (n : ℤ) - 9) * (#(maxDegreeVerts G) : ℤ) -
      3 * (n : ℤ) ^ 2 + 5 * (n : ℤ) ≤ 0 := by
  exact_mod_cast three_mul_sq_card_maxDegreeVerts_le_zero_of_isConnectedCM2Maximizer G hn hcard hG

/-- Strict positivity $52n^2 - 132n + 81 > 0$ of the quadratic discriminant expression for all
$n \ge 4$ (guarding `Real.sqrt` strictly away from nonpositive inputs). -/
theorem discriminant_maxDegreeVerts_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < 52 * (n : ℝ) ^ 2 - 132 * (n : ℝ) + 81 := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- For every connected $cM_2$-maximizer `G` of order `n ≥ 4`, the number of maximum-degree
vertices satisfies
$|M(G)| \le -\frac{2}{3}n + \frac{3}{2} + \frac{1}{6}\sqrt{52n^2 - 132n + 81}$. -/
theorem card_maxDegreeVerts_le_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n)
    (hcard : Fintype.card V = n) (hG : IsConnectedCM2Maximizer G) :
    (#(maxDegreeVerts G) : ℝ) ≤
      -(2 / 3 : ℝ) * (n : ℝ) + 3 / 2 +
        (1 / 6 : ℝ) * Real.sqrt (52 * (n : ℝ) ^ 2 - 132 * (n : ℝ) + 81) := by
  have hquad := three_mul_sq_card_maxDegreeVerts_le_zero_of_isConnectedCM2Maximizer G hn hcard hG
  let D : ℝ := 52 * (n : ℝ) ^ 2 - 132 * (n : ℝ) + 81
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt (discriminant_maxDegreeVerts_pos hn))
  have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_nonneg : (0 : ℝ) ≤ (#(maxDegreeVerts G) : ℝ) := Nat.cast_nonneg _
  let A : ℝ := (#(maxDegreeVerts G) : ℝ) + (2 / 3 : ℝ) * (n : ℝ) - 3 / 2 +
    (1 / 6 : ℝ) * Real.sqrt D
  let B : ℝ := (#(maxDegreeVerts G) : ℝ) + (2 / 3 : ℝ) * (n : ℝ) - 3 / 2 -
    (1 / 6 : ℝ) * Real.sqrt D
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hprod : 3 * A * B =
      3 * (#(maxDegreeVerts G) : ℝ) ^ 2 + (4 * (n : ℝ) - 9) * (#(maxDegreeVerts G) : ℝ) -
        3 * (n : ℝ) ^ 2 + 5 * (n : ℝ) := by dsimp only [A, B, D] at hsq ⊢; nlinarith [hsq]
  have hB_le : B ≤ 0 := by nlinarith
  dsimp only [B, D] at hB_le; linarith

/-- Unparameterized form of the radical upper bound on `#(maxDegreeVerts G)` in terms of
`Fintype.card V` (`4 ≤ Fintype.card V`). -/
theorem card_maxDegreeVerts_le_of_isConnectedCM2Maximizer_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) :
    (#(maxDegreeVerts G) : ℝ) ≤
      -(2 / 3 : ℝ) * (Fintype.card V : ℝ) + 3 / 2 +
        (1 / 6 : ℝ) * Real.sqrt (52 * (Fintype.card V : ℝ) ^ 2 -
          132 * (Fintype.card V : ℝ) + 81) :=
  card_maxDegreeVerts_le_of_isConnectedCM2Maximizer G hn rfl hG

/-- For every integer `n ≥ 4`,
$-\frac{2}{3}n + \frac{3}{2} + \frac{1}{6}\sqrt{52n^2 - 132n + 81} < \frac{5352}{10000}n$. -/
theorem maxDegreeVerts_upper_bound_lt_rational {n : ℕ} (hn : 4 ≤ n) :
    -(2 / 3 : ℝ) * (n : ℝ) + 3 / 2 +
      (1 / 6 : ℝ) * Real.sqrt (52 * (n : ℝ) ^ 2 - 132 * (n : ℝ) + 81) <
    (5352 / 10000 : ℝ) * (n : ℝ) := by
  have hx : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let D : ℝ := 52 * (n : ℝ) ^ 2 - 132 * (n : ℝ) + 81
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt (discriminant_maxDegreeVerts_pos hn))
  have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  let R : ℝ := (72112 / 10000 : ℝ) * (n : ℝ) - 9
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hsq_lt : Real.sqrt D ^ 2 < R ^ 2 := by rw [hsq]; dsimp only [D, R]; nlinarith
  have hsqrt_lt : Real.sqrt D < R := by
    by_contra hge; have := not_lt.mp hge; nlinarith
  dsimp only [R, D] at hsqrt_lt; linarith

/-- For every connected $cM_2$-maximizer `G` of order `n ≥ 4`, the number of maximum-degree
vertices satisfies $|M(G)| < \frac{5352}{10000}n$. -/
theorem card_maxDegreeVerts_lt_mul_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n)
    (hcard : Fintype.card V = n) (hG : IsConnectedCM2Maximizer G) :
    (#(maxDegreeVerts G) : ℝ) < (5352 / 10000 : ℝ) * (n : ℝ) :=
  (card_maxDegreeVerts_le_of_isConnectedCM2Maximizer G hn hcard hG).trans_lt
    (maxDegreeVerts_upper_bound_lt_rational hn)

/-- Unparameterized form of the linear upper bound `#(maxDegreeVerts G) < (5352 / 10000) * |V|`
for `4 ≤ Fintype.card V`. -/
theorem card_maxDegreeVerts_lt_mul_card_of_isConnectedCM2Maximizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hG : IsConnectedCM2Maximizer G) :
    (#(maxDegreeVerts G) : ℝ) < (5352 / 10000 : ℝ) * (Fintype.card V : ℝ) :=
  card_maxDegreeVerts_lt_mul_of_isConnectedCM2Maximizer G hn rfl hG

end MaxDegreeVertsBounds

/-! ### 5. Concrete Order-`4` Non-Vacuity Witness (`splitCliqueIndepJoin 4 1`) -/

section OrderFourWitness

/-- Every connected graph of order `4` has complementary second Zagreb index at most `24`. -/
theorem complementarySecondZagrebIndex_le_twenty_four_of_connected_card_four
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : Fintype.card V = 4) (hH : H.Connected) :
    complementarySecondZagrebIndex H ≤ 24 := by
  classical
  have : Nonempty V := hH.nonempty
  have hdeg_pos : ∀ u : V, 1 ≤ H.degree u := one_le_degree_of_connected hH (by omega)
  have hdeg_le_three : ∀ u : V, H.degree u ≤ 3 := fun u ↦ by
    have := H.degree_lt_card_verts u; omega
  rcases lt_or_eq_of_le (H.maxDegree_le_of_forall_degree_le 3 hdeg_le_three) with hmax_lt | hmax_eq
  · rw [complementarySecondZagrebIndex_eq_sum_edgeFinset]
    let wH : Sym2 V → ℝ := Sym2.lift
      ⟨fun u v ↦ |(H.degree u : ℝ) ^ 2 - (H.degree v : ℝ) ^ 2|, fun _ _ ↦ abs_sub_comm _ _⟩
    change ∑ e ∈ H.edgeFinset, wH e ≤ 24
    have hedge_le : ∀ e ∈ H.edgeFinset, wH e ≤ 3 := fun e _ ↦ by
      induction e using Sym2.ind with | _ u v =>
        have hu1 : (1 : ℝ) ≤ (H.degree u : ℝ) := by exact_mod_cast hdeg_pos u
        have hu2 : (H.degree u : ℝ) ≤ 2 := by
          exact_mod_cast (H.degree_le_maxDegree u).trans (by omega : H.maxDegree ≤ 2)
        have hv1 : (1 : ℝ) ≤ (H.degree v : ℝ) := by exact_mod_cast hdeg_pos v
        have hv2 : (H.degree v : ℝ) ≤ 2 := by
          exact_mod_cast (H.degree_le_maxDegree v).trans (by omega : H.maxDegree ≤ 2)
        change |(H.degree u : ℝ) ^ 2 - (H.degree v : ℝ) ^ 2| ≤ 3
        rw [abs_le]; constructor <;> nlinarith
    have hcard_edges : (#H.edgeFinset : ℝ) ≤ 6 := by
      have h := H.card_edgeFinset_le_card_choose_two; rw [hcard] at h
      exact_mod_cast h.trans (by decide : (4 : ℕ).choose 2 ≤ 6)
    have hsum : ∑ e ∈ H.edgeFinset, wH e ≤ (#H.edgeFinset : ℝ) * 3 :=
      (Finset.sum_le_sum hedge_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    linarith
  · by_cases hex1 : ∃ v₀ : V, H.degree v₀ = 1
    · obtain ⟨v₀, hv₀⟩ := hex1
      obtain ⟨x, hx_mem⟩ := maxDegreeVerts_nonempty H
      have hx_deg : H.degree x = 3 := ((mem_maxDegreeVerts_iff H x).mp hx_mem).trans hmax_eq
      have hx_univ : H.IsUniversal x := (H.degree_eq_card_sub_one x).mp (by omega)
      have hother_le_two : ∀ u : V, u ≠ x → H.degree u ≤ 2 := fun u hux ↦ by
        by_contra hgt
        have hu3 : H.degree u = 3 := by have := hdeg_le_three u; omega
        have hu_univ : H.IsUniversal u := (H.degree_eq_card_sub_one u).mp (by omega)
        have hv₀x : v₀ ≠ x := fun h ↦ by subst h; omega
        have hv₀u : v₀ ≠ u := fun h ↦ by subst h; omega
        have := two_le_degree_of_adj_pair hux.symm (hx_univ hv₀x.symm).symm (hu_univ hv₀u.symm).symm
        omega
      let fx : V ↪ Sym2 V := ⟨fun u ↦ s(x, u), sym2_mk_left_injective x⟩
      let Ex : Finset (Sym2 V) := (H.neighborFinset x).map fx
      have hEx_sub : Ex ⊆ H.edgeFinset := fun e he ↦ by
        rcases Finset.mem_map.mp he with ⟨u, hu, rfl⟩
        exact H.mem_edgeFinset.mpr ((H.mem_neighborFinset x u).mp hu)
      let wH : Sym2 V → ℝ := Sym2.lift
        ⟨fun u v ↦ |(H.degree u : ℝ) ^ 2 - (H.degree v : ℝ) ^ 2|, fun _ _ ↦ abs_sub_comm _ _⟩
      rw [complementarySecondZagrebIndex_eq_sum_edgeFinset]
      change ∑ e ∈ H.edgeFinset, wH e ≤ 24
      have hrest : ∑ e ∈ H.edgeFinset, wH e = ∑ e ∈ Ex, wH e := by
        symm
        refine Finset.sum_subset hEx_sub fun e he hnot ↦ ?_
        induction e using Sym2.ind with | _ a b =>
          have hab : H.Adj a b := H.mem_edgeFinset.mp he
          have hax : a ≠ x := fun h ↦ by
            subst h
            exact hnot (Finset.mem_map.mpr ⟨b, (H.mem_neighborFinset a b).mpr hab, rfl⟩)
          have hbx : b ≠ x := fun h ↦ by
            subst h
            exact hnot (Finset.mem_map.mpr ⟨a, (H.mem_neighborFinset b a).mpr hab.symm,
              Sym2.eq_swap⟩)
          have ha_two : 2 ≤ H.degree a :=
            two_le_degree_of_adj_pair hbx.symm (hx_univ hax.symm).symm hab
          have hb_two : 2 ≤ H.degree b :=
            two_le_degree_of_adj_pair hax.symm (hx_univ hbx.symm).symm hab.symm
          have ha2 : H.degree a = 2 := le_antisymm (hother_le_two a hax) ha_two
          have hb2 : H.degree b = 2 := le_antisymm (hother_le_two b hbx) hb_two
          change |(H.degree a : ℝ) ^ 2 - (H.degree b : ℝ) ^ 2| = 0
          rw [ha2, hb2, sub_self, abs_zero]
      rw [hrest, Finset.sum_map]
      have hle_eight : ∀ u ∈ H.neighborFinset x, wH (fx u) ≤ 8 := fun u _ ↦ by
        have hu1 : (1 : ℝ) ≤ (H.degree u : ℝ) := by exact_mod_cast hdeg_pos u
        have hu3 : (H.degree u : ℝ) ≤ 3 := by exact_mod_cast hdeg_le_three u
        change |(H.degree x : ℝ) ^ 2 - (H.degree u : ℝ) ^ 2| ≤ 8
        rw [hx_deg, abs_le]; push_cast; constructor <;> nlinarith
      have hcard_Ex : #(H.neighborFinset x) = 3 :=
        (H.card_neighborFinset_eq_degree x).trans hx_deg
      refine (Finset.sum_le_sum hle_eight).trans ?_
      rw [Finset.sum_const, hcard_Ex, nsmul_eq_mul]; norm_num
    · have hge_two : ∀ u : V, 2 ≤ H.degree u := fun u ↦ by
        have hne1 : H.degree u ≠ 1 := fun h1 ↦ hex1 ⟨u, h1⟩
        have := hdeg_pos u; omega
      by_cases hex2 : ∃ u : V, H.degree u = 2
      · obtain ⟨u₂, hu₂⟩ := hex2
        obtain ⟨u₃, hu₃_mem⟩ := maxDegreeVerts_nonempty H
        have hu₃ : H.degree u₃ = 3 := ((mem_maxDegreeVerts_iff H u₃).mp hu₃_mem).trans hmax_eq
        have hset : H.degreeFinset = {2, 3} := by
          ext d
          simp only [H.mem_degreeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hd ↦ ?_⟩
          · have := hge_two u; have := hdeg_le_three u; omega
          · rcases hd with rfl | rfl
            · exact ⟨u₂, hu₂⟩
            · exact ⟨u₃, hu₃⟩
        have hne23 : (2 : ℕ) ≠ 3 := by omega
        rw [complementarySecondZagrebIndex_eq_of_degreeFinset_pair H (by omega : 2 < 3) hset]
        have hsum_fib := sum_degreeFinset_card_degreeFiber H
        rw [hset, Finset.sum_pair hne23, hcard] at hsum_fib
        have hfib_real : (#(degreeFiber H 2) : ℝ) + (#(degreeFiber H 3) : ℝ) = 4 := by
          exact_mod_cast hsum_fib
        have hinter_real : (interFiberEdgeCount H 2 3 : ℝ) ≤
            (#(degreeFiber H 2) : ℝ) * (#(degreeFiber H 3) : ℝ) := by
          exact_mod_cast interFiberEdgeCount_le_mul_card_degreeFiber H hne23
        have hinter_le : (interFiberEdgeCount H 2 3 : ℝ) ≤ 4 := by
          nlinarith [sq_nonneg ((#(degreeFiber H 2) : ℝ) - (#(degreeFiber H 3) : ℝ))]
        norm_num; linarith
      · have hreg : H.IsRegularOfDegree 3 := fun u ↦ by
          have hne2 : H.degree u ≠ 2 := fun h2 ↦ hex2 ⟨u, h2⟩
          have := hge_two u; have := hdeg_le_three u; omega
        rw [complementarySecondZagrebIndex_eq_zero_of_isRegularOfDegree H hreg]; norm_num

/-- Concrete non-vacuity theorem: the order-`4` star split join $K_1 + \overline{K}_3$
(`splitCliqueIndepJoin 4 1`, with $cM_2 = 24$) is a connected $cM_2$-maximizer. -/
theorem isConnectedCM2Maximizer_splitCliqueIndepJoin_four_one :
    IsConnectedCM2Maximizer (splitCliqueIndepJoin 4 1) := by
  have h14 : 1 ≤ 4 := by omega
  have hcard : Fintype.card (Fin 1 ⊕ Fin (4 - 1)) = 4 := card_verts_splitCliqueIndepJoin h14
  refine ⟨connected_splitCliqueIndepJoin (le_refl 1), fun H _ hH ↦ ?_⟩
  have hval : complementarySecondZagrebIndex (splitCliqueIndepJoin 4 1) = 24 := by
    rw [complementarySecondZagrebIndex_splitCliqueIndepJoin h14]; norm_num
  rw [hval]
  exact complementarySecondZagrebIndex_le_twenty_four_of_connected_card_four H hcard hH

/-- Joint witness instantiating all general extremal conclusions on the concrete connected
$cM_2$-maximizer `splitCliqueIndepJoin 4 1` of order `4`. -/
theorem splitCliqueIndepJoin_four_one_extremal_witness :
    let G := splitCliqueIndepJoin 4 1
    Fintype.card (Fin 1 ⊕ Fin (4 - 1)) = 4 ∧
      IsConnectedCM2Maximizer G ∧
      complementarySecondZagrebIndex G = 24 ∧
      G.maxDegree = 3 ∧
      G.IsIndepSet (degreeFiber G G.minDegree : Set (Fin 1 ⊕ Fin (4 - 1))) ∧
      (#(maxDegreeVerts G) : ℝ) < (5352 / 10000 : ℝ) * (4 : ℝ) := by
  let G := splitCliqueIndepJoin 4 1
  have h14 : 1 ≤ 4 := by omega
  have hcard : Fintype.card (Fin 1 ⊕ Fin (4 - 1)) = 4 := card_verts_splitCliqueIndepJoin h14
  have hmax : IsConnectedCM2Maximizer G := isConnectedCM2Maximizer_splitCliqueIndepJoin_four_one
  have hval : complementarySecondZagrebIndex G = 24 := by
    rw [complementarySecondZagrebIndex_splitCliqueIndepJoin h14]; norm_num
  refine ⟨hcard, hmax, hval,
    maxDegree_eq_sub_one_of_isConnectedCM2Maximizer G (le_refl 4) hcard hmax,
    isIndepSet_degreeFiber_minDegree_of_isConnectedCM2Maximizer G (by omega) hmax,
    card_maxDegreeVerts_lt_mul_of_isConnectedCM2Maximizer G (le_refl 4) hcard hmax⟩

end OrderFourWitness

end Papers.arxiv_2501_01295
