module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.DegreeCritical
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Core Definitions for Leaf-to-Leaf Paths and Cycles in Degree-Critical Graphs

Shared canonical definitions, API lemmas, isomorphism invariance results, and concrete witnesses
for Di Braccio, Katsamaktsis, Ma, Malekshahian, and Zhao, *Leaf-to-leaf paths and cycles in
degree-critical graphs* (arXiv:2504.11656):

1. **Tree leaves (`treeLeaves`)**: vertices of degree at most `1`, coinciding with
   `SimpleGraph.leaves` on every tree on at least two vertices and containing the unique vertex of
   a one-vertex tree.
2. **1--3 trees (`IsOneThreeTree`)**: finite trees whose vertices have degree `1` or `3`, with
   `2 * (treeLeaves G).card = Fintype.card V + 2`, even order, and `G.maxDegree ≤ 3`.
3. **Leaf-to-leaf and witnessed path lengths (`leafToLeafPathLengths`,
   `leafToLeafPathLengthsIn`, `leafToLeafPathLengthsPosIn`, `witnessedPathLengths`,
   `witnessedPathLengthsIn`)**: finsets of simple path lengths between tree leaves, distance
   characterization on trees, and isomorphism invariance.
4. **Ordered and `k`-ordered graphs (`forwardNeighbors`, `backwardNeighbors`, `forwardDeg`,
   `backwardDeg`, `IsKOrdered`)**: forward/backward neighborhoods and degrees under a vertex
   ordering `X : Fin (Fintype.card V) ≃ V`, edge-sum identity, and the `k`-ordered property
   (complementing `SimpleGraph.cycleLengths` and `SimpleGraph.IsDegreeCritical` imported from
   `PaperLib.Combinatorics.SimpleGraph.DegreeCritical`).
5. **Concrete witnesses**: `pathGraph 2`, `starGraph (none : Option (Fin 3))`, and
   `(⊤ : SimpleGraph (Fin (k + 1)))` for `3 ≤ k`.

## Main declarations

- `treeLeaves`, `treeLeaves_def`, `mem_treeLeaves_iff`, `treeLeaves_eq_leaves_of_two_le_card`,
  `card_treeLeaves_eq_one_of_card_eq_one`, `nonempty_treeLeaves_of_isTree`,
  `iso_mem_treeLeaves_iff`, `iso_card_treeLeaves_eq`
- `IsOneThreeTree`, `isOneThreeTree_def`, `isOneThreeTree_iff`, `IsOneThreeTree.isTree`,
  `IsOneThreeTree.degree_eq_one_or_three`, `IsOneThreeTree.two_le_card`,
  `IsOneThreeTree.treeLeaves_eq_leaves`, `IsOneThreeTree.two_mul_card_treeLeaves_eq_card_add_two`,
  `IsOneThreeTree.even_card`, `IsOneThreeTree.degree_le_three`,
  `IsOneThreeTree.maxDegree_le_three`, `IsOneThreeTree.degree_ne_two`, `iso_isOneThreeTree_iff`
- `leafToLeafPathLengths`, `leafToLeafPathLengthsIn`, `leafToLeafPathLengthsPosIn`,
  `witnessedPathLengths`, `witnessedPathLengthsIn`, `mem_leafToLeafPathLengths_iff`,
  `mem_leafToLeafPathLengths_iff_dist`, `mem_witnessedPathLengths_iff`,
  `mem_witnessedPathLengths_iff_dist`, `mem_leafToLeafPathLengthsIn_iff`,
  `mem_leafToLeafPathLengthsPosIn_iff`, `mem_witnessedPathLengthsIn_iff`,
  `witnessedPathLengths_subset_leafToLeafPathLengths`,
  `witnessedPathLengthsIn_subset_leafToLeafPathLengthsIn`,
  `zero_mem_witnessedPathLengths`, `zero_mem_leafToLeafPathLengths`,
  `iso_leafToLeafPathLengths_eq`, `iso_leafToLeafPathLengthsIn_eq`,
  `iso_leafToLeafPathLengthsPosIn_eq`, `iso_witnessedPathLengths_eq`,
  `iso_witnessedPathLengthsIn_eq`
- `forwardNeighbors`, `backwardNeighbors`, `forwardDeg`, `backwardDeg`,
  `mem_forwardNeighbors_iff`, `mem_backwardNeighbors_iff`,
  `forwardDeg_add_backwardDeg_eq_degree`, `sum_forwardDeg_eq_card_edgeFinset`,
  `forwardDeg_le_sub`, `forwardDeg_last`, `backwardDeg_zero`, `IsKOrdered`, `isKOrdered_def`,
  `IsKOrdered.two_le_card`, `IsKOrdered.adj_penultimate_last`,
  `IsKOrdered.forwardDeg_ge_one_of_lt_last`, `IsKOrdered.forwardDeg_le`
- `isOneThreeTree_pathGraph_two`, `isOneThreeTree_starGraph_three`,
  `card_treeLeaves_starGraph_three`, `leafToLeafPathLengths_starGraph_three`,
  `isKOrdered_completeGraph`

## Source correspondence

Corresponds to the core definitions in `main.tex`
(arXiv:2504.11656):
- Introduction and Notation (Section 1): tree leaf sets `L(T)` (including the single-vertex tree
  convention), 1--3 trees, leaf-to-leaf path lengths, and witnessed path lengths.
- Cycles in degree `k`-critical graphs (`sect:cycles`): forward/backward neighborhoods and
  degrees `N_X^+(x_i)`, `N_X^-(x_i)`, `d_X^+(x_i)`, `d_X^-(x_i)`, and `k`-ordered graphs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11656

open SimpleGraph

/-! ### 1. Tree Leaves -/

section TreeLeaves

variable {V : Type*}

/-- The finset of tree leaves of a finite simple graph `G` (vertices of degree at most `1`). On
any tree with at least two vertices this agrees with `SimpleGraph.leaves`, while on a one-vertex
tree it contains the unique vertex. -/
def treeLeaves (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v ≤ 1

theorem treeLeaves_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (treeLeaves G) = Finset.univ.filter fun v ↦ G.degree v ≤ 1 := by rfl

section TreeLeavesBasic

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

@[simp, grind =]
theorem mem_treeLeaves_iff {v : V} : v ∈ (treeLeaves G) ↔ G.degree v ≤ 1 := by simp [treeLeaves]

/-- On a finite tree with at least two vertices, `(treeLeaves G)` coincides with `G.leaves`. -/
theorem treeLeaves_eq_leaves_of_two_le_card (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (treeLeaves G) = G.leaves := by
  ext v; rw [mem_treeLeaves_iff, mem_leaves_iff]; have hdeg := hT.one_le_degree hcard v; omega

/-- On a one-vertex graph, `(treeLeaves G)` has cardinality `1`. -/
theorem card_treeLeaves_eq_one_of_card_eq_one (hcard : Fintype.card V = 1) :
    (treeLeaves G).card = 1 := by
  have huniv : (treeLeaves G) = Finset.univ := by
    ext v; have hlt := G.degree_lt_card_verts v
    simp only [mem_treeLeaves_iff, Finset.mem_univ, iff_true]; omega
  rw [huniv, Finset.card_univ, hcard]

/-- Every finite tree has at least one tree leaf. -/
theorem nonempty_treeLeaves_of_isTree (hT : G.IsTree) : (treeLeaves G).Nonempty := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  by_cases h1 : Fintype.card V = 1
  · exact Finset.card_pos.mp (by rw [card_treeLeaves_eq_one_of_card_eq_one h1]; omega)
  · have h2 : 2 ≤ Fintype.card V := by omega
    rw [treeLeaves_eq_leaves_of_two_le_card hT h2]
    exact Finset.card_pos.mp (by have := hT.two_le_card_leaves h2; omega)

end TreeLeavesBasic

section TreeLeavesIso

variable {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem iso_mem_treeLeaves_iff (e : G ≃g H) {v : V} :
    e v ∈ treeLeaves H ↔ v ∈ treeLeaves G := by
  simp [e.degree_eq]

/-- Graph isomorphisms preserve the number of tree leaves. -/
theorem iso_card_treeLeaves_eq (e : G ≃g H) : (treeLeaves G).card = (treeLeaves H).card :=
  Finset.card_bij (fun v _ ↦ e v) (fun _ hv ↦ (iso_mem_treeLeaves_iff e).mpr hv)
    (fun _ _ _ _ h ↦ e.injective h) fun w hw ↦
      ⟨e.symm w, (iso_mem_treeLeaves_iff e).mp (by simpa using hw), e.apply_symm_apply w⟩

end TreeLeavesIso

end TreeLeaves

/-! ### 2. 1--3 Trees -/

section OneThreeTrees

variable {V : Type*}

/-- A finite simple graph `G` is a *1--3 tree* if it is a tree in which every vertex has degree
either `1` or `3`. -/
def IsOneThreeTree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.IsTree ∧ ∀ v : V, G.degree v = 1 ∨ G.degree v = 3

theorem isOneThreeTree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsOneThreeTree G ↔ G.IsTree ∧ ∀ v : V, G.degree v = 1 ∨ G.degree v = 3 := Iff.rfl

section OneThreeTreesBasic

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

@[simp, grind =]
theorem isOneThreeTree_iff :
    IsOneThreeTree G ↔ G.IsTree ∧ ∀ v : V, G.degree v = 1 ∨ G.degree v = 3 := Iff.rfl

/-- Every 1--3 tree is a tree. -/
theorem IsOneThreeTree.isTree (h : IsOneThreeTree G) : G.IsTree := h.1

/-- Every vertex of a 1--3 tree has degree `1` or `3`. -/
theorem IsOneThreeTree.degree_eq_one_or_three (h : IsOneThreeTree G) (v : V) :
    G.degree v = 1 ∨ G.degree v = 3 := h.2 v

/-- Every 1--3 tree has at least two vertices. -/
theorem IsOneThreeTree.two_le_card (h : IsOneThreeTree G) : 2 ≤ Fintype.card V := by
  obtain ⟨v⟩ := h.isTree.connected.nonempty
  have hlt := G.degree_lt_card_verts v
  rcases h.degree_eq_one_or_three v with hv | hv <;> omega

/-- On a 1--3 tree, `(treeLeaves G)` coincides with `G.leaves`. -/
theorem IsOneThreeTree.treeLeaves_eq_leaves (h : IsOneThreeTree G) : (treeLeaves G) = G.leaves :=
  treeLeaves_eq_leaves_of_two_le_card h.isTree h.two_le_card

/-- In a 1--3 tree on `n` vertices, twice the number of leaves equals `n + 2`. -/
theorem IsOneThreeTree.two_mul_card_treeLeaves_eq_card_add_two (h : IsOneThreeTree G) :
    2 * (treeLeaves G).card = Fintype.card V + 2 := by
  have hsum_edges : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hedge_card : G.edgeFinset.card + 1 = Fintype.card V := h.isTree.card_edgeFinset
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
    (fun v ↦ G.degree v ≤ 1) (fun v ↦ G.degree v)
  have hcard_split :
      (treeLeaves G).card + (Finset.univ.filter fun v ↦ ¬G.degree v ≤ 1).card = Fintype.card V := by
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun v ↦ G.degree v ≤ 1) (fun _ ↦ (1 : ℕ))
    simpa [treeLeaves_def] using hs
  have hsum_one :
      (∑ v ∈ Finset.univ.filter fun v ↦ G.degree v ≤ 1, G.degree v) = (treeLeaves G).card := by
    calc (∑ v ∈ Finset.univ.filter fun v ↦ G.degree v ≤ 1, G.degree v)
        = ∑ _v ∈ Finset.univ.filter fun v ↦ G.degree v ≤ 1, 1 :=
            Finset.sum_congr rfl fun v hv ↦ by
              have hle := (Finset.mem_filter.mp hv).2
              rcases h.degree_eq_one_or_three v with hdeg | hdeg <;> omega
      _ = (treeLeaves G).card := by simp [treeLeaves_def]
  have hsum_three :
      (∑ v ∈ Finset.univ.filter fun v ↦ ¬G.degree v ≤ 1, G.degree v) =
        3 * (Finset.univ.filter fun v ↦ ¬G.degree v ≤ 1).card := by
    calc (∑ v ∈ Finset.univ.filter fun v ↦ ¬G.degree v ≤ 1, G.degree v)
        = ∑ _v ∈ Finset.univ.filter fun v ↦ ¬G.degree v ≤ 1, 3 :=
            Finset.sum_congr rfl fun v hv ↦ by
              have hgt := (Finset.mem_filter.mp hv).2
              rcases h.degree_eq_one_or_three v with hdeg | hdeg <;> omega
      _ = 3 * (Finset.univ.filter fun v ↦ ¬G.degree v ≤ 1).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_one, hsum_three] at hsplit
  omega

/-- Every 1--3 tree has an even number of vertices. -/
theorem IsOneThreeTree.even_card (h : IsOneThreeTree G) : Even (Fintype.card V) := by
  have hleaf := h.two_mul_card_treeLeaves_eq_card_add_two
  have h2 := h.two_le_card
  exact ⟨(treeLeaves G).card - 1, by omega⟩

/-- Every vertex of a 1--3 tree has degree at most `3`. -/
theorem IsOneThreeTree.degree_le_three (h : IsOneThreeTree G) (v : V) : G.degree v ≤ 3 := by
  rcases h.degree_eq_one_or_three v with hv | hv <;> omega

/-- Every 1--3 tree has maximum degree at most `3`. -/
theorem IsOneThreeTree.maxDegree_le_three (h : IsOneThreeTree G) : G.maxDegree ≤ 3 :=
  G.maxDegree_le_of_forall_degree_le 3 h.degree_le_three

/-- No vertex of a 1--3 tree has degree `2`. -/
theorem IsOneThreeTree.degree_ne_two (h : IsOneThreeTree G) (v : V) : G.degree v ≠ 2 := by
  rcases h.degree_eq_one_or_three v with hv | hv <;> omega

end OneThreeTreesBasic

/-- Graph isomorphisms preserve the 1--3 tree property. -/
theorem iso_isOneThreeTree_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsOneThreeTree G ↔ IsOneThreeTree H := by
  rw [isOneThreeTree_iff, isOneThreeTree_iff, e.isTree_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · simpa [e.degree_eq] using h (e.symm w)
  · simpa [e.degree_eq] using h (e v)

end OneThreeTrees

/-! ### 3. Leaf-to-Leaf Path Lengths and Witnessed Path Lengths -/

section LeafToLeafPathLengths

variable {V : Type*}

/-- The finset of lengths of simple paths between tree leaves of `G`. -/
noncomputable def leafToLeafPathLengths (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V)).filter fun l ↦
    ∃ u ∈ (treeLeaves G), ∃ v ∈ (treeLeaves G), ∃ p : G.Walk u v, p.IsPath ∧ p.length = l

/-- The finset of leaf-to-leaf path lengths of `G` in `[0, N]`. -/
noncomputable def leafToLeafPathLengthsIn (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (N : ℕ) : Finset ℕ :=
  (leafToLeafPathLengths G).filter (· ≤ N)

/-- The finset of positive leaf-to-leaf path lengths of `G` in `[1, N]`. -/
noncomputable def leafToLeafPathLengthsPosIn (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (N : ℕ) : Finset ℕ :=
  (leafToLeafPathLengths G).filter fun l ↦ 1 ≤ l ∧ l ≤ N

/-- The finset of leaf-to-leaf path lengths of `G` witnessed by `u` (realized by a simple path
from `u` to a tree leaf, where `u` is itself a tree leaf). -/
noncomputable def witnessedPathLengths (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u : V) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V)).filter fun l ↦
    u ∈ (treeLeaves G) ∧ ∃ v ∈ (treeLeaves G), ∃ p : G.Walk u v, p.IsPath ∧ p.length = l

/-- The finset of leaf-to-leaf path lengths of `G` in `[0, N]` witnessed by `u`. -/
noncomputable def witnessedPathLengthsIn (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u : V) (N : ℕ) : Finset ℕ :=
  (witnessedPathLengths G u).filter (· ≤ N)

theorem leafToLeafPathLengths_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidablePred fun l ↦
      ∃ u ∈ (treeLeaves G), ∃ v ∈ (treeLeaves G), ∃ p : G.Walk u v, p.IsPath ∧ p.length = l] :
    (leafToLeafPathLengths G) =
      (Finset.range (Fintype.card V)).filter fun l ↦
        ∃ u ∈ (treeLeaves G), ∃ v ∈ (treeLeaves G), ∃ p : G.Walk u v, p.IsPath ∧ p.length = l := by
  ext l
  classical
  simp [leafToLeafPathLengths]

theorem leafToLeafPathLengthsIn_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (N : ℕ) :
    leafToLeafPathLengthsIn G N = (leafToLeafPathLengths G).filter (· ≤ N) := by rfl

theorem leafToLeafPathLengthsPosIn_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (N : ℕ) :
    leafToLeafPathLengthsPosIn G N =
      (leafToLeafPathLengths G).filter fun l ↦ 1 ≤ l ∧ l ≤ N := by rfl

theorem witnessedPathLengths_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u : V)
    [DecidablePred fun l ↦
      u ∈ (treeLeaves G) ∧ ∃ v ∈ (treeLeaves G), ∃ p : G.Walk u v, p.IsPath ∧ p.length = l] :
    witnessedPathLengths G u =
      (Finset.range (Fintype.card V)).filter fun l ↦
        u ∈ (treeLeaves G) ∧ ∃ v ∈ (treeLeaves G), ∃ p : G.Walk u v, p.IsPath ∧ p.length = l := by
  ext l
  classical
  simp [witnessedPathLengths]

theorem witnessedPathLengthsIn_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u : V) (N : ℕ) :
    witnessedPathLengthsIn G u N = (witnessedPathLengths G u).filter (· ≤ N) := by rfl

section LeafToLeafBasic

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem mem_leafToLeafPathLengths_iff {l : ℕ} :
    l ∈ (leafToLeafPathLengths G) ↔
      ∃ u ∈ (treeLeaves G), ∃ v ∈ (treeLeaves G), ∃ p : G.Walk u v, p.IsPath ∧ p.length = l := by
  classical
  simp only [leafToLeafPathLengths, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, -, _, -, p, hp, rfl⟩
  exact hp.length_lt

/-- On a finite tree, leaf-to-leaf path lengths are precisely distances between tree leaves. -/
theorem mem_leafToLeafPathLengths_iff_dist (hT : G.IsTree) {l : ℕ} :
    l ∈ (leafToLeafPathLengths G) ↔ ∃ u ∈ (treeLeaves G), ∃ v ∈ (treeLeaves G), G.dist u v = l := by
  rw [mem_leafToLeafPathLengths_iff]
  refine ⟨fun ⟨u, hu, v, hv, p, hp, hlen⟩ ↦ ⟨u, hu, v, hv, ?_⟩,
    fun ⟨u, hu, v, hv, hdist⟩ ↦ ⟨u, hu, v, hv, hT.uniquePath u v, hT.uniquePath_isPath u v,
      (hT.uniquePath_length_eq_dist u v).trans hdist⟩⟩
  rw [← hlen, hT.uniquePath_eq_of_isPath hp, hT.uniquePath_length_eq_dist]

theorem mem_witnessedPathLengths_iff {u : V} {l : ℕ} :
    l ∈ witnessedPathLengths G u ↔
      u ∈ (treeLeaves G) ∧ ∃ v ∈ (treeLeaves G), ∃ p : G.Walk u v, p.IsPath ∧ p.length = l := by
  classical
  simp only [witnessedPathLengths, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨-, _, -, p, hp, rfl⟩
  exact hp.length_lt

/-- On a finite tree, path lengths witnessed by `u` are precisely distances from `u` to tree
leaves (provided `u` is itself a tree leaf). -/
theorem mem_witnessedPathLengths_iff_dist (hT : G.IsTree) {u : V} {l : ℕ} :
    l ∈ witnessedPathLengths G u ↔ u ∈ (treeLeaves G) ∧ ∃ v ∈ (treeLeaves G), G.dist u v = l := by
  rw [mem_witnessedPathLengths_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨v, hv, p, hp, hlen⟩ ↦ ⟨v, hv, ?_⟩,
    fun ⟨v, hv, hdist⟩ ↦ ⟨v, hv, hT.uniquePath u v, hT.uniquePath_isPath u v,
      (hT.uniquePath_length_eq_dist u v).trans hdist⟩⟩
  rw [← hlen, hT.uniquePath_eq_of_isPath hp, hT.uniquePath_length_eq_dist]

@[simp, grind =]
theorem mem_leafToLeafPathLengthsIn_iff {N l : ℕ} :
    l ∈ leafToLeafPathLengthsIn G N ↔ l ∈ (leafToLeafPathLengths G) ∧ l ≤ N := by
  simp [leafToLeafPathLengthsIn]

@[simp, grind =]
theorem mem_leafToLeafPathLengthsPosIn_iff {N l : ℕ} :
    l ∈ leafToLeafPathLengthsPosIn G N ↔ l ∈ (leafToLeafPathLengths G) ∧ 1 ≤ l ∧ l ≤ N := by
  simp [leafToLeafPathLengthsPosIn]

@[simp, grind =]
theorem mem_witnessedPathLengthsIn_iff {u : V} {N l : ℕ} :
    l ∈ witnessedPathLengthsIn G u N ↔ l ∈ witnessedPathLengths G u ∧ l ≤ N := by
  simp [witnessedPathLengthsIn]

@[simp]
theorem witnessedPathLengths_subset_leafToLeafPathLengths (u : V) :
    witnessedPathLengths G u ⊆ (leafToLeafPathLengths G) := fun _ hl ↦
  let ⟨hu, h⟩ := mem_witnessedPathLengths_iff.mp hl
  mem_leafToLeafPathLengths_iff.mpr ⟨u, hu, h⟩

@[simp]
theorem witnessedPathLengthsIn_subset_leafToLeafPathLengthsIn (u : V) (N : ℕ) :
    witnessedPathLengthsIn G u N ⊆ leafToLeafPathLengthsIn G N := fun _ hl ↦
  let ⟨h1, h2⟩ := mem_witnessedPathLengthsIn_iff.mp hl
  mem_leafToLeafPathLengthsIn_iff.mpr ⟨witnessedPathLengths_subset_leafToLeafPathLengths u h1, h2⟩

@[simp]
theorem zero_mem_witnessedPathLengths {u : V} (hu : u ∈ (treeLeaves G)) :
    0 ∈ witnessedPathLengths G u :=
  mem_witnessedPathLengths_iff.mpr ⟨hu, u, hu, Walk.nil, Walk.IsPath.nil, rfl⟩

@[simp]
theorem zero_mem_leafToLeafPathLengths (h : (treeLeaves G).Nonempty) :
    0 ∈ (leafToLeafPathLengths G) :=
  let ⟨u, hu⟩ := h
  witnessedPathLengths_subset_leafToLeafPathLengths u (zero_mem_witnessedPathLengths hu)

end LeafToLeafBasic

section LeafToLeafIso

variable {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma iso_leafToLeafPathLengths_subset (e : G ≃g H) :
    (leafToLeafPathLengths G) ⊆ (leafToLeafPathLengths H) := fun _ hl ↦ by
  obtain ⟨u, hu, v, hv, p, hp, rfl⟩ := mem_leafToLeafPathLengths_iff.mp hl
  exact mem_leafToLeafPathLengths_iff.mpr ⟨e u, (iso_mem_treeLeaves_iff e).mpr hu, e v,
    (iso_mem_treeLeaves_iff e).mpr hv, p.map e.toHom, hp.map e.injective, Walk.length_map _ _⟩

/-- Graph isomorphisms preserve the finset of leaf-to-leaf path lengths. -/
theorem iso_leafToLeafPathLengths_eq (e : G ≃g H) :
    leafToLeafPathLengths G = leafToLeafPathLengths H :=
  Finset.Subset.antisymm (iso_leafToLeafPathLengths_subset e)
    (iso_leafToLeafPathLengths_subset e.symm)

/-- Graph isomorphisms preserve leaf-to-leaf path lengths in `[0, N]`. -/
theorem iso_leafToLeafPathLengthsIn_eq (e : G ≃g H) (N : ℕ) :
    leafToLeafPathLengthsIn G N = leafToLeafPathLengthsIn H N := by
  simp [leafToLeafPathLengthsIn_def, iso_leafToLeafPathLengths_eq e]

/-- Graph isomorphisms preserve positive leaf-to-leaf path lengths in `[1, N]`. -/
theorem iso_leafToLeafPathLengthsPosIn_eq (e : G ≃g H) (N : ℕ) :
    leafToLeafPathLengthsPosIn G N = leafToLeafPathLengthsPosIn H N := by
  simp [leafToLeafPathLengthsPosIn_def, iso_leafToLeafPathLengths_eq e]

private lemma iso_witnessedPathLengths_subset (e : G ≃g H) (u : V) :
    witnessedPathLengths G u ⊆ witnessedPathLengths H (e u) := fun _ hl ↦ by
  obtain ⟨hu, v, hv, p, hp, rfl⟩ := mem_witnessedPathLengths_iff.mp hl
  exact mem_witnessedPathLengths_iff.mpr ⟨(iso_mem_treeLeaves_iff e).mpr hu, e v,
    (iso_mem_treeLeaves_iff e).mpr hv, p.map e.toHom, hp.map e.injective, Walk.length_map _ _⟩

/-- Graph isomorphisms preserve the finset of path lengths witnessed by a vertex. -/
theorem iso_witnessedPathLengths_eq (e : G ≃g H) (u : V) :
    witnessedPathLengths G u = witnessedPathLengths H (e u) :=
  Finset.Subset.antisymm (iso_witnessedPathLengths_subset e u)
    (by simpa using iso_witnessedPathLengths_subset e.symm (e u))

/-- Graph isomorphisms preserve path lengths in `[0, N]` witnessed by a vertex. -/
theorem iso_witnessedPathLengthsIn_eq (e : G ≃g H) (u : V) (N : ℕ) :
    witnessedPathLengthsIn G u N = witnessedPathLengthsIn H (e u) N := by
  simp [witnessedPathLengthsIn_def, iso_witnessedPathLengths_eq e]

end LeafToLeafIso

end LeafToLeafPathLengths

/-! ### 4. Ordered Graphs and `k`-Ordered Graphs -/

section KOrdered

variable {V : Type*}

/-- The finset of forward neighbors of `X i` with respect to a vertex ordering
`X : Fin (Fintype.card V) ≃ V`. -/
def forwardNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : Finset V :=
  (G.neighborFinset (X i)).filter fun y ↦ i < X.symm y

/-- The finset of backward neighbors of `X i` with respect to a vertex ordering
`X : Fin (Fintype.card V) ≃ V`. -/
def backwardNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : Finset V :=
  (G.neighborFinset (X i)).filter fun y ↦ X.symm y < i

/-- The forward degree of `X i` with respect to a vertex ordering `X`. -/
def forwardDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : ℕ :=
  (forwardNeighbors G X i).card

/-- The backward degree of `X i` with respect to a vertex ordering `X`. -/
def backwardDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : ℕ :=
  (backwardNeighbors G X i).card

theorem forwardNeighbors_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    forwardNeighbors G X i = (G.neighborFinset (X i)).filter fun y ↦ i < X.symm y := by rfl

theorem backwardNeighbors_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    backwardNeighbors G X i = (G.neighborFinset (X i)).filter fun y ↦ X.symm y < i := by rfl

theorem forwardDeg_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    forwardDeg G X i = (forwardNeighbors G X i).card := by rfl

theorem backwardDeg_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    backwardDeg G X i = (backwardNeighbors G X i).card := by rfl

/-- A graph `G` with vertex ordering `X` is *`k`-ordered* if the last two vertices are adjacent,
every vertex before the last two has forward degree in `[2, k]`, and every vertex after the first
has backward degree at least `1`. -/
def IsKOrdered (k : ℕ) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) : Prop :=
  (∃ h : 2 ≤ Fintype.card V,
    G.Adj (X ⟨Fintype.card V - 2, by omega⟩) (X ⟨Fintype.card V - 1, by omega⟩)) ∧
  (∀ i : Fin (Fintype.card V), i.val + 2 < Fintype.card V →
    2 ≤ forwardDeg G X i ∧ forwardDeg G X i ≤ k) ∧
  (∀ i : Fin (Fintype.card V), 0 < i.val → 1 ≤ backwardDeg G X i)

theorem isKOrdered_def (k : ℕ) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Fin (Fintype.card V) ≃ V) :
    IsKOrdered k G X ↔
      (∃ h : 2 ≤ Fintype.card V,
        G.Adj (X ⟨Fintype.card V - 2, by omega⟩) (X ⟨Fintype.card V - 1, by omega⟩)) ∧
      (∀ i : Fin (Fintype.card V), i.val + 2 < Fintype.card V →
        2 ≤ forwardDeg G X i ∧ forwardDeg G X i ≤ k) ∧
      (∀ i : Fin (Fintype.card V), 0 < i.val → 1 ≤ backwardDeg G X i) :=
  Iff.rfl

section KOrderedBasic

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

@[simp, grind =]
theorem mem_forwardNeighbors_iff {X : Fin (Fintype.card V) ≃ V} {i : Fin (Fintype.card V)}
    {y : V} : y ∈ forwardNeighbors G X i ↔ G.Adj (X i) y ∧ i < X.symm y := by
  simp [forwardNeighbors]

@[simp, grind =]
theorem mem_backwardNeighbors_iff {X : Fin (Fintype.card V) ≃ V} {i : Fin (Fintype.card V)}
    {y : V} : y ∈ backwardNeighbors G X i ↔ G.Adj (X i) y ∧ X.symm y < i := by
  simp [backwardNeighbors]

/-- At every vertex `X i`, the forward and backward degrees sum to the full degree. -/
theorem forwardDeg_add_backwardDeg_eq_degree (X : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V)) :
    forwardDeg G X i + backwardDeg G X i = G.degree (X i) := by
  classical
  rw [forwardDeg_def, backwardDeg_def, ← card_neighborFinset_eq_degree]
  have hdisj : Disjoint (forwardNeighbors G X i) (backwardNeighbors G X i) :=
    Finset.disjoint_left.mpr fun _ hf hb ↦
      lt_asymm (mem_forwardNeighbors_iff.mp hf).2 (mem_backwardNeighbors_iff.mp hb).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext y
  simp only [Finset.mem_union, mem_forwardNeighbors_iff, mem_backwardNeighbors_iff,
    mem_neighborFinset]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hadj ↦ ?_⟩
  have hne : i ≠ X.symm y := fun h ↦ hadj.ne (by rw [h, X.apply_symm_apply])
  exact (lt_or_gt_of_ne hne).imp (fun hlt ↦ ⟨hadj, hlt⟩) (fun hgt ↦ ⟨hadj, hgt⟩)

/-- The sum of forward degrees across any vertex ordering equals the number of edges of `G`. -/
theorem sum_forwardDeg_eq_card_edgeFinset (X : Fin (Fintype.card V) ≃ V) :
    ∑ i : Fin (Fintype.card V), forwardDeg G X i = G.edgeFinset.card := by
  have hsum_split :
      (∑ i : Fin (Fintype.card V), forwardDeg G X i) +
        (∑ i : Fin (Fintype.card V), backwardDeg G X i) = 2 * G.edgeFinset.card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [forwardDeg_add_backwardDeg_eq_degree]
    rw [Fintype.sum_equiv X (fun i ↦ G.degree (X i)) (fun v ↦ G.degree v) (fun _ ↦ rfl)]
    exact G.sum_degrees_eq_twice_card_edges
  have hfwd_eq : ∀ i : Fin (Fintype.card V), forwardDeg G X i =
      ∑ j : Fin (Fintype.card V), if G.Adj (X i) (X j) ∧ i < j then 1 else 0 := fun i ↦ by
    rw [forwardDeg_def, ← Finset.card_filter]
    refine Finset.card_bij (fun y _ ↦ X.symm y)
      (fun y hy ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using mem_forwardNeighbors_iff.mp hy⟩)
      (fun _ _ _ _ h ↦ X.symm.injective h) (fun j hj ↦ ?_)
    obtain ⟨-, hadj, hlt⟩ := Finset.mem_filter.mp hj
    exact ⟨X j, mem_forwardNeighbors_iff.mpr ⟨hadj, by simpa using hlt⟩, X.symm_apply_apply j⟩
  have hbwd_eq : ∀ j : Fin (Fintype.card V), backwardDeg G X j =
      ∑ i : Fin (Fintype.card V), if G.Adj (X i) (X j) ∧ i < j then 1 else 0 := fun j ↦ by
    rw [backwardDeg_def, ← Finset.card_filter]
    refine Finset.card_bij (fun y _ ↦ X.symm y)
      (fun y hy ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [G.adj_comm] using mem_backwardNeighbors_iff.mp hy⟩)
      (fun _ _ _ _ h ↦ X.symm.injective h) (fun i hi ↦ ?_)
    obtain ⟨-, hadj, hlt⟩ := Finset.mem_filter.mp hi
    exact ⟨X i, mem_backwardNeighbors_iff.mpr ⟨hadj.symm, by simpa using hlt⟩,
      X.symm_apply_apply i⟩
  have hsym : (∑ i : Fin (Fintype.card V), forwardDeg G X i) =
      ∑ j : Fin (Fintype.card V), backwardDeg G X j := by
    simp_rw [hfwd_eq, hbwd_eq]; exact Finset.sum_comm
  omega

/-- The forward degree of `X i` is at most the number of vertices strictly following `i`. -/
theorem forwardDeg_le_sub (X : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    forwardDeg G X i ≤ Fintype.card V - 1 - i.val := by
  have hcard_le :
      (forwardNeighbors G X i).card ≤ (Finset.Ico (i.val + 1) (Fintype.card V)).card :=
    Finset.card_le_card_of_injOn (fun y ↦ (X.symm y).val)
      (fun y hy ↦ Finset.mem_coe.mpr <|
        Finset.mem_Ico.mpr ⟨(mem_forwardNeighbors_iff.mp (Finset.mem_coe.mp hy)).2,
          (X.symm y).isLt⟩)
      (fun _ _ _ _ h ↦ X.symm.injective (Fin.ext h))
  rw [Nat.card_Ico] at hcard_le; rw [forwardDeg_def]; omega

/-- The last vertex in an ordering has forward degree `0`. -/
@[simp]
theorem forwardDeg_last (X : Fin (Fintype.card V) ≃ V) (h : 0 < Fintype.card V) :
    forwardDeg G X ⟨Fintype.card V - 1, by omega⟩ = 0 := by
  have hle := forwardDeg_le_sub (G := G) X ⟨Fintype.card V - 1, by omega⟩
  dsimp only at hle; omega

/-- The first vertex in an ordering has backward degree `0`. -/
@[simp]
theorem backwardDeg_zero (X : Fin (Fintype.card V) ≃ V) (h : 0 < Fintype.card V) :
    backwardDeg G X ⟨0, h⟩ = 0 := by
  rw [backwardDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun _ hy ↦ Nat.not_lt_zero _ (mem_backwardNeighbors_iff.mp hy).2

/-- Every `k`-ordered graph has at least two vertices. -/
theorem IsKOrdered.two_le_card {k : ℕ} {X : Fin (Fintype.card V) ≃ V} (h : IsKOrdered k G X) :
    2 ≤ Fintype.card V := h.1.1

/-- In a `k`-ordered graph, the penultimate and last vertices are adjacent. -/
theorem IsKOrdered.adj_penultimate_last {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) :
    G.Adj (X ⟨Fintype.card V - 2, by have := h.two_le_card; omega⟩)
      (X ⟨Fintype.card V - 1, by have := h.two_le_card; omega⟩) := h.1.2

/-- In a `k`-ordered graph, every vertex before the last has forward degree at least `1`. -/
theorem IsKOrdered.forwardDeg_ge_one_of_lt_last {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) {i : Fin (Fintype.card V)} (hi : i.val + 1 < Fintype.card V) :
    1 ≤ forwardDeg G X i := by
  by_cases h2 : i.val + 2 < Fintype.card V
  · have := (h.2.1 i h2).1; omega
  · have hi_eq : i = ⟨Fintype.card V - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, forwardDeg_def]
    refine Finset.card_pos.mpr ⟨X ⟨Fintype.card V - 1, by omega⟩, ?_⟩
    rw [mem_forwardNeighbors_iff, X.symm_apply_apply]
    exact ⟨h.adj_penultimate_last, Fin.mk_lt_mk.mpr (by omega)⟩

/-- In a `k`-ordered graph with `1 ≤ k`, every vertex has forward degree at most `k`. -/
theorem IsKOrdered.forwardDeg_le {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) (hk : 1 ≤ k) (i : Fin (Fintype.card V)) : forwardDeg G X i ≤ k := by
  by_cases h2 : i.val + 2 < Fintype.card V
  · exact (h.2.1 i h2).2
  · have hle := forwardDeg_le_sub (G := G) X i; omega

end KOrderedBasic

end KOrdered

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- The 2-vertex path graph `pathGraph 2` is a 1--3 tree. -/
theorem isOneThreeTree_pathGraph_two : IsOneThreeTree (pathGraph 2) :=
  ⟨isTree_pathGraph.mpr (by decide), fun v ↦ Or.inl (by fin_cases v <;> decide)⟩

/-- The 3-leaf star graph on `Option (Fin 3)` centered at `none` is a 1--3 tree. -/
theorem isOneThreeTree_starGraph_three :
    IsOneThreeTree (starGraph (none : Option (Fin 3))) := by
  refine ⟨isTree_starGraph none, fun v ↦ ?_⟩
  cases v with
  | none => right; rw [degree_starGraph_center, Fintype.card_option, Fintype.card_fin]
  | some i => left; exact degree_starGraph_of_ne_center (Option.some_ne_none i)

/-- The 3-leaf star graph on `Option (Fin 3)` has exactly `3` tree leaves. -/
theorem card_treeLeaves_starGraph_three :
    (treeLeaves (starGraph (none : Option (Fin 3)))).card = 3 := by
  have hleaves :
      (treeLeaves (starGraph (none : Option (Fin 3)))) = Finset.univ.image Option.some := by
    ext v
    cases v with
    | none => simp [degree_starGraph_center]
    | some i => simp [degree_starGraph_of_ne_center (Option.some_ne_none i)]
  rw [hleaves, Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    Fintype.card_fin]

/-- The 3-leaf star graph on `Option (Fin 3)` has leaf-to-leaf path lengths `{0, 2}`. -/
theorem leafToLeafPathLengths_starGraph_three :
    (leafToLeafPathLengths (starGraph (none : Option (Fin 3)))) = {0, 2} := by
  have hT := isTree_starGraph (none : Option (Fin 3))
  have hleaf_iff : ∀ v : Option (Fin 3),
      v ∈ (treeLeaves (starGraph (none : Option (Fin 3)))) ↔ ∃ i : Fin 3, v = some i := fun v ↦ by
    cases v with
    | none => simp [degree_starGraph_center]
    | some i => simp [degree_starGraph_of_ne_center (Option.some_ne_none i)]
  have hdist_ne : ∀ i j : Fin 3, i ≠ j →
      (starGraph (none : Option (Fin 3))).dist (some i) (some j) = 2 := by
    intro i j hij
    let p : (starGraph (none : Option (Fin 3))).Walk (some i) (some j) :=
      Walk.cons (starGraph_center_adj' (Option.some_ne_none i).symm)
        (Walk.cons (starGraph_center_adj (Option.some_ne_none j).symm) Walk.nil)
    have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p, hij]
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp]; rfl
  ext l
  rw [mem_leafToLeafPathLengths_iff_dist hT]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨i, rfl⟩ := (hleaf_iff u).mp hu
    obtain ⟨j, rfl⟩ := (hleaf_iff v).mp hv
    by_cases hij : i = j
    · left; subst hij; exact dist_self
    · right; exact hdist_ne i j hij
  · rintro (rfl | rfl)
    · exact ⟨some 0, (hleaf_iff _).mpr ⟨0, rfl⟩, some 0, (hleaf_iff _).mpr ⟨0, rfl⟩, dist_self⟩
    · exact ⟨some 0, (hleaf_iff _).mpr ⟨0, rfl⟩, some 1, (hleaf_iff _).mpr ⟨1, rfl⟩,
        hdist_ne 0 1 (by decide)⟩

/-- For every `k ≥ 3`, the complete graph on `k + 1` vertices with the canonical vertex ordering
is `k`-ordered. -/
theorem isKOrdered_completeGraph {k : ℕ} (hk : 3 ≤ k) :
    IsKOrdered k (⊤ : SimpleGraph (Fin (k + 1))) (finCongr (Fintype.card_fin (k + 1))) := by
  let X : Fin (Fintype.card (Fin (k + 1))) ≃ Fin (k + 1) :=
    finCongr (Fintype.card_fin (k + 1))
  have hcard : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin (k + 1)
  have h2 : 2 ≤ Fintype.card (Fin (k + 1)) := by omega
  have hadj_ne : ∀ a b : Fin (Fintype.card (Fin (k + 1))), a.val ≠ b.val →
      (⊤ : SimpleGraph (Fin (k + 1))).Adj (X a) (X b) :=
    fun _ _ hne hab ↦ hne (congrArg Fin.val (X.injective hab))
  refine ⟨⟨h2, hadj_ne _ _ (by dsimp; omega)⟩, ?_, ?_⟩
  · intro i hi
    have hfwd_card : forwardDeg (⊤ : SimpleGraph (Fin (k + 1))) X i =
        Fintype.card (Fin (k + 1)) - 1 - i.val := by
      rw [forwardDeg_def]
      have hbij : (forwardNeighbors (⊤ : SimpleGraph (Fin (k + 1))) X i).card =
          (Finset.Ico (i.val + 1) (Fintype.card (Fin (k + 1)))).card := by
        refine Finset.card_bij (fun y _ ↦ (X.symm y).val)
          (fun y hy ↦ Finset.mem_Ico.mpr
            ⟨(mem_forwardNeighbors_iff.mp hy).2, (X.symm y).isLt⟩)
          (fun _ _ _ _ h ↦ X.symm.injective (Fin.ext h)) ?_
        intro m hm
        obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
        refine ⟨X ⟨m, hm2⟩, ?_, by simp⟩
        rw [mem_forwardNeighbors_iff, X.symm_apply_apply]
        exact ⟨hadj_ne _ _ (by dsimp; omega), Fin.mk_lt_mk.mpr hm1⟩
      rw [hbij, Nat.card_Ico]; omega
    rw [hfwd_card]; omega
  · intro i hi
    rw [backwardDeg_def]
    refine Finset.card_pos.mpr ⟨X ⟨0, by omega⟩, ?_⟩
    rw [mem_backwardNeighbors_iff, X.symm_apply_apply]
    exact ⟨hadj_ne _ _ (by dsimp; omega), Fin.mk_lt_mk.mpr hi⟩

end Witnesses

end Papers.arxiv_2504_11656
