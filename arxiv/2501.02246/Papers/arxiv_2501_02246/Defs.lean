module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Mathlib.Data.Set.Card

/-!
# Foundational Chemical Graph Definitions and Switching Discriminants

Foundational definitions, degree-edge counting identities, dense-graph classification,
degree-based topological indices, `(A, k)`-transforms, and switching discriminants `V₁`–`V₈`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.IsChemicalGraph`, `isChemicalGraph_iff_nat`,
  `isChemicalGraph_iff_edgeFinset`, `isChemicalGraph_iff_edgeFinset_nat`,
  `Iso.isChemicalGraph_iff`, `Iso.ncard_edgeSet_eq`, `IsChemicalGraph.maxDegree_bounds`.
- `Papers.arxiv_2501_02246.IsEdgeOfDegrees`, `edgeTypeCount`, `EdgeCounts`, `edgeCounts`,
  `degreeCount_one_eq`, `two_mul_degreeCount_two_eq`, `three_mul_degreeCount_three_eq`,
  `six_mul_card_eq`, `card_eq_real`, `ncard_edgeSet_eq_sum`, `card_edgeFinset_eq_sum`,
  `two_mul_ncard_edgeSet_le_three_mul_card`, `edgeCounts_of_two_mul_eq_three_mul`,
  `edgeCounts_of_two_mul_add_one_eq_three_mul`, `edgeCounts_of_two_mul_add_two_eq_three_mul`.
- `Papers.arxiv_2501_02246.TopologicalIndex`, `TopologicalIndex.evalCounts`,
  `TopologicalIndex.evalGraph`, `TopologicalIndex.ofWeight`,
  `TopologicalIndex.ofWeight_evalGraph_eq_edgeDegreeSum`, `TopologicalIndex.compl`,
  `Maximizes`, `Minimizes`, `IsExtremal`, `extremalSet`, `maximizes_compl_iff_minimizes`,
  `maximizes_iff_forall_fintype`, `minimizes_iff_forall_fintype`.
- `Papers.arxiv_2501_02246.IntEdgeVec`, `EdgeCounts.toIntVec`, `TopologicalIndex.evalInt`,
  `akTransform`, `IsOrderSizePreserving`, `isOrderSizePreserving_iff_int`,
  `TopologicalIndex.evalInt_akTransform`.
- `Papers.arxiv_2501_02246.TopologicalIndex.coeff`, `TopologicalIndex.valV1`–`valV8`,
  and point-wise lower-bound lemmas `valV1_le`–`valV4_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 2: Definition 1 (`TopologicalIndex`), dense-graph
  classification for `2m ∈ {3n, 3n - 1, 3n - 2}`, Definition 2 (`IsChemicalGraph`), Definition 3
  (`TopologicalIndex.compl`), Definition 4 (`Maximizes`, `Minimizes`, `IsExtremal`, `extremalSet`).
- Section 3: Equations `\label{eq_n1}`, `\label{m}`.
- Section 4: Definition 10 (`IntEdgeVec`, `akTransform`, `IsOrderSizePreserving`) and values
  `V₁`–`V₄`.
- Section 5: values `V₅`–`V₈`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2501_02246

/-! ### 1. Chemical Graphs and Bounded-Degree Connected Graph Basics -/

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v :=
  (congrArg Set.ncard (G.coe_neighborFinset v)).symm.trans
    ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset :=
  (congrArg Set.ncard G.coe_edgeFinset).symm.trans (Set.ncard_coe_finset _)

private lemma iso_ncard_neighborSet_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  rw [ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree, e.degree_eq]

/-- Graph isomorphisms preserve the edge count `G.edgeSet.ncard`. -/
theorem Iso.ncard_edgeSet_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]
  exact Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)

private alias iso_ncard_edgeSet_eq := Iso.ncard_edgeSet_eq

/-- A **chemical graph** is a connected finite simple graph of order `n ≥ 7`, size
`m ≤ (3n - 3) / 2`, and maximum degree at most `3`. -/
def IsChemicalGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ 7 ≤ Fintype.card V ∧
    (G.edgeSet.ncard : ℝ) ≤ (3 * (Fintype.card V : ℝ) - 3) / 2 ∧
    ∀ v : V, (G.neighborSet v).ncard ≤ 3

theorem isChemicalGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsChemicalGraph G ↔ G.Connected ∧ 7 ≤ Fintype.card V ∧
      (G.edgeSet.ncard : ℝ) ≤ (3 * (Fintype.card V : ℝ) - 3) / 2 ∧
      ∀ v : V, (G.neighborSet v).ncard ≤ 3 := Iff.rfl

theorem isChemicalGraph_iff_nat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsChemicalGraph G ↔ G.Connected ∧ 7 ≤ Fintype.card V ∧
      2 * G.edgeSet.ncard + 3 ≤ 3 * Fintype.card V ∧
      ∀ v : V, (G.neighborSet v).ncard ≤ 3 := by
  rw [isChemicalGraph_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show ((2 * G.edgeSet.ncard + 3 : ℕ) : ℝ) ≤ (3 * Fintype.card V : ℕ) by
      push_cast; linarith)
  · have h' : (2 * (G.edgeSet.ncard : ℝ) + 3) ≤ 3 * (Fintype.card V : ℝ) := by exact_mod_cast h
    linarith

theorem isChemicalGraph_iff_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsChemicalGraph G ↔ G.Connected ∧ 7 ≤ Fintype.card V ∧
      (#G.edgeFinset : ℝ) ≤ (3 * (Fintype.card V : ℝ) - 3) / 2 ∧ G.maxDegree ≤ 3 := by
  rw [isChemicalGraph_def, ncard_edgeSet_eq_card_edgeFinset, G.maxDegree_le_iff_forall_degree_le]
  simp only [ncard_neighborSet_eq_degree]

theorem isChemicalGraph_iff_edgeFinset_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsChemicalGraph G ↔ G.Connected ∧ 7 ≤ Fintype.card V ∧
      2 * #G.edgeFinset + 3 ≤ 3 * Fintype.card V ∧ G.maxDegree ≤ 3 := by
  rw [isChemicalGraph_iff_nat, ncard_edgeSet_eq_card_edgeFinset,
    G.maxDegree_le_iff_forall_degree_le]
  simp only [ncard_neighborSet_eq_degree]

/-- Graph isomorphisms preserve `IsChemicalGraph`. -/
theorem Iso.isChemicalGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsChemicalGraph G ↔ IsChemicalGraph H := by
  rw [isChemicalGraph_iff_nat, isChemicalGraph_iff_nat, e.connected_iff,
    Fintype.card_congr e.toEquiv, iso_ncard_edgeSet_eq e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h w ↦ ?_, fun h v ↦ (iso_ncard_neighborSet_eq e v).trans_le (h (e v))⟩
  simpa [e.apply_symm_apply] using
    (iso_ncard_neighborSet_eq e (e.symm w)).symm.trans_le (h (e.symm w))

theorem one_le_ncard_neighborSet_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (v : V) :
    1 ≤ (G.neighborSet v).ncard := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [ncard_neighborSet_eq_degree]; exact hconn.one_le_degree_of_nontrivial v

theorem one_le_degree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hconn.one_le_degree_of_nontrivial v

theorem ncard_neighborSet_mem_one_two_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 3) (v : V) :
    (G.neighborSet v).ncard ∈ ({1, 2, 3} : Set ℕ) := by
  have h1 := one_le_ncard_neighborSet_of_connected hconn hn v
  have h3 := hdeg v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

theorem degree_eq_one_or_two_or_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3)
    (v : V) : G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 := by
  have h1 := one_le_degree_of_connected hconn hn v
  have h3 := (G.degree_le_maxDegree v).trans hmax; omega

private lemma neighborFinset_eq_singleton_of_deg_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) (hu1 : G.degree u = 1) :
    G.neighborFinset u = {v} := by
  classical
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, fun x hx ↦ ?_⟩
  have hcard : #({x, v} : Finset V) ≤ #(G.neighborFinset u) := Finset.card_le_card
    (Finset.insert_subset_iff.mpr ⟨hx,
      Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u v).mpr hadj)⟩)
  rw [G.card_neighborFinset_eq_degree, hu1] at hcard
  by_contra hxv; rw [Finset.card_pair hxv] at hcard; omega

/-- A connected graph on at least `3` vertices contains no `(1, 1)`-edge. -/
theorem not_adj_deg_one_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) {u v : V} (hadj : G.Adj u v) :
    ¬ ((G.neighborSet u).ncard = 1 ∧ (G.neighborSet v).ncard = 1) := by
  classical
  rintro ⟨hu1, hv1⟩; rw [ncard_neighborSet_eq_degree] at hu1 hv1
  have hu_set := neighborFinset_eq_singleton_of_deg_one hadj hu1
  have hv_set := neighborFinset_eq_singleton_of_deg_one hadj.symm hv1
  have hex : ∃ w : V, w ∉ ({u, v} : Finset V) := by
    by_contra! hall
    have hcard : Fintype.card V ≤ #({u, v} : Finset V) := Finset.card_le_card fun x _ ↦ hall x
    have h2 : #({u, v} : Finset V) ≤ 2 := Finset.card_insert_le u {v}
    omega
  obtain ⟨w, hw⟩ := hex; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨p⟩ := hconn u w
  have hclosed : ∀ {a b : V} (q : G.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) := by
    intro a b q; induction q with
    | nil => exact id
    | @cons x y z hxy r ih =>
      rintro (rfl | rfl) <;> have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      · rw [hu_set, Finset.mem_singleton] at hy; exact ih (Or.inr hy)
      · rw [hv_set, Finset.mem_singleton] at hy; exact ih (Or.inl hy)
  rcases hclosed p (Or.inl rfl) with rfl | rfl
  · exact hw.1 rfl
  · exact hw.2 rfl

theorem not_adj_degree_one_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (hadj : G.Adj u v) : ¬ (G.degree u = 1 ∧ G.degree v = 1) := by
  rw [← ncard_neighborSet_eq_degree, ← ncard_neighborSet_eq_degree]
  exact not_adj_deg_one_one hconn hn hadj

theorem IsChemicalGraph.connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) : G.Connected := hG.1
theorem IsChemicalGraph.seven_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) : 7 ≤ Fintype.card V := hG.2.1
theorem IsChemicalGraph.ncard_neighborSet_le_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) (v : V) : (G.neighborSet v).ncard ≤ 3 := hG.2.2.2 v
theorem IsChemicalGraph.one_le_ncard_neighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) (v : V) : 1 ≤ (G.neighborSet v).ncard :=
  one_le_ncard_neighborSet_of_connected hG.connected (by have := hG.seven_le_card; omega) v
theorem IsChemicalGraph.one_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) (v : V) : 1 ≤ G.degree v :=
  one_le_degree_of_connected hG.connected (by have := hG.seven_le_card; omega) v
theorem IsChemicalGraph.ncard_neighborSet_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) (v : V) : (G.neighborSet v).ncard ∈ ({1, 2, 3} : Set ℕ) :=
  ncard_neighborSet_mem_one_two_three hG.connected (by have := hG.seven_le_card; omega)
    hG.ncard_neighborSet_le_three v
theorem IsChemicalGraph.degree_eq_one_or_two_or_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) (v : V) :
    G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 := by
  have h := (isChemicalGraph_iff_edgeFinset_nat G).mp hG
  exact Papers.arxiv_2501_02246.degree_eq_one_or_two_or_three h.1 (by have := h.2.1; omega)
    h.2.2.2 v
theorem IsChemicalGraph.not_adj_deg_one_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) {u v : V} (hadj : G.Adj u v) :
    ¬ ((G.neighborSet u).ncard = 1 ∧ (G.neighborSet v).ncard = 1) :=
  Papers.arxiv_2501_02246.not_adj_deg_one_one hG.connected
    (by have := hG.seven_le_card; omega) hadj
theorem IsChemicalGraph.card_sub_one_le_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsChemicalGraph G) :
    Fintype.card V - 1 ≤ #G.edgeFinset := hG.connected.card_sub_one_le_card_edgeFinset
theorem IsChemicalGraph.card_le_ncard_edgeSet_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsChemicalGraph G) :
    Fintype.card V ≤ G.edgeSet.ncard + 1 := by
  classical
  have h := hG.card_sub_one_le_card_edgeFinset; rw [← ncard_edgeSet_eq_card_edgeFinset] at h; omega

/-- Every chemical graph has maximum degree `2 ≤ G.maxDegree` and `G.maxDegree ≤ 3`. -/
theorem IsChemicalGraph.maxDegree_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) :
    2 ≤ G.maxDegree ∧ G.maxDegree ≤ 3 := by
  obtain ⟨hconn, hn7, _, hmax3⟩ := (isChemicalGraph_iff_edgeFinset_nat G).mp hG
  refine ⟨?_, hmax3⟩; by_contra hlt
  have hsum : ∑ v : V, G.degree v ≤ Fintype.card V :=
    (Finset.sum_le_sum fun v _ ↦
      (G.degree_le_maxDegree v).trans (show G.maxDegree ≤ 1 by omega)).trans_eq (by simp)
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hmin := hconn.card_sub_one_le_card_edgeFinset; omega

theorem IsChemicalGraph.two_le_maxDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) : 2 ≤ G.maxDegree := hG.maxDegree_bounds.1
theorem IsChemicalGraph.maxDegree_le_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) : G.maxDegree ≤ 3 := hG.maxDegree_bounds.2

/-! ### 2. Edge-Type Counts, Equations (1)–(5), and Dense Graphs -/

private lemma pair_set_eq_iff (a b i j : ℕ) :
    ({a, b} : Set ℕ) = {i, j} ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ha : a ∈ ({i, j} : Set ℕ) := h ▸ Set.mem_insert a {b}
    have hb : b ∈ ({i, j} : Set ℕ) := h ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    have hi : i ∈ ({a, b} : Set ℕ) := h.symm ▸ Set.mem_insert i {j}
    have hj : j ∈ ({a, b} : Set ℕ) := h.symm ▸ Set.mem_insert_of_mem i (Set.mem_singleton j)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hi hj; omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Set.pair_comm a b

/-- Predicate stating that `e : Sym2 V` connects vertices whose unordered degree pair in `G` is
`{i, j}`. -/
def IsEdgeOfDegrees {V : Type*} (G : SimpleGraph V) (i j : ℕ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ ({(G.neighborSet u).ncard, (G.neighborSet v).ncard} : Set ℕ) = {i, j},
    fun u v ↦ by simp [Set.pair_comm]⟩

theorem isEdgeOfDegrees_def {V : Type*} (G : SimpleGraph V) (i j : ℕ) (e : Sym2 V) :
    IsEdgeOfDegrees G i j e =
      Sym2.lift ⟨fun u v ↦ ({(G.neighborSet u).ncard, (G.neighborSet v).ncard} : Set ℕ) = {i, j},
        fun u v ↦ by simp [Set.pair_comm]⟩ e := rfl
@[simp, grind =] theorem isEdgeOfDegrees_mk {V : Type*} (G : SimpleGraph V) (i j : ℕ) (u v : V) :
    IsEdgeOfDegrees G i j s(u, v) ↔
      ({(G.neighborSet u).ncard, (G.neighborSet v).ncard} : Set ℕ) = {i, j} := Iff.rfl
theorem isEdgeOfDegrees_mk_iff_or {V : Type*} (G : SimpleGraph V) (i j : ℕ) (u v : V) :
    IsEdgeOfDegrees G i j s(u, v) ↔
      ((G.neighborSet u).ncard = i ∧ (G.neighborSet v).ncard = j) ∨
      ((G.neighborSet u).ncard = j ∧ (G.neighborSet v).ncard = i) := pair_set_eq_iff _ _ _ _
theorem isEdgeOfDegrees_mk_iff_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : ℕ) (u v : V) :
    IsEdgeOfDegrees G i j s(u, v) ↔
      (G.degree u = i ∧ G.degree v = j) ∨ (G.degree u = j ∧ G.degree v = i) := by
  rw [isEdgeOfDegrees_mk_iff_or, ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree]
theorem isEdgeOfDegrees_comm {V : Type*} (G : SimpleGraph V) (i j : ℕ) (e : Sym2 V) :
    IsEdgeOfDegrees G i j e ↔ IsEdgeOfDegrees G j i e := by
  induction e using Sym2.ind with | _ u v => simp [Set.pair_comm]

/-- Number `x_{ij}` of `(i, j)`-edges in `G`. -/
noncomputable def edgeTypeCount {V : Type*} (G : SimpleGraph V) (i j : ℕ) : ℕ :=
  {e ∈ G.edgeSet | IsEdgeOfDegrees G i j e}.ncard
theorem edgeTypeCount_def {V : Type*} (G : SimpleGraph V) (i j : ℕ) :
    edgeTypeCount G i j = {e ∈ G.edgeSet | IsEdgeOfDegrees G i j e}.ncard := rfl
theorem edgeTypeCount_comm {V : Type*} (G : SimpleGraph V) (i j : ℕ) :
    edgeTypeCount G i j = edgeTypeCount G j i := by
  rw [edgeTypeCount_def, edgeTypeCount_def]; congr 1; ext e; simp [isEdgeOfDegrees_comm]

theorem edgeTypeCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : ℕ) :
    edgeTypeCount G i j =
      #(G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ decide ((G.degree u = i ∧ G.degree v = j) ∨
          (G.degree u = j ∧ G.degree v = i)),
          fun u v ↦ by simp only [decide_eq_decide]; tauto⟩ e = true) := by
  have hset : {e ∈ G.edgeSet | IsEdgeOfDegrees G i j e} =
      ((G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ decide ((G.degree u = i ∧ G.degree v = j) ∨
          (G.degree u = j ∧ G.degree v = i)),
          fun u v ↦ by simp only [decide_eq_decide]; tauto⟩ e = true) : Set (Sym2 V)) := by
    ext e; simp only [Set.mem_sep_iff, Finset.mem_coe, Finset.mem_filter, G.mem_edgeFinset]
    refine and_congr_right fun _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => rw [isEdgeOfDegrees_mk_iff_degree]; exact decide_eq_true_iff.symm
  rw [edgeTypeCount_def, hset, Set.ncard_coe_finset]

theorem Iso.edgeTypeCount_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (i j : ℕ) :
    edgeTypeCount G i j = edgeTypeCount H i j := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  rw [edgeTypeCount_eq_card_filter, edgeTypeCount_eq_card_filter]
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, ?_, by induction b using Sym2.ind with | _ u v => simp⟩)
  · obtain ⟨ha_mem, ha_deg⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr ?_, ?_⟩
    · induction a using Sym2.ind with
      | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha_mem)
    · induction a using Sym2.ind with | _ u v => simpa [e.degree_eq] using ha_deg
  · obtain ⟨hb_mem, hb_deg⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ?_, ?_⟩
    · induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb_mem)
    · induction b using Sym2.ind with
      | _ u v =>
        have h1 : G.degree (e.symm u) = H.degree u := by
          rw [← e.degree_eq (e.symm u), e.apply_symm_apply]
        have h2 : G.degree (e.symm v) = H.degree v := by
          rw [← e.degree_eq (e.symm v), e.apply_symm_apply]
        simpa [h1, h2] using hb_deg

theorem edgeTypeCount_one_one_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) : edgeTypeCount G 1 1 = 0 := by
  rw [edgeTypeCount_def, Set.ncard_eq_zero]
  ext e; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro he hdeg; induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he; rw [isEdgeOfDegrees_mk_iff_or, or_self] at hdeg
    exact not_adj_deg_one_one hconn hn he hdeg

/-- Five-tuple `(x_{12}, x_{13}, x_{22}, x_{23}, x_{33})` of edge-type counts for graphs of
maximum degree at most `3`. -/
@[ext]
structure EdgeCounts where
  /-- Number `x_{12}` of `(1, 2)`-edges. -/ x12 : ℕ
  /-- Number `x_{13}` of `(1, 3)`-edges. -/ x13 : ℕ
  /-- Number `x_{22}` of `(2, 2)`-edges. -/ x22 : ℕ
  /-- Number `x_{23}` of `(2, 3)`-edges. -/ x23 : ℕ
  /-- Number `x_{33}` of `(3, 3)`-edges. -/ x33 : ℕ
  deriving DecidableEq, Repr

/-- The edge-type count record `(x_{12}, x_{13}, x_{22}, x_{23}, x_{33})` of `G`. -/
noncomputable def edgeCounts {V : Type*} (G : SimpleGraph V) : EdgeCounts :=
  ⟨edgeTypeCount G 1 2, edgeTypeCount G 1 3, edgeTypeCount G 2 2, edgeTypeCount G 2 3,
    edgeTypeCount G 3 3⟩

theorem edgeCounts_def {V : Type*} (G : SimpleGraph V) :
    edgeCounts G = ⟨edgeTypeCount G 1 2, edgeTypeCount G 1 3, edgeTypeCount G 2 2,
      edgeTypeCount G 2 3, edgeTypeCount G 3 3⟩ := rfl
@[simp, grind =] theorem edgeCounts_x12 {V : Type*} (G : SimpleGraph V) :
    (edgeCounts G).x12 = edgeTypeCount G 1 2 := rfl
@[simp, grind =] theorem edgeCounts_x13 {V : Type*} (G : SimpleGraph V) :
    (edgeCounts G).x13 = edgeTypeCount G 1 3 := rfl
@[simp, grind =] theorem edgeCounts_x22 {V : Type*} (G : SimpleGraph V) :
    (edgeCounts G).x22 = edgeTypeCount G 2 2 := rfl
@[simp, grind =] theorem edgeCounts_x23 {V : Type*} (G : SimpleGraph V) :
    (edgeCounts G).x23 = edgeTypeCount G 2 3 := rfl
@[simp, grind =] theorem edgeCounts_x33 {V : Type*} (G : SimpleGraph V) :
    (edgeCounts G).x33 = edgeTypeCount G 3 3 := rfl

theorem Iso.edgeCounts_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : edgeCounts G = edgeCounts H := by
  ext <;> simp [Iso.edgeTypeCount_eq e]

private def classifyDegPair (a b : ℕ) : Fin 5 :=
  if a = 1 ∧ b = 2 then 0 else if a = 1 ∧ b = 3 then 1
  else if a = 2 ∧ b = 2 then 2 else if a = 2 ∧ b = 3 then 3 else 4

private def edgeTypeIdx {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) : Fin 5 :=
  Sym2.lift ⟨fun u v ↦ classifyDegPair (min (G.degree u) (G.degree v))
    (max (G.degree u) (G.degree v)), fun u v ↦ by dsimp only; rw [min_comm, max_comm]⟩ e

private lemma min_max_pair_iff (x y i j : ℕ) (hij : i ≤ j) :
    (min x y = i ∧ max x y = j) ↔ ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) := by
  simp only [min_def, max_def]; split_ifs <;> omega

private lemma edge_degree_cases {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3)
    {u v : V} (hadj : G.Adj u v) :
    (min (G.degree u) (G.degree v) = 1 ∧ max (G.degree u) (G.degree v) = 2) ∨
    (min (G.degree u) (G.degree v) = 1 ∧ max (G.degree u) (G.degree v) = 3) ∨
    (min (G.degree u) (G.degree v) = 2 ∧ max (G.degree u) (G.degree v) = 2) ∨
    (min (G.degree u) (G.degree v) = 2 ∧ max (G.degree u) (G.degree v) = 3) ∨
    (min (G.degree u) (G.degree v) = 3 ∧ max (G.degree u) (G.degree v) = 3) := by
  have hu := degree_eq_one_or_two_or_three hconn hn hmax u
  have hv := degree_eq_one_or_two_or_three hconn hn hmax v
  have hnot11 := not_adj_degree_one_one hconn hn hadj
  simp only [min_def, max_def]; split_ifs <;> omega

private lemma fiber_sum_edgeTypeIdx {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) (k : Fin 5) (i j : ℕ) (hij : i ≤ j)
    (hiff : ∀ a b : ℕ, ((a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 3)) → (classifyDegPair a b = k ↔ (a = i ∧ b = j))) :
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeTypeIdx G e = k),
      Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v), fun _ _ ↦ hw _ _⟩ e =
      w i j * (edgeTypeCount G i j : ℝ) := by
  have hcard : #(G.edgeFinset.filter fun e ↦ edgeTypeIdx G e = k) = edgeTypeCount G i j := by
    rw [edgeTypeCount_eq_card_filter]; congr 1; ext e
    simp only [Finset.mem_filter]; refine and_congr_right fun he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      change classifyDegPair (min (G.degree u) (G.degree v)) (max (G.degree u) (G.degree v)) = k ↔
        decide ((G.degree u = i ∧ G.degree v = j) ∨ (G.degree u = j ∧ G.degree v = i)) = true
      rw [decide_eq_true_iff, hiff _ _ (edge_degree_cases hconn hn hmax (G.mem_edgeFinset.mp he)),
        min_max_pair_iff _ _ i j hij]
  rw [Finset.sum_congr rfl (g := fun _ ↦ w i j) (fun e he ↦ ?_), Finset.sum_const, nsmul_eq_mul,
    hcard, mul_comm]
  obtain ⟨heG, hek⟩ := Finset.mem_filter.mp he
  induction e using Sym2.ind with
  | _ u v =>
    have hcases := edge_degree_cases hconn hn hmax (G.mem_edgeFinset.mp heG)
    rcases (min_max_pair_iff _ _ i j hij).mp ((hiff _ _ hcases).mp hek) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · change w (G.degree u) (G.degree v) = w i j; rw [hu, hv]
    · change w (G.degree u) (G.degree v) = w i j; rw [hu, hv, hw]

/-- Decomposition of any symmetric degree-based edge sum on a connected graph of order `≥ 3` and
`maxDegree ≤ 3` into the five edge-type counts. -/
theorem edgeDegreeSum_eq_sum_edgeCounts {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw =
      w 1 2 * (edgeCounts G).x12 + w 1 3 * (edgeCounts G).x13 +
      w 2 2 * (edgeCounts G).x22 + w 2 3 * (edgeCounts G).x23 +
      w 3 3 * (edgeCounts G).x33 := by
  rw [SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def,
    ← Finset.sum_fiberwise_of_maps_to (g := edgeTypeIdx G) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _),
    show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))), Finset.sum_singleton]
  rw [fiber_sum_edgeTypeIdx hconn hn hmax w hw 0 1 2 (by omega) (by rintro a b (⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide),
    fiber_sum_edgeTypeIdx hconn hn hmax w hw 1 1 3 (by omega) (by rintro a b (⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide),
    fiber_sum_edgeTypeIdx hconn hn hmax w hw 2 2 2 (by omega) (by rintro a b (⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide),
    fiber_sum_edgeTypeIdx hconn hn hmax w hw 3 2 3 (by omega) (by rintro a b (⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide),
    fiber_sum_edgeTypeIdx hconn hn hmax w hw 4 3 3 (by omega) (by rintro a b (⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)]
  simp only [edgeCounts_x12, edgeCounts_x13, edgeCounts_x22, edgeCounts_x23, edgeCounts_x33]; ring

/-- Size equation (`m = x_{12} + x_{13} + x_{22} + x_{23} + x_{33}`) via `edgeFinset`. -/
theorem card_edgeFinset_eq_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3) :
    #G.edgeFinset = (edgeCounts G).x12 + (edgeCounts G).x13 + (edgeCounts G).x22 +
      (edgeCounts G).x23 + (edgeCounts G).x33 := by
  have h := edgeDegreeSum_eq_sum_edgeCounts hconn hn hmax (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  rw [G.edgeDegreeSum_const 1, mul_one] at h
  exact_mod_cast (show (#G.edgeFinset : ℝ) = (((edgeCounts G).x12 + (edgeCounts G).x13 +
    (edgeCounts G).x22 + (edgeCounts G).x23 + (edgeCounts G).x33 : ℕ) : ℝ) by push_cast; linarith)

/-- Size equation (`m = x_{12} + x_{13} + x_{22} + x_{23} + x_{33}`) via `edgeSet.ncard`. -/
theorem ncard_edgeSet_eq_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) :
    G.edgeSet.ncard = (edgeCounts G).x12 + (edgeCounts G).x13 + (edgeCounts G).x22 +
      (edgeCounts G).x23 + (edgeCounts G).x33 := by
  classical
  have hmax : G.maxDegree ≤ 3 := G.maxDegree_le_of_forall_degree_le 3 fun v ↦ by
    rw [← ncard_neighborSet_eq_degree]; exact hdeg v
  rw [ncard_edgeSet_eq_card_edgeFinset]; exact card_edgeFinset_eq_sum hconn hn hmax

private lemma indicator_degree_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3)
    (r : ℕ) (hr : r ∈ ({1, 2, 3} : Set ℕ)) :
    G.edgeDegreeSum (fun x y ↦ (if x = r then (1 : ℝ) else 0) + (if y = r then 1 else 0))
      (fun _ _ ↦ add_comm _ _) = (r : ℝ) * (G.degreeCount r : ℝ) := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [G.edgeDegreeSum_add_eq_sum_degree_mul (fun x ↦ if x = r then (1 : ℝ) else 0),
    ← G.vertexDegreeFunctionIndex_def (fun d ↦ (d : ℝ) * (if d = r then 1 else 0)),
    G.vertexDegreeFunctionIndex_eq_sum_Icc_degreeCount hconn hmax,
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  rcases hr with rfl | rfl | rfl <;> norm_num <;> ring

/-- Degree-`1` vertex count equation: `n_1 = x_{12} + x_{13}`. -/
theorem degreeCount_one_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3) :
    G.degreeCount 1 = (edgeCounts G).x12 + (edgeCounts G).x13 := by
  have h1 := indicator_degree_sum hconn hn hmax 1 (by simp)
  rw [edgeDegreeSum_eq_sum_edgeCounts hconn hn hmax] at h1
  exact_mod_cast (show ((G.degreeCount 1 : ℕ) : ℝ) = (((edgeCounts G).x12 +
    (edgeCounts G).x13 : ℕ) : ℝ) by push_cast; simp at h1 ⊢; linarith)

/-- Degree-`2` vertex count equation in `ℕ`: `2 * n_2 = x_{12} + 2 * x_{22} + x_{23}`. -/
theorem two_mul_degreeCount_two_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3) :
    2 * G.degreeCount 2 =
      (edgeCounts G).x12 + 2 * (edgeCounts G).x22 + (edgeCounts G).x23 := by
  have h1 := indicator_degree_sum hconn hn hmax 2 (by simp)
  rw [edgeDegreeSum_eq_sum_edgeCounts hconn hn hmax] at h1
  exact_mod_cast (show ((2 * G.degreeCount 2 : ℕ) : ℝ) = (((edgeCounts G).x12 +
    2 * (edgeCounts G).x22 + (edgeCounts G).x23 : ℕ) : ℝ) by push_cast; simp at h1 ⊢; linarith)

theorem degreeCount_two_eq_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3) :
    (G.degreeCount 2 : ℝ) =
      ((edgeCounts G).x12 + 2 * (edgeCounts G).x22 + (edgeCounts G).x23) / 2 := by
  have h : ((2 * G.degreeCount 2 : ℕ) : ℝ) = (((edgeCounts G).x12 +
      2 * (edgeCounts G).x22 + (edgeCounts G).x23 : ℕ) : ℝ) :=
    by exact_mod_cast two_mul_degreeCount_two_eq hconn hn hmax
  push_cast at h; linarith

/-- Degree-`3` vertex count equation in `ℕ`: `3 * n_3 = x_{13} + x_{23} + 2 * x_{33}`. -/
theorem three_mul_degreeCount_three_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3) :
    3 * G.degreeCount 3 =
      (edgeCounts G).x13 + (edgeCounts G).x23 + 2 * (edgeCounts G).x33 := by
  have h1 := indicator_degree_sum hconn hn hmax 3 (by simp)
  rw [edgeDegreeSum_eq_sum_edgeCounts hconn hn hmax] at h1
  exact_mod_cast (show ((3 * G.degreeCount 3 : ℕ) : ℝ) = (((edgeCounts G).x13 +
    (edgeCounts G).x23 + 2 * (edgeCounts G).x33 : ℕ) : ℝ) by push_cast; simp at h1 ⊢; linarith)

theorem degreeCount_three_eq_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3) :
    (G.degreeCount 3 : ℝ) =
      ((edgeCounts G).x13 + (edgeCounts G).x23 + 2 * (edgeCounts G).x33) / 3 := by
  have h : ((3 * G.degreeCount 3 : ℕ) : ℝ) = (((edgeCounts G).x13 +
      (edgeCounts G).x23 + 2 * (edgeCounts G).x33 : ℕ) : ℝ) :=
    by exact_mod_cast three_mul_degreeCount_three_eq hconn hn hmax
  push_cast at h; linarith

theorem card_eq_sum_degreeCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree ≤ 3) :
    Fintype.card V = G.degreeCount 1 + G.degreeCount 2 + G.degreeCount 3 := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h := G.sum_Icc_degreeCount_eq_card hconn hmax
  rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at h
  omega

/-- Cleared-denominator order identity:
`6 n = 9 x_{12} + 8 x_{13} + 6 x_{22} + 5 x_{23} + 4 x_{33}`. -/
theorem six_mul_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) :
    6 * Fintype.card V = 9 * (edgeCounts G).x12 + 8 * (edgeCounts G).x13 +
      6 * (edgeCounts G).x22 + 5 * (edgeCounts G).x23 + 4 * (edgeCounts G).x33 := by
  classical
  have hmax : G.maxDegree ≤ 3 := G.maxDegree_le_of_forall_degree_le 3 fun v ↦ by
    rw [← ncard_neighborSet_eq_degree]; exact hdeg v
  have hc := card_eq_sum_degreeCount hconn hn hmax
  have h1 := degreeCount_one_eq hconn hn hmax
  have h2 := two_mul_degreeCount_two_eq hconn hn hmax
  have h3 := three_mul_degreeCount_three_eq hconn hn hmax
  omega

/-- Real order identity:
`n = (3/2) x_{12} + (4/3) x_{13} + x_{22} + (5/6) x_{23} + (2/3) x_{33}`. -/
theorem card_eq_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) :
    (Fintype.card V : ℝ) =
      3 / 2 * (edgeCounts G).x12 + 4 / 3 * (edgeCounts G).x13 + (edgeCounts G).x22 +
      5 / 6 * (edgeCounts G).x23 + 2 / 3 * (edgeCounts G).x33 := by
  have h : ((6 * Fintype.card V : ℕ) : ℝ) = ((9 * (edgeCounts G).x12 + 8 * (edgeCounts G).x13 +
      6 * (edgeCounts G).x22 + 5 * (edgeCounts G).x23 + 4 * (edgeCounts G).x33 : ℕ) : ℝ) :=
    by exact_mod_cast six_mul_card_eq hconn hn hdeg
  push_cast at h; linarith

theorem IsChemicalGraph.degreeCount_one_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) :
    G.degreeCount 1 = (edgeCounts G).x12 + (edgeCounts G).x13 :=
  Papers.arxiv_2501_02246.degreeCount_one_eq hG.connected
    (by have := hG.seven_le_card; omega) hG.maxDegree_le_three
theorem IsChemicalGraph.two_mul_degreeCount_two_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) :
    2 * G.degreeCount 2 = (edgeCounts G).x12 + 2 * (edgeCounts G).x22 + (edgeCounts G).x23 :=
  Papers.arxiv_2501_02246.two_mul_degreeCount_two_eq hG.connected
    (by have := hG.seven_le_card; omega) hG.maxDegree_le_three
theorem IsChemicalGraph.three_mul_degreeCount_three_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) :
    3 * G.degreeCount 3 = (edgeCounts G).x13 + (edgeCounts G).x23 + 2 * (edgeCounts G).x33 :=
  Papers.arxiv_2501_02246.three_mul_degreeCount_three_eq hG.connected
    (by have := hG.seven_le_card; omega) hG.maxDegree_le_three
theorem IsChemicalGraph.six_mul_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) :
    6 * Fintype.card V = 9 * (edgeCounts G).x12 + 8 * (edgeCounts G).x13 +
      6 * (edgeCounts G).x22 + 5 * (edgeCounts G).x23 + 4 * (edgeCounts G).x33 :=
  Papers.arxiv_2501_02246.six_mul_card_eq hG.connected
    (by have := hG.seven_le_card; omega) hG.ncard_neighborSet_le_three
theorem IsChemicalGraph.card_eq_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) :
    (Fintype.card V : ℝ) =
      3 / 2 * (edgeCounts G).x12 + 4 / 3 * (edgeCounts G).x13 + (edgeCounts G).x22 +
      5 / 6 * (edgeCounts G).x23 + 2 / 3 * (edgeCounts G).x33 :=
  Papers.arxiv_2501_02246.card_eq_real hG.connected
    (by have := hG.seven_le_card; omega) hG.ncard_neighborSet_le_three
theorem IsChemicalGraph.ncard_edgeSet_eq_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) :
    G.edgeSet.ncard = (edgeCounts G).x12 + (edgeCounts G).x13 + (edgeCounts G).x22 +
      (edgeCounts G).x23 + (edgeCounts G).x33 :=
  Papers.arxiv_2501_02246.ncard_edgeSet_eq_sum hG.connected
    (by have := hG.seven_le_card; omega) hG.ncard_neighborSet_le_three
theorem IsChemicalGraph.card_edgeFinset_eq_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsChemicalGraph G) :
    #G.edgeFinset = (edgeCounts G).x12 + (edgeCounts G).x13 + (edgeCounts G).x22 +
      (edgeCounts G).x23 + (edgeCounts G).x33 :=
  Papers.arxiv_2501_02246.card_edgeFinset_eq_sum hG.connected
    (by have := hG.seven_le_card; omega) hG.maxDegree_le_three

/-- Every connected graph of order `≥ 7` and maximum degree `≤ 3` satisfies `2 m ≤ 3 n`. -/
theorem two_mul_ncard_edgeSet_le_three_mul_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) :
    2 * G.edgeSet.ncard ≤ 3 * Fintype.card V := by
  have h6 := six_mul_card_eq hconn (by omega) hdeg
  have hm := ncard_edgeSet_eq_sum hconn (by omega) hdeg; omega

/-- Dense-graph classification (`2 m = 3 n`): `G` is `3`-regular with `x_{33} = m` and all other
edge counts `0`. -/
theorem edgeCounts_of_two_mul_eq_three_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (hdense : 2 * G.edgeSet.ncard = 3 * Fintype.card V) :
    edgeCounts G = ⟨0, 0, 0, 0, G.edgeSet.ncard⟩ := by
  have h6 := six_mul_card_eq hconn (by omega) hdeg
  have hm := ncard_edgeSet_eq_sum hconn (by omega) hdeg; ext <;> dsimp only <;> omega

private lemma two_le_degreeCount_of_edgeTypeCount_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : 0 < edgeTypeCount G d d) : 2 ≤ G.degreeCount d := by
  rw [edgeTypeCount_def, Set.ncard_pos] at h
  obtain ⟨e, he, hedeg⟩ := h
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rw [isEdgeOfDegrees_mk_iff_degree, or_self] at hedeg
    rw [SimpleGraph.degreeCount_def]
    exact Finset.one_lt_card_iff.mpr ⟨u, v,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedeg.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedeg.2⟩, G.ne_of_adj he⟩

/-- Dense-graph classification (`2 m + 1 = 3 n`): `x_{23} = 2`, `x_{33} = m - 2`, and all other
edge counts `0`. -/
theorem edgeCounts_of_two_mul_add_one_eq_three_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (hdense : 2 * G.edgeSet.ncard + 1 = 3 * Fintype.card V) :
    edgeCounts G = ⟨0, 0, 0, 2, G.edgeSet.ncard - 2⟩ := by
  classical
  have hmax : G.maxDegree ≤ 3 := G.maxDegree_le_of_forall_degree_le 3 fun v ↦ by
    rw [← ncard_neighborSet_eq_degree]; exact hdeg v
  have h6 := six_mul_card_eq hconn (by omega) hdeg
  have hm := ncard_edgeSet_eq_sum hconn (by omega) hdeg
  have hn2 := two_mul_degreeCount_two_eq hconn (by omega) hmax
  have hcomb : 5 * (edgeCounts G).x12 + 4 * (edgeCounts G).x13 + 2 * (edgeCounts G).x22 +
      (edgeCounts G).x23 = 2 := by
    have h4m : 4 * G.edgeSet.ncard + 2 = 6 * Fintype.card V := by omega
    rw [h6, hm] at h4m; clear h6 hdense hn2; omega
  clear h6 hdense
  have hx12 : (edgeCounts G).x12 = 0 := by clear hm hn2 hmax hconn hn hdeg; omega
  have hx13 : (edgeCounts G).x13 = 0 := by clear hm hn2 hmax hconn hn hdeg; omega
  have hx22 : (edgeCounts G).x22 = 0 := by
    by_contra hne
    have hpos : 0 < (edgeCounts G).x22 := Nat.pos_of_ne_zero hne
    have h2 : 2 ≤ G.degreeCount 2 :=
      two_le_degreeCount_of_edgeTypeCount_pos (by rwa [← edgeCounts_x22])
    clear hm hmax hconn hn hdeg; omega
  clear hn2 hmax hconn hn hdeg
  have hx23 : (edgeCounts G).x23 = 2 := by omega
  have hx33 : (edgeCounts G).x33 = G.edgeSet.ncard - 2 := by omega
  ext <;> assumption

/-- Dense-graph classification (`2 m + 2 = 3 n`): the edge counts are one of
`(0, 1, 0, 0, m - 1)`, `(0, 0, 0, 4, m - 4)`, or `(0, 0, 1, 2, m - 3)`. -/
theorem edgeCounts_of_two_mul_add_two_eq_three_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 7 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (hdense : 2 * G.edgeSet.ncard + 2 = 3 * Fintype.card V) :
    edgeCounts G = ⟨0, 1, 0, 0, G.edgeSet.ncard - 1⟩ ∨
    edgeCounts G = ⟨0, 0, 0, 4, G.edgeSet.ncard - 4⟩ ∨
    edgeCounts G = ⟨0, 0, 1, 2, G.edgeSet.ncard - 3⟩ := by
  classical
  have hmax : G.maxDegree ≤ 3 := G.maxDegree_le_of_forall_degree_le 3 fun v ↦ by
    rw [← ncard_neighborSet_eq_degree]; exact hdeg v
  have h6 := six_mul_card_eq hconn (by omega) hdeg
  have hm := ncard_edgeSet_eq_sum hconn (by omega) hdeg
  have hn2 := two_mul_degreeCount_two_eq hconn (by omega) hmax
  have hcomb : 5 * (edgeCounts G).x12 + 4 * (edgeCounts G).x13 + 2 * (edgeCounts G).x22 +
      (edgeCounts G).x23 = 4 := by
    have h4m : 4 * G.edgeSet.ncard + 4 = 6 * Fintype.card V := by omega
    rw [h6, hm] at h4m; clear h6 hdense hn2; omega
  have hnot_cyc : ¬ ((edgeCounts G).x12 = 0 ∧ (edgeCounts G).x13 = 0 ∧
      (edgeCounts G).x22 = 2 ∧ (edgeCounts G).x23 = 0) := by
    rintro ⟨hx12, hx13, hx22, hx23⟩
    have hx22_pos : 0 < edgeTypeCount G 2 2 := by rw [← edgeCounts_x22, hx22]; omega
    rw [edgeTypeCount_def, Set.ncard_pos] at hx22_pos
    obtain ⟨e₀, _, hedeg⟩ := hx22_pos
    have hex2 : ∃ u₀ : V, G.degree u₀ = 2 := by
      induction e₀ using Sym2.ind with
      | _ u v => rw [isEdgeOfDegrees_mk_iff_degree] at hedeg; exact ⟨u, by omega⟩
    obtain ⟨u₀, hu₀⟩ := hex2
    have hstep : ∀ {a b : V}, G.Adj a b → G.degree a = 2 → G.degree b = 2 := by
      intro a b hab ha2
      have hp : 0 < edgeTypeCount G (G.degree a) (G.degree b) := by
        rw [edgeTypeCount_def, Set.ncard_pos]
        exact ⟨s(a, b), G.mem_edgeSet.mpr hab, (isEdgeOfDegrees_mk_iff_degree G _ _ a b).mpr
          (Or.inl ⟨rfl, rfl⟩)⟩
      rcases degree_eq_one_or_two_or_three hconn (by omega) hmax b with hb1 | hb2 | hb3
      · rw [ha2, hb1, edgeTypeCount_comm, ← edgeCounts_x12, hx12] at hp; omega
      · exact hb2
      · rw [ha2, hb3, ← edgeCounts_x23, hx23] at hp; omega
    have hall2 : ∀ v : V, G.degree v = 2 := fun v ↦ by
      obtain ⟨p⟩ := hconn u₀ v
      have hw : ∀ {a b : V} (q : G.Walk a b), G.degree a = 2 → G.degree b = 2 := by
        intro a b q; induction q with
        | nil => exact id
        | @cons x y z hxy r ih => exact fun hx ↦ ih (hstep hxy hx)
      exact hw p hu₀
    have hn1 : G.degreeCount 1 = 0 := by
      rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; simp [hall2 v]
    have hn3 : G.degreeCount 3 = 0 := by
      rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; simp [hall2 v]
    have hc := card_eq_sum_degreeCount hconn (by omega) hmax
    omega
  clear h6 hdense hn2 hmax hconn hn hdeg
  have hx12 : (edgeCounts G).x12 = 0 := by clear hm hnot_cyc; omega
  rcases (by clear hm hnot_cyc; omega : (edgeCounts G).x13 = 1 ∨ (edgeCounts G).x13 = 0) with
      hx13 | hx13
  · have hx22 : (edgeCounts G).x22 = 0 := by clear hm hnot_cyc; omega
    have hx23 : (edgeCounts G).x23 = 0 := by clear hm hnot_cyc; omega
    have hx33 : (edgeCounts G).x33 = G.edgeSet.ncard - 1 := by clear hnot_cyc; omega
    left; ext <;> assumption
  · rcases (by clear hm hnot_cyc; omega :
        (edgeCounts G).x22 = 0 ∨ (edgeCounts G).x22 = 1 ∨ (edgeCounts G).x22 = 2) with
      hx22 | hx22 | hx22
    · have hx23 : (edgeCounts G).x23 = 4 := by clear hm hnot_cyc; omega
      have hx33 : (edgeCounts G).x33 = G.edgeSet.ncard - 4 := by clear hnot_cyc; omega
      right; left; ext <;> assumption
    · have hx23 : (edgeCounts G).x23 = 2 := by clear hm hnot_cyc; omega
      have hx33 : (edgeCounts G).x33 = G.edgeSet.ncard - 3 := by clear hnot_cyc; omega
      right; right; ext <;> assumption
    · have hx23 : (edgeCounts G).x23 = 0 := by clear hm hnot_cyc; omega
      exact False.elim (hnot_cyc ⟨hx12, hx13, hx22, hx23⟩)

/-! ### 3. Topological Indices, Complement, Extremality, and `edgeDegreeSum` Bridge -/

/-- A **degree-based topological index** on graphs of maximum degree at most `3`, specified by
real weights `(c_{12}, c_{13}, c_{22}, c_{23}, c_{33})`. -/
@[ext]
structure TopologicalIndex where
  /-- Weight `c_{12}` of a `(1, 2)`-edge. -/ c12 : ℝ
  /-- Weight `c_{13}` of a `(1, 3)`-edge. -/ c13 : ℝ
  /-- Weight `c_{22}` of a `(2, 2)`-edge. -/ c22 : ℝ
  /-- Weight `c_{23}` of a `(2, 3)`-edge. -/ c23 : ℝ
  /-- Weight `c_{33}` of a `(3, 3)`-edge. -/ c33 : ℝ

/-- Evaluates a `TopologicalIndex` on an `EdgeCounts` record. -/
def TopologicalIndex.evalCounts (f : TopologicalIndex) (x : EdgeCounts) : ℝ :=
  f.c12 * x.x12 + f.c13 * x.x13 + f.c22 * x.x22 + f.c23 * x.x23 + f.c33 * x.x33
theorem TopologicalIndex.evalCounts_def (f : TopologicalIndex) (x : EdgeCounts) :
    f.evalCounts x =
      f.c12 * x.x12 + f.c13 * x.x13 + f.c22 * x.x22 + f.c23 * x.x23 + f.c33 * x.x33 := rfl
@[simp, grind =] theorem TopologicalIndex.evalCounts_mk (f : TopologicalIndex)
    (x12 x13 x22 x23 x33 : ℕ) : f.evalCounts ⟨x12, x13, x22, x23, x33⟩ =
      f.c12 * x12 + f.c13 * x13 + f.c22 * x22 + f.c23 * x23 + f.c33 * x33 := rfl

/-- Evaluates a `TopologicalIndex` on a simple graph `G` via `edgeCounts G`. -/
noncomputable def TopologicalIndex.evalGraph {V : Type*} (f : TopologicalIndex)
    (G : SimpleGraph V) : ℝ := f.evalCounts (edgeCounts G)
theorem TopologicalIndex.evalGraph_def {V : Type*} (f : TopologicalIndex)
    (G : SimpleGraph V) : f.evalGraph G = f.evalCounts (edgeCounts G) := rfl
theorem Iso.evalGraph_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : TopologicalIndex) :
    f.evalGraph G = f.evalGraph H := by
  rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def, Iso.edgeCounts_eq e]

/-- Constructs a `TopologicalIndex` from a general degree-pair weight kernel `w : ℕ → ℕ → ℝ`. -/
def TopologicalIndex.ofWeight (w : ℕ → ℕ → ℝ) : TopologicalIndex :=
  ⟨w 1 2, w 1 3, w 2 2, w 2 3, w 3 3⟩
theorem TopologicalIndex.ofWeight_def (w : ℕ → ℕ → ℝ) :
    TopologicalIndex.ofWeight w = ⟨w 1 2, w 1 3, w 2 2, w 2 3, w 3 3⟩ := rfl
@[simp, grind =] theorem TopologicalIndex.ofWeight_c12 (w : ℕ → ℕ → ℝ) :
    (TopologicalIndex.ofWeight w).c12 = w 1 2 := rfl
@[simp, grind =] theorem TopologicalIndex.ofWeight_c13 (w : ℕ → ℕ → ℝ) :
    (TopologicalIndex.ofWeight w).c13 = w 1 3 := rfl
@[simp, grind =] theorem TopologicalIndex.ofWeight_c22 (w : ℕ → ℕ → ℝ) :
    (TopologicalIndex.ofWeight w).c22 = w 2 2 := rfl
@[simp, grind =] theorem TopologicalIndex.ofWeight_c23 (w : ℕ → ℕ → ℝ) :
    (TopologicalIndex.ofWeight w).c23 = w 2 3 := rfl
@[simp, grind =] theorem TopologicalIndex.ofWeight_c33 (w : ℕ → ℕ → ℝ) :
    (TopologicalIndex.ofWeight w).c33 = w 3 3 := rfl

/-- Bridge theorem: on any connected graph of order `≥ 3` and maximum degree `≤ 3`, evaluating
`TopologicalIndex.ofWeight w` agrees with `SimpleGraph.edgeDegreeSum w hw`. -/
theorem TopologicalIndex.ofWeight_evalGraph_eq_edgeDegreeSum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hmax : G.maxDegree ≤ 3) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (TopologicalIndex.ofWeight w).evalGraph G = G.edgeDegreeSum w hw := by
  rw [edgeDegreeSum_eq_sum_edgeCounts hconn hn hmax w hw, evalGraph_def, evalCounts_def]; simp

theorem IsChemicalGraph.ofWeight_evalGraph_eq_edgeDegreeSum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsChemicalGraph G) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    (TopologicalIndex.ofWeight w).evalGraph G = G.edgeDegreeSum w hw :=
  TopologicalIndex.ofWeight_evalGraph_eq_edgeDegreeSum hG.connected
    (by have := hG.seven_le_card; omega) hG.maxDegree_le_three w hw

/-- The **complement** `\overline{f}` of a degree-based topological index `f`, negating all five
edge weights. -/
def TopologicalIndex.compl (f : TopologicalIndex) : TopologicalIndex :=
  ⟨-f.c12, -f.c13, -f.c22, -f.c23, -f.c33⟩
theorem TopologicalIndex.compl_def (f : TopologicalIndex) :
    f.compl = ⟨-f.c12, -f.c13, -f.c22, -f.c23, -f.c33⟩ := rfl
@[simp, grind =] theorem TopologicalIndex.compl_c12 (f : TopologicalIndex) :
    f.compl.c12 = -f.c12 := rfl
@[simp, grind =] theorem TopologicalIndex.compl_c13 (f : TopologicalIndex) :
    f.compl.c13 = -f.c13 := rfl
@[simp, grind =] theorem TopologicalIndex.compl_c22 (f : TopologicalIndex) :
    f.compl.c22 = -f.c22 := rfl
@[simp, grind =] theorem TopologicalIndex.compl_c23 (f : TopologicalIndex) :
    f.compl.c23 = -f.c23 := rfl
@[simp, grind =] theorem TopologicalIndex.compl_c33 (f : TopologicalIndex) :
    f.compl.c33 = -f.c33 := rfl
@[simp, grind =] theorem TopologicalIndex.compl_evalCounts (f : TopologicalIndex) (x : EdgeCounts) :
    f.compl.evalCounts x = -f.evalCounts x := by
  simp only [evalCounts_def, compl_c12, compl_c13, compl_c22, compl_c23, compl_c33]; ring
@[simp, grind =] theorem TopologicalIndex.compl_evalGraph {V : Type*}
    (f : TopologicalIndex) (G : SimpleGraph V) : f.compl.evalGraph G = -f.evalGraph G := by
  simp [evalGraph_def]
@[simp, grind =] theorem TopologicalIndex.compl_compl (f : TopologicalIndex) :
    f.compl.compl = f := by ext <;> simp

/-- `Maximizes f G` holds if `G` is a chemical graph maximizing `f` among all chemical graphs on `V`
of the same size as `G`. -/
def Maximizes {V : Type*} [Fintype V] (f : TopologicalIndex) (G : SimpleGraph V) : Prop :=
  IsChemicalGraph G ∧
    ∀ H : SimpleGraph V, IsChemicalGraph H → H.edgeSet.ncard = G.edgeSet.ncard →
      f.evalGraph H ≤ f.evalGraph G
theorem maximizes_def {V : Type*} [Fintype V] (f : TopologicalIndex) (G : SimpleGraph V) :
    Maximizes f G ↔ IsChemicalGraph G ∧
      ∀ H : SimpleGraph V, IsChemicalGraph H → H.edgeSet.ncard = G.edgeSet.ncard →
        f.evalGraph H ≤ f.evalGraph G := Iff.rfl

/-- `Minimizes f G` holds if `G` is a chemical graph minimizing `f` among all chemical graphs on `V`
of the same size as `G`. -/
def Minimizes {V : Type*} [Fintype V] (f : TopologicalIndex) (G : SimpleGraph V) : Prop :=
  IsChemicalGraph G ∧
    ∀ H : SimpleGraph V, IsChemicalGraph H → H.edgeSet.ncard = G.edgeSet.ncard →
      f.evalGraph G ≤ f.evalGraph H
theorem minimizes_def {V : Type*} [Fintype V] (f : TopologicalIndex) (G : SimpleGraph V) :
    Minimizes f G ↔ IsChemicalGraph G ∧
      ∀ H : SimpleGraph V, IsChemicalGraph H → H.edgeSet.ncard = G.edgeSet.ncard →
        f.evalGraph G ≤ f.evalGraph H := Iff.rfl

/-- A chemical graph `G` is **extremal** for `f` if it maximizes `f` or `f.compl` over all
chemical graphs of the same order and size as `G`. -/
def IsExtremal {V : Type*} [Fintype V] (f : TopologicalIndex) (G : SimpleGraph V) : Prop :=
  Maximizes f G ∨ Maximizes f.compl G
theorem isExtremal_def {V : Type*} [Fintype V] (f : TopologicalIndex) (G : SimpleGraph V) :
    IsExtremal f G ↔ Maximizes f G ∨ Maximizes f.compl G := Iff.rfl

/-- Set of extremal chemical graphs on `V` for the topological index `f`. -/
def extremalSet (V : Type*) [Fintype V] (f : TopologicalIndex) : Set (SimpleGraph V) :=
  {G | IsExtremal f G}
theorem extremalSet_def (V : Type*) [Fintype V] (f : TopologicalIndex) :
    extremalSet V f = {G | IsExtremal f G} := rfl
@[simp, grind =] theorem mem_extremalSet_iff {V : Type*} [Fintype V] (f : TopologicalIndex)
    (G : SimpleGraph V) : G ∈ extremalSet V f ↔ IsExtremal f G := Iff.rfl
@[simp, grind =] theorem maximizes_compl_iff_minimizes {V : Type*} [Fintype V]
    (f : TopologicalIndex) (G : SimpleGraph V) : Maximizes f.compl G ↔ Minimizes f G := by
  simp only [maximizes_def, minimizes_def, TopologicalIndex.compl_evalGraph, neg_le_neg_iff]
@[simp] theorem minimizes_compl_iff_maximizes {V : Type*} [Fintype V] (f : TopologicalIndex)
    (G : SimpleGraph V) : Minimizes f.compl G ↔ Maximizes f G := by
  rw [← maximizes_compl_iff_minimizes, TopologicalIndex.compl_compl]
theorem isExtremal_iff_maximizes_or_minimizes {V : Type*} [Fintype V] (f : TopologicalIndex)
    (G : SimpleGraph V) : IsExtremal f G ↔ Maximizes f G ∨ Minimizes f G := by
  rw [isExtremal_def, maximizes_compl_iff_minimizes]
@[simp] theorem isExtremal_compl_iff {V : Type*} [Fintype V] (f : TopologicalIndex)
    (G : SimpleGraph V) : IsExtremal f.compl G ↔ IsExtremal f G := by
  rw [isExtremal_def, isExtremal_def, TopologicalIndex.compl_compl, or_comm]

theorem Iso.maximizes_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : TopologicalIndex) :
    Maximizes f G ↔ Maximizes f H := by
  refine ⟨fun ⟨hG, hmax⟩ ↦ ⟨(Iso.isChemicalGraph_iff e).mp hG, fun H' hH' hm' ↦ ?_⟩,
    fun ⟨hH, hmax⟩ ↦ ⟨(Iso.isChemicalGraph_iff e).mpr hH, fun G' hG' hm' ↦ ?_⟩⟩
  · let iso' : H' ≃g H'.map e.toEquiv.symm.toEmbedding := SimpleGraph.Iso.map e.toEquiv.symm H'
    exact (Iso.evalGraph_eq iso' f).trans_le ((hmax _ ((Iso.isChemicalGraph_iff iso').mp hH')
      (by rw [← iso_ncard_edgeSet_eq iso', hm', iso_ncard_edgeSet_eq e])).trans_eq
      (Iso.evalGraph_eq e f))
  · let iso' : G' ≃g G'.map e.toEquiv.toEmbedding := SimpleGraph.Iso.map e.toEquiv G'
    exact (Iso.evalGraph_eq iso' f).trans_le ((hmax _ ((Iso.isChemicalGraph_iff iso').mp hG')
      (by rw [← iso_ncard_edgeSet_eq iso', hm', ← iso_ncard_edgeSet_eq e])).trans_eq
      (Iso.evalGraph_eq e f).symm)

theorem Iso.minimizes_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : TopologicalIndex) :
    Minimizes f G ↔ Minimizes f H := by
  rw [← maximizes_compl_iff_minimizes, ← maximizes_compl_iff_minimizes]
  exact Iso.maximizes_iff e f.compl

theorem Iso.isExtremal_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : TopologicalIndex) :
    IsExtremal f G ↔ IsExtremal f H := by
  rw [isExtremal_def, isExtremal_def, Iso.maximizes_iff e, Iso.maximizes_iff e]

/-- Cross-carrier equivalence: maximizing `f` among chemical graphs on `V` of the same size is
equivalent to maximizing `f` across chemical graphs on any finite vertex type `W` of the same
order and size. -/
theorem maximizes_iff_forall_fintype.{u} {V : Type*} [Fintype V] (f : TopologicalIndex)
    (G : SimpleGraph V) :
    Maximizes f G ↔ IsChemicalGraph G ∧
      ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
        IsChemicalGraph H → Fintype.card W = Fintype.card V →
        H.edgeSet.ncard = G.edgeSet.ncard → f.evalGraph H ≤ f.evalGraph G := by
  refine ⟨fun ⟨hG, hmax⟩ ↦ ⟨hG, fun {W} _ H hH hcard hm ↦ ?_⟩,
    fun ⟨hG, hmax⟩ ↦ ⟨hG, fun H hH hm ↦ ?_⟩⟩
  · let eqv : W ≃ V := (Fintype.equivFin W).trans
      ((Fin.castOrderIso hcard).toEquiv.trans (Fintype.equivFin V).symm)
    let iso' : H ≃g H.map eqv.toEmbedding := SimpleGraph.Iso.map eqv H
    exact (Iso.evalGraph_eq iso' f).trans_le (hmax _ ((Iso.isChemicalGraph_iff iso').mp hH)
      (by rw [← iso_ncard_edgeSet_eq iso', hm]))
  · let eqv : V ≃ ULift.{u} (Fin (Fintype.card V)) := (Fintype.equivFin V).trans Equiv.ulift.symm
    let iso' : H ≃g H.map eqv.toEmbedding := SimpleGraph.Iso.map eqv H
    exact (Iso.evalGraph_eq iso' f).trans_le (hmax _ ((Iso.isChemicalGraph_iff iso').mp hH)
      (by simp) (by rw [← iso_ncard_edgeSet_eq iso', hm]))

theorem minimizes_iff_forall_fintype.{u} {V : Type*} [Fintype V] (f : TopologicalIndex)
    (G : SimpleGraph V) :
    Minimizes f G ↔ IsChemicalGraph G ∧
      ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
        IsChemicalGraph H → Fintype.card W = Fintype.card V →
        H.edgeSet.ncard = G.edgeSet.ncard → f.evalGraph G ≤ f.evalGraph H := by
  rw [← maximizes_compl_iff_minimizes, maximizes_iff_forall_fintype.{u}]
  simp only [TopologicalIndex.compl_evalGraph, neg_le_neg_iff]

/-! ### 4. `(A, k)`-Transforms and `(n, m)`-Preserving Vectors -/

/-- Five-tuple `(a_{12}, a_{13}, a_{22}, a_{23}, a_{33})` of integer edge-count increments. -/
@[ext]
structure IntEdgeVec where
  /-- Increment `a_{12}` on `(1, 2)`-edges. -/ a12 : ℤ
  /-- Increment `a_{13}` on `(1, 3)`-edges. -/ a13 : ℤ
  /-- Increment `a_{22}` on `(2, 2)`-edges. -/ a22 : ℤ
  /-- Increment `a_{23}` on `(2, 3)`-edges. -/ a23 : ℤ
  /-- Increment `a_{33}` on `(3, 3)`-edges. -/ a33 : ℤ
  deriving DecidableEq, Repr

/-- Casts an `EdgeCounts` record of natural numbers into `IntEdgeVec`. -/
def EdgeCounts.toIntVec (x : EdgeCounts) : IntEdgeVec := ⟨x.x12, x.x13, x.x22, x.x23, x.x33⟩
theorem EdgeCounts.toIntVec_def (x : EdgeCounts) :
    x.toIntVec = ⟨x.x12, x.x13, x.x22, x.x23, x.x33⟩ := rfl
@[simp, grind =] theorem EdgeCounts.toIntVec_a12 (x : EdgeCounts) : x.toIntVec.a12 = x.x12 := rfl
@[simp, grind =] theorem EdgeCounts.toIntVec_a13 (x : EdgeCounts) : x.toIntVec.a13 = x.x13 := rfl
@[simp, grind =] theorem EdgeCounts.toIntVec_a22 (x : EdgeCounts) : x.toIntVec.a22 = x.x22 := rfl
@[simp, grind =] theorem EdgeCounts.toIntVec_a23 (x : EdgeCounts) : x.toIntVec.a23 = x.x23 := rfl
@[simp, grind =] theorem EdgeCounts.toIntVec_a33 (x : EdgeCounts) : x.toIntVec.a33 = x.x33 := rfl

theorem EdgeCounts.toIntVec_injective : Function.Injective EdgeCounts.toIntVec := by
  intro x y h
  have h12 := congrArg IntEdgeVec.a12 h; have h13 := congrArg IntEdgeVec.a13 h
  have h22 := congrArg IntEdgeVec.a22 h; have h23 := congrArg IntEdgeVec.a23 h
  have h33 := congrArg IntEdgeVec.a33 h; dsimp at h12 h13 h22 h23 h33; ext <;> omega
@[simp] theorem EdgeCounts.toIntVec_inj {x y : EdgeCounts} : x.toIntVec = y.toIntVec ↔ x = y :=
  EdgeCounts.toIntVec_injective.eq_iff

/-- Evaluates a `TopologicalIndex` linearly on an integer vector `IntEdgeVec`. -/
def TopologicalIndex.evalInt (f : TopologicalIndex) (x : IntEdgeVec) : ℝ :=
  f.c12 * x.a12 + f.c13 * x.a13 + f.c22 * x.a22 + f.c23 * x.a23 + f.c33 * x.a33
theorem TopologicalIndex.evalInt_def (f : TopologicalIndex) (x : IntEdgeVec) :
    f.evalInt x =
      f.c12 * x.a12 + f.c13 * x.a13 + f.c22 * x.a22 + f.c23 * x.a23 + f.c33 * x.a33 := rfl
@[simp, grind =] theorem TopologicalIndex.evalInt_mk (f : TopologicalIndex)
    (a12 a13 a22 a23 a33 : ℤ) : f.evalInt ⟨a12, a13, a22, a23, a33⟩ =
      f.c12 * a12 + f.c13 * a13 + f.c22 * a22 + f.c23 * a23 + f.c33 * a33 := rfl
@[simp, grind =] theorem TopologicalIndex.evalInt_toIntVec (f : TopologicalIndex) (x : EdgeCounts) :
    f.evalInt x.toIntVec = f.evalCounts x := by simp [evalInt_def, evalCounts_def]
@[simp, grind =] theorem TopologicalIndex.compl_evalInt (f : TopologicalIndex) (x : IntEdgeVec) :
    f.compl.evalInt x = -f.evalInt x := by
  simp only [evalInt_def, compl_c12, compl_c13, compl_c22, compl_c23, compl_c33]; ring

/-- The `(A, k)`-transform `x'_{ij} = x_{ij} + k * a_{ij}` on integer edge-count vectors. -/
def akTransform (A : IntEdgeVec) (k : ℤ) (x : IntEdgeVec) : IntEdgeVec :=
  ⟨x.a12 + k * A.a12, x.a13 + k * A.a13, x.a22 + k * A.a22,
    x.a23 + k * A.a23, x.a33 + k * A.a33⟩
theorem akTransform_def (A : IntEdgeVec) (k : ℤ) (x : IntEdgeVec) :
    akTransform A k x = ⟨x.a12 + k * A.a12, x.a13 + k * A.a13, x.a22 + k * A.a22,
      x.a23 + k * A.a23, x.a33 + k * A.a33⟩ := rfl
@[simp, grind =] theorem akTransform_a12 (A : IntEdgeVec) (k : ℤ) (x : IntEdgeVec) :
    (akTransform A k x).a12 = x.a12 + k * A.a12 := rfl
@[simp, grind =] theorem akTransform_a13 (A : IntEdgeVec) (k : ℤ) (x : IntEdgeVec) :
    (akTransform A k x).a13 = x.a13 + k * A.a13 := rfl
@[simp, grind =] theorem akTransform_a22 (A : IntEdgeVec) (k : ℤ) (x : IntEdgeVec) :
    (akTransform A k x).a22 = x.a22 + k * A.a22 := rfl
@[simp, grind =] theorem akTransform_a23 (A : IntEdgeVec) (k : ℤ) (x : IntEdgeVec) :
    (akTransform A k x).a23 = x.a23 + k * A.a23 := rfl
@[simp, grind =] theorem akTransform_a33 (A : IntEdgeVec) (k : ℤ) (x : IntEdgeVec) :
    (akTransform A k x).a33 = x.a33 + k * A.a33 := rfl
@[simp] theorem akTransform_zero (A : IntEdgeVec) (x : IntEdgeVec) :
    akTransform A 0 x = x := by ext <;> simp

@[simp, grind =] theorem TopologicalIndex.evalInt_akTransform (f : TopologicalIndex)
    (A : IntEdgeVec) (k : ℤ) (x : IntEdgeVec) :
    f.evalInt (akTransform A k x) = f.evalInt x + (k : ℝ) * f.evalInt A := by
  simp only [evalInt_def, akTransform_a12, akTransform_a13, akTransform_a22, akTransform_a23,
    akTransform_a33]; push_cast; ring

/-- An integer vector `A` is **`(n, m)`-preserving** (`IsOrderSizePreserving`) if
`(3/2) a_{12} + (4/3) a_{13} + a_{22} + (5/6) a_{23} + (2/3) a_{33} = 0` and
`a_{12} + a_{13} + a_{22} + a_{23} + a_{33} = 0`. -/
def IsOrderSizePreserving (A : IntEdgeVec) : Prop :=
  (3 / 2 : ℝ) * A.a12 + (4 / 3 : ℝ) * A.a13 + A.a22 + (5 / 6 : ℝ) * A.a23 +
      (2 / 3 : ℝ) * A.a33 = 0 ∧
    A.a12 + A.a13 + A.a22 + A.a23 + A.a33 = 0
theorem isOrderSizePreserving_def (A : IntEdgeVec) :
    IsOrderSizePreserving A ↔
      (3 / 2 : ℝ) * A.a12 + (4 / 3 : ℝ) * A.a13 + A.a22 + (5 / 6 : ℝ) * A.a23 +
          (2 / 3 : ℝ) * A.a33 = 0 ∧
        A.a12 + A.a13 + A.a22 + A.a23 + A.a33 = 0 := Iff.rfl

theorem isOrderSizePreserving_iff_int (A : IntEdgeVec) :
    IsOrderSizePreserving A ↔
      9 * A.a12 + 8 * A.a13 + 6 * A.a22 + 5 * A.a23 + 4 * A.a33 = 0 ∧
      A.a12 + A.a13 + A.a22 + A.a23 + A.a33 = 0 := by
  rw [isOrderSizePreserving_def]; refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show ((9 * A.a12 + 8 * A.a13 + 6 * A.a22 + 5 * A.a23 + 4 * A.a33 : ℤ) : ℝ) = 0
      by push_cast; linarith)
  · have h6 : ((9 * A.a12 + 8 * A.a13 + 6 * A.a22 + 5 * A.a23 + 4 * A.a33 : ℤ) : ℝ) = 0 :=
      by exact_mod_cast h
    push_cast at h6; linarith

theorem akTransform_order_real_eq {A : IntEdgeVec} (hA : IsOrderSizePreserving A) (k : ℤ)
    (x : IntEdgeVec) :
    (3 / 2 : ℝ) * (akTransform A k x).a12 + (4 / 3 : ℝ) * (akTransform A k x).a13 +
      (akTransform A k x).a22 + (5 / 6 : ℝ) * (akTransform A k x).a23 +
      (2 / 3 : ℝ) * (akTransform A k x).a33 =
    (3 / 2 : ℝ) * x.a12 + (4 / 3 : ℝ) * x.a13 + x.a22 + (5 / 6 : ℝ) * x.a23 +
      (2 / 3 : ℝ) * x.a33 := by
  simp only [akTransform_a12, akTransform_a13, akTransform_a22, akTransform_a23, akTransform_a33]
  push_cast
  calc (3 / 2 : ℝ) * (x.a12 + k * A.a12) + (4 / 3 : ℝ) * (x.a13 + k * A.a13) +
        (x.a22 + k * A.a22) + (5 / 6 : ℝ) * (x.a23 + k * A.a23) + (2 / 3 : ℝ) * (x.a33 + k * A.a33)
      = ((3 / 2 : ℝ) * x.a12 + (4 / 3 : ℝ) * x.a13 + x.a22 + (5 / 6 : ℝ) * x.a23 +
          (2 / 3 : ℝ) * x.a33) +
        k * ((3 / 2 : ℝ) * A.a12 + (4 / 3 : ℝ) * A.a13 + A.a22 + (5 / 6 : ℝ) * A.a23 +
          (2 / 3 : ℝ) * A.a33) := by ring
    _ = _ := by rw [hA.1]; ring

theorem akTransform_order_int_eq {A : IntEdgeVec} (hA : IsOrderSizePreserving A) (k : ℤ)
    (x : IntEdgeVec) :
    9 * (akTransform A k x).a12 + 8 * (akTransform A k x).a13 + 6 * (akTransform A k x).a22 +
      5 * (akTransform A k x).a23 + 4 * (akTransform A k x).a33 =
    9 * x.a12 + 8 * x.a13 + 6 * x.a22 + 5 * x.a23 + 4 * x.a33 := by
  simp only [akTransform_a12, akTransform_a13, akTransform_a22, akTransform_a23, akTransform_a33]
  calc 9 * (x.a12 + k * A.a12) + 8 * (x.a13 + k * A.a13) + 6 * (x.a22 + k * A.a22) +
        5 * (x.a23 + k * A.a23) + 4 * (x.a33 + k * A.a33)
      = (9 * x.a12 + 8 * x.a13 + 6 * x.a22 + 5 * x.a23 + 4 * x.a33) +
        k * (9 * A.a12 + 8 * A.a13 + 6 * A.a22 + 5 * A.a23 + 4 * A.a33) := by ring
    _ = _ := by rw [((isOrderSizePreserving_iff_int A).mp hA).1, mul_zero, add_zero]

theorem akTransform_size_int_eq {A : IntEdgeVec} (hA : IsOrderSizePreserving A) (k : ℤ)
    (x : IntEdgeVec) :
    (akTransform A k x).a12 + (akTransform A k x).a13 + (akTransform A k x).a22 +
      (akTransform A k x).a23 + (akTransform A k x).a33 =
    x.a12 + x.a13 + x.a22 + x.a23 + x.a33 := by
  simp only [akTransform_a12, akTransform_a13, akTransform_a22, akTransform_a23, akTransform_a33]
  calc (x.a12 + k * A.a12) + (x.a13 + k * A.a13) + (x.a22 + k * A.a22) +
        (x.a23 + k * A.a23) + (x.a33 + k * A.a33)
      = (x.a12 + x.a13 + x.a22 + x.a23 + x.a33) +
        k * (A.a12 + A.a13 + A.a22 + A.a23 + A.a33) := by ring
    _ = _ := by rw [hA.2, mul_zero, add_zero]

/-! ### 5. Switching Discriminants `V₁`–`V₈` -/

/-- Symmetric lookup of the edge weight `c_{ij}` for degrees `i, j ∈ {1, 2, 3}` (returning `0`
outside valid chemical-graph degree pairs). -/
def TopologicalIndex.coeff (f : TopologicalIndex) (i j : ℕ) : ℝ :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then f.c12
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then f.c13
  else if i = 2 ∧ j = 2 then f.c22
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then f.c23
  else if i = 3 ∧ j = 3 then f.c33
  else 0

@[simp, grind =] theorem TopologicalIndex.coeff_12 (f : TopologicalIndex) :
    f.coeff 1 2 = f.c12 := by simp [coeff]
@[simp, grind =] theorem TopologicalIndex.coeff_21 (f : TopologicalIndex) :
    f.coeff 2 1 = f.c12 := by simp [coeff]
@[simp, grind =] theorem TopologicalIndex.coeff_13 (f : TopologicalIndex) :
    f.coeff 1 3 = f.c13 := by simp [coeff]
@[simp, grind =] theorem TopologicalIndex.coeff_31 (f : TopologicalIndex) :
    f.coeff 3 1 = f.c13 := by simp [coeff]
@[simp, grind =] theorem TopologicalIndex.coeff_22 (f : TopologicalIndex) :
    f.coeff 2 2 = f.c22 := by simp [coeff]
@[simp, grind =] theorem TopologicalIndex.coeff_23 (f : TopologicalIndex) :
    f.coeff 2 3 = f.c23 := by simp [coeff]
@[simp, grind =] theorem TopologicalIndex.coeff_32 (f : TopologicalIndex) :
    f.coeff 3 2 = f.c23 := by simp [coeff]
@[simp, grind =] theorem TopologicalIndex.coeff_33 (f : TopologicalIndex) :
    f.coeff 3 3 = f.c33 := by simp [coeff]

theorem TopologicalIndex.coeff_comm (f : TopologicalIndex) (i j : ℕ) :
    f.coeff i j = f.coeff j i := by
  simp only [coeff]; split_ifs <;> first | rfl | omega

@[simp, grind =] theorem TopologicalIndex.compl_coeff (f : TopologicalIndex) (i j : ℕ) :
    f.compl.coeff i j = -f.coeff i j := by
  simp only [coeff, compl_c12, compl_c13, compl_c22, compl_c23, compl_c33]; split_ifs <;> ring

@[simp] theorem TopologicalIndex.ofWeight_coeff (f : TopologicalIndex) :
    TopologicalIndex.ofWeight f.coeff = f := by ext <;> simp

theorem TopologicalIndex.evalGraph_eq_edgeDegreeSum_coeff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hmax : G.maxDegree ≤ 3) (f : TopologicalIndex) :
    f.evalGraph G = G.edgeDegreeSum f.coeff f.coeff_comm := by
  simpa using
    TopologicalIndex.ofWeight_evalGraph_eq_edgeDegreeSum hconn hn hmax f.coeff f.coeff_comm

/-- Discriminant `V_1 = c_{13} - c_{22} + \min_{i=1,2,3}(c_{3i} - c_{2i}) +
\min_{j=2,3}(c_{3j} - c_{2j})`. -/
def TopologicalIndex.valV1 (f : TopologicalIndex) : ℝ :=
  f.c13 - f.c22 + min (f.c13 - f.c12) (min (f.c23 - f.c22) (f.c33 - f.c23)) +
    min (f.c23 - f.c22) (f.c33 - f.c23)
theorem TopologicalIndex.valV1_def (f : TopologicalIndex) :
    f.valV1 = f.c13 - f.c22 + min (f.c13 - f.c12) (min (f.c23 - f.c22) (f.c33 - f.c23)) +
      min (f.c23 - f.c22) (f.c33 - f.c23) := rfl

/-- Discriminant `V_2 = c_{13} - c_{12} + \min_{i=2,3}(c_{2i} - c_{3i})`. -/
def TopologicalIndex.valV2 (f : TopologicalIndex) : ℝ :=
  f.c13 - f.c12 + min (f.c22 - f.c23) (f.c23 - f.c33)
theorem TopologicalIndex.valV2_def (f : TopologicalIndex) :
    f.valV2 = f.c13 - f.c12 + min (f.c22 - f.c23) (f.c23 - f.c33) := rfl

/-- Discriminant `V_3 = c_{22} - c_{13} + \min_{i=1,2,3}(c_{2i} - c_{3i}) +
\min_{j=2,3}(c_{2j} - c_{3j})`. -/
def TopologicalIndex.valV3 (f : TopologicalIndex) : ℝ :=
  f.c22 - f.c13 + min (f.c12 - f.c13) (min (f.c22 - f.c23) (f.c23 - f.c33)) +
    min (f.c22 - f.c23) (f.c23 - f.c33)
theorem TopologicalIndex.valV3_def (f : TopologicalIndex) :
    f.valV3 = f.c22 - f.c13 + min (f.c12 - f.c13) (min (f.c22 - f.c23) (f.c23 - f.c33)) +
      min (f.c22 - f.c23) (f.c23 - f.c33) := rfl

/-- Discriminant `V_4 = 2 c_{22} - c_{12} - c_{23} + 2 \min_{i=1,2,3}(c_{2i} - c_{3i})`. -/
def TopologicalIndex.valV4 (f : TopologicalIndex) : ℝ :=
  2 * f.c22 - f.c12 - f.c23 + 2 * min (f.c12 - f.c13) (min (f.c22 - f.c23) (f.c23 - f.c33))
theorem TopologicalIndex.valV4_def (f : TopologicalIndex) :
    f.valV4 = 2 * f.c22 - f.c12 - f.c23 +
      2 * min (f.c12 - f.c13) (min (f.c22 - f.c23) (f.c23 - f.c33)) := rfl

/-- Discriminant `V_5 = c_{13} - 4 c_{23} + 3 c_{33}`. -/
def TopologicalIndex.valV5 (f : TopologicalIndex) : ℝ := f.c13 - 4 * f.c23 + 3 * f.c33
theorem TopologicalIndex.valV5_def (f : TopologicalIndex) :
    f.valV5 = f.c13 - 4 * f.c23 + 3 * f.c33 := rfl
/-- Discriminant `V_6 = c_{22} - 2 c_{23} + c_{33}`. -/
def TopologicalIndex.valV6 (f : TopologicalIndex) : ℝ := f.c22 - 2 * f.c23 + f.c33
theorem TopologicalIndex.valV6_def (f : TopologicalIndex) :
    f.valV6 = f.c22 - 2 * f.c23 + f.c33 := rfl
/-- Discriminant `V_7 = c_{12} - c_{13} - c_{23} + c_{33}`. -/
def TopologicalIndex.valV7 (f : TopologicalIndex) : ℝ := f.c12 - f.c13 - f.c23 + f.c33
theorem TopologicalIndex.valV7_def (f : TopologicalIndex) :
    f.valV7 = f.c12 - f.c13 - f.c23 + f.c33 := rfl
/-- Discriminant `V_8 = -2 c_{12} + 3 c_{13} - 2 c_{23} + c_{33}`. -/
def TopologicalIndex.valV8 (f : TopologicalIndex) : ℝ := -2 * f.c12 + 3 * f.c13 - 2 * f.c23 + f.c33
theorem TopologicalIndex.valV8_def (f : TopologicalIndex) :
    f.valV8 = -2 * f.c12 + 3 * f.c13 - 2 * f.c23 + f.c33 := rfl

@[simp, grind =] theorem TopologicalIndex.compl_valV5 (f : TopologicalIndex) :
    f.compl.valV5 = -f.valV5 := by simp [valV5_def]; ring
@[simp, grind =] theorem TopologicalIndex.compl_valV6 (f : TopologicalIndex) :
    f.compl.valV6 = -f.valV6 := by simp [valV6_def]; ring
@[simp, grind =] theorem TopologicalIndex.compl_valV7 (f : TopologicalIndex) :
    f.compl.valV7 = -f.valV7 := by simp [valV7_def]; ring
@[simp, grind =] theorem TopologicalIndex.compl_valV8 (f : TopologicalIndex) :
    f.compl.valV8 = -f.valV8 := by simp [valV8_def]; ring

private lemma min_coeff_two_three_le (f : TopologicalIndex) {k : ℕ}
    (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    min (f.c12 - f.c13) (min (f.c22 - f.c23) (f.c23 - f.c33)) ≤ f.coeff 2 k - f.coeff 3 k := by
  rcases hk with rfl | rfl | rfl <;> simp only [TopologicalIndex.coeff_21,
    TopologicalIndex.coeff_31, TopologicalIndex.coeff_22, TopologicalIndex.coeff_32,
    TopologicalIndex.coeff_23, TopologicalIndex.coeff_33]
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem TopologicalIndex.valV1_le (f : TopologicalIndex) {i j : ℕ}
    (hi : i ∈ ({1, 2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    f.valV1 ≤ f.c13 - f.c22 + (f.coeff 3 i - f.coeff 2 i) + (f.coeff 3 j - f.coeff 2 j) := by
  rw [valV1_def]
  have h1 : min (f.c13 - f.c12) (min (f.c23 - f.c22) (f.c33 - f.c23)) ≤
      f.coeff 3 i - f.coeff 2 i := by
    rcases hi with rfl | rfl | rfl <;> simp only [coeff_31, coeff_21, coeff_32, coeff_22,
      coeff_33, coeff_23]
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have h2 : min (f.c23 - f.c22) (f.c33 - f.c23) ≤ f.coeff 3 j - f.coeff 2 j := by
    rcases hj with rfl | rfl <;> simp only [coeff_32, coeff_22, coeff_33, coeff_23]
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith

theorem TopologicalIndex.valV2_le (f : TopologicalIndex) {i : ℕ} (hi : i ∈ ({2, 3} : Set ℕ)) :
    f.valV2 ≤ f.c13 - f.c12 + (f.coeff 2 i - f.coeff 3 i) := by
  rw [valV2_def]
  have h1 : min (f.c22 - f.c23) (f.c23 - f.c33) ≤ f.coeff 2 i - f.coeff 3 i := by
    rcases hi with rfl | rfl <;> simp only [coeff_22, coeff_32, coeff_23, coeff_33]
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith

theorem TopologicalIndex.valV3_le (f : TopologicalIndex) {i j : ℕ}
    (hi : i ∈ ({1, 2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    f.valV3 ≤ f.c22 - f.c13 + (f.coeff 2 i - f.coeff 3 i) + (f.coeff 2 j - f.coeff 3 j) := by
  rw [valV3_def]; have h1 := min_coeff_two_three_le f hi
  have h2 : min (f.c22 - f.c23) (f.c23 - f.c33) ≤ f.coeff 2 j - f.coeff 3 j := by
    rcases hj with rfl | rfl <;> simp only [coeff_22, coeff_32, coeff_23, coeff_33]
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith

theorem TopologicalIndex.valV4_le (f : TopologicalIndex) {i j : ℕ}
    (hi : i ∈ ({1, 2, 3} : Set ℕ)) (hj : j ∈ ({1, 2, 3} : Set ℕ)) :
    f.valV4 ≤ 2 * f.c22 - f.c12 - f.c23 + (f.coeff 2 i - f.coeff 3 i) +
      (f.coeff 2 j - f.coeff 3 j) := by
  rw [valV4_def]
  have h1 := min_coeff_two_three_le f hi; have h2 := min_coeff_two_three_le f hj; linarith

end Papers.arxiv_2501_02246
