module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleams Barra, "A Unified Approach to Total
   Vertex Irregularity Strength", arXiv:2506.17922, https://arxiv.org/abs/2506.17922. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17922.Defs
public import Papers.arxiv_2506_17922.CyclesAndPaths
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.DegeneracyRatio

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Cycle Decomposition and Disjoint-Union $\{1, s\}$-Builder for $2$-Regular Graphs

Structural cycle decomposition for finite $2$-regular simple graphs and the glued $\{1, s\}$-edge
labeling and bucket builder on disjoint unions of cycles, supporting Section 3.5 of Aleams Barra,
*A Unified Approach to Total Vertex Irregularity Strength* (`arXiv:2506.17922`), formalized under
standard Lean axioms.

## Main declarations

- **Connected-component disjoint union and cycle decomposition**:
  `Papers.arxiv_2506_17922.isoDisjointUnionConnectedComponents`,
  `Papers.arxiv_2506_17922.degree_toSimpleGraph_eq`,
  `Papers.arxiv_2506_17922.disjointUnionCongr`,
  `Papers.arxiv_2506_17922.degree_disjointUnion`,
  `Papers.arxiv_2506_17922.isRegularOfDegree_disjointUnion_cycleGraph`,
  `Papers.arxiv_2506_17922.exists_sorted_cycle_decomposition`,
  `Papers.arxiv_2506_17922.exists_sorted_cycle_decomposition_pos`.
- **Glued $\{1, s\}$-edge labeling on disjoint unions of cycles**:
  `Papers.arxiv_2506_17922.disjointUnionCycleEdge`,
  `Papers.arxiv_2506_17922.disjointUnionCycleEdge_symm`,
  `Papers.arxiv_2506_17922.disjointUnionCycleEdgeLabeling`,
  `Papers.arxiv_2506_17922.isOneSEdgeLabeling_disjointUnionCycleEdge`,
  `Papers.arxiv_2506_17922.weightedDegree_disjointUnionCycleEdgeLabeling`.
- **Bucketed $\{1, s\}$-triple builder and $\mathrm{tvs}$ upper-bound criteria**:
  `Papers.arxiv_2506_17922.disjointUnionCycleBucket2`,
  `Papers.arxiv_2506_17922.disjointUnionCycleBucketMid`,
  `Papers.arxiv_2506_17922.disjointUnionCycleBucket2s`,
  `Papers.arxiv_2506_17922.exists_disjointUnion_cycleGraph_oneS_edgeLabeling_triple`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_buckets`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_triple`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_disjointUnion_cycleGraph_even`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_disjointUnion_cycleGraph_odd`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex`, Section 3.5
(lines 667–703):
- Lines 679–682: decomposition of any finite $2$-regular simple graph $G$ into a disjoint union
  of cycles $C_{L_0}, \ldots, C_{L_{m-1}}$ ordered by $3 \le L_0 \le L_1 \le \cdots \le L_{m-1}$.
- Lines 683–703: assembling a global $\{1, s\}$-edge labeling on a disjoint union of cycles from
  componentwise cyclic segment parameters $(u_i, b_i, w_i)$ and deducing $\mathrm{tvs}(G) \le s$
  from the resulting three-bucket degree partition $(V_2, V_{s+1}, V_{2s})$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2506_17922

/-! ### 1. Connected-Component Disjoint Union and Sorted Cycle Decomposition -/

/-- Every simple graph `G` is isomorphic to the indexed disjoint union of its connected-component
induced graphs `C.toSimpleGraph`. -/
def isoDisjointUnionConnectedComponents {V : Type*} (G : SimpleGraph V) :
    G ≃g SimpleGraph.disjointUnion (fun C : G.ConnectedComponent ↦ C.toSimpleGraph) where
  toEquiv := G.verticesEquivSigmaConnectedComponent
  map_rel_iff' := by
    intro u v
    have hmem : ∀ w : V, w ∈ G.connectedComponentMk w := fun _ ↦
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    change (SimpleGraph.disjointUnion
      (fun C : G.ConnectedComponent ↦ C.toSimpleGraph)).Adj
      ⟨G.connectedComponentMk u, ⟨u, hmem u⟩⟩ ⟨G.connectedComponentMk v, ⟨v, hmem v⟩⟩ ↔
      G.Adj u v
    rw [SimpleGraph.disjointUnion_adj]
    have hsub : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (x : C₂),
        (h ▸ x : C₁) = ⟨x.1, h ▸ x.2⟩ := by
      rintro C _ rfl x; rfl
    constructor
    · rintro ⟨h, hadj⟩
      dsimp only at h hadj
      rw [hsub h, SimpleGraph.ConnectedComponent.toSimpleGraph_adj] at hadj
      exact hadj
    · intro huv
      have h : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv
      refine ⟨h, ?_⟩
      dsimp only
      rw [hsub h, SimpleGraph.ConnectedComponent.toSimpleGraph_adj]
      exact huv

@[simp]
lemma isoDisjointUnionConnectedComponents_apply {V : Type*} (G : SimpleGraph V) (v : V) :
    isoDisjointUnionConnectedComponents G v =
      ⟨G.connectedComponentMk v, ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩⟩ :=
  rfl

@[simp]
lemma isoDisjointUnionConnectedComponents_symm_apply {V : Type*} (G : SimpleGraph V)
    (x : Σ C : G.ConnectedComponent, C) :
    (isoDisjointUnionConnectedComponents G).symm x = x.2.1 := rfl

/-- The degree of a vertex `v` in its connected-component graph `C.toSimpleGraph` equals its
degree in `G`, since every neighbor of `v.1` in `G` remains in `C.supp`. -/
theorem degree_toSimpleGraph_eq {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) (v : C)
    [Fintype (C.toSimpleGraph.neighborSet v)] [Fintype (G.neighborSet v.1)] :
    C.toSimpleGraph.degree v = G.degree v.1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun w ↦ ⟨w.1.1, (C.toSimpleGraph_adj v.2 w.1.2).mp w.2⟩
      invFun := fun w ↦
        ⟨⟨w.1, C.mem_supp_of_adj_mem_supp v.2 w.2⟩,
          (C.toSimpleGraph_adj v.2 (C.mem_supp_of_adj_mem_supp v.2 w.2)).mpr w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Congruence of `SimpleGraph.disjointUnion` under an index bijection `e : ι ≃ ι'` and
component graph isomorphisms `φ i : G i ≃g H (e i)`. -/
def disjointUnionCongr {ι ι' : Type*} {W : ι → Type*} {W' : ι' → Type*}
    {G : ∀ i, SimpleGraph (W i)} {H : ∀ i', SimpleGraph (W' i')}
    (e : ι ≃ ι') (φ : ∀ i, G i ≃g H (e i)) :
    SimpleGraph.disjointUnion G ≃g SimpleGraph.disjointUnion H where
  toEquiv := Equiv.sigmaCongr e (fun i ↦ (φ i).toEquiv)
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    change (SimpleGraph.disjointUnion H).Adj ⟨e i, φ i u⟩ ⟨e j, φ j v⟩ ↔
      (SimpleGraph.disjointUnion G).Adj ⟨i, u⟩ ⟨j, v⟩
    by_cases hij : i = j
    · subst hij
      rw [SimpleGraph.disjointUnion_adj_mk_mk, SimpleGraph.disjointUnion_adj_mk_mk]
      exact (φ i).map_rel_iff
    · have hne : e i ≠ e j := e.injective.ne hij
      exact ⟨fun h ↦ absurd h (SimpleGraph.not_disjointUnion_adj_of_ne _ hne),
        fun h ↦ absurd h (SimpleGraph.not_disjointUnion_adj_of_ne _ hij)⟩

@[simp]
lemma disjointUnionCongr_apply {ι ι' : Type*} {W : ι → Type*} {W' : ι' → Type*}
    {G : ∀ i, SimpleGraph (W i)} {H : ∀ i', SimpleGraph (W' i')}
    (e : ι ≃ ι') (φ : ∀ i, G i ≃g H (e i)) (i : ι) (u : W i) :
    disjointUnionCongr e φ ⟨i, u⟩ = ⟨e i, φ i u⟩ := rfl

/-- Degree of a vertex `⟨i, v⟩` in an indexed disjoint union equals its degree in the `i`-th
component graph `G i`. -/
theorem degree_disjointUnion {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) [∀ i, Fintype (W i)] [∀ i, DecidableRel (G i).Adj]
    [Fintype ι] (i : ι) (v : W i) :
    (SimpleGraph.disjointUnion G).degree ⟨i, v⟩ = (G i).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun u _ ↦ ⟨i, u⟩) ?_ ?_ ?_).symm
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact (SimpleGraph.disjointUnion_adj_mk_mk G i v u).mpr hu
  · intro u₁ _ u₂ _ h
    simpa using h
  · rintro ⟨j, u⟩ hj
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.disjointUnion_adj] at hj
    rcases hj with ⟨h, hu⟩
    dsimp only at h hu
    subst h
    exact ⟨u, (SimpleGraph.mem_neighborFinset (G i) v u).mpr hu, rfl⟩

/-- Every disjoint union of cycles of lengths `L i ≥ 3` is `2`-regular. -/
theorem isRegularOfDegree_disjointUnion_cycleGraph {m : ℕ} {L : Fin m → ℕ}
    (hL : ∀ i, 3 ≤ L i) :
    (SimpleGraph.disjointUnion (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))).IsRegularOfDegree
      2 := by
  rintro ⟨i, v⟩
  rw [degree_disjointUnion]
  obtain ⟨k, hk⟩ : ∃ k, L i = k + 3 := ⟨L i - 3, by have := hL i; omega⟩
  have hcyc : ∀ {a b : ℕ} (hab : a = b) (x : Fin a),
      (SimpleGraph.cycleGraph a).degree x = (SimpleGraph.cycleGraph b).degree (finCongr hab x) := by
    rintro a _ rfl x; rfl
  rw [hcyc hk v]
  exact SimpleGraph.cycleGraph_degree_three_le

/-- **Sorted cycle decomposition of finite $2$-regular simple graphs.**
Every finite $2$-regular simple graph `G` is isomorphic to a disjoint union of `m` cycle graphs
`SimpleGraph.cycleGraph (L i)` whose lengths satisfy `3 ≤ L i`, `Monotone L`, and
`∑ i, L i = Fintype.card V`. -/
theorem exists_sorted_cycle_decomposition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    ∃ (m : ℕ) (L : Fin m → ℕ),
      (∀ i, 3 ≤ L i) ∧ Monotone L ∧ (∑ i : Fin m, L i) = Fintype.card V ∧
        Nonempty (G ≃g SimpleGraph.disjointUnion
          (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let m : ℕ := Fintype.card G.ConnectedComponent
  let e₀ : Fin m ≃ G.ConnectedComponent := (Fintype.equivFin G.ConnectedComponent).symm
  let f₀ : Fin m → ℕ := fun i ↦ Fintype.card (e₀ i)
  let σ : Equiv.Perm (Fin m) := Tuple.sort f₀
  let e : Fin m ≃ G.ConnectedComponent := σ.trans e₀
  let L : Fin m → ℕ := f₀ ∘ σ
  have hmono : Monotone L := Tuple.monotone_sort f₀
  have hcard : (∑ i : Fin m, L i) = Fintype.card V := by
    have hsum : (∑ i : Fin m, L i) = ∑ C : G.ConnectedComponent, Fintype.card C :=
      (Finset.sum_congr rfl fun i _ ↦ Fintype.card_congr (Equiv.refl _)).trans
        (Equiv.sum_comp e (fun C ↦ Fintype.card C))
    rw [hsum, Fintype.card_congr G.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
  have hiso_comp : ∀ i : Fin m,
      3 ≤ L i ∧ Nonempty ((e i).toSimpleGraph ≃g SimpleGraph.cycleGraph (L i)) := fun i ↦ by
    have hconn : (e i).toSimpleGraph.Connected := (e i).connected_toSimpleGraph
    have hreg_c : (e i).toSimpleGraph.IsRegularOfDegree 2 := fun v ↦ by
      rw [degree_toSimpleGraph_eq (e i) v]
      exact hreg v.1
    have hraw :=
      SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg_c
    have hcard_i : Fintype.card (e i) = L i := Fintype.card_congr (Equiv.refl _)
    exact ⟨hcard_i ▸ hraw.1, hcard_i ▸ hraw.2⟩
  let φ : ∀ i : Fin m, (e i).toSimpleGraph ≃g SimpleGraph.cycleGraph (L i) :=
    fun i ↦ Classical.choice (hiso_comp i).2
  refine ⟨m, L, fun i ↦ (hiso_comp i).1, hmono, hcard, ⟨?_⟩⟩
  exact (isoDisjointUnionConnectedComponents G).trans
    (disjointUnionCongr e (fun i ↦ (φ i).symm)).symm

/-- Variant of `exists_sorted_cycle_decomposition` on a nonempty vertex type `V`, yielding `0 < m`
(and hence `3 ≤ Fintype.card V`). -/
theorem exists_sorted_cycle_decomposition_pos {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    ∃ (m : ℕ) (L : Fin m → ℕ), 0 < m ∧ (∀ i, 3 ≤ L i) ∧ Monotone L ∧
      (∑ i : Fin m, L i) = Fintype.card V ∧
      Nonempty (G ≃g SimpleGraph.disjointUnion (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))) := by
  obtain ⟨m, L, hL, hmono, hsum, hiso⟩ := exists_sorted_cycle_decomposition hreg
  have hm : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact absurd hsum.symm (Nat.ne_of_gt Fintype.card_pos)
  exact ⟨m, L, hm, hL, hmono, hsum, hiso⟩

/-! ### 2. Glued $\{1, s\}$-Edge Labeling on Disjoint Unions of Cycles -/

/-- Binary edge weight function on `Σ i : Fin m, Fin (L i)` gluing `cycleSegmentEdge` across
the components of a disjoint union of cycles (defaulting to `1` across distinct fibers). -/
def disjointUnionCycleEdge {m : ℕ} (L u b w : Fin m → ℕ) (s : ℕ)
    (x y : Σ i : Fin m, Fin (L i)) : ℕ :=
  if h : x.1 = y.1 then
    cycleSegmentEdge (L x.1) (u x.1) (b x.1) (w x.1) s x.2 (h ▸ y.2)
  else 1

lemma disjointUnionCycleEdge_def {m : ℕ} (L u b w : Fin m → ℕ) (s : ℕ)
    (x y : Σ i : Fin m, Fin (L i)) :
    disjointUnionCycleEdge L u b w s x y =
      if h : x.1 = y.1 then
        cycleSegmentEdge (L x.1) (u x.1) (b x.1) (w x.1) s x.2 (h ▸ y.2)
      else 1 := rfl

@[simp, grind =]
lemma disjointUnionCycleEdge_mk_mk {m : ℕ} (L u b w : Fin m → ℕ) (s : ℕ) (i : Fin m)
    (x y : Fin (L i)) :
    disjointUnionCycleEdge L u b w s ⟨i, x⟩ ⟨i, y⟩ =
      cycleSegmentEdge (L i) (u i) (b i) (w i) s x y := by
  rw [disjointUnionCycleEdge_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

lemma disjointUnionCycleEdge_of_ne {m : ℕ} (L u b w : Fin m → ℕ) (s : ℕ)
    {x y : Σ i : Fin m, Fin (L i)} (h : x.1 ≠ y.1) :
    disjointUnionCycleEdge L u b w s x y = 1 := by
  rw [disjointUnionCycleEdge_def]
  split_ifs with heq
  · exact absurd heq h
  · rfl

/-- Every value taken by `disjointUnionCycleEdge` is `1` or `s`. -/
theorem disjointUnionCycleEdge_eq_one_or {m : ℕ} (L u b w : Fin m → ℕ) (s : ℕ)
    (x y : Σ i : Fin m, Fin (L i)) :
    disjointUnionCycleEdge L u b w s x y = 1 ∨
      disjointUnionCycleEdge L u b w s x y = s := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  by_cases hij : i = j
  · subst hij
    rw [disjointUnionCycleEdge_mk_mk]
    exact cycleSegmentEdge_eq_one_or (L i) (u i) (b i) (w i) s x y
  · rw [disjointUnionCycleEdge_of_ne L u b w s hij]
    exact Or.inl rfl

/-- When `∀ i, 3 ≤ L i`, `disjointUnionCycleEdge` is symmetric on all vertex pairs. -/
theorem disjointUnionCycleEdge_symm {m : ℕ} {L : Fin m → ℕ} (hL : ∀ i, 3 ≤ L i)
    (u b w : Fin m → ℕ) (s : ℕ) (x y : Σ i : Fin m, Fin (L i)) :
    disjointUnionCycleEdge L u b w s x y = disjointUnionCycleEdge L u b w s y x := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  by_cases hij : i = j
  · subst hij
    rw [disjointUnionCycleEdge_mk_mk, disjointUnionCycleEdge_mk_mk]
    exact cycleSegmentEdge_symm (hL i) (u i) (b i) (w i) s x y
  · rw [disjointUnionCycleEdge_of_ne L u b w s hij,
      disjointUnionCycleEdge_of_ne L u b w s (Ne.symm hij)]

/-- Glued edge labeling on `SimpleGraph.disjointUnion (fun i ↦ SimpleGraph.cycleGraph (L i))`
realizing the component parameters `(u i, b i, w i)`. -/
def disjointUnionCycleEdgeLabeling {m : ℕ} (L u b w : Fin m → ℕ) (s : ℕ)
    (hL : ∀ i, 3 ≤ L i) :
    (SimpleGraph.disjointUnion (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))).EdgeLabeling ℕ :=
  mkEdgeLabeling (disjointUnionCycleEdge L u b w s)
    (fun x y _ ↦ disjointUnionCycleEdge_symm hL u b w s x y)

lemma disjointUnionCycleEdgeLabeling_def {m : ℕ} (L u b w : Fin m → ℕ) (s : ℕ)
    (hL : ∀ i, 3 ≤ L i) :
    disjointUnionCycleEdgeLabeling L u b w s hL =
      mkEdgeLabeling (disjointUnionCycleEdge L u b w s)
        (fun x y _ ↦ disjointUnionCycleEdge_symm hL u b w s x y) := rfl

/-- `disjointUnionCycleEdgeLabeling` is a $\{1, s\}$-edge labeling. -/
theorem isOneSEdgeLabeling_disjointUnionCycleEdge {m : ℕ} {L : Fin m → ℕ} (u b w : Fin m → ℕ)
    (s : ℕ) (hL : ∀ i, 3 ≤ L i) :
    IsOneSEdgeLabeling s (disjointUnionCycleEdgeLabeling L u b w s hL) := by
  rw [disjointUnionCycleEdgeLabeling_def, isOneSEdgeLabeling_mkEdgeLabeling_iff]
  intro x y _
  exact disjointUnionCycleEdge_eq_one_or L u b w s x y

/-- Weighted degree at `⟨i, v⟩` under `disjointUnionCycleEdgeLabeling` equals the component
weighted degree of `v` under `cycleSegmentEdgeLabeling`. -/
theorem weightedDegree_disjointUnionCycleEdgeLabeling {m : ℕ} {L : Fin m → ℕ}
    (u b w : Fin m → ℕ) (s : ℕ) (hL : ∀ i, 3 ≤ L i) (i : Fin m) (v : Fin (L i)) :
    (disjointUnionCycleEdgeLabeling L u b w s hL).weightedDegree ⟨i, v⟩ =
      (cycleSegmentEdgeLabeling (L i) (u i) (b i) (w i) s (hL i)).weightedDegree v := by
  rw [disjointUnionCycleEdgeLabeling_def,
    SimpleGraph.EdgeLabeling.weightedDegree_eq_sum_univ, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · rw [cycleSegmentEdgeLabeling_def, SimpleGraph.EdgeLabeling.weightedDegree_eq_sum_univ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : (SimpleGraph.cycleGraph (L i)).Adj v y
    · have hadj' : (SimpleGraph.disjointUnion
          (fun j : Fin m ↦ SimpleGraph.cycleGraph (L j))).Adj ⟨i, v⟩ ⟨i, y⟩ :=
        (SimpleGraph.disjointUnion_adj_mk_mk
          (fun j : Fin m ↦ SimpleGraph.cycleGraph (L j)) i v y).mpr hadj
      split_ifs
      rw [mkEdgeLabeling_get, mkEdgeLabeling_get, disjointUnionCycleEdge_mk_mk]
    · have hnot : ¬ (SimpleGraph.disjointUnion
          (fun j : Fin m ↦ SimpleGraph.cycleGraph (L j))).Adj ⟨i, v⟩ ⟨i, y⟩ :=
        mt (SimpleGraph.disjointUnion_adj_mk_mk
          (fun j : Fin m ↦ SimpleGraph.cycleGraph (L j)) i v y).mp hadj
      split_ifs
      rfl
  · intro j _ hij
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hnot : ¬ (SimpleGraph.disjointUnion
        (fun k : Fin m ↦ SimpleGraph.cycleGraph (L k))).Adj ⟨i, v⟩ ⟨j, y⟩ :=
      SimpleGraph.not_disjointUnion_adj_of_ne _ hij.symm
    split_ifs
    rfl
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### 3. Bucketed $\{1, s\}$-Triple Builder and Upper-Bound Criteria -/

/-- Glued bucket of vertices receiving edge sum `2` under `disjointUnionCycleEdgeLabeling`. -/
def disjointUnionCycleBucket2 {m : ℕ} (L u b : Fin m → ℕ) : Finset (Σ i : Fin m, Fin (L i)) :=
  Finset.univ.sigma fun i : Fin m ↦ cycleBucket2 (L i) (u i) (b i)

/-- Glued bucket of vertices receiving edge sum `s + 1` under `disjointUnionCycleEdgeLabeling`. -/
def disjointUnionCycleBucketMid {m : ℕ} (L u b : Fin m → ℕ) :
    Finset (Σ i : Fin m, Fin (L i)) :=
  Finset.univ.sigma fun i : Fin m ↦ cycleBucketMid (L i) (u i) (b i)

/-- Glued bucket of vertices receiving edge sum `2 * s` under `disjointUnionCycleEdgeLabeling`. -/
def disjointUnionCycleBucket2s {m : ℕ} (L u b : Fin m → ℕ) : Finset (Σ i : Fin m, Fin (L i)) :=
  Finset.univ.sigma fun i : Fin m ↦ cycleBucket2s (L i) (u i) (b i)

lemma disjointUnionCycleBucket2_def {m : ℕ} (L u b : Fin m → ℕ) :
    disjointUnionCycleBucket2 L u b =
      Finset.univ.sigma fun i : Fin m ↦ cycleBucket2 (L i) (u i) (b i) := rfl

lemma disjointUnionCycleBucketMid_def {m : ℕ} (L u b : Fin m → ℕ) :
    disjointUnionCycleBucketMid L u b =
      Finset.univ.sigma fun i : Fin m ↦ cycleBucketMid (L i) (u i) (b i) := rfl

lemma disjointUnionCycleBucket2s_def {m : ℕ} (L u b : Fin m → ℕ) :
    disjointUnionCycleBucket2s L u b =
      Finset.univ.sigma fun i : Fin m ↦ cycleBucket2s (L i) (u i) (b i) := rfl

/-- **Glued disjoint-union $\{1, s\}$-edge labeling triple builder.**
Given cycle lengths `L i ≥ 3` and valid per-component parameters `(u i, b i, w i)`, there exists a
$\{1, s\}$-edge labeling `ω` of `SimpleGraph.disjointUnion (fun i ↦ SimpleGraph.cycleGraph (L i))`
with pairwise disjoint covering buckets `B₂`, `B_mid`, `B₂s` of cardinalities `∑ i, u i`,
`∑ i, 2 * b i`, `∑ i, w i` and uniform weighted degrees `2`, `s + 1`, `2 * s`. -/
theorem exists_disjointUnion_cycleGraph_oneS_edgeLabeling_triple {m : ℕ} (L u b w : Fin m → ℕ)
    (s : ℕ) (hL : ∀ i, 3 ≤ L i) (hsum : ∀ i, u i + 2 * b i + w i = L i)
    (hcase : ∀ i, (b i = 0 ∧ (u i = L i ∨ w i = L i)) ∨ 1 ≤ b i) :
    ∃ (ω : (SimpleGraph.disjointUnion (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))).EdgeLabeling
        ℕ)
      (B₂ B_mid B₂s : Finset (Σ i : Fin m, Fin (L i))),
      IsOneSEdgeLabeling s ω ∧
      (∀ v, v ∈ B₂ ∨ v ∈ B_mid ∨ v ∈ B₂s) ∧
      Disjoint B₂ B_mid ∧ Disjoint B₂ B₂s ∧ Disjoint B_mid B₂s ∧
      #B₂ = ∑ i, u i ∧ #B_mid = ∑ i, 2 * b i ∧ #B₂s = ∑ i, w i ∧
      (∀ v ∈ B₂, ω.weightedDegree v = 2) ∧
      (∀ v ∈ B_mid, ω.weightedDegree v = s + 1) ∧
      (∀ v ∈ B₂s, ω.weightedDegree v = 2 * s) := by
  refine ⟨disjointUnionCycleEdgeLabeling L u b w s hL,
    disjointUnionCycleBucket2 L u b, disjointUnionCycleBucketMid L u b,
    disjointUnionCycleBucket2s L u b,
    isOneSEdgeLabeling_disjointUnionCycleEdge u b w s hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, v⟩
    simpa [disjointUnionCycleBucket2_def, disjointUnionCycleBucketMid_def,
      disjointUnionCycleBucket2s_def] using cycleBucket_cover (n := L i) (u := u i) (b := b i) v
  · exact Finset.disjoint_left.mpr fun ⟨i, v⟩ h1 h2 ↦
      Finset.disjoint_left.mp (cycleBucket_disjoint_two_mid (L i) (u i) (b i))
        (Finset.mem_sigma.mp h1).2 (Finset.mem_sigma.mp h2).2
  · exact Finset.disjoint_left.mpr fun ⟨i, v⟩ h1 h2 ↦
      Finset.disjoint_left.mp (cycleBucket_disjoint_two_twoS (L i) (u i) (b i))
        (Finset.mem_sigma.mp h1).2 (Finset.mem_sigma.mp h2).2
  · exact Finset.disjoint_left.mpr fun ⟨i, v⟩ h1 h2 ↦
      Finset.disjoint_left.mp (cycleBucket_disjoint_mid_twoS (L i) (u i) (b i))
        (Finset.mem_sigma.mp h1).2 (Finset.mem_sigma.mp h2).2
  · rw [disjointUnionCycleBucket2_def, Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ cycleBucket2_card (hL i) (hsum i) (hcase i)
  · rw [disjointUnionCycleBucketMid_def, Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ cycleBucketMid_card (hL i) (hsum i) (hcase i)
  · rw [disjointUnionCycleBucket2s_def, Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ cycleBucket2s_card (hL i) (hsum i) (hcase i)
  · rintro ⟨i, v⟩ hv
    rw [weightedDegree_disjointUnionCycleEdgeLabeling]
    exact cycleBucket_weightedDegree_two (hL i) (hsum i) (hcase i) (Finset.mem_sigma.mp hv).2
  · rintro ⟨i, v⟩ hv
    rw [weightedDegree_disjointUnionCycleEdgeLabeling]
    exact cycleBucket_weightedDegree_mid (hL i) (hsum i) (hcase i) (Finset.mem_sigma.mp hv).2
  · rintro ⟨i, v⟩ hv
    rw [weightedDegree_disjointUnionCycleEdgeLabeling]
    exact cycleBucket_weightedDegree_twoS (hL i) (hsum i) (hcase i) (Finset.mem_sigma.mp hv).2

/-- General bucket-interval upper bound for `SimpleGraph.disjointUnion` of cycles via
`exists_labeling_of_bucket_cover` and arbitrary starting vertex labels `(a₂, a_mid, a₂s)`. -/
theorem totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_buckets {m s : ℕ}
    (hs : 2 ≤ s) {L u b w : Fin m → ℕ} (hL : ∀ i, 3 ≤ L i)
    (hsum : ∀ i, u i + 2 * b i + w i = L i)
    (hcase : ∀ i, (b i = 0 ∧ (u i = L i ∨ w i = L i)) ∨ 1 ≤ b i)
    (a₂ a_mid a₂s : ℕ)
    (ha₂ : ∑ i, u i = 0 ∨ 1 ≤ a₂ ∧ a₂ + (∑ i, u i) - 1 ≤ s)
    (ha_mid : ∑ i, 2 * b i = 0 ∨ 1 ≤ a_mid ∧ a_mid + (∑ i, 2 * b i) - 1 ≤ s)
    (ha₂s : ∑ i, w i = 0 ∨ 1 ≤ a₂s ∧ a₂s + (∑ i, w i) - 1 ≤ s)
    (hchain12 : ∑ i, u i = 0 ∨ ∑ i, 2 * b i = 0 ∨ 2 + a₂ + (∑ i, u i) ≤ (s + 1) + a_mid)
    (hchain23 : ∑ i, 2 * b i = 0 ∨ ∑ i, w i = 0 ∨
      (s + 1) + a_mid + (∑ i, 2 * b i) ≤ 2 * s + a₂s)
    (hchain13 : ∑ i, u i = 0 ∨ ∑ i, w i = 0 ∨ 2 + a₂ + (∑ i, u i) ≤ 2 * s + a₂s) :
    totalVertexIrregularityStrength
      (SimpleGraph.disjointUnion (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))) ≤ s := by
  obtain ⟨ω, B₂, B_mid, B₂s, hω, hcov, hd12, hd13, hd23, hc1, hc2, hc3, hw1, hw2, hw3⟩ :=
    exists_disjointUnion_cycleGraph_oneS_edgeLabeling_triple L u b w s hL hsum hcase
  let B : Fin 3 → Finset (Σ i : Fin m, Fin (L i))
    | 0 => B₂
    | 1 => B_mid
    | 2 => B₂s
  let c : Fin 3 → ℕ
    | 0 => 2
    | 1 => s + 1
    | 2 => 2 * s
  let a : Fin 3 → ℕ
    | 0 => a₂
    | 1 => a_mid
    | 2 => a₂s
  have hIcc : ∀ i j : Fin 3, i ≠ j → (B i).Nonempty → (B j).Nonempty →
      Disjoint (Set.Icc (c i + a i) (c i + a i + #(B i) - 1))
        (Set.Icc (c j + a j) (c j + a j + #(B j) - 1)) := by
    refine disjoint_bucket_Icc_of_lt_chain B c a fun i j hij hBi hBj ↦ ?_
    have hi : 1 ≤ #(B i) := Finset.Nonempty.card_pos hBi
    have hj : 1 ≤ #(B j) := Finset.Nonempty.card_pos hBj
    fin_cases i <;> fin_cases j <;> simp at hij
    · simp only [B, c, a, hc1, hc2] at hi hj ⊢; rcases hchain12 with h | h | h <;> omega
    · simp only [B, c, a, hc1, hc3] at hi hj ⊢; rcases hchain13 with h | h | h <;> omega
    · simp only [B, c, a, hc2, hc3] at hi hj ⊢; rcases hchain23 with h | h | h <;> omega
  obtain ⟨_, _, hlam⟩ := exists_labeling_of_bucket_cover (by omega) ω hω B c a
    (fun v ↦ by
      rcases hcov v with hv | hv | hv
      · exact ⟨0, hv⟩
      · exact ⟨1, hv⟩
      · exact ⟨2, hv⟩)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hd12
      · exact hd13
      · exact hd12.symm
      · exact hd23
      · exact hd13.symm
      · exact hd23.symm)
    (fun i v hv ↦ by
      fin_cases i
      · exact hw1 v hv
      · exact hw2 v hv
      · exact hw3 v hv)
    (fun i hi ↦ by
      have hpos : 1 ≤ #(B i) := Finset.Nonempty.card_pos hi
      fin_cases i <;> simp only [B, a, hc1, hc2, hc3] at hpos ⊢
      · rcases ha₂ with h | h <;> omega
      · rcases ha_mid with h | h <;> omega
      · rcases ha₂s with h | h <;> omega)
    hIcc
  exact totalVertexIrregularityStrength_le_of_labeling hlam

/-- **Irregularity-strength upper bound from a valid `(u, b, w)` triple.**
If `2 ≤ s`, `n := ∑ i, L i` satisfies `n + 2 ≤ 3 * s`, and valid componentwise parameters
`(u, b, w)` realize bucket totals `(s - 1, s, n + 1 - 2 * s)` (when `s` is even) or
`(s, s - 1, n + 1 - 2 * s)` (when `s` is odd), then the disjoint union of cycles `L` has
`totalVertexIrregularityStrength ≤ s`. -/
theorem totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_triple {m s : ℕ}
    (hs : 2 ≤ s) {L u b w : Fin m → ℕ} (hL : ∀ i, 3 ≤ L i)
    (hn : (∑ i, L i) + 2 ≤ 3 * s) (hsum : ∀ i, u i + 2 * b i + w i = L i)
    (hcase : ∀ i, (b i = 0 ∧ (u i = L i ∨ w i = L i)) ∨ 1 ≤ b i)
    (hu : ∑ i, u i = if s % 2 = 0 then s - 1 else s)
    (hb : ∑ i, 2 * b i = if s % 2 = 0 then s else s - 1)
    (hw : ∑ i, w i = (∑ i, L i) + 1 - 2 * s) :
    totalVertexIrregularityStrength
      (SimpleGraph.disjointUnion (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))) ≤ s := by
  rcases Nat.mod_two_eq_zero_or_one s with hpar | hpar
  · simp only [hpar, ↓reduceIte] at hu hb
    refine totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_buckets hs hL hsum hcase
      1 1 2 (Or.inr ⟨le_rfl, by omega⟩) (Or.inr ⟨le_rfl, by omega⟩) ?_
      (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega)))
    rcases Nat.eq_zero_or_pos (∑ i, w i) with h0 | _
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, by omega⟩
  · have hne : s % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hu hb
    refine totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_buckets hs hL hsum hcase
      1 2 2 (Or.inr ⟨le_rfl, by omega⟩) ?_ ?_
      (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega)))
    · rcases Nat.eq_zero_or_pos (∑ i, 2 * b i) with h0 | _
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, by omega⟩
    · rcases Nat.eq_zero_or_pos (∑ i, w i) with h0 | _
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, by omega⟩

/-- Even-`s` specialization of the glued triple upper bound. -/
theorem totalVertexIrregularityStrength_disjointUnion_cycleGraph_even {m s : ℕ}
    (hs : 2 ≤ s) (hpar : Even s) {L u b w : Fin m → ℕ} (hL : ∀ i, 3 ≤ L i)
    (hn : (∑ i, L i) + 2 ≤ 3 * s) (hsum : ∀ i, u i + 2 * b i + w i = L i)
    (hcase : ∀ i, (b i = 0 ∧ (u i = L i ∨ w i = L i)) ∨ 1 ≤ b i)
    (hu : ∑ i, u i = s - 1) (hb : ∑ i, 2 * b i = s)
    (hw : ∑ i, w i = (∑ i, L i) + 1 - 2 * s) :
    totalVertexIrregularityStrength
      (SimpleGraph.disjointUnion (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))) ≤ s := by
  have hmod : s % 2 = 0 := Nat.even_iff.mp hpar
  exact totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_triple hs hL hn hsum hcase
    (by simp [hmod, hu]) (by simp [hmod, hb]) hw

/-- Odd-`s` specialization of the glued triple upper bound. -/
theorem totalVertexIrregularityStrength_disjointUnion_cycleGraph_odd {m s : ℕ}
    (hs : 3 ≤ s) (hpar : Odd s) {L u b w : Fin m → ℕ} (hL : ∀ i, 3 ≤ L i)
    (hn : (∑ i, L i) + 2 ≤ 3 * s) (hsum : ∀ i, u i + 2 * b i + w i = L i)
    (hcase : ∀ i, (b i = 0 ∧ (u i = L i ∨ w i = L i)) ∨ 1 ≤ b i)
    (hu : ∑ i, u i = s) (hb : ∑ i, 2 * b i = s - 1)
    (hw : ∑ i, w i = (∑ i, L i) + 1 - 2 * s) :
    totalVertexIrregularityStrength
      (SimpleGraph.disjointUnion (fun i : Fin m ↦ SimpleGraph.cycleGraph (L i))) ≤ s := by
  have hmod : s % 2 = 1 := Nat.odd_iff.mp hpar
  exact totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_triple
    (by omega) hL hn hsum hcase (by simp [hmod, hu]) (by simp [hmod, hb]) hw

end Papers.arxiv_2506_17922
