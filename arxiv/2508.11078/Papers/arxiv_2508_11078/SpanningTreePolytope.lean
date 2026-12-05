module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, "A Heuristic Alternating
   Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained
   Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design",
   arXiv:2508.11078 (2026-03-08), https://arxiv.org/abs/2508.11078. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements, formulations, and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2508_11078/README.md.
-/

public import PaperLib.Optimization.Combinatorial.MatroidPolytope
public import PaperLib.Optimization.Combinatorial.SpanningTree

/-!
# Undirected Spanning Tree Indicator Polytope, Subtour Elimination, and MST Equivalence

This module formalizes the undirected spanning-tree indicator set, its linear optimization
equivalence with the Minimum Spanning Tree (MST) problem and Kruskal realization, its
subtour-elimination characterization on `{0, 1}`-vectors, and its convex hull relative to the
unit hypercube `[0, 1]^m` and the graphic matroid base polytope, following Yacine Mokhtari,
*A Heuristic Alternating Direction Method of Multipliers Framework for Distributed and Centralized
Tree-Constrained Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow
Design* (`arXiv:2508.11078`, `interacttfssample.tex`).

## Main declarations

* **Unit hypercube**: `Papers.arxiv_2508_11078.unitCube`,
  `Papers.arxiv_2508_11078.unitCube_def`,
  `Papers.arxiv_2508_11078.mem_unitCube_iff`, `Papers.arxiv_2508_11078.convex_unitCube`,
  `Papers.arxiv_2508_11078.zero_mem_unitCube`, `Papers.arxiv_2508_11078.one_mem_unitCube`.
* **Spanning-tree indicator vectors and set**: `Papers.arxiv_2508_11078.spanningTreeVec`,
  `Papers.arxiv_2508_11078.spanningTreeIndicatorSet`,
  `Papers.arxiv_2508_11078.spanningTreeVec_injOn_isSpanningTree`,
  `Papers.arxiv_2508_11078.mem_unitCube_of_mem_spanningTreeIndicatorSet`,
  `Papers.arxiv_2508_11078.norm_sq_spanningTreeVec_of_isSpanningTree`,
  `Papers.arxiv_2508_11078.sum_spanningTreeVec_of_isSpanningTree`,
  `Papers.arxiv_2508_11078.norm_sq_eq_card_sub_one_of_mem_spanningTreeIndicatorSet`,
  `Papers.arxiv_2508_11078.sum_eq_card_sub_one_of_mem_spanningTreeIndicatorSet`.
* **MST linear optimization equivalence and Kruskal realization**:
  `Papers.arxiv_2508_11078.edgeWeightVec`,
  `Papers.arxiv_2508_11078.inner_spanningTreeVec_edgeWeightVec_eq_sum`,
  `Papers.arxiv_2508_11078.isMinOn_inner_spanningTreeIndicatorSet_iff`,
  `Papers.arxiv_2508_11078.isMinOn_inner_edgeWeightVec_iff`,
  `Papers.arxiv_2508_11078.kruskal_isMinOn_spanningTreeIndicatorSet`,
  `Papers.arxiv_2508_11078.kruskal_isMinOn_edgeWeightVec`.
* **Subtour-elimination characterization**:
  `Papers.arxiv_2508_11078.SatisfiesSubtourElimination`,
  `Papers.arxiv_2508_11078.satisfiesSubtourElimination_iff_forall_two_le`,
  `Papers.arxiv_2508_11078.satisfiesSubtourElimination_zero_one_iff`,
  `Papers.arxiv_2508_11078.satisfiesSubtourElimination_of_mem_convexHull_spanningTreeIndicatorSet`
  (convex-hull subtour elimination).
* **Convex hull, matroid base polytope bridge, and cube separation**:
  `Papers.arxiv_2508_11078.convexHull_spanningTreeIndicatorSet_subset_unitCube`,
  `Papers.arxiv_2508_11078.sum_eq_card_sub_one_of_mem_convexHull_spanningTreeIndicatorSet`,
  `Papers.arxiv_2508_11078.mem_convexHull_spanningTreeIndicatorSet_iff_basePolytope`,
  `Papers.arxiv_2508_11078.mem_convexHull_spanningTreeIndicatorSet_iff_nonneg_finsetRk`,
  `Papers.arxiv_2508_11078.zero_notMem_convexHull_spanningTreeIndicatorSet`,
  `Papers.arxiv_2508_11078.convexHull_spanningTreeIndicatorSet_ssubset_unitCube`,
  `Papers.arxiv_2508_11078.allOnes_notMem_convexHull_spanningTreeIndicatorSet_top_fin_three`.

## Source correspondence

Formalizes undirected graph tree constraints from
`interacttfssample.tex`:
* Section 1.1 (discrete feasible set `\mathcal{Z}` and relaxation `[0, 1]^m`):
  `unitCube`, `spanningTreeVec`, `spanningTreeIndicatorSet`,
  `convexHull_spanningTreeIndicatorSet_subset_unitCube`,
  `zero_notMem_convexHull_spanningTreeIndicatorSet`,
  `convexHull_spanningTreeIndicatorSet_ssubset_unitCube`,
  `allOnes_notMem_convexHull_spanningTreeIndicatorSet_top_fin_three`.
* Section 2.1.1 and Section 2.2
  (`\label{Proposition}` linear subproblem and `n - 1` norm identity):
  `norm_sq_spanningTreeVec_of_isSpanningTree`, `sum_spanningTreeVec_of_isSpanningTree`,
  `norm_sq_eq_card_sub_one_of_mem_spanningTreeIndicatorSet`,
  `sum_eq_card_sub_one_of_mem_spanningTreeIndicatorSet`, `edgeWeightVec`,
  `inner_spanningTreeVec_edgeWeightVec_eq_sum`, `isMinOn_inner_spanningTreeIndicatorSet_iff`,
  `isMinOn_inner_edgeWeightVec_iff`, `kruskal_isMinOn_spanningTreeIndicatorSet`,
  `kruskal_isMinOn_edgeWeightVec`.
* Section 3.1 (`\label{eq:MCF_tree_size}` subtour-elimination constraints):
  `SatisfiesSubtourElimination`, `satisfiesSubtourElimination_iff_forall_two_le`,
  `satisfiesSubtourElimination_zero_one_iff`,
  `mem_convexHull_spanningTreeIndicatorSet_iff_basePolytope`,
  `mem_convexHull_spanningTreeIndicatorSet_iff_nonneg_finsetRk`.

## Formalization Notes

* Section 1.1 of `interacttfssample.tex` (`arXiv:2508.11078`,
  2026-03-08) refers to `[0, 1]^m` as the convex hull of `\mathcal{Z}`. In fact, the convex
  hull of `spanningTreeIndicatorSet G` is a subset of `unitCube G.edgeFinset` that is strict
  whenever `2 ≤ Fintype.card V` (for example, `0 ∈ unitCube G.edgeFinset` fails the coordinate
  sum `|V| - 1`, and on the complete graph `K_3` the all-ones vector has coordinate sum `3 ≠ 2`).
-/

@[expose] public section

namespace Papers.arxiv_2508_11078

open scoped BigOperators InnerProductSpace

/-! ### Unit hypercube `[0, 1]^ι` -/

section UnitCube

/-- The unit hypercube `[0, 1]^ι` in `EuclideanSpace ℝ ι`. -/
def unitCube (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  { w | ∀ e, w e ∈ Set.Icc (0 : ℝ) 1 }

/-- Definitional equality for `unitCube`. -/
theorem unitCube_def (ι : Type*) :
    unitCube ι = { w : EuclideanSpace ℝ ι | ∀ e, w e ∈ Set.Icc (0 : ℝ) 1 } := rfl

/-- Membership characterization for `unitCube`. -/
@[simp, grind =] theorem mem_unitCube_iff {ι : Type*} {w : EuclideanSpace ℝ ι} :
    w ∈ unitCube ι ↔ ∀ e, w e ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The unit hypercube `unitCube ι` is convex over `ℝ`. -/
theorem convex_unitCube (ι : Type*) : Convex ℝ (unitCube ι) := by
  intro x hx y hy a b ha hb hab e
  exact convex_Icc (0 : ℝ) 1 (hx e) (hy e) ha hb hab

/-- The zero vector belongs to `unitCube ι`. -/
theorem zero_mem_unitCube (ι : Type*) : (0 : EuclideanSpace ℝ ι) ∈ unitCube ι := by
  intro e
  simp

/-- The all-ones vector belongs to `unitCube ι`. -/
theorem one_mem_unitCube (ι : Type*) :
    WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) ∈ unitCube ι := by
  intro e
  simp

end UnitCube

/-! ### Spanning-tree indicator vectors and set -/

section SpanningTreeIndicator

private lemma sum_edgeFinset_ite_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (f : Sym2 V → ℝ) :
    ∑ e : G.edgeFinset, (if e.1 ∈ T then f e.1 else 0) = ∑ e ∈ T, f e := by
  have hsub : T ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hTG he)
  rw [Finset.sum_coe_sort G.edgeFinset (fun e ↦ if e ∈ T then f e else 0)]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

/-- The `{0, 1}`-indicator vector of an edge subset `T` in `EuclideanSpace ℝ G.edgeFinset`. -/
def spanningTreeVec {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (T : Finset (Sym2 V)) : EuclideanSpace ℝ G.edgeFinset :=
  WithLp.toLp 2 (fun e ↦ if e.1 ∈ T then (1 : ℝ) else 0)

/-- Definitional formula for `spanningTreeVec`. -/
theorem spanningTreeVec_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (T : Finset (Sym2 V)) :
    spanningTreeVec G T = WithLp.toLp 2 (fun e ↦ if e.1 ∈ T then (1 : ℝ) else 0) := rfl

/-- Coordinate evaluation of `spanningTreeVec`. -/
@[simp, grind =] theorem spanningTreeVec_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (T : Finset (Sym2 V)) (e : G.edgeFinset) :
    spanningTreeVec G T e = if e.1 ∈ T then (1 : ℝ) else 0 := rfl

/-- Every `spanningTreeVec G T` lies in `unitCube G.edgeFinset`. -/
theorem spanningTreeVec_mem_unitCube {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (T : Finset (Sym2 V)) :
    spanningTreeVec G T ∈ unitCube G.edgeFinset := by
  intro e
  by_cases he : e.1 ∈ T <;> simp [he]

/-- Every coordinate of `spanningTreeVec G T` is `0` or `1`. -/
theorem spanningTreeVec_zero_or_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (T : Finset (Sym2 V)) (e : G.edgeFinset) :
    spanningTreeVec G T e = 0 ∨ spanningTreeVec G T e = 1 := by
  by_cases he : e.1 ∈ T <;> simp [he]

/-- The set of `{0, 1}`-indicator vectors of spanning trees of `G`. -/
def spanningTreeIndicatorSet {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : Set (EuclideanSpace ℝ G.edgeFinset) :=
  { z | ∃ T : Finset (Sym2 V), G.IsSpanningTree T ∧ z = spanningTreeVec G T }

/-- Definitional equality for `spanningTreeIndicatorSet`. -/
theorem spanningTreeIndicatorSet_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : spanningTreeIndicatorSet G =
      { z | ∃ T : Finset (Sym2 V), G.IsSpanningTree T ∧ z = spanningTreeVec G T } := rfl

/-- Membership characterization for `spanningTreeIndicatorSet`. -/
@[simp, grind =] theorem mem_spanningTreeIndicatorSet_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset} :
    z ∈ spanningTreeIndicatorSet G ↔
      ∃ T : Finset (Sym2 V), G.IsSpanningTree T ∧ z = spanningTreeVec G T := Iff.rfl

/-- `spanningTreeVec G` is injective on spanning trees of `G`. -/
theorem spanningTreeVec_injOn_isSpanningTree {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Set.InjOn (spanningTreeVec G)
      { T : Finset (Sym2 V) | G.IsSpanningTree (T : Set (Sym2 V)) } := by
  intro T₁ hT₁ T₂ hT₂ heq
  ext e
  constructor
  · intro he
    have heG : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hT₁.1 he)
    have hval := congrArg (fun v : EuclideanSpace ℝ G.edgeFinset ↦ v ⟨e, heG⟩) heq
    simp only [spanningTreeVec_apply, he, ↓reduceIte] at hval
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hval
    exact one_ne_zero hval
  · intro he
    have heG : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hT₂.1 he)
    have hval := congrArg (fun v : EuclideanSpace ℝ G.edgeFinset ↦ v ⟨e, heG⟩) heq
    simp only [spanningTreeVec_apply, he, ↓reduceIte] at hval
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hval
    exact zero_ne_one hval

/-- Every point in `spanningTreeIndicatorSet G` lies in `unitCube G.edgeFinset`. -/
theorem mem_unitCube_of_mem_spanningTreeIndicatorSet {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset}
    (hz : z ∈ spanningTreeIndicatorSet G) : z ∈ unitCube G.edgeFinset := by
  obtain ⟨T, _, rfl⟩ := hz
  exact spanningTreeVec_mem_unitCube G T

/-- The coordinate sum of a spanning-tree indicator vector equals `|V| - 1`. -/
theorem sum_spanningTreeVec_of_isSpanningTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) :
    ∑ e : G.edgeFinset, spanningTreeVec G T e = (Fintype.card V : ℝ) - 1 := by
  have hsum : ∑ e : G.edgeFinset, spanningTreeVec G T e = (T.card : ℝ) := by
    simp_rw [spanningTreeVec_apply]
    rw [sum_edgeFinset_ite_mem hT.1 (fun _ ↦ (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (T.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast hT.card_add_one
  linarith

/-- The squared Euclidean norm of a spanning-tree indicator vector equals `|V| - 1`. -/
theorem norm_sq_spanningTreeVec_of_isSpanningTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) :
    ‖spanningTreeVec G T‖ ^ 2 = (Fintype.card V : ℝ) - 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ e : G.edgeFinset, spanningTreeVec G T e ^ 2 =
      ∑ e : G.edgeFinset, spanningTreeVec G T e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases spanningTreeVec_zero_or_one G T e with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring
  rw [hsq]
  exact sum_spanningTreeVec_of_isSpanningTree hT

/-- Every point in `spanningTreeIndicatorSet G` has coordinate sum `|V| - 1`. -/
theorem sum_eq_card_sub_one_of_mem_spanningTreeIndicatorSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset}
    (hz : z ∈ spanningTreeIndicatorSet G) :
    ∑ e : G.edgeFinset, z e = (Fintype.card V : ℝ) - 1 := by
  obtain ⟨T, hT, rfl⟩ := hz
  exact sum_spanningTreeVec_of_isSpanningTree hT

/-- Every point in `spanningTreeIndicatorSet G` has squared Euclidean norm `|V| - 1`. -/
theorem norm_sq_eq_card_sub_one_of_mem_spanningTreeIndicatorSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset}
    (hz : z ∈ spanningTreeIndicatorSet G) :
    ‖z‖ ^ 2 = (Fintype.card V : ℝ) - 1 := by
  obtain ⟨T, hT, rfl⟩ := hz
  exact norm_sq_spanningTreeVec_of_isSpanningTree hT

end SpanningTreeIndicator

/-! ### MST linear optimization equivalence and Kruskal realization -/

section MstEquivalence

/-- Edge-weight vector in `EuclideanSpace ℝ G.edgeFinset` induced by `w : Sym2 V → ℝ`. -/
def edgeWeightVec {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    EuclideanSpace ℝ G.edgeFinset :=
  WithLp.toLp 2 (fun e ↦ w e.1)

/-- Definitional formula for `edgeWeightVec`. -/
theorem edgeWeightVec_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    edgeWeightVec G w = WithLp.toLp 2 (fun e ↦ w e.1) := rfl

/-- Coordinate evaluation of `edgeWeightVec`. -/
@[simp, grind =] theorem edgeWeightVec_apply {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (e : G.edgeFinset) :
    edgeWeightVec G w e = w e.1 := rfl

private lemma inner_spanningTreeVec_eq_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (h : EuclideanSpace ℝ G.edgeFinset) :
    ⟪spanningTreeVec G T, h⟫_ℝ =
      ∑ e ∈ T, (if he : e ∈ G.edgeFinset then h ⟨e, he⟩ else 0) := by
  rw [PiLp.inner_apply]
  have h1 : ∑ e : G.edgeFinset, ⟪spanningTreeVec G T e, h e⟫_ℝ =
      ∑ e : G.edgeFinset, (if e.1 ∈ T then h e else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e.1 ∈ T <;> simp [spanningTreeVec_apply, he]
  rw [h1]
  have h2 : ∑ e : G.edgeFinset, (if e.1 ∈ T then h e else 0) =
      ∑ e : G.edgeFinset, (if e.1 ∈ T then (if he : e.1 ∈ G.edgeFinset then h ⟨e.1, he⟩ else 0)
        else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases heT : e.1 ∈ T
    · rw [ite_eq_left heT, ite_eq_left heT, dite_eq_left e.2]
    · rw [ite_eq_right heT, ite_eq_right heT]
  rw [h2]
  exact sum_edgeFinset_ite_mem hTG (fun e ↦ if he : e ∈ G.edgeFinset then h ⟨e, he⟩ else 0)

/-- The inner product of `spanningTreeVec G T` with `edgeWeightVec G w` equals `∑ e ∈ T, w e`
whenever `T ⊆ G.edgeSet`. -/
theorem inner_spanningTreeVec_edgeWeightVec_eq_sum {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) (w : Sym2 V → ℝ) :
    ⟪spanningTreeVec G T, edgeWeightVec G w⟫_ℝ = ∑ e ∈ T, w e := by
  rw [inner_spanningTreeVec_eq_sum hTG]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [dite_eq_left (SimpleGraph.mem_edgeFinset.mpr (hTG he)), edgeWeightVec_apply]

/-- Linear minimization of `⟪z, h⟫_ℝ` over `spanningTreeIndicatorSet G` at `spanningTreeVec G T`
is equivalent to MST optimality for the induced edge weights on `G`. -/
theorem isMinOn_inner_spanningTreeIndicatorSet_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (h : EuclideanSpace ℝ G.edgeFinset)
    {T : Finset (Sym2 V)} (hT : G.IsSpanningTree (T : Set (Sym2 V))) :
    IsMinOn (fun z ↦ ⟪z, h⟫_ℝ) (spanningTreeIndicatorSet G) (spanningTreeVec G T) ↔
      ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
        ∑ e ∈ T, (if he : e ∈ G.edgeFinset then h ⟨e, he⟩ else 0) ≤
          ∑ e ∈ T', (if he : e ∈ G.edgeFinset then h ⟨e, he⟩ else 0) := by
  rw [isMinOn_iff]
  constructor
  · intro hmin T' hT'
    have hle := hmin (spanningTreeVec G T') ⟨T', hT', rfl⟩
    simpa only [inner_spanningTreeVec_eq_sum hT.1 h, inner_spanningTreeVec_eq_sum hT'.1 h] using hle
  · rintro hmin z ⟨T', hT', rfl⟩
    rw [inner_spanningTreeVec_eq_sum hT.1 h, inner_spanningTreeVec_eq_sum hT'.1 h]
    exact hmin T' hT'

/-- Linear minimization of `⟪z, edgeWeightVec G w⟫_ℝ` over `spanningTreeIndicatorSet G` at
`spanningTreeVec G T` is equivalent to MST optimality with respect to `w`. -/
theorem isMinOn_inner_edgeWeightVec_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) :
    IsMinOn (fun z ↦ ⟪z, edgeWeightVec G w⟫_ℝ) (spanningTreeIndicatorSet G)
        (spanningTreeVec G T) ↔
      ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' → ∑ e ∈ T, w e ≤ ∑ e ∈ T', w e := by
  rw [isMinOn_iff]
  constructor
  · intro hmin T' hT'
    have hle := hmin (spanningTreeVec G T') ⟨T', hT', rfl⟩
    simpa only [inner_spanningTreeVec_edgeWeightVec_eq_sum hT.1 w,
      inner_spanningTreeVec_edgeWeightVec_eq_sum hT'.1 w] using hle
  · rintro hmin z ⟨T', hT', rfl⟩
    rw [inner_spanningTreeVec_edgeWeightVec_eq_sum hT.1 w,
      inner_spanningTreeVec_edgeWeightVec_eq_sum hT'.1 w]
    exact hmin T' hT'

/-- **Kruskal Realization for Spanning-Tree Linear Minimization**: for any connected finite graph
`G` and edge enumeration `τ` ordering `h` nondecreasingly, `spanningTreeVec G (G.kruskalFinset τ)`
belongs to `spanningTreeIndicatorSet G` and minimizes `z ↦ ⟪z, h⟫_ℝ` on it. -/
theorem kruskal_isMinOn_spanningTreeIndicatorSet {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (h : EuclideanSpace ℝ G.edgeFinset) {m : ℕ} {τ : Fin m ≃ ↥G.edgeFinset}
    (hτ : Monotone (fun i ↦ h (τ i))) :
    spanningTreeVec G (G.kruskalFinset τ) ∈ spanningTreeIndicatorSet G ∧
      IsMinOn (fun z ↦ ⟪z, h⟫_ℝ) (spanningTreeIndicatorSet G)
        (spanningTreeVec G (G.kruskalFinset τ)) := by
  have hV_fin : Finite V := by
    let v₀ : V := hG.nonempty.some
    have hcov : (Set.univ : Set V) ⊆ insert v₀
        (⋃ e ∈ (G.edgeFinset : Set (Sym2 V)), (e : Set V)) := by
      intro v _
      rcases eq_or_ne v v₀ with rfl | hne
      · exact Set.mem_insert v₀ _
      · refine Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ?_)
        obtain ⟨w⟩ := hG v₀ v
        cases hw : w.reverse with
        | nil => exact (hne rfl).elim
        | cons hadj _ =>
          exact ⟨s(v, _), SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left v _⟩
    have hunion : (insert v₀ (⋃ e ∈ (G.edgeFinset : Set (Sym2 V)), (e : Set V))).Finite :=
      ((G.edgeFinset.finite_toSet).biUnion fun e _ ↦ by
        induction e using Sym2.inductionOn with
        | _ a b => simp [Sym2.coe_mk]).insert v₀
    exact Set.finite_univ_iff.mp (hunion.subset hcov)
  have : Fintype V := Fintype.ofFinite V
  let c : Sym2 V → ℝ := fun e ↦ if he : e ∈ G.edgeFinset then h ⟨e, he⟩ else 0
  have hcτ : Monotone (fun i ↦ c (τ i)) := by
    intro i j hij
    have hi : c (τ i).1 = h (τ i) := dite_eq_left (τ i).2
    have hj : c (τ j).1 = h (τ j) := dite_eq_left (τ j).2
    simpa only [hi, hj] using hτ hij
  obtain ⟨hT, _, _, hopt⟩ := hG.kruskal_minimum_spanning_tree hcτ
  exact ⟨⟨G.kruskalFinset τ, hT, rfl⟩,
    (isMinOn_inner_spanningTreeIndicatorSet_iff h hT).mpr hopt⟩

/-- **Kruskal Realization for Edge-Weight Minimization**: for any connected finite graph `G`,
weight function `w : Sym2 V → ℝ`, and edge enumeration `τ` ordering `w` nondecreasingly on
`G.edgeFinset`, `spanningTreeVec G (G.kruskalFinset τ)` belongs to `spanningTreeIndicatorSet G`
and minimizes `z ↦ ⟪z, edgeWeightVec G w⟫_ℝ` on it. -/
theorem kruskal_isMinOn_edgeWeightVec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (w : Sym2 V → ℝ) {m : ℕ}
    {τ : Fin m ≃ ↥G.edgeFinset} (hτ : Monotone (fun i ↦ w (τ i))) :
    spanningTreeVec G (G.kruskalFinset τ) ∈ spanningTreeIndicatorSet G ∧
      IsMinOn (fun z ↦ ⟪z, edgeWeightVec G w⟫_ℝ) (spanningTreeIndicatorSet G)
        (spanningTreeVec G (G.kruskalFinset τ)) := by
  have hres := kruskal_isMinOn_spanningTreeIndicatorSet hG (edgeWeightVec G w)
    (fun i j hij ↦ by simpa only [edgeWeightVec_apply] using hτ hij)
  exact hres

end MstEquivalence

/-! ### Subtour-elimination characterization -/

section SubtourElimination

/-- The subtour-elimination and total-size constraints on `z : EuclideanSpace ℝ G.edgeFinset`:
`∑ e, z e = |V| - 1` and `∑_{e ⊆ S} z e ≤ |S| - 1` for every proper vertex subset `S` with
`|S| ≥ 2`. -/
noncomputable def SatisfiesSubtourElimination {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (z : EuclideanSpace ℝ G.edgeFinset) : Prop := by
  classical
  exact (∑ e : G.edgeFinset, z e = (Fintype.card V : ℝ) - 1) ∧
    ∀ S : Finset V, 2 ≤ S.card → S ≠ Finset.univ →
      ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then z e else 0) ≤ (S.card : ℝ) - 1

/-- Definitional formula for `SatisfiesSubtourElimination`. -/
theorem satisfiesSubtourElimination_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (z : EuclideanSpace ℝ G.edgeFinset) :
    SatisfiesSubtourElimination G z =
      ((∑ e : G.edgeFinset, z e = (Fintype.card V : ℝ) - 1) ∧
        ∀ S : Finset V, 2 ≤ S.card → S ≠ Finset.univ →
          ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then z e else 0) ≤ (S.card : ℝ) - 1) := by
  classical
  dsimp only [SatisfiesSubtourElimination]
  congr!

/-- Characterization of `SatisfiesSubtourElimination` via proper subsets `S` with `2 ≤ S.card`. -/
@[simp, grind =] theorem satisfiesSubtourElimination_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset} :
    SatisfiesSubtourElimination G z ↔
      (∑ e : G.edgeFinset, z e = (Fintype.card V : ℝ) - 1) ∧
        ∀ S : Finset V, 2 ≤ S.card → S ≠ Finset.univ →
          ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then z e else 0) ≤ (S.card : ℝ) - 1 := by
  rw [satisfiesSubtourElimination_def]

/-- `SatisfiesSubtourElimination` is equivalent to imposing the subtour inequality over all
subsets `S : Finset V` with `2 ≤ S.card` (including `S = Finset.univ`). -/
theorem satisfiesSubtourElimination_iff_forall_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset} :
    SatisfiesSubtourElimination G z ↔
      (∑ e : G.edgeFinset, z e = (Fintype.card V : ℝ) - 1) ∧
        ∀ S : Finset V, 2 ≤ S.card →
          ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then z e else 0) ≤ (S.card : ℝ) - 1 := by
  rw [satisfiesSubtourElimination_iff]
  refine ⟨fun ⟨htot, hsub⟩ ↦ ⟨htot, fun S hS ↦ ?_⟩,
    fun ⟨htot, hsub⟩ ↦ ⟨htot, fun S hS _ ↦ hsub S hS⟩⟩
  by_cases hU : S = Finset.univ
  · subst hU
    have hsum : ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ (Finset.univ : Finset V) then z e else 0) =
        ∑ e : G.edgeFinset, z e :=
      Finset.sum_congr rfl fun e _ ↦ ite_eq_left (fun v _ ↦ Finset.mem_univ v)
    rw [hsum, htot, Finset.card_univ]
  · exact hsub S hS hU

private lemma sum_spanningTreeVec_subset_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) {S : Finset V} (hS : 1 ≤ S.card) :
    ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then spanningTreeVec G T e else 0) ≤
      (S.card : ℝ) - 1 := by
  classical
  let H : SimpleGraph ↑S := (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).induce (S : Set V)
  have hH_acyc : H.IsAcyclic := hT.2.isAcyclic.induce (S : Set V)
  have hS_ne : Nonempty ↑S := Finset.Nonempty.coe_sort (Finset.card_pos.mp hS)
  have hcomp_pos : 1 ≤ Nat.card H.ConnectedComponent := by
    have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk hS_ne.some⟩
    exact Nat.card_pos
  have hncard := hH_acyc.ncard_edgeSet_add_card_connectedComponent
  have hVcard : Nat.card ↑S = S.card := Nat.card_coe_set_eq (S : Set V) |>.trans
    (by simp)
  have hHcard_le : H.edgeFinset.card + 1 ≤ S.card := by
    rw [← hVcard, ← hncard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  let A : Finset G.edgeFinset :=
    Finset.univ.filter (fun e : G.edgeFinset ↦ e.1 ∈ T ∧ ∀ v ∈ e.1, v ∈ S)
  have hsumA : ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then spanningTreeVec G T e else 0) =
      (A.card : ℝ) := by
    have hite : ∀ e : G.edgeFinset,
        (if ∀ v ∈ e.1, v ∈ S then spanningTreeVec G T e else 0) =
          if e ∈ A then (1 : ℝ) else 0 := fun e ↦ by
      by_cases h1 : ∀ v ∈ e.1, v ∈ S <;> by_cases h2 : e.1 ∈ T <;>
        simp [A, h1, h2, spanningTreeVec_apply]
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hA_le : A.card ≤ H.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun e ↦ if he : ∀ v ∈ e.1, v ∈ S then e.1.attachWith he else s(hS_ne.some, hS_ne.some))
      (fun e heA ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · obtain ⟨heT, heS⟩ := (Finset.mem_filter.mp heA).2
      dsimp only
      rw [dite_eq_left heS, Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      have hedgeT : e.1 ∈ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet := by
        rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr
          (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hT.1 he))]
        exact heT
      rcases Sym2.mk_surjective e.1 with ⟨⟨u, v⟩, huv⟩
      change s(u, v) = e.1 at huv
      have heS' : ∀ x ∈ s(u, v), x ∈ S := fun x hx ↦ heS x (huv ▸ hx)
      have hu : u ∈ S := heS' u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := heS' v (Sym2.mem_mk_right u v)
      have hadj : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Adj u v := by
        rw [← SimpleGraph.mem_edgeSet, huv]
        exact hedgeT
      have hmk : e.1.attachWith heS = s(⟨u, hu⟩, ⟨v, hv⟩) := by
        apply Sym2.map.injective Subtype.coe_injective
        rw [Sym2.attachWith_map_subtypeVal, Sym2.map_mk, huv]
      rw [hmk, SimpleGraph.mem_edgeSet]
      exact hadj
    · obtain ⟨_, heS₁⟩ := (Finset.mem_filter.mp he₁).2
      obtain ⟨_, heS₂⟩ := (Finset.mem_filter.mp he₂).2
      dsimp only at heq
      rw [dite_eq_left heS₁, dite_eq_left heS₂] at heq
      have hmap := congrArg (Sym2.map Subtype.val) heq
      simp only [Sym2.attachWith_map_subtypeVal] at hmap
      exact Subtype.ext hmap
  rw [hsumA]
  have hle_nat : A.card + 1 ≤ S.card := (Nat.add_le_add_right hA_le 1).trans hHcard_le
  have hle_real : (A.card : ℝ) + 1 ≤ S.card := by exact_mod_cast hle_nat
  linarith

/-- Every indicator vector of a spanning tree satisfies `SatisfiesSubtourElimination`. -/
theorem satisfiesSubtourElimination_of_mem_spanningTreeIndicatorSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset}
    (hz : z ∈ spanningTreeIndicatorSet G) : SatisfiesSubtourElimination G z := by
  obtain ⟨T, hT, rfl⟩ := hz
  rw [satisfiesSubtourElimination_iff]
  exact ⟨sum_spanningTreeVec_of_isSpanningTree hT,
    fun S hS _ ↦ sum_spanningTreeVec_subset_le hT (by omega)⟩

/-- Every point in `convexHull ℝ (spanningTreeIndicatorSet G)` satisfies
`SatisfiesSubtourElimination`. -/
theorem satisfiesSubtourElimination_of_mem_convexHull_spanningTreeIndicatorSet {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {z : EuclideanSpace ℝ G.edgeFinset} (hz : z ∈ convexHull ℝ (spanningTreeIndicatorSet G)) :
    SatisfiesSubtourElimination G z := by
  have hconv : Convex ℝ { w : EuclideanSpace ℝ G.edgeFinset |
      SatisfiesSubtourElimination G w } := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq, satisfiesSubtourElimination_iff] at hx hy ⊢
    refine ⟨?_, fun S hS hU ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.1, hy.1]
      rw [← add_mul, hab, one_mul]
    · have hsum : ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then (a • x + b • y) e else 0) =
          a * ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then x e else 0) +
          b * ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then y e else 0) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [hsum]
      have hxa := mul_le_mul_of_nonneg_left (hx.2 S hS hU) ha
      have hyb := mul_le_mul_of_nonneg_left (hy.2 S hS hU) hb
      calc
        a * ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then x e else 0) +
            b * ∑ e : G.edgeFinset, (if ∀ v ∈ e.1, v ∈ S then y e else 0)
          ≤ a * ((S.card : ℝ) - 1) + b * ((S.card : ℝ) - 1) := add_le_add hxa hyb
        _ = (S.card : ℝ) - 1 := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (fun _ hw ↦ satisfiesSubtourElimination_of_mem_spanningTreeIndicatorSet hw)
    hconv hz

/-- **Subtour-Elimination Characterization of `{0, 1}` Spanning-Tree Vectors**: for any finite
simple graph `G` and any `{0, 1}`-vector `z : EuclideanSpace ℝ G.edgeFinset`, `z` satisfies
`SatisfiesSubtourElimination G z` if and only if `z ∈ spanningTreeIndicatorSet G`. -/
theorem satisfiesSubtourElimination_zero_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset}
    (h01 : ∀ e, z e = 0 ∨ z e = 1) :
    SatisfiesSubtourElimination G z ↔ z ∈ spanningTreeIndicatorSet G := by
  refine ⟨fun hz ↦ ?_, satisfiesSubtourElimination_of_mem_spanningTreeIndicatorSet⟩
  rw [satisfiesSubtourElimination_iff_forall_two_le] at hz
  obtain ⟨htot, hsub⟩ := hz
  have hV_pos : 1 ≤ Fintype.card V := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := by omega
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    have hsum0 : ∑ e : G.edgeFinset, z e = 0 := Finset.sum_eq_zero fun e _ ↦
      isEmptyElim e.1.out.1
    rw [hsum0, hcard0] at htot
    norm_num at htot
  let E₁ : Finset G.edgeFinset := Finset.univ.filter (fun e : G.edgeFinset ↦ z e = 1)
  let T : Finset (Sym2 V) := E₁.image Subtype.val
  have hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact SimpleGraph.mem_edgeFinset.mp e'.2
  have hz_eq : z = spanningTreeVec G T := by
    ext e
    by_cases he : z e = 1
    · have heT : e.1 ∈ T :=
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩
      simp [spanningTreeVec_apply, he, heT]
    · have h0 : z e = 0 := (h01 e).resolve_right he
      have heT : e.1 ∉ T := by
        intro hm
        obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hm
        obtain rfl : e' = e := Subtype.ext heq
        exact he (Finset.mem_filter.mp he').2
      simp [spanningTreeVec_apply, h0, heT]
  have hTcard : T.card = Fintype.card V - 1 := by
    have hsumT : ∑ e : G.edgeFinset, z e = (T.card : ℝ) := by
      rw [hz_eq]
      simp_rw [spanningTreeVec_apply]
      rw [sum_edgeFinset_ite_mem hTG (fun _ ↦ (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsumT] at htot
    have htot' : (T.card : ℝ) + 1 = Fintype.card V := by linarith
    have hnat : T.card + 1 = Fintype.card V := by exact_mod_cast htot'
    omega
  have hacyc : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsAcyclic := by
    intro v c hc
    let S : Finset V := c.support.toFinset
    have hv_tail : v ∈ c.support.tail := by
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons hadj r =>
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact SimpleGraph.Walk.end_mem_support r
    have hS_eq : S = c.support.tail.toFinset := by
      ext w
      simp only [S, List.mem_toFinset]
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons hadj r =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons]
        exact ⟨fun h ↦ h.elim (fun hw ↦ hw ▸ hv_tail) id, Or.inr⟩
    have hS_card : S.card = c.length := by
      rw [hS_eq, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    have hS_two : 2 ≤ S.card := by
      rw [hS_card]
      exact le_trans (by decide : 2 ≤ 3) hc.three_le_length
    have hbound := hsub S hS_two
    have hedge_sub : c.edges.toFinset ⊆ T := by
      intro e he
      have he_mem : e ∈ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet :=
        c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr
        (Set.disjoint_left.mpr fun _ he' ↦ G.not_isDiag_of_mem_edgeSet (hTG he'))] at he_mem
      exact Finset.mem_coe.mp he_mem
    have hsum_ge : (c.edges.toFinset.card : ℝ) ≤
        ∑ e : G.edgeFinset, (if ∀ w ∈ e.1, w ∈ S then z e else 0) := by
      rw [hz_eq]
      let B : Finset G.edgeFinset :=
        Finset.univ.filter (fun e : G.edgeFinset ↦ e.1 ∈ c.edges.toFinset)
      have hB_card : B.card = c.edges.toFinset.card := by
        refine Finset.card_bij (fun e _ ↦ e.1)
          (fun e he ↦ (Finset.mem_filter.mp he).2)
          (fun e₁ _ e₂ _ heq ↦ Subtype.ext heq)
          (fun e he ↦ ?_)
        have heG : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hTG (hedge_sub he))
        exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      have hsumB : (B.card : ℝ) = ∑ e ∈ B,
          (if ∀ w ∈ e.1, w ∈ S then spanningTreeVec G T e else 0) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he_edges : e.1 ∈ c.edges := List.mem_toFinset.mp (Finset.mem_filter.mp he).2
        have heT : e.1 ∈ T := hedge_sub (Finset.mem_filter.mp he).2
        have heS : ∀ w ∈ e.1, w ∈ S := fun w hw ↦
          List.mem_toFinset.mpr (c.mem_support_of_mem_edges he_edges hw)
        rw [ite_eq_left heS, spanningTreeVec_apply, ite_eq_left heT]
      rw [← hB_card, hsumB]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun e _ _ ↦ ?_
      split_ifs with heS
      · rcases spanningTreeVec_zero_or_one G T e with h0 | h1 <;> linarith
      · exact le_rfl
    have hce_card : c.edges.toFinset.card = S.card := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges, hS_card]
    rw [hce_card] at hsum_ge
    linarith
  have hcomp : Nat.card (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).ConnectedComponent = 1 := by
    have hadd := SimpleGraph.card_add_card_connectedComponent_of_subset_edgeSet_fintype hTG hacyc
    omega
  have hconn : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Connected :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mp hcomp
  exact ⟨T, ⟨hTG, ⟨hconn, hacyc⟩⟩, hz_eq⟩

end SubtourElimination

/-! ### Convex hull, matroid base polytope bridge, and cube separation -/

section ConvexHullPolytope

/-- The convex hull of `spanningTreeIndicatorSet G` is contained in `unitCube G.edgeFinset`. -/
theorem convexHull_spanningTreeIndicatorSet_subset_unitCube {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    convexHull ℝ (spanningTreeIndicatorSet G) ⊆ unitCube G.edgeFinset :=
  convexHull_min (fun _ hz ↦ mem_unitCube_of_mem_spanningTreeIndicatorSet hz)
    (convex_unitCube G.edgeFinset)

/-- Every point in `convexHull ℝ (spanningTreeIndicatorSet G)` has coordinate sum `|V| - 1`. -/
theorem sum_eq_card_sub_one_of_mem_convexHull_spanningTreeIndicatorSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {z : EuclideanSpace ℝ G.edgeFinset}
    (hz : z ∈ convexHull ℝ (spanningTreeIndicatorSet G)) :
    ∑ e : G.edgeFinset, z e = (Fintype.card V : ℝ) - 1 :=
  (satisfiesSubtourElimination_iff.mp
    (satisfiesSubtourElimination_of_mem_convexHull_spanningTreeIndicatorSet hz)).1

/-- **Graphic Matroid Base Polytope Bridge**: when `G` is connected, a vector `z` lies in
`convexHull ℝ (spanningTreeIndicatorSet G)` if and only if its zero-extension to `Sym2 V → ℝ`
belongs to `G.graphicMatroid.basePolytope`. -/
theorem mem_convexHull_spanningTreeIndicatorSet_iff_basePolytope {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (z : EuclideanSpace ℝ G.edgeFinset) :
    z ∈ convexHull ℝ (spanningTreeIndicatorSet G) ↔
      (fun e : Sym2 V ↦ if he : e ∈ G.edgeFinset then z ⟨e, he⟩ else 0) ∈
        G.graphicMatroid.basePolytope := by
  classical
  let L : EuclideanSpace ℝ G.edgeFinset →ₗ[ℝ] (Sym2 V → ℝ) :=
    { toFun := fun w e ↦ if he : e ∈ G.edgeFinset then w ⟨e, he⟩ else 0
      map_add' := fun x y ↦ by
        ext e
        simp only [Pi.add_apply, PiLp.add_apply]
        by_cases he : e ∈ G.edgeFinset
        · rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]
        · rw [dite_eq_right he, dite_eq_right he, dite_eq_right he]; ring
      map_smul' := fun a x ↦ by
        ext e
        simp only [RingHom.id_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases he : e ∈ G.edgeFinset
        · rw [dite_eq_left he, dite_eq_left he]
        · rw [dite_eq_right he, dite_eq_right he]; ring }
  have hL_inj : Function.Injective L := by
    intro x y hxy
    ext e
    have h := congrFun hxy e.1
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left e.2] using h
  have hL_vec : ∀ T : Finset (Sym2 V), (T : Set (Sym2 V)) ⊆ G.edgeSet →
      L (spanningTreeVec G T) = Set.indicator (T : Set (Sym2 V)) (1 : Sym2 V → ℝ) := by
    intro T hTG
    ext e
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases heG : e ∈ G.edgeFinset
    · rw [dite_eq_left heG, spanningTreeVec_apply]
      by_cases heT : e ∈ T <;> simp [heT]
    · have heT : e ∉ T := fun hm ↦ heG (SimpleGraph.mem_edgeFinset.mpr (hTG hm))
      rw [dite_eq_right heG]
      simp [heT]
  have himg : L '' spanningTreeIndicatorSet G =
      (fun B : Set (Sym2 V) ↦ Set.indicator B (1 : Sym2 V → ℝ)) ''
        { B : Set (Sym2 V) | G.graphicMatroid.IsBase B } := by
    ext y
    constructor
    · rintro ⟨w, ⟨T, hT, rfl⟩, rfl⟩
      refine ⟨(T : Set (Sym2 V)), hG.graphicMatroid_isBase_iff_isSpanningTree.mpr hT, ?_⟩
      exact (hL_vec T hT.1).symm
    · rintro ⟨B, hB, rfl⟩
      have hBT := hG.graphicMatroid_isBase_iff_isSpanningTree.mp hB
      have hBfin : B.Finite := (G.edgeFinset.finite_toSet).subset
        (by simpa [SimpleGraph.coe_edgeFinset] using hBT.1)
      let T : Finset (Sym2 V) := hBfin.toFinset
      have hTB : (T : Set (Sym2 V)) = B := hBfin.coe_toFinset
      refine ⟨spanningTreeVec G T, ⟨T, hTB.symm ▸ hBT, rfl⟩, ?_⟩
      rw [hL_vec T (hTB.symm ▸ hBT.1), hTB]
  change z ∈ convexHull ℝ (spanningTreeIndicatorSet G) ↔ L z ∈ G.graphicMatroid.basePolytope
  rw [← hL_inj.mem_set_image, LinearMap.image_convexHull, himg, Matroid.basePolytope_def]

/-- **Edmonds Rank-Inequality Characterization of the Spanning Tree Polytope**: for a connected
finite graph `G`, `z ∈ convexHull ℝ (spanningTreeIndicatorSet G)` holds if and only if `z` is
nonnegative, sums to `|V| - 1`, and satisfies `∑_{e ∈ A} z_e ≤ rk_{M(G)}(A)` for every
`A : Finset (Sym2 V)`. -/
theorem mem_convexHull_spanningTreeIndicatorSet_iff_nonneg_finsetRk {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (z : EuclideanSpace ℝ G.edgeFinset) :
    z ∈ convexHull ℝ (spanningTreeIndicatorSet G) ↔
      (∀ e, 0 ≤ z e) ∧ (∑ e : G.edgeFinset, z e = (Fintype.card V : ℝ) - 1) ∧
        ∀ A : Finset (Sym2 V),
          ∑ e : G.edgeFinset, (if e.1 ∈ A then z e else 0) ≤
            (G.graphicMatroid.finsetRk A : ℝ) := by
  classical
  rw [mem_convexHull_spanningTreeIndicatorSet_iff_basePolytope hG z,
    G.graphicMatroid.mem_basePolytope_iff_nonneg_finsetRk]
  let w : Sym2 V → ℝ := fun e ↦ if he : e ∈ G.edgeFinset then z ⟨e, he⟩ else 0
  have hw_nonneg : (∀ e : Sym2 V, 0 ≤ w e) ↔ ∀ e : G.edgeFinset, 0 ≤ z e := by
    refine ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
    · simpa only [w, dite_eq_left e.2] using h e.1
    · by_cases he : e ∈ G.edgeFinset
      · simpa only [w, dite_eq_left he] using h ⟨e, he⟩
      · dsimp only [w]; rw [dite_eq_right he]
  have hw_tot : ∑ e : Sym2 V, w e = ∑ e : G.edgeFinset, z e := by
    rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset) fun e _ he ↦ dite_eq_right he]
    rw [← Finset.sum_coe_sort G.edgeFinset (fun e ↦ w e)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact dite_eq_left e.2
  have hrk : (G.graphicMatroid.rank : ℝ) = (Fintype.card V : ℝ) - 1 := by
    obtain ⟨B, hB⟩ := G.graphicMatroid.exists_isBase
    have hBfin : B.Finite := (G.edgeFinset.finite_toSet).subset
      (by simpa [SimpleGraph.coe_edgeFinset] using hB.subset_ground)
    let T : Finset (Sym2 V) := hBfin.toFinset
    have hTB : (T : Set (Sym2 V)) = B := hBfin.coe_toFinset
    have hcard_add : T.card + 1 = Fintype.card V :=
      hG.card_add_one_of_graphicMatroid_isBase (hTB.symm ▸ hB)
    have hcard_rk : T.card = G.graphicMatroid.rank := by
      rw [← Set.ncard_coe_finset, hTB]
      exact hB.ncard_eq_rank
    have hreal : (G.graphicMatroid.rank : ℝ) + 1 = Fintype.card V := by
      exact_mod_cast hcard_rk ▸ hcard_add
    linarith
  have hw_sub : ∀ A : Finset (Sym2 V),
      ∑ e ∈ A, w e = ∑ e : G.edgeFinset, (if e.1 ∈ A then z e else 0) := fun A ↦ by
    have h1 : ∑ e ∈ A, w e = ∑ e ∈ A ∩ G.edgeFinset, w e := by
      rw [← Finset.sum_subset Finset.inter_subset_left fun e _ he ↦ ?_]
      have heG : e ∉ G.edgeFinset := fun hm ↦ he (Finset.mem_inter.mpr ⟨‹_›, hm⟩)
      exact dite_eq_right heG
    have h2 : ∑ e : G.edgeFinset, (if e.1 ∈ A then z e else 0) =
        ∑ e ∈ G.edgeFinset ∩ A, w e := by
      have hcongr : ∑ e : G.edgeFinset, (if e.1 ∈ A then z e else 0) =
          ∑ e : G.edgeFinset, (if e.1 ∈ A then w e.1 else 0) :=
        Finset.sum_congr rfl fun e _ ↦ by
          by_cases heA : e.1 ∈ A
          · rw [ite_eq_left heA, ite_eq_left heA]
            dsimp only [w]
            rw [dite_eq_left e.2]
          · rw [ite_eq_right heA, ite_eq_right heA]
      rw [hcongr, Finset.sum_coe_sort G.edgeFinset (fun e ↦ if e ∈ A then w e else 0),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    rw [h1, h2, Finset.inter_comm]
  simp_rw [w] at hw_nonneg hw_tot hw_sub
  simp only [hw_nonneg, hw_tot, hrk, hw_sub]

/-- Whenever `2 ≤ Fintype.card V`, the zero vector lies in `unitCube G.edgeFinset` but outside
`convexHull ℝ (spanningTreeIndicatorSet G)`. -/
theorem zero_notMem_convexHull_spanningTreeIndicatorSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hV : 2 ≤ Fintype.card V) :
    (0 : EuclideanSpace ℝ G.edgeFinset) ∈ unitCube G.edgeFinset ∧
      (0 : EuclideanSpace ℝ G.edgeFinset) ∉ convexHull ℝ (spanningTreeIndicatorSet G) := by
  refine ⟨zero_mem_unitCube G.edgeFinset, fun hz ↦ ?_⟩
  have hsum := sum_eq_card_sub_one_of_mem_convexHull_spanningTreeIndicatorSet hz
  have hcard : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  simp only [PiLp.zero_apply, Finset.sum_const_zero] at hsum
  linarith

/-- Whenever `2 ≤ Fintype.card V`, the convex hull of `spanningTreeIndicatorSet G` is strictly
contained in `unitCube G.edgeFinset`. -/
theorem convexHull_spanningTreeIndicatorSet_ssubset_unitCube {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hV : 2 ≤ Fintype.card V) :
    convexHull ℝ (spanningTreeIndicatorSet G) ⊂ unitCube G.edgeFinset :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨convexHull_spanningTreeIndicatorSet_subset_unitCube G, fun heq ↦
      (zero_notMem_convexHull_spanningTreeIndicatorSet G hV).2
        (heq.symm ▸ zero_mem_unitCube G.edgeFinset)⟩

/-- On `⊤ : SimpleGraph (Fin 3)` (`K_3`), the all-ones vector lies in the unit cube `[0, 1]^3`
but outside `convexHull ℝ (spanningTreeIndicatorSet (⊤ : SimpleGraph (Fin 3)))`. -/
theorem allOnes_notMem_convexHull_spanningTreeIndicatorSet_top_fin_three :
    WithLp.toLp 2 (fun _ : (⊤ : SimpleGraph (Fin 3)).edgeFinset ↦ (1 : ℝ)) ∈
        unitCube (⊤ : SimpleGraph (Fin 3)).edgeFinset ∧
      WithLp.toLp 2 (fun _ : (⊤ : SimpleGraph (Fin 3)).edgeFinset ↦ (1 : ℝ)) ∉
        convexHull ℝ (spanningTreeIndicatorSet (⊤ : SimpleGraph (Fin 3))) := by
  refine ⟨one_mem_unitCube _, fun hz ↦ ?_⟩
  have hsum := sum_eq_card_sub_one_of_mem_convexHull_spanningTreeIndicatorSet hz
  have hones : ∑ e : (⊤ : SimpleGraph (Fin 3)).edgeFinset,
      (WithLp.toLp 2 (fun _ : (⊤ : SimpleGraph (Fin 3)).edgeFinset ↦ (1 : ℝ))) e =
        ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) := by
    simp [Finset.sum_const]
  have hcardE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [hones, hcardE] at hsum
  norm_num at hsum

/-- Non-vacuity witness on `K_3`: `SimpleGraph.optSpanningTreeFinThree` induces a point in
`spanningTreeIndicatorSet (⊤ : SimpleGraph (Fin 3))` satisfying subtour elimination. -/
theorem optSpanningTreeFinThree_witness :
    spanningTreeVec (⊤ : SimpleGraph (Fin 3)) SimpleGraph.optSpanningTreeFinThree ∈
        spanningTreeIndicatorSet (⊤ : SimpleGraph (Fin 3)) ∧
      SatisfiesSubtourElimination (⊤ : SimpleGraph (Fin 3))
        (spanningTreeVec (⊤ : SimpleGraph (Fin 3)) SimpleGraph.optSpanningTreeFinThree) :=
  ⟨⟨SimpleGraph.optSpanningTreeFinThree, SimpleGraph.isSpanningTree_optSpanningTreeFinThree, rfl⟩,
    satisfiesSubtourElimination_of_mem_spanningTreeIndicatorSet
      ⟨SimpleGraph.optSpanningTreeFinThree, SimpleGraph.isSpanningTree_optSpanningTreeFinThree,
        rfl⟩⟩

end ConvexHullPolytope

end Papers.arxiv_2508_11078

end
