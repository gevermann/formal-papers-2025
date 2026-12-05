module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_07361.Defs

/-!
# Metric and Measure Invariants, Hilbert Spaces, and Graph Laplacian

This module develops the metric and measure invariants, Hilbert-space inner products, and weighted
graph Laplacian $\Delta = -d^* d$ on finite weighted graphs with boundary $(G, B, m, w)$:

1. **Global and boundary invariants**: the subset-restricted vertex-measure pairing
   $\langle u, v \rangle_S = \sum_{x \in S} u(x) v(x) m_x$, the boundary volume
   $V_B = \sum_{x \in B} m_x$, the minimum edge weight $w_0 = \min_{e \in E(G)} w_e$, the minimum
   boundary vertex measure $m_0 = \min_{x \in B} m_x$, and the intrinsic boundary diameter
   $d_B = \max \{ d_G(x, y) \mid x, y \in B \}$.
2. **Finite-dimensional Hilbert structures**: `InnerProductSpace ℝ` and `CompleteSpace` instances
   on $A^0(G)$, $A^1(G)$, and $\mathbb{R}^B$ induced by their weighted embeddings into
   `EuclideanSpace`, together with explicit finite-sum formulas for their inner products.
3. **Codifferential and weighted Laplacian**: $d^* : A^1(G) \toₗ[\mathbb{R}] A^0(G)$,
   $\Delta = -d^* d : A^0(G) \toₗ[\mathbb{R}] A^0(G)$, integration by parts
   $\langle \Delta u, v \rangle = -\langle du, dv \rangle$, and constancy of harmonic functions on
   connected graphs.

## Main declarations

- `WeightedBoundaryGraph.minEdgeWeight`, `WeightedBoundaryGraph.minBoundaryMeasure`,
  `WeightedBoundaryGraph.boundaryDiam`, `WeightedBoundaryGraph.boundaryDiam_eq_dist_of_eq_pair`.
- `WeightedBoundaryGraph.setInner`, `WeightedBoundaryGraph.boundaryVolume`.
- `WeightedBoundaryGraph.finrank_boundarySpace`,
  `WeightedBoundaryGraph.inner_boundarySpace_eq_finsum`,
  `WeightedBoundaryGraph.inner_zeroForms_eq`, `WeightedBoundaryGraph.inner_oneForms_eq_half_sum`.
- `WeightedBoundaryGraph.codifferential`, `WeightedBoundaryGraph.laplacian`,
  `WeightedBoundaryGraph.inner_laplacian_left`, `WeightedBoundaryGraph.inner_laplacian_right`,
  `WeightedBoundaryGraph.laplacian_eq_zero_iff_const_of_connected`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`):
- Section 1 invariants $d_B, V_B, w_0, m_0$ (`lines 133–158`): `boundaryDiam`, `boundaryVolume`,
  `minEdgeWeight`, `minBoundaryMeasure`.
- Section 2 inner products on $A^0(G)$, $A^1(G)$, $\mathbb{R}^B$, adjoint $d^*$, Laplacian
  $\Delta = -d^* d$, and `\label{eq-integration-by-part}` (`lines 197–221`): `inner_zeroForms_eq`,
  `inner_oneForms_eq_half_sum`, `inner_boundarySpace_eq_finsum`, `codifferential`, `laplacian`,
  `inner_laplacian_left`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
attribute [local instance] Classical.propDecidable

namespace Papers.arxiv_2504_07361

open SimpleGraph

/-! ### Invariant Definitions and Nonemptiness Guards -/

section InvariantDefs

variable {V : Type*}

namespace WeightedBoundaryGraph

/-- Minimum edge weight $w_0 = \min_{e \in E(G)} w_e$. -/
noncomputable def minEdgeWeight (W : WeightedBoundaryGraph V) : ℝ :=
  sInf (Set.range W.edgeWeight)

lemma minEdgeWeight_def (W : WeightedBoundaryGraph V) :
    W.minEdgeWeight = sInf (Set.range W.edgeWeight) := rfl

/-- Minimum boundary vertex measure $m_0 = \min_{x \in B} m_x$. -/
noncomputable def minBoundaryMeasure (W : WeightedBoundaryGraph V) : ℝ :=
  sInf (W.vertexMeasure '' W.boundary)

lemma minBoundaryMeasure_def (W : WeightedBoundaryGraph V) :
    W.minBoundaryMeasure = sInf (W.vertexMeasure '' W.boundary) := rfl

/-- Intrinsic boundary diameter $d_B = \max \{ d_G(x, y) \mid x, y \in B \}$. -/
noncomputable def boundaryDiam (W : WeightedBoundaryGraph V) : ℕ :=
  sSup ((fun p : V × V ↦ W.graph.dist p.1 p.2) '' (W.boundary ×ˢ W.boundary))

lemma boundaryDiam_def (W : WeightedBoundaryGraph V) :
    W.boundaryDiam =
      sSup ((fun p : V × V ↦ W.graph.dist p.1 p.2) '' (W.boundary ×ˢ W.boundary)) := rfl

/-- A boundary subset $B$ with $|B| \ge 2$ is nonempty. -/
theorem boundary_nonempty_of_two_le_ncard (W : WeightedBoundaryGraph V)
    (hB : 2 ≤ W.boundary.ncard) : W.boundary.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by omega)

/-- On a connected graph with $|B| \ge 2$, the edge set $E(G)$ is nonempty. -/
theorem edgeSet_nonempty_of_connected_of_two_le_ncard (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) : W.graph.edgeSet.Nonempty := by
  obtain ⟨x, _⟩ := W.boundary_nonempty_of_two_le_ncard hB
  obtain ⟨y, _, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < W.boundary.ncard) x
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact False.elim (hyx rfl)
  | cons hadj _ => exact ⟨s(x, _), W.graph.mem_edgeSet.mpr hadj⟩

end WeightedBoundaryGraph

end InvariantDefs

/-! ### Metric and Measure Invariants on Finite Weighted Graphs with Boundary -/

section FiniteInvariants

variable {V : Type*} [Finite V]

namespace WeightedBoundaryGraph

/-- Every edge $e \in E(G)$ has weight at least $w_0 = \mathrm{minEdgeWeight}$. -/
theorem minEdgeWeight_le (W : WeightedBoundaryGraph V) (e : W.graph.edgeSet) :
    W.minEdgeWeight ≤ W.edgeWeight e :=
  csInf_le (Set.finite_range W.edgeWeight).bddBelow ⟨e, rfl⟩

/-- For adjacent vertices $x \sim y$, $w_0 \le w_{xy}$. -/
theorem minEdgeWeight_le_weight_of_adj (W : WeightedBoundaryGraph V) {x y : V}
    (h : W.graph.Adj x y) : W.minEdgeWeight ≤ W.weight x y := by
  rw [W.weight_of_adj h]; exact W.minEdgeWeight_le _

/-- When $E(G)$ is nonempty, $w_0$ is attained at some edge $e \in E(G)$. -/
theorem exists_edgeWeight_eq_minEdgeWeight (W : WeightedBoundaryGraph V)
    (hE : W.graph.edgeSet.Nonempty) : ∃ e : W.graph.edgeSet, W.edgeWeight e = W.minEdgeWeight := by
  have : Nonempty W.graph.edgeSet := hE.to_subtype
  exact (Set.range_nonempty W.edgeWeight).csInf_mem (Set.finite_range W.edgeWeight)

/-- Strict positivity $w_0 > 0$ of the minimum edge weight when $E(G)$ is nonempty. -/
theorem minEdgeWeight_pos (W : WeightedBoundaryGraph V) (hE : W.graph.edgeSet.Nonempty) :
    0 < W.minEdgeWeight := by
  obtain ⟨e, he⟩ := W.exists_edgeWeight_eq_minEdgeWeight hE
  rw [← he]; exact W.edgeWeight_pos e

/-- Under `IsUnitWeight`, if $E(G)$ is nonempty then $w_0 = 1$. -/
theorem minEdgeWeight_of_isUnitWeight {W : WeightedBoundaryGraph V} (hW : W.IsUnitWeight)
    (hE : W.graph.edgeSet.Nonempty) : W.minEdgeWeight = 1 := by
  obtain ⟨e, he⟩ := W.exists_edgeWeight_eq_minEdgeWeight hE
  rw [← he, hW.2 e]

@[simp, grind =]
theorem minEdgeWeight_unitBoundaryGraph (G : SimpleGraph V) (B : Set V)
    (hE : G.edgeSet.Nonempty) : (unitBoundaryGraph G B).minEdgeWeight = 1 :=
  minEdgeWeight_of_isUnitWeight (isUnitWeight_unitBoundaryGraph G B) hE

/-- Every boundary vertex $x \in B$ satisfies $m_0 \le m_x$. -/
theorem minBoundaryMeasure_le (W : WeightedBoundaryGraph V) {x : V} (hx : x ∈ W.boundary) :
    W.minBoundaryMeasure ≤ W.vertexMeasure x :=
  csInf_le (W.boundary.toFinite.image W.vertexMeasure).bddBelow ⟨x, hx, rfl⟩

/-- When $B$ is nonempty, $m_0$ is attained at some boundary vertex $x \in B$. -/
theorem exists_vertexMeasure_eq_minBoundaryMeasure (W : WeightedBoundaryGraph V)
    (hB : W.boundary.Nonempty) :
    ∃ x ∈ W.boundary, W.vertexMeasure x = W.minBoundaryMeasure :=
  (hB.image W.vertexMeasure).csInf_mem (W.boundary.toFinite.image W.vertexMeasure)

/-- Strict positivity $m_0 > 0$ of the minimum boundary measure when $B$ is nonempty. -/
theorem minBoundaryMeasure_pos (W : WeightedBoundaryGraph V) (hB : W.boundary.Nonempty) :
    0 < W.minBoundaryMeasure := by
  obtain ⟨x, _, hx⟩ := W.exists_vertexMeasure_eq_minBoundaryMeasure hB
  rw [← hx]; exact W.vertexMeasure_pos x

/-- Under `IsUnitWeight`, if $B$ is nonempty then $m_0 = 1$. -/
theorem minBoundaryMeasure_of_isUnitWeight {W : WeightedBoundaryGraph V} (hW : W.IsUnitWeight)
    (hB : W.boundary.Nonempty) : W.minBoundaryMeasure = 1 := by
  obtain ⟨x, _, hx⟩ := W.exists_vertexMeasure_eq_minBoundaryMeasure hB
  rw [← hx, hW.1 x]

@[simp, grind =]
theorem minBoundaryMeasure_unitBoundaryGraph (G : SimpleGraph V) (B : Set V) (hB : B.Nonempty) :
    (unitBoundaryGraph G B).minBoundaryMeasure = 1 :=
  minBoundaryMeasure_of_isUnitWeight (isUnitWeight_unitBoundaryGraph G B) hB

/-- Every pair of boundary vertices $x, y \in B$ satisfies $d_G(x, y) \le d_B$. -/
theorem dist_le_boundaryDiam (W : WeightedBoundaryGraph V) {x y : V}
    (hx : x ∈ W.boundary) (hy : y ∈ W.boundary) : W.graph.dist x y ≤ W.boundaryDiam :=
  le_csSup (Set.toFinite _).bddAbove ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- When $B$ is nonempty, $d_B$ is attained by a pair of boundary vertices $x, y \in B$. -/
theorem exists_dist_eq_boundaryDiam (W : WeightedBoundaryGraph V) (hB : W.boundary.Nonempty) :
    ∃ x ∈ W.boundary, ∃ y ∈ W.boundary, W.graph.dist x y = W.boundaryDiam := by
  have hne :
      ((fun p : V × V ↦ W.graph.dist p.1 p.2) '' (W.boundary ×ˢ W.boundary)).Nonempty :=
    (hB.prod hB).image _
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := hne.csSup_mem (Set.toFinite _)
  exact ⟨x, hx, y, hy, hxy⟩

/-- When the boundary consists of two points $B = \{u, v\}$, the boundary diameter $d_B$ equals
$d_G(u, v)$. -/
theorem boundaryDiam_eq_dist_of_eq_pair (W : WeightedBoundaryGraph V) {u v : V}
    (hB : W.boundary = {u, v}) :
    W.boundaryDiam = W.graph.dist u v := by
  have hu : u ∈ W.boundary := hB ▸ Set.mem_insert u {v}
  have hv : v ∈ W.boundary := hB ▸ Set.mem_insert_of_mem u rfl
  refine le_antisymm ?_ (W.dist_le_boundaryDiam hu hv)
  obtain ⟨x, hx, y, hy, hxy⟩ := W.exists_dist_eq_boundaryDiam ⟨u, hu⟩
  rw [← hxy]
  rw [hB] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    [simp; exact le_rfl; rw [dist_comm]; simp]

/-- On a connected graph with $|B| \ge 2$, the boundary diameter satisfies $d_B > 0$. -/
theorem boundaryDiam_pos (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (hB : 2 ≤ W.boundary.ncard) : 0 < W.boundaryDiam := by
  obtain ⟨x, hx⟩ := W.boundary_nonempty_of_two_le_ncard hB
  obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < W.boundary.ncard) x
  exact lt_of_lt_of_le ((hconn x y).pos_dist_of_ne hyx.symm) (W.dist_le_boundaryDiam hx hy)

end WeightedBoundaryGraph

end FiniteInvariants

section FintypeInvariants

variable {V : Type*} [Fintype V]

namespace WeightedBoundaryGraph

/-- Subset-restricted vertex-measure pairing
$\langle u, v \rangle_S = \sum_{x \in S} u(x) v(x) m_x$ for $S \subseteq V$. -/
noncomputable def setInner (W : WeightedBoundaryGraph V) (S : Set V) (u v : V → ℝ) : ℝ :=
  ∑ x : V, if x ∈ S then u x * v x * W.vertexMeasure x else 0

lemma setInner_def (W : WeightedBoundaryGraph V) (S : Set V) (u v : V → ℝ) :
    W.setInner S u v = ∑ x : V, if x ∈ S then u x * v x * W.vertexMeasure x else 0 := rfl

@[simp, grind =]
theorem setInner_univ (W : WeightedBoundaryGraph V) (u v : V → ℝ) :
    W.setInner Set.univ u v = ∑ x : V, u x * v x * W.vertexMeasure x := by simp [setInner_def]

@[simp, grind =]
theorem setInner_empty (W : WeightedBoundaryGraph V) (u v : V → ℝ) :
    W.setInner ∅ u v = 0 := by simp [setInner_def]

/-- Symmetry $\langle u, v \rangle_S = \langle v, u \rangle_S$ of the subset pairing. -/
theorem setInner_comm (W : WeightedBoundaryGraph V) (S : Set V) (u v : V → ℝ) :
    W.setInner S u v = W.setInner S v u := by
  rw [setInner_def, setInner_def]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

/-- Decomposition of the full vertex sum into interior $\Omega$ and boundary $B$ pairings:
$\langle u, v \rangle_\Omega + \langle u, v \rangle_B = \sum_{x \in V} u(x) v(x) m_x$. -/
theorem setInner_interior_add_boundary (W : WeightedBoundaryGraph V) (u v : V → ℝ) :
    W.setInner W.interior u v + W.setInner W.boundary u v =
      ∑ x : V, u x * v x * W.vertexMeasure x := by
  rw [setInner_def, setInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ W.boundary <;> simp [hx]

/-- Total vertex measure $V_B = \sum_{x \in B} m_x$ of the boundary $B$. -/
noncomputable def boundaryVolume (W : WeightedBoundaryGraph V) : ℝ :=
  W.setInner W.boundary (fun _ ↦ 1) (fun _ ↦ 1)

lemma boundaryVolume_def (W : WeightedBoundaryGraph V) :
    W.boundaryVolume = W.setInner W.boundary (fun _ ↦ 1) (fun _ ↦ 1) := rfl

/-- Explicit vertex-sum formula $V_B = \sum_{x \in B} m_x$ for `boundaryVolume`. -/
theorem boundaryVolume_eq_sum (W : WeightedBoundaryGraph V) :
    W.boundaryVolume = ∑ x : V, if x ∈ W.boundary then W.vertexMeasure x else 0 := by
  rw [boundaryVolume_def, setInner_def]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

/-- Nonnegativity $V_B \ge 0$ of the boundary volume. -/
theorem boundaryVolume_nonneg (W : WeightedBoundaryGraph V) : 0 ≤ W.boundaryVolume := by
  rw [boundaryVolume_eq_sum]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact (W.vertexMeasure_pos x).le
  · exact le_rfl

/-- Strict positivity $V_B > 0$ when the boundary $B$ is nonempty. -/
theorem boundaryVolume_pos_of_nonempty (W : WeightedBoundaryGraph V) (hB : W.boundary.Nonempty) :
    0 < W.boundaryVolume := by
  obtain ⟨x₀, hx₀⟩ := hB
  rw [boundaryVolume_eq_sum]
  refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · split_ifs
    · exact (W.vertexMeasure_pos x).le
    · exact le_rfl
  · simp only [hx₀, ↓reduceIte]; exact W.vertexMeasure_pos x₀

/-- Under `IsUnitWeight`, the boundary volume $V_B$ equals the cardinality $|B|$. -/
theorem boundaryVolume_of_isUnitWeight {W : WeightedBoundaryGraph V} (hW : W.IsUnitWeight) :
    W.boundaryVolume = (W.boundary.ncard : ℝ) := by
  rw [boundaryVolume_eq_sum]
  have hsum : (∑ x : V, if x ∈ W.boundary then W.vertexMeasure x else 0) =
      ∑ x : V, if x ∈ W.boundary then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> [exact hW.1 x; rfl]
  have hflt : Finset.univ.filter (· ∈ W.boundary) = W.boundary.toFinset := by ext; simp
  rw [hsum, Finset.sum_boole, hflt, Set.ncard_eq_toFinset_card']

@[simp, grind =]
theorem boundaryVolume_unitBoundaryGraph (G : SimpleGraph V) (B : Set V) :
    (unitBoundaryGraph G B).boundaryVolume = (B.ncard : ℝ) :=
  boundaryVolume_of_isUnitWeight (isUnitWeight_unitBoundaryGraph G B)

/-- When $|B| \ge 2$ and $x \in B$, the complementary boundary measure $V_B - m_x$ is strictly
positive. -/
theorem boundaryVolume_sub_vertexMeasure_pos (W : WeightedBoundaryGraph V) {x : V}
    (hx : x ∈ W.boundary) (hB : 2 ≤ W.boundary.ncard) :
    0 < W.boundaryVolume - W.vertexMeasure x := by
  obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < W.boundary.ncard) x
  have hsum := Finset.add_sum_erase Finset.univ
    (fun z : V ↦ if z ∈ W.boundary then W.vertexMeasure z else 0) (Finset.mem_univ x)
  rw [boundaryVolume_eq_sum, ← hsum]
  simp only [hx, ↓reduceIte, add_sub_cancel_left]
  refine Finset.sum_pos' (fun z _ ↦ ?_) ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩, ?_⟩
  · split_ifs
    · exact (W.vertexMeasure_pos z).le
    · exact le_rfl
  · simp only [hy, ↓reduceIte]; exact W.vertexMeasure_pos y

/-- When $|B| \ge 2$, $V_B - m_0 > 0$. -/
theorem boundaryVolume_sub_minBoundaryMeasure_pos (W : WeightedBoundaryGraph V)
    (hB : 2 ≤ W.boundary.ncard) : 0 < W.boundaryVolume - W.minBoundaryMeasure := by
  obtain ⟨x, hx⟩ := W.boundary_nonempty_of_two_le_ncard hB
  linarith [W.minBoundaryMeasure_le hx, W.boundaryVolume_sub_vertexMeasure_pos hx hB]

end WeightedBoundaryGraph

end FintypeInvariants

/-! ### Finite-Dimensional Hilbert-Space Structure and Graph Laplacian -/

section FiniteHilbertTheory

variable {V : Type*} [Finite V]

namespace WeightedBoundaryGraph

/-- `NormedAddCommGroup` structure on $A^0(G)$ induced by `ZeroForms.equivEuclideanLinear`. -/
noncomputable instance ZeroForms.instNormedAddCommGroup {W : WeightedBoundaryGraph V} :
    NormedAddCommGroup W.ZeroForms :=
  let _ : Fintype V := Fintype.ofFinite V
  NormedAddCommGroup.induced W.ZeroForms (EuclideanSpace ℝ V)
    (ZeroForms.equivEuclideanLinear W).toLinearMap (ZeroForms.equivEuclideanLinear W).injective

/-- `InnerProductSpace ℝ` structure on $A^0(G)$ induced by `ZeroForms.equivEuclideanLinear`. -/
noncomputable instance ZeroForms.instInnerProductSpace {W : WeightedBoundaryGraph V} :
    InnerProductSpace ℝ W.ZeroForms :=
  let _ : Fintype V := Fintype.ofFinite V
  InnerProductSpace.induced (ZeroForms.equivEuclideanLinear W).toLinearMap

/-- Finite-dimensionality of $A^0(G)$ on a finite vertex set $V$. -/
instance ZeroForms.instFiniteDimensional {W : WeightedBoundaryGraph V} :
    FiniteDimensional ℝ W.ZeroForms := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Module.Finite.equiv (ZeroForms.equivEuclideanLinear W).symm

/-- Completeness of $A^0(G)$ on a finite vertex set $V$. -/
instance ZeroForms.instCompleteSpace {W : WeightedBoundaryGraph V} :
    CompleteSpace W.ZeroForms :=
  FiniteDimensional.completeSpace ℝ W.ZeroForms

/-- `NormedAddCommGroup` structure on $A^1(G)$ induced by `OneForms.toEuclideanLinear`. -/
noncomputable instance OneForms.instNormedAddCommGroup {W : WeightedBoundaryGraph V} :
    NormedAddCommGroup W.OneForms :=
  let _ : Fintype V := Fintype.ofFinite V
  NormedAddCommGroup.induced W.OneForms (EuclideanSpace ℝ (V × V))
    (OneForms.toEuclideanLinear W) (OneForms.toEuclideanLinear_injective W)

/-- `InnerProductSpace ℝ` structure on $A^1(G)$ induced by `OneForms.toEuclideanLinear`. -/
noncomputable instance OneForms.instInnerProductSpace {W : WeightedBoundaryGraph V} :
    InnerProductSpace ℝ W.OneForms :=
  let _ : Fintype V := Fintype.ofFinite V
  InnerProductSpace.induced (OneForms.toEuclideanLinear W)

/-- Finite-dimensionality of $A^1(G)$ on a finite vertex set $V$. -/
instance OneForms.instFiniteDimensional {W : WeightedBoundaryGraph V} :
    FiniteDimensional ℝ W.OneForms := by
  let _ : Fintype V := Fintype.ofFinite V
  exact FiniteDimensional.of_injective (OneForms.toEuclideanLinear W)
    (OneForms.toEuclideanLinear_injective W)

/-- Completeness of $A^1(G)$ on a finite vertex set $V$. -/
instance OneForms.instCompleteSpace {W : WeightedBoundaryGraph V} :
    CompleteSpace W.OneForms :=
  FiniteDimensional.completeSpace ℝ W.OneForms

/-- `NormedAddCommGroup` structure on $\mathbb{R}^B$ induced by
`BoundarySpace.equivEuclideanLinear`. -/
noncomputable instance BoundarySpace.instNormedAddCommGroup {W : WeightedBoundaryGraph V} :
    NormedAddCommGroup W.BoundarySpace :=
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  NormedAddCommGroup.induced W.BoundarySpace (EuclideanSpace ℝ W.boundary)
    (BoundarySpace.equivEuclideanLinear W).toLinearMap
    (BoundarySpace.equivEuclideanLinear W).injective

/-- `InnerProductSpace ℝ` structure on $\mathbb{R}^B$ induced by
`BoundarySpace.equivEuclideanLinear`. -/
noncomputable instance BoundarySpace.instInnerProductSpace {W : WeightedBoundaryGraph V} :
    InnerProductSpace ℝ W.BoundarySpace :=
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  InnerProductSpace.induced (BoundarySpace.equivEuclideanLinear W).toLinearMap

/-- Finite-dimensionality of $\mathbb{R}^B$ on a finite vertex set $V$. -/
instance BoundarySpace.instFiniteDimensional {W : WeightedBoundaryGraph V} :
    FiniteDimensional ℝ W.BoundarySpace := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  exact Module.Finite.equiv (BoundarySpace.equivEuclideanLinear W).symm

/-- Completeness of $\mathbb{R}^B$ on a finite vertex set $V$. -/
instance BoundarySpace.instCompleteSpace {W : WeightedBoundaryGraph V} :
    CompleteSpace W.BoundarySpace :=
  FiniteDimensional.completeSpace ℝ W.BoundarySpace

/-- The real vector-space dimension of $\mathbb{R}^B$ equals $|B|$. -/
theorem finrank_boundarySpace (W : WeightedBoundaryGraph V) :
    Module.finrank ℝ W.BoundarySpace = W.boundary.ncard := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  rw [(BoundarySpace.equivEuclideanLinear W).finrank_eq, finrank_euclideanSpace,
    ← _root_.Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- `finsum` formula $\langle f, g \rangle_B = \sum_{x \in B} f(x) g(x) m_x$ for the inner product
on $\mathbb{R}^B$. -/
theorem inner_boundarySpace_eq_finsum (W : WeightedBoundaryGraph V) (f g : W.BoundarySpace) :
    ⟪f, g⟫_ℝ = ∑ᶠ x : W.boundary, f x * g x * W.vertexMeasure x.1 := by
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  rw [finsum_eq_sum_of_fintype,
    inner_induced_eq f g (BoundarySpace.equivEuclideanLinear W).toLinearMap, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial]
  calc
    (√(W.vertexMeasure x.1) * g x) * (√(W.vertexMeasure x.1) * f x)
      = f x * g x * (√(W.vertexMeasure x.1) * √(W.vertexMeasure x.1)) := by ring
    _ = f x * g x * W.vertexMeasure x.1 := by
      rw [Real.mul_self_sqrt (W.vertexMeasure_pos x.1).le]

private lemma inner_zeroForms_eq_finsum (W : WeightedBoundaryGraph V) (u v : W.ZeroForms) :
    ⟪u, v⟫_ℝ = ∑ᶠ x : V, u x * v x * W.vertexMeasure x := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [finsum_eq_sum_of_fintype,
    inner_induced_eq u v (ZeroForms.equivEuclideanLinear W).toLinearMap, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial]
  calc
    (√(W.vertexMeasure x) * v x) * (√(W.vertexMeasure x) * u x)
      = u x * v x * (√(W.vertexMeasure x) * √(W.vertexMeasure x)) := by ring
    _ = u x * v x * W.vertexMeasure x := by rw [Real.mul_self_sqrt (W.vertexMeasure_pos x).le]

private lemma inner_oneForms_eq_half_finsum (W : WeightedBoundaryGraph V) (α β : W.OneForms) :
    ⟪α, β⟫_ℝ = (1 / 2 : ℝ) * ∑ᶠ p : V × V, α p.1 p.2 * β p.1 p.2 * W.weight p.1 p.2 := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [finsum_eq_sum_of_fintype, inner_induced_eq α β (OneForms.toEuclideanLinear W),
    PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial]
  calc
    (√(W.weight p.1 p.2 / 2) * β p.1 p.2) * (√(W.weight p.1 p.2 / 2) * α p.1 p.2)
      = α p.1 p.2 * β p.1 p.2 * (√(W.weight p.1 p.2 / 2) * √(W.weight p.1 p.2 / 2)) := by ring
    _ = α p.1 p.2 * β p.1 p.2 * (W.weight p.1 p.2 / 2) := by
      rw [Real.mul_self_sqrt (div_nonneg (W.weight_nonneg p.1 p.2) zero_le_two)]
    _ = (1 / 2 : ℝ) * (α p.1 p.2 * β p.1 p.2 * W.weight p.1 p.2) := by ring

/-- The codifferential $d^* : A^1(G) \toₗ[\mathbb{R}] A^0(G)$, defined as the Hilbert-space
adjoint of `W.differential`. -/
noncomputable def codifferential (W : WeightedBoundaryGraph V) :
    W.OneForms →ₗ[ℝ] W.ZeroForms :=
  LinearMap.adjoint W.differential

lemma codifferential_def (W : WeightedBoundaryGraph V) :
    W.codifferential = LinearMap.adjoint W.differential := rfl

/-- The weighted graph Laplacian $\Delta = -d^* d : A^0(G) \toₗ[\mathbb{R}] A^0(G)$. -/
noncomputable def laplacian (W : WeightedBoundaryGraph V) :
    W.ZeroForms →ₗ[ℝ] W.ZeroForms :=
  -(W.codifferential.comp W.differential)

lemma laplacian_def (W : WeightedBoundaryGraph V) :
    W.laplacian = -(W.codifferential.comp W.differential) := rfl

/-- Integration by parts on $A^0(G)$: $\langle \Delta u, v \rangle = -\langle du, dv \rangle$. -/
theorem inner_laplacian_left (W : WeightedBoundaryGraph V) (u v : W.ZeroForms) :
    ⟪W.laplacian u, v⟫_ℝ = -⟪W.differential u, W.differential v⟫_ℝ := by
  rw [laplacian_def, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left,
    codifferential_def, LinearMap.adjoint_inner_left]

/-- Symmetric integration by parts: $\langle u, \Delta v \rangle = -\langle du, dv \rangle$. -/
theorem inner_laplacian_right (W : WeightedBoundaryGraph V) (u v : W.ZeroForms) :
    ⟪u, W.laplacian v⟫_ℝ = -⟪W.differential u, W.differential v⟫_ℝ := by
  rw [real_inner_comm, W.inner_laplacian_left, neg_inj, real_inner_comm]

/-- On a connected graph, $\Delta u = 0$ if and only if $u$ is constant on $V$. -/
theorem laplacian_eq_zero_iff_const_of_connected (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (u : W.ZeroForms) :
    W.laplacian u = 0 ↔ ∃ c : ℝ, ∀ x : V, u x = c := by
  rw [← W.differential_eq_zero_iff_const_of_connected hconn u]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hinner := W.inner_laplacian_left u u
    rw [h0, inner_zero_left, eq_comm, neg_eq_zero, inner_self_eq_zero] at hinner
    exact hinner
  · rw [laplacian_def, LinearMap.neg_apply, LinearMap.comp_apply, h0, map_zero, neg_zero]

end WeightedBoundaryGraph

end FiniteHilbertTheory

section FintypeInnerEvaluations

variable {V : Type*} [Fintype V]

namespace WeightedBoundaryGraph

/-- Explicit inner product formula $\langle u, v \rangle = \sum_{x \in V} u(x) v(x) m_x$ on
$A^0(G)$. -/
@[simp, grind =]
theorem inner_zeroForms_eq (W : WeightedBoundaryGraph V) (u v : W.ZeroForms) :
    ⟪u, v⟫_ℝ = ∑ x : V, u x * v x * W.vertexMeasure x := by
  rw [inner_zeroForms_eq_finsum, finsum_eq_sum_of_fintype]

/-- Ordered-pair sum formula
$\langle \alpha, \beta \rangle = \frac{1}{2} \sum_{x, y \in V} \alpha(x, y) \beta(x, y) w_{xy}$
for the inner product on $A^1(G)$. -/
theorem inner_oneForms_eq_half_sum (W : WeightedBoundaryGraph V) (α β : W.OneForms) :
    ⟪α, β⟫_ℝ = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, α x y * β x y * W.weight x y := by
  rw [inner_oneForms_eq_half_finsum, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

end WeightedBoundaryGraph

end FintypeInnerEvaluations

end Papers.arxiv_2504_07361
