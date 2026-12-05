module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Sule, Wojciech Czaja, "Neumann
   eigenmaps for landmark embedding", arXiv:2502.06689 (v1), https://arxiv.org/abs/2502.06689.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weighted Subgraph Laplacians, Boundary Operators, and Neumann Energy

This module formalizes weighted graphs, subgraph boundaries, Dirichlet and Neumann subgraph
Laplacians, the completion-of-squares energy identity, the discrete Neumann boundary condition,
and Proposition 3.1 (equivalence between the extended-graph Laplacian eigenproblem and the
generalized Neumann eigenproblem) for *Neumann eigenmaps for landmark embedding*
(`arXiv:2502.06689v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06689.symEdgeWeight`, `Papers.arxiv_2502_06689.graphEdges`,
  `Papers.arxiv_2502_06689.vertexDegree`, `Papers.arxiv_2502_06689.degMatrix`,
  `Papers.arxiv_2502_06689.lapMatrix`: weighted graph edge weights, support edges, degrees,
  degree matrix, and combinatorial Laplacian, with bridges to `SimpleGraph`.
* `Papers.arxiv_2502_06689.subgraphWeight`, `Papers.arxiv_2502_06689.subgraphEdges`,
  `Papers.arxiv_2502_06689.subgraphDegMatrix`, `Papers.arxiv_2502_06689.subgraphVol`,
  `Papers.arxiv_2502_06689.boundaryEdges`, `Papers.arxiv_2502_06689.boundaryVertices`,
  `Papers.arxiv_2502_06689.extendedEdges`, `Papers.arxiv_2502_06689.extendedVertices`,
  `Papers.arxiv_2502_06689.restrictToSubgraph`: induced subgraph, boundary edges $\partial S$,
  active boundary vertices $\delta S$, and extended sets $V^* = S \cup \delta S$ and $S^*$.
* `Papers.arxiv_2502_06689.boundaryMatrix`, `Papers.arxiv_2502_06689.complBoundaryMatrix`,
  `Papers.arxiv_2502_06689.boundaryDegVec`, `Papers.arxiv_2502_06689.boundaryDegMatrix`,
  `Papers.arxiv_2502_06689.dirichletLapMatrix`, `Papers.arxiv_2502_06689.neumannLapMatrix`:
  boundary operator $B_S$, invertible active boundary degree matrix $T_S^\delta$, Dirichlet
  restriction $L_S^D$, and Neumann Laplacian $L_S^N = L_S^D - B_S^\top (T_S^\delta)^{-1} B_S$.
* `Papers.arxiv_2502_06689.neumannEdgeEnergy`,
  `Papers.arxiv_2502_06689.neumannEdgeEnergy_eq_quadForm_add_boundary`,
  `Papers.arxiv_2502_06689.posSemidef_neumannLapMatrix`: completion-of-squares energy identity
  and positive semidefiniteness of $L_S^N$.
* `Papers.arxiv_2502_06689.SatisfiesNeumannBoundary`,
  `Papers.arxiv_2502_06689.lapMatrix_extendedVertices_eq_iff_neumannLapMatrix`,
  `Papers.arxiv_2502_06689.neumannExtend`: discrete Neumann condition, harmonic extension, and
  equivalence between the $V^*$ eigenproblem and $\lambda T_S u = L_S^N u$.

## Source correspondence

* Section 2 (`main.tex` lines 70–90): `symEdgeWeight`, `graphEdges`, `vertexDegree`, `degMatrix`,
  `lapMatrix`, `subgraphWeight`, `subgraphEdges`, `subgraphDegMatrix`, `subgraphVol`,
  `boundaryEdges`, `boundaryVertices`, `extendedEdges`, `extendedVertices`.
* Section 3 & Appendix B (`main.tex` lines 211–229, 353–365): `boundaryMatrix`,
  `boundaryDegMatrix`, `dirichletLapMatrix`, `neumannLapMatrix`, `SatisfiesNeumannBoundary`,
  `lapMatrix_extendedVertices_eq_iff_neumannLapMatrix`, `neumannExtend`.

## Formalization Notes

* In Definition 3.1 (`main.tex` lines 211–213), $B_S = W_G[V_G \setminus V_S, V_S]$ has rows indexed
  by $V_G \setminus V_S$ while $T_S^\delta = \mathrm{diag}(B_S \mathbf{1}_{|V_S|})$ is typed in
  $\mathbb{R}^{|\delta S| \times |\delta S|}$ and inverted. Both `complBoundaryMatrix` and
  `boundaryMatrix` (restricted to $\delta S$, where $T_S^\delta$ is invertible) are formalized.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2502_06689

/-! ### Section 2: Weighted Graph Edges, Degrees, and Combinatorial Laplacian -/

section SymEdge

variable {V : Type*}

/-- Symmetrized unordered edge weight $\frac{1}{2}(W(x, y) + W(y, x))$ on `Sym2 V`. -/
@[expose] noncomputable def symEdgeWeight (W : Matrix V V ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ (W x y + W y x) / 2, fun x y ↦ by ring⟩

/-- Definitional unfolding of `symEdgeWeight`. -/
theorem symEdgeWeight_def (W : Matrix V V ℝ) :
    symEdgeWeight W = Sym2.lift ⟨fun x y ↦ (W x y + W y x) / 2, fun x y ↦ by ring⟩ :=
  rfl

/-- Evaluation of `symEdgeWeight` on an unordered pair `s(x, y)`. -/
@[simp, grind =]
theorem symEdgeWeight_mk (W : Matrix V V ℝ) (x y : V) :
    symEdgeWeight W s(x, y) = (W x y + W y x) / 2 :=
  rfl

/-- For symmetric $W$, `symEdgeWeight W s(x, y)` equals $W(x, y)$. -/
theorem IsSymm.symEdgeWeight_mk {W : Matrix V V ℝ} (hW : W.IsSymm) (x y : V) :
    symEdgeWeight W s(x, y) = W x y := by
  have hxy : W x y = W y x := hW.apply y x
  simp [← hxy]

/-- Nonnegativity of `symEdgeWeight` when all entries of $W$ are nonnegative. -/
theorem symEdgeWeight_nonneg {W : Matrix V V ℝ} (hW : ∀ x y, 0 ≤ W x y) (e : Sym2 V) :
    0 ≤ symEdgeWeight W e := by
  induction e using Sym2.ind with
  | _ x y => linarith [hW x y, hW y x, symEdgeWeight_mk W x y]

/-- Squared difference $(g(x) - g(y))^2$ lifted to `Sym2 α`. -/
@[expose] def edgeDiffSq {α : Type*} (g : α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun x y ↦ (g x - g y) ^ 2, fun x y ↦ by ring⟩

/-- Definitional unfolding of `edgeDiffSq`. -/
theorem edgeDiffSq_def {α : Type*} (g : α → ℝ) :
    edgeDiffSq g = Sym2.lift ⟨fun x y ↦ (g x - g y) ^ 2, fun x y ↦ by ring⟩ :=
  rfl

/-- Evaluation of `edgeDiffSq` on `s(x, y)`. -/
@[simp, grind =]
theorem edgeDiffSq_mk {α : Type*} (g : α → ℝ) (x y : α) :
    edgeDiffSq g s(x, y) = (g x - g y) ^ 2 :=
  rfl

/-- `edgeDiffSq` vanishes on diagonal pairs `s(x, x)`. -/
@[grind =]
theorem edgeDiffSq_self {α : Type*} (g : α → ℝ) (x : α) :
    edgeDiffSq g s(x, x) = 0 := by
  simp

/-- `edgeDiffSq` is nonnegative. -/
theorem edgeDiffSq_nonneg {α : Type*} (g : α → ℝ) (e : Sym2 α) :
    0 ≤ edgeDiffSq g e := by
  induction e using Sym2.ind with
  | _ x y => exact sq_nonneg (g x - g y)

end SymEdge

section GraphDegreeAndLaplacian

variable {V : Type*} [Fintype V]

/-- Weighted degree $d(x) = (W \mathbf{1})(x) = \sum_{y \in V} W(x, y)$ of a vertex $x \in V$. -/
@[expose] def vertexDegree (W : Matrix V V ℝ) (x : V) : ℝ :=
  (W *ᵥ 1) x

/-- Vector-form unfolding of `vertexDegree`. -/
theorem vertexDegree_def (W : Matrix V V ℝ) : vertexDegree W = W *ᵥ 1 := rfl

/-- Pointwise unfolding of `vertexDegree`. -/
theorem vertexDegree_apply_def (W : Matrix V V ℝ) (x : V) : vertexDegree W x = (W *ᵥ 1) x := rfl

/-- Expansion of `vertexDegree W x` as $\sum_{y \in V} W(x, y)$. -/
theorem vertexDegree_eq_sum (W : Matrix V V ℝ) (x : V) :
    vertexDegree W x = ∑ y : V, W x y := by
  simp [vertexDegree, Matrix.mulVec, dotProduct]

/-- Nonnegativity of `vertexDegree` for a nonnegative weight matrix. -/
theorem vertexDegree_nonneg {W : Matrix V V ℝ} (hW : ∀ x y, 0 ≤ W x y) (x : V) :
    0 ≤ vertexDegree W x := by
  rw [vertexDegree_eq_sum]
  exact Finset.sum_nonneg fun y _ ↦ hW x y

/-- Bridge from `vertexDegree` on `G.adjMatrix ℝ` to `G.degree`. -/
@[simp, grind =]
theorem vertexDegree_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    vertexDegree (G.adjMatrix ℝ) x = G.degree x := by
  rw [vertexDegree_eq_sum, SimpleGraph.degree_eq_sum_if_adj]
  rfl

/-- Volume $\mathrm{vol}(S) = \sum_{x \in S} d(x)$ of $S \subseteq V$. -/
@[expose] def subgraphVol (W : Matrix V V ℝ) (S : Finset V) : ℝ :=
  ∑ x : S, vertexDegree W x.1

/-- Definitional unfolding of `subgraphVol`. -/
theorem subgraphVol_def (W : Matrix V V ℝ) (S : Finset V) :
    subgraphVol W S = ∑ x : S, vertexDegree W x.1 :=
  rfl

/-- Expression of `subgraphVol W S` as a `Finset` sum over $x \in S$. -/
theorem subgraphVol_eq_sum_finset (W : Matrix V V ℝ) (S : Finset V) :
    subgraphVol W S = ∑ x ∈ S, vertexDegree W x := by
  rw [subgraphVol, Finset.univ_eq_attach, Finset.sum_attach]

/-- Nonnegativity of `subgraphVol` when $W$ has nonnegative entries. -/
theorem subgraphVol_nonneg {W : Matrix V V ℝ} (hW : ∀ x y, 0 ≤ W x y) (S : Finset V) :
    0 ≤ subgraphVol W S :=
  Finset.sum_nonneg fun x _ ↦ vertexDegree_nonneg hW x.1

/-- Strict positivity of `subgraphVol W S` when $S$ is nonempty and degrees on $S$ are positive. -/
theorem subgraphVol_pos {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : S.Nonempty) :
    0 < subgraphVol W S := by
  rw [subgraphVol_eq_sum_finset]
  exact Finset.sum_pos hd hS

/-- Support edge set $E_G = \{\{x, y\} \mid \mathrm{symEdgeWeight}\; W\; \{x, y\} > 0\}$. -/
@[expose] noncomputable def graphEdges (W : Matrix V V ℝ) : Finset (Sym2 V) :=
  Finset.univ.filter fun e ↦ 0 < symEdgeWeight W e

/-- Definitional unfolding of `graphEdges`. -/
theorem graphEdges_def (W : Matrix V V ℝ) :
    graphEdges W = Finset.univ.filter fun e ↦ 0 < symEdgeWeight W e :=
  rfl

/-- Membership in `graphEdges W` is positivity of `symEdgeWeight W`. -/
@[simp, grind =]
theorem mem_graphEdges_iff (W : Matrix V V ℝ) (e : Sym2 V) :
    e ∈ graphEdges W ↔ 0 < symEdgeWeight W e := by
  simp [graphEdges]

/-- Under symmetry of $W$, `s(x, y) ∈ graphEdges W ↔ 0 < W x y`. -/
@[grind =]
theorem IsSymm.mem_graphEdges_mk_iff {W : Matrix V V ℝ} (hW : W.IsSymm) (x y : V) :
    s(x, y) ∈ graphEdges W ↔ 0 < W x y := by
  rw [mem_graphEdges_iff, IsSymm.symEdgeWeight_mk hW]

/-- Under symmetry of $W$, `graphEdges W` agrees with
$\{e \mid \exists x\, y,\; e = s(x, y) \wedge 0 < W(x, y)\}$. -/
theorem IsSymm.coe_graphEdges_eq {W : Matrix V V ℝ} (hW : W.IsSymm) :
    (graphEdges W : Set (Sym2 V)) = {e | ∃ x y, e = s(x, y) ∧ 0 < W x y} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_coe, IsSymm.mem_graphEdges_mk_iff hW, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨x, y, rfl, h⟩, ?_⟩
    rintro ⟨a, b, hab, hpos⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpos
    · rwa [hW.apply y x]

/-- Under symmetry of $W$, `graphEdges W` equals the `toFinset` of
$\{e \mid \exists x\, y,\; e = s(x, y) \wedge 0 < W(x, y)\}$. -/
theorem IsSymm.graphEdges_eq_toFinset {W : Matrix V V ℝ} (hW : W.IsSymm)
    [Fintype {e : Sym2 V | ∃ x y, e = s(x, y) ∧ 0 < W x y}] :
    graphEdges W = {e : Sym2 V | ∃ x y, e = s(x, y) ∧ 0 < W x y}.toFinset := by
  rw [← Finset.coe_inj, IsSymm.coe_graphEdges_eq hW, Set.coe_toFinset]

variable [DecidableEq V]

/-- Ambient degree matrix $D_G = \mathrm{diag}(W \mathbf{1})$ of a weighted graph. -/
@[expose] def degMatrix (W : Matrix V V ℝ) : Matrix V V ℝ := Matrix.diagonal (vertexDegree W)

/-- Definitional unfolding of `degMatrix`. -/
theorem degMatrix_def (W : Matrix V V ℝ) : degMatrix W = Matrix.diagonal (vertexDegree W) := rfl

/-- Diagonal entry of `degMatrix W`. -/
@[simp, grind =]
theorem degMatrix_apply_self (W : Matrix V V ℝ) (x : V) : degMatrix W x x = vertexDegree W x := by
  simp [degMatrix]

/-- Off-diagonal entry of `degMatrix W`. -/
@[simp, grind =]
theorem degMatrix_apply_of_ne (W : Matrix V V ℝ) {x y : V} (h : x ≠ y) : degMatrix W x y = 0 := by
  simp [degMatrix, h]

/-- Action of `degMatrix W` on a vector. -/
@[simp, grind =]
theorem degMatrix_mulVec_apply (W : Matrix V V ℝ) (v : V → ℝ) (x : V) :
    (degMatrix W *ᵥ v) x = vertexDegree W x * v x := by
  simp [degMatrix, mulVec_diagonal]

/-- `degMatrix W` is symmetric. -/
theorem isSymm_degMatrix (W : Matrix V V ℝ) : (degMatrix W).IsSymm := Matrix.isSymm_diagonal _

/-- `degMatrix W` is Hermitian. -/
theorem isHermitian_degMatrix (W : Matrix V V ℝ) : (degMatrix W).IsHermitian := isSymm_degMatrix W

/-- Bridge from weighted `degMatrix` on `G.adjMatrix ℝ` to `SimpleGraph.degMatrix`. -/
@[simp, grind =]
theorem degMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    degMatrix (G.adjMatrix ℝ) = G.degMatrix ℝ := by
  ext x y
  by_cases h : x = y
  · subst h; simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix, h]

/-- Combinatorial weighted graph Laplacian $L_G = D_G - W$. -/
@[expose] def lapMatrix (W : Matrix V V ℝ) : Matrix V V ℝ := degMatrix W - W

/-- Definitional unfolding of `lapMatrix`. -/
theorem lapMatrix_def (W : Matrix V V ℝ) : lapMatrix W = degMatrix W - W := rfl

/-- Diagonal entry of `lapMatrix W`. -/
@[simp, grind =]
theorem lapMatrix_apply_self (W : Matrix V V ℝ) (x : V) :
    lapMatrix W x x = vertexDegree W x - W x x := by simp [lapMatrix]

/-- Off-diagonal entry of `lapMatrix W`. -/
@[simp, grind =]
theorem lapMatrix_apply_of_ne (W : Matrix V V ℝ) {x y : V} (h : x ≠ y) :
    lapMatrix W x y = -W x y := by simp [lapMatrix, h]

/-- Symmetry of `lapMatrix W` when $W$ is symmetric. -/
theorem isSymm_lapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm) : (lapMatrix W).IsSymm :=
  (isSymm_degMatrix W).sub hW

/-- Hermitian property of `lapMatrix W` when $W$ is symmetric. -/
theorem isHermitian_lapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm) : (lapMatrix W).IsHermitian :=
  isSymm_lapMatrix hW

/-- Pointwise action of `lapMatrix W` on a vector $v : V \to \mathbb{R}$. -/
theorem lapMatrix_mulVec_apply (W : Matrix V V ℝ) (v : V → ℝ) (x : V) :
    (lapMatrix W *ᵥ v) x = vertexDegree W x * v x - ∑ y : V, W x y * v y := by
  rw [lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, degMatrix_mulVec_apply]; rfl

/-- The all-ones vector lies in the kernel of `lapMatrix W`. -/
@[simp, grind =]
theorem lapMatrix_mulVec_one (W : Matrix V V ℝ) : lapMatrix W *ᵥ 1 = 0 := by
  ext x; simp [lapMatrix_mulVec_apply, vertexDegree_eq_sum]

/-- Bridge from weighted `lapMatrix` on `G.adjMatrix ℝ` to `SimpleGraph.lapMatrix`. -/
@[simp, grind =]
theorem lapMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapMatrix (G.adjMatrix ℝ) = G.lapMatrix ℝ := by
  rw [lapMatrix, degMatrix_adjMatrix, SimpleGraph.lapMatrix]

end GraphDegreeAndLaplacian

/-! ### Section 2: Induced Subgraphs, Boundary Sets, and Extended Subgraph -/

section SubgraphAndBoundary

variable {V : Type*}

/-- Weight submatrix $W_S = W[S, S]$ of the subgraph induced by $S \subseteq V$. -/
@[expose] def subgraphWeight (W : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  W.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `subgraphWeight`. -/
theorem subgraphWeight_def (W : Matrix V V ℝ) (S : Finset V) :
    subgraphWeight W S = W.submatrix Subtype.val Subtype.val := rfl

/-- Entry of `subgraphWeight W S`. -/
@[simp, grind =]
theorem subgraphWeight_apply (W : Matrix V V ℝ) (S : Finset V) (x y : S) :
    subgraphWeight W S x y = W x.1 y.1 := rfl

/-- Symmetry of `subgraphWeight W S` when $W$ is symmetric. -/
theorem isSymm_subgraphWeight {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    (subgraphWeight W S).IsSymm := hW.submatrix _

/-- Nonnegativity of `subgraphWeight W S` when $W$ has nonnegative entries. -/
theorem subgraphWeight_nonneg {W : Matrix V V ℝ} (hW : ∀ a b, 0 ≤ W a b) (S : Finset V)
    (x y : S) : 0 ≤ subgraphWeight W S x y := hW x.1 y.1

section DecidableSubgraph

variable [DecidableEq V]

/-- Subgraph edge set $E_S = \{\{x, y\} \mid x \in S,\; y \in S,\; \mathrm{symEdgeWeight}\; W\;
\{x, y\} > 0\}$. -/
@[expose] noncomputable def subgraphEdges (W : Matrix V V ℝ) (S : Finset V) : Finset (Sym2 V) :=
  ((S ×ˢ S).image fun p ↦ s(p.1, p.2)).filter fun e ↦ 0 < symEdgeWeight W e

/-- Definitional unfolding of `subgraphEdges`. -/
theorem subgraphEdges_def (W : Matrix V V ℝ) (S : Finset V) :
    subgraphEdges W S =
      ((S ×ˢ S).image fun p ↦ s(p.1, p.2)).filter fun e ↦ 0 < symEdgeWeight W e := rfl

/-- Membership of `s(x, y)` in `subgraphEdges W S`. -/
@[simp, grind =]
theorem mem_subgraphEdges_mk_iff (W : Matrix V V ℝ) (S : Finset V) (x y : V) :
    s(x, y) ∈ subgraphEdges W S ↔ x ∈ S ∧ y ∈ S ∧ 0 < symEdgeWeight W s(x, y) := by
  simp only [subgraphEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists,
    Sym2.eq_iff]
  refine ⟨?_, fun ⟨hx, hy, hpos⟩ ↦ ⟨⟨x, y, ⟨hx, hy⟩, Or.inl ⟨rfl, rfl⟩⟩, hpos⟩⟩
  rintro ⟨⟨a, b, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hpos⟩
  · exact ⟨ha, hb, hpos⟩
  · exact ⟨hb, ha, hpos⟩

/-- General membership characterization for `subgraphEdges W S`. -/
theorem mem_subgraphEdges_iff (W : Matrix V V ℝ) (S : Finset V) (e : Sym2 V) :
    e ∈ subgraphEdges W S ↔ ∃ x ∈ S, ∃ y ∈ S, e = s(x, y) ∧ 0 < symEdgeWeight W s(x, y) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_subgraphEdges_mk_iff]
    refine ⟨fun ⟨hx, hy, hpos⟩ ↦ ⟨x, hx, y, hy, rfl, hpos⟩, ?_⟩
    rintro ⟨a, ha, b, hb, heq, hpos⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hpos⟩
    · rw [Sym2.eq_swap]; exact ⟨hb, ha, hpos⟩

end DecidableSubgraph

variable [Fintype V] [DecidableEq V]

/-- Ambient degree submatrix $T_S = D_G[S, S]$ on $S$. -/
@[expose] def subgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  (degMatrix W).submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `subgraphDegMatrix`. -/
theorem subgraphDegMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    subgraphDegMatrix W S = (degMatrix W).submatrix Subtype.val Subtype.val := rfl

/-- `subgraphDegMatrix W S` is the diagonal matrix of ambient degrees $x \mapsto d(x)$ on $S$. -/
theorem subgraphDegMatrix_eq_diagonal (W : Matrix V V ℝ) (S : Finset V) :
    subgraphDegMatrix W S = Matrix.diagonal fun x : S ↦ vertexDegree W x.1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [subgraphDegMatrix]
  · have hval : x.1 ≠ y.1 := fun hv ↦ h (Subtype.ext hv)
    simp [subgraphDegMatrix, h, hval]

/-- Diagonal entry of `subgraphDegMatrix W S`. -/
@[simp, grind =]
theorem subgraphDegMatrix_apply_self (W : Matrix V V ℝ) (S : Finset V) (x : S) :
    subgraphDegMatrix W S x x = vertexDegree W x.1 := by simp [subgraphDegMatrix_eq_diagonal]

/-- Off-diagonal entry of `subgraphDegMatrix W S`. -/
@[simp, grind =]
theorem subgraphDegMatrix_apply_of_ne (W : Matrix V V ℝ) (S : Finset V) {x y : S} (h : x ≠ y) :
    subgraphDegMatrix W S x y = 0 := by simp [subgraphDegMatrix_eq_diagonal, h]

/-- Action of `subgraphDegMatrix W S` on a vector $u : S \to \mathbb{R}$. -/
@[simp, grind =]
theorem subgraphDegMatrix_mulVec_apply (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ) (x : S) :
    (subgraphDegMatrix W S *ᵥ u) x = vertexDegree W x.1 * u x := by
  rw [subgraphDegMatrix_eq_diagonal, Matrix.mulVec_diagonal]

/-- `subgraphDegMatrix W S` is symmetric. -/
theorem isSymm_subgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    (subgraphDegMatrix W S).IsSymm := by
  rw [subgraphDegMatrix_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- `subgraphDegMatrix W S` is Hermitian. -/
theorem isHermitian_subgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    (subgraphDegMatrix W S).IsHermitian := isSymm_subgraphDegMatrix W S

/-- Transpose of `subgraphDegMatrix W S`. -/
@[simp, grind =]
theorem transpose_subgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    (subgraphDegMatrix W S)ᵀ = subgraphDegMatrix W S := isSymm_subgraphDegMatrix W S

/-- Edge boundary $\partial S = \{\{x, y\} \mid x \in S,\; y \notin S,\;
\mathrm{symEdgeWeight}\; W\; \{x, y\} > 0\}$. -/
@[expose] noncomputable def boundaryEdges (W : Matrix V V ℝ) (S : Finset V) : Finset (Sym2 V) :=
  ((S ×ˢ (Finset.univ \ S)).image fun p ↦ s(p.1, p.2)).filter fun e ↦ 0 < symEdgeWeight W e

/-- Definitional unfolding of `boundaryEdges`. -/
theorem boundaryEdges_def (W : Matrix V V ℝ) (S : Finset V) :
    boundaryEdges W S =
      ((S ×ˢ (Finset.univ \ S)).image fun p ↦ s(p.1, p.2)).filter
        fun e ↦ 0 < symEdgeWeight W e := rfl

/-- Membership of `s(x, y)` in `boundaryEdges W S`. -/
@[simp, grind =]
theorem mem_boundaryEdges_mk_iff (W : Matrix V V ℝ) (S : Finset V) (x y : V) :
    s(x, y) ∈ boundaryEdges W S ↔
      ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) ∧ 0 < symEdgeWeight W s(x, y) := by
  simp only [boundaryEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_sdiff, Finset.mem_univ, true_and, Prod.exists, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, b, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hpos⟩
    · exact ⟨Or.inl ⟨ha, hb⟩, hpos⟩
    · exact ⟨Or.inr ⟨ha, hb⟩, hpos⟩
  · rintro ⟨⟨hx, hy⟩ | ⟨hy, hx⟩, hpos⟩
    · exact ⟨⟨x, y, ⟨hx, hy⟩, Or.inl ⟨rfl, rfl⟩⟩, hpos⟩
    · exact ⟨⟨y, x, ⟨hy, hx⟩, Or.inr ⟨rfl, rfl⟩⟩, hpos⟩

/-- General membership characterization for `boundaryEdges W S`. -/
theorem mem_boundaryEdges_iff (W : Matrix V V ℝ) (S : Finset V) (e : Sym2 V) :
    e ∈ boundaryEdges W S ↔
      ∃ x ∈ S, ∃ y ∉ S, e = s(x, y) ∧ 0 < symEdgeWeight W s(x, y) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_boundaryEdges_mk_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hx, hy⟩ | ⟨hy, hx⟩, hpos⟩
      · exact ⟨x, hx, y, hy, rfl, hpos⟩
      · refine ⟨y, hy, x, hx, Sym2.eq_swap, ?_⟩; rwa [Sym2.eq_swap]
    · rintro ⟨a, ha, b, hb, heq, hpos⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨ha, hb⟩, hpos⟩
      · refine ⟨Or.inr ⟨ha, hb⟩, ?_⟩; rwa [Sym2.eq_swap]

/-- Vertex boundary $\delta S = \{y \in V \setminus S \mid \exists e \in \partial S,\; y \in e\}$.
-/
@[expose] noncomputable def boundaryVertices (W : Matrix V V ℝ) (S : Finset V) : Finset V :=
  (Finset.univ \ S).filter fun y ↦ ∃ e ∈ boundaryEdges W S, y ∈ e

/-- Definitional unfolding of `boundaryVertices`. -/
theorem boundaryVertices_def (W : Matrix V V ℝ) (S : Finset V) :
    boundaryVertices W S = (Finset.univ \ S).filter fun y ↦ ∃ e ∈ boundaryEdges W S, y ∈ e := rfl

/-- Characterization of `boundaryVertices W S` via `symEdgeWeight`. -/
@[simp, grind =]
theorem mem_boundaryVertices_iff (W : Matrix V V ℝ) (S : Finset V) (y : V) :
    y ∈ boundaryVertices W S ↔ y ∉ S ∧ ∃ x ∈ S, 0 < symEdgeWeight W s(x, y) := by
  simp only [boundaryVertices, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨hy, e, he, hye⟩
    obtain ⟨x, hx, z, hz, rfl, hpos⟩ := (mem_boundaryEdges_iff W S e).mp he
    rcases Sym2.mem_iff.mp hye with rfl | rfl
    · exact (hy hx).elim
    · exact ⟨hy, x, hx, hpos⟩
  · rintro ⟨hy, x, hx, hpos⟩
    exact ⟨hy, s(x, y), (mem_boundaryEdges_mk_iff W S x y).mpr ⟨Or.inl ⟨hx, hy⟩, hpos⟩,
      Sym2.mem_mk_right x y⟩

/-- Under symmetry of $W$, $y \in \delta S$ iff $y \notin S$ and $0 < W(x, y)$ for $x \in S$. -/
theorem IsSymm.mem_boundaryVertices_iff {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V)
    (y : V) : y ∈ boundaryVertices W S ↔ y ∉ S ∧ ∃ x ∈ S, 0 < W x y := by
  simp only [Papers.arxiv_2502_06689.mem_boundaryVertices_iff, IsSymm.symEdgeWeight_mk hW]

/-- `S` and `boundaryVertices W S` are disjoint. -/
theorem disjoint_boundaryVertices (W : Matrix V V ℝ) (S : Finset V) :
    Disjoint S (boundaryVertices W S) :=
  Finset.disjoint_left.mpr fun _ hx hy ↦ ((mem_boundaryVertices_iff W S _).mp hy).1 hx

/-- Extended edge set $S^* = \partial S \cup E_S$. -/
@[expose] noncomputable def extendedEdges (W : Matrix V V ℝ) (S : Finset V) : Finset (Sym2 V) :=
  boundaryEdges W S ∪ subgraphEdges W S

/-- Definitional unfolding of `extendedEdges`. -/
theorem extendedEdges_def (W : Matrix V V ℝ) (S : Finset V) :
    extendedEdges W S = boundaryEdges W S ∪ subgraphEdges W S := rfl

/-- Membership in `extendedEdges W S`. -/
@[simp, grind =]
theorem mem_extendedEdges_iff (W : Matrix V V ℝ) (S : Finset V) (e : Sym2 V) :
    e ∈ extendedEdges W S ↔ e ∈ boundaryEdges W S ∨ e ∈ subgraphEdges W S := Finset.mem_union

/-- `boundaryEdges W S` and `subgraphEdges W S` are disjoint. -/
theorem disjoint_boundaryEdges_subgraphEdges (W : Matrix V V ℝ) (S : Finset V) :
    Disjoint (boundaryEdges W S) (subgraphEdges W S) := by
  refine Finset.disjoint_left.mpr fun e hb hs ↦ ?_
  obtain ⟨x, _, y, hy, rfl, _⟩ := (mem_boundaryEdges_iff W S e).mp hb
  exact hy ((mem_subgraphEdges_mk_iff W S x y).mp hs).2.1

/-- Extended vertex set $V^* = S \cup \delta S$. -/
@[expose] noncomputable def extendedVertices (W : Matrix V V ℝ) (S : Finset V) : Finset V :=
  S ∪ boundaryVertices W S

/-- Definitional unfolding of `extendedVertices`. -/
theorem extendedVertices_def (W : Matrix V V ℝ) (S : Finset V) :
    extendedVertices W S = S ∪ boundaryVertices W S := rfl

/-- Membership in `extendedVertices W S`. -/
@[simp, grind =]
theorem mem_extendedVertices_iff (W : Matrix V V ℝ) (S : Finset V) (x : V) :
    x ∈ extendedVertices W S ↔ x ∈ S ∨ x ∈ boundaryVertices W S := Finset.mem_union

/-- Every vertex of $S$ lies in `extendedVertices W S`. -/
theorem mem_extendedVertices_of_mem {W : Matrix V V ℝ} {S : Finset V} {x : V} (hx : x ∈ S) :
    x ∈ extendedVertices W S := Finset.mem_union_left _ hx

/-- Every boundary vertex in $\delta S$ lies in `extendedVertices W S`. -/
theorem mem_extendedVertices_of_mem_boundary {W : Matrix V V ℝ} {S : Finset V} {x : V}
    (hx : x ∈ boundaryVertices W S) : x ∈ extendedVertices W S := Finset.mem_union_right _ hx

/-- Restriction $v|_S$ of a function on $V^* = S \cup \delta S$ to $S$. -/
@[expose] def restrictToSubgraph (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) : S → ℝ :=
  fun x ↦ v ⟨x.1, mem_extendedVertices_of_mem x.2⟩

/-- Definitional unfolding of `restrictToSubgraph`. -/
theorem restrictToSubgraph_def (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) :
    restrictToSubgraph W S v = fun x ↦ v ⟨x.1, mem_extendedVertices_of_mem x.2⟩ := rfl

/-- Evaluation of `restrictToSubgraph W S v` at $x \in S$. -/
@[simp, grind =]
theorem restrictToSubgraph_apply (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) (x : S) :
    restrictToSubgraph W S v x = v ⟨x.1, mem_extendedVertices_of_mem x.2⟩ := rfl

/-- `restrictToSubgraph` respects scalar multiplication. -/
@[simp, grind =]
theorem restrictToSubgraph_smul (W : Matrix V V ℝ) (S : Finset V) (c : ℝ)
    (v : extendedVertices W S → ℝ) :
    restrictToSubgraph W S (c • v) = c • restrictToSubgraph W S v := rfl

/-- `restrictToSubgraph` respects vector addition. -/
@[simp, grind =]
theorem restrictToSubgraph_add (W : Matrix V V ℝ) (S : Finset V)
    (v w : extendedVertices W S → ℝ) :
    restrictToSubgraph W S (v + w) = restrictToSubgraph W S v + restrictToSubgraph W S w := rfl

/-- If $x \in S$ and $y \notin V^*$, then $W(x, y) = 0$ for symmetric nonnegative $W$. -/
theorem weight_eq_zero_of_mem_of_not_mem_extendedVertices {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) {x y : V}
    (hx : x ∈ S) (hy : y ∉ extendedVertices W S) : W x y = 0 := by
  have hyS : y ∉ S := fun h ↦ hy (mem_extendedVertices_of_mem h)
  have hyB : y ∉ boundaryVertices W S := fun h ↦ hy (mem_extendedVertices_of_mem_boundary h)
  by_contra hne
  have hpos : 0 < W x y := lt_of_le_of_ne (hW_nonneg x y) (Ne.symm hne)
  exact hyB ((IsSymm.mem_boundaryVertices_iff hW_symm S y).mpr ⟨hyS, x, hx, hpos⟩)

/-- For every interior vertex $x \in S$, its degree in the subgraph induced by
$V^* = S \cup \delta S$ coincides with its ambient degree $d(x)$ in $G$. -/
theorem vertexDegree_subgraphWeight_extendedVertices {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (x : S) :
    vertexDegree (subgraphWeight W (extendedVertices W S))
      ⟨x.1, mem_extendedVertices_of_mem x.2⟩ = vertexDegree W x.1 := by
  rw [vertexDegree_eq_sum, vertexDegree_eq_sum]
  simp only [subgraphWeight_apply]
  rw [Finset.univ_eq_attach, Finset.sum_attach (extendedVertices W S) (fun y ↦ W x.1 y)]
  exact Finset.sum_subset (Finset.subset_univ _ : extendedVertices W S ⊆ Finset.univ)
    fun y _ hy ↦ weight_eq_zero_of_mem_of_not_mem_extendedVertices hW_symm hW_nonneg x.2 hy

end SubgraphAndBoundary

/-! ### Section 3: Boundary Operators, Neumann Laplacian, and Energy Identity -/

section BoundaryAndNeumannOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Active boundary matrix $B_S = W[\delta S, S]$ with rows $\delta S$ and columns $S$. -/
@[expose] noncomputable def boundaryMatrix (W : Matrix V V ℝ) (S : Finset V) :
    Matrix (boundaryVertices W S) S ℝ :=
  W.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `boundaryMatrix`. -/
theorem boundaryMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    boundaryMatrix W S = W.submatrix Subtype.val Subtype.val := rfl

/-- Entry of `boundaryMatrix W S`. -/
@[simp, grind =]
theorem boundaryMatrix_apply (W : Matrix V V ℝ) (S : Finset V)
    (y : boundaryVertices W S) (x : S) :
    boundaryMatrix W S y x = W y.1 x.1 := rfl

/-- Full complement boundary matrix $W[V \setminus S, S]$, whose rows outside $\delta S$ vanish. -/
@[expose] def complBoundaryMatrix (W : Matrix V V ℝ) (S : Finset V) :
    Matrix (Finset.univ \ S : Finset V) S ℝ :=
  W.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `complBoundaryMatrix`. -/
theorem complBoundaryMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    complBoundaryMatrix W S = W.submatrix Subtype.val Subtype.val := rfl

/-- Entry of `complBoundaryMatrix W S`. -/
@[simp, grind =]
theorem complBoundaryMatrix_apply (W : Matrix V V ℝ) (S : Finset V)
    (y : (Finset.univ \ S : Finset V)) (x : S) :
    complBoundaryMatrix W S y x = W y.1 x.1 := rfl

/-- Rows of `complBoundaryMatrix W S` outside `boundaryVertices W S` are zero. -/
theorem complBoundaryMatrix_apply_eq_zero_of_not_mem {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (y : (Finset.univ \ S : Finset V)) (hy : y.1 ∉ boundaryVertices W S) (x : S) :
    complBoundaryMatrix W S y x = 0 := by
  have hyS : y.1 ∉ S := (Finset.mem_sdiff.mp y.2).2
  have hyE : y.1 ∉ extendedVertices W S := by simp [mem_extendedVertices_iff, hyS, hy]
  have hxy := weight_eq_zero_of_mem_of_not_mem_extendedVertices hW_symm hW_nonneg x.2 hyE
  have hsym : W x.1 y.1 = W y.1 x.1 := hW_symm.apply y.1 x.1
  simp [complBoundaryMatrix_apply, ← hsym, hxy]

/-- Active boundary degree vector $\partial d = B_S \mathbf{1}$. -/
@[expose] noncomputable def boundaryDegVec (W : Matrix V V ℝ) (S : Finset V) :
    boundaryVertices W S → ℝ :=
  boundaryMatrix W S *ᵥ 1

/-- Definitional unfolding of `boundaryDegVec`. -/
theorem boundaryDegVec_def (W : Matrix V V ℝ) (S : Finset V) :
    boundaryDegVec W S = boundaryMatrix W S *ᵥ 1 := rfl

/-- Expansion of `boundaryDegVec W S y` as $\sum_{x \in S} W(y, x)$. -/
theorem boundaryDegVec_apply (W : Matrix V V ℝ) (S : Finset V) (y : boundaryVertices W S) :
    boundaryDegVec W S y = ∑ x : S, W y.1 x.1 := by
  simp [boundaryDegVec, Matrix.mulVec, dotProduct]

/-- Active boundary degree matrix $T_S^\delta = \mathrm{diag}(B_S \mathbf{1})$ on $\delta S$. -/
@[expose] noncomputable def boundaryDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    Matrix (boundaryVertices W S) (boundaryVertices W S) ℝ :=
  Matrix.diagonal (boundaryDegVec W S)

/-- Definitional unfolding of `boundaryDegMatrix`. -/
theorem boundaryDegMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    boundaryDegMatrix W S = Matrix.diagonal (boundaryDegVec W S) := rfl

/-- Diagonal entry of `boundaryDegMatrix W S`. -/
@[simp, grind =]
theorem boundaryDegMatrix_apply_self (W : Matrix V V ℝ) (S : Finset V)
    (y : boundaryVertices W S) :
    boundaryDegMatrix W S y y = boundaryDegVec W S y := by simp [boundaryDegMatrix]

/-- Off-diagonal entry of `boundaryDegMatrix W S`. -/
@[simp, grind =]
theorem boundaryDegMatrix_apply_of_ne (W : Matrix V V ℝ) (S : Finset V)
    {y z : boundaryVertices W S} (h : y ≠ z) :
    boundaryDegMatrix W S y z = 0 := by simp [boundaryDegMatrix, h]

/-- Action of `boundaryDegMatrix W S` on a vector. -/
@[simp, grind =]
theorem boundaryDegMatrix_mulVec_apply (W : Matrix V V ℝ) (S : Finset V)
    (w : boundaryVertices W S → ℝ) (y : boundaryVertices W S) :
    (boundaryDegMatrix W S *ᵥ w) y = boundaryDegVec W S y * w y := by
  rw [boundaryDegMatrix, Matrix.mulVec_diagonal]

/-- Every active boundary vertex $y \in \delta S$ has positive boundary degree into $S$. -/
theorem boundaryDegVec_pos {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (y : boundaryVertices W S) :
    0 < boundaryDegVec W S y := by
  obtain ⟨_, x, hx, hpos⟩ := (IsSymm.mem_boundaryVertices_iff hW_symm S y.1).mp y.2
  have hsym : W x y.1 = W y.1 x := hW_symm.apply y.1 x
  rw [boundaryDegVec_apply]
  refine Finset.sum_pos' (fun z _ ↦ hW_nonneg y.1 z.1) ⟨⟨x, hx⟩, Finset.mem_univ _, ?_⟩
  simpa [hsym] using hpos

/-- Boundary degree into $S$ is at most the ambient degree. -/
theorem boundaryDegVec_le_vertexDegree {W : Matrix V V ℝ} {S : Finset V}
    (hW_nonneg : ∀ a b, 0 ≤ W a b) (y : boundaryVertices W S) :
    boundaryDegVec W S y ≤ vertexDegree W y.1 := by
  rw [boundaryDegVec_apply, vertexDegree_eq_sum, Finset.univ_eq_attach,
    Finset.sum_attach S (fun x ↦ W y.1 x)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun z _ _ ↦ hW_nonneg y.1 z

/-- Every active boundary vertex $y \in \delta S$ has positive ambient degree $d(y)$. -/
theorem vertexDegree_pos_of_mem_boundaryVertices {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (y : boundaryVertices W S) :
    0 < vertexDegree W y.1 :=
  lt_of_lt_of_le (boundaryDegVec_pos hW_symm hW_nonneg y)
    (boundaryDegVec_le_vertexDegree hW_nonneg y)

/-- `boundaryDegMatrix W S` is invertible for symmetric nonnegative $W$. -/
theorem isUnit_boundaryDegMatrix {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) :
    IsUnit (boundaryDegMatrix W S) := by
  rw [boundaryDegMatrix, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun y ↦ (boundaryDegVec_pos hW_symm hW_nonneg y).ne'.isUnit

/-- Inverse of `boundaryDegMatrix W S` as the diagonal matrix of reciprocal boundary degrees. -/
theorem inv_boundaryDegMatrix_eq_diagonal {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) :
    (boundaryDegMatrix W S)⁻¹ = Matrix.diagonal fun y ↦ (boundaryDegVec W S y)⁻¹ := by
  rw [boundaryDegMatrix, Matrix.inv_diagonal]
  have hunit : IsUnit (boundaryDegVec W S) :=
    Pi.isUnit_iff.mpr fun y ↦ (boundaryDegVec_pos hW_symm hW_nonneg y).ne'.isUnit
  have hinv : Ring.inverse (boundaryDegVec W S) = fun y ↦ (boundaryDegVec W S y)⁻¹ := by
    ext y
    have hy : boundaryDegVec W S y ≠ 0 := (boundaryDegVec_pos hW_symm hW_nonneg y).ne'
    have hprod : Ring.inverse (boundaryDegVec W S) y * boundaryDegVec W S y = 1 :=
      congr_fun (Ring.inverse_mul_cancel _ hunit) y
    exact mul_right_cancel₀ hy (hprod.trans (inv_mul_cancel₀ hy).symm)
  rw [hinv]

/-- Dirichlet subgraph Laplacian $L_S^D = L_G[S, S]$. -/
@[expose] def dirichletLapMatrix (W : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  (lapMatrix W).submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `dirichletLapMatrix`. -/
theorem dirichletLapMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    dirichletLapMatrix W S = (lapMatrix W).submatrix Subtype.val Subtype.val := rfl

/-- Decomposition $L_S^D = T_S - W_S$. -/
theorem dirichletLapMatrix_eq_sub (W : Matrix V V ℝ) (S : Finset V) :
    dirichletLapMatrix W S = subgraphDegMatrix W S - subgraphWeight W S := rfl

/-- Pointwise action of `dirichletLapMatrix W S`. -/
theorem dirichletLapMatrix_mulVec_apply (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ) (x : S) :
    (dirichletLapMatrix W S *ᵥ u) x =
      vertexDegree W x.1 * u x - ∑ y : S, W x.1 y.1 * u y := by
  rw [dirichletLapMatrix_eq_sub, Matrix.sub_mulVec, Pi.sub_apply, subgraphDegMatrix_mulVec_apply]
  rfl

/-- Symmetry of `dirichletLapMatrix W S` when $W$ is symmetric. -/
theorem isSymm_dirichletLapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    (dirichletLapMatrix W S).IsSymm := (isSymm_lapMatrix hW).submatrix _

/-- Neumann subgraph Laplacian $L_S^N = L_S^D - B_S^\top (T_S^\delta)^{-1} B_S$. -/
@[expose] noncomputable def neumannLapMatrix (W : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  dirichletLapMatrix W S - (boundaryMatrix W S)ᵀ * (boundaryDegMatrix W S)⁻¹ * boundaryMatrix W S

/-- Definitional unfolding of `neumannLapMatrix`. -/
theorem neumannLapMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    neumannLapMatrix W S =
      dirichletLapMatrix W S -
        (boundaryMatrix W S)ᵀ * (boundaryDegMatrix W S)⁻¹ * boundaryMatrix W S := rfl

/-- `(boundaryDegMatrix W S)⁻¹` is symmetric for any $W$ and $S$. -/
theorem isSymm_inv_boundaryDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    (boundaryDegMatrix W S)⁻¹.IsSymm := by
  rw [boundaryDegMatrix, Matrix.inv_diagonal]; exact Matrix.isSymm_diagonal _

/-- Symmetry of `neumannLapMatrix W S` when $W$ is symmetric. -/
theorem isSymm_neumannLapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    (neumannLapMatrix W S).IsSymm := by
  refine (isSymm_dirichletLapMatrix hW S).sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_inv_boundaryDegMatrix W S).eq, Matrix.mul_assoc]

/-- Hermitian property of `neumannLapMatrix W S` when $W$ is symmetric. -/
theorem isHermitian_neumannLapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    (neumannLapMatrix W S).IsHermitian := isSymm_neumannLapMatrix hW S

/-- Entrywise formula for `neumannLapMatrix W S` under symmetric nonnegative weights. -/
theorem neumannLapMatrix_apply {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (x z : S) :
    neumannLapMatrix W S x z =
      dirichletLapMatrix W S x z -
        ∑ y : boundaryVertices W S, W x.1 y.1 * (boundaryDegVec W S y)⁻¹ * W y.1 z.1 := by
  rw [neumannLapMatrix, Matrix.sub_apply, inv_boundaryDegMatrix_eq_diagonal hW_symm hW_nonneg]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hxy : W x.1 y.1 = W y.1 x.1 := hW_symm.apply y.1 x.1
  simp [Matrix.diagonal_mul, ← hxy, mul_assoc]

private theorem vertexDegree_mem_eq_sum_subgraph_add_boundary {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (x : S) :
    vertexDegree W x.1 = ∑ y : S, W x.1 y.1 + ∑ y : boundaryVertices W S, W x.1 y.1 := by
  rw [vertexDegree_eq_sum]
  have hsub : extendedVertices W S ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun z _ hz ↦
    weight_eq_zero_of_mem_of_not_mem_extendedVertices hW_symm hW_nonneg x.2 hz)]
  rw [extendedVertices, Finset.sum_union (disjoint_boundaryVertices W S)]
  simp [Finset.univ_eq_attach, Finset.sum_attach]

/-- The all-ones vector on $S$ lies in the kernel of `neumannLapMatrix W S`. -/
theorem neumannLapMatrix_mulVec_one {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) :
    neumannLapMatrix W S *ᵥ 1 = 0 := by
  ext x
  rw [neumannLapMatrix, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
    dirichletLapMatrix_mulVec_apply]
  have hB1 : boundaryMatrix W S *ᵥ 1 = boundaryDegVec W S := rfl
  rw [Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec 1 (boundaryMatrix W S)ᵀ ((boundaryDegMatrix W S)⁻¹ * boundaryMatrix W S),
    ← Matrix.mulVec_mulVec 1 (boundaryDegMatrix W S)⁻¹ (boundaryMatrix W S), hB1,
    inv_boundaryDegMatrix_eq_diagonal hW_symm hW_nonneg]
  have hdiag : (Matrix.diagonal fun y ↦ (boundaryDegVec W S y)⁻¹) *ᵥ boundaryDegVec W S = 1 := by
    ext y
    rw [Matrix.mulVec_diagonal]
    exact inv_mul_cancel₀ (boundaryDegVec_pos hW_symm hW_nonneg y).ne'
  rw [hdiag]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, boundaryMatrix_apply, Pi.one_apply,
    mul_one]
  have hdeg := vertexDegree_mem_eq_sum_subgraph_add_boundary hW_symm hW_nonneg x
  have hsym : ∑ y : boundaryVertices W S, W y.1 x.1 = ∑ y : boundaryVertices W S, W x.1 y.1 :=
    Finset.sum_congr rfl fun y _ ↦ (hW_symm.apply y.1 x.1).symm
  linarith

/-- Zero-extension of a function $v : V^* \to \mathbb{R}$ to $V$. -/
@[expose] noncomputable def extendByZero (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) (x : V) : ℝ :=
  if hx : x ∈ extendedVertices W S then v ⟨x, hx⟩ else 0

/-- Definitional unfolding of `extendByZero`. -/
theorem extendByZero_def (W : Matrix V V ℝ) (S : Finset V) (v : extendedVertices W S → ℝ)
    (x : V) :
    extendByZero W S v x = if hx : x ∈ extendedVertices W S then v ⟨x, hx⟩ else 0 := rfl

/-- Evaluation of `extendByZero W S v` at a vertex in `extendedVertices W S`. -/
@[simp, grind =]
theorem extendByZero_apply_of_mem (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) {x : V} (hx : x ∈ extendedVertices W S) :
    extendByZero W S v x = v ⟨x, hx⟩ := by simp [extendByZero, hx]

/-- Evaluation of `extendByZero W S v` outside `extendedVertices W S`. -/
@[simp, grind =]
theorem extendByZero_apply_of_not_mem (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) {x : V} (hx : x ∉ extendedVertices W S) :
    extendByZero W S v x = 0 := by simp [extendByZero, hx]

/-- Evaluation of `extendByZero W S v` on `x.1` for `x : extendedVertices W S`. -/
@[grind =]
theorem extendByZero_coe (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) (x : extendedVertices W S) :
    extendByZero W S v x.1 = v x := by simp [x.2]

/-- Extended edge set $S^*$ represented intrinsically inside `Sym2 (extendedVertices W S)`. -/
@[expose] noncomputable def extendedEdgesSub (W : Matrix V V ℝ) (S : Finset V) :
    Finset (Sym2 (extendedVertices W S)) :=
  Finset.univ.filter fun e ↦ Sym2.map Subtype.val e ∈ extendedEdges W S

/-- Definitional unfolding of `extendedEdgesSub`. -/
theorem extendedEdgesSub_def (W : Matrix V V ℝ) (S : Finset V) :
    extendedEdgesSub W S =
      Finset.univ.filter fun e ↦ Sym2.map Subtype.val e ∈ extendedEdges W S := rfl

/-- Membership in `extendedEdgesSub W S`. -/
@[simp, grind =]
theorem mem_extendedEdgesSub_iff (W : Matrix V V ℝ) (S : Finset V)
    (e : Sym2 (extendedVertices W S)) :
    e ∈ extendedEdgesSub W S ↔ Sym2.map Subtype.val e ∈ extendedEdges W S := by
  simp [extendedEdgesSub]

/-- Mapping `extendedEdgesSub W S` along `Subtype.val` recovers `extendedEdges W S`. -/
theorem image_extendedEdgesSub (W : Matrix V V ℝ) (S : Finset V) :
    (extendedEdgesSub W S).image (Sym2.map Subtype.val) = extendedEdges W S := by
  ext e
  simp only [Finset.mem_image, mem_extendedEdgesSub_iff]
  refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun he ↦ ?_⟩
  rcases mem_extendedEdges_iff W S e |>.mp he with hb | hs
  · obtain ⟨x, hx, y, hy, rfl, hpos⟩ := (mem_boundaryEdges_iff W S e).mp hb
    have hyB : y ∈ boundaryVertices W S :=
      (mem_boundaryVertices_iff W S y).mpr ⟨hy, x, hx, hpos⟩
    refine ⟨s(⟨x, mem_extendedVertices_of_mem hx⟩,
      ⟨y, mem_extendedVertices_of_mem_boundary hyB⟩), ?_, rfl⟩
    simpa using he
  · obtain ⟨x, hx, y, hy, rfl, _⟩ := (mem_subgraphEdges_iff W S e).mp hs
    refine ⟨s(⟨x, mem_extendedVertices_of_mem hx⟩, ⟨y, mem_extendedVertices_of_mem hy⟩), ?_, rfl⟩
    simpa using he

/-- Extended Neumann edge energy $\sum_{\{x, y\} \in S^*} w(x, y) (v(x) - v(y))^2$. -/
@[expose] noncomputable def neumannEdgeEnergy (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) : ℝ :=
  ∑ e ∈ extendedEdges W S, symEdgeWeight W e * edgeDiffSq (extendByZero W S v) e

/-- Definitional unfolding of `neumannEdgeEnergy`. -/
theorem neumannEdgeEnergy_def (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) :
    neumannEdgeEnergy W S v =
      ∑ e ∈ extendedEdges W S, symEdgeWeight W e * edgeDiffSq (extendByZero W S v) e := rfl

/-- Intrinsic formulation of `neumannEdgeEnergy` on `extendedEdgesSub W S`. -/
theorem neumannEdgeEnergy_eq_sum_extendedEdgesSub (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) :
    neumannEdgeEnergy W S v =
      ∑ e ∈ extendedEdgesSub W S,
        symEdgeWeight (subgraphWeight W (extendedVertices W S)) e * edgeDiffSq v e := by
  rw [neumannEdgeEnergy, ← image_extendedEdgesSub W S,
    Finset.sum_image (fun a _ b _ hab ↦ Sym2.map.injective Subtype.val_injective hab)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => simp [symEdgeWeight_mk, edgeDiffSq_mk]

/-- Nonnegativity of `neumannEdgeEnergy` for nonnegative weights. -/
theorem neumannEdgeEnergy_nonneg {W : Matrix V V ℝ} (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (S : Finset V) (v : extendedVertices W S → ℝ) : 0 ≤ neumannEdgeEnergy W S v :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (symEdgeWeight_nonneg hW_nonneg e) (edgeDiffSq_nonneg _ e)

/-- Quadratic scaling of `neumannEdgeEnergy` under scalar multiplication. -/
@[simp, grind =]
theorem neumannEdgeEnergy_smul (W : Matrix V V ℝ) (S : Finset V) (c : ℝ)
    (v : extendedVertices W S → ℝ) :
    neumannEdgeEnergy W S (c • v) = c ^ 2 * neumannEdgeEnergy W S v := by
  rw [neumannEdgeEnergy_eq_sum_extendedEdgesSub, neumannEdgeEnergy_eq_sum_extendedEdgesSub,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => simp only [edgeDiffSq_mk, Pi.smul_apply, smul_eq_mul]; ring

private theorem sum_subgraphEdges_eq_half_sum_pairs {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (v : extendedVertices W S → ℝ) :
    ∑ e ∈ subgraphEdges W S, symEdgeWeight W e * edgeDiffSq (extendByZero W S v) e =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
        W x.1 y.1 * (restrictToSubgraph W S v x - restrictToSubgraph W S v y) ^ 2 := by
  let u := restrictToSubgraph W S v
  let F : S × S → ℝ := fun p ↦ W p.1.1 p.2.1 * (u p.1 - u p.2) ^ 2
  let P : Finset (S × S) := Finset.univ.filter fun p ↦ 0 < symEdgeWeight W s(p.1.1, p.2.1)
  have hP : ∑ x : S, ∑ y : S, F (x, y) = ∑ p ∈ P, F p := by
    rw [← Fintype.sum_prod_type F]; symm
    refine Finset.sum_subset (Finset.subset_univ P) fun p _ hp ↦ ?_
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
      IsSymm.symEdgeWeight_mk hW_symm] at hp
    have hw : W p.1.1 p.2.1 = 0 := le_antisymm (le_of_not_gt hp) (hW_nonneg _ _)
    simp [F, hw]
  rw [hP, ← Finset.sum_fiberwise_of_maps_to (t := subgraphEdges W S)
    (g := fun p : S × S ↦ s(p.1.1, p.2.1))
    (fun p hp ↦ (mem_subgraphEdges_mk_iff W S p.1.1 p.2.1).mpr
      ⟨p.1.2, p.2.2, (Finset.mem_filter.mp hp).2⟩), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨a, ha, b, hb, rfl, hpos⟩ := (mem_subgraphEdges_iff W S e).mp he
  by_cases hab : a = b
  · subst hab
    have hfib : ∑ p ∈ P.filter (fun p : S × S ↦ s(p.1.1, p.2.1) = s(a, a)), F p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rcases Sym2.eq_iff.mp (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · have hp12 : p.1 = p.2 := Subtype.ext (h1.trans h2.symm); simp [F, hp12]
    rw [hfib, mul_zero, edgeDiffSq_self, mul_zero]
  · let xa : S := ⟨a, ha⟩; let xb : S := ⟨b, hb⟩
    have hxab : (xa, xb) ≠ (xb, xa) := fun h ↦ hab (congr_arg Subtype.val (Prod.mk.inj h).1)
    have hfilter : P.filter (fun p : S × S ↦ s(p.1.1, p.2.1) = s(a, b)) = {(xa, xb), (xb, xa)} := by
      ext ⟨p1, p2⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Subtype.ext_iff]
      refine ⟨fun h ↦ h.2, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by simpa [h1, h2] using hpos, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨by simpa [h1, h2, Sym2.eq_swap] using hpos, Or.inr ⟨h1, h2⟩⟩
    rw [hfilter, Finset.sum_pair hxab]
    have hsym : W a b = W b a := hW_symm.apply b a
    have haE : a ∈ extendedVertices W S := mem_extendedVertices_of_mem ha
    have hbE : b ∈ extendedVertices W S := mem_extendedVertices_of_mem hb
    simp only [F, u, xa, xb, IsSymm.symEdgeWeight_mk hW_symm, edgeDiffSq_mk,
      extendByZero_apply_of_mem W S v haE, extendByZero_apply_of_mem W S v hbE,
      restrictToSubgraph_apply, ← hsym]
    ring

private theorem sum_boundaryEdges_eq_sum_pairs {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (v : extendedVertices W S → ℝ) :
    ∑ e ∈ boundaryEdges W S, symEdgeWeight W e * edgeDiffSq (extendByZero W S v) e =
      ∑ x : S, ∑ y : boundaryVertices W S,
        W x.1 y.1 *
          (restrictToSubgraph W S v x -
            v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2 := by
  let u := restrictToSubgraph W S v
  let G : S × boundaryVertices W S → ℝ :=
    fun p ↦ W p.1.1 p.2.1 * (u p.1 - v ⟨p.2.1, mem_extendedVertices_of_mem_boundary p.2.2⟩) ^ 2
  let Q : Finset (S × boundaryVertices W S) :=
    Finset.univ.filter fun p ↦ 0 < symEdgeWeight W s(p.1.1, p.2.1)
  have hQ : ∑ x : S, ∑ y : boundaryVertices W S, G (x, y) = ∑ p ∈ Q, G p := by
    rw [← Fintype.sum_prod_type G]; symm
    refine Finset.sum_subset (Finset.subset_univ Q) fun p _ hp ↦ ?_
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and,
      IsSymm.symEdgeWeight_mk hW_symm] at hp
    have hw : W p.1.1 p.2.1 = 0 := le_antisymm (le_of_not_gt hp) (hW_nonneg _ _)
    simp [G, hw]
  rw [hQ, ← Finset.sum_fiberwise_of_maps_to (t := boundaryEdges W S)
    (g := fun p : S × boundaryVertices W S ↦ s(p.1.1, p.2.1))
    (fun p hp ↦ (mem_boundaryEdges_mk_iff W S p.1.1 p.2.1).mpr
      ⟨Or.inl ⟨p.1.2, ((mem_boundaryVertices_iff W S p.2.1).mp p.2.2).1⟩,
        (Finset.mem_filter.mp hp).2⟩)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨a, ha, b, hb, rfl, hpos⟩ := (mem_boundaryEdges_iff W S e).mp he
  have hbB : b ∈ boundaryVertices W S := (mem_boundaryVertices_iff W S b).mpr ⟨hb, a, ha, hpos⟩
  let xa : S := ⟨a, ha⟩; let yb : boundaryVertices W S := ⟨b, hbB⟩
  have hfilter : Q.filter (fun p : S × boundaryVertices W S ↦ s(p.1.1, p.2.1) = s(a, b)) =
      {(xa, yb)} := by
    ext ⟨p1, p2⟩
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_singleton,
      Prod.mk.injEq, Subtype.ext_iff]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨by simpa [h1, h2] using hpos, Or.inl ⟨h1, h2⟩⟩⟩
    rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · exact ⟨h1, h2⟩
    · exact (hb (h1 ▸ p1.2)).elim
  rw [hfilter, Finset.sum_singleton]
  have haE : a ∈ extendedVertices W S := mem_extendedVertices_of_mem ha
  have hbE : b ∈ extendedVertices W S := mem_extendedVertices_of_mem_boundary hbB
  simp [G, u, xa, yb, IsSymm.symEdgeWeight_mk hW_symm, edgeDiffSq_mk,
    extendByZero_apply_of_mem W S v haE, extendByZero_apply_of_mem W S v hbE]

/-- Exact completion-of-squares identity decomposing `neumannEdgeEnergy W S v` into the quadratic
form of `neumannLapMatrix W S` on $v|_S$ plus a boundary-deviation sum over $\delta S$. -/
theorem neumannEdgeEnergy_eq_quadForm_add_boundary {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (v : extendedVertices W S → ℝ) :
    neumannEdgeEnergy W S v =
      restrictToSubgraph W S v ⬝ᵥ (neumannLapMatrix W S *ᵥ restrictToSubgraph W S v) +
        ∑ y : boundaryVertices W S,
          boundaryDegVec W S y *
            (v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ -
              (boundaryDegVec W S y)⁻¹ *
                ∑ z : S, W y.1 z.1 * v ⟨z.1, mem_extendedVertices_of_mem z.2⟩) ^ 2 := by
  let u := restrictToSubgraph W S v
  rw [neumannEdgeEnergy, extendedEdges,
    Finset.sum_union (disjoint_boundaryEdges_subgraphEdges W S),
    sum_subgraphEdges_eq_half_sum_pairs hW_symm hW_nonneg v,
    sum_boundaryEdges_eq_sum_pairs hW_symm hW_nonneg v]
  have hint : (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, W x.1 y.1 * (u x - u y) ^ 2 =
      ∑ x : S, (∑ y : S, W x.1 y.1) * (u x) ^ 2 - ∑ x : S, ∑ y : S, W x.1 y.1 * u x * u y := by
    have hexp : ∑ x : S, ∑ y : S, W x.1 y.1 * (u x - u y) ^ 2 =
        (∑ x : S, ∑ y : S, W x.1 y.1 * (u x) ^ 2 + ∑ x : S, ∑ y : S, W x.1 y.1 * (u y) ^ 2) -
          2 * ∑ x : S, ∑ y : S, W x.1 y.1 * u x * u y := by
      have hpoint : ∀ x y : S, W x.1 y.1 * (u x - u y) ^ 2 =
          (W x.1 y.1 * (u x) ^ 2 + W x.1 y.1 * (u y) ^ 2) - 2 * (W x.1 y.1 * u x * u y) := by
        intro x y; ring
      simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap : ∑ x : S, ∑ y : S, W x.1 y.1 * (u y) ^ 2 =
        ∑ y : S, (∑ x : S, W y.1 x.1) * (u y) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← hW_symm.apply x.1 y.1]
    have h1 : ∑ x : S, ∑ y : S, W x.1 y.1 * (u x) ^ 2 =
        ∑ x : S, (∑ y : S, W x.1 y.1) * (u x) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hexp, h1, hswap]; ring
  have hdir : u ⬝ᵥ (dirichletLapMatrix W S *ᵥ u) =
      ∑ x : S, (∑ y : S, W x.1 y.1) * (u x) ^ 2 - ∑ x : S, ∑ y : S, W x.1 y.1 * u x * u y +
        ∑ x : S, (∑ y : boundaryVertices W S, W x.1 y.1) * (u x) ^ 2 := by
    simp only [dotProduct, dirichletLapMatrix_mulVec_apply, mul_sub, Finset.sum_sub_distrib]
    have hmul : ∑ x : S, u x * ∑ y : S, W x.1 y.1 * u y =
        ∑ x : S, ∑ y : S, W x.1 y.1 * u x * u y := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hdeg : ∑ x : S, u x * (vertexDegree W x.1 * u x) =
        ∑ x : S, (∑ y : S, W x.1 y.1) * (u x) ^ 2 +
          ∑ x : S, (∑ y : boundaryVertices W S, W x.1 y.1) * (u x) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [vertexDegree_mem_eq_sum_subgraph_add_boundary hW_symm hW_nonneg x]; ring
    linarith
  have hquadB : u ⬝ᵥ (((boundaryMatrix W S)ᵀ * (boundaryDegMatrix W S)⁻¹ * boundaryMatrix W S) *ᵥ u)
      = ∑ y : boundaryVertices W S,
          (boundaryDegVec W S y)⁻¹ * (∑ z : S, W y.1 z.1 * u z) ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      inv_boundaryDegMatrix_eq_diagonal hW_symm hW_nonneg]
    simp only [dotProduct, boundaryMatrix_apply, Matrix.mulVec]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change (∑ x : S, W y.1 x.1 * u x) *
        ((Matrix.diagonal fun y ↦ (boundaryDegVec W S y)⁻¹) *ᵥ
          fun z ↦ ∑ x : S, W z.1 x.1 * u x) y = _
    rw [Matrix.mulVec_diagonal]
    ring
  have hbdry : ∑ x : S, ∑ y : boundaryVertices W S,
      W x.1 y.1 * (u x - v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2 =
      ∑ x : S, (∑ y : boundaryVertices W S, W x.1 y.1) * (u x) ^ 2 -
        ∑ y : boundaryVertices W S, (boundaryDegVec W S y)⁻¹ * (∑ z : S, W y.1 z.1 * u z) ^ 2 +
          ∑ y : boundaryVertices W S, boundaryDegVec W S y *
            (v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ -
              (boundaryDegVec W S y)⁻¹ * ∑ z : S, W y.1 z.1 * u z) ^ 2 := by
    rw [Finset.sum_comm]
    have hsplit : ∑ x : S, (∑ y : boundaryVertices W S, W x.1 y.1) * (u x) ^ 2 =
        ∑ y : boundaryVertices W S, ∑ x : S, W x.1 y.1 * (u x) ^ 2 := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hsplit, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hdy : boundaryDegVec W S y ≠ 0 := (boundaryDegVec_pos hW_symm hW_nonneg y).ne'
    have hvy_sq : ∑ x : S, W x.1 y.1 *
        (v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2 =
        boundaryDegVec W S y * (v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2 := by
      rw [← Finset.sum_mul, boundaryDegVec_apply]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ (hW_symm.apply x.1 y.1).symm
    have hcross : ∑ x : S, W x.1 y.1 * u x = ∑ z : S, W y.1 z.1 * u z :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← hW_symm.apply x.1 y.1]
    have hexp_y : ∑ x : S, W x.1 y.1 *
        (u x - v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2 =
        ∑ x : S, W x.1 y.1 * (u x) ^ 2 -
          2 * v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ *
            (∑ z : S, W y.1 z.1 * u z) +
          boundaryDegVec W S y * (v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2 := by
      calc
        ∑ x : S, W x.1 y.1 * (u x - v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2
            = ∑ x : S, (W x.1 y.1 * (u x) ^ 2 -
                2 * v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ * (W x.1 y.1 * u x) +
                W x.1 y.1 * (v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2) :=
              Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ x : S, W x.1 y.1 * (u x) ^ 2 -
              2 * v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ * (∑ x : S, W x.1 y.1 * u x) +
              ∑ x : S, W x.1 y.1 *
                (v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = _ := by rw [hcross, hvy_sq]
    rw [hexp_y]; field_simp [hdy]; ring
  have hneu : u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) =
      u ⬝ᵥ (dirichletLapMatrix W S *ᵥ u) -
        u ⬝ᵥ (((boundaryMatrix W S)ᵀ * (boundaryDegMatrix W S)⁻¹ * boundaryMatrix W S) *ᵥ u) := by
    rw [neumannLapMatrix, Matrix.sub_mulVec, dotProduct_sub]
  change _ = u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) +
    ∑ y : boundaryVertices W S, boundaryDegVec W S y *
      (v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ -
        (boundaryDegVec W S y)⁻¹ * ∑ z : S, W y.1 z.1 * u z) ^ 2
  linarith

end BoundaryAndNeumannOperators

/-! ### Section 3: Discrete Neumann Condition, Extension, and Eigenproblem Equivalence -/

section NeumannConditionAndExtension

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discrete Neumann boundary condition at every active boundary vertex $x \in \delta S$. -/
@[expose] def SatisfiesNeumannBoundary (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) : Prop :=
  ∀ x : boundaryVertices W S,
    ∑ y : S, W x.1 y.1 *
      (v ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
        v ⟨y.1, mem_extendedVertices_of_mem y.2⟩) = 0

/-- Definitional unfolding of `SatisfiesNeumannBoundary`. -/
theorem satisfiesNeumannBoundary_def (W : Matrix V V ℝ) (S : Finset V)
    (v : extendedVertices W S → ℝ) :
    SatisfiesNeumannBoundary W S v ↔
      ∀ x : boundaryVertices W S,
        ∑ y : S, W x.1 y.1 *
          (v ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
            v ⟨y.1, mem_extendedVertices_of_mem y.2⟩) = 0 := Iff.rfl

/-- Equivalence of `SatisfiesNeumannBoundary` with summing only over edges in $\partial S$. -/
theorem satisfiesNeumannBoundary_iff_sum_boundaryEdges {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (v : extendedVertices W S → ℝ) :
    SatisfiesNeumannBoundary W S v ↔
      ∀ x : boundaryVertices W S,
        ∑ y ∈ Finset.univ.filter (fun y : S ↦ s(x.1, y.1) ∈ boundaryEdges W S),
          W x.1 y.1 *
            (v ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
              v ⟨y.1, mem_extendedVertices_of_mem y.2⟩) = 0 := by
  refine forall_congr' fun x ↦ ?_
  have hsum : ∑ y ∈ Finset.univ.filter (fun y : S ↦ s(x.1, y.1) ∈ boundaryEdges W S),
      W x.1 y.1 *
        (v ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
          v ⟨y.1, mem_extendedVertices_of_mem y.2⟩) =
      ∑ y : S, W x.1 y.1 *
        (v ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
          v ⟨y.1, mem_extendedVertices_of_mem y.2⟩) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_boundaryEdges_mk_iff,
      IsSymm.symEdgeWeight_mk hW_symm] at hy
    have hxS : x.1 ∉ S := ((mem_boundaryVertices_iff W S x.1).mp x.2).1
    have hnotpos : ¬ 0 < W x.1 y.1 := fun hpos ↦ hy ⟨Or.inr ⟨y.2, hxS⟩, hpos⟩
    have hw : W x.1 y.1 = 0 := le_antisymm (le_of_not_gt hnotpos) (hW_nonneg _ _)
    simp [hw]
  rw [hsum]

/-- Equivalence of `SatisfiesNeumannBoundary` with the weighted boundary-average formula. -/
theorem satisfiesNeumannBoundary_iff_boundary_avg {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (v : extendedVertices W S → ℝ) :
    SatisfiesNeumannBoundary W S v ↔
      ∀ x : boundaryVertices W S,
        v ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ =
          (boundaryDegVec W S x)⁻¹ *
            ∑ y : S, W x.1 y.1 * v ⟨y.1, mem_extendedVertices_of_mem y.2⟩ := by
  refine forall_congr' fun x ↦ ?_
  have hdx : boundaryDegVec W S x ≠ 0 := (boundaryDegVec_pos hW_symm hW_nonneg x).ne'
  have hlin : ∑ y : S, W x.1 y.1 *
      (v ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
        v ⟨y.1, mem_extendedVertices_of_mem y.2⟩) =
      boundaryDegVec W S x * v ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
        ∑ y : S, W x.1 y.1 * v ⟨y.1, mem_extendedVertices_of_mem y.2⟩ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, boundaryDegVec_apply]
  rw [hlin, sub_eq_zero]
  constructor
  · intro h; rw [← h, inv_mul_cancel_left₀ hdx]
  · intro h; rw [h, mul_inv_cancel_left₀ hdx]

/-- Harmonic Neumann extension of $u : S \to \mathbb{R}$ to $V^* = S \cup \delta S$. -/
@[expose] noncomputable def neumannExtend (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ)
    (x : extendedVertices W S) : ℝ :=
  if hx : x.1 ∈ S then u ⟨x.1, hx⟩
  else
    have hxB : x.1 ∈ boundaryVertices W S :=
      (mem_extendedVertices_iff W S x.1).mp x.2 |>.resolve_left hx
    (boundaryDegVec W S ⟨x.1, hxB⟩)⁻¹ * ∑ y : S, W x.1 y.1 * u y

/-- Definitional unfolding of `neumannExtend`. -/
theorem neumannExtend_def (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ)
    (x : extendedVertices W S) :
    neumannExtend W S u x =
      if hx : x.1 ∈ S then u ⟨x.1, hx⟩
      else
        (boundaryDegVec W S
          ⟨x.1, (mem_extendedVertices_iff W S x.1).mp x.2 |>.resolve_left hx⟩)⁻¹ *
          ∑ y : S, W x.1 y.1 * u y := rfl

/-- `neumannExtend W S u` agrees with $u$ on interior vertices $x \in S$. -/
@[simp, grind =]
theorem neumannExtend_apply_mem (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ) (x : S) :
    neumannExtend W S u ⟨x.1, mem_extendedVertices_of_mem x.2⟩ = u x := by
  simp [neumannExtend, x.2]

/-- `neumannExtend W S u` evaluates to the boundary-weighted average on $x \in \delta S$. -/
@[simp, grind =]
theorem neumannExtend_apply_boundary (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ)
    (x : boundaryVertices W S) :
    neumannExtend W S u ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ =
      (boundaryDegVec W S x)⁻¹ * ∑ y : S, W x.1 y.1 * u y := by
  have hxS : x.1 ∉ S := ((mem_boundaryVertices_iff W S x.1).mp x.2).1
  simp [neumannExtend, hxS]

/-- Restricting `neumannExtend W S u` back to $S$ recovers $u$. -/
@[simp, grind =]
theorem restrictToSubgraph_neumannExtend (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ) :
    restrictToSubgraph W S (neumannExtend W S u) = u := by ext x; simp

/-- `neumannExtend W S u` satisfies the discrete Neumann boundary condition. -/
theorem satisfiesNeumannBoundary_neumannExtend {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (u : S → ℝ) :
    SatisfiesNeumannBoundary W S (neumannExtend W S u) := by
  rw [satisfiesNeumannBoundary_iff_boundary_avg hW_symm hW_nonneg]; intro x; simp

/-- Any function satisfying `SatisfiesNeumannBoundary` equals `neumannExtend` of its restriction. -/
theorem eq_neumannExtend_of_satisfiesNeumannBoundary {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) {v : extendedVertices W S → ℝ}
    (hv : SatisfiesNeumannBoundary W S v) :
    v = neumannExtend W S (restrictToSubgraph W S v) := by
  have havg := (satisfiesNeumannBoundary_iff_boundary_avg hW_symm hW_nonneg v).mp hv
  ext ⟨x, hx⟩
  rcases (mem_extendedVertices_iff W S x).mp hx with hxS | hxB
  · exact (neumannExtend_apply_mem W S (restrictToSubgraph W S v) ⟨x, hxS⟩).symm
  · rw [neumannExtend_apply_boundary W S _ ⟨x, hxB⟩]; exact havg ⟨x, hxB⟩

/-- On `neumannExtend W S u`, edge energy equals the quadratic form of `neumannLapMatrix W S`. -/
theorem neumannEdgeEnergy_neumannExtend {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (u : S → ℝ) :
    neumannEdgeEnergy W S (neumannExtend W S u) = u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) := by
  rw [neumannEdgeEnergy_eq_quadForm_add_boundary hW_symm hW_nonneg,
    restrictToSubgraph_neumannExtend]
  suffices hzero : ∑ y : boundaryVertices W S, boundaryDegVec W S y *
      (neumannExtend W S u ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ -
        (boundaryDegVec W S y)⁻¹ * ∑ z : S,
          W y.1 z.1 * neumannExtend W S u ⟨z.1, mem_extendedVertices_of_mem z.2⟩) ^ 2 = 0 by
    linarith
  refine Finset.sum_eq_zero fun y _ ↦ ?_; simp

/-- Harmonic extension minimizes `neumannEdgeEnergy` among extensions of $v|_S$. -/
theorem neumannEdgeEnergy_neumannExtend_le {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (v : extendedVertices W S → ℝ) :
    neumannEdgeEnergy W S (neumannExtend W S (restrictToSubgraph W S v)) ≤
      neumannEdgeEnergy W S v := by
  rw [neumannEdgeEnergy_neumannExtend hW_symm hW_nonneg,
    neumannEdgeEnergy_eq_quadForm_add_boundary hW_symm hW_nonneg]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun y _ ↦ ?_)
  exact mul_nonneg (boundaryDegVec_pos hW_symm hW_nonneg y).le (sq_nonneg _)

/-- Positive semidefiniteness of `neumannLapMatrix W S` for symmetric nonnegative weights. -/
theorem posSemidef_neumannLapMatrix {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) :
    (neumannLapMatrix W S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_neumannLapMatrix hW_symm S)
    fun u ↦ ?_
  simpa [← neumannEdgeEnergy_neumannExtend hW_symm hW_nonneg u] using
    neumannEdgeEnergy_nonneg hW_nonneg S (neumannExtend W S u)

/-- Under `SatisfiesNeumannBoundary`, $L_{V^*} v$ on $S$ agrees with $L_S^N (v|_S)$. -/
theorem lapMatrix_extendedVertices_mulVec_apply_of_neumann {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) {v : extendedVertices W S → ℝ}
    (hv : SatisfiesNeumannBoundary W S v) (x : S) :
    (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ v)
      ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
      (neumannLapMatrix W S *ᵥ restrictToSubgraph W S v) x := by
  have havg := (satisfiesNeumannBoundary_iff_boundary_avg hW_symm hW_nonneg v).mp hv
  rw [lapMatrix_mulVec_apply, vertexDegree_subgraphWeight_extendedVertices hW_symm hW_nonneg x]
  have hsplit : ∑ y : extendedVertices W S,
      subgraphWeight W (extendedVertices W S) ⟨x.1, mem_extendedVertices_of_mem x.2⟩ y * v y =
      ∑ y : S, W x.1 y.1 * restrictToSubgraph W S v y +
        ∑ y : boundaryVertices W S,
          W x.1 y.1 * v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ := by
    let g : V → ℝ := extendByZero W S v
    have h1 : ∑ y : extendedVertices W S,
        subgraphWeight W (extendedVertices W S) ⟨x.1, mem_extendedVertices_of_mem x.2⟩ y * v y =
        ∑ y ∈ extendedVertices W S, W x.1 y * g y := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (extendedVertices W S)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; simp [g]
    have h2 : ∑ y ∈ S, W x.1 y * g y = ∑ y : S, W x.1 y.1 * restrictToSubgraph W S v y := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; simp [g, mem_extendedVertices_of_mem y.2]
    have h3 : ∑ y ∈ boundaryVertices W S, W x.1 y * g y =
        ∑ y : boundaryVertices W S,
          W x.1 y.1 * v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (boundaryVertices W S)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [g, mem_extendedVertices_of_mem_boundary y.2]
    rw [h1, ← h2, ← h3, ← Finset.sum_union (disjoint_boundaryVertices W S)]; rfl
  rw [hsplit, neumannLapMatrix, Matrix.sub_mulVec, Pi.sub_apply, dirichletLapMatrix_mulVec_apply]
  have hrefl : (((boundaryMatrix W S)ᵀ * (boundaryDegMatrix W S)⁻¹ * boundaryMatrix W S) *ᵥ
      restrictToSubgraph W S v) x =
      ∑ y : boundaryVertices W S,
        W x.1 y.1 * v ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ := by
    rw [Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec (restrictToSubgraph W S v) (boundaryMatrix W S)ᵀ
        ((boundaryDegMatrix W S)⁻¹ * boundaryMatrix W S),
      ← Matrix.mulVec_mulVec (restrictToSubgraph W S v) (boundaryDegMatrix W S)⁻¹
        (boundaryMatrix W S),
      inv_boundaryDegMatrix_eq_diagonal hW_symm hW_nonneg]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, boundaryMatrix_apply,
      restrictToSubgraph_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change W y.1 x.1 * ((Matrix.diagonal fun y ↦ (boundaryDegVec W S y)⁻¹) *ᵥ
      fun z ↦ ∑ i : S, W z.1 i.1 * v ⟨i.1, mem_extendedVertices_of_mem i.2⟩) y = _
    rw [Matrix.mulVec_diagonal, havg y, ← hW_symm.apply x.1 y.1]
  rw [hrefl, restrictToSubgraph_apply]; ring

/-- Extended-graph Laplacian eigenvalue equation on $S$ holds iff $u = v|_S$ solves
$\lambda T_S u = L_S^N u$. -/
theorem lapMatrix_extendedVertices_eq_iff_neumannLapMatrix {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) {v : extendedVertices W S → ℝ}
    (hv : SatisfiesNeumannBoundary W S v) (lam : ℝ) :
    (∀ x : S,
      (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ v)
        ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
        lam * vertexDegree W x.1 * v ⟨x.1, mem_extendedVertices_of_mem x.2⟩) ↔
      lam • (subgraphDegMatrix W S *ᵥ restrictToSubgraph W S v) =
        neumannLapMatrix W S *ᵥ restrictToSubgraph W S v := by
  rw [funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [lapMatrix_extendedVertices_mulVec_apply_of_neumann hW_symm hW_nonneg hv x]
  simp only [Pi.smul_apply, smul_eq_mul, subgraphDegMatrix_mulVec_apply, restrictToSubgraph_apply]
  constructor <;> intro h <;> linarith

/-- Extending a solution of $\lambda T_S u = L_S^N u$ via `neumannExtend` yields a Neumann
eigenfunction on $V^*$. -/
theorem lapMatrix_extendedVertices_neumannExtend_of_eigenpair {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) {u : S → ℝ} {lam : ℝ}
    (hu : lam • (subgraphDegMatrix W S *ᵥ u) = neumannLapMatrix W S *ᵥ u) :
    SatisfiesNeumannBoundary W S (neumannExtend W S u) ∧
      ∀ x : S,
        (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ neumannExtend W S u)
          ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
          lam * vertexDegree W x.1 *
            neumannExtend W S u ⟨x.1, mem_extendedVertices_of_mem x.2⟩ := by
  have hnb := satisfiesNeumannBoundary_neumannExtend hW_symm hW_nonneg u
  refine ⟨hnb, ?_⟩
  rw [lapMatrix_extendedVertices_eq_iff_neumannLapMatrix hW_symm hW_nonneg hnb lam,
    restrictToSubgraph_neumannExtend]
  exact hu

end NeumannConditionAndExtension

end Papers.arxiv_2502_06689
