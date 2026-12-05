module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, "Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion", arXiv:2509.18022 (v1),
https://arxiv.org/abs/2509.18022v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18022/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Consensus Tracking Definitions, Weighted Graphs, and Pinned Laplacians

Formalization of leader-follower consensus tracking, undirected weighted communication graphs,
weighted degree and Laplacian matrices, and leader-pinned Laplacian matrices from Sections 2.1–2.2
of `main.tex` (Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman
Renganathan, *Cooperative missile guidance design using Distributed Nonlinear Dynamic Inversion*,
`arXiv:2509.18022v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_18022.AchievesConsensusTracking`,
  `Papers.arxiv_2509_18022.AchievesConsensusTracking.tendsto_sub_follower`,
  `Papers.arxiv_2509_18022.achievesConsensusTracking_const_iff`:
  leader-follower consensus tracking, pairwise follower synchronization, and constant-leader
  specialization.
- `Papers.arxiv_2509_18022.IsUndirectedWeightedAdj`,
  `Papers.arxiv_2509_18022.supportGraph`,
  `Papers.arxiv_2509_18022.weightedDegree`,
  `Papers.arxiv_2509_18022.weightedDegMatrix`,
  `Papers.arxiv_2509_18022.weightedLaplacian`,
  `Papers.arxiv_2509_18022.weightedDegMatrix_adjMatrix`,
  `Papers.arxiv_2509_18022.weightedLaplacian_adjMatrix`,
  `Papers.arxiv_2509_18022.isSymm_weightedLaplacian`,
  `Papers.arxiv_2509_18022.weightedLaplacian_mulVec_const_one`,
  `Papers.arxiv_2509_18022.dotProduct_weightedLaplacian_mulVec`,
  `Papers.arxiv_2509_18022.posSemidef_weightedLaplacian`,
  `Papers.arxiv_2509_18022.dotProduct_weightedLaplacian_mulVec_eq_zero_iff`,
  `Papers.arxiv_2509_18022.weightedLaplacian_mulVec_eq_zero_iff`:
  undirected weighted adjacency matrices, support graphs, weighted degree and Laplacian matrices,
  `SimpleGraph` bridges, quadratic form, positive semidefiniteness, and kernel on preconnected
  graphs.
- `Papers.arxiv_2509_18022.pinnedLaplacian`,
  `Papers.arxiv_2509_18022.dotProduct_pinnedLaplacian_mulVec`,
  `Papers.arxiv_2509_18022.weightedDegree_add_pinning_pos`,
  `Papers.arxiv_2509_18022.posDef_pinnedLaplacian`,
  `Papers.arxiv_2509_18022.isUnit_pinnedLaplacian`,
  `Papers.arxiv_2509_18022.det_pinnedLaplacian_pos`,
  `Papers.arxiv_2509_18022.posDef_pinnedLaplacian_kronecker_one`,
  `Papers.arxiv_2509_18022.isUnit_pinnedLaplacian_kronecker_one`:
  pinned Laplacian `L + diag β`, positive local degree plus pinning weight, positive definiteness,
  invertibility, and Kronecker-product extension.

## Source correspondence

- Section 2.1 of `main.tex` (Consensus tracking of multi-agent
  systems):
  `Papers.arxiv_2509_18022.AchievesConsensusTracking`,
  `Papers.arxiv_2509_18022.AchievesConsensusTracking.tendsto_sub_follower`,
  `Papers.arxiv_2509_18022.achievesConsensusTracking_const_iff`.
- Section 2.2 of `main.tex` (Weighted communication graphs and
  Laplacian matrices):
  `Papers.arxiv_2509_18022.IsUndirectedWeightedAdj`,
  `Papers.arxiv_2509_18022.supportGraph`,
  `Papers.arxiv_2509_18022.weightedDegree`,
  `Papers.arxiv_2509_18022.weightedDegMatrix`,
  `Papers.arxiv_2509_18022.weightedLaplacian`,
  `Papers.arxiv_2509_18022.pinnedLaplacian`,
  `Papers.arxiv_2509_18022.posDef_pinnedLaplacian`,
  `Papers.arxiv_2509_18022.posDef_pinnedLaplacian_kronecker_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_18022

open Filter Matrix
open scoped Kronecker Matrix Topology

/-! ### 1. Leader-Follower Consensus Tracking -/

section ConsensusTrackingDefs

variable {ι E : Type*}

/-- A family of follower trajectories `X : ι → ℝ → E` **achieves consensus tracking** of a leader
trajectory `XL : ℝ → E` if `X i t - XL t → 0` as `t → +∞` for every follower `i : ι`. -/
def AchievesConsensusTracking [Sub E] [Zero E] [TopologicalSpace E]
    (X : ι → ℝ → E) (XL : ℝ → E) : Prop :=
  ∀ i, Tendsto (fun t ↦ X i t - XL t) atTop (𝓝 0)

theorem achievesConsensusTracking_def [Sub E] [Zero E] [TopologicalSpace E]
    (X : ι → ℝ → E) (XL : ℝ → E) :
    AchievesConsensusTracking X XL =
      (∀ i, Tendsto (fun t ↦ X i t - XL t) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem achievesConsensusTracking_iff [Sub E] [Zero E] [TopologicalSpace E]
    {X : ι → ℝ → E} {XL : ℝ → E} :
    AchievesConsensusTracking X XL ↔
      ∀ i, Tendsto (fun t ↦ X i t - XL t) atTop (𝓝 0) := Iff.rfl

/-- Leader-follower consensus tracking implies pairwise synchronization `X i t - X j t → 0`
between any two followers `i, j : ι` in a topological additive group. -/
theorem AchievesConsensusTracking.tendsto_sub_follower
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {X : ι → ℝ → E} {XL : ℝ → E} (h : AchievesConsensusTracking X XL) (i j : ι) :
    Tendsto (fun t ↦ X i t - X j t) atTop (𝓝 0) := by
  have hsub := (h i).sub (h j)
  rw [sub_zero] at hsub
  exact hsub.congr fun t ↦ by abel

/-- Consensus tracking of a constant leader state `fun _ ↦ xL` is equivalent to convergence
`X i t → xL` as `t → +∞` for every follower `i : ι`. -/
theorem achievesConsensusTracking_const_iff
    [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {X : ι → ℝ → E} {xL : E} :
    AchievesConsensusTracking X (fun _ ↦ xL) ↔ ∀ i, Tendsto (X i) atTop (𝓝 xL) := by
  rw [achievesConsensusTracking_iff]
  refine forall_congr' fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have hadd := hi.add (tendsto_const_nhds (x := xL))
    rw [zero_add] at hadd
    exact hadd.congr fun t ↦ sub_add_cancel (X i t) xL
  · have hsub := hi.sub (tendsto_const_nhds (x := xL))
    rwa [sub_self] at hsub

end ConsensusTrackingDefs

/-! ### 2. Undirected Weighted Communication Graphs and Graph Laplacians -/

section WeightedGraph

variable {ι : Type*}

/-- A real square matrix `A : Matrix ι ι ℝ` is an **undirected weighted adjacency matrix** if it is
symmetric, has zero diagonal entries (no self-loops), and has nonnegative edge weights. -/
def IsUndirectedWeightedAdj (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧ (∀ i, A i i = 0) ∧ ∀ i j, 0 ≤ A i j

theorem isUndirectedWeightedAdj_def (A : Matrix ι ι ℝ) :
    IsUndirectedWeightedAdj A = (A.IsSymm ∧ (∀ i, A i i = 0) ∧ ∀ i j, 0 ≤ A i j) := by rfl

@[simp, grind =]
theorem isUndirectedWeightedAdj_iff {A : Matrix ι ι ℝ} :
    IsUndirectedWeightedAdj A ↔ A.IsSymm ∧ (∀ i, A i i = 0) ∧ ∀ i j, 0 ≤ A i j := Iff.rfl

/-- The unweighted simple **support graph** induced by positive entries of `A : Matrix ι ι ℝ`,
symmetrized and made irreflexive via `SimpleGraph.fromRel`. -/
def supportGraph (A : Matrix ι ι ℝ) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j ↦ 0 < A i j

theorem supportGraph_def (A : Matrix ι ι ℝ) :
    supportGraph A = SimpleGraph.fromRel fun i j ↦ 0 < A i j := by rfl

/-- For an undirected weighted adjacency matrix `A`, two vertices `i` and `j` are adjacent in
`supportGraph A` if and only if `0 < A i j`. -/
theorem IsUndirectedWeightedAdj.adj_supportGraph_iff {A : Matrix ι ι ℝ}
    (hA : IsUndirectedWeightedAdj A) {i j : ι} :
    (supportGraph A).Adj i j ↔ 0 < A i j := by
  rw [supportGraph_def, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hpos ↦ ⟨?_, Or.inl hpos⟩⟩
  · rcases hpos with hij | hji
    · exact hij
    · rwa [hA.1.apply i j] at hji
  · rintro rfl
    exact lt_irrefl (0 : ℝ) (hA.2.1 i ▸ hpos)

/-- For an undirected weighted adjacency matrix `A`, an entry `A i j` vanishes if and only if `i`
and `j` are not adjacent in `supportGraph A`. -/
theorem IsUndirectedWeightedAdj.apply_eq_zero_iff_not_adj {A : Matrix ι ι ℝ}
    (hA : IsUndirectedWeightedAdj A) {i j : ι} :
    A i j = 0 ↔ ¬ (supportGraph A).Adj i j := by
  rw [hA.adj_supportGraph_iff]
  exact ⟨fun h0 hlt ↦ hlt.ne' h0, fun hle ↦ le_antisymm (not_lt.mp hle) (hA.2.2 i j)⟩

/-- The `0`–`1` real adjacency matrix `G.adjMatrix ℝ` of any `SimpleGraph ι` is an undirected
weighted adjacency matrix. -/
theorem isUndirectedWeightedAdj_adjMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] :
    IsUndirectedWeightedAdj (G.adjMatrix ℝ) := by
  refine ⟨G.isSymm_adjMatrix, fun i ↦ by simp, fun i j ↦ ?_⟩
  by_cases h : G.Adj i j <;> simp [h]

/-- Recovering `supportGraph` from the real adjacency matrix `G.adjMatrix ℝ` yields `G`. -/
@[simp]
theorem supportGraph_adjMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] :
    supportGraph (G.adjMatrix ℝ) = G := by
  ext i j
  rw [(isUndirectedWeightedAdj_adjMatrix G).adj_supportGraph_iff, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [h]

section FintypeGraph

variable [Fintype ι]

/-- The **weighted degree** `d_i = ∑_j a_{ij}` of vertex `i` in `A : Matrix ι ι ℝ`. -/
def weightedDegree (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j, A i j

theorem weightedDegree_def (A : Matrix ι ι ℝ) (i : ι) :
    weightedDegree A i = ∑ j, A i j := by rfl

/-- Every vertex of an undirected weighted adjacency matrix has nonnegative weighted degree. -/
theorem weightedDegree_nonneg {A : Matrix ι ι ℝ} (hA : IsUndirectedWeightedAdj A) (i : ι) :
    0 ≤ weightedDegree A i :=
  Finset.sum_nonneg fun j _ ↦ hA.2.2 i j

/-- For an undirected weighted adjacency matrix `A`, the weighted degree of `i` equals the sum of
`A i j` over the neighbors `j ∈ (supportGraph A).neighborFinset i`. -/
theorem weightedDegree_eq_sum_neighborFinset {A : Matrix ι ι ℝ} (hA : IsUndirectedWeightedAdj A)
    [DecidableRel (supportGraph A).Adj] (i : ι) :
    weightedDegree A i = ∑ j ∈ (supportGraph A).neighborFinset i, A i j := by
  rw [weightedDegree_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [SimpleGraph.mem_neighborFinset] at hj
  exact hA.apply_eq_zero_iff_not_adj.mpr hj

/-- The **weighted degree matrix** `diag(d_1, …, d_N)` of `A : Matrix ι ι ℝ`. -/
def weightedDegMatrix [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (weightedDegree A)

theorem weightedDegMatrix_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    weightedDegMatrix A = Matrix.diagonal (weightedDegree A) := by rfl

@[simp, grind =]
theorem weightedDegMatrix_apply_same [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    weightedDegMatrix A i i = weightedDegree A i :=
  Matrix.diagonal_apply_eq _ i

@[simp, grind =]
theorem weightedDegMatrix_apply_of_ne [DecidableEq ι] (A : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) :
    weightedDegMatrix A i j = 0 :=
  Matrix.diagonal_apply_ne _ h

theorem weightedDegMatrix_apply [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    weightedDegMatrix A i j = if i = j then weightedDegree A i else 0 :=
  Matrix.diagonal_apply _ i j

/-- The **weighted Laplacian matrix** `L = D - A` of `A : Matrix ι ι ℝ`. -/
def weightedLaplacian [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  weightedDegMatrix A - A

theorem weightedLaplacian_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    weightedLaplacian A = weightedDegMatrix A - A := by rfl

@[simp, grind =]
theorem weightedLaplacian_apply_same [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    weightedLaplacian A i i = weightedDegree A i - A i i := by
  rw [weightedLaplacian_def, Matrix.sub_apply, weightedDegMatrix_apply_same]

@[simp, grind =]
theorem weightedLaplacian_apply_of_ne [DecidableEq ι] (A : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) :
    weightedLaplacian A i j = -A i j := by
  rw [weightedLaplacian_def, Matrix.sub_apply, weightedDegMatrix_apply_of_ne A h, zero_sub]

theorem weightedLaplacian_apply [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    weightedLaplacian A i j = (if i = j then weightedDegree A i else 0) - A i j := by
  rw [weightedLaplacian_def, Matrix.sub_apply, weightedDegMatrix_apply]

/-- On `G.adjMatrix ℝ`, the weighted degree coincides with the cast unweighted vertex degree. -/
@[simp]
theorem weightedDegree_adjMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    weightedDegree (G.adjMatrix ℝ) i = (G.degree i : ℝ) := by
  rw [weightedDegree_def, SimpleGraph.degree_eq_sum_if_adj]
  rfl

/-- On `G.adjMatrix ℝ`, `weightedDegMatrix` coincides with `G.degMatrix ℝ`. -/
@[simp]
theorem weightedDegMatrix_adjMatrix [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] :
    weightedDegMatrix (G.adjMatrix ℝ) = G.degMatrix ℝ := by
  ext i j
  rcases eq_or_ne i j with rfl | hij <;> simp [SimpleGraph.degMatrix, *]

/-- On `G.adjMatrix ℝ`, `weightedLaplacian` coincides with `G.lapMatrix ℝ`. -/
@[simp]
theorem weightedLaplacian_adjMatrix [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] :
    weightedLaplacian (G.adjMatrix ℝ) = G.lapMatrix ℝ := by
  rw [weightedLaplacian_def, weightedDegMatrix_adjMatrix, SimpleGraph.lapMatrix]

section LaplacianProperties

variable [DecidableEq ι]

/-- For an undirected weighted adjacency matrix `A`, `weightedLaplacian A` is symmetric. -/
theorem isSymm_weightedLaplacian {A : Matrix ι ι ℝ} (hA : IsUndirectedWeightedAdj A) :
    (weightedLaplacian A).IsSymm :=
  (Matrix.isSymm_diagonal _).sub hA.1

/-- The all-ones vector `(fun _ ↦ 1)` lies in the kernel of `weightedLaplacian A`. -/
@[simp]
theorem weightedLaplacian_mulVec_const_one (A : Matrix ι ι ℝ) :
    weightedLaplacian A *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i
  rw [weightedLaplacian_def, Matrix.sub_mulVec, Pi.sub_apply, weightedDegMatrix_def,
    Matrix.mulVec_diagonal]
  simp [weightedDegree_def, Matrix.mulVec, dotProduct]

/-- **Laplacian quadratic-form identity**: for an undirected weighted adjacency matrix `A` and any
vector `v : ι → ℝ`,
`v ⬝ᵥ (weightedLaplacian A *ᵥ v) = (1 / 2) * ∑ i, ∑ j, A i j * (v i - v j) ^ 2`. -/
theorem dotProduct_weightedLaplacian_mulVec {A : Matrix ι ι ℝ} (hA : IsUndirectedWeightedAdj A)
    (v : ι → ℝ) :
    v ⬝ᵥ (weightedLaplacian A *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, A i j * (v i - v j) ^ 2 := by
  have h1 : v ⬝ᵥ (weightedLaplacian A *ᵥ v) =
      ∑ i, ∑ j, A i j * (v i ^ 2 - v i * v j) := by
    rw [weightedLaplacian_def, Matrix.sub_mulVec, dotProduct_sub, weightedDegMatrix_def]
    have hd : v ⬝ᵥ (Matrix.diagonal (weightedDegree A) *ᵥ v) =
        ∑ i, ∑ j, A i j * v i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, weightedDegree_def, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have ha : v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, A i j * (v i * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hd, ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : ∑ i, ∑ j, A i j * (v i ^ 2 - v i * v j) =
      ∑ i, ∑ j, A i j * (v j ^ 2 - v i * v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.1.apply j i]
    ring
  have hsum : (∑ i, ∑ j, A i j * (v i - v j) ^ 2) =
      (∑ i, ∑ j, A i j * (v i ^ 2 - v i * v j)) +
        ∑ i, ∑ j, A i j * (v j ^ 2 - v i * v j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, hsum, ← h2]
  ring

/-- For an undirected weighted adjacency matrix `A`, `weightedLaplacian A` is positive
semidefinite. -/
theorem posSemidef_weightedLaplacian {A : Matrix ι ι ℝ} (hA : IsUndirectedWeightedAdj A) :
    (weightedLaplacian A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_weightedLaplacian hA
  · rw [star_trivial, dotProduct_weightedLaplacian_mulVec hA]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (hA.2.2 i j) (sq_nonneg _)

/-- On a preconnected support graph, the Laplacian quadratic form `v ⬝ᵥ (L *ᵥ v)` vanishes if and
only if `v` is constant across all vertices. -/
theorem dotProduct_weightedLaplacian_mulVec_eq_zero_iff {A : Matrix ι ι ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Preconnected) (v : ι → ℝ) :
    v ⬝ᵥ (weightedLaplacian A *ᵥ v) = 0 ↔ ∀ i j, v i = v j := by
  rw [dotProduct_weightedLaplacian_mulVec hA]
  constructor
  · intro h0
    have hsum0 : ∑ i, ∑ j, A i j * (v i - v j) ^ 2 = 0 := by linarith
    have houter : ∀ i ∈ Finset.univ, ∑ j, A i j * (v i - v j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.2.2 i j) (sq_nonneg _)).mp hsum0
    have hadj_eq : ∀ {x y : ι}, (supportGraph A).Adj x y → v x = v y := by
      intro x y hxy
      have hpos : 0 < A x y := hA.adj_supportGraph_iff.mp hxy
      have hinner : ∀ j ∈ Finset.univ, A x j * (v x - v j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hA.2.2 x j) (sq_nonneg _)).mp (houter x (Finset.mem_univ x))
      have hsq : (v x - v y) ^ 2 = 0 :=
        (mul_eq_zero.mp (hinner y (Finset.mem_univ y))).resolve_left hpos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    intro i j
    obtain ⟨w⟩ := hconn i j
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  · intro hconst
    have hzero : ∑ i, ∑ j, A i j * (v i - v j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hconst i j, sub_self, zero_pow two_ne_zero, mul_zero]
    rw [hzero, mul_zero]

/-- On a preconnected support graph, `weightedLaplacian A *ᵥ v = 0` if and only if `v` is constant
across all vertices. -/
theorem weightedLaplacian_mulVec_eq_zero_iff {A : Matrix ι ι ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Preconnected) (v : ι → ℝ) :
    weightedLaplacian A *ᵥ v = 0 ↔ ∀ i j, v i = v j := by
  have hiff := (posSemidef_weightedLaplacian hA).dotProduct_mulVec_zero_iff (x := v)
  rw [star_trivial] at hiff
  rw [← hiff, dotProduct_weightedLaplacian_mulVec_eq_zero_iff hA hconn]

end LaplacianProperties

end FintypeGraph

end WeightedGraph

/-! ### 3. Leader-Pinned Laplacian Matrix and Positive Definiteness -/

section PinnedLaplacian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **leader-pinned Laplacian matrix** `L + diag(β)` associated with weighted adjacency matrix
`A : Matrix ι ι ℝ` and leader-pinning weights `β : ι → ℝ`. -/
def pinnedLaplacian (A : Matrix ι ι ℝ) (β : ι → ℝ) : Matrix ι ι ℝ :=
  weightedLaplacian A + Matrix.diagonal β

theorem pinnedLaplacian_def (A : Matrix ι ι ℝ) (β : ι → ℝ) :
    pinnedLaplacian A β = weightedLaplacian A + Matrix.diagonal β := by rfl

@[simp, grind =]
theorem pinnedLaplacian_apply_same (A : Matrix ι ι ℝ) (β : ι → ℝ) (i : ι) :
    pinnedLaplacian A β i i = weightedDegree A i - A i i + β i := by
  rw [pinnedLaplacian_def, Matrix.add_apply, weightedLaplacian_apply_same,
    Matrix.diagonal_apply_eq]

@[simp, grind =]
theorem pinnedLaplacian_apply_of_ne (A : Matrix ι ι ℝ) (β : ι → ℝ) {i j : ι} (h : i ≠ j) :
    pinnedLaplacian A β i j = -A i j := by
  rw [pinnedLaplacian_def, Matrix.add_apply, weightedLaplacian_apply_of_ne A h,
    Matrix.diagonal_apply_ne _ h, add_zero]

theorem pinnedLaplacian_apply (A : Matrix ι ι ℝ) (β : ι → ℝ) (i j : ι) :
    pinnedLaplacian A β i j =
      (if i = j then weightedDegree A i + β i else 0) - A i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp [sub_add_eq_add_sub]
  · simp [hij]

/-- Symmetry of `pinnedLaplacian A β` for an undirected weighted adjacency matrix `A`. -/
theorem isSymm_pinnedLaplacian {A : Matrix ι ι ℝ} (hA : IsUndirectedWeightedAdj A) (β : ι → ℝ) :
    (pinnedLaplacian A β).IsSymm :=
  (isSymm_weightedLaplacian hA).add (Matrix.isSymm_diagonal β)

/-- Quadratic form of the leader-pinned Laplacian `L + diag(β)`. -/
theorem dotProduct_pinnedLaplacian_mulVec {A : Matrix ι ι ℝ} (hA : IsUndirectedWeightedAdj A)
    (β : ι → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (pinnedLaplacian A β *ᵥ v) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, A i j * (v i - v j) ^ 2) + ∑ i, β i * v i ^ 2 := by
  rw [pinnedLaplacian_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_weightedLaplacian_mulVec hA]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When `A` is an undirected weighted adjacency matrix and `β ≥ 0` pointwise, `pinnedLaplacian A β`
is positive semidefinite. -/
theorem posSemidef_pinnedLaplacian {A : Matrix ι ι ℝ} (hA : IsUndirectedWeightedAdj A)
    {β : ι → ℝ} (hβ_nonneg : ∀ i, 0 ≤ β i) :
    (pinnedLaplacian A β).PosSemidef :=
  (posSemidef_weightedLaplacian hA).add (Matrix.PosSemidef.diagonal hβ_nonneg)

omit [DecidableEq ι] in
/-- On a connected undirected weighted graph with nonnegative pinning weights `β ≥ 0` and at least
one positively pinned follower `β i₀ > 0`, every follower has strictly positive effective local
degree plus pinning weight `0 < weightedDegree A i + β i`. -/
theorem weightedDegree_add_pinning_pos {A : Matrix ι ι ℝ} {β : ι → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀) (i : ι) :
    0 < weightedDegree A i + β i := by
  classical
  obtain ⟨i₀, hi₀⟩ := hβ_pos
  rcases eq_or_ne i i₀ with rfl | hne
  · linarith [weightedDegree_nonneg hA i]
  · obtain ⟨w⟩ := hconn.preconnected i i₀
    cases w with
    | nil => exact (hne rfl).elim
    | @cons _ j _ hadj _ =>
      have hAij : 0 < A i j := hA.adj_supportGraph_iff.mp hadj
      have hle : A i j ≤ weightedDegree A i := by
        rw [weightedDegree_def]
        exact Finset.single_le_sum (fun k _ ↦ hA.2.2 i k) (Finset.mem_univ j)
      linarith [hβ_nonneg i]

/-- **Positive definiteness of the pinned Laplacian**: if `supportGraph A` is connected, `β ≥ 0`
pointwise, and at least one vertex has `0 < β i₀`, then `pinnedLaplacian A β` is positive
definite. -/
theorem posDef_pinnedLaplacian {A : Matrix ι ι ℝ} {β : ι → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀) :
    (pinnedLaplacian A β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_pinnedLaplacian hA β
  · rw [star_trivial, dotProduct_pinnedLaplacian_mulVec hA]
    have hL_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, A i j * (v i - v j) ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hA.2.2 i j) (sq_nonneg _))
    have hβ_nn : 0 ≤ ∑ i, β i * v i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ_nonneg i) (sq_nonneg _)
    refine lt_of_le_of_ne (add_nonneg hL_nn hβ_nn) fun h0 ↦ hv ?_
    have h0' := h0.symm
    have hL0 : v ⬝ᵥ (weightedLaplacian A *ᵥ v) = 0 := by
      rw [dotProduct_weightedLaplacian_mulVec hA]; linarith
    have hβ0 : ∑ i, β i * v i ^ 2 = 0 := by linarith
    have hconst : ∀ i j, v i = v j :=
      (dotProduct_weightedLaplacian_mulVec_eq_zero_iff hA hconn.preconnected v).mp hL0
    obtain ⟨i₀, hi₀⟩ := hβ_pos
    have hterm0 : ∀ i ∈ Finset.univ, β i * v i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hβ_nonneg i) (sq_nonneg _)).mp hβ0
    have hvi0 : v i₀ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 i₀ (Finset.mem_univ i₀))).resolve_left hi₀.ne')
    ext i
    exact (hconst i i₀).trans hvi0

/-- Under connected pinned graph hypotheses, `pinnedLaplacian A β` is invertible (`IsUnit`). -/
theorem isUnit_pinnedLaplacian {A : Matrix ι ι ℝ} {β : ι → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀) :
    IsUnit (pinnedLaplacian A β) :=
  (posDef_pinnedLaplacian hA hconn hβ_nonneg hβ_pos).isUnit

/-- Under connected pinned graph hypotheses, `pinnedLaplacian A β` has strictly positive
determinant. -/
theorem det_pinnedLaplacian_pos {A : Matrix ι ι ℝ} {β : ι → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀) :
    0 < (pinnedLaplacian A β).det :=
  (posDef_pinnedLaplacian hA hconn hβ_nonneg hβ_pos).det_pos

/-- Under connected pinned graph hypotheses, the Kronecker product
`pinnedLaplacian A β ⊗ₖ (1 : Matrix κ κ ℝ)` is positive definite. -/
theorem posDef_pinnedLaplacian_kronecker_one {κ : Type*} [DecidableEq κ]
    {A : Matrix ι ι ℝ} {β : ι → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀) :
    (pinnedLaplacian A β ⊗ₖ (1 : Matrix κ κ ℝ)).PosDef := by
  have h1 : ((1 : Matrix κ κ ℝ) ⊗ₖ pinnedLaplacian A β).PosDef :=
    (posDef_pinnedLaplacian hA hconn hβ_nonneg hβ_pos).one_kronecker
  have heq : pinnedLaplacian A β ⊗ₖ (1 : Matrix κ κ ℝ) =
      ((1 : Matrix κ κ ℝ) ⊗ₖ pinnedLaplacian A β).submatrix
        (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    simp [Matrix.submatrix_apply, mul_comm]
  rw [heq]
  exact h1.submatrix (Equiv.prodComm ι κ).injective

/-- Under connected pinned graph hypotheses, the Kronecker product
`pinnedLaplacian A β ⊗ₖ (1 : Matrix κ κ ℝ)` is invertible (`IsUnit`). -/
theorem isUnit_pinnedLaplacian_kronecker_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {β : ι → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀) :
    IsUnit (pinnedLaplacian A β ⊗ₖ (1 : Matrix κ κ ℝ)) :=
  (posDef_pinnedLaplacian_kronecker_one hA hconn hβ_nonneg hβ_pos).isUnit

end PinnedLaplacian

end Papers.arxiv_2509_18022
