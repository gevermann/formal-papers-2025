/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Vijay, Kartik A. Pant, Minhyun Cho,
   Inseok Hwang, "A Dynamically Weighted ADMM Framework for Byzantine Resilience",
   arXiv:2508.11572 (v1), https://arxiv.org/abs/2508.11572, DOI:
   https://doi.org/10.1109/LCSYS.2025.3635522. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Convex.Differentiability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Formulation and Algorithm Definitions for Dynamically Weighted ADMM

This module formalizes the network model, Frobenius matrix-weighted energy, Byzantine threat
model, distributed consensus optimization problem, standing assumptions, and dynamically weighted
alternating direction method of multipliers (DW-ADMM) from Vijay, Pant, Cho, and Hwang,
"A Dynamically Weighted ADMM Framework for Byzantine Resilience" (`arXiv:2508.11572v1`).

## Main declarations

- **Dynamic graph Laplacians**: `DynamicEdgeWeights`, `weightedAdjMatrix`, `weightedDeg`,
  `weightedDegMatrix`, `signedLaplacian`, `signlessLaplacian`, `unitEdgeWeights`,
  `signedLaplacian_add_signlessLaplacian`, `posSemidef_signedLaplacian`,
  `posSemidef_signlessLaplacian`.
- **Frobenius matrix-weighted energy**: `matEnergy`, `matWeightedNorm`,
  `frobenius_inner_mul_left_of_isSymm`, `inner_sub_mul_sub_eq`,
  `smul_frobenius_norm_sq_le_matEnergy`.
- **Byzantine threat model & optimization**: `ByzantineModel`, `rowVec`, `matrixOfRows`,
  `collectiveObj`, `collectiveGrad`, `IsConsensual`, `IsOptimalConsensual`,
  `IsNonBipartiteGraph`, `IsHonestSubgraphConnected`, `HasBoundedOptimalSolution`,
  `IsConvexSmoothLocalObj`.
- **DW-ADMM algorithm & dynamic weight rule**: `DWADMMTraj`, `IsValidByzantineTrajectory`,
  `IsNodeLevelDWADMM`, `IsMatrixLevelDWADMM`, `isNodeLevelDWADMM_iff_isMatrixLevelDWADMM`,
  `prevCumUpdate`, `cumUpdate`, `IsLaplacianUpdateRule`, `trustWeight`, `dynamicEdgeWeight`,
  `hadamardSq`, `IsCumDeviationSeq`.

## Source correspondence

Corresponds to `sections/3_problem_formulation.tex`,
`sections/4_proposed_alg.tex`,
`sections/5_boundedness_result.tex` (`\label{as:non_bipartite}`,
`\label{as:honest_nodes}`, `\label{as:solution_set}`, `\label{as:convex_cont_diff}`), and
`sections/6_sim_results.tex`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2508_11572

/-! ### 1. Dynamically Weighted Graph Model and Laplacians -/

section NetworkModel

variable {V : Type*}

/-- Time-varying symmetric nonnegative edge weights on an undirected simple graph `G` without
self-loops (`a^k_{ij} \ge 0`, `a^k_{ii} = 0`, `a^k_{ij} = 0` off edges, and `a^k_{ij} = a^k_{ji}`).
-/
@[ext]
structure DynamicEdgeWeights (G : SimpleGraph V) where
  /-- Time-varying edge weight `a^k_{ij}` at iteration `k`. -/
  weight : ℕ → V → V → ℝ
  /-- Edge weights are nonnegative at every iteration. -/
  nonneg : ∀ k i j, 0 ≤ weight k i j
  /-- Self-loops carry zero weight. -/
  diag_zero : ∀ k i, weight k i i = 0
  /-- Non-adjacent vertex pairs carry zero weight. -/
  support_adj : ∀ k i j, ¬G.Adj i j → weight k i j = 0
  /-- Edge weights are symmetric (`a^k_{ij} = a^k_{ji}`). -/
  symm : ∀ k i j, weight k i j = weight k j i

/-- The time-varying weighted adjacency matrix `A^k = [a^k_{ij}]` at iteration `k`. -/
def weightedAdjMatrix {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) : Matrix V V ℝ :=
  Matrix.of (w.weight k)

/-- Definitional entry formula for `weightedAdjMatrix`. -/
@[simp, grind =]
theorem weightedAdjMatrix_apply {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) (i j : V) :
    weightedAdjMatrix w k i j = w.weight k i j := by
  unfold weightedAdjMatrix
  rfl

/-- Symmetry of `weightedAdjMatrix`. -/
theorem isSymm_weightedAdjMatrix {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    (weightedAdjMatrix w k).IsSymm := by
  ext i j
  exact w.symm k j i

variable [Fintype V]

/-- The time-varying weighted degree `d^k_{ii} = \sum_j a^k_{ij}` of node `i` at iteration `k`. -/
def weightedDeg {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) (i : V) : ℝ :=
  ∑ j : V, w.weight k i j

/-- Definitional expansion of `weightedDeg`. -/
theorem weightedDeg_def {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) (i : V) :
    weightedDeg w k i = ∑ j : V, w.weight k i j := by
  unfold weightedDeg
  rfl

/-- Nonnegativity of the time-varying weighted degree `d^k_{ii}`. -/
theorem weightedDeg_nonneg {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) (i : V) :
    0 ≤ weightedDeg w k i :=
  Finset.sum_nonneg fun j _ ↦ w.nonneg k i j

variable [DecidableEq V]

/-- The time-varying diagonal degree matrix `D^k` at iteration `k`. -/
def weightedDegMatrix {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) : Matrix V V ℝ :=
  Matrix.diagonal (weightedDeg w k)

/-- Diagonal entry of `weightedDegMatrix`. -/
@[simp, grind =]
theorem weightedDegMatrix_apply_eq {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) (i : V) :
    weightedDegMatrix w k i i = weightedDeg w k i := by
  simp [weightedDegMatrix]

/-- Off-diagonal entry of `weightedDegMatrix`. -/
@[simp, grind =]
theorem weightedDegMatrix_apply_ne {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ)
    {i j : V} (hij : i ≠ j) :
    weightedDegMatrix w k i j = 0 := by
  simp [weightedDegMatrix, hij]

/-- The time-varying signed Laplacian matrix `L_-^k = D^k - A^k` at iteration `k`. -/
def signedLaplacian {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) : Matrix V V ℝ :=
  weightedDegMatrix w k - weightedAdjMatrix w k

/-- Definitional expansion of `signedLaplacian`. -/
theorem signedLaplacian_def {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    signedLaplacian w k = weightedDegMatrix w k - weightedAdjMatrix w k := by
  unfold signedLaplacian
  rfl

/-- The time-varying unsigned (signless) Laplacian matrix `L_+^k = D^k + A^k` at iteration `k`. -/
def signlessLaplacian {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) : Matrix V V ℝ :=
  weightedDegMatrix w k + weightedAdjMatrix w k

/-- Definitional expansion of `signlessLaplacian`. -/
theorem signlessLaplacian_def {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    signlessLaplacian w k = weightedDegMatrix w k + weightedAdjMatrix w k := by
  unfold signlessLaplacian
  rfl

/-- Fundamental Laplacian decomposition `L_-^k + L_+^k = 2 D^k`. -/
theorem signedLaplacian_add_signlessLaplacian {G : SimpleGraph V} (w : DynamicEdgeWeights G)
    (k : ℕ) :
    signedLaplacian w k + signlessLaplacian w k = (2 : ℝ) • weightedDegMatrix w k := by
  rw [signedLaplacian_def, signlessLaplacian_def, two_smul]
  abel

/-- Symmetry of `weightedDegMatrix`. -/
theorem isSymm_weightedDegMatrix {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    (weightedDegMatrix w k).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Symmetry of `signedLaplacian`. -/
theorem isSymm_signedLaplacian {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    (signedLaplacian w k).IsSymm :=
  (isSymm_weightedDegMatrix w k).sub (isSymm_weightedAdjMatrix w k)

/-- Symmetry of `signlessLaplacian`. -/
theorem isSymm_signlessLaplacian {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    (signlessLaplacian w k).IsSymm :=
  (isSymm_weightedDegMatrix w k).add (isSymm_weightedAdjMatrix w k)

/-- The all-ones vector `1 : V → ℝ` lies in the kernel of `signedLaplacian w k`. -/
theorem signedLaplacian_mulVec_one {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    signedLaplacian w k *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [signedLaplacian_def, weightedDegMatrix, weightedDeg_def, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply]

/-- Quadratic form of the time-varying signed Laplacian:
`v ⬝ᵥ (L_-^k *ᵥ v) = (∑ i, ∑ j, a^k_{ij} (v_i - v_j)^2) / 2`. -/
theorem dotProduct_signedLaplacian_mulVec {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ)
    (v : V → ℝ) :
    v ⬝ᵥ (signedLaplacian w k *ᵥ v) =
      (∑ i : V, ∑ j : V, w.weight k i j * (v i - v j) ^ 2) / 2 := by
  have hdeg : v ⬝ᵥ (weightedDegMatrix w k *ᵥ v) =
      ∑ i : V, ∑ j : V, w.weight k i j * v i ^ 2 := by
    simp only [weightedDegMatrix, weightedDeg_def, dotProduct, Matrix.mulVec_diagonal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hadj : v ⬝ᵥ (weightedAdjMatrix w k *ᵥ v) =
      ∑ i : V, ∑ j : V, w.weight k i j * (v i * v j) := by
    simp only [weightedAdjMatrix, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [signedLaplacian_def, Matrix.sub_mulVec, dotProduct_sub, hdeg, hadj]
  have hswap : ∑ i : V, ∑ j : V, w.weight k i j * v j ^ 2 =
      ∑ i : V, ∑ j : V, w.weight k i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [w.symm k j i]
  have hcomb : ∑ i : V, ∑ j : V, w.weight k i j * (v i - v j) ^ 2 =
      (∑ i : V, ∑ j : V, w.weight k i j * v i ^ 2) +
      (∑ i : V, ∑ j : V, w.weight k i j * v j ^ 2) -
      2 * (∑ i : V, ∑ j : V, w.weight k i j * (v i * v j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- The time-varying signed Laplacian `L_-^k` is positive semidefinite. -/
theorem posSemidef_signedLaplacian {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    (signedLaplacian w k).PosSemidef := by
  have hherm : (signedLaplacian w k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_signedLaplacian w k
  refine .of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  rw [star_trivial, dotProduct_signedLaplacian_mulVec]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (w.nonneg k i j) (sq_nonneg _)) two_pos.le

/-- Quadratic form of the time-varying signless Laplacian:
`v ⬝ᵥ (L_+^k *ᵥ v) = (∑ i, ∑ j, a^k_{ij} (v_i + v_j)^2) / 2`. -/
theorem dotProduct_signlessLaplacian_mulVec {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ)
    (v : V → ℝ) :
    v ⬝ᵥ (signlessLaplacian w k *ᵥ v) =
      (∑ i : V, ∑ j : V, w.weight k i j * (v i + v j) ^ 2) / 2 := by
  have hdeg : v ⬝ᵥ (weightedDegMatrix w k *ᵥ v) =
      ∑ i : V, ∑ j : V, w.weight k i j * v i ^ 2 := by
    simp only [weightedDegMatrix, weightedDeg_def, dotProduct, Matrix.mulVec_diagonal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hadj : v ⬝ᵥ (weightedAdjMatrix w k *ᵥ v) =
      ∑ i : V, ∑ j : V, w.weight k i j * (v i * v j) := by
    simp only [weightedAdjMatrix, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [signlessLaplacian_def, Matrix.add_mulVec, dotProduct_add, hdeg, hadj]
  have hswap : ∑ i : V, ∑ j : V, w.weight k i j * v j ^ 2 =
      ∑ i : V, ∑ j : V, w.weight k i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [w.symm k j i]
  have hcomb : ∑ i : V, ∑ j : V, w.weight k i j * (v i + v j) ^ 2 =
      (∑ i : V, ∑ j : V, w.weight k i j * v i ^ 2) +
      (∑ i : V, ∑ j : V, w.weight k i j * v j ^ 2) +
      2 * (∑ i : V, ∑ j : V, w.weight k i j * (v i * v j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- The time-varying signless Laplacian `L_+^k` is positive semidefinite. -/
theorem posSemidef_signlessLaplacian {G : SimpleGraph V} (w : DynamicEdgeWeights G) (k : ℕ) :
    (signlessLaplacian w k).PosSemidef := by
  have hherm : (signlessLaplacian w k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_signlessLaplacian w k
  refine .of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  rw [star_trivial, dotProduct_signlessLaplacian_mulVec]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (w.nonneg k i j) (sq_nonneg _)) two_pos.le

/-- Constant unit edge weights (`1` on edges of `G`, `0` elsewhere), recovering the unweighted
graph Laplacians `L_-^0` and `L_+^0`. -/
def unitEdgeWeights (G : SimpleGraph V) [DecidableRel G.Adj] : DynamicEdgeWeights G where
  weight _ i j := if G.Adj i j then 1 else 0
  nonneg _ i j := by split_ifs <;> norm_num
  diag_zero _ i := by simp
  support_adj _ i j hij := ite_eq_right fun h ↦ absurd h hij
  symm _ i j := by simp [G.adj_comm]

/-- Under `unitEdgeWeights`, `signedLaplacian` coincides with `G.lapMatrix ℝ`. -/
theorem signedLaplacian_unitEdgeWeights (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    signedLaplacian (unitEdgeWeights G) k = G.lapMatrix ℝ := by
  ext i j
  rw [signedLaplacian_def, SimpleGraph.lapMatrix, Matrix.sub_apply, Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    simp [unitEdgeWeights, weightedDeg_def, SimpleGraph.degMatrix,
      SimpleGraph.degree_eq_sum_if_adj]
  · simp [hij, unitEdgeWeights, SimpleGraph.degMatrix]

/-- Under `unitEdgeWeights`, `signlessLaplacian` coincides with `G.signlessLapMatrix ℝ`. -/
theorem signlessLaplacian_unitEdgeWeights (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    signlessLaplacian (unitEdgeWeights G) k = G.signlessLapMatrix ℝ := by
  ext i j
  rw [signlessLaplacian_def, Matrix.add_apply]
  by_cases hij : i = j
  · subst hij
    simp [unitEdgeWeights, weightedDeg_def, SimpleGraph.degree_eq_sum_if_adj]
  · simp [hij, unitEdgeWeights]

end NetworkModel

/-! ### 2. Frobenius Inner Product and Matrix-Weighted Energy -/

section MatrixWeightedEnergy

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Matrix-weighted squared seminorm `‖A‖_M^2 = ⟪A, M * A⟫_ℝ` for `M ∈ ℝ^{V × V}` and
`A ∈ ℝ^{V × n}`. -/
noncomputable def matEnergy (M : Matrix V V ℝ) (A : Matrix V (Fin n) ℝ) : ℝ :=
  ⟪A, M * A⟫_ℝ

/-- Definitional expansion of `matEnergy`. -/
theorem matEnergy_def (M : Matrix V V ℝ) (A : Matrix V (Fin n) ℝ) :
    matEnergy M A = ⟪A, M * A⟫_ℝ := by
  unfold matEnergy
  rfl

/-- Matrix-weighted seminorm `‖A‖_M = √⟪A, M * A⟫_ℝ`. -/
noncomputable def matWeightedNorm (M : Matrix V V ℝ) (A : Matrix V (Fin n) ℝ) : ℝ :=
  Real.sqrt (matEnergy M A)

/-- Definitional expansion of `matWeightedNorm`. -/
theorem matWeightedNorm_def (M : Matrix V V ℝ) (A : Matrix V (Fin n) ℝ) :
    matWeightedNorm M A = Real.sqrt (matEnergy M A) := by
  unfold matWeightedNorm
  rfl

/-- Adjoint property of symmetric matrices under the Frobenius inner product:
`⟪M * A, B⟫_ℝ = ⟪A, M * B⟫_ℝ`. -/
theorem frobenius_inner_mul_left_of_isSymm {M : Matrix V V ℝ} (hM : M.IsSymm)
    (A B : Matrix V (Fin n) ℝ) :
    ⟪M * A, B⟫_ℝ = ⟪A, M * B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ i : V, ∑ r : Fin n, ∑ l : V, M i l * A l r * B i r
      = ∑ r : Fin n, ∑ i : V, ∑ l : V, M i l * A l r * B i r := Finset.sum_comm
    _ = ∑ r : Fin n, ∑ l : V, ∑ i : V, M i l * A l r * B i r :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r : Fin n, ∑ l : V, ∑ i : V, A l r * (M l i * B i r) := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym : M i l = M l i := congrFun (congrFun hM l) i
        rw [hsym]
        ring
    _ = ∑ l : V, ∑ r : Fin n, ∑ i : V, A l r * (M l i * B i r) := Finset.sum_comm

/-- Symmetry of the bilinear form `(A, B) ↦ ⟪A, M * B⟫_ℝ` for symmetric `M`. -/
theorem frobenius_inner_mul_comm_of_isSymm {M : Matrix V V ℝ} (hM : M.IsSymm)
    (A B : Matrix V (Fin n) ℝ) :
    ⟪A, M * B⟫_ℝ = ⟪B, M * A⟫_ℝ := by
  rw [← frobenius_inner_mul_left_of_isSymm hM, real_inner_comm]

/-- Nonnegativity of `matEnergy M A` when `M` is positive semidefinite. -/
theorem matEnergy_nonneg {M : Matrix V V ℝ} (hM : M.PosSemidef) (A : Matrix V (Fin n) ℝ) :
    0 ≤ matEnergy M A := by
  rw [matEnergy_def, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hcol := hM.dotProduct_mulVec_nonneg fun i ↦ A i r
  rw [star_trivial] at hcol
  simpa only [dotProduct, Matrix.mulVec, Matrix.mul_apply] using hcol

/-- Expansion of `matEnergy M (A - B)` for symmetric `M`. -/
theorem matEnergy_sub_eq {M : Matrix V V ℝ} (hM : M.IsSymm) (A B : Matrix V (Fin n) ℝ) :
    matEnergy M (A - B) = matEnergy M A - 2 * ⟪A, M * B⟫_ℝ + matEnergy M B := by
  rw [matEnergy_def, matEnergy_def, matEnergy_def, Matrix.mul_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, frobenius_inner_mul_comm_of_isSymm hM B A]
  ring

/-- Three-point cosine identity used in the ADMM Lyapunov descent step:
`⟪A - C, M * (B - A)⟫_ℝ = (‖B - C‖_M^2 - ‖A - C‖_M^2 - ‖B - A‖_M^2) / 2`. -/
theorem inner_sub_mul_sub_eq {M : Matrix V V ℝ} (hM : M.IsSymm)
    (A B C : Matrix V (Fin n) ℝ) :
    ⟪A - C, M * (B - A)⟫_ℝ =
      (matEnergy M (B - C) - matEnergy M (A - C) - matEnergy M (B - A)) / 2 := by
  have hBC : B - C = (A - C) + (B - A) := by abel
  rw [hBC, matEnergy_def, Matrix.mul_add, inner_add_left, inner_add_right, inner_add_right,
    frobenius_inner_mul_comm_of_isSymm hM (B - A) (A - C), matEnergy_def, matEnergy_def]
  ring

/-- Monotonicity of `matEnergy` with respect to Loewner order `M₁ ≤ M₂`. -/
theorem matEnergy_le_of_sub_posSemidef {M₁ M₂ : Matrix V V ℝ}
    (hdiff : (M₂ - M₁).PosSemidef) (A : Matrix V (Fin n) ℝ) :
    matEnergy M₁ A ≤ matEnergy M₂ A := by
  have hnn : 0 ≤ matEnergy (M₂ - M₁) A := matEnergy_nonneg hdiff A
  rw [matEnergy_def, Matrix.sub_mul, inner_sub_right] at hnn
  linarith [matEnergy_def M₁ A, matEnergy_def M₂ A]

variable [DecidableEq V]

/-- Spectral lower bound: if `M - c • I` is positive semidefinite, then
`c * ‖A‖_F^2 ≤ ‖A‖_M^2`. -/
theorem smul_frobenius_norm_sq_le_matEnergy {M : Matrix V V ℝ} {c : ℝ}
    (hc : (M - c • (1 : Matrix V V ℝ)).PosSemidef) (A : Matrix V (Fin n) ℝ) :
    c * ‖A‖ ^ 2 ≤ matEnergy M A := by
  have hle := matEnergy_le_of_sub_posSemidef hc A
  rw [matEnergy_def, Matrix.smul_mul, Matrix.one_mul] at hle
  rw [← real_inner_self_eq_norm_sq]
  have hsmul : ⟪A, c • A⟫_ℝ = c * ⟪A, A⟫_ℝ := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  linarith

end MatrixWeightedEnergy

/-! ### 3. Byzantine Threat Model, Distributed Optimization, and Assumptions 1–4 -/

section DistributedOptimization

variable {V : Type*} {n : ℕ}

/-- Partition of network vertices into Byzantine nodes `ℬ` and honest nodes `ℛ = 𝒱 \ ℬ`. -/
@[ext]
structure ByzantineModel (V : Type*) where
  /-- Subset `ℬ ⊆ 𝒱` of Byzantine (faulty or adversarial) nodes. -/
  byzantine : Finset V

/-- The set `ℛ = 𝒱 \ ℬ` of honest (unaffected) nodes. -/
@[expose] def ByzantineModel.honest (m : ByzantineModel V) : Set V :=
  {i : V | i ∉ m.byzantine}

/-- Membership characterization for `ByzantineModel.honest`. -/
@[simp, grind =]
theorem ByzantineModel.mem_honest_iff (m : ByzantineModel V) (i : V) :
    i ∈ m.honest ↔ i ∉ m.byzantine :=
  Iff.rfl

/-- `Fintype` instance on the honest node subtype `m.honest`. -/
instance ByzantineModel.instFintypeHonest [Fintype V] [DecidableEq V] (m : ByzantineModel V) :
    Fintype m.honest :=
  Subtype.fintype (fun i : V ↦ i ∉ m.byzantine)

/-- Extract row `i` of a network iterate matrix `X ∈ ℝ^{V × n}` as a Euclidean vector in `ℝ^n`. -/
noncomputable def rowVec (X : Matrix V (Fin n) ℝ) (i : V) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (X i)

/-- Entry access for `rowVec`. -/
@[simp, grind =]
theorem rowVec_ofLp_apply (X : Matrix V (Fin n) ℝ) (i : V) (r : Fin n) :
    (rowVec X i).ofLp r = X i r := by
  unfold rowVec
  rfl

/-- Assemble a family of local vectors `x : V → ℝ^n` into a network matrix `X ∈ ℝ^{V × n}`. -/
noncomputable def matrixOfRows (x : V → EuclideanSpace ℝ (Fin n)) : Matrix V (Fin n) ℝ :=
  Matrix.of fun i r ↦ (x i).ofLp r

/-- Entry access for `matrixOfRows`. -/
@[simp, grind =]
theorem matrixOfRows_apply (x : V → EuclideanSpace ℝ (Fin n)) (i : V) (r : Fin n) :
    matrixOfRows x i r = (x i).ofLp r := by
  unfold matrixOfRows
  rfl

/-- `rowVec` and `matrixOfRows` are mutually inverse. -/
@[simp]
theorem rowVec_matrixOfRows (x : V → EuclideanSpace ℝ (Fin n)) (i : V) :
    rowVec (matrixOfRows x) i = x i := by
  ext r
  simp

/-- `matrixOfRows` and `rowVec` are mutually inverse. -/
@[simp]
theorem matrixOfRows_rowVec (X : Matrix V (Fin n) ℝ) :
    matrixOfRows (rowVec X) = X := by
  ext i r
  simp

/-- The stacked gradient matrix `∇f(X) ∈ ℝ^{V × n}` whose `i`-th row is `∇f_i(x_i)`. -/
noncomputable def collectiveGrad (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Matrix V (Fin n) ℝ) : Matrix V (Fin n) ℝ :=
  Matrix.of fun i r ↦ (gradient (f i) (rowVec X i)).ofLp r

/-- Entry `(i, r)` of `collectiveGrad f X`. -/
@[simp, grind =]
theorem collectiveGrad_apply (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (X : Matrix V (Fin n) ℝ)
    (i : V) (r : Fin n) :
    collectiveGrad f X i r = (gradient (f i) (rowVec X i)).ofLp r := by
  unfold collectiveGrad
  rfl

/-- Row `i` of `collectiveGrad f X` is `gradient (f i) (rowVec X i)`. -/
@[simp, grind =]
theorem rowVec_collectiveGrad (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (X : Matrix V (Fin n) ℝ)
    (i : V) :
    rowVec (collectiveGrad f X) i = gradient (f i) (rowVec X i) := by
  ext r
  simp

/-- Consensus condition: all nodes hold the same local vector `x_1 = x_2 = \dots = x_N`. -/
def IsConsensual (X : Matrix V (Fin n) ℝ) : Prop :=
  ∀ i j : V, rowVec X i = rowVec X j

/-- Definitional expansion of `IsConsensual`. -/
theorem isConsensual_def (X : Matrix V (Fin n) ℝ) :
    IsConsensual X ↔ ∀ i j : V, rowVec X i = rowVec X j :=
  Iff.rfl

/-- Assumption 1 (`\label{as:non_bipartite}`): the underlying network graph `𝒢` is non-bipartite.
-/
def IsNonBipartiteGraph (G : SimpleGraph V) : Prop :=
  ¬G.IsBipartite

/-- Definitional expansion of `IsNonBipartiteGraph`. -/
theorem isNonBipartiteGraph_iff (G : SimpleGraph V) :
    IsNonBipartiteGraph G ↔ ¬G.IsBipartite :=
  Iff.rfl

/-- Assumption 2 (`\label{as:honest_nodes}`): the honest nodes `ℛ ⊆ 𝒱` induce a connected
subgraph of `𝒢`. -/
def IsHonestSubgraphConnected (G : SimpleGraph V) (m : ByzantineModel V) : Prop :=
  (G.induce m.honest).Connected

/-- Definitional expansion of `IsHonestSubgraphConnected`. -/
theorem isHonestSubgraphConnected_iff (G : SimpleGraph V) (m : ByzantineModel V) :
    IsHonestSubgraphConnected G m ↔ (G.induce m.honest).Connected :=
  Iff.rfl

/-- Assumption 4 (`\label{as:convex_cont_diff}`): each local objective `f_i` is convex and
continuously differentiable on `ℝ^n`. -/
def IsConvexSmoothLocalObj (f : V → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i : V, ConvexOn ℝ Set.univ (f i) ∧ ContDiff ℝ 1 (f i)

/-- Definitional expansion of `IsConvexSmoothLocalObj`. -/
theorem isConvexSmoothLocalObj_iff (f : V → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsConvexSmoothLocalObj f ↔ ∀ i : V, ConvexOn ℝ Set.univ (f i) ∧ ContDiff ℝ 1 (f i) :=
  Iff.rfl

variable [Fintype V]

/-- The collective objective function `f(X) = \sum_{i \in 𝒱} f_i(x_i)`. -/
noncomputable def collectiveObj (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Matrix V (Fin n) ℝ) : ℝ :=
  ∑ i : V, f i (rowVec X i)

/-- Definitional expansion of `collectiveObj`. -/
theorem collectiveObj_def (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (X : Matrix V (Fin n) ℝ) :
    collectiveObj f X = ∑ i : V, f i (rowVec X i) := by
  unfold collectiveObj
  rfl

/-- A matrix `X^*` is a consensual optimal solution of the Byzantine-free distributed
optimization problem `\min_{x_1 = \dots = x_N} \sum_i f_i(x_i)`. -/
def IsOptimalConsensual (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (XStar : Matrix V (Fin n) ℝ) :
    Prop :=
  IsConsensual XStar ∧ ∀ X : Matrix V (Fin n) ℝ, IsConsensual X →
    collectiveObj f XStar ≤ collectiveObj f X

/-- Definitional expansion of `IsOptimalConsensual`. -/
theorem isOptimalConsensual_iff (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (XStar : Matrix V (Fin n) ℝ) :
    IsOptimalConsensual f XStar ↔
      IsConsensual XStar ∧ ∀ X : Matrix V (Fin n) ℝ, IsConsensual X →
        collectiveObj f XStar ≤ collectiveObj f X :=
  Iff.rfl

/-- Assumption 3 (`\label{as:solution_set}`): the consensual optimization problem admits at least
one finite optimal solution `X^*`. -/
def HasBoundedOptimalSolution (f : V → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ XStar : Matrix V (Fin n) ℝ, IsOptimalConsensual f XStar

/-- Definitional expansion of `HasBoundedOptimalSolution`. -/
theorem hasBoundedOptimalSolution_iff (f : V → EuclideanSpace ℝ (Fin n) → ℝ) :
    HasBoundedOptimalSolution f ↔ ∃ XStar : Matrix V (Fin n) ℝ, IsOptimalConsensual f XStar :=
  Iff.rfl

/-- Monotonicity of the stacked gradient `collectiveGrad f` under Assumption 4:
`0 ≤ ⟪X - Y, ∇f(X) - ∇f(Y)⟫_ℝ`. -/
theorem collectiveGrad_monotone {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexSmoothLocalObj f) (X Y : Matrix V (Fin n) ℝ) :
    0 ≤ ⟪X - Y, collectiveGrad f X - collectiveGrad f Y⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hconv : ConvexOn ℝ Set.univ (f i) := (hf i).1
  have hcd : ContDiff ℝ 1 (f i) := (hf i).2
  have hdiff : ∀ z : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ (f i) z := fun z ↦
    (hcd.differentiable one_ne_zero).differentiableAt
  have h1 := hconv.inner_gradient_sub_le (hdiff (rowVec X i)) (rowVec Y i)
  have h2 := hconv.inner_gradient_sub_le (hdiff (rowVec Y i)) (rowVec X i)
  rw [real_inner_comm] at h1 h2
  have hmon : 0 ≤ ⟪rowVec X i - rowVec Y i,
      gradient (f i) (rowVec X i) - gradient (f i) (rowVec Y i)⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left, inner_sub_left]
    rw [inner_sub_left] at h1 h2
    linarith
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply,
    rowVec_ofLp_apply] at hmon
  simp only [Matrix.sub_apply, collectiveGrad, Matrix.of_apply]
  refine hmon.trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

/-- First-order optimality of a consensual minimizer `X^*`: the sum of local gradients vanishes,
`\sum_{i \in 𝒱} ∇f_i(x_i^*) = 0`. -/
theorem sum_gradient_eq_zero_of_isOptimalConsensual
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsConvexSmoothLocalObj f)
    {XStar : Matrix V (Fin n) ℝ} (hopt : IsOptimalConsensual f XStar) (i₀ : V) :
    ∑ i : V, gradient (f i) (rowVec XStar i) = 0 := by
  let xStar : EuclideanSpace ℝ (Fin n) := rowVec XStar i₀
  have hrow : ∀ i : V, rowVec XStar i = xStar := fun i ↦ hopt.1 i i₀
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : V, f i x
  have hg_min : IsMinOn g Set.univ xStar := by
    intro x _
    let X : Matrix V (Fin n) ℝ := matrixOfRows fun _ ↦ x
    have hcons : IsConsensual X := fun i j ↦ by simp [X]
    have hle := hopt.2 X hcons
    simp only [g, collectiveObj_def, hrow, X, rowVec_matrixOfRows] at hle ⊢
    exact hle
  have hdiff : ∀ i : V, DifferentiableAt ℝ (f i) xStar := fun i ↦
    ((hf i).2.differentiable one_ne_zero).differentiableAt
  have hg_fderiv : HasFDerivAt g
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∑ i : V, gradient (f i) xStar)) xStar := by
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hdiff i).hasGradientAt.hasFDerivAt
    rw [← map_sum] at hsum
    convert hsum using 1
    ext x
    simp [g]
  have hdual0 := (hg_min.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hg_fderiv
  have hzero : ∑ i : V, gradient (f i) xStar = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      (hdual0.trans (map_zero _).symm)
  simpa only [hrow] using hzero

end DistributedOptimization

/-! ### 4. Dynamically Weighted ADMM Algorithm and Dynamic Edge Weight Rule -/

section DWADMMAlgorithm

variable {V : Type*} {n : ℕ}

/-- Sequence of primal (`X^k`), communicated (`Z^k`), Byzantine error (`E^k`), and dual
(`Λ^k`) iterates generated by DW-ADMM. -/
@[ext]
structure DWADMMTraj (V : Type*) (n : ℕ) where
  /-- Local primal state matrix `X^k ∈ ℝ^{V × n}`. -/
  primal : ℕ → Matrix V (Fin n) ℝ
  /-- Communicated neighbor state matrix `Z^k = X^k + E^k ∈ ℝ^{V × n}`. -/
  received : ℕ → Matrix V (Fin n) ℝ
  /-- Byzantine error injection matrix `E^k ∈ ℝ^{V × n}` (`e^k_i = 0` for honest `i`). -/
  error : ℕ → Matrix V (Fin n) ℝ
  /-- Dual multiplier matrix `Λ^k ∈ ℝ^{V × n}`. -/
  dual : ℕ → Matrix V (Fin n) ℝ

/-- Validity of the Byzantine communication model along a trajectory: `Z^k = X^k + E^k` and
`e^k_i = 0` for every honest node `i ∉ ℬ`. -/
def IsValidByzantineTrajectory (m : ByzantineModel V) (traj : DWADMMTraj V n) : Prop :=
  (∀ k, traj.received k = traj.primal k + traj.error k) ∧
    (∀ k, ∀ i ∉ m.byzantine, rowVec (traj.error k) i = 0)

/-- Definitional expansion of `IsValidByzantineTrajectory`. -/
theorem isValidByzantineTrajectory_iff (m : ByzantineModel V) (traj : DWADMMTraj V n) :
    IsValidByzantineTrajectory m traj ↔
      (∀ k, traj.received k = traj.primal k + traj.error k) ∧
        (∀ k, ∀ i ∉ m.byzantine, rowVec (traj.error k) i = 0) :=
  Iff.rfl

/-- Continuous trust function `g(α, φ) = α / (‖φ‖ + α)` from Section 6. -/
noncomputable def trustWeight (α : ℝ) (phi : Fin n → ℝ) : ℝ :=
  α / (‖WithLp.toLp 2 phi‖ + α)

/-- Definitional expansion of `trustWeight`. -/
theorem trustWeight_def (α : ℝ) (phi : Fin n → ℝ) :
    trustWeight α phi = α / (‖WithLp.toLp 2 phi‖ + α) := by
  unfold trustWeight
  rfl

/-- Thresholded dynamic edge weight rule from Section 6:
`a^k_{ij} = g(α, φ^k_{ij})` if `(i, j) ∈ ℰ` and `g(α, φ^k_{ij}) > τ`, and `0` otherwise. -/
noncomputable def dynamicEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (α τ : ℝ) (Phi : ℕ → Matrix V (Fin n) ℝ) (k : ℕ) (i j : V) : ℝ :=
  if G.Adj i j then
    let w := trustWeight α (Phi k i - Phi k j)
    if τ < w then w else 0
  else 0

/-- Definitional expansion of `dynamicEdgeWeight`. -/
theorem dynamicEdgeWeight_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (α τ : ℝ) (Phi : ℕ → Matrix V (Fin n) ℝ) (k : ℕ) (i j : V) :
    dynamicEdgeWeight G α τ Phi k i j =
      if G.Adj i j then
        let w := trustWeight α (Phi k i - Phi k j)
        if τ < w then w else 0
      else 0 := by
  unfold dynamicEdgeWeight
  rfl

/-- Hadamard (element-wise) square `(Z)^{\circ 2}` of a matrix `Z`. -/
def hadamardSq (Z : Matrix V (Fin n) ℝ) : Matrix V (Fin n) ℝ :=
  Matrix.of fun i r ↦ (Z i r) ^ 2

/-- Entry access for `hadamardSq`. -/
@[simp, grind =]
theorem hadamardSq_apply (Z : Matrix V (Fin n) ℝ) (i : V) (r : Fin n) :
    hadamardSq Z i r = (Z i r) ^ 2 := by
  unfold hadamardSq
  rfl

variable [Fintype V] [DecidableEq V]

/-- Node-level DW-ADMM update equations at every node `i ∈ 𝒱` and iteration `k`:
`∇f_i(x_i^{k+1}) + λ_i^k + 2 d^k_{ii} x_i^{k+1} = d^k_{ii} z_i^k + \sum_j a^k_{ij} z_j^k` and
`λ_i^{k+1} = λ_i^k + d^k_{ii} z_i^{k+1} - \sum_j a^k_{ij} z_j^{k+1}` with `λ_i^0 = 0`. -/
def IsNodeLevelDWADMM {G : SimpleGraph V} (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : DynamicEdgeWeights G) (traj : DWADMMTraj V n) : Prop :=
  (∀ i : V, rowVec (traj.dual 0) i = 0) ∧
    (∀ k : ℕ, ∀ i : V,
      gradient (f i) (rowVec (traj.primal (k + 1)) i) + rowVec (traj.dual k) i +
          (2 * weightedDeg w k i) • rowVec (traj.primal (k + 1)) i =
        weightedDeg w k i • rowVec (traj.received k) i +
          ∑ j : V, w.weight k i j • rowVec (traj.received k) j) ∧
    (∀ k : ℕ, ∀ i : V,
      rowVec (traj.dual (k + 1)) i =
        rowVec (traj.dual k) i + weightedDeg w k i • rowVec (traj.received (k + 1)) i -
          ∑ j : V, w.weight k i j • rowVec (traj.received (k + 1)) j)

/-- Matrix-level DW-ADMM update equations (`\eqref{eq:prop_x_update}`,
`\eqref{eq:prop_lam_update}`):
`∇f(X^{k+1}) + Λ^k + 2 D^k X^{k+1} = L_+^k Z^k` and `Λ^{k+1} = Λ^k + L_-^k Z^{k+1}` with
`Λ^0 = 0`. -/
def IsMatrixLevelDWADMM {G : SimpleGraph V} (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : DynamicEdgeWeights G) (traj : DWADMMTraj V n) : Prop :=
  traj.dual 0 = 0 ∧
    (∀ k : ℕ,
      collectiveGrad f (traj.primal (k + 1)) + traj.dual k +
          (2 : ℝ) • (weightedDegMatrix w k * traj.primal (k + 1)) =
        signlessLaplacian w k * traj.received k) ∧
    (∀ k : ℕ,
      traj.dual (k + 1) = traj.dual k + signedLaplacian w k * traj.received (k + 1))

omit [DecidableEq V] in
/-- Definitional expansion of `IsNodeLevelDWADMM`. -/
theorem isNodeLevelDWADMM_iff {G : SimpleGraph V} (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : DynamicEdgeWeights G) (traj : DWADMMTraj V n) :
    IsNodeLevelDWADMM f w traj ↔
      (∀ i : V, rowVec (traj.dual 0) i = 0) ∧
        (∀ k : ℕ, ∀ i : V,
          gradient (f i) (rowVec (traj.primal (k + 1)) i) + rowVec (traj.dual k) i +
              (2 * weightedDeg w k i) • rowVec (traj.primal (k + 1)) i =
            weightedDeg w k i • rowVec (traj.received k) i +
              ∑ j : V, w.weight k i j • rowVec (traj.received k) j) ∧
        (∀ k : ℕ, ∀ i : V,
          rowVec (traj.dual (k + 1)) i =
            rowVec (traj.dual k) i + weightedDeg w k i • rowVec (traj.received (k + 1)) i -
              ∑ j : V, w.weight k i j • rowVec (traj.received (k + 1)) j) :=
  Iff.rfl

/-- Definitional expansion of `IsMatrixLevelDWADMM`. -/
theorem isMatrixLevelDWADMM_iff {G : SimpleGraph V} (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : DynamicEdgeWeights G) (traj : DWADMMTraj V n) :
    IsMatrixLevelDWADMM f w traj ↔
      traj.dual 0 = 0 ∧
        (∀ k : ℕ,
          collectiveGrad f (traj.primal (k + 1)) + traj.dual k +
              (2 : ℝ) • (weightedDegMatrix w k * traj.primal (k + 1)) =
            signlessLaplacian w k * traj.received k) ∧
        (∀ k : ℕ,
          traj.dual (k + 1) = traj.dual k + signedLaplacian w k * traj.received (k + 1)) :=
  Iff.rfl

/-- Exact equivalence between the node-level DW-ADMM update equations and the matrix-level
DW-ADMM update equations. -/
theorem isNodeLevelDWADMM_iff_isMatrixLevelDWADMM {G : SimpleGraph V}
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (w : DynamicEdgeWeights G) (traj : DWADMMTraj V n) :
    IsNodeLevelDWADMM f w traj ↔ IsMatrixLevelDWADMM f w traj := by
  constructor
  · rintro ⟨h0, hx, hlam⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i r
      exact congrFun (congrArg WithLp.ofLp (h0 i)) r
    · intro k
      ext i r
      have hrow := congrFun (congrArg WithLp.ofLp (hx k i)) r
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, rowVec_ofLp_apply] at hrow
      simp only [collectiveGrad, signlessLaplacian_def, weightedDegMatrix, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, weightedAdjMatrix, Matrix.mul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith
    · intro k
      ext i r
      have hrow := congrFun (congrArg WithLp.ofLp (hlam k i)) r
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        rowVec_ofLp_apply] at hrow
      simp only [signedLaplacian_def, weightedDegMatrix, Matrix.add_apply, Matrix.sub_apply,
        weightedAdjMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith
  · rintro ⟨h0, hx, hlam⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      ext r
      exact congrFun (congrFun h0 i) r
    · intro k i
      ext r
      have hent := congrFun (congrFun (hx k) i) r
      simp only [collectiveGrad, signlessLaplacian_def, weightedDegMatrix, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, weightedAdjMatrix, Matrix.mul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hent
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, rowVec_ofLp_apply]
      linarith
    · intro k i
      ext r
      have hent := congrFun (congrFun (hlam k) i) r
      simp only [signedLaplacian_def, weightedDegMatrix, Matrix.add_apply, Matrix.sub_apply,
        weightedAdjMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hent
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        rowVec_ofLp_apply]
      linarith

/-- Cumulative Laplacian multiplier `M_0^{k-1} = \prod_{j=0}^{k-1} M^j` (`I` when `k = 0`). -/
def prevCumUpdate (M : ℕ → Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | k + 1 => prevCumUpdate M k * M k

/-- Base case `M_0^{-1} = I` for `prevCumUpdate`. -/
@[simp]
theorem prevCumUpdate_zero (M : ℕ → Matrix V V ℝ) : prevCumUpdate M 0 = 1 := by
  simp only [prevCumUpdate]

/-- Recursive step `M_0^k = M_0^{k-1} M^k` for `prevCumUpdate`. -/
@[simp]
theorem prevCumUpdate_succ (M : ℕ → Matrix V V ℝ) (k : ℕ) :
    prevCumUpdate M (k + 1) = prevCumUpdate M k * M k := by
  simp only [prevCumUpdate]

/-- Cumulative Laplacian multiplier `M_0^k = \prod_{j=0}^k M^j`. -/
def cumUpdate (M : ℕ → Matrix V V ℝ) (k : ℕ) : Matrix V V ℝ :=
  prevCumUpdate M (k + 1)

/-- Definitional expansion of `cumUpdate`. -/
theorem cumUpdate_def (M : ℕ → Matrix V V ℝ) (k : ℕ) :
    cumUpdate M k = prevCumUpdate M (k + 1) := by
  unfold cumUpdate
  rfl

/-- Multiplicative Laplacian update law (`\eqref{eq:laplacian_update}`):
`L_-^k = L_-^0 M_0^{k-1}` and `L_+^k = L_+^0 M_0^{k-1}`, so `L_-^{k+1} = L_-^k M^k` and
`L_+^{k+1} = L_+^k M^k`. -/
def IsLaplacianUpdateRule (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : DynamicEdgeWeights G) (M : ℕ → Matrix V V ℝ) : Prop :=
  (∀ k : ℕ, signedLaplacian w k = G.lapMatrix ℝ * prevCumUpdate M k) ∧
    (∀ k : ℕ, signlessLaplacian w k = G.signlessLapMatrix ℝ * prevCumUpdate M k)

/-- Definitional expansion of `IsLaplacianUpdateRule`. -/
theorem isLaplacianUpdateRule_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : DynamicEdgeWeights G) (M : ℕ → Matrix V V ℝ) :
    IsLaplacianUpdateRule G w M ↔
      (∀ k : ℕ, signedLaplacian w k = G.lapMatrix ℝ * prevCumUpdate M k) ∧
        (∀ k : ℕ, signlessLaplacian w k = G.signlessLapMatrix ℝ * prevCumUpdate M k) :=
  Iff.rfl

/-- Stepwise relation `L_-^{k+1} = L_-^k * M^k` implied by `IsLaplacianUpdateRule`. -/
theorem IsLaplacianUpdateRule.signedLaplacian_succ {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : DynamicEdgeWeights G} {M : ℕ → Matrix V V ℝ} (hL : IsLaplacianUpdateRule G w M) (k : ℕ) :
    signedLaplacian w (k + 1) = signedLaplacian w k * M k := by
  rw [(isLaplacianUpdateRule_iff G w M).mp hL |>.1 (k + 1),
    (isLaplacianUpdateRule_iff G w M).mp hL |>.1 k, prevCumUpdate_succ, Matrix.mul_assoc]

/-- Stepwise relation `L_+^{k+1} = L_+^k * M^k` implied by `IsLaplacianUpdateRule`. -/
theorem IsLaplacianUpdateRule.signlessLaplacian_succ {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : DynamicEdgeWeights G} {M : ℕ → Matrix V V ℝ} (hL : IsLaplacianUpdateRule G w M) (k : ℕ) :
    signlessLaplacian w (k + 1) = signlessLaplacian w k * M k := by
  rw [(isLaplacianUpdateRule_iff G w M).mp hL |>.2 (k + 1),
    (isLaplacianUpdateRule_iff G w M).mp hL |>.2 k, prevCumUpdate_succ, Matrix.mul_assoc]

/-- Cumulative unsigned constraint deviation recursion `Φ^{k+1} = Φ^k + L_-^k (Z^k)^{\circ 2}`
from Section 6. -/
def IsCumDeviationSeq {G : SimpleGraph V} (w : DynamicEdgeWeights G)
    (Z : ℕ → Matrix V (Fin n) ℝ) (Phi : ℕ → Matrix V (Fin n) ℝ) : Prop :=
  ∀ k : ℕ, Phi (k + 1) = Phi k + signedLaplacian w k * hadamardSq (Z k)

/-- Definitional expansion of `IsCumDeviationSeq`. -/
theorem isCumDeviationSeq_iff {G : SimpleGraph V} (w : DynamicEdgeWeights G)
    (Z : ℕ → Matrix V (Fin n) ℝ) (Phi : ℕ → Matrix V (Fin n) ℝ) :
    IsCumDeviationSeq w Z Phi ↔
      ∀ k : ℕ, Phi (k + 1) = Phi k + signedLaplacian w k * hadamardSq (Z k) :=
  Iff.rfl

end DWADMMAlgorithm

end Papers.arxiv_2508_11572
