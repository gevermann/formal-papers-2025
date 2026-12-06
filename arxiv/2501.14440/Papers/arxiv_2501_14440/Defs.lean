module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhiraj Patel, Anton Savostianov, Michael T.
   Schaub, "Convergence of gradient based training for linear Graph Neural Networks",
   arXiv:2501.14440 (v1), https://arxiv.org/abs/2501.14440. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Linear Graph Neural Networks, Matrix Operators, and Training Dynamics Definitions

Core architectural, matrix-analytic, and calculus definitions for semi-supervised node regression
with deep linear Graph Neural Networks (GNNs):

1. **Graph shift operators**: `IsGraphShiftOperator` characterizing real matrices sharing the
   off-diagonal sparsity pattern of a simple graph `G`, together with adjacency, self-loop
   adjacency (`selfLoopAdjMatrix`), row/column/symmetric normalized self-loop shift operators
   (`rowNormSelfLoopShift`, `colNormSelfLoopShift`, `symNormSelfLoopShift`), and the graph
   Laplacian.
2. **Linear GNN propagation and overparameterized factorization**: layerwise message-passing
   representations `layerRep`, network map `linearGNN`, prefix/suffix/total weight products
   (`prefixWeightProduct`, `suffixWeightProduct`, `weightProduct`), and non-increasing hidden
   dimension profiles (`IsNonIncreasingHidden`).
3. **Singular values, Moore–Penrose pseudoinverse, and column-space projection**: `IsFullRank`,
   smallest singular value `minSingularValue`, smallest nonzero singular value
   `smallestPosSingularValue`, matrix Moore–Penrose pseudoinverse `matrixMoorePenrose`, and
   column-space orthogonal projection `colSpaceProj`
   (`R * matrixMoorePenrose R = Matrix.colProj R`).
4. **Vectorization, mean-squared loss, calculus gradients, balancedness, and energy**: Euclidean
   vectorization `matrixVecEquiv` and `weightsVecEquiv`, semi-supervised training loss
   `trainingLoss`, optimal value `optimalTrainingLoss`, relative loss `relativeLoss`, genuine
   Riesz/Frobenius partial gradients `partialGradLoss`, continuous-time `IsGradientFlow`,
   discrete-time `gradDescentIter`, initialization rate/radius `initBeta` and `initRadius`,
   layerwise balancedness `IsBalanced`, and weight energy `weightEnergy`.

## Main declarations

- `Papers.arxiv_2501_14440.IsGraphShiftOperator`,
  `Papers.arxiv_2501_14440.selfLoopAdjMatrix`,
  `Papers.arxiv_2501_14440.rowNormSelfLoopShift`,
  `Papers.arxiv_2501_14440.colNormSelfLoopShift`,
  `Papers.arxiv_2501_14440.symNormSelfLoopShift`
- `Papers.arxiv_2501_14440.Weights`, `Papers.arxiv_2501_14440.layerRep`,
  `Papers.arxiv_2501_14440.linearGNN`, `Papers.arxiv_2501_14440.prefixWeightProduct`,
  `Papers.arxiv_2501_14440.suffixWeightProduct`, `Papers.arxiv_2501_14440.weightProduct`,
  `Papers.arxiv_2501_14440.IsNonIncreasingHidden`
- `Papers.arxiv_2501_14440.IsFullRank`, `Papers.arxiv_2501_14440.minSingularValue`,
  `Papers.arxiv_2501_14440.smallestPosSingularValue`,
  `Papers.arxiv_2501_14440.matrixMoorePenrose`, `Papers.arxiv_2501_14440.colSpaceProj`
- `Papers.arxiv_2501_14440.matrixVecEquiv`, `Papers.arxiv_2501_14440.WeightVec`,
  `Papers.arxiv_2501_14440.weightsVecEquiv`, `Papers.arxiv_2501_14440.trainingLoss`,
  `Papers.arxiv_2501_14440.optimalTrainingLoss`, `Papers.arxiv_2501_14440.relativeLoss`,
  `Papers.arxiv_2501_14440.partialGradLoss`, `Papers.arxiv_2501_14440.IsGradientFlow`,
  `Papers.arxiv_2501_14440.gradDescentStep`, `Papers.arxiv_2501_14440.gradDescentIter`,
  `Papers.arxiv_2501_14440.initBeta`, `Papers.arxiv_2501_14440.initRadius`,
  `Papers.arxiv_2501_14440.IsBalanced`, `Papers.arxiv_2501_14440.weightEnergy`,
  `Papers.arxiv_2501_14440.IsMinEnergyFactorization`

## Source correspondence

Corresponds to `A07_paper1.tex` (`arXiv:2501.14440v1`):
- Section 2.1 (lines 171–224): `IsGraphShiftOperator`, `selfLoopAdjMatrix`,
  `rowNormSelfLoopShift`, `colNormSelfLoopShift`, `symNormSelfLoopShift`,
  Definition 2.1 (Eq. 2.1: `Weights`, `layerRep`, `linearGNN`, `weightProduct`),
  Eq. (2.2) (`trainingLoss`, `optimalTrainingLoss`), `IsNonIncreasingHidden`,
  `matrixMoorePenrose`, `colSpaceProj`.
- Section 2.2 (lines 277–340): `IsFullRank`, `minSingularValue`, `smallestPosSingularValue`.
- Section 3:
  `relativeLoss`, `partialGradLoss`, `IsGradientFlow`, `initBeta`, `initRadius`.
- Section 4 (lines 557–568): `IsBalanced`, `weightEnergy`,
  `IsMinEnergyFactorization`.
- Section 5: `gradDescentStep`,
  `gradDescentIter`.
-/

public section

namespace Papers.arxiv_2501_14440

open Matrix SimpleGraph Filter
open scoped InnerProductSpace Topology

/-! ### 1. Graph Shift Operators -/

/-- A real matrix `S : Matrix V V ℝ` is a *graph shift operator* for a simple graph `G` on `V` if
its off-diagonal nonzeros coincide with the adjacency relation of `G`:
`∀ i j, i ≠ j → (S i j ≠ 0 ↔ G.Adj i j)`. -/
def IsGraphShiftOperator {V : Type*} (G : SimpleGraph V) (S : Matrix V V ℝ) : Prop :=
  ∀ i j : V, i ≠ j → (S i j ≠ 0 ↔ G.Adj i j)

/-- Definitional expansion of `IsGraphShiftOperator`. -/
theorem isGraphShiftOperator_def {V : Type*} (G : SimpleGraph V) (S : Matrix V V ℝ) :
    IsGraphShiftOperator G S = ∀ i j : V, i ≠ j → (S i j ≠ 0 ↔ G.Adj i j) := by rfl

@[simp, grind =]
theorem isGraphShiftOperator_iff {V : Type*} {G : SimpleGraph V} {S : Matrix V V ℝ} :
    IsGraphShiftOperator G S ↔ ∀ i j : V, i ≠ j → (S i j ≠ 0 ↔ G.Adj i j) := by rfl

/-- The adjacency matrix `G.adjMatrix ℝ` is a graph shift operator for `G`. -/
theorem isGraphShiftOperator_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphShiftOperator G (G.adjMatrix ℝ) := by
  intro i j _
  simp

/-- Self-loop adjacency matrix `1 + G.adjMatrix ℝ` (`I_n + A`). -/
def selfLoopAdjMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  1 + G.adjMatrix ℝ

/-- Definitional expansion of `selfLoopAdjMatrix`. -/
theorem selfLoopAdjMatrix_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    selfLoopAdjMatrix G = 1 + G.adjMatrix ℝ := by rfl

@[simp, grind =]
theorem selfLoopAdjMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : V) :
    selfLoopAdjMatrix G i j = (1 : Matrix V V ℝ) i j + G.adjMatrix ℝ i j := by rfl

/-- The self-loop adjacency matrix `1 + G.adjMatrix ℝ` is a graph shift operator for `G`. -/
theorem isGraphShiftOperator_selfLoopAdjMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGraphShiftOperator G (selfLoopAdjMatrix G) := by
  intro i j hij
  simp [selfLoopAdjMatrix_apply, Matrix.one_apply_ne hij]

/-- Row-normalized self-loop aggregation operator `D̂⁻¹ (I + A)` where `D̂_{ii} = 1 + deg_G(i)`. -/
noncomputable def rowNormSelfLoopShift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal (fun i : V ↦ ((1 + G.degree i : ℕ) : ℝ)⁻¹) * selfLoopAdjMatrix G

/-- Definitional expansion of `rowNormSelfLoopShift`. -/
theorem rowNormSelfLoopShift_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    rowNormSelfLoopShift G =
      Matrix.diagonal (fun i : V ↦ ((1 + G.degree i : ℕ) : ℝ)⁻¹) * selfLoopAdjMatrix G := by
  rfl

/-- Column-normalized (PageRank-style) self-loop aggregation operator `(I + A) D̂⁻¹`. -/
noncomputable def colNormSelfLoopShift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  selfLoopAdjMatrix G * Matrix.diagonal (fun i : V ↦ ((1 + G.degree i : ℕ) : ℝ)⁻¹)

/-- Definitional expansion of `colNormSelfLoopShift`. -/
theorem colNormSelfLoopShift_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    colNormSelfLoopShift G =
      selfLoopAdjMatrix G * Matrix.diagonal (fun i : V ↦ ((1 + G.degree i : ℕ) : ℝ)⁻¹) := by
  rfl

/-- Kipf–Welling symmetric normalized self-loop shift operator `D̂^{-1/2} (I + A) D̂^{-1/2}`. -/
noncomputable def symNormSelfLoopShift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal (fun i : V ↦ (Real.sqrt ((1 + G.degree i : ℕ) : ℝ))⁻¹) *
    selfLoopAdjMatrix G *
    Matrix.diagonal (fun i : V ↦ (Real.sqrt ((1 + G.degree i : ℕ) : ℝ))⁻¹)

/-- Definitional expansion of `symNormSelfLoopShift`. -/
theorem symNormSelfLoopShift_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    symNormSelfLoopShift G =
      Matrix.diagonal (fun i : V ↦ (Real.sqrt ((1 + G.degree i : ℕ) : ℝ))⁻¹) *
        selfLoopAdjMatrix G *
        Matrix.diagonal (fun i : V ↦ (Real.sqrt ((1 + G.degree i : ℕ) : ℝ))⁻¹) := by
  rfl

/-- `rowNormSelfLoopShift G` is a graph shift operator for `G`. -/
theorem isGraphShiftOperator_rowNormSelfLoopShift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphShiftOperator G (rowNormSelfLoopShift G) := by
  intro i j hij
  rw [rowNormSelfLoopShift_def, Matrix.diagonal_mul]
  have hpos : (0 : ℝ) < ((1 + G.degree i : ℕ) : ℝ) := by positivity
  rw [mul_ne_zero_iff, and_iff_right (inv_ne_zero hpos.ne')]
  exact isGraphShiftOperator_selfLoopAdjMatrix G i j hij

/-- `colNormSelfLoopShift G` is a graph shift operator for `G`. -/
theorem isGraphShiftOperator_colNormSelfLoopShift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphShiftOperator G (colNormSelfLoopShift G) := by
  intro i j hij
  rw [colNormSelfLoopShift_def, Matrix.mul_diagonal]
  have hpos : (0 : ℝ) < ((1 + G.degree j : ℕ) : ℝ) := by positivity
  rw [mul_ne_zero_iff, and_iff_left (inv_ne_zero hpos.ne')]
  exact isGraphShiftOperator_selfLoopAdjMatrix G i j hij

/-- `symNormSelfLoopShift G` is a graph shift operator for `G`. -/
theorem isGraphShiftOperator_symNormSelfLoopShift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphShiftOperator G (symNormSelfLoopShift G) := by
  intro i j hij
  rw [symNormSelfLoopShift_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hi : (0 : ℝ) < Real.sqrt ((1 + G.degree i : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by positivity)
  have hj : (0 : ℝ) < Real.sqrt ((1 + G.degree j : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [mul_ne_zero_iff, and_iff_left (inv_ne_zero hj.ne'),
    mul_ne_zero_iff, and_iff_right (inv_ne_zero hi.ne')]
  exact isGraphShiftOperator_selfLoopAdjMatrix G i j hij

/-- The combinatorial graph Laplacian `G.lapMatrix ℝ` is a graph shift operator for `G`. -/
theorem isGraphShiftOperator_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphShiftOperator G (G.lapMatrix ℝ) := by
  intro i j hij
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hij]

/-! ### 2. Linear Graph Neural Network Architecture and Weight Products -/

/-- Trainable weight collection `(W₁, …, W_{H+1})` for an `H`-layer linear GNN with dimension
profile `d : Fin (H + 2) → ℕ`, where `d 0 = d_x`, `d (Fin.last (H + 1)) = d_y`, and `W ℓ` represents
`W_{ℓ+1} ∈ ℝ^{d_{ℓ+1} × d_ℓ}`. -/
abbrev Weights (H : ℕ) (d : Fin (H + 2) → ℕ) : Type :=
  ∀ ℓ : Fin (H + 1), Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ

/-- Hidden node feature matrix `X_k ∈ ℝ^{d_k × |V|}` at layer `0 ≤ k ≤ H`, defined recursively by
`X_0 = X` and `X_{ℓ+1} = W_{ℓ+1} * X_ℓ * S` (Definition 2.1, Eq. 2.1). -/
def layerRep {V : Type*} [Fintype V] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (S : Matrix V V ℝ) (W : Weights H d) (X : Matrix (Fin (d 0)) V ℝ) :
    ∀ k : Fin (H + 1), Matrix (Fin (d k.castSucc)) V ℝ :=
  Fin.induction X (fun ℓ Xℓ ↦ W ℓ.castSucc * Xℓ * S)

/-- Definitional expansion of `layerRep`. -/
theorem layerRep_def {V : Type*} [Fintype V] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (S : Matrix V V ℝ) (W : Weights H d) (X : Matrix (Fin (d 0)) V ℝ) :
    layerRep S W X = Fin.induction X (fun ℓ Xℓ ↦ W ℓ.castSucc * Xℓ * S) := by rfl

@[simp, grind =]
theorem layerRep_zero {V : Type*} [Fintype V] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (S : Matrix V V ℝ) (W : Weights H d) (X : Matrix (Fin (d 0)) V ℝ) :
    layerRep S W X 0 = X :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem layerRep_succ {V : Type*} [Fintype V] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (S : Matrix V V ℝ) (W : Weights H d) (X : Matrix (Fin (d 0)) V ℝ) (ℓ : Fin H) :
    layerRep S W X ℓ.succ = W ℓ.castSucc * layerRep S W X ℓ.castSucc * S :=
  Fin.induction_succ _ _ ℓ

/-- The `H`-layer linear Graph Neural Network map `f(X, W) = W_{H+1} X_H` (Definition 2.1). -/
def linearGNN {V : Type*} [Fintype V] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (S : Matrix V V ℝ) (W : Weights H d) (X : Matrix (Fin (d 0)) V ℝ) :
    Matrix (Fin (d (Fin.last (H + 1)))) V ℝ :=
  W (Fin.last H) * layerRep S W X (Fin.last H)

/-- Definitional expansion of `linearGNN`. -/
theorem linearGNN_def {V : Type*} [Fintype V] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (S : Matrix V V ℝ) (W : Weights H d) (X : Matrix (Fin (d 0)) V ℝ) :
    linearGNN S W X = W (Fin.last H) * layerRep S W X (Fin.last H) := by rfl

/-- Prefix weight matrix product `W_k ⋯ W_1 ∈ ℝ^{d_k × d_0}` for `0 ≤ k ≤ H + 1`
(`1` at `k = 0`). -/
def prefixWeightProduct {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    ∀ k : Fin (H + 2), Matrix (Fin (d k)) (Fin (d 0)) ℝ :=
  Fin.induction 1 (fun ℓ P ↦ W ℓ * P)

/-- Definitional expansion of `prefixWeightProduct`. -/
theorem prefixWeightProduct_def {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    prefixWeightProduct W = Fin.induction 1 (fun ℓ P ↦ W ℓ * P) := by rfl

@[simp, grind =]
theorem prefixWeightProduct_zero {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    prefixWeightProduct W 0 = 1 :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem prefixWeightProduct_succ {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (ℓ : Fin (H + 1)) :
    prefixWeightProduct W ℓ.succ = W ℓ * prefixWeightProduct W ℓ.castSucc :=
  Fin.induction_succ _ _ ℓ

/-- Total end-to-end weight factorization `W_{[1:H+1]} = W_{H+1} W_H ⋯ W_1 ∈ ℝ^{d_{H+1} × d_0}`. -/
def weightProduct {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ :=
  prefixWeightProduct W (Fin.last (H + 1))

/-- Definitional expansion of `weightProduct`. -/
theorem weightProduct_def {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    weightProduct W = prefixWeightProduct W (Fin.last (H + 1)) := by rfl

/-- Suffix weight matrix product `W_{H+1} ⋯ W_{k+1} ∈ ℝ^{d_{H+1} × d_k}` for `0 ≤ k ≤ H + 1`
(`1` at `k = H + 1`). -/
def suffixWeightProduct {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    ∀ k : Fin (H + 2), Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d k)) ℝ :=
  Fin.reverseInduction 1 (fun ℓ Q ↦ Q * W ℓ)

/-- Definitional expansion of `suffixWeightProduct`. -/
theorem suffixWeightProduct_def {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    suffixWeightProduct W = Fin.reverseInduction 1 (fun ℓ Q ↦ Q * W ℓ) := by rfl

@[simp, grind =]
theorem suffixWeightProduct_last {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    suffixWeightProduct W (Fin.last (H + 1)) = 1 :=
  Fin.reverseInduction_last

@[simp, grind =]
theorem suffixWeightProduct_castSucc {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (ℓ : Fin (H + 1)) :
    suffixWeightProduct W ℓ.castSucc = suffixWeightProduct W ℓ.succ * W ℓ :=
  Fin.reverseInduction_castSucc ℓ

/-- Splitting identity `(W_{H+1} ⋯ W_{k+1}) * (W_k ⋯ W_1) = W_{[1:H+1]}` for `0 ≤ k ≤ H + 1`. -/
theorem suffixWeightProduct_mul_prefixWeightProduct {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : Weights H d) (k : Fin (H + 2)) :
    suffixWeightProduct W k * prefixWeightProduct W k = weightProduct W :=
  Fin.reverseInduction
    (motive := fun j ↦ suffixWeightProduct W j * prefixWeightProduct W j = weightProduct W)
    (by simp [weightProduct_def])
    (fun ℓ ih ↦ by
      rw [suffixWeightProduct_castSucc, Matrix.mul_assoc, ← prefixWeightProduct_succ, ih])
    k

/-- Layer-`ℓ` decomposition `W_{[1:H+1]} = (W_{H+1} ⋯ W_{ℓ+2}) * W_{ℓ+1} * (W_ℓ ⋯ W_1)`. -/
theorem weightProduct_eq_suffix_mul_mul_prefix {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : Weights H d) (ℓ : Fin (H + 1)) :
    weightProduct W =
      suffixWeightProduct W ℓ.succ * W ℓ * prefixWeightProduct W ℓ.castSucc := by
  rw [← suffixWeightProduct_castSucc, suffixWeightProduct_mul_prefixWeightProduct]

@[simp]
theorem suffixWeightProduct_zero {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    suffixWeightProduct W 0 = weightProduct W := by
  simpa using suffixWeightProduct_mul_prefixWeightProduct W 0

/-- Explicit formula `X_k = (W_k ⋯ W_1) * (X * S ^ k)` for hidden layer `k`. -/
theorem layerRep_eq_prefixWeightProduct_mul_pow {V : Type*} [Fintype V] [DecidableEq V]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (S : Matrix V V ℝ) (W : Weights H d)
    (X : Matrix (Fin (d 0)) V ℝ) (k : Fin (H + 1)) :
    layerRep S W X k = prefixWeightProduct W k.castSucc * (X * S ^ (k : ℕ)) := by
  induction k using Fin.induction with
  | zero =>
    rw [layerRep_zero, Fin.val_zero, pow_zero, Matrix.mul_one]
    change X = prefixWeightProduct W 0 * X
    rw [prefixWeightProduct_zero, Matrix.one_mul]
  | succ ℓ ih =>
    rw [layerRep_succ, ih, Fin.val_succ, pow_succ]
    change W ℓ.castSucc * (prefixWeightProduct W ℓ.castSucc.castSucc * (X * S ^ (ℓ : ℕ))) * S =
      (W ℓ.castSucc * prefixWeightProduct W ℓ.castSucc.castSucc) * (X * (S ^ (ℓ : ℕ) * S))
    simp only [Matrix.mul_assoc]

/-- End-to-end linear GNN factorization `f(X, W) = W_{[1:H+1]} * (X * S ^ H)`. -/
theorem linearGNN_eq_weightProduct_mul_pow {V : Type*} [Fintype V] [DecidableEq V]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (S : Matrix V V ℝ) (W : Weights H d)
    (X : Matrix (Fin (d 0)) V ℝ) :
    linearGNN S W X = weightProduct W * (X * S ^ H) := by
  rw [linearGNN_def, layerRep_eq_prefixWeightProduct_mul_pow, Fin.val_last, ← Matrix.mul_assoc,
    ← prefixWeightProduct_succ]
  rfl

/-- Column restriction of the linear GNN output to labeled nodes `ι : L → V`:
`f(X, W)_{*ℐ} = W_{[1:H+1]} * (X * S ^ H)_{*ℐ}`. -/
theorem submatrix_linearGNN {V L : Type*} [Fintype V] [DecidableEq V]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (S : Matrix V V ℝ) (W : Weights H d)
    (X : Matrix (Fin (d 0)) V ℝ) (ι : L → V) :
    (linearGNN S W X).submatrix id ι = weightProduct W * (X * S ^ H).submatrix id ι := by
  rw [linearGNN_eq_weightProduct_mul_pow]
  ext i j
  simp [Matrix.mul_apply]

/-- Standing architecture assumption `d₁ ≥ d₂ ≥ ⋯ ≥ d_{H+1}` (Section 2.1, line 221). -/
def IsNonIncreasingHidden {H : ℕ} (d : Fin (H + 2) → ℕ) : Prop :=
  ∀ ℓ : Fin H, d ℓ.succ.succ ≤ d ℓ.castSucc.succ

/-- Definitional expansion of `IsNonIncreasingHidden`. -/
theorem isNonIncreasingHidden_def {H : ℕ} (d : Fin (H + 2) → ℕ) :
    IsNonIncreasingHidden d = ∀ ℓ : Fin H, d ℓ.succ.succ ≤ d ℓ.castSucc.succ := by rfl

@[simp, grind =]
theorem isNonIncreasingHidden_iff {H : ℕ} {d : Fin (H + 2) → ℕ} :
    IsNonIncreasingHidden d ↔ ∀ ℓ : Fin H, d ℓ.succ.succ ≤ d ℓ.castSucc.succ := by rfl

/-- `IsNonIncreasingHidden d` is equivalent to `d j ≤ d i` for all `1 ≤ i ≤ j ≤ H + 1`. -/
theorem isNonIncreasingHidden_iff_forall_le {H : ℕ} {d : Fin (H + 2) → ℕ} :
    IsNonIncreasingHidden d ↔
      ∀ i j : Fin (H + 2), (1 : ℕ) ≤ i.val → i ≤ j → d j ≤ d i := by
  constructor
  · intro hd i j hi hij
    obtain ⟨k, hk⟩ : ∃ k : ℕ, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
    induction k generalizing j with
    | zero =>
      have hij' : j = i := Fin.ext (by omega)
      subst hij'
      exact le_rfl
    | succ m ih =>
      have hj_lt : j.val < H + 2 := j.isLt
      let jPrev : Fin (H + 2) := ⟨i.val + m, by omega⟩
      have hjPrev_le : i ≤ jPrev := by
        rw [Fin.le_iff_val_le_val]
        dsimp [jPrev]
        omega
      have hjPrev : d jPrev ≤ d i := ih jPrev hjPrev_le rfl
      let ℓ : Fin H := ⟨i.val + m - 1, by omega⟩
      have h1 : ℓ.succ.succ = j := Fin.ext (by simp [ℓ]; omega)
      have h2 : ℓ.castSucc.succ = jPrev := Fin.ext (by simp [ℓ, jPrev]; omega)
      have hstep := hd ℓ
      rw [h1, h2] at hstep
      exact hstep.trans hjPrev
  · intro h ℓ
    exact h ℓ.castSucc.succ ℓ.succ.succ (by simp) (by simp [Fin.le_iff_val_le_val])

/-! ### 3. Full Rank, Singular Values, Moore–Penrose Pseudoinverse, and Column Projection -/

/-- A rectangular matrix `P : Matrix m n ℝ` is *full rank* if `P.rank = min |m| |n|`. -/
def IsFullRank {m n : Type*} [Fintype m] [Fintype n] (P : Matrix m n ℝ) : Prop :=
  P.rank = min (Fintype.card m) (Fintype.card n)

/-- Definitional expansion of `IsFullRank`. -/
theorem isFullRank_def {m n : Type*} [Fintype m] [Fintype n] (P : Matrix m n ℝ) :
    IsFullRank P = (P.rank = min (Fintype.card m) (Fintype.card n)) := by rfl

@[simp, grind =]
theorem isFullRank_iff {m n : Type*} [Fintype m] [Fintype n] {P : Matrix m n ℝ} :
    IsFullRank P ↔ P.rank = min (Fintype.card m) (Fintype.card n) := by rfl

/-- Smallest singular value `σ_min(P) = σ_{min(|m|, |n|)}(P)` of `P : Matrix m n ℝ`
(indexed 0-based at `min |m| |n| - 1`). -/
noncomputable def minSingularValue {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) : ℝ :=
  P.singularValue (min (Fintype.card m) (Fintype.card n) - 1)

/-- Definitional expansion of `minSingularValue`. -/
theorem minSingularValue_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) :
    minSingularValue P = P.singularValue (min (Fintype.card m) (Fintype.card n) - 1) := by rfl

/-- Smallest nonzero singular value `σ_small(R)` of `R : Matrix m n ℝ` (`0` when `R = 0`, and
`R.singularValue (R.rank - 1)` when `R.rank > 0`). -/
noncomputable def smallestPosSingularValue {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (R : Matrix m n ℝ) : ℝ :=
  if R.rank = 0 then 0 else R.singularValue (R.rank - 1)

/-- Definitional expansion of `smallestPosSingularValue`. -/
theorem smallestPosSingularValue_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (R : Matrix m n ℝ) :
    smallestPosSingularValue R = if R.rank = 0 then 0 else R.singularValue (R.rank - 1) := by rfl

/-- Moore–Penrose pseudoinverse `R† : Matrix n m ℝ` of a real matrix `R : Matrix m n ℝ`,
defined via `Matrix.toEuclideanLin.symm R.toEuclideanLin.moorePenroseInverse`. -/
noncomputable def matrixMoorePenrose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) : Matrix n m ℝ :=
  Matrix.toEuclideanLin.symm R.toEuclideanLin.moorePenroseInverse

/-- Definitional expansion of `matrixMoorePenrose`. -/
theorem matrixMoorePenrose_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    matrixMoorePenrose R = Matrix.toEuclideanLin.symm R.toEuclideanLin.moorePenroseInverse := by
  rfl

/-- `toEuclideanLin` of `matrixMoorePenrose R` is `R.toEuclideanLin.moorePenroseInverse`. -/
@[simp]
theorem toEuclideanLin_matrixMoorePenrose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    (matrixMoorePenrose R).toEuclideanLin = R.toEuclideanLin.moorePenroseInverse := by
  rw [matrixMoorePenrose_def, LinearEquiv.apply_symm_apply]

/-- Orthogonal projection matrix `𝒫_R = R * R† : Matrix m m ℝ` onto the column space of `R`
(Section 2.1, line 223). -/
noncomputable def colSpaceProj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) : Matrix m m ℝ :=
  R * matrixMoorePenrose R

/-- Definitional expansion of `colSpaceProj`. -/
theorem colSpaceProj_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    colSpaceProj R = R * matrixMoorePenrose R := by rfl

private theorem mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- `colSpaceProj R = R * R†` coincides with the canonical orthogonal column-space projector
`Matrix.colProj R`. -/
theorem colSpaceProj_eq_colProj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    colSpaceProj R = Matrix.colProj R := by
  let A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap R.toEuclideanLin
  have hclosed : IsClosed (A.range : Set (EuclideanSpace ℝ m)) :=
    Submodule.isClosed_of_finiteDimensional _
  apply Matrix.toEuclideanLin.injective
  ext x i
  rw [colSpaceProj_def, mul_toEuclideanLin_apply, toEuclideanLin_matrixMoorePenrose,
    Matrix.toEuclideanLin_colProj]
  have hmp := ContinuousLinearMap.moorePenrose_eq_linearMap_moorePenroseInverse A hclosed
  have hproj := ContinuousLinearMap.apply_moorePenrose_eq_starProjection A hclosed x
  have hact : R.toEuclideanLin (R.toEuclideanLin.moorePenroseInverse x) =
      A (A.moorePenrose hclosed x) := by
    change A ((A : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m).moorePenroseInverse x) = _
    rw [← hmp]
    rfl
  exact congrArg (fun v : EuclideanSpace ℝ m ↦ v i) (hact.trans hproj)

/-! ### 4. Euclidean Vectorization, Training Loss, Gradients, and Optimization Dynamics -/

/-- Column-stacking linear equivalence `Matrix m n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × m)` transporting
the Frobenius norm and trace inner product to standard `L²` Euclidean space. -/
noncomputable def matrixVecEquiv (m n : Type*) :
    Matrix m n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × m) :=
  (Matrix.vecLinearEquiv ℝ m n).trans (WithLp.linearEquiv 2 ℝ (n × m → ℝ)).symm

/-- Definitional expansion of `matrixVecEquiv`. -/
theorem matrixVecEquiv_def (m n : Type*) :
    matrixVecEquiv m n =
      (Matrix.vecLinearEquiv ℝ m n).trans (WithLp.linearEquiv 2 ℝ (n × m → ℝ)).symm := by rfl

@[simp, grind =]
theorem matrixVecEquiv_apply {m n : Type*} (A : Matrix m n ℝ) (ij : n × m) :
    (matrixVecEquiv m n A).ofLp ij = A ij.2 ij.1 := by
  simp [matrixVecEquiv]

@[simp, grind =]
theorem matrixVecEquiv_symm_apply {m n : Type*} (v : EuclideanSpace ℝ (n × m)) (i : m) (j : n) :
    (matrixVecEquiv m n).symm v i j = v.ofLp (j, i) := by
  simp [matrixVecEquiv]

/-- Euclidean norm of `matrixVecEquiv m n A` equals `Matrix.matrixFrobNorm A`. -/
@[simp]
theorem norm_matrixVecEquiv {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖matrixVecEquiv m n A‖ = Matrix.matrixFrobNorm A := by
  rw [EuclideanSpace.norm_eq, Matrix.matrixFrobNorm_def]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Inner product of vectorized real matrices equals the Frobenius pairing `(Aᵀ * B).trace`. -/
theorem inner_matrixVecEquiv {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪matrixVecEquiv m n A, matrixVecEquiv m n B⟫_ℝ = (Aᵀ * B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [matrixVecEquiv_apply, RCLike.inner_apply, conj_trivial, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm (B i j) (A i j)

/-- Hilbert space `ℝ^p` of vectorized weight collections `vec(W)` equipped with the joint Frobenius
(`L²`) inner product and norm `‖vec(W)‖₂² = ∑_{ℓ=1}^{H+1} ‖W_ℓ‖_F²`. -/
abbrev WeightVec (H : ℕ) (d : Fin (H + 2) → ℕ) : Type :=
  PiLp 2 (fun ℓ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)))

/-- Linear equivalence bundling `W = (W₁, …, W_{H+1})` into its Euclidean vectorization `vec(W)`. -/
noncomputable def weightsVecEquiv (H : ℕ) (d : Fin (H + 2) → ℕ) :
    Weights H d ≃ₗ[ℝ] WeightVec H d :=
  (LinearEquiv.piCongrRight fun ℓ ↦ matrixVecEquiv (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc))).trans
    (WithLp.linearEquiv 2 ℝ _).symm

/-- Definitional expansion of `weightsVecEquiv`. -/
theorem weightsVecEquiv_def (H : ℕ) (d : Fin (H + 2) → ℕ) :
    weightsVecEquiv H d =
      (LinearEquiv.piCongrRight fun ℓ ↦
        matrixVecEquiv (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc))).trans
        (WithLp.linearEquiv 2 ℝ _).symm := by rfl

@[simp, grind =]
theorem weightsVecEquiv_apply {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) (ℓ : Fin (H + 1)) :
    (weightsVecEquiv H d W).ofLp ℓ = matrixVecEquiv _ _ (W ℓ) := by rfl

@[simp, grind =]
theorem weightsVecEquiv_symm_apply {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w : WeightVec H d) (ℓ : Fin (H + 1)) :
    (weightsVecEquiv H d).symm w ℓ = (matrixVecEquiv _ _).symm (w.ofLp ℓ) := by rfl

/-- Squared Euclidean norm of `weightsVecEquiv H d W` equals `∑ ℓ, ‖W ℓ‖_F ^ 2`. -/
theorem norm_weightsVecEquiv_sq {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    ‖weightsVecEquiv H d W‖ ^ 2 = ∑ ℓ : Fin (H + 1), Matrix.matrixFrobNorm (W ℓ) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change ‖matrixVecEquiv _ _ (W ℓ)‖ ^ 2 = _
  rw [norm_matrixVecEquiv]

/-- Semi-supervised mean-squared training loss `ℒ(W) = (1 / m) ‖f(X, W)_{*ℐ} - Y‖_F²` where
`m = |L| * d_y` (Eq. 2.2). -/
noncomputable def trainingLoss {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) : ℝ :=
  Matrix.matrixFrobNorm ((linearGNN S W X).submatrix id ι - Y) ^ 2 /
    ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)

/-- Definitional expansion of `trainingLoss`. -/
theorem trainingLoss_def {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) :
    trainingLoss X S ι Y W =
      Matrix.matrixFrobNorm ((linearGNN S W X).submatrix id ι - Y) ^ 2 /
        ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) := by rfl

/-- Global infimum `ℒ̃_H = inf_W ℒ(W)` of the linear GNN training loss (Eq. 2.2). -/
noncomputable def optimalTrainingLoss {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) : ℝ :=
  ⨅ W : Weights H d, trainingLoss X S ι Y W

/-- Definitional expansion of `optimalTrainingLoss`. -/
theorem optimalTrainingLoss_def {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) :
    optimalTrainingLoss X S ι Y = ⨅ W : Weights H d, trainingLoss X S ι Y W := by rfl

/-- Excess (relative) training loss `L(W) = ℒ(W) - ℒ̃_H` (Eq. 3.3). -/
noncomputable def relativeLoss {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) : ℝ :=
  trainingLoss X S ι Y W - optimalTrainingLoss X S ι Y

/-- Definitional expansion of `relativeLoss`. -/
theorem relativeLoss_def {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) :
    relativeLoss X S ι Y W = trainingLoss X S ι Y W - optimalTrainingLoss X S ι Y := by rfl

/-- Training loss transported to the Euclidean weight space `WeightVec H d`. -/
noncomputable def lossOnWeightVec {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (w : WeightVec H d) : ℝ :=
  trainingLoss X S ι Y ((weightsVecEquiv H d).symm w)

/-- Definitional expansion of `lossOnWeightVec`. -/
theorem lossOnWeightVec_def {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (w : WeightVec H d) :
    lossOnWeightVec X S ι Y w = trainingLoss X S ι Y ((weightsVecEquiv H d).symm w) := by rfl

/-- Genuine calculus partial gradient `∂ℒ(W) / ∂W_{ℓ+1}` with respect to the Frobenius inner
product, defined via Mathlib's `gradient` on `EuclideanSpace ℝ (Fin d_ℓ × Fin d_{ℓ+1})`. -/
noncomputable def partialGradLoss {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) (ℓ : Fin (H + 1)) :
    Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ :=
  (matrixVecEquiv _ _).symm
    (gradient (fun v : EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)) ↦
      trainingLoss X S ι Y (Function.update W ℓ ((matrixVecEquiv _ _).symm v)))
      (matrixVecEquiv _ _ (W ℓ)))

/-- Definitional expansion of `partialGradLoss`. -/
theorem partialGradLoss_def {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) (ℓ : Fin (H + 1)) :
    partialGradLoss X S ι Y W ℓ =
      (matrixVecEquiv _ _).symm
        (gradient (fun v : EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)) ↦
          trainingLoss X S ι Y (Function.update W ℓ ((matrixVecEquiv _ _).symm v)))
          (matrixVecEquiv _ _ (W ℓ))) := by rfl

/-- Continuous-time gradient flow trajectory `W : ℝ → Weights H d` on `[0, ∞)` with initialization
`W₀`, satisfying `dW_ℓ(t)/dt = -∂ℒ(W(t))/∂W_ℓ` for all `t ≥ 0` and `1 ≤ ℓ ≤ H + 1` (Eq. 3.1). -/
def IsGradientFlow {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (W₀ : Weights H d) (W : ℝ → Weights H d) : Prop :=
  W 0 = W₀ ∧ ∀ t : ℝ, 0 ≤ t → ∀ ℓ : Fin (H + 1),
    HasDerivAt (fun s ↦ W s ℓ) (-partialGradLoss X S ι Y (W t) ℓ) t

/-- Definitional expansion of `IsGradientFlow`. -/
theorem isGradientFlow_def {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (W₀ : Weights H d) (W : ℝ → Weights H d) :
    IsGradientFlow X S ι Y W₀ W =
      (W 0 = W₀ ∧ ∀ t : ℝ, 0 ≤ t → ∀ ℓ : Fin (H + 1),
        HasDerivAt (fun s ↦ W s ℓ) (-partialGradLoss X S ι Y (W t) ℓ) t) := by rfl

@[simp, grind =]
theorem isGradientFlow_iff {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    {X : Matrix (Fin (d 0)) V ℝ} {S : Matrix V V ℝ} {ι : L → V}
    {Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ}
    {W₀ : Weights H d} {W : ℝ → Weights H d} :
    IsGradientFlow X S ι Y W₀ W ↔
      W 0 = W₀ ∧ ∀ t : ℝ, 0 ≤ t → ∀ ℓ : Fin (H + 1),
        HasDerivAt (fun s ↦ W s ℓ) (-partialGradLoss X S ι Y (W t) ℓ) t := by rfl

/-- Single gradient-descent update `W_ℓ' = W_ℓ - η ∂ℒ(W)/∂W_ℓ` (Eq. 5.1). -/
noncomputable def gradDescentStep {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (η : ℝ) (W : Weights H d) : Weights H d :=
  fun ℓ ↦ W ℓ - η • partialGradLoss X S ι Y W ℓ

/-- Definitional expansion of `gradDescentStep`. -/
theorem gradDescentStep_def {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (η : ℝ) (W : Weights H d) :
    gradDescentStep X S ι Y η W = fun ℓ ↦ W ℓ - η • partialGradLoss X S ι Y W ℓ := by rfl

@[simp, grind =]
theorem gradDescentStep_apply {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (η : ℝ) (W : Weights H d) (ℓ : Fin (H + 1)) :
    gradDescentStep X S ι Y η W ℓ = W ℓ - η • partialGradLoss X S ι Y W ℓ := by rfl

/-- Discrete-time gradient descent iterate sequence `W^{(k)}` with `W^{(0)} = W₀` and
`W_ℓ^{(k+1)} = W_ℓ^{(k)} - η ∇_{W_ℓ} ℒ(W^{(k)})` (Eq. 5.1). -/
noncomputable def gradDescentIter {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (η : ℝ) (W₀ : Weights H d) : ℕ → Weights H d
  | 0 => W₀
  | k + 1 => gradDescentStep X S ι Y η (gradDescentIter X S ι Y η W₀ k)

/-- Definitional expansion of `gradDescentIter` as function iteration of `gradDescentStep`. -/
theorem gradDescentIter_eq_iterate {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (η : ℝ) (W₀ : Weights H d) (k : ℕ) :
    gradDescentIter X S ι Y η W₀ k = (gradDescentStep X S ι Y η)^[k] W₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gradDescentIter, ih, Function.iterate_succ_apply']

@[simp, grind =]
theorem gradDescentIter_zero {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (η : ℝ) (W₀ : Weights H d) :
    gradDescentIter X S ι Y η W₀ 0 = W₀ := by rfl

@[simp, grind =]
theorem gradDescentIter_succ {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (η : ℝ) (W₀ : Weights H d) (k : ℕ) :
    gradDescentIter X S ι Y η W₀ (k + 1) =
      gradDescentStep X S ι Y η (gradDescentIter X S ι Y η W₀ k) := by rfl

/-- Initialization rate parameter `β = (1 / 4^{H-1}) ∏_{ℓ=2}^{H+1} σ_min²(W_ℓ(0))`
(Theorem 3.1, line 380). -/
noncomputable def initBeta {H : ℕ} {d : Fin (H + 2) → ℕ} (W₀ : Weights H d) : ℝ :=
  (1 / (4 : ℝ) ^ (H - 1)) * ∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2

/-- Definitional expansion of `initBeta`. -/
theorem initBeta_def {H : ℕ} {d : Fin (H + 2) → ℕ} (W₀ : Weights H d) :
    initBeta W₀ = (1 / (4 : ℝ) ^ (H - 1)) * ∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2 := by
  rfl

/-- Ball radius `r = min_{2 ≤ ℓ ≤ H+1} (σ_min(W_ℓ(0)) / 2)` for `H ≥ 1`
(line 483; `0` if `H = 0`). -/
noncomputable def initRadius {H : ℕ} {d : Fin (H + 2) → ℕ} (W₀ : Weights H d) : ℝ :=
  if hH : 0 < H then
    Finset.univ.inf' ⟨⟨0, hH⟩, Finset.mem_univ _⟩ (fun j : Fin H ↦ minSingularValue (W₀ j.succ) / 2)
  else 0

/-- Definitional expansion of `initRadius`. -/
theorem initRadius_def {H : ℕ} {d : Fin (H + 2) → ℕ} (W₀ : Weights H d) :
    initRadius W₀ =
      if hH : 0 < H then
        Finset.univ.inf' ⟨⟨0, hH⟩, Finset.mem_univ _⟩
          (fun j : Fin H ↦ minSingularValue (W₀ j.succ) / 2)
      else 0 := by rfl

/-! ### 5. Balanced Weights and Minimum-Energy Factorization -/

/-- A weight collection `W = (W₁, …, W_{H+1})` is *balanced* if `W_ℓ W_ℓᵀ = W_{ℓ+1}ᵀ W_{ℓ+1}`
for every `1 ≤ ℓ ≤ H` (Definition 4.1, lines 566–568). -/
def IsBalanced {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) : Prop :=
  ∀ ℓ : Fin H, W ℓ.castSucc * (W ℓ.castSucc)ᵀ = (W ℓ.succ)ᵀ * W ℓ.succ

/-- Definitional expansion of `IsBalanced`. -/
theorem isBalanced_def {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    IsBalanced W = ∀ ℓ : Fin H, W ℓ.castSucc * (W ℓ.castSucc)ᵀ = (W ℓ.succ)ᵀ * W ℓ.succ := by rfl

@[simp, grind =]
theorem isBalanced_iff {H : ℕ} {d : Fin (H + 2) → ℕ} {W : Weights H d} :
    IsBalanced W ↔ ∀ ℓ : Fin H, W ℓ.castSucc * (W ℓ.castSucc)ᵀ = (W ℓ.succ)ᵀ * W ℓ.succ := by rfl

/-- Total squared Frobenius weight energy `∑_{ℓ=1}^{H+1} ‖W_ℓ‖_F²`
(Eq. 4.2). -/
noncomputable def weightEnergy {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) : ℝ :=
  ∑ ℓ : Fin (H + 1), Matrix.matrixFrobNorm (W ℓ) ^ 2

/-- Definitional expansion of `weightEnergy`. -/
theorem weightEnergy_def {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    weightEnergy W = ∑ ℓ : Fin (H + 1), Matrix.matrixFrobNorm (W ℓ) ^ 2 := by rfl

/-- `W` solves the minimum-energy factorization problem `min_{W̃} ∑_ℓ ‖W̃_ℓ‖_F²` subject to
`W̃_{H+1} ⋯ W̃_1 = M` (Eq. 4.2). -/
def IsMinEnergyFactorization {H : ℕ} {d : Fin (H + 2) → ℕ}
    (M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ) (W : Weights H d) : Prop :=
  weightProduct W = M ∧ ∀ W' : Weights H d, weightProduct W' = M → weightEnergy W ≤ weightEnergy W'

/-- Definitional expansion of `IsMinEnergyFactorization`. -/
theorem isMinEnergyFactorization_def {H : ℕ} {d : Fin (H + 2) → ℕ}
    (M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ) (W : Weights H d) :
    IsMinEnergyFactorization M W =
      (weightProduct W = M ∧
        ∀ W' : Weights H d, weightProduct W' = M → weightEnergy W ≤ weightEnergy W') := by rfl

@[simp, grind =]
theorem isMinEnergyFactorization_iff {H : ℕ} {d : Fin (H + 2) → ℕ}
    {M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ} {W : Weights H d} :
    IsMinEnergyFactorization M W ↔
      weightProduct W = M ∧
        ∀ W' : Weights H d, weightProduct W' = M → weightEnergy W ≤ weightEnergy W' := by rfl

attribute [nolint defsWithUnderscore]
  IsGraphShiftOperator selfLoopAdjMatrix rowNormSelfLoopShift colNormSelfLoopShift
  symNormSelfLoopShift Weights layerRep linearGNN prefixWeightProduct weightProduct
  suffixWeightProduct IsNonIncreasingHidden IsFullRank minSingularValue smallestPosSingularValue
  matrixMoorePenrose colSpaceProj matrixVecEquiv WeightVec weightsVecEquiv trainingLoss
  optimalTrainingLoss relativeLoss lossOnWeightVec partialGradLoss IsGradientFlow
  gradDescentStep gradDescentIter initBeta initRadius IsBalanced weightEnergy
  IsMinEnergyFactorization

end Papers.arxiv_2501_14440
