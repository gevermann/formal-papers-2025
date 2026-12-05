module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Elia De Falco, Enrico Schiassi,
   Francesco Calabrò, "Least Squares with Equality constraints Extreme Learning Machines for
   the resolution of PDEs", arXiv:2503.19185, https://arxiv.org/abs/2503.19185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions and Singular Value Decomposition for LSE-ELM

This module defines the foundational mathematical structures and collocation operators for the
Least Squares with Equality constraints Extreme Learning Machine (LSE-ELM) framework on Euclidean
spaces `EuclideanSpace ℝ (Fin d)`:

1. **Boundary-value PDE problems (`PdeBvp`)**: interior domain `Ω ⊂ ℝ^d`, boundary or internal
   constraint locus `Γ ⊂ ℝ^d`, differential operator `D`, forcing `f`, linear boundary operator
   `B`, and boundary datum `g`, with exact-solution predicate `PdeBvp.IsSolution`.
2. **Single hidden-layer ELM ansatz (`ElmAnsatz`) and collocation operators**: `L`-neuron hidden
   basis `σ_j(x) = σ(⟪w_j, x⟫ + b_j)`, linear expansion `ũ(x) = ∑ j, β_j σ_j(x)`, bridge to
   `NeuralNetwork.ANN`, hidden-layer matrix `H`, interior collocation matrix `A`, boundary
   collocation matrix `C`, and nonlinear collocation residual `R(β)`.
3. **Real Singular Value Decomposition (`MatrixSvd`) and LSE-ELM reduced operators**: active and
   null-space orthonormal bases `U_r`, `U_⊥`, `V_r`, `V_⊥`, positive singular values `σ`, reduced
   system `Ã = A * V_⊥` and `f̃ = f - A * V_r * y`, Moore–Penrose and null-space projector
   identities, and unconditional existence `exists_matrixSvd` for every real rectangular matrix.

## Main declarations

- `Papers.arxiv_2503_19185.PdeBvp`, `Papers.arxiv_2503_19185.PdeBvp.IsSolution`: PDE boundary
  value problem and solution predicate.
- `Papers.arxiv_2503_19185.ElmAnsatz`, `Papers.arxiv_2503_19185.ElmAnsatz.basisFn`,
  `Papers.arxiv_2503_19185.ElmAnsatz.eval`, `Papers.arxiv_2503_19185.ElmAnsatz.toANN`:
  single-hidden-layer ELM ansatz and neural-network bridge.
- `Papers.arxiv_2503_19185.elmHiddenMatrix`, `Papers.arxiv_2503_19185.collocInteriorMatrix`,
  `Papers.arxiv_2503_19185.collocBoundaryMatrix`,
  `Papers.arxiv_2503_19185.nonlinearCollocResidual`: ELM collocation matrices and residual.
- `Papers.arxiv_2503_19185.MatrixSvd`, `Papers.arxiv_2503_19185.MatrixSvd.reducedUnknown`,
  `Papers.arxiv_2503_19185.MatrixSvd.reducedMatrix`,
  `Papers.arxiv_2503_19185.MatrixSvd.reducedRhs`,
  `Papers.arxiv_2503_19185.MatrixSvd.reconstruct`,
  `Papers.arxiv_2503_19185.MatrixSvd.solveConstrained`,
  `Papers.arxiv_2503_19185.exists_matrixSvd`: real SVD decomposition and constructive existence.

## Source correspondence

- `main.tex` (`\eqref{eq:Pb1}`): `PdeBvp`, `PdeBvp.IsSolution`.
- `teoria_condizioni_al_bordo.tex` (`\label{Sect:ELMs}`,
  `\eqref{eq:Hij}`–`\eqref{eq:Pb1_discrete}`): `ElmAnsatz`, `elmHiddenMatrix`,
  `collocInteriorMatrix`, `collocBoundaryMatrix`, `nonlinearCollocResidual`.
- `LSE.tex`: `MatrixSvd`, `MatrixSvd.reducedUnknown`,
  `MatrixSvd.reducedMatrix`, `MatrixSvd.reducedRhs`, `MatrixSvd.reconstruct`,
  `MatrixSvd.solveConstrained`, `exists_matrixSvd`.

## Formalization Notes

None in this module (the missing factor `A` in `A * V_r * y` in `LSE.tex` is corrected in
`MatrixSvd.reducedRhs` and accompanied by a counterexample in `LseElm.lean`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2503_19185

/-! ### 1. Boundary-Value PDE Problems -/

section PdeBvp

/-- A scalar boundary-value partial differential equation problem on `EuclideanSpace ℝ (Fin d)`:
`diffOp u x = rhs x` on `domain` and `bcOp u x = bcData x` on `boundary`. -/
@[ext]
structure PdeBvp (d : ℕ) where
  /-- Interior domain `Ω ⊂ ℝ^d`. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Boundary or internal constraint locus `Γ ⊂ ℝ^d`. -/
  boundary : Set (EuclideanSpace ℝ (Fin d))
  /-- Differential operator `D` (linear or nonlinear). -/
  diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Interior forcing function `f`. -/
  rhs : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Linear boundary or constraint operator `B`. -/
  bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Prescribed boundary or constraint datum `g`. -/
  bcData : EuclideanSpace ℝ (Fin d) → ℝ

namespace PdeBvp

/-- Predicate asserting that `u : EuclideanSpace ℝ (Fin d) → ℝ` solves `pb` on `pb.domain` and
`pb.boundary`. -/
def IsSolution {d : ℕ} (pb : PdeBvp d) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ pb.domain, pb.diffOp u x = pb.rhs x) ∧
    (∀ x ∈ pb.boundary, pb.bcOp u x = pb.bcData x)

/-- Definitional unfolding of `PdeBvp.IsSolution`. -/
theorem isSolution_def {d : ℕ} (pb : PdeBvp d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pb.IsSolution u ↔
      (∀ x ∈ pb.domain, pb.diffOp u x = pb.rhs x) ∧
        (∀ x ∈ pb.boundary, pb.bcOp u x = pb.bcData x) :=
  Iff.rfl

@[simp, grind =]
theorem isSolution_iff {d : ℕ} (pb : PdeBvp d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pb.IsSolution u ↔
      (∀ x ∈ pb.domain, pb.diffOp u x = pb.rhs x) ∧
        (∀ x ∈ pb.boundary, pb.bcOp u x = pb.bcData x) :=
  Iff.rfl

end PdeBvp

end PdeBvp

/-! ### 2. Single Hidden-Layer ELM Ansatz and Collocation Operators -/

section ElmAnsatz

/-- A Single-Layer Feedforward Neural Network (SLFN) / Extreme Learning Machine ansatz on
`EuclideanSpace ℝ (Fin d)` with `L` hidden neurons, fixed input weights `w_j`, fixed biases `b_j`,
and scalar activation `σ : ℝ → ℝ`. -/
@[ext]
structure ElmAnsatz (d L : ℕ) where
  /-- Input weights `w_j ∈ ℝ^d` for `j ∈ Fin L`. -/
  inputWeight : Fin L → EuclideanSpace ℝ (Fin d)
  /-- Hidden-neuron biases `b_j ∈ ℝ` for `j ∈ Fin L`. -/
  bias : Fin L → ℝ
  /-- Scalar activation function `σ : ℝ → ℝ`. -/
  activation : ℝ → ℝ

namespace ElmAnsatz

/-- The `j`-th hidden-layer basis function `σ_j(x) = σ(⟪w_j, x⟫ + b_j)`. -/
noncomputable def basisFn {d L : ℕ} (elm : ElmAnsatz d L) (j : Fin L)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  elm.activation (⟪elm.inputWeight j, x⟫_ℝ + elm.bias j)

theorem basisFn_def {d L : ℕ} (elm : ElmAnsatz d L) (j : Fin L) :
    elm.basisFn j = fun x ↦ elm.activation (⟪elm.inputWeight j, x⟫_ℝ + elm.bias j) :=
  rfl

@[simp, grind =]
theorem basisFn_apply {d L : ℕ} (elm : ElmAnsatz d L) (j : Fin L)
    (x : EuclideanSpace ℝ (Fin d)) :
    elm.basisFn j x = elm.activation (⟪elm.inputWeight j, x⟫_ℝ + elm.bias j) :=
  rfl

/-- Realization `ũ(x) = ∑ j, β_j σ_j(x)` of an ELM ansatz with output weights `β ∈ ℝ^L`. -/
noncomputable def eval {d L : ℕ} (elm : ElmAnsatz d L) (beta : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin L, beta j * elm.basisFn j x

theorem eval_def {d L : ℕ} (elm : ElmAnsatz d L) (beta : EuclideanSpace ℝ (Fin L)) :
    elm.eval beta = fun x ↦ ∑ j : Fin L, beta j * elm.basisFn j x :=
  rfl

@[simp, grind =]
theorem eval_apply {d L : ℕ} (elm : ElmAnsatz d L) (beta : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) :
    elm.eval beta x = ∑ j : Fin L, beta j * elm.basisFn j x :=
  rfl

@[simp, grind =]
theorem eval_zero {d L : ℕ} (elm : ElmAnsatz d L) :
    elm.eval 0 = 0 := by
  funext x
  simp [eval_apply]

theorem eval_add {d L : ℕ} (elm : ElmAnsatz d L)
    (beta₁ beta₂ : EuclideanSpace ℝ (Fin L)) :
    elm.eval (beta₁ + beta₂) = elm.eval beta₁ + elm.eval beta₂ := by
  funext x
  simp only [eval_apply, PiLp.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem eval_smul {d L : ℕ} (elm : ElmAnsatz d L) (c : ℝ)
    (beta : EuclideanSpace ℝ (Fin L)) :
    elm.eval (c • beta) = c • elm.eval beta := by
  funext x
  simp only [eval_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, mul_assoc, Finset.mul_sum]

/-- Package an `ElmAnsatz d L` with output weights `β` as a depth-2 `NeuralNetwork.ANN`. -/
noncomputable def toANN {d L : ℕ} (elm : ElmAnsatz d L) (beta : EuclideanSpace ℝ (Fin L)) :
    NeuralNetwork.ANN where
  inDim := d
  outDim := 1
  chain := NeuralNetwork.ANNChain.cons
    ⟨Matrix.of fun j i ↦ elm.inputWeight j i, elm.bias⟩
    (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ j ↦ beta j, 0⟩)

@[simp, grind =]
theorem inDim_toANN {d L : ℕ} (elm : ElmAnsatz d L) (beta : EuclideanSpace ℝ (Fin L)) :
    (elm.toANN beta).inDim = d := rfl

@[simp, grind =]
theorem outDim_toANN {d L : ℕ} (elm : ElmAnsatz d L) (beta : EuclideanSpace ℝ (Fin L)) :
    (elm.toANN beta).outDim = 1 := rfl

/-- The scalar realization of `elm.toANN beta` coincides with `elm.eval beta`. -/
theorem realizeEuclidScalar_toANN {d L : ℕ} (elm : ElmAnsatz d L)
    (beta : EuclideanSpace ℝ (Fin L)) :
    (elm.toANN beta).realizeEuclidScalar elm.activation (d := d) rfl rfl = elm.eval beta := by
  ext x
  simp only [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_rfl,
    toANN, NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
    NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply, add_zero, eval_apply, basisFn_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, mul_comm]

end ElmAnsatz

/-- Hidden-layer output matrix `H ∈ ℝ^{N × L}` with entries `H_{ij} = σ_j(x_i)`. -/
noncomputable def elmHiddenMatrix {d N L : ℕ} (elm : ElmAnsatz d L)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin L) ℝ :=
  Matrix.of fun i j ↦ elm.basisFn j (pts i)

theorem elmHiddenMatrix_def {d N L : ℕ} (elm : ElmAnsatz d L)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    elmHiddenMatrix elm pts = Matrix.of fun i j ↦ elm.basisFn j (pts i) := rfl

@[simp, grind =]
theorem elmHiddenMatrix_apply {d N L : ℕ} (elm : ElmAnsatz d L)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (j : Fin L) :
    elmHiddenMatrix elm pts i j = elm.basisFn j (pts i) := rfl

/-- Evaluating `(elmHiddenMatrix elm pts).toEuclideanLin β` at node `i` recovers
`elm.eval β (pts i)`. -/
theorem toEuclideanLin_elmHiddenMatrix_apply {d N L : ℕ} (elm : ElmAnsatz d L)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N) :
    (elmHiddenMatrix elm pts).toEuclideanLin beta i = elm.eval beta (pts i) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    elmHiddenMatrix_apply, ElmAnsatz.eval_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Interior collocation matrix `A ∈ ℝ^{N_I × L}` with entries `A_{ij} = D[σ_j](x_i)`. -/
noncomputable def collocInteriorMatrix {d N_I L : ℕ}
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (elm : ElmAnsatz d L) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N_I) (Fin L) ℝ :=
  Matrix.of fun i j ↦ diffOp (elm.basisFn j) (ptsI i)

theorem collocInteriorMatrix_def {d N_I L : ℕ}
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (elm : ElmAnsatz d L) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) :
    collocInteriorMatrix diffOp elm ptsI = Matrix.of fun i j ↦ diffOp (elm.basisFn j) (ptsI i) :=
  rfl

@[simp, grind =]
theorem collocInteriorMatrix_apply {d N_I L : ℕ}
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (elm : ElmAnsatz d L) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (i : Fin N_I) (j : Fin L) :
    collocInteriorMatrix diffOp elm ptsI i j = diffOp (elm.basisFn j) (ptsI i) := rfl

/-- Boundary collocation matrix `C ∈ ℝ^{N_B × L}` with entries `C_{kj} = B[σ_j](x_k)`. -/
noncomputable def collocBoundaryMatrix {d N_B L : ℕ}
    (bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (elm : ElmAnsatz d L) (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N_B) (Fin L) ℝ :=
  Matrix.of fun k j ↦ bcOp (elm.basisFn j) (ptsB k)

theorem collocBoundaryMatrix_def {d N_B L : ℕ}
    (bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (elm : ElmAnsatz d L) (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d)) :
    collocBoundaryMatrix bcOp elm ptsB = Matrix.of fun k j ↦ bcOp (elm.basisFn j) (ptsB k) :=
  rfl

@[simp, grind =]
theorem collocBoundaryMatrix_apply {d N_B L : ℕ}
    (bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (elm : ElmAnsatz d L) (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d)) (k : Fin N_B) (j : Fin L) :
    collocBoundaryMatrix bcOp elm ptsB k j = bcOp (elm.basisFn j) (ptsB k) := rfl

/-- Nonlinear collocation residual vector `R(β) ∈ ℝ^{N_I}` with components
`R_i(β) = D[ũ(β)](x_i) - f(x_i)`. -/
noncomputable def nonlinearCollocResidual {d N_I L : ℕ}
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhs : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin N_I) :=
  WithLp.toLp 2 fun i ↦ diffOp (elm.eval beta) (ptsI i) - rhs (ptsI i)

theorem nonlinearCollocResidual_def {d N_I L : ℕ}
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhs : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) :
    nonlinearCollocResidual diffOp rhs elm ptsI beta =
      WithLp.toLp 2 fun i ↦ diffOp (elm.eval beta) (ptsI i) - rhs (ptsI i) := rfl

@[simp, grind =]
theorem nonlinearCollocResidual_apply {d N_I L : ℕ}
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhs : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N_I) :
    nonlinearCollocResidual diffOp rhs elm ptsI beta i =
      diffOp (elm.eval beta) (ptsI i) - rhs (ptsI i) := rfl

/-- The coordinates of `nonlinearCollocResidual` coincide with `NeuralNetwork.physicsResidual`. -/
theorem nonlinearCollocResidual_eq_physicsResidual {d N_I L : ℕ}
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhs : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N_I) :
    nonlinearCollocResidual diffOp rhs elm ptsI beta i =
      NeuralNetwork.physicsResidual diffOp rhs (elm.eval beta) (ptsI i) := rfl

end ElmAnsatz

/-! ### 3. Real Singular Value Decomposition and LSE-ELM Operators -/

section MatrixSvd

/-- Real Singular Value Decomposition `C = U_r * diag(σ) * V_rᵀ` of `C : Matrix (Fin m) (Fin n) ℝ`
splitting `ℝ^m` into `U_r` (range) and `U_⊥` (cokernel) and `ℝ^n` into `V_r` (`(ker C)⊥`) and
`V_⊥` (`ker C`). -/
structure MatrixSvd {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) where
  /-- Numerical / algebraic rank `r` of `C`. -/
  rank : ℕ
  /-- Rank bound `r ≤ m`. -/
  rank_le_left : rank ≤ m
  /-- Rank bound `r ≤ n`. -/
  rank_le_right : rank ≤ n
  /-- Active left singular vectors `U_r ∈ ℝ^{m × r}`. -/
  uActive : Matrix (Fin m) (Fin rank) ℝ
  /-- Left null-space singular vectors `U_⊥ ∈ ℝ^{m × (m - r)}`. -/
  uNull : Matrix (Fin m) (Fin (m - rank)) ℝ
  /-- Active right singular vectors `V_r ∈ ℝ^{n × r}` spanning `(ker C)⊥`. -/
  vActive : Matrix (Fin n) (Fin rank) ℝ
  /-- Right null-space singular vectors `V_⊥ ∈ ℝ^{n × (n - r)}` spanning `ker C`. -/
  vNull : Matrix (Fin n) (Fin (n - rank)) ℝ
  /-- Strictly positive singular values `σ_0, ..., σ_{r-1} > 0`. -/
  sigma : Fin rank → ℝ
  /-- Positivity of all retained singular values. -/
  sigma_pos : ∀ i : Fin rank, 0 < sigma i
  /-- Orthonormality of columns of `U_r`. -/
  uActive_orth : uActiveᵀ * uActive = 1
  /-- Orthonormality of columns of `U_⊥`. -/
  uNull_orth : uNullᵀ * uNull = 1
  /-- Mutual orthogonality `U_rᵀ * U_⊥ = 0`. -/
  uActive_mul_uNull : uActiveᵀ * uNull = 0
  /-- Orthogonal completeness `U_r * U_rᵀ + U_⊥ * U_⊥ᵀ = I_m`. -/
  u_complete : uActive * uActiveᵀ + uNull * uNullᵀ = 1
  /-- Orthonormality of columns of `V_r`. -/
  vActive_orth : vActiveᵀ * vActive = 1
  /-- Orthonormality of columns of `V_⊥`. -/
  vNull_orth : vNullᵀ * vNull = 1
  /-- Mutual orthogonality `V_rᵀ * V_⊥ = 0`. -/
  vActive_mul_vNull : vActiveᵀ * vNull = 0
  /-- Orthogonal completeness `V_r * V_rᵀ + V_⊥ * V_⊥ᵀ = I_n`. -/
  v_complete : vActive * vActiveᵀ + vNull * vNullᵀ = 1
  /-- Compact SVD factorization `C = U_r * diag(σ) * V_rᵀ`. -/
  factorization : C = uActive * Matrix.diagonal sigma * vActiveᵀ

namespace MatrixSvd

variable {m n p : ℕ} {C : Matrix (Fin m) (Fin n) ℝ}

/-- `U_⊥ᵀ * U_r = 0`. -/
@[simp]
theorem uNull_mul_uActive (svd : MatrixSvd C) : svd.uNullᵀ * svd.uActive = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose svd.uActive_mul_uNull

/-- `V_⊥ᵀ * V_r = 0`. -/
@[simp]
theorem vNull_mul_vActive (svd : MatrixSvd C) : svd.vNullᵀ * svd.vActive = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose svd.vActive_mul_vNull

/-- Right null-space annihilation: `C * V_⊥ = 0`. -/
@[simp]
theorem mul_vNull_eq_zero (svd : MatrixSvd C) : C * svd.vNull = 0 := by
  calc C * svd.vNull
      = (svd.uActive * Matrix.diagonal svd.sigma * svd.vActiveᵀ) * svd.vNull :=
          congrArg (· * svd.vNull) svd.factorization
    _ = svd.uActive * Matrix.diagonal svd.sigma * (svd.vActiveᵀ * svd.vNull) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [svd.vActive_mul_vNull, Matrix.mul_zero]

/-- Left null-space annihilation: `U_⊥ᵀ * C = 0`. -/
@[simp]
theorem uNull_transpose_mul (svd : MatrixSvd C) : svd.uNullᵀ * C = 0 := by
  calc svd.uNullᵀ * C
      = svd.uNullᵀ * (svd.uActive * Matrix.diagonal svd.sigma * svd.vActiveᵀ) :=
          congrArg (svd.uNullᵀ * ·) svd.factorization
    _ = (svd.uNullᵀ * svd.uActive) * Matrix.diagonal svd.sigma * svd.vActiveᵀ := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [svd.uNull_mul_uActive, Matrix.zero_mul, Matrix.zero_mul]

/-- The SVD rank parameter `svd.rank` equals `C.rank`. -/
theorem rank_eq (svd : MatrixSvd C) : svd.rank = C.rank := by
  have hle : C.rank ≤ svd.rank := by
    calc C.rank
        = (svd.uActive * Matrix.diagonal svd.sigma * svd.vActiveᵀ).rank :=
            congrArg Matrix.rank svd.factorization
      _ ≤ (svd.uActive * Matrix.diagonal svd.sigma).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.diagonal svd.sigma).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Module.finrank ℝ (Fin svd.rank → ℝ) := Submodule.finrank_le _
      _ = svd.rank := by simp
  have hge : svd.rank ≤ C.rank := by
    have hdiag : svd.uActiveᵀ * C * svd.vActive = Matrix.diagonal svd.sigma := by
      calc svd.uActiveᵀ * C * svd.vActive
          = svd.uActiveᵀ * (svd.uActive * Matrix.diagonal svd.sigma * svd.vActiveᵀ) *
              svd.vActive :=
                congrArg (fun M ↦ svd.uActiveᵀ * M * svd.vActive) svd.factorization
        _ = (svd.uActiveᵀ * svd.uActive) * Matrix.diagonal svd.sigma *
              (svd.vActiveᵀ * svd.vActive) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal svd.sigma := by
              rw [svd.uActive_orth, svd.vActive_orth, Matrix.one_mul, Matrix.mul_one]
    have hsurj : LinearMap.range (Matrix.diagonal svd.sigma).toEuclideanLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      refine ⟨WithLp.toLp 2 fun i ↦ (svd.sigma i)⁻¹ * y i, ?_⟩
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        mul_inv_cancel_left₀ (svd.sigma_pos i).ne']
    have hrank_diag : (Matrix.diagonal svd.sigma).rank = svd.rank := by
      rw [(Matrix.diagonal svd.sigma).rank_eq_finrank_range_toEuclideanLin, hsurj, finrank_top,
        finrank_euclideanSpace, Fintype.card_fin]
    rw [← hrank_diag, ← hdiag]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hge hle

/-- Closed-form SVD Moore–Penrose pseudoinverse `C⁺ = V_r * Σ_r⁻¹ * U_rᵀ`. -/
theorem pinv_eq (svd : MatrixSvd C) :
    C.pinv = svd.vActive * Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * svd.uActiveᵀ := by
  let D : Matrix (Fin svd.rank) (Fin svd.rank) ℝ := Matrix.diagonal svd.sigma
  let Dinv : Matrix (Fin svd.rank) (Fin svd.rank) ℝ := Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹)
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (svd.sigma_pos i).ne')
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (svd.sigma_pos i).ne')
  have hCG : C * (svd.vActive * Dinv * svd.uActiveᵀ) = svd.uActive * svd.uActiveᵀ := by
    calc C * (svd.vActive * Dinv * svd.uActiveᵀ)
        = (svd.uActive * D * svd.vActiveᵀ) * (svd.vActive * Dinv * svd.uActiveᵀ) :=
            congrArg (· * (svd.vActive * Dinv * svd.uActiveᵀ)) svd.factorization
      _ = svd.uActive * D * (svd.vActiveᵀ * svd.vActive) * Dinv * svd.uActiveᵀ := by
            simp only [Matrix.mul_assoc]
      _ = svd.uActive * (D * Dinv) * svd.uActiveᵀ := by
            rw [svd.vActive_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = svd.uActive * svd.uActiveᵀ := by rw [hDDinv, Matrix.mul_one]
  have hGC : (svd.vActive * Dinv * svd.uActiveᵀ) * C = svd.vActive * svd.vActiveᵀ := by
    calc (svd.vActive * Dinv * svd.uActiveᵀ) * C
        = (svd.vActive * Dinv * svd.uActiveᵀ) * (svd.uActive * D * svd.vActiveᵀ) :=
            congrArg ((svd.vActive * Dinv * svd.uActiveᵀ) * ·) svd.factorization
      _ = svd.vActive * Dinv * (svd.uActiveᵀ * svd.uActive) * D * svd.vActiveᵀ := by
            simp only [Matrix.mul_assoc]
      _ = svd.vActive * (Dinv * D) * svd.vActiveᵀ := by
            rw [svd.uActive_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = svd.vActive * svd.vActiveᵀ := by rw [hDinvD, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc C * (svd.vActive * Dinv * svd.uActiveᵀ) * C
        = (svd.uActive * svd.uActiveᵀ) * (svd.uActive * D * svd.vActiveᵀ) := by
            rw [hCG]; exact congrArg ((svd.uActive * svd.uActiveᵀ) * ·) svd.factorization
      _ = svd.uActive * (svd.uActiveᵀ * svd.uActive) * D * svd.vActiveᵀ := by
            simp only [Matrix.mul_assoc]
      _ = C := by rw [svd.uActive_orth, Matrix.mul_one, ← svd.factorization]
  · calc (svd.vActive * Dinv * svd.uActiveᵀ) * C * (svd.vActive * Dinv * svd.uActiveᵀ)
        = (svd.vActive * svd.vActiveᵀ) * (svd.vActive * Dinv * svd.uActiveᵀ) := by rw [hGC]
      _ = svd.vActive * (svd.vActiveᵀ * svd.vActive) * Dinv * svd.uActiveᵀ := by
            simp only [Matrix.mul_assoc]
      _ = svd.vActive * Dinv * svd.uActiveᵀ := by rw [svd.vActive_orth, Matrix.mul_one]
  · rw [hCG]
    change (svd.uActive * svd.uActiveᵀ)ᴴ = svd.uActive * svd.uActiveᵀ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  · rw [hGC]
    change (svd.vActive * svd.vActiveᵀ)ᴴ = svd.vActive * svd.vActiveᵀ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- The null-space orthogonal projector `C.nullSpaceProj = 1 - C⁺ * C` equals `V_⊥ * V_⊥ᵀ`. -/
theorem nullSpaceProj_eq (svd : MatrixSvd C) :
    C.nullSpaceProj = svd.vNull * svd.vNullᵀ := by
  have hGC : C.pinv * C = svd.vActive * svd.vActiveᵀ := by
    calc C.pinv * C
        = (svd.vActive * Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * svd.uActiveᵀ) *
            (svd.uActive * Matrix.diagonal svd.sigma * svd.vActiveᵀ) := by
              rw [svd.pinv_eq]; exact congrArg (_ * ·) svd.factorization
      _ = svd.vActive * Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) *
            (svd.uActiveᵀ * svd.uActive) * Matrix.diagonal svd.sigma * svd.vActiveᵀ := by
              simp only [Matrix.mul_assoc]
      _ = svd.vActive *
            (Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * Matrix.diagonal svd.sigma) *
            svd.vActiveᵀ := by
              rw [svd.uActive_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = svd.vActive * svd.vActiveᵀ := by
            have hinv : Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) *
                Matrix.diagonal svd.sigma = 1 := by
              rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
              exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (svd.sigma_pos i).ne')
            rw [hinv, Matrix.mul_one]
  rw [Matrix.nullSpaceProj_def, hGC, ← svd.v_complete, add_sub_cancel_left]

/-- Active coordinate vector `y = Σ_r⁻¹ * U_rᵀ * g ∈ ℝ^r` determined by `C β = g`. -/
noncomputable def reducedUnknown (svd : MatrixSvd C) (g : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin svd.rank) :=
  (Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * svd.uActiveᵀ).toEuclideanLin g

theorem reducedUnknown_def (svd : MatrixSvd C) (g : EuclideanSpace ℝ (Fin m)) :
    svd.reducedUnknown g =
      (Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * svd.uActiveᵀ).toEuclideanLin g := rfl

@[simp, grind =]
theorem reducedUnknown_apply (svd : MatrixSvd C) (g : EuclideanSpace ℝ (Fin m))
    (i : Fin svd.rank) :
    svd.reducedUnknown g i = (svd.sigma i)⁻¹ * ∑ k : Fin m, svd.uActive k i * g k := by
  simp only [reducedUnknown, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.diagonal_mul, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]

/-- Reduced interior collocation matrix `Ã = A * V_⊥ ∈ ℝ^{p × (n - r)}`. -/
def reducedMatrix (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin (n - svd.rank)) ℝ :=
  A * svd.vNull

theorem reducedMatrix_def (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ) :
    svd.reducedMatrix A = A * svd.vNull := rfl

@[simp, grind =]
theorem reducedMatrix_apply (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (i : Fin p) (k : Fin (n - svd.rank)) :
    svd.reducedMatrix A i k = ∑ j : Fin n, A i j * svd.vNull j k := by
  simp [reducedMatrix, Matrix.mul_apply]

/-- Reduced interior right-hand side `f̃ = f - A * V_r * y ∈ ℝ^p` (correcting the missing
factor `A` in `f - V_r * y` in `LSE.tex`). -/
noncomputable def reducedRhs (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  f - (A * svd.vActive).toEuclideanLin (svd.reducedUnknown g)

theorem reducedRhs_def (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m)) :
    svd.reducedRhs A f g = f - (A * svd.vActive).toEuclideanLin (svd.reducedUnknown g) := rfl

@[simp, grind =]
theorem reducedRhs_apply (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m)) (i : Fin p) :
    svd.reducedRhs A f g i =
      f i - ∑ k : Fin svd.rank, (∑ j : Fin n, A i j * svd.vActive j k) *
        svd.reducedUnknown g k := by
  simp [reducedRhs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]

/-- Reconstruct full parameter vector `β = V_r * y + V_⊥ * z ∈ ℝ^n` from `y ∈ ℝ^r` and
`z ∈ ℝ^{n - r}`. -/
noncomputable def reconstruct (svd : MatrixSvd C)
    (y : EuclideanSpace ℝ (Fin svd.rank)) (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    EuclideanSpace ℝ (Fin n) :=
  svd.vActive.toEuclideanLin y + svd.vNull.toEuclideanLin z

theorem reconstruct_def (svd : MatrixSvd C)
    (y : EuclideanSpace ℝ (Fin svd.rank)) (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    svd.reconstruct y z = svd.vActive.toEuclideanLin y + svd.vNull.toEuclideanLin z := rfl

@[simp, grind =]
theorem reconstruct_apply (svd : MatrixSvd C)
    (y : EuclideanSpace ℝ (Fin svd.rank)) (z : EuclideanSpace ℝ (Fin (n - svd.rank)))
    (j : Fin n) :
    svd.reconstruct y z j =
      (∑ k : Fin svd.rank, svd.vActive j k * y k) +
        (∑ k : Fin (n - svd.rank), svd.vNull j k * z k) := by
  simp [reconstruct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Every `β ∈ ℝ^n` decomposes orthogonally as `β = V_r * (V_rᵀ * β) + V_⊥ * (V_⊥ᵀ * β)`. -/
theorem reconstruct_vActive_vNull (svd : MatrixSvd C) (beta : EuclideanSpace ℝ (Fin n)) :
    svd.reconstruct (svd.vActiveᵀ.toEuclideanLin beta) (svd.vNullᵀ.toEuclideanLin beta) = beta := by
  rw [reconstruct_def]
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← LinearMap.add_apply, ← map_add, svd.v_complete, Matrix.toLpLin_one]
  rfl

/-- Minimum-norm LSE-ELM solution `β* = V_r * y + V_⊥ * (Ã⁺ * f̃)`. -/
noncomputable def solveConstrained (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  svd.reconstruct (svd.reducedUnknown g)
    ((svd.reducedMatrix A).pinv.toEuclideanLin (svd.reducedRhs A f g))

theorem solveConstrained_def (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m)) :
    svd.solveConstrained A f g =
      svd.reconstruct (svd.reducedUnknown g)
        ((svd.reducedMatrix A).pinv.toEuclideanLin (svd.reducedRhs A f g)) := rfl

end MatrixSvd

private lemma matrixSvd_orth_mul_self_prefix {a b : ℕ}
    (e : Fin a → EuclideanSpace ℝ (Fin a)) (he : Orthonormal ℝ e) (hb : b ≤ a) :
    (Matrix.of fun (i : Fin a) (j : Fin b) ↦ e ⟨j, lt_of_lt_of_le j.isLt hb⟩ i)ᵀ *
    (Matrix.of fun (i : Fin a) (j : Fin b) ↦ e ⟨j, lt_of_lt_of_le j.isLt hb⟩ i) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hinner := orthonormal_iff_ite.mp he
    ⟨i, lt_of_lt_of_le i.isLt hb⟩ ⟨j, lt_of_lt_of_le j.isLt hb⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hinner
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at hinner ⊢
    simpa only [mul_comm] using hinner
  · have hne : (⟨i, lt_of_lt_of_le i.isLt hb⟩ : Fin a) ≠ ⟨j, lt_of_lt_of_le j.isLt hb⟩ := by
      simp [Fin.ext_iff, Fin.val_ne_of_ne hij]
    simp only [hij, hne, ↓reduceIte] at hinner ⊢
    simpa only [mul_comm] using hinner

private lemma matrixSvd_orth_mul_self_suffix {a b : ℕ}
    (e : Fin a → EuclideanSpace ℝ (Fin a)) (he : Orthonormal ℝ e) (off : ℕ)
    (hoff : off + b ≤ a) :
    (Matrix.of fun (i : Fin a) (j : Fin b) ↦
      e ⟨off + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ i)ᵀ *
    (Matrix.of fun (i : Fin a) (j : Fin b) ↦
      e ⟨off + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ i) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hinner := orthonormal_iff_ite.mp he
    ⟨off + i, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt off) hoff⟩
    ⟨off + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hinner
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at hinner ⊢
    simpa only [mul_comm] using hinner
  · have hne : (⟨off + i, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt off) hoff⟩ : Fin a) ≠
        ⟨off + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ := by
      simp [Fin.ext_iff, Fin.val_ne_of_ne hij]
    simp only [hij, hne, ↓reduceIte] at hinner ⊢
    simpa only [mul_comm] using hinner

private lemma matrixSvd_orth_cross {a b c : ℕ}
    (e : Fin a → EuclideanSpace ℝ (Fin a)) (he : Orthonormal ℝ e)
    (hb : b ≤ a) (hc : b + c ≤ a) :
    (Matrix.of fun (i : Fin a) (j : Fin b) ↦ e ⟨j, lt_of_lt_of_le j.isLt hb⟩ i)ᵀ *
    (Matrix.of fun (i : Fin a) (j : Fin c) ↦
      e ⟨b + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt b) hc⟩ i) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
  have hinner := orthonormal_iff_ite.mp he
    ⟨i, lt_of_lt_of_le i.isLt hb⟩
    ⟨b + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt b) hc⟩
  have hne : (i : ℕ) ≠ b + j := by omega
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.ext_iff,
    hne, ↓reduceIte] at hinner
  simpa only [mul_comm] using hinner

private lemma ofLp_sum {ι : Type*} [Fintype ι] {a : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin a)) (i : Fin a) :
    (∑ k, f k).ofLp i = ∑ k, (f k).ofLp i := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma matrixSvd_orth_complete {a b : ℕ} (hb : b ≤ a)
    (e : Fin a → EuclideanSpace ℝ (Fin a)) (he_repr : ∀ x, ∑ k : Fin a, ⟪e k, x⟫_ℝ • e k = x) :
    (Matrix.of fun (i : Fin a) (j : Fin b) ↦ e ⟨j, lt_of_lt_of_le j.isLt hb⟩ i) *
      (Matrix.of fun (i : Fin a) (j : Fin b) ↦ e ⟨j, lt_of_lt_of_le j.isLt hb⟩ i)ᵀ +
    (Matrix.of fun (i : Fin a) (j : Fin (a - b)) ↦ e ⟨b + j, by omega⟩ i) *
      (Matrix.of fun (i : Fin a) (j : Fin (a - b)) ↦ e ⟨b + j, by omega⟩ i)ᵀ = 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  have hrepr := congrArg (fun v : EuclideanSpace ℝ (Fin a) ↦ v i)
    (he_repr (PiLp.single 2 j (1 : ℝ)))
  have hsingle_i : (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin a)) i =
      if i = j then 1 else 0 := by
    simp [PiLp.single_apply]
  have hinner_single : ∀ k : Fin a,
      ⟪e k, (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin a))⟫_ℝ = e k j := fun k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, PiLp.single_apply]
  rw [ofLp_sum] at hrepr
  simp only [PiLp.smul_apply, smul_eq_mul, hinner_single, hsingle_i] at hrepr
  let term : ℕ → ℝ := fun k ↦ if hk : k < a then e ⟨k, hk⟩ j * e ⟨k, hk⟩ i else 0
  have hpart := Finset.sum_range_add term b (a - b)
  rw [Nat.add_sub_of_le hb] at hpart
  have h1 : (∑ k : Fin b, e ⟨k, lt_of_lt_of_le k.isLt hb⟩ i *
      e ⟨k, lt_of_lt_of_le k.isLt hb⟩ j) = ∑ k ∈ Finset.range b, term k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hklt : (k : ℕ) < a := lt_of_lt_of_le k.isLt hb
    simp [term, hklt, mul_comm]
  have h2 : (∑ k : Fin (a - b), e ⟨b + k, by omega⟩ i * e ⟨b + k, by omega⟩ j) =
      ∑ k ∈ Finset.range (a - b), term (b + k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hklt : b + (k : ℕ) < a := by omega
    simp [term, hklt, mul_comm]
  have h3 : (∑ k : Fin a, e k j * e k i) = ∑ k ∈ Finset.range a, term k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [term, k.isLt]
  rw [h1, h2, ← hpart, ← h3, hrepr]

private lemma matrixSvd_factorization {m n r : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (hr_n : r ≤ n) (hr_m : r ≤ m)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) (w : Fin m → EuclideanSpace ℝ (Fin m))
    (sigma : Fin r → ℝ)
    (hcoord_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin m),
      C.toEuclideanLin x i = ∑ j : Fin r, sigma j * ⟪v ⟨j, lt_of_lt_of_le j.isLt hr_n⟩, x⟫_ℝ *
        w ⟨j, lt_of_lt_of_le j.isLt hr_m⟩ i) :
    C = (Matrix.of fun i (j : Fin r) ↦ w ⟨j, lt_of_lt_of_le j.isLt hr_m⟩ i) *
      Matrix.diagonal sigma *
      (Matrix.of fun i (j : Fin r) ↦ v ⟨j, lt_of_lt_of_le j.isLt hr_n⟩ i)ᵀ := by
  ext i y
  have h := hcoord_eq (PiLp.single 2 y (1 : ℝ)) i
  have hsingle : C.toEuclideanLin (PiLp.single 2 y (1 : ℝ)) i = C i y := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    change ∑ x : Fin n, C i x * (Pi.single y (1 : ℝ) : Fin n → ℝ) x = C i y
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hinner : ∀ j : Fin r,
      ⟪v ⟨j, lt_of_lt_of_le j.isLt hr_n⟩,
        (PiLp.single 2 y (1 : ℝ) : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      v ⟨j, lt_of_lt_of_le j.isLt hr_n⟩ y := fun j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, PiLp.single_apply]
  rw [hsingle] at h
  simp only [hinner] at h
  rw [h]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_reindex_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℕ} (e0 : OrthonormalBasis (Fin a) ℝ E) (hab : a = b) :
    ∃ e : Fin b → E, Orthonormal ℝ e ∧ (∀ x, ∑ k : Fin b, ⟪e k, x⟫_ℝ • e k = x) ∧
      ∀ (k : Fin b) (hk : (k : ℕ) < a), e k = e0 ⟨k, hk⟩ := by
  subst hab
  exact ⟨e0, e0.orthonormal, e0.sum_repr', fun k _ ↦ rfl⟩

/-- Every real matrix `C : Matrix (Fin m) (Fin n) ℝ` admits a `MatrixSvd C` decomposition. -/
theorem exists_matrixSvd {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    Nonempty (MatrixSvd C) := by
  obtain ⟨T, hT_eq⟩ : ∃ T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      T = C.toEuclideanLin := ⟨_, rfl⟩
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = Module.finrank ℝ (LinearMap.range T) := ⟨_, rfl⟩
  have hfin_dom : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)).trans (Fintype.card_fin n)
  have hfin_cod : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m :=
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin m)).trans (Fintype.card_fin m)
  have hr_n : r ≤ n :=
    calc r = Module.finrank ℝ (LinearMap.range T) := hr_eq
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := T.finrank_range_le
      _ = n := hfin_dom
  have hr_m : r ≤ m :=
    calc r = Module.finrank ℝ (LinearMap.range T) := hr_eq
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.finrank_le _
      _ = m := hfin_cod
  obtain ⟨v, hv_orth, hv_repr, hv_eq⟩ := exists_reindex_orthonormal T.rightSingularBasis hfin_dom
  obtain ⟨w0, hw0⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  obtain ⟨w, hw_orth, hw_repr, hw_eq⟩ := exists_reindex_orthonormal w0 hfin_cod
  obtain ⟨sigma, hsigma_eq⟩ : ∃ s : Fin r → ℝ, s = fun j : Fin r ↦ T.singularValues j := ⟨_, rfl⟩
  have hsigma_pos : ∀ j : Fin r, 0 < sigma j := fun j ↦ by
    rw [hsigma_eq]
    have hnn : 0 ≤ T.singularValues j := T.singularValues_nonneg j
    have hne : T.singularValues j ≠ 0 := by
      rw [ne_eq, T.singularValues_eq_zero_iff_le_finrank_range, ← hr_eq]
      exact not_le_of_gt j.isLt
    exact lt_of_le_of_ne hnn hne.symm
  have hcoord_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin m),
      C.toEuclideanLin x i = ∑ j : Fin r, sigma j * ⟪v ⟨j, lt_of_lt_of_le j.isLt hr_n⟩, x⟫_ℝ *
        w ⟨j, lt_of_lt_of_le j.isLt hr_m⟩ i := by
    intro x i
    have hexp := T.apply_eq_sum_singularValues_smul x
    have hcoord : C.toEuclideanLin x i =
        ∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          T.singularValues k * ⟪T.rightSingularBasis k, x⟫_ℝ * T.leftSingularVector k i := by
      have h0 : C.toEuclideanLin x i = (T x).ofLp i := by rw [hT_eq]
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) hexp
      rw [ofLp_sum] at h1
      refine h0.trans (h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
      simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [hcoord]
    let g : ℕ → ℝ := fun k ↦
      if hk : k < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) then
        T.singularValues k * ⟪T.rightSingularBasis ⟨k, hk⟩, x⟫_ℝ * T.leftSingularVector ⟨k, hk⟩ i
      else 0
    have hg_lt : ∀ (k : ℕ) (hk : k < Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        g k = T.singularValues k * ⟪T.rightSingularBasis ⟨k, hk⟩, x⟫_ℝ *
          T.leftSingularVector ⟨k, hk⟩ i :=
      fun k hk ↦ by simp only [g, hk, ↓reduceDIte]
    have hsum1 :
        (∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          T.singularValues k * ⟪T.rightSingularBasis k, x⟫_ℝ * T.leftSingularVector k i) =
        ∑ k ∈ Finset.range (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ (hg_lt k k.isLt).symm
    have hsum2 :
        (∑ j : Fin r, sigma j * ⟪v ⟨j, lt_of_lt_of_le j.isLt hr_n⟩, x⟫_ℝ *
          w ⟨j, lt_of_lt_of_le j.isLt hr_m⟩ i) =
        ∑ k ∈ Finset.range r, g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_dom : (j : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [hfin_dom]; exact lt_of_lt_of_le j.isLt hr_n
      have hj_cod : (j : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
        rw [hfin_cod]; exact lt_of_lt_of_le j.isLt hr_m
      have hvj : v ⟨j, lt_of_lt_of_le j.isLt hr_n⟩ = T.rightSingularBasis ⟨j, hj_dom⟩ :=
        hv_eq ⟨j, lt_of_lt_of_le j.isLt hr_n⟩ hj_dom
      have hsv : T.singularValues (j : ℕ) ≠ 0 := by
        rw [← congrFun hsigma_eq j]
        exact (hsigma_pos j).ne'
      have hwj : w ⟨j, lt_of_lt_of_le j.isLt hr_m⟩ = T.leftSingularVector ⟨j, hj_dom⟩ :=
        (hw_eq ⟨j, lt_of_lt_of_le j.isLt hr_m⟩ hj_cod).trans
          (hw0 ⟨j, hj_dom⟩ ⟨j, hj_cod⟩ rfl hsv)
      rw [hg_lt j hj_dom, congrFun hsigma_eq j, hvj, hwj]
    rw [hsum1, hsum2]
    have hr_dom : r ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [hfin_dom]; exact hr_n
    symm
    refine Finset.sum_subset (Finset.range_mono hr_dom) fun k hk_dom hk_r ↦ ?_
    rw [Finset.mem_range] at hk_dom hk_r
    have hge : r ≤ k := not_lt.mp hk_r
    have hzero : T.singularValues k = 0 :=
      (T.singularValues_eq_zero_iff_le_finrank_range).mpr (hr_eq ▸ hge)
    rw [hg_lt k hk_dom, hzero, zero_mul, zero_mul]
  exact ⟨{
    rank := r
    rank_le_left := hr_m
    rank_le_right := hr_n
    uActive := Matrix.of fun i j ↦ w ⟨j, lt_of_lt_of_le j.isLt hr_m⟩ i
    uNull := Matrix.of fun i j ↦ w ⟨r + j, by omega⟩ i
    vActive := Matrix.of fun i j ↦ v ⟨j, lt_of_lt_of_le j.isLt hr_n⟩ i
    vNull := Matrix.of fun i j ↦ v ⟨r + j, by omega⟩ i
    sigma := sigma
    sigma_pos := hsigma_pos
    uActive_orth := matrixSvd_orth_mul_self_prefix w hw_orth hr_m
    uNull_orth := matrixSvd_orth_mul_self_suffix w hw_orth r (by omega)
    uActive_mul_uNull := matrixSvd_orth_cross w hw_orth hr_m (by omega)
    u_complete := matrixSvd_orth_complete hr_m w hw_repr
    vActive_orth := matrixSvd_orth_mul_self_prefix v hv_orth hr_n
    vNull_orth := matrixSvd_orth_mul_self_suffix v hv_orth r (by omega)
    vActive_mul_vNull := matrixSvd_orth_cross v hv_orth hr_n (by omega)
    v_complete := matrixSvd_orth_complete hr_n v hv_repr
    factorization := matrixSvd_factorization C hr_n hr_m v w sigma hcoord_eq
  }⟩

end MatrixSvd

end Papers.arxiv_2503_19185
