module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmaria Viola, Alessandro Della Pia,
   Ioannis Kevrekidis, Lucia Russo, Constantinos Siettos, "PDE-Free Mass-Constrained Learning of
   Complex Systems with Hidden States", arXiv:2510.17657v3,
   https://arxiv.org/abs/2510.17657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Diffusion Maps Manifold Encoding and Mass-Conserving $k$-NN Pre-Image Lifting

This module formalizes the nonlinear manifold learning (Diffusion Maps) encoding and the
mass-conserving $k$-nearest neighbors ($k$-NN) pre-image lifting operator developed in
Section 2.1.2 of Viola, Della Pia, Kevrekidis, Russo, and Siettos (`arXiv:2510.17657v3`), proved
in standard Lean axioms:

1. **Gaussian affinity kernel and affinity matrix**: the Euclidean Gaussian similarity kernel
   $k(\mathbf{x}_i, \mathbf{x}_j) = \exp(-\|\mathbf{x}_i - \mathbf{x}_j\|^2 / \varepsilon^2)$ and
   affinity matrix $\mathbf{A}$, symmetry, unit diagonal, strict positivity, upper bound by $1$,
   metric identity $k(\mathbf{x}, \mathbf{y}) = 1 \iff \mathbf{x} = \mathbf{y}$ for
   $\varepsilon \ne 0$, unconditional positive semidefiniteness, and strict positive definiteness
   for pairwise distinct snapshots when $\varepsilon > 0$.
2. **Degree matrix, row-stochastic Markov matrix, and symmetric conjugate**: node degrees
   $\mathrm{deg}(\mathbf{x}_i) = \sum_{j=1}^M a_{ij} \ge 1$, diagonal degree matrices
   $\mathbf{D}, \mathbf{D}^{1/2}, \mathbf{D}^{-1/2}$, the row-normalized Markov transition matrix
   $\mathbf{M} = \mathbf{D}^{-1}\mathbf{A}$ with entries
   $\mu_{ij} = k(\mathbf{x}_i, \mathbf{x}_j) / \mathrm{deg}(\mathbf{x}_i)$, strict positivity,
   row-stochasticity, reversible detailed balance, and similarity to the symmetric
   positive-(semi)definite matrix $\hat{\mathbf{M}} = \mathbf{D}^{-1/2}\mathbf{A}\mathbf{D}^{-1/2}$.
3. **Biorthogonal spectral decomposition, Diffusion Map embedding, Nyström extension, and diffusion
   distance**: nonincreasing eigenvalues $\lambda_k \in [0, 1]$ (with $\lambda_k > 0$ for distinct
   snapshots and $\varepsilon > 0$, and leading trivial eigenvalue $\lambda_0 = 1$ with constant
   right eigenvector $\mathbf{u}_0$ for $M \ge 1$), biorthogonal right and left eigenvectors
   $\mathbf{u}_k, \mathbf{w}_k$, the outer-product expansion
   $\mathbf{M}^t = \sum_{k=1}^M \lambda_k^t \mathbf{u}_k \mathbf{w}_k^\top$, a concrete
   crowd-density counterexample showing that for every $\varepsilon \ne 0$ the transposed outer
   product $\sum_{k=1}^M \lambda_k \mathbf{w}_k \mathbf{u}_k^\top$ equals
   $\mathbf{M}^\top \ne \mathbf{M}$, the $d$-dimensional Diffusion Map embedding $\varPhi_t$
   retaining the $d$ largest non-trivial modes ($d + 1 \le M$, skipping the constant mode $k = 0$),
   the Nyström out-of-sample extension, and the Coifman--Lafon spectral Parseval identity,
   truncation residual, full non-trivial isometry ($d + 1 = M$), and injectivity for squared
   diffusion distance $D_t^2(\mathbf{x}_i, \mathbf{x}_j)$.
4. **$k$-NN pre-image lifting and mass conservation**: exact $K$-nearest neighbor embeddings
   `IsKNearestNeighbors` with unconditional existence for $K \le M$, convex interpolation weights
   `IsConvexWeights` and regularized inverse-distance weights `knnKernelWeights`, the $k$-NN
   decoder $\mathcal{L}(\mathbf{y}^*) = \sum_{k=1}^K b_k \mathbf{x}_{S(k)}$, and preservation of
   total mass and nonnegativity on normalized crowd-density snapshots.

## Main declarations

* `Papers.«arxiv-2510.17657».dmGaussianKernel`, `Papers.«arxiv-2510.17657».dmAffinityMatrix`,
  `Papers.«arxiv-2510.17657».posSemidef_dmAffinityMatrix`,
  `Papers.«arxiv-2510.17657».posDef_dmAffinityMatrix`
* `Papers.«arxiv-2510.17657».dmDegree`, `Papers.«arxiv-2510.17657».dmDegreeMatrix`,
  `Papers.«arxiv-2510.17657».dmSqrtDegreeMatrix`, `Papers.«arxiv-2510.17657».dmInvSqrtDegreeMatrix`,
  `Papers.«arxiv-2510.17657».dmMarkovMatrix`, `Papers.«arxiv-2510.17657».dmSymmMatrix`,
  `Papers.«arxiv-2510.17657».posDef_dmSymmMatrix`
* `Papers.«arxiv-2510.17657».dmEigenvalue`, `Papers.«arxiv-2510.17657».dmRightEigenvec`,
  `Papers.«arxiv-2510.17657».dmRightEigenvec_zero_eq`, `Papers.«arxiv-2510.17657».dmLeftEigenvec`,
  `Papers.«arxiv-2510.17657».dmMarkovMatrix_eq_sum_vecMulVec`,
  `Papers.«arxiv-2510.17657».dmMarkovMatrix_pow_eq_sum_vecMulVec`,
  `Papers.«arxiv-2510.17657».exists_dmMarkovMatrix_ne_sum_left_right_outer`
* `Papers.«arxiv-2510.17657».dmDiffusionDistSq`, `Papers.«arxiv-2510.17657».dmEmbed`,
  `Papers.«arxiv-2510.17657».dmNystromEigenvec`, `Papers.«arxiv-2510.17657».dmNystromEmbed`,
  `Papers.«arxiv-2510.17657».dmDiffusionDistSq_eq_sum_spectral`,
  `Papers.«arxiv-2510.17657».norm_dmEmbed_sub_sq_eq_dmDiffusionDistSq`,
  `Papers.«arxiv-2510.17657».injective_dmEmbed_of_injective`
* `Papers.«arxiv-2510.17657».IsKNearestNeighbors`,
  `Papers.«arxiv-2510.17657».exists_isKNearestNeighbors`,
  `Papers.«arxiv-2510.17657».IsConvexWeights`, `Papers.«arxiv-2510.17657».knnKernelWeights`,
  `Papers.«arxiv-2510.17657».knnDecode`, `Papers.«arxiv-2510.17657».knnDecode_sum_eq_one`,
  `Papers.«arxiv-2510.17657».knnDecode_nonneg`

## Source correspondence

`main_revised.tex` (`arXiv:2510.17657v3`), Section 2.1.2
(`\label{subsubsec:DMs}`, Eqs. (17)--(26)):
* `\label{eq:affinity_matrix}` (Eq. (17)): `dmGaussianKernel`, `dmAffinityMatrix`,
  `posSemidef_dmAffinityMatrix`, `posDef_dmAffinityMatrix`.
* `\label{eq:Markovian_matrix}` and Eqs. (18)--(20): `dmDegree`, `dmDegreeMatrix`,
  `dmMarkovMatrix`, `dmMarkovMatrix_apply`, `dmMarkovMatrix_row_sum`, `dmSymmMatrix`,
  `dmMarkovMatrix_eq_conj_dmSymmMatrix`.
* Spectral decomposition and Diffusion Map embedding (Eqs. (21)--(24)):
  `dmEigenvalue`, `dmRightEigenvec`, `dmRightEigenvec_zero_eq`, `dmLeftEigenvec`,
  `dmMarkovMatrix_eq_sum_vecMulVec`, `exists_dmMarkovMatrix_ne_sum_left_right_outer`,
  `dmDiffusionDistSq`, `dmEmbed`, `dmNystromEmbed`, `dmDiffusionDistSq_eq_sum_spectral`,
  `dmDiffusionDistSq_eq_norm_dmEmbed_sub_sq_add_tail`,
  `norm_dmEmbed_sub_sq_eq_dmDiffusionDistSq`, `norm_dmEmbed_sub_sq_le_dmDiffusionDistSq`,
  `injective_dmEmbed_of_injective`.
* Proposition 2 and Eqs. (25)--(26): `IsKNearestNeighbors`,
  `exists_isKNearestNeighbors`, `IsConvexWeights`, `knnKernelWeights`, `knnDecode`,
  `knnDecode_sum_eq_one`, `knnDecode_nonneg`.
-/

public section

open Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2510_17657

/-! ### 1. Gaussian Affinity Kernel and Affinity Matrix -/

/-- The Gaussian similarity kernel
$k(\mathbf{x}, \mathbf{y}) = \exp(-\|\mathbf{x} - \mathbf{y}\|^2 / \varepsilon^2)$ on
`EuclideanSpace ℝ (Fin N)` with bandwidth parameter $\varepsilon \in \mathbb{R}$. -/
noncomputable def dmGaussianKernel {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / ε ^ 2)

/-- Definitional formula for `dmGaussianKernel`. -/
theorem dmGaussianKernel_def {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    dmGaussianKernel ε x y = Real.exp (-‖x - y‖ ^ 2 / ε ^ 2) := by rfl

private lemma dmGaussianKernel_eq_radialBasis {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    dmGaussianKernel ε x y = RadialBasis.gaussianKernel (1 / ε ^ 2) x y := by
  rw [dmGaussianKernel_def, RadialBasis.gaussianKernel_def]; congr 1; ring

/-- Symmetry of the Gaussian affinity kernel:
$k(\mathbf{x}, \mathbf{y}) = k(\mathbf{y}, \mathbf{x})$. -/
theorem dmGaussianKernel_symm {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    dmGaussianKernel ε x y = dmGaussianKernel ε y x := by
  rw [dmGaussianKernel_def, dmGaussianKernel_def, norm_sub_rev]

/-- Unit self-similarity of the Gaussian affinity kernel: $k(\mathbf{x}, \mathbf{x}) = 1$. -/
@[simp, grind =]
theorem dmGaussianKernel_self {N : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dmGaussianKernel ε x x = 1 := by simp [dmGaussianKernel_def]

/-- Strict positivity of the Gaussian affinity kernel: $0 < k(\mathbf{x}, \mathbf{y})$. -/
theorem dmGaussianKernel_pos {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    0 < dmGaussianKernel ε x y := Real.exp_pos _

/-- Nonnegativity of the Gaussian affinity kernel. -/
theorem dmGaussianKernel_nonneg {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ dmGaussianKernel ε x y := (dmGaussianKernel_pos ε x y).le

/-- Upper bound $k(\mathbf{x}, \mathbf{y}) \le 1$ on the Gaussian affinity kernel. -/
theorem dmGaussianKernel_le_one {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    dmGaussianKernel ε x y ≤ 1 := by
  rw [dmGaussianKernel_def, Real.exp_le_one_iff, neg_div]; exact neg_nonpos.mpr (by positivity)

/-- For any nonzero bandwidth $\varepsilon \ne 0$, the Gaussian affinity kernel equals $1$ if and
only if the two points coincide. -/
theorem dmGaussianKernel_eq_one_iff {N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (x y : EuclideanSpace ℝ (Fin N)) :
    dmGaussianKernel ε x y = 1 ↔ x = y := by
  rw [dmGaussianKernel_def, Real.exp_eq_one_iff, div_eq_zero_iff]; simp [hε, sub_eq_zero]

/-- The $M \times M$ Diffusion Maps affinity matrix
$\mathbf{A}_{ij} = k(\mathbf{x}_i, \mathbf{x}_j)$ of a snapshot family
`x : Fin M → EuclideanSpace ℝ (Fin N)`. -/
noncomputable def dmAffinityMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ dmGaussianKernel ε (x i) (x j)

/-- Definitional formula for `dmAffinityMatrix`. -/
theorem dmAffinityMatrix_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmAffinityMatrix ε x = Matrix.of fun i j ↦ dmGaussianKernel ε (x i) (x j) := by rfl

/-- Entrywise evaluation of `dmAffinityMatrix`. -/
@[simp, grind =]
theorem dmAffinityMatrix_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : dmAffinityMatrix ε x i j = dmGaussianKernel ε (x i) (x j) := by rfl

/-- Transpose symmetry of the affinity matrix: $\mathbf{A}^\top = \mathbf{A}$. -/
theorem dmAffinityMatrix_transpose {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmAffinityMatrix ε x)ᵀ = dmAffinityMatrix ε x := by ext i j; simp [dmGaussianKernel_symm]

/-- Symmetry (`Matrix.IsSymm`) of `dmAffinityMatrix`. -/
theorem isSymm_dmAffinityMatrix {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmAffinityMatrix ε x).IsSymm := dmAffinityMatrix_transpose ε x

/-- Hermitian symmetry (`Matrix.IsHermitian`) of `dmAffinityMatrix`. -/
theorem isHermitian_dmAffinityMatrix {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmAffinityMatrix ε x).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simp [dmGaussianKernel_symm]

/-- Every diagonal entry of `dmAffinityMatrix` equals $1$. -/
theorem dmAffinityMatrix_diag {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i : Fin M) : dmAffinityMatrix ε x i i = 1 := by simp

/-- Strict positivity of every entry of `dmAffinityMatrix`. -/
theorem dmAffinityMatrix_pos {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : 0 < dmAffinityMatrix ε x i j := dmGaussianKernel_pos ε (x i) (x j)

/-- Upper bound $\mathbf{A}_{ij} \le 1$ on every entry of `dmAffinityMatrix`. -/
theorem dmAffinityMatrix_le_one {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : dmAffinityMatrix ε x i j ≤ 1 := dmGaussianKernel_le_one ε (x i) (x j)

/-- Unconditional positive semidefiniteness of `dmAffinityMatrix` for every bandwidth
$\varepsilon \in \mathbb{R}$ and every snapshot configuration. -/
theorem posSemidef_dmAffinityMatrix {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmAffinityMatrix ε x).PosSemidef := by
  have heq : dmAffinityMatrix ε x =
      fun i j : Fin M ↦ Real.exp (-((1 / ε ^ 2) * ‖x i - x j‖ ^ 2)) := by
    ext i j; simp only [dmAffinityMatrix_apply, dmGaussianKernel_def]; congr 1; ring
  exact heq ▸ Matrix.posSemidef_rexp_neg_mul_sq_norm_comp x (by positivity)

/-- **Strict positive definiteness of the Diffusion Maps affinity matrix**: for any positive
bandwidth $\varepsilon > 0$ and pairwise distinct snapshots `Function.Injective x`,
`dmAffinityMatrix ε x` is strictly positive definite. -/
theorem posDef_dmAffinityMatrix {N M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Fin M → EuclideanSpace ℝ (Fin N)} (hx : Function.Injective x) :
    (dmAffinityMatrix ε x).PosDef := by
  have heq : dmAffinityMatrix ε x =
      Matrix.of fun i j : Fin M ↦ RadialBasis.gaussianKernel (1 / ε ^ 2) (x i) (x j) := by
    ext i j; exact dmGaussianKernel_eq_radialBasis ε (x i) (x j)
  exact heq ▸ (RadialBasis.isStrictlyPosDefKernel_gaussianKernel
    (V := EuclideanSpace ℝ (Fin N)) (t := 1 / ε ^ 2) (by positivity)).posDef_of_injective hx

/-! ### 2. Degree Matrix, Markov Transition Matrix, and Symmetrized Conjugate -/

/-- The kernel degree $\mathrm{deg}(\mathbf{x}_i) = \sum_{j=1}^M \mathbf{A}_{ij}$ of snapshot
$i$. -/
noncomputable def dmDegree {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i : Fin M) : ℝ := ∑ j : Fin M, dmAffinityMatrix ε x i j

/-- Definitional formula for `dmDegree`. -/
theorem dmDegree_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    dmDegree ε x i = ∑ j : Fin M, dmAffinityMatrix ε x i j := by rfl

/-- Every node degree satisfies $1 \le \mathrm{deg}(\mathbf{x}_i)$ because $a_{ii} = 1$ and all
off-diagonal affinities are nonnegative. -/
theorem one_le_dmDegree {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    1 ≤ dmDegree ε x i := by
  rw [dmDegree_def, ← dmAffinityMatrix_diag ε x i]
  exact Finset.single_le_sum (fun j _ ↦ (dmAffinityMatrix_pos ε x i j).le) (Finset.mem_univ i)

/-- Strict positivity $0 < \mathrm{deg}(\mathbf{x}_i)$ of every node degree. -/
theorem dmDegree_pos {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    0 < dmDegree ε x i := zero_lt_one.trans_le (one_le_dmDegree ε x i)

/-- Every node degree is nonzero. -/
theorem dmDegree_ne_zero {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    dmDegree ε x i ≠ 0 := (dmDegree_pos ε x i).ne'

/-- Strict positivity of $\sqrt{\mathrm{deg}(\mathbf{x}_i)}$. -/
theorem sqrt_dmDegree_pos {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    0 < Real.sqrt (dmDegree ε x i) := Real.sqrt_pos.mpr (dmDegree_pos ε x i)

/-- Nonvanishing of $\sqrt{\mathrm{deg}(\mathbf{x}_i)}$. -/
theorem sqrt_dmDegree_ne_zero {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i : Fin M) : Real.sqrt (dmDegree ε x i) ≠ 0 := (sqrt_dmDegree_pos ε x i).ne'

/-- The diagonal degree matrix $\mathbf{D} = \mathrm{diag}(\mathrm{deg}(\mathbf{x}_1), \dots,
\mathrm{deg}(\mathbf{x}_M))$. -/
noncomputable def dmDegreeMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (dmDegree ε x)

/-- Definitional formula for `dmDegreeMatrix`. -/
theorem dmDegreeMatrix_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmDegreeMatrix ε x = Matrix.diagonal (dmDegree ε x) := by rfl

/-- Entrywise evaluation of `dmDegreeMatrix`. -/
@[simp, grind =]
theorem dmDegreeMatrix_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : dmDegreeMatrix ε x i j = if i = j then dmDegree ε x i else 0 := by
  simp [dmDegreeMatrix_def, Matrix.diagonal_apply]

/-- The diagonal square-root degree matrix $\mathbf{D}^{1/2}$. -/
noncomputable def dmSqrtDegreeMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (dmDegree ε x i)

/-- Definitional formula for `dmSqrtDegreeMatrix`. -/
theorem dmSqrtDegreeMatrix_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmSqrtDegreeMatrix ε x = Matrix.diagonal fun i ↦ Real.sqrt (dmDegree ε x i) := by rfl

/-- Entrywise evaluation of `dmSqrtDegreeMatrix`. -/
@[simp, grind =]
theorem dmSqrtDegreeMatrix_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) :
    dmSqrtDegreeMatrix ε x i j = if i = j then Real.sqrt (dmDegree ε x i) else 0 := by
  simp [dmSqrtDegreeMatrix_def, Matrix.diagonal_apply]

/-- The diagonal inverse square-root degree matrix $\mathbf{D}^{-1/2}$. -/
noncomputable def dmInvSqrtDegreeMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (dmDegree ε x i))⁻¹

/-- Definitional formula for `dmInvSqrtDegreeMatrix`. -/
theorem dmInvSqrtDegreeMatrix_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmInvSqrtDegreeMatrix ε x = Matrix.diagonal fun i ↦ (Real.sqrt (dmDegree ε x i))⁻¹ := by rfl

/-- Entrywise evaluation of `dmInvSqrtDegreeMatrix`. -/
@[simp, grind =]
theorem dmInvSqrtDegreeMatrix_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) :
    dmInvSqrtDegreeMatrix ε x i j = if i = j then (Real.sqrt (dmDegree ε x i))⁻¹ else 0 := by
  simp [dmInvSqrtDegreeMatrix_def, Matrix.diagonal_apply]

/-- Explicit diagonal inverse formula
$\mathbf{D}^{-1} = \mathrm{diag}(\mathrm{deg}(\mathbf{x}_i)^{-1})$. -/
theorem dmDegreeMatrix_inv {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmDegreeMatrix ε x)⁻¹ = Matrix.diagonal fun i ↦ (dmDegree ε x i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [dmDegreeMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (dmDegree_ne_zero ε x i)

/-- $\mathbf{D}^{-1/2} \mathbf{D}^{1/2} = \mathbf{I}_M$. -/
@[simp, grind =]
theorem dmInvSqrtDegreeMatrix_mul_dmSqrtDegreeMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmInvSqrtDegreeMatrix ε x * dmSqrtDegreeMatrix ε x = 1 := by
  rw [dmInvSqrtDegreeMatrix_def, dmSqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext i; exact inv_mul_cancel₀ (sqrt_dmDegree_ne_zero ε x i)

/-- $\mathbf{D}^{1/2} \mathbf{D}^{-1/2} = \mathbf{I}_M$. -/
@[simp, grind =]
theorem dmSqrtDegreeMatrix_mul_dmInvSqrtDegreeMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmSqrtDegreeMatrix ε x * dmInvSqrtDegreeMatrix ε x = 1 := by
  rw [dmInvSqrtDegreeMatrix_def, dmSqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (sqrt_dmDegree_ne_zero ε x i)

/-- $\mathbf{D}^{-1/2} \mathbf{D}^{-1/2} = \mathbf{D}^{-1}$. -/
theorem dmInvSqrtDegreeMatrix_mul_self {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmInvSqrtDegreeMatrix ε x * dmInvSqrtDegreeMatrix ε x = (dmDegreeMatrix ε x)⁻¹ := by
  rw [dmInvSqrtDegreeMatrix_def, dmDegreeMatrix_inv, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; rw [← mul_inv, Real.mul_self_sqrt (dmDegree_pos ε x i).le]

/-- The row-normalized Diffusion Maps Markov transition matrix
$\mathbf{M} = \mathbf{D}^{-1} \mathbf{A}$. -/
noncomputable def dmMarkovMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  (dmDegreeMatrix ε x)⁻¹ * dmAffinityMatrix ε x

/-- Definitional formula for `dmMarkovMatrix`. -/
theorem dmMarkovMatrix_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmMarkovMatrix ε x = (dmDegreeMatrix ε x)⁻¹ * dmAffinityMatrix ε x := by rfl

/-- Entrywise transition probability formula
$\mu_{ij} = k(\mathbf{x}_i, \mathbf{x}_j) / \mathrm{deg}(\mathbf{x}_i)$. -/
@[simp, grind =]
theorem dmMarkovMatrix_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : dmMarkovMatrix ε x i j = dmGaussianKernel ε (x i) (x j) / dmDegree ε x i := by
  rw [dmMarkovMatrix_def, dmDegreeMatrix_inv, Matrix.diagonal_mul, dmAffinityMatrix_apply,
    div_eq_inv_mul]

/-- Strict positivity $0 < \mu_{ij}$ of every Markov transition probability. -/
theorem dmMarkovMatrix_pos {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin M) :
    0 < dmMarkovMatrix ε x i j := by
  rw [dmMarkovMatrix_apply]; exact div_pos (dmGaussianKernel_pos ε (x i) (x j)) (dmDegree_pos ε x i)

/-- Upper bound $\mu_{ij} \le 1$ on every Markov transition probability. -/
theorem dmMarkovMatrix_le_one {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : dmMarkovMatrix ε x i j ≤ 1 := by
  rw [dmMarkovMatrix_apply, div_le_one (dmDegree_pos ε x i), dmDegree_def]
  exact Finset.single_le_sum (fun k _ ↦ (dmAffinityMatrix_pos ε x i k).le) (Finset.mem_univ j)

/-- Row-stochasticity of `dmMarkovMatrix`: every row sums to $1$. -/
theorem dmMarkovMatrix_row_sum {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i : Fin M) : ∑ j : Fin M, dmMarkovMatrix ε x i j = 1 := by
  simp_rw [dmMarkovMatrix_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (dmDegree_ne_zero ε x i)

/-- Right constant eigenvector $\mathbf{M} \mathbf{1}_M = \mathbf{1}_M$. -/
theorem dmMarkovMatrix_mulVec_ones {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmMarkovMatrix ε x *ᵥ (fun _ : Fin M ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  ext i; simpa [Matrix.mulVec, dotProduct] using dmMarkovMatrix_row_sum ε x i

/-- Reversible detailed balance with respect to node degrees:
$\mathrm{deg}(\mathbf{x}_i) \mu_{ij} = \mathrm{deg}(\mathbf{x}_j) \mu_{ji}$. -/
theorem dmMarkovMatrix_detailed_balance {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) :
    dmDegree ε x i * dmMarkovMatrix ε x i j = dmDegree ε x j * dmMarkovMatrix ε x j i := by
  rw [dmMarkovMatrix_apply, dmMarkovMatrix_apply, mul_div_cancel₀ _ (dmDegree_ne_zero ε x i),
    mul_div_cancel₀ _ (dmDegree_ne_zero ε x j), dmGaussianKernel_symm]

/-- Stationary degree distribution
$(\mathbf{M}^\top \mathrm{deg})_j = \mathrm{deg}(\mathbf{x}_j)$. -/
theorem dmMarkovMatrix_transpose_mulVec_dmDegree {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmMarkovMatrix ε x)ᵀ *ᵥ dmDegree ε x = dmDegree ε x := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hbal : ∀ i : Fin M,
      dmMarkovMatrix ε x i j * dmDegree ε x i = dmDegree ε x j * dmMarkovMatrix ε x j i :=
    fun i ↦ by rw [mul_comm, dmMarkovMatrix_detailed_balance]
  simp_rw [hbal, ← Finset.mul_sum, dmMarkovMatrix_row_sum, mul_one]

/-- The symmetric conjugate matrix
$\hat{\mathbf{M}} = \mathbf{D}^{-1/2} \mathbf{A} \mathbf{D}^{-1/2}$. -/
noncomputable def dmSymmMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  dmInvSqrtDegreeMatrix ε x * dmAffinityMatrix ε x * dmInvSqrtDegreeMatrix ε x

/-- Definitional formula for `dmSymmMatrix`. -/
theorem dmSymmMatrix_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmSymmMatrix ε x =
      dmInvSqrtDegreeMatrix ε x * dmAffinityMatrix ε x * dmInvSqrtDegreeMatrix ε x := by rfl

/-- Entrywise evaluation of `dmSymmMatrix`. -/
@[simp, grind =]
theorem dmSymmMatrix_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin M) :
    dmSymmMatrix ε x i j = (Real.sqrt (dmDegree ε x i))⁻¹ * dmGaussianKernel ε (x i) (x j) *
      (Real.sqrt (dmDegree ε x j))⁻¹ := by
  rw [dmSymmMatrix_def, dmInvSqrtDegreeMatrix_def]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, dmAffinityMatrix_apply]

/-- Transpose symmetry of `dmSymmMatrix`. -/
theorem dmSymmMatrix_transpose {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmSymmMatrix ε x)ᵀ = dmSymmMatrix ε x := by
  ext i j
  simp only [Matrix.transpose_apply, dmSymmMatrix_apply, dmGaussianKernel_symm ε (x j) (x i)]; ring

/-- Symmetry (`Matrix.IsSymm`) of `dmSymmMatrix`. -/
theorem isSymm_dmSymmMatrix {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmSymmMatrix ε x).IsSymm := dmSymmMatrix_transpose ε x

/-- Hermitian symmetry (`Matrix.IsHermitian`) of `dmSymmMatrix`. -/
theorem isHermitian_dmSymmMatrix {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmSymmMatrix ε x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact dmSymmMatrix_transpose ε x

/-- Similarity identity $\mathbf{M} = \mathbf{D}^{-1/2} \hat{\mathbf{M}} \mathbf{D}^{1/2}$. -/
theorem dmMarkovMatrix_eq_conj_dmSymmMatrix {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmMarkovMatrix ε x =
      dmInvSqrtDegreeMatrix ε x * dmSymmMatrix ε x * dmSqrtDegreeMatrix ε x := by
  rw [dmSymmMatrix_def]
  calc
    dmMarkovMatrix ε x
      = ((dmDegreeMatrix ε x)⁻¹ * dmAffinityMatrix ε x) * 1 := by rw [Matrix.mul_one]; rfl
    _ = (dmInvSqrtDegreeMatrix ε x * dmInvSqrtDegreeMatrix ε x) * dmAffinityMatrix ε x *
          (dmInvSqrtDegreeMatrix ε x * dmSqrtDegreeMatrix ε x) := by
          rw [dmInvSqrtDegreeMatrix_mul_self, dmInvSqrtDegreeMatrix_mul_dmSqrtDegreeMatrix]
    _ = dmInvSqrtDegreeMatrix ε x *
          (dmInvSqrtDegreeMatrix ε x * dmAffinityMatrix ε x * dmInvSqrtDegreeMatrix ε x) *
          dmSqrtDegreeMatrix ε x := by simp only [Matrix.mul_assoc]

/-- Power similarity identity
$\mathbf{M}^t = \mathbf{D}^{-1/2} \hat{\mathbf{M}}^t \mathbf{D}^{1/2}$ for $t \in \mathbb{N}$. -/
theorem dmMarkovMatrix_pow_eq_conj_dmSymmMatrix_pow {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dmMarkovMatrix ε x ^ t =
      dmInvSqrtDegreeMatrix ε x * (dmSymmMatrix ε x ^ t) * dmSqrtDegreeMatrix ε x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, ih, dmMarkovMatrix_eq_conj_dmSymmMatrix]
    calc
      (dmInvSqrtDegreeMatrix ε x * dmSymmMatrix ε x ^ t * dmSqrtDegreeMatrix ε x) *
          (dmInvSqrtDegreeMatrix ε x * dmSymmMatrix ε x * dmSqrtDegreeMatrix ε x)
        = dmInvSqrtDegreeMatrix ε x * dmSymmMatrix ε x ^ t *
            (dmSqrtDegreeMatrix ε x * dmInvSqrtDegreeMatrix ε x) *
            dmSymmMatrix ε x * dmSqrtDegreeMatrix ε x := by simp only [Matrix.mul_assoc]
      _ = dmInvSqrtDegreeMatrix ε x * (dmSymmMatrix ε x ^ t * dmSymmMatrix ε x) *
            dmSqrtDegreeMatrix ε x := by
          rw [dmSqrtDegreeMatrix_mul_dmInvSqrtDegreeMatrix, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- Unconditional positive semidefiniteness of `dmSymmMatrix`. -/
theorem posSemidef_dmSymmMatrix {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (dmSymmMatrix ε x).PosSemidef := by
  have hconj : dmSymmMatrix ε x =
      (dmInvSqrtDegreeMatrix ε x)ᴴ * dmAffinityMatrix ε x * dmInvSqrtDegreeMatrix ε x := by
    rw [dmSymmMatrix_def]; congr 2
    rw [dmInvSqrtDegreeMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  exact hconj ▸
    (posSemidef_dmAffinityMatrix ε x).conjTranspose_mul_mul_same (dmInvSqrtDegreeMatrix ε x)

/-- **Strict positive definiteness of the symmetrized conjugate matrix**: for $\varepsilon > 0$
and pairwise distinct snapshots `Function.Injective x`, `dmSymmMatrix ε x` is strictly positive
definite. -/
theorem posDef_dmSymmMatrix {N M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Fin M → EuclideanSpace ℝ (Fin N)} (hx : Function.Injective x) :
    (dmSymmMatrix ε x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_dmSymmMatrix ε x, fun v hv ↦ ?_⟩
  let w : Fin M → ℝ := dmInvSqrtDegreeMatrix ε x *ᵥ v
  have hw : w ≠ 0 := fun hw0 ↦ hv <| funext fun i ↦ by
    have hi := congrFun hw0 i
    simp only [w, dmInvSqrtDegreeMatrix_def, Matrix.mulVec_diagonal, Pi.zero_apply,
      mul_eq_zero, inv_eq_zero, sqrt_dmDegree_ne_zero ε x i, false_or] at hi
    exact hi
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_dmAffinityMatrix hε hx)).2 hw
  have hsym : (dmInvSqrtDegreeMatrix ε x)ᵀ = dmInvSqrtDegreeMatrix ε x := by
    simp [dmInvSqrtDegreeMatrix_def]
  have hquad : star v ⬝ᵥ (dmSymmMatrix ε x *ᵥ v) = star w ⬝ᵥ (dmAffinityMatrix ε x *ᵥ w) :=
    calc
      star v ⬝ᵥ (dmSymmMatrix ε x *ᵥ v)
        = v ⬝ᵥ ((dmInvSqrtDegreeMatrix ε x *
            (dmAffinityMatrix ε x * dmInvSqrtDegreeMatrix ε x)) *ᵥ v) := by
            rw [star_trivial, dmSymmMatrix_def, Matrix.mul_assoc]
      _ = v ⬝ᵥ (dmInvSqrtDegreeMatrix ε x *ᵥ (dmAffinityMatrix ε x *ᵥ w)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (v ᵥ* dmInvSqrtDegreeMatrix ε x) ⬝ᵥ (dmAffinityMatrix ε x *ᵥ w) :=
            Matrix.dotProduct_mulVec _ _ _
      _ = star w ⬝ᵥ (dmAffinityMatrix ε x *ᵥ w) := by
            rw [star_trivial, ← Matrix.mulVec_transpose, hsym]
  rwa [hquad]

/-! ### 3. Biorthogonal Spectral Decomposition, Diffusion Map Embedding, and Diffusion Distance -/

private noncomputable def dmSpectralIndex (M : ℕ) : Fin M ≃ Fin M :=
  (finCongr (Fintype.card_fin M).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M))))

private noncomputable def dmSymmEigenvecLp {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin M) : EuclideanSpace ℝ (Fin M) :=
  (isHermitian_dmSymmMatrix ε x).eigenvectorBasis (dmSpectralIndex M k)

private noncomputable def dmSymmEigenvec {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (k : Fin M) : Fin M → ℝ := ⇑(dmSymmEigenvecLp ε x k)

/-- The $k$-th Diffusion Maps eigenvalue $\lambda_k \in \mathbb{R}$, defined via the spectral
decomposition of `dmSymmMatrix ε x` and ordered nonincreasingly on `Fin M`. -/
noncomputable def dmEigenvalue {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (k : Fin M) : ℝ := (isHermitian_dmSymmMatrix ε x).eigenvalues (dmSpectralIndex M k)

/-- Definitional formula for `dmEigenvalue` via `Matrix.IsHermitian.eigenvalues₀`. -/
theorem dmEigenvalue_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin M) :
    dmEigenvalue ε x k = (isHermitian_dmSymmMatrix ε x).eigenvalues
      (((finCongr (Fintype.card_fin M).symm).trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M))))) k) := by rfl

/-- Direct identification of `dmEigenvalue` with the sorted `eigenvalues₀` tuple. -/
theorem dmEigenvalue_eq_eigenvalues₀ {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (k : Fin M) : dmEigenvalue ε x k =
      (isHermitian_dmSymmMatrix ε x).eigenvalues₀ (finCongr (Fintype.card_fin M).symm k) := by
  simp [dmEigenvalue, dmSpectralIndex, Matrix.IsHermitian.eigenvalues]

/-- The Diffusion Maps eigenvalues `dmEigenvalue ε x` are sorted in nonincreasing (`Antitone`)
order. -/
theorem antitone_dmEigenvalue {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    Antitone (dmEigenvalue ε x) := fun _ _ hij ↦ by
  rw [dmEigenvalue_eq_eigenvalues₀, dmEigenvalue_eq_eigenvalues₀]
  exact (isHermitian_dmSymmMatrix ε x).eigenvalues₀_antitone hij

/-- The $k$-th right eigenvector $\mathbf{u}_k = \mathbf{D}^{-1/2} \boldsymbol{\phi}_k$ of
`dmMarkovMatrix ε x`. -/
noncomputable def dmRightEigenvec {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (k : Fin M) : Fin M → ℝ := fun m ↦ (Real.sqrt (dmDegree ε x m))⁻¹ * dmSymmEigenvec ε x k m

/-- Entrywise evaluation of `dmRightEigenvec`. -/
theorem dmRightEigenvec_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (k m : Fin M) : dmRightEigenvec ε x k m = (Real.sqrt (dmDegree ε x m))⁻¹ *
      ⇑((isHermitian_dmSymmMatrix ε x).eigenvectorBasis
        (((finCongr (Fintype.card_fin M).symm).trans
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M))))) k)) m := by rfl

/-- The $k$-th left eigenvector $\mathbf{w}_k = \mathbf{D}^{1/2} \boldsymbol{\phi}_k$ of
`dmMarkovMatrix ε x`. -/
noncomputable def dmLeftEigenvec {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (k : Fin M) : Fin M → ℝ := fun m ↦ Real.sqrt (dmDegree ε x m) * dmSymmEigenvec ε x k m

/-- Entrywise evaluation of `dmLeftEigenvec`. -/
theorem dmLeftEigenvec_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (k m : Fin M) : dmLeftEigenvec ε x k m = Real.sqrt (dmDegree ε x m) *
      ⇑((isHermitian_dmSymmMatrix ε x).eigenvectorBasis
        (((finCongr (Fintype.card_fin M).symm).trans
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M))))) k)) m := by rfl

private lemma dmSymmMatrix_mulVec_eigenvec {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (k : Fin M) :
    dmSymmMatrix ε x *ᵥ dmSymmEigenvec ε x k = dmEigenvalue ε x k • dmSymmEigenvec ε x k :=
  (isHermitian_dmSymmMatrix ε x).mulVec_eigenvectorBasis (dmSpectralIndex M k)

private lemma dmSymmEigenvec_dotProduct {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : dmSymmEigenvec ε x i ⬝ᵥ dmSymmEigenvec ε x j = if i = j then 1 else 0 := by
  have horth := (isHermitian_dmSymmMatrix ε x).eigenvectorBasis.orthonormal
  have hinner : ⟪dmSymmEigenvecLp ε x i, dmSymmEigenvecLp ε x j⟫_ℝ =
      if i = j then (1 : ℝ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, real_inner_self_eq_norm_sq, dmSymmEigenvecLp, horth.1,
        one_pow]
    · simp only [hij, ↓reduceIte, dmSymmEigenvecLp,
        horth.2 fun h ↦ hij ((dmSpectralIndex M).injective h)]
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner

private lemma sum_dmSymmEigenvec_mul {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : ∑ k : Fin M, dmSymmEigenvec ε x k i * dmSymmEigenvec ε x k j =
      (1 : Matrix (Fin M) (Fin M) ℝ) i j := by
  let U : Matrix (Fin M) (Fin M) ℝ :=
    ((isHermitian_dmSymmMatrix ε x).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  have hUU : (U * star U) i j = (1 : Matrix (Fin M) (Fin M) ℝ) i j :=
    congrFun (congrFun (Unitary.coe_mul_star_self (isHermitian_dmSymmMatrix ε x).eigenvectorUnitary)
      i) j
  rw [← hUU, Matrix.mul_apply, ← (dmSpectralIndex M).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [dmSymmEigenvec, dmSymmEigenvecLp, Equiv.apply_symm_apply, U,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

private lemma dmSymmMatrix_pow_apply_eq_sum {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) (i j : Fin M) :
    (dmSymmMatrix ε x ^ t) i j =
      ∑ k : Fin M, (dmEigenvalue ε x k ^ t) * dmSymmEigenvec ε x k i * dmSymmEigenvec ε x k j := by
  have hpow_eig : ∀ k : Fin M, (dmSymmMatrix ε x ^ t) *ᵥ dmSymmEigenvec ε x k =
      (dmEigenvalue ε x k ^ t) • dmSymmEigenvec ε x k := fun k ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, dmSymmMatrix_mulVec_eigenvec, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ, mul_comm (dmEigenvalue ε x k)]
  calc
    (dmSymmMatrix ε x ^ t) i j
      = ((dmSymmMatrix ε x ^ t) * (1 : Matrix (Fin M) (Fin M) ℝ)) i j := by rw [Matrix.mul_one]
    _ = ∑ m : Fin M, (dmSymmMatrix ε x ^ t) i m *
          (∑ k : Fin M, dmSymmEigenvec ε x k m * dmSymmEigenvec ε x k j) := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun m _ ↦ by rw [sum_dmSymmEigenvec_mul]
    _ = ∑ k : Fin M, (∑ m : Fin M, (dmSymmMatrix ε x ^ t) i m * dmSymmEigenvec ε x k m) *
          dmSymmEigenvec ε x k j := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ k : Fin M, (dmEigenvalue ε x k ^ t) * dmSymmEigenvec ε x k i *
          dmSymmEigenvec ε x k j := Finset.sum_congr rfl fun k _ ↦ by
          have hk := congrFun (hpow_eig k) i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk; rw [hk]

/-- Right eigenpair equation $\mathbf{M} \mathbf{u}_k = \lambda_k \mathbf{u}_k$. -/
theorem dmMarkovMatrix_mulVec_dmRightEigenvec {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin M) :
    dmMarkovMatrix ε x *ᵥ dmRightEigenvec ε x k =
      dmEigenvalue ε x k • dmRightEigenvec ε x k := by
  have hu : dmRightEigenvec ε x k = dmInvSqrtDegreeMatrix ε x *ᵥ dmSymmEigenvec ε x k := by
    ext m; simp [dmRightEigenvec, dmInvSqrtDegreeMatrix_def, Matrix.mulVec_diagonal]
  rw [dmMarkovMatrix_eq_conj_dmSymmMatrix, hu, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (dmInvSqrtDegreeMatrix ε x * dmSymmMatrix ε x),
    dmSqrtDegreeMatrix_mul_dmInvSqrtDegreeMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    dmSymmMatrix_mulVec_eigenvec, Matrix.mulVec_smul]

/-- Left eigenpair equation $\mathbf{M}^\top \mathbf{w}_k = \lambda_k \mathbf{w}_k$. -/
theorem dmMarkovMatrix_transpose_mulVec_dmLeftEigenvec {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin M) :
    (dmMarkovMatrix ε x)ᵀ *ᵥ dmLeftEigenvec ε x k =
      dmEigenvalue ε x k • dmLeftEigenvec ε x k := by
  have hw : dmLeftEigenvec ε x k = dmSqrtDegreeMatrix ε x *ᵥ dmSymmEigenvec ε x k := by
    ext m; simp [dmLeftEigenvec, dmSqrtDegreeMatrix_def, Matrix.mulVec_diagonal]
  have hMt : (dmMarkovMatrix ε x)ᵀ =
      dmSqrtDegreeMatrix ε x * dmSymmMatrix ε x * dmInvSqrtDegreeMatrix ε x := by
    rw [dmMarkovMatrix_eq_conj_dmSymmMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
      dmSymmMatrix_transpose]
    simp [dmSqrtDegreeMatrix_def, dmInvSqrtDegreeMatrix_def, Matrix.mul_assoc]
  rw [hMt, hw, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (dmSqrtDegreeMatrix ε x * dmSymmMatrix ε x),
    dmInvSqrtDegreeMatrix_mul_dmSqrtDegreeMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    dmSymmMatrix_mulVec_eigenvec, Matrix.mulVec_smul]

/-- Biorthogonality $\langle \mathbf{w}_i, \mathbf{u}_j \rangle = \delta_{ij}$ of the left and right
eigenvectors of `dmMarkovMatrix ε x`. -/
theorem dmLeftEigenvec_dotProduct_dmRightEigenvec {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin M) :
    dmLeftEigenvec ε x i ⬝ᵥ dmRightEigenvec ε x j = if i = j then 1 else 0 := by
  rw [← dmSymmEigenvec_dotProduct ε x i j]
  simp only [dotProduct, dmLeftEigenvec, dmRightEigenvec]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    Real.sqrt (dmDegree ε x m) * dmSymmEigenvec ε x i m *
        ((Real.sqrt (dmDegree ε x m))⁻¹ * dmSymmEigenvec ε x j m)
      = (Real.sqrt (dmDegree ε x m) * (Real.sqrt (dmDegree ε x m))⁻¹) *
          (dmSymmEigenvec ε x i m * dmSymmEigenvec ε x j m) := by ring
    _ = dmSymmEigenvec ε x i m * dmSymmEigenvec ε x j m := by
          rw [mul_inv_cancel₀ (sqrt_dmDegree_ne_zero ε x m), one_mul]

/-- Degree-weighted orthonormality
$\sum_{m=1}^M \mathrm{deg}(\mathbf{x}_m) u_{i,m} u_{j,m} = \delta_{ij}$ of the right
eigenvectors. -/
theorem sum_dmDegree_mul_dmRightEigenvec {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin M) :
    ∑ m : Fin M, dmDegree ε x m * dmRightEigenvec ε x i m * dmRightEigenvec ε x j m =
      if i = j then 1 else 0 := by
  rw [← dmLeftEigenvec_dotProduct_dmRightEigenvec ε x i j]; simp only [dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [dmLeftEigenvec, dmRightEigenvec]
  set s : ℝ := Real.sqrt (dmDegree ε x m) with hs_def
  have hd : dmDegree ε x m = s * s := by
    rw [hs_def]; exact (Real.mul_self_sqrt (dmDegree_pos ε x m).le).symm
  rw [hd]
  calc
    s * s * (s⁻¹ * dmSymmEigenvec ε x i m) * (s⁻¹ * dmSymmEigenvec ε x j m)
      = s * (s * s⁻¹) * dmSymmEigenvec ε x i m * (s⁻¹ * dmSymmEigenvec ε x j m) := by ring
    _ = s * dmSymmEigenvec ε x i m * (s⁻¹ * dmSymmEigenvec ε x j m) := by
          rw [mul_inv_cancel₀ (sqrt_dmDegree_ne_zero ε x m), mul_one]

/-- Nonnegativity $0 \le \lambda_k$ of every Diffusion Maps eigenvalue. -/
theorem dmEigenvalue_nonneg {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin M) :
    0 ≤ dmEigenvalue ε x k :=
  (posSemidef_dmSymmMatrix ε x).eigenvalues_nonneg (dmSpectralIndex M k)

/-- Strict positivity $0 < \lambda_k$ of every Diffusion Maps eigenvalue when $\varepsilon > 0$
and the snapshots are pairwise distinct. -/
theorem dmEigenvalue_pos {N M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Fin M → EuclideanSpace ℝ (Fin N)} (hx : Function.Injective x) (k : Fin M) :
    0 < dmEigenvalue ε x k :=
  (posDef_dmSymmMatrix hε hx).eigenvalues_pos (dmSpectralIndex M k)

/-- Upper bound $\lambda_k \le 1$ on every Diffusion Maps eigenvalue via row-stochasticity and a
maximum-modulus coordinate of $\mathbf{u}_k$. -/
theorem dmEigenvalue_le_one {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin M) :
    dmEigenvalue ε x k ≤ 1 := by
  let u := dmRightEigenvec ε x k
  have hu_ne : ∃ m : Fin M, u m ≠ 0 := by
    by_contra hall; push Not at hall
    have hbio := dmLeftEigenvec_dotProduct_dmRightEigenvec ε x k k
    simp [u, hall, dotProduct] at hbio
  obtain ⟨m₁, hm₁⟩ := hu_ne
  obtain ⟨m₀, -, hm₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun m : Fin M ↦ |u m|) ⟨k, Finset.mem_univ k⟩
  have hm₀_pos : 0 < |u m₀| := (abs_pos.mpr hm₁).trans_le (hm₀_max m₁ (Finset.mem_univ m₁))
  have heig := congrFun (dmMarkovMatrix_mulVec_dmRightEigenvec ε x k) m₀
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
  have hbound : |dmEigenvalue ε x k| * |u m₀| ≤ |u m₀| := calc
    |dmEigenvalue ε x k| * |u m₀|
      = |dmEigenvalue ε x k * u m₀| := (abs_mul _ _).symm
    _ = |∑ j : Fin M, dmMarkovMatrix ε x m₀ j * u j| := by rw [heig]
    _ ≤ ∑ j : Fin M, |dmMarkovMatrix ε x m₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin M, dmMarkovMatrix ε x m₀ j * |u j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_pos (dmMarkovMatrix_pos ε x m₀ j)]
    _ ≤ ∑ j : Fin M, dmMarkovMatrix ε x m₀ j * |u m₀| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hm₀_max j (Finset.mem_univ j))
            (dmMarkovMatrix_pos ε x m₀ j).le
    _ = (∑ j : Fin M, dmMarkovMatrix ε x m₀ j) * |u m₀| := (Finset.sum_mul _ _ _).symm
    _ = |u m₀| := by rw [dmMarkovMatrix_row_sum, one_mul]
  exact (le_abs_self _).trans ((mul_le_iff_le_one_left hm₀_pos).mp hbound)

private lemma dotProduct_dmSymmMatrix_pow_mulVec {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) (v : Fin M → ℝ) :
    v ⬝ᵥ ((dmSymmMatrix ε x ^ t) *ᵥ v) =
      ∑ k : Fin M, (dmEigenvalue ε x k ^ t) * (dmSymmEigenvec ε x k ⬝ᵥ v) ^ 2 := by
  calc
    v ⬝ᵥ ((dmSymmMatrix ε x ^ t) *ᵥ v)
      = ∑ i : Fin M, ∑ j : Fin M, v i * ((dmSymmMatrix ε x ^ t) i j * v j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ i : Fin M, ∑ j : Fin M, v i *
          ((∑ k : Fin M, (dmEigenvalue ε x k ^ t) * dmSymmEigenvec ε x k i *
            dmSymmEigenvec ε x k j) * v j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [dmSymmMatrix_pow_apply_eq_sum]
    _ = ∑ i : Fin M, ∑ k : Fin M, ∑ j : Fin M,
          (dmEigenvalue ε x k ^ t) * v i * dmSymmEigenvec ε x k i * dmSymmEigenvec ε x k j * v j :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : Fin M, ∑ i : Fin M, ∑ j : Fin M,
          (dmEigenvalue ε x k ^ t) * v i * dmSymmEigenvec ε x k i * dmSymmEigenvec ε x k j * v j :=
          Finset.sum_comm
    _ = ∑ k : Fin M, (dmEigenvalue ε x k ^ t) * (dmSymmEigenvec ε x k ⬝ᵥ v) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For any nonempty dataset ($M > 0$), the leading eigenvalue $\lambda_0$ equals $1$. -/
theorem dmEigenvalue_zero_eq_one {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (hM : 0 < M) : dmEigenvalue ε x ⟨0, hM⟩ = 1 := by
  let k₀ : Fin M := ⟨0, hM⟩
  apply le_antisymm (dmEigenvalue_le_one ε x k₀)
  let v : Fin M → ℝ := fun m ↦ Real.sqrt (dmDegree ε x m)
  have hMv : dmSymmMatrix ε x *ᵥ v = v := by
    ext i; simp only [Matrix.mulVec, dotProduct, dmSymmMatrix_apply, v]
    have hrow : ∀ j : Fin M,
        (Real.sqrt (dmDegree ε x i))⁻¹ * dmGaussianKernel ε (x i) (x j) *
          (Real.sqrt (dmDegree ε x j))⁻¹ * Real.sqrt (dmDegree ε x j) =
          (Real.sqrt (dmDegree ε x i))⁻¹ * dmAffinityMatrix ε x i j := fun j ↦ by
      rw [mul_assoc _ ((Real.sqrt (dmDegree ε x j))⁻¹),
        inv_mul_cancel₀ (sqrt_dmDegree_ne_zero ε x j), mul_one, dmAffinityMatrix_apply]
    simp_rw [hrow, ← Finset.mul_sum]
    change (Real.sqrt (dmDegree ε x i))⁻¹ * dmDegree ε x i = Real.sqrt (dmDegree ε x i)
    set s : ℝ := Real.sqrt (dmDegree ε x i) with hs_def
    have hd : dmDegree ε x i = s * s := by
      rw [hs_def]; exact (Real.mul_self_sqrt (dmDegree_pos ε x i).le).symm
    rw [hd, ← mul_assoc, inv_mul_cancel₀ (sqrt_dmDegree_ne_zero ε x i), one_mul]
  let c : Fin M → ℝ := fun k ↦ dmSymmEigenvec ε x k ⬝ᵥ v
  have hv_sq : v ⬝ᵥ v = ∑ k : Fin M, c k ^ 2 := by
    simpa [c, pow_zero] using dotProduct_dmSymmMatrix_pow_mulVec ε x 0 v
  have hv_rayleigh : v ⬝ᵥ (dmSymmMatrix ε x *ᵥ v) = ∑ k : Fin M, dmEigenvalue ε x k * c k ^ 2 := by
    simpa [c, pow_one] using dotProduct_dmSymmMatrix_pow_mulVec ε x 1 v
  have hv_pos : 0 < v ⬝ᵥ v :=
    Finset.sum_pos (fun m _ ↦ mul_pos (sqrt_dmDegree_pos ε x m) (sqrt_dmDegree_pos ε x m))
      ⟨k₀, Finset.mem_univ k₀⟩
  have hle : v ⬝ᵥ v ≤ dmEigenvalue ε x k₀ * (v ⬝ᵥ v) := calc
    v ⬝ᵥ v = v ⬝ᵥ (dmSymmMatrix ε x *ᵥ v) := by rw [hMv]
    _ = ∑ k : Fin M, dmEigenvalue ε x k * c k ^ 2 := hv_rayleigh
    _ ≤ ∑ k : Fin M, dmEigenvalue ε x k₀ * c k ^ 2 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right
            (antitone_dmEigenvalue ε x (Fin.le_def.mpr (Nat.zero_le k.1))) (sq_nonneg _)
    _ = dmEigenvalue ε x k₀ * ∑ k : Fin M, c k ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = dmEigenvalue ε x k₀ * (v ⬝ᵥ v) := by rw [← hv_sq]
  exact (le_mul_iff_one_le_left hv_pos).mp hle

/-- For any nonempty dataset ($M > 0$), the leading right eigenvector $\mathbf{u}_0$ corresponding
to the trivial Markov steady-state eigenvalue $\lambda_0 = 1$ is constant across all snapshots. -/
theorem dmRightEigenvec_zero_eq {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (hM : 0 < M) (i j : Fin M) :
    dmRightEigenvec ε x ⟨0, hM⟩ i = dmRightEigenvec ε x ⟨0, hM⟩ j := by
  let k₀ : Fin M := ⟨0, hM⟩
  let u : Fin M → ℝ := dmRightEigenvec ε x k₀
  have hu_fix : dmMarkovMatrix ε x *ᵥ u = u := by
    simpa [u, k₀, dmEigenvalue_zero_eq_one ε x hM] using
      dmMarkovMatrix_mulVec_dmRightEigenvec ε x k₀
  obtain ⟨p, -, hp_max⟩ := Finset.exists_max_image Finset.univ u ⟨k₀, Finset.mem_univ k₀⟩
  have hall : ∀ q : Fin M, u q = u p := fun q ↦ by
    by_contra hne
    have hlt : u q < u p := lt_of_le_of_ne (hp_max q (Finset.mem_univ q)) hne
    have hsum_lt : (∑ m : Fin M, dmMarkovMatrix ε x p m * u m) <
        ∑ m : Fin M, dmMarkovMatrix ε x p m * u p :=
      Finset.sum_lt_sum
        (fun m _ ↦ mul_le_mul_of_nonneg_left (hp_max m (Finset.mem_univ m))
          (dmMarkovMatrix_pos ε x p m).le)
        ⟨q, Finset.mem_univ q, mul_lt_mul_of_pos_left hlt (dmMarkovMatrix_pos ε x p q)⟩
    have hp_eq := congrFun hu_fix p
    simp only [Matrix.mulVec, dotProduct] at hp_eq
    rw [hp_eq, ← Finset.sum_mul, dmMarkovMatrix_row_sum, one_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  exact (hall i).trans (hall j).symm

/-- **Spectral outer-product expansion of Markov powers**: for every $t \in \mathbb{N}$,
$\mathbf{M}^t = \sum_{k=1}^M \lambda_k^t \mathbf{u}_k \mathbf{w}_k^\top$. -/
theorem dmMarkovMatrix_pow_eq_sum_vecMulVec {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dmMarkovMatrix ε x ^ t = ∑ k : Fin M, (dmEigenvalue ε x k ^ t) •
      Matrix.vecMulVec (dmRightEigenvec ε x k) (dmLeftEigenvec ε x k) := by
  ext i j
  rw [dmMarkovMatrix_pow_eq_conj_dmSymmMatrix_pow, dmInvSqrtDegreeMatrix_def,
    dmSqrtDegreeMatrix_def]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, dmSymmMatrix_pow_apply_eq_sum,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    dmRightEigenvec, dmLeftEigenvec, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Corrected spectral outer-product expansion of `dmMarkovMatrix`**:
$\mathbf{M} = \sum_{k=1}^M \lambda_k \mathbf{u}_k \mathbf{w}_k^\top$. -/
theorem dmMarkovMatrix_eq_sum_vecMulVec {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    dmMarkovMatrix ε x = ∑ k : Fin M, dmEigenvalue ε x k •
      Matrix.vecMulVec (dmRightEigenvec ε x k) (dmLeftEigenvec ε x k) := by
  simpa [pow_one] using dmMarkovMatrix_pow_eq_sum_vecMulVec ε x 1

/-- Resolution of the identity $\sum_{k=1}^M \mathbf{u}_k \mathbf{w}_k^\top = \mathbf{I}_M$. -/
theorem sum_vecMulVec_dmRightEigenvec_dmLeftEigenvec {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (∑ k : Fin M, Matrix.vecMulVec (dmRightEigenvec ε x k) (dmLeftEigenvec ε x k)) = 1 := by
  simpa [pow_zero] using (dmMarkovMatrix_pow_eq_sum_vecMulVec ε x 0).symm

private lemma sum_smul_vecMulVec_left_right_eq_transpose {M : ℕ}
    (P : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) (w u : Fin M → Fin M → ℝ)
    (hw : ∀ k : Fin M, Pᵀ *ᵥ w k = lam k • w k)
    (hbio : ∀ i j : Fin M, w i ⬝ᵥ u j = if i = j then 1 else 0) :
    (∑ k : Fin M, lam k • Matrix.vecMulVec (w k) (u k)) = Pᵀ := by
  let W : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i k ↦ w k i
  let U : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun j k ↦ u k j
  have hUtW : Uᵀ * W = 1 := by
    ext i j
    simp only [U, W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hb := hbio j i; simp only [dotProduct] at hb
    calc
      ∑ m : Fin M, u i m * w j m = ∑ m : Fin M, w j m * u i m :=
        Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      _ = if j = i then 1 else 0 := hb
      _ = if i = j then 1 else 0 := by simp [eq_comm]
  have hWUt : W * Uᵀ = 1 := mul_eq_one_comm.mp hUtW
  have hPW : Pᵀ * W = W * Matrix.diagonal lam := by
    ext i k; rw [Matrix.mul_diagonal]
    simp only [W, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm (lam k)] using congrFun (hw k) i
  calc
    (∑ k : Fin M, lam k • Matrix.vecMulVec (w k) (u k))
      = (W * Matrix.diagonal lam) * Uᵀ := by
          ext i j; rw [Matrix.mul_apply]
          simp only [Matrix.mul_diagonal, W, U, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (Pᵀ * W) * Uᵀ := by rw [← hPW]
    _ = Pᵀ * (W * Uᵀ) := Matrix.mul_assoc _ _ _
    _ = Pᵀ := by rw [hWUt, Matrix.mul_one]

/-- **Counterexample to the transposed outer-product formula**: there exist three pairwise
distinct, strictly positive, unit-sum crowd-density snapshots
`x : Fin 3 → EuclideanSpace ℝ (Fin 2)` such that for **every** nonzero bandwidth
$\varepsilon \ne 0$, $\mathbf{M} \ne \mathbf{M}^\top$, and hence for **every** biorthogonal
left/right eigenbasis $(\lambda_k, \mathbf{w}_k, \mathbf{u}_k)$ of
$\mathbf{M} = \mathrm{dmMarkovMatrix}\;\varepsilon\;x$,
$\sum_{k=1}^3 \lambda_k \mathbf{w}_k \mathbf{u}_k^\top = \mathbf{M}^\top \ne \mathbf{M}$. -/
theorem exists_dmMarkovMatrix_ne_sum_left_right_outer :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Function.Injective x ∧
      (∀ (m : Fin 3) (i : Fin 2), 0 < x m i) ∧
      (∀ m : Fin 3, ∑ i : Fin 2, x m i = 1) ∧
      ∀ {ε : ℝ}, ε ≠ 0 →
        dmMarkovMatrix ε x ≠ (dmMarkovMatrix ε x)ᵀ ∧
        ∀ (lam : Fin 3 → ℝ) (w u : Fin 3 → Fin 3 → ℝ),
          (∀ k : Fin 3, dmMarkovMatrix ε x *ᵥ u k = lam k • u k) →
          (∀ k : Fin 3, (dmMarkovMatrix ε x)ᵀ *ᵥ w k = lam k • w k) →
          (∀ i j : Fin 3, w i ⬝ᵥ u j = if i = j then 1 else 0) →
          (∑ k : Fin 3, lam k • Matrix.vecMulVec (w k) (u k)) = (dmMarkovMatrix ε x)ᵀ ∧
            (∑ k : Fin 3, lam k • Matrix.vecMulVec (w k) (u k)) ≠ dmMarkovMatrix ε x := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(1 / 5 : ℝ), 4 / 5],
      WithLp.toLp 2 ![(2 / 5 : ℝ), 3 / 5],
      WithLp.toLp 2 ![(4 / 5 : ℝ), 1 / 5]]
  have hnorm01 : ‖x 1 - x 0‖ ^ 2 = (2 / 25 : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [x, Fin.sum_univ_two]; norm_num
  have hnorm02 : ‖x 2 - x 0‖ ^ 2 = (18 / 25 : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [x, Fin.sum_univ_two]; norm_num
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h0 : x a 0 = x b 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [x] at h0
  · intro m i; fin_cases m <;> fin_cases i <;> simp [x]
  · intro m; fin_cases m <;> simp [x, Fin.sum_univ_two] <;> norm_num
  · intro ε hε
    have hne_sym : dmMarkovMatrix ε x ≠ (dmMarkovMatrix ε x)ᵀ := by
      intro hsym
      have hentry := congrFun (congrFun hsym 1) 2
      simp only [Matrix.transpose_apply, dmMarkovMatrix_apply,
        dmGaussianKernel_symm ε (x 2) (x 1)] at hentry
      have hk_ne : dmGaussianKernel ε (x 1) (x 2) ≠ 0 := (dmGaussianKernel_pos ε (x 1) (x 2)).ne'
      have hd1 : dmDegree ε x 1 ≠ 0 := dmDegree_ne_zero ε x 1
      have hd2 : dmDegree ε x 2 ≠ 0 := dmDegree_ne_zero ε x 2
      have hdeg_eq : dmDegree ε x 1 = dmDegree ε x 2 := by
        field_simp [hk_ne, hd1, hd2] at hentry; linarith
      have hk_lt : dmGaussianKernel ε (x 2) (x 0) < dmGaussianKernel ε (x 1) (x 0) := by
        rw [dmGaussianKernel_def, dmGaussianKernel_def, hnorm01, hnorm02]
        exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) (sq_pos_of_ne_zero hε))
      have hdeg_lt : dmDegree ε x 2 < dmDegree ε x 1 := by
        simp only [dmDegree_def, Fin.sum_univ_three, dmAffinityMatrix_apply,
          dmGaussianKernel_self, dmGaussianKernel_symm ε (x 2) (x 1)]
        linarith
      exact hdeg_lt.ne hdeg_eq.symm
    refine ⟨hne_sym, fun lam w u _ hw hbio ↦ ?_⟩
    have heq := sum_smul_vecMulVec_left_right_eq_transpose (dmMarkovMatrix ε x) lam w u hw hbio
    exact ⟨heq, heq ▸ hne_sym.symm⟩

/-- Squared $t$-step diffusion distance
$D_t^2(\mathbf{x}_i, \mathbf{x}_j) = \sum_{m=1}^M (\mathbf{M}^t_{im} - \mathbf{M}^t_{jm})^2 /
\mathrm{deg}(\mathbf{x}_m)$. -/
noncomputable def dmDiffusionDistSq {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (t : ℕ) (i j : Fin M) : ℝ :=
  ∑ m : Fin M, (((dmMarkovMatrix ε x ^ t) i m - (dmMarkovMatrix ε x ^ t) j m) ^ 2) / dmDegree ε x m

/-- Definitional formula for `dmDiffusionDistSq`. -/
theorem dmDiffusionDistSq_def {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (t : ℕ) (i j : Fin M) : dmDiffusionDistSq ε x t i j =
      ∑ m : Fin M, (((dmMarkovMatrix ε x ^ t) i m - (dmMarkovMatrix ε x ^ t) j m) ^ 2) /
        dmDegree ε x m := by rfl

/-- Zero self-distance $D_t^2(\mathbf{x}_i, \mathbf{x}_i) = 0$. -/
@[simp, grind =]
theorem dmDiffusionDistSq_self {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (t : ℕ) (i : Fin M) : dmDiffusionDistSq ε x t i i = 0 := by simp [dmDiffusionDistSq_def]

/-- Symmetry $D_t^2(\mathbf{x}_i, \mathbf{x}_j) = D_t^2(\mathbf{x}_j, \mathbf{x}_i)$. -/
theorem dmDiffusionDistSq_symm {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (t : ℕ) (i j : Fin M) : dmDiffusionDistSq ε x t i j = dmDiffusionDistSq ε x t j i := by
  simp only [dmDiffusionDistSq_def]; exact Finset.sum_congr rfl fun m _ ↦ by rw [sub_sq_comm]

/-- Nonnegativity $0 \le D_t^2(\mathbf{x}_i, \mathbf{x}_j)$. -/
theorem dmDiffusionDistSq_nonneg {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (t : ℕ) (i j : Fin M) : 0 ≤ dmDiffusionDistSq ε x t i j :=
  Finset.sum_nonneg fun m _ ↦ div_nonneg (sq_nonneg _) (dmDegree_pos ε x m).le

/-- The $d$-dimensional $t$-step Diffusion Map embedding
$\varPhi_t(\mathbf{x}_m) = (\lambda_1^t u_{1,m}, \dots, \lambda_d^t u_{d,m}) \in \mathbb{R}^d$
retaining the $d$ largest non-trivial eigenmodes ($d + 1 \le M$, skipping the constant steady-state
mode $k = 0$). -/
noncomputable def dmEmbed {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M)
    (m : Fin M) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦
    (dmEigenvalue ε x (Fin.castLE hd k.succ) ^ t) *
      dmRightEigenvec ε x (Fin.castLE hd k.succ) m

/-- Definitional formula for `dmEmbed`. -/
theorem dmEmbed_def {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M) (m : Fin M) :
    dmEmbed ε x t hd m = WithLp.toLp 2 (fun k ↦
      (dmEigenvalue ε x (Fin.castLE hd k.succ) ^ t) *
        dmRightEigenvec ε x (Fin.castLE hd k.succ) m) := by rfl

/-- Coordinatewise evaluation of `dmEmbed`. -/
@[simp, grind =]
theorem dmEmbed_apply {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ)
    {d : ℕ} (hd : d + 1 ≤ M) (m : Fin M) (k : Fin d) :
    dmEmbed ε x t hd m k = (dmEigenvalue ε x (Fin.castLE hd k.succ) ^ t) *
      dmRightEigenvec ε x (Fin.castLE hd k.succ) m := by rfl

/-- Nyström out-of-sample extension of the $k$-th right eigenvector at an arbitrary query snapshot
`xStar : EuclideanSpace ℝ (Fin N)`:
$\tilde{u}_k(\mathbf{x}^*) = \lambda_k^{-1} \sum_{m=1}^M \frac{k(\mathbf{x}^*, \mathbf{x}_m)}
{\sum_{j=1}^M k(\mathbf{x}^*, \mathbf{x}_j)} u_{k,m}$. -/
noncomputable def dmNystromEigenvec {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (xStar : EuclideanSpace ℝ (Fin N)) (k : Fin M) : ℝ :=
  (dmEigenvalue ε x k)⁻¹ * ∑ m : Fin M,
    (dmGaussianKernel ε xStar (x m) / ∑ j : Fin M, dmGaussianKernel ε xStar (x j)) *
      dmRightEigenvec ε x k m

/-- Definitional formula for `dmNystromEigenvec`. -/
theorem dmNystromEigenvec_def {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (xStar : EuclideanSpace ℝ (Fin N)) (k : Fin M) :
    dmNystromEigenvec ε x xStar k = (dmEigenvalue ε x k)⁻¹ * ∑ m : Fin M,
      (dmGaussianKernel ε xStar (x m) / ∑ j : Fin M, dmGaussianKernel ε xStar (x j)) *
        dmRightEigenvec ε x k m := by rfl

/-- At any training snapshot $\mathbf{x}_i$, `dmNystromEigenvec` exactly recovers
$u_{k,i}$ whenever $\lambda_k \ne 0$. -/
theorem dmNystromEigenvec_node {N M : ℕ} (ε : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i k : Fin M) (hlam : dmEigenvalue ε x k ≠ 0) :
    dmNystromEigenvec ε x (x i) k = dmRightEigenvec ε x k i := by
  have hsum : (∑ m : Fin M,
      (dmGaussianKernel ε (x i) (x m) / ∑ j : Fin M, dmGaussianKernel ε (x i) (x j)) *
        dmRightEigenvec ε x k m) = (dmMarkovMatrix ε x *ᵥ dmRightEigenvec ε x k) i := by
    simp [Matrix.mulVec, dotProduct, dmDegree_def]
  rw [dmNystromEigenvec_def, hsum, dmMarkovMatrix_mulVec_dmRightEigenvec, Pi.smul_apply,
    smul_eq_mul, inv_mul_cancel_left₀ hlam]

/-- Nyström out-of-sample $d$-dimensional Diffusion Map embedding at step $t$ ($d + 1 \le M$,
skipping the trivial mode $k = 0$):
$\tilde{\varPhi}_t(\mathbf{x}^*)_k = \lambda_{k+1}^t \tilde{u}_{k+1}(\mathbf{x}^*)$. -/
noncomputable def dmNystromEmbed {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M)
    (xStar : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ (dmEigenvalue ε x (Fin.castLE hd k.succ) ^ t) *
    dmNystromEigenvec ε x xStar (Fin.castLE hd k.succ)

/-- Definitional formula for `dmNystromEmbed`. -/
theorem dmNystromEmbed_def {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M)
    (xStar : EuclideanSpace ℝ (Fin N)) :
    dmNystromEmbed ε x t hd xStar = WithLp.toLp 2 (fun k ↦
      (dmEigenvalue ε x (Fin.castLE hd k.succ) ^ t) *
        dmNystromEigenvec ε x xStar (Fin.castLE hd k.succ)) := by rfl

/-- Coordinatewise evaluation of `dmNystromEmbed`. -/
@[simp, grind =]
theorem dmNystromEmbed_apply {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M)
    (xStar : EuclideanSpace ℝ (Fin N)) (k : Fin d) :
    dmNystromEmbed ε x t hd xStar k = (dmEigenvalue ε x (Fin.castLE hd k.succ) ^ t) *
      dmNystromEigenvec ε x xStar (Fin.castLE hd k.succ) := by rfl

/-- Consistency of Nyström out-of-sample embedding with `dmEmbed` at every training point
$\mathbf{x}_i$ when the retained non-trivial eigenvalues are nonzero (in particular whenever
$\varepsilon > 0$ and `Function.Injective x`). -/
theorem dmNystromEmbed_node {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M) (i : Fin M)
    (hlam : ∀ k : Fin d, dmEigenvalue ε x (Fin.castLE hd k.succ) ≠ 0) :
    dmNystromEmbed ε x t hd (x i) = dmEmbed ε x t hd i := by
  ext k; simp [dmNystromEigenvec_node ε x i (Fin.castLE hd k.succ) (hlam k)]

/-- Unconditional Nyström consistency at $t = 1$ for $\varepsilon > 0$ and pairwise distinct
training snapshots. -/
theorem dmNystromEmbed_one_node_of_injective {N M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Fin M → EuclideanSpace ℝ (Fin N)} (hx : Function.Injective x)
    {d : ℕ} (hd : d + 1 ≤ M) (i : Fin M) :
    dmNystromEmbed ε x 1 hd (x i) = dmEmbed ε x 1 hd i :=
  dmNystromEmbed_node ε x 1 hd i fun k ↦ (dmEigenvalue_pos hε hx (Fin.castLE hd k.succ)).ne'

/-- **Coifman--Lafon spectral Parseval identity**: squared $t$-step diffusion distance equals the
eigenvalue-weighted squared Euclidean distance of right eigenvector coordinates:
$D_t^2(\mathbf{x}_i, \mathbf{x}_j) = \sum_{k=0}^{M-1} \lambda_k^{2t} (u_{k,i} - u_{k,j})^2$. -/
theorem dmDiffusionDistSq_eq_sum_spectral {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) (i j : Fin M) :
    dmDiffusionDistSq ε x t i j = ∑ k : Fin M, (dmEigenvalue ε x k ^ (2 * t)) *
      (dmRightEigenvec ε x k i - dmRightEigenvec ε x k j) ^ 2 := by
  let c : Fin M → ℝ := fun k ↦
    (dmEigenvalue ε x k ^ t) * (dmRightEigenvec ε x k i - dmRightEigenvec ε x k j)
  have hterm : ∀ m : Fin M,
      (((dmMarkovMatrix ε x ^ t) i m - (dmMarkovMatrix ε x ^ t) j m) ^ 2) / dmDegree ε x m =
        (∑ k : Fin M, c k * dmSymmEigenvec ε x k m) ^ 2 := fun m ↦ by
    have hdiff : (dmMarkovMatrix ε x ^ t) i m - (dmMarkovMatrix ε x ^ t) j m =
        Real.sqrt (dmDegree ε x m) * ∑ k : Fin M, c k * dmSymmEigenvec ε x k m := by
      rw [dmMarkovMatrix_pow_eq_sum_vecMulVec]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, dmLeftEigenvec, Finset.mul_sum, c]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff, mul_pow, Real.sq_sqrt (dmDegree_pos ε x m).le,
      mul_div_cancel_left₀ _ (dmDegree_ne_zero ε x m)]
  calc
    dmDiffusionDistSq ε x t i j
      = ∑ m : Fin M, (∑ k : Fin M, c k * dmSymmEigenvec ε x k m) ^ 2 := by
          rw [dmDiffusionDistSq_def]; exact Finset.sum_congr rfl fun m _ ↦ hterm m
    _ = ∑ k : Fin M, ∑ l : Fin M,
          c k * c l * (dmSymmEigenvec ε x k ⬝ᵥ dmSymmEigenvec ε x l) := by
          simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ k : Fin M, c k ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
          simp_rw [dmSymmEigenvec_dotProduct]; simp [sq]
    _ = ∑ k : Fin M, (dmEigenvalue ε x k ^ (2 * t)) *
          (dmRightEigenvec ε x k i - dmRightEigenvec ε x k j) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by simp only [c, mul_pow, ← pow_mul, mul_comm t 2]

/-- Squared Euclidean distance between `dmEmbed` vectors in $\mathbb{R}^d$ over the $d$ leading
non-trivial modes $1, \dots, d$. -/
theorem norm_dmEmbed_sub_sq {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M) (i j : Fin M) :
    ‖dmEmbed ε x t hd i - dmEmbed ε x t hd j‖ ^ 2 =
      ∑ k : Fin d, (dmEigenvalue ε x (Fin.castLE hd k.succ) ^ (2 * t)) *
        (dmRightEigenvec ε x (Fin.castLE hd k.succ) i -
          dmRightEigenvec ε x (Fin.castLE hd k.succ) j) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.sub_apply, dmEmbed_apply, Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow,
    ← pow_mul, mul_comm t 2]

/-- **Exact spectral truncation decomposition**: because the constant mode $k = 0$ has
$u_{0,i} = u_{0,j}$, for any $d + 1 \le M$ squared diffusion distance decomposes into the
$d$-dimensional non-trivial `dmEmbed` squared distance plus the nonnegative tail over indices
$k \ge d + 1$. -/
theorem dmDiffusionDistSq_eq_norm_dmEmbed_sub_sq_add_tail {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M) (i j : Fin M) :
    dmDiffusionDistSq ε x t i j =
      ‖dmEmbed ε x t hd i - dmEmbed ε x t hd j‖ ^ 2 +
        ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ d + 1 ≤ (k : ℕ)),
          (dmEigenvalue ε x k ^ (2 * t)) *
            (dmRightEigenvec ε x k i - dmRightEigenvec ε x k j) ^ 2 := by
  have hM : 0 < M := Nat.lt_of_lt_of_le (Nat.succ_pos d) hd
  let k₀ : Fin M := ⟨0, hM⟩
  let f : Fin M → ℝ := fun k ↦
    (dmEigenvalue ε x k ^ (2 * t)) * (dmRightEigenvec ε x k i - dmRightEigenvec ε x k j) ^ 2
  have hf0 : f k₀ = 0 := by simp [f, k₀, dmRightEigenvec_zero_eq ε x hM i j]
  rw [dmDiffusionDistSq_eq_sum_spectral, norm_dmEmbed_sub_sq]
  change (∑ k : Fin M, f k) = (∑ k : Fin d, f (Fin.castLE hd k.succ)) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ d + 1 ≤ (k : ℕ)), f k
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M ↦ (k : ℕ) < d + 1)]
  congr 1
  · let S : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ (k : ℕ) < d + 1
    have hk₀S : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos d⟩
    rw [← Finset.add_sum_erase S f hk₀S, hf0, zero_add]; symm
    refine Finset.sum_bij (fun (k : Fin d) _ ↦ Fin.castLE hd k.succ)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, k₀],
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_lt_succ k.2⟩⟩)
      (fun a _ b _ hab ↦ Fin.succ_injective d ((Fin.castLE_injective hd) hab))
      (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hm_ne, hm_S⟩ := Finset.mem_erase.mp hm
    have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ hm_ne (Fin.ext h0)
    have hm_lt1 : (m : ℕ) < d + 1 := (Finset.mem_filter.mp hm_S).2
    have hm_lt : m.1 - 1 < d := by omega
    refine ⟨⟨m.1 - 1, hm_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [Fin.val_castLE, Fin.val_succ]; omega
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp

/-- **Full non-trivial Diffusion Map isometry**: when retaining all $d = M - 1$ non-trivial modes
($d + 1 = M$), the Euclidean distance in `dmEmbed` equals the exact $t$-step diffusion distance:
$\|\varPhi_t(\mathbf{x}_i) - \varPhi_t(\mathbf{x}_j)\|^2 = D_t^2(\mathbf{x}_i, \mathbf{x}_j)$. -/
theorem norm_dmEmbed_sub_sq_eq_dmDiffusionDistSq {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M)
    (hd_eq : d + 1 = M) (i j : Fin M) :
    ‖dmEmbed ε x t hd i - dmEmbed ε x t hd j‖ ^ 2 = dmDiffusionDistSq ε x t i j := by
  rw [dmDiffusionDistSq_eq_norm_dmEmbed_sub_sq_add_tail ε x t hd i j,
    Finset.sum_eq_zero (fun k hk ↦
      absurd (hd_eq ▸ (Finset.mem_filter.mp hk).2) (Nat.not_le_of_lt k.2)),
    add_zero]

/-- For every $d + 1 \le M$, the truncated $d$-dimensional Diffusion Map Euclidean distance never
exceeds the diffusion distance:
$\|\varPhi_t(\mathbf{x}_i) - \varPhi_t(\mathbf{x}_j)\|^2 \le D_t^2(\mathbf{x}_i, \mathbf{x}_j)$. -/
theorem norm_dmEmbed_sub_sq_le_dmDiffusionDistSq {N M : ℕ} (ε : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M) (i j : Fin M) :
    ‖dmEmbed ε x t hd i - dmEmbed ε x t hd j‖ ^ 2 ≤ dmDiffusionDistSq ε x t i j := by
  rw [dmDiffusionDistSq_eq_norm_dmEmbed_sub_sq_add_tail ε x t hd i j]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
  rw [pow_mul]; exact mul_nonneg (pow_nonneg (sq_nonneg _) t) (sq_nonneg _)

/-- **Injectivity of full non-trivial Diffusion Map embedding**: for $\varepsilon > 0$, pairwise
distinct snapshots `Function.Injective x`, and $d + 1 = M$, `dmEmbed ε x t hd` separates all
snapshots (`Function.Injective (dmEmbed ε x t hd)`). -/
theorem injective_dmEmbed_of_injective {N M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Fin M → EuclideanSpace ℝ (Fin N)} (hx : Function.Injective x)
    (t : ℕ) {d : ℕ} (hd : d + 1 ≤ M) (hd_eq : d + 1 = M) :
    Function.Injective (dmEmbed ε x t hd) := by
  intro i j hij
  have hdist : dmDiffusionDistSq ε x t i j = 0 := by
    rw [← norm_dmEmbed_sub_sq_eq_dmDiffusionDistSq ε x t hd hd_eq i j, hij, sub_self, norm_zero,
      sq, mul_zero]
  rw [dmDiffusionDistSq_eq_sum_spectral] at hdist
  have hzero_terms := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (pow_nonneg (dmEigenvalue_pos hε hx k).le _) (sq_nonneg _)).mp hdist
  have hu_eq : ∀ k : Fin M, dmRightEigenvec ε x k i = dmRightEigenvec ε x k j := fun k ↦ by
    have hk := hzero_terms k (Finset.mem_univ k)
    have hpow : dmEigenvalue ε x k ^ (2 * t) ≠ 0 := pow_ne_zero _ (dmEigenvalue_pos hε hx k).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left hpow))
  have hres := sum_vecMulVec_dmRightEigenvec_dmLeftEigenvec ε x
  have hii : (∑ k : Fin M, dmRightEigenvec ε x k i * dmLeftEigenvec ε x k i) = 1 := by
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hres i) i
  have hji : (∑ k : Fin M, dmRightEigenvec ε x k j * dmLeftEigenvec ε x k i) =
      (1 : Matrix (Fin M) (Fin M) ℝ) j i := by
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hres j) i
  simp_rw [← hu_eq] at hji
  rw [hii, Matrix.one_apply] at hji
  by_contra hne
  simp [Ne.symm hne] at hji

/-- Non-constancy witness at $M = 2, d = 1$: for $\varepsilon > 0$ and two distinct snapshots
$x_0 \ne x_1$, the $1$-dimensional embedding `dmEmbed ε x t` (which skips the constant $k = 0$
mode and retains mode $k = 1$) assigns distinct coordinates to $0$ and $1$. -/
theorem dmEmbed_zero_ne_one_of_ne {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Fin 2 → EuclideanSpace ℝ (Fin N)} (hx : x 0 ≠ x 1) (t : ℕ) :
    dmEmbed ε x t (le_rfl : 1 + 1 ≤ 2) 0 ≠ dmEmbed ε x t (le_rfl : 1 + 1 ≤ 2) 1 := by
  have hinj_x : Function.Injective x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (hx hab).elim | exact (hx hab.symm).elim
  exact fun heq ↦ Fin.zero_ne_one (injective_dmEmbed_of_injective hε hinj_x t le_rfl rfl heq)

/-! ### 4. $k$-NN Pre-Image Lifting and Mass Conservation -/

/-- Exact $K$-nearest neighbors predicate for an injective index selection `S : Fin K ↪ Fin M`
around a query latent coordinate `yStar : EuclideanSpace ℝ (Fin d)`: every selected neighbor in
`Set.range S` is at least as close to `yStar` as every unselected point outside `Set.range S`. -/
def IsKNearestNeighbors {M d K : ℕ} (Y : Fin M → EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin d)) (S : Fin K ↪ Fin M) : Prop :=
  ∀ (k : Fin K) (m : Fin M), m ∉ Set.range S → ‖yStar - Y (S k)‖ ≤ ‖yStar - Y m‖

/-- Definitional formula for `IsKNearestNeighbors`. -/
theorem isKNearestNeighbors_def {M d K : ℕ} (Y : Fin M → EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin d)) (S : Fin K ↪ Fin M) :
    IsKNearestNeighbors Y yStar S =
      (∀ (k : Fin K) (m : Fin M), m ∉ Set.range S → ‖yStar - Y (S k)‖ ≤ ‖yStar - Y m‖) := by rfl

/-- Characterization of `IsKNearestNeighbors`. -/
@[simp, grind =]
theorem isKNearestNeighbors_iff {M d K : ℕ} {Y : Fin M → EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d)} {S : Fin K ↪ Fin M} :
    IsKNearestNeighbors Y yStar S ↔
      ∀ (k : Fin K) (m : Fin M), m ∉ Set.range S → ‖yStar - Y (S k)‖ ≤ ‖yStar - Y m‖ := Iff.rfl

/-- **Unconditional existence of $K$ nearest neighbors**: for any $K \le M$, any embedded cloud
`Y : Fin M → EuclideanSpace ℝ (Fin d)`, and any query point `yStar`, there exists an injective
selection `S : Fin K ↪ Fin M` satisfying `IsKNearestNeighbors Y yStar S` with nondecreasing
distances. -/
theorem exists_isKNearestNeighbors {M d K : ℕ} (hKM : K ≤ M)
    (Y : Fin M → EuclideanSpace ℝ (Fin d)) (yStar : EuclideanSpace ℝ (Fin d)) :
    ∃ S : Fin K ↪ Fin M, IsKNearestNeighbors Y yStar S := by
  classical
  let distFn : Fin M → ℝ := fun m ↦ ‖yStar - Y m‖
  let σ : Equiv.Perm (Fin M) := Tuple.sort distFn
  let S : Fin K ↪ Fin M := (Fin.castLEEmb hKM).trans σ.toEmbedding
  refine ⟨S, fun k m hm ↦ ?_⟩
  let j : Fin M := σ.symm m
  have hj : K ≤ (j : ℕ) := by
    by_contra hlt; push Not at hlt; apply hm; refine ⟨⟨j.1, hlt⟩, ?_⟩
    simp only [S, Function.Embedding.trans_apply, Fin.coe_castLEEmb, Equiv.coe_toEmbedding]
    have hcast : Fin.castLE hKM ⟨j.1, hlt⟩ = j := by ext; rfl
    rw [hcast, Equiv.apply_symm_apply]
  have hmono : distFn (σ (Fin.castLE hKM k)) ≤ distFn (σ j) :=
    Tuple.monotone_sort distFn (Fin.le_def.mpr (k.2.le.trans hj))
  rwa [σ.apply_symm_apply m] at hmono

/-- Convex interpolation weight vector $b \in \mathbb{R}^K$: nonnegative weights summing to $1$. -/
def IsConvexWeights {K : ℕ} (b : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ b k) ∧ ∑ k : Fin K, b k = 1

/-- Definitional formula for `IsConvexWeights`. -/
theorem isConvexWeights_def {K : ℕ} (b : Fin K → ℝ) :
    IsConvexWeights b = ((∀ k : Fin K, 0 ≤ b k) ∧ ∑ k : Fin K, b k = 1) := by rfl

/-- Characterization of `IsConvexWeights`. -/
@[simp, grind =]
theorem isConvexWeights_iff {K : ℕ} {b : Fin K → ℝ} :
    IsConvexWeights b ↔ (∀ k : Fin K, 0 ≤ b k) ∧ ∑ k : Fin K, b k = 1 := Iff.rfl

/-- Nonnegativity $0 \le b_k$ of each convex weight. -/
theorem IsConvexWeights.nonneg {K : ℕ} {b : Fin K → ℝ} (hb : IsConvexWeights b) (k : Fin K) :
    0 ≤ b k := hb.1 k

/-- Partition-of-unity sum $\sum_{k=1}^K b_k = 1$ of convex weights. -/
theorem IsConvexWeights.sum_eq_one {K : ℕ} {b : Fin K → ℝ} (hb : IsConvexWeights b) :
    ∑ k : Fin K, b k = 1 := hb.2

/-- Upper bound $b_k \le 1$ for every convex weight. -/
theorem IsConvexWeights.le_one {K : ℕ} {b : Fin K → ℝ} (hb : IsConvexWeights b) (k : Fin K) :
    b k ≤ 1 := by
  rw [← hb.2]; exact Finset.single_le_sum (fun j _ ↦ hb.1 j) (Finset.mem_univ k)

/-- Membership $b_k \in [0, 1]$ for every convex weight. -/
theorem IsConvexWeights.mem_Icc {K : ℕ} {b : Fin K → ℝ} (hb : IsConvexWeights b) (k : Fin K) :
    b k ∈ Set.Icc 0 1 := ⟨hb.nonneg k, hb.le_one k⟩

/-- Regularized inverse-distance kernel weights on $K$ selected neighbors:
$b_k = (\|\mathbf{y}^* - \mathbf{y}_{S(k)}\| + \delta)^{-1} /
\sum_{j=1}^K (\|\mathbf{y}^* - \mathbf{y}_{S(j)}\| + \delta)^{-1}$ for $\delta > 0$. -/
noncomputable def knnKernelWeights {M d K : ℕ} (Y : Fin M → EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin d)) (S : Fin K → Fin M) (δ : ℝ) (k : Fin K) : ℝ :=
  (‖yStar - Y (S k)‖ + δ)⁻¹ / ∑ j : Fin K, (‖yStar - Y (S j)‖ + δ)⁻¹

/-- Definitional formula for `knnKernelWeights`. -/
theorem knnKernelWeights_def {M d K : ℕ} (Y : Fin M → EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin d)) (S : Fin K → Fin M) (δ : ℝ) (k : Fin K) :
    knnKernelWeights Y yStar S δ k =
      (‖yStar - Y (S k)‖ + δ)⁻¹ / ∑ j : Fin K, (‖yStar - Y (S j)‖ + δ)⁻¹ := by rfl

/-- For any $K > 0$ and regularization parameter $\delta > 0$, `knnKernelWeights` satisfies
`IsConvexWeights`. -/
theorem isConvexWeights_knnKernelWeights {M d K : ℕ} (hK : 0 < K)
    (Y : Fin M → EuclideanSpace ℝ (Fin d)) (yStar : EuclideanSpace ℝ (Fin d))
    (S : Fin K → Fin M) {δ : ℝ} (hδ : 0 < δ) :
    IsConvexWeights (knnKernelWeights Y yStar S δ) := by
  have hterm_pos : ∀ j : Fin K, 0 < (‖yStar - Y (S j)‖ + δ)⁻¹ := fun j ↦
    inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ)
  have hsum_pos : 0 < ∑ j : Fin K, (‖yStar - Y (S j)‖ + δ)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ hterm_pos j) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  refine ⟨fun k ↦ (div_pos (hterm_pos k) hsum_pos).le, ?_⟩
  simp_rw [knnKernelWeights_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hsum_pos.ne'

/-- The $k$-NN pre-image lifting operator (decoder)
$\mathcal{L}(\mathbf{y}^*) = \sum_{k=1}^K b_k \mathbf{x}_{S(k)} \in \mathbb{R}^N$. -/
def knnDecode {N M K : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (S : Fin K → Fin M) (b : Fin K → ℝ) : Fin N → ℝ :=
  ∑ k : Fin K, b k • fun i ↦ X i (S k)

/-- Definitional formula for `knnDecode`. -/
theorem knnDecode_def {N M K : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (S : Fin K → Fin M) (b : Fin K → ℝ) :
    knnDecode X S b = ∑ k : Fin K, b k • fun i ↦ X i (S k) := by rfl

/-- Coordinatewise evaluation of `knnDecode`:
$\mathcal{L}(\mathbf{y}^*)_i = \sum_{k=1}^K b_k X_{i, S(k)}$. -/
@[simp, grind =]
theorem knnDecode_apply {N M K : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (S : Fin K → Fin M) (b : Fin K → ℝ) (i : Fin N) :
    knnDecode X S b i = ∑ k : Fin K, b k * X i (S k) := by
  simp [knnDecode_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Mass conservation under $k$-NN convex-interpolation lifting**: if every snapshot column of
$\mathbf{X} \in \mathbb{R}^{N \times M}$ sums to $1$, then for every neighbor map
`S : Fin K → Fin M` and every convex weight vector `b : Fin K → ℝ` satisfying `IsConvexWeights b`,
the decoded field `knnDecode X S b` sums to $1$. -/
theorem knnDecode_sum_eq_one {N M K : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (S : Fin K → Fin M) {b : Fin K → ℝ}
    (hX : ∀ m : Fin M, ∑ i : Fin N, X i m = 1) (hb : IsConvexWeights b) :
    ∑ i : Fin N, knnDecode X S b i = 1 := by
  simp_rw [knnDecode_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hX, mul_one]; exact hb.2

/-- Vector dot-product form $\mathbf{1}_N^\top \mathbf{x}^* = 1$ of mass conservation for
`knnDecode`. -/
theorem ones_dotProduct_knnDecode_eq_one {N M K : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (S : Fin K → Fin M) {b : Fin K → ℝ}
    (hX : ∀ m : Fin M, ∑ i : Fin N, X i m = 1) (hb : IsConvexWeights b) :
    (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ knnDecode X S b = 1 := by
  simpa [dotProduct] using knnDecode_sum_eq_one X S hX hb

/-- **Nonnegativity preservation under $k$-NN lifting**: if all entries of $\mathbf{X}$ are
nonnegative and `IsConvexWeights b` holds, then every entry of `knnDecode X S b` is nonnegative. -/
theorem knnDecode_nonneg {N M K : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (S : Fin K → Fin M) {b : Fin K → ℝ}
    (hX : ∀ (i : Fin N) (m : Fin M), 0 ≤ X i m) (hb : IsConvexWeights b) (i : Fin N) :
    0 ≤ knnDecode X S b i := by
  rw [knnDecode_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hb.1 k) (hX i (S k))

/-- **End-to-end $k$-NN pre-image lifting on probability-simplex crowd snapshots**: for any
$0 < K \le M$, $\delta > 0$, embedded coordinates `Y : Fin M → EuclideanSpace ℝ (Fin d)`, query
latent point `yStar`, and nonnegative unit-mass snapshot matrix `X`, there exists a true $K$-NN
selection `S : Fin K ↪ Fin M` whose regularized inverse-distance $k$-NN reconstruction is
nonnegative and has unit total mass. -/
theorem exists_isKNearestNeighbors_knnDecode_simplex {N M d K : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    (Y : Fin M → EuclideanSpace ℝ (Fin d)) (yStar : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 < δ) {X : Matrix (Fin N) (Fin M) ℝ}
    (hX_nonneg : ∀ (i : Fin N) (m : Fin M), 0 ≤ X i m)
    (hX_mass : ∀ m : Fin M, ∑ i : Fin N, X i m = 1) :
    ∃ S : Fin K ↪ Fin M, IsKNearestNeighbors Y yStar S ∧
      (∀ i : Fin N, 0 ≤ knnDecode X S (knnKernelWeights Y yStar S δ) i) ∧
      ∑ i : Fin N, knnDecode X S (knnKernelWeights Y yStar S δ) i = 1 := by
  obtain ⟨S, hS⟩ := exists_isKNearestNeighbors hKM Y yStar
  have hb := isConvexWeights_knnKernelWeights hK Y yStar S hδ
  exact ⟨S, hS, knnDecode_nonneg S hX_nonneg hb, knnDecode_sum_eq_one X S hX_mass hb⟩

/-- Exact $1$-NN pre-image consistency on seen latent points: when `Y` is injective, any $1$-nearest
neighbor selection around `Y m₀` with convex weights decodes `Y m₀` to the exact column
`fun i ↦ X i m₀`. -/
theorem knnDecode_one_eq_col_of_isKNearestNeighbors {N M d : ℕ}
    (X : Matrix (Fin N) (Fin M) ℝ) {Y : Fin M → EuclideanSpace ℝ (Fin d)}
    (hY : Function.Injective Y) (m₀ : Fin M)
    {S : Fin 1 ↪ Fin M} (hS : IsKNearestNeighbors Y (Y m₀) S)
    {b : Fin 1 → ℝ} (hb : IsConvexWeights b) :
    knnDecode X S b = fun i ↦ X i m₀ := by
  have hS0 : S 0 = m₀ := by
    by_contra hne
    have hnot : m₀ ∉ Set.range S := by
      rintro ⟨k, hk⟩; rw [Fin.eq_zero k] at hk; exact hne hk
    have hle := hS 0 m₀ hnot; rw [sub_self, norm_zero] at hle
    exact hne (hY (sub_eq_zero.mp (norm_le_zero_iff.mp hle))).symm
  have hb0 : b 0 = 1 := by simpa using hb.2
  ext i; simp [knnDecode_apply, hb0, hS0]

end Papers.arxiv_2510_17657
