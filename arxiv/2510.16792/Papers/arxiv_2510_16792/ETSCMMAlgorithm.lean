module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Wai Ho Mow, "Non-Orthogonal Pilot
   Sequence Design for Multi-Cells Interference Networks", arXiv:2510.16792 (v1),
   https://arxiv.org/abs/2510.16792v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2510_16792.SystemModel
public import Papers.arxiv_2510_16792.Majorization

/-!
# The ETSC-MM Algorithm Surrogates and Complexity Reduction

This module formalizes the two-stage Majorization-Minimization (MM) reformulations (Problems
$\mathcal{P}4$–$\mathcal{P}8$, surrogates $u_1$ and $u_2$, and proxy vector $\mathbf{y}$) and the
Section IV-C complexity reduction (Kronecker factorization and exact spectral equivalence for
$\mathbf{\Lambda}_2$) of Zhi Gu and Wai Ho Mow, *Non-Orthogonal Pilot Sequence Design for
Multi-Cells Interference Networks* (`arXiv:2510.16792v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_16792.stackPilotVec`, `Papers.arxiv_2510_16792.unstackPilotVec`, and
  `Papers.arxiv_2510_16792.outerMatrix`: stacked pilot vector
  $\mathbf{x} = [\mathbf{x}_0^T, \dots, \mathbf{x}_{N-1}^T]^T \in \mathbb{C}^{\tau N}$, its
  inverse unstacking map, and the rank-one outer product $\mathbf{X} = \mathbf{x}\mathbf{x}^H$,
  together with the quartic-to-quadratic reformulation of ETSC
  (`extendedGramMatrix_eq_crossBlockMatrix`, `etsc_eq_sum_crossBlockMatrix`,
  `etsc_eq_sum_trace_outerMatrix`, `etsc_eq_quadForm_lambda1Matrix`).
- `Papers.arxiv_2510_16792.u1Surrogate`, `Papers.arxiv_2510_16792.lambda2Matrix`, and
  `Papers.arxiv_2510_16792.p5_objective_eq_p6_objective`: the first quadratic majorization
  surrogate $u_1(\mathbf{X}, \mathbf{X}^{(l)})$, proof that the leading quadratic term is constant
  ($\lambda_1 (JK)^2$) over all unit-energy pilot sequence sets (`stackPilotVec_norm_eq`,
  `vec_outerMatrix_norm_eq`), the matrix
  $\mathbf{\Lambda}_2 = \sum_{i,j} w_{ij} \mathrm{vec}(\mathbf{U}_{ij})^H
  \mathrm{vec}(\mathbf{X}^{(l)}) \mathbf{U}_{ij}$, its Hermitian property
  (`lambda2Matrix_isHermitian`, `star_dotProduct_lambda2Matrix_im_eq_zero`), and the exact
  reduction from $\mathcal{P}5$ to $\mathcal{P}6$.
- `Papers.arxiv_2510_16792.reducedLambda2Matrix`,
  `Papers.arxiv_2510_16792.reducedLambda2MatrixNoConj`,
  `Papers.arxiv_2510_16792.lambda2Matrix_eq_kronecker_one`, and
  `Papers.arxiv_2510_16792.lambda2Max`: the $N \times N$ reduced matrices
  $\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*$ and
  $\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})$, the Kronecker product
  factorization $\mathbf{\Lambda}_2 = (\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*)
  \otimes \mathbf{I}_\tau$, the exact maximum-eigenvalue identity
  $\lambda_{\max}(\mathbf{\Lambda}_2) =
  \lambda_{\max}(\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)}))$
  (`lambda2Matrix_max_eigenvalue_eq_reduced`, `lambda2Matrix_max_eigenvalue_eq_noConj`,
  `lambda2Matrix_max_eigenvalue_eq_lambda2Max`), and the unconditional Loewner upper bound
  `lambda2Max_smul_one_sub_lambda2Matrix_posSemidef`.
- `Papers.arxiv_2510_16792.u2Surrogate`, `Papers.arxiv_2510_16792.proxyVec`,
  `Papers.arxiv_2510_16792.proxyVec_eq_sparse`, `Papers.arxiv_2510_16792.seqNormSq_sub`,
  `Papers.arxiv_2510_16792.p8_objective_eq_p7_objective`, and
  `Papers.arxiv_2510_16792.u2Surrogate_eq_p8_objective`: the second quadratic majorization
  surrogate $u_2(\mathbf{x}, \mathbf{x}^{(l)})$, the proxy vector
  $\mathbf{y} = -(\mathbf{\Lambda}_2 - \lambda_1 \mathbf{x}^{(l)}(\mathbf{x}^{(l)})^H -
  \lambda_2 \mathbf{I})\mathbf{x}^{(l)}$, its fast $\mathcal{O}(N^2\tau)$ sparse evaluation
  $\mathbf{y} = -\mathbf{\Lambda}_2 \mathbf{x}^{(l)} + (N\lambda_1 + \lambda_2)\mathbf{x}^{(l)}$,
  and the exact equivalence between Problems $\mathcal{P}7$ and $\mathcal{P}8$.

## Source correspondence

- Section IV-B, Eqs. (30)–(37) and Problem $\mathcal{P}4$ (`Manuscript_v6.tex`, lines 481–527):
  `stackPilotVec`, `unstackPilotVec`, `blockSelectMatrix_mulVec_stackPilotVec`,
  `extendedGramMatrix_eq_crossBlockMatrix`, `outerMatrix`,
  `trace_crossBlockMatrix_mul_outerMatrix`, `star_vec_outerMatrix_dotProduct_vec_crossBlockMatrix`,
  `etsc_eq_sum_crossBlockMatrix`, `etsc_eq_sum_trace_outerMatrix`,
  `etsc_eq_quadForm_lambda1Matrix`.
- Section IV-B, Eqs. (38)–(42) and Problems $\mathcal{P}5$–$\mathcal{P}6$ (`Manuscript_v6.tex`,
  lines 529–565): `u1Surrogate`, `u1Surrogate_isGlobalMajorizer`, `stackPilotVec_norm_eq`,
  `vec_outerMatrix_norm_eq`, `lambda2Matrix`, `p5_objective_eq_p6_objective`,
  `lambda2Matrix_isHermitian`, `star_dotProduct_lambda2Matrix_im_eq_zero`.
- Section IV-B, Eqs. (43)–(46) and Problems $\mathcal{P}7$–$\mathcal{P}8$ (`Manuscript_v6.tex`,
  lines 566–594): `lam2_smul_one_sub_p6Matrix_posSemidef`, `u2Surrogate`, `proxyVec`,
  `seqNormSq_sub`, `p8_objective_eq_p7_objective`, `u2Surrogate_eq_p8_objective`.
- Section IV-C, Eqs. (49)–(50) (`Manuscript_v6.tex`, lines 649–666): `reducedLambda2Matrix`,
  `reducedLambda2MatrixNoConj`, `reducedLambda2Matrix_eq_map_star_noConj`,
  `lambda2Matrix_eq_kronecker_one`, `reducedLambda2Matrix_isHermitian`,
  `reducedLambda2MatrixNoConj_isHermitian`, `lambda2Max`, `lambda2Max_eq_eigenvalues₀`,
  `lambda2Max_eq_noConj_eigenvalues₀`, `lambda2Matrix_max_eigenvalue_eq_reduced`,
  `lambda2Matrix_max_eigenvalue_eq_noConj`, `lambda2Matrix_max_eigenvalue_eq_lambda2Max`,
  `lambda2Max_smul_one_sub_reduced_posSemidef`,
  `lambda2Max_smul_one_sub_lambda2Matrix_posSemidef`,
  `smul_one_sub_lambda2Matrix_posSemidef_of_reduced`, `proxyVec_eq_sparse`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16792

open Complex Matrix
open scoped BigOperators Matrix ComplexOrder Kronecker

/-! ### Section IV-B (Part 1): Stacked Pilot Vector, Outer Product, and Problem $\mathcal{P}4$ -/

/-- The stacked pilot vector $\mathbf{x} = [\mathbf{x}_0^T, \dots, \mathbf{x}_{N-1}^T]^T \in
\mathbb{C}^{\tau N}$ indexed by user-time pairs $(n, t) \in \mathrm{UserIdx}\,J\,K \times
\mathrm{Fin}\,\tau$. -/
def stackPilotVec {J K τ : ℕ} (S : PilotSeqSet J K τ) : UserIdx J K × Fin τ → ℂ :=
  fun (n, t) ↦ userSeq S n.1 n.2 t

theorem stackPilotVec_def {J K τ : ℕ} (S : PilotSeqSet J K τ) :
    stackPilotVec S = fun (n, t) ↦ userSeq S n.1 n.2 t :=
  rfl

theorem stackPilotVec_apply {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (n : UserIdx J K) (t : Fin τ) :
    stackPilotVec S (n, t) = userSeq S n.1 n.2 t :=
  rfl

/-- Inverse of `stackPilotVec`, reconstructing a multi-cell pilot sequence set
$\mathcal{S} = [\mathbf{S}_0, \dots, \mathbf{S}_{J-1}]$ from a stacked vector
$\mathbf{x} \in \mathbb{C}^{\tau N}$. -/
def unstackPilotVec {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ) : PilotSeqSet J K τ :=
  fun j t k ↦ x ((j, k), t)

theorem unstackPilotVec_def {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ) :
    unstackPilotVec x = fun j t k ↦ x ((j, k), t) :=
  rfl

@[simp, grind =]
theorem unstackPilotVec_apply {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ)
    (j : Fin J) (t : Fin τ) (k : Fin K) :
    unstackPilotVec x j t k = x ((j, k), t) :=
  rfl

theorem userSeq_unstackPilotVec {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ)
    (j : Fin J) (k : Fin K) :
    userSeq (unstackPilotVec x) j k = fun t ↦ x ((j, k), t) :=
  rfl

@[simp]
theorem unstackPilotVec_stackPilotVec {J K τ : ℕ} (S : PilotSeqSet J K τ) :
    unstackPilotVec (stackPilotVec S) = S :=
  rfl

@[simp]
theorem stackPilotVec_unstackPilotVec {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ) :
    stackPilotVec (unstackPilotVec x) = x :=
  rfl

/-- Multiplying the stacked pilot vector $\mathbf{x}$ by the $n$-th block selection matrix
$\mathbf{T}_n$ extracts the $n$-th user's pilot sequence
$\mathbf{x}_n = \mathbf{T}_n \mathbf{x}$. -/
theorem blockSelectMatrix_mulVec_stackPilotVec {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (n : UserIdx J K) :
    blockSelectMatrix n *ᵥ stackPilotVec S = userSeq S n.1 n.2 := by
  rw [blockSelectMatrix_mulVec]
  rfl

/-- The cross-block quadratic form $\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x}$ on the stacked pilot
vector $\mathbf{x}$ equals the $(i.2, j.2)$ entry of $\mathbf{S}_{i.1}^H \mathbf{S}_{j.1}$. -/
theorem star_dotProduct_crossBlockMatrix_mulVec_stackPilotVec {J K τ : ℕ}
    (S : PilotSeqSet J K τ) (i j : UserIdx J K) :
    star (stackPilotVec S) ⬝ᵥ (crossBlockMatrix i j *ᵥ stackPilotVec S) =
      ((S i.1)ᴴ * S j.1) i.2 j.2 := by
  rw [star_dotProduct_crossBlockMatrix_mulVec, Matrix.mul_apply]
  rfl

/-- The cross-block quadratic form $\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x}$ on the stacked pilot
vector $\mathbf{x}$ equals the $(i, j)$ entry of the system Gram matrix
$\mathbf{G} = \mathcal{S}^H \mathcal{S}$. -/
theorem star_dotProduct_crossBlockMatrix_mulVec_stackPilotVec_eq_systemGramMatrix {J K τ : ℕ}
    (S : PilotSeqSet J K τ) (i j : UserIdx J K) :
    star (stackPilotVec S) ⬝ᵥ (crossBlockMatrix i j *ᵥ stackPilotVec S) =
      systemGramMatrix S i j :=
  star_dotProduct_crossBlockMatrix_mulVec_stackPilotVec S i j

/-- Representation of the $(i, j)$ entry of the extended Gram matrix $\mathbf{G_B}$ via the block
selection product $\mathbf{U}_{ij} = \mathbf{T}_i^H \mathbf{T}_j$:
$[\mathbf{G_B}]_{i,j} = \sqrt{w_{i,j}}\,\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x}$. -/
theorem extendedGramMatrix_eq_crossBlockMatrix {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (i j : UserIdx J K) :
    extendedGramMatrix S B i j =
      (Real.sqrt (weightMatrix B K i j) : ℂ) *
        (star (stackPilotVec S) ⬝ᵥ (crossBlockMatrix i j *ᵥ stackPilotVec S)) := by
  rw [extendedGramMatrix_apply, weightMatrix_apply,
    star_dotProduct_crossBlockMatrix_mulVec_stackPilotVec]

/-- The $\tau N \times \tau N$ rank-one Hermitian outer product matrix
$\mathbf{X} = \mathbf{x}\mathbf{x}^H$ associated with a stacked vector
$\mathbf{x} \in \mathbb{C}^{\tau N}$. -/
def outerMatrix {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ) :
    Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ :=
  Matrix.vecMulVec x (star x)

theorem outerMatrix_def {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ) :
    outerMatrix x = Matrix.vecMulVec x (star x) :=
  rfl

@[simp, grind =]
theorem outerMatrix_apply {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ)
    (p q : UserIdx J K × Fin τ) :
    outerMatrix x p q = x p * star (x q) :=
  rfl

theorem outerMatrix_posSemidef {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ) :
    (outerMatrix x).PosSemidef :=
  posSemidef_vecMulVec_self_star x

theorem outerMatrix_isHermitian {J K τ : ℕ} (x : UserIdx J K × Fin τ → ℂ) :
    (outerMatrix x).IsHermitian :=
  (outerMatrix_posSemidef x).isHermitian

theorem outerMatrix_mulVec {J K τ : ℕ} (x y : UserIdx J K × Fin τ → ℂ) :
    outerMatrix x *ᵥ y = (star x ⬝ᵥ y) • x := by
  ext p
  simp only [mulVec, dotProduct, outerMatrix_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Cyclic trace identity $\mathrm{Tr}(\mathbf{A} \mathbf{x}\mathbf{x}^H) =
\mathbf{x}^H \mathbf{A} \mathbf{x}$ for any $\tau N \times \tau N$ matrix $\mathbf{A}$. -/
theorem trace_mul_outerMatrix {J K τ : ℕ}
    (A : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ)
    (x : UserIdx J K × Fin τ → ℂ) :
    (A * outerMatrix x).trace = star x ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerMatrix_apply, dotProduct, mulVec,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Trace representation $\mathrm{Tr}(\mathbf{U}_{ij} \mathbf{X}) =
\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x}$ for $\mathbf{X} = \mathbf{x}\mathbf{x}^H$. -/
theorem trace_crossBlockMatrix_mul_outerMatrix {J K τ : ℕ} (i j : UserIdx J K)
    (x : UserIdx J K × Fin τ → ℂ) :
    (crossBlockMatrix i j * outerMatrix x).trace =
      star x ⬝ᵥ (crossBlockMatrix i j *ᵥ x) :=
  trace_mul_outerMatrix (crossBlockMatrix i j) x

/-- Vectorized inner product identity
$\mathrm{vec}(\mathbf{X})^H \mathrm{vec}(\mathbf{U}_{ij}) =
\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x}$ for $\mathbf{X} = \mathbf{x}\mathbf{x}^H$. -/
theorem star_vec_outerMatrix_dotProduct_vec_crossBlockMatrix {J K τ : ℕ} (i j : UserIdx J K)
    (x : UserIdx J K × Fin τ → ℂ) :
    star (Matrix.vec (outerMatrix x)) ⬝ᵥ Matrix.vec (crossBlockMatrix i j) =
      star x ⬝ᵥ (crossBlockMatrix i j *ᵥ x) := by
  rw [Matrix.star_vec_dotProduct_vec, (outerMatrix_isHermitian x).eq,
    Matrix.trace_mul_comm (outerMatrix x) (crossBlockMatrix i j),
    trace_crossBlockMatrix_mul_outerMatrix]

/-- Conjugate vectorized inner product identity
$\mathrm{vec}(\mathbf{U}_{ij})^H \mathrm{vec}(\mathbf{X}) =
(\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x})^* = \mathbf{x}^H \mathbf{U}_{ji} \mathbf{x}$
for $\mathbf{X} = \mathbf{x}\mathbf{x}^H$. -/
theorem star_vec_crossBlockMatrix_dotProduct_vec_outerMatrix {J K τ : ℕ} (i j : UserIdx J K)
    (x : UserIdx J K × Fin τ → ℂ) :
    star (Matrix.vec (crossBlockMatrix i j)) ⬝ᵥ Matrix.vec (outerMatrix x) =
      star (star x ⬝ᵥ (crossBlockMatrix i j *ᵥ x)) := by
  rw [← star_vec_outerMatrix_dotProduct_vec_crossBlockMatrix, star_dotProduct]

/-- First reformulation of ETSC in terms of the stacked pilot vector $\mathbf{x}$ and cross-block
matrices $\mathbf{U}_{ij}$:
$\|\mathbf{G_B}\|_F^2 = \sum_{i,j} w_{i,j} |\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x}|^2$. -/
theorem etsc_eq_sum_crossBlockMatrix {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB : ∀ m n, 0 ≤ B m n) :
    etsc S B =
      ∑ i : UserIdx J K, ∑ j : UserIdx J K,
        weightMatrix B K i j *
          ‖star (stackPilotVec S) ⬝ᵥ (crossBlockMatrix i j *ᵥ stackPilotVec S)‖ ^ 2 := by
  rw [etsc_def, frobNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : 0 ≤ weightMatrix B K i j := by
    rw [weightMatrix_apply]
    exact hB i.1 j.1
  rw [extendedGramMatrix_eq_crossBlockMatrix, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw]

/-- Second reformulation of ETSC in terms of the rank-one outer product
$\mathbf{X} = \mathbf{x}\mathbf{x}^H$:
$\|\mathbf{G_B}\|_F^2 = \sum_{i,j} w_{i,j} |\mathrm{Tr}(\mathbf{U}_{ij} \mathbf{X})|^2$. -/
theorem etsc_eq_sum_trace_outerMatrix {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB : ∀ m n, 0 ≤ B m n) :
    etsc S B =
      ∑ i : UserIdx J K, ∑ j : UserIdx J K,
        weightMatrix B K i j *
          ‖(crossBlockMatrix i j * outerMatrix (stackPilotVec S)).trace‖ ^ 2 := by
  rw [etsc_eq_sum_crossBlockMatrix S B hB]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_crossBlockMatrix_mul_outerMatrix]

/-- Third reformulation of ETSC (Problem $\mathcal{P}4$ objective):
$\|\mathbf{G_B}\|_F^2 = \mathrm{vec}(\mathbf{X})^H \mathbf{\Lambda}_1 \mathrm{vec}(\mathbf{X})$. -/
theorem etsc_eq_quadForm_lambda1Matrix {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB : ∀ m n, 0 ≤ B m n) :
    etsc S B =
      quadForm (lambda1Matrix B K τ) (Matrix.vec (outerMatrix (stackPilotVec S))) := by
  rw [etsc_eq_sum_crossBlockMatrix S B hB, lambda1Matrix_quadForm_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_vec_crossBlockMatrix_dotProduct_vec_outerMatrix, Complex.normSq_eq_norm_sq, norm_star]

/-! ### Section IV-B (Part 2): First Majorization Step $u_1$, Matrix $\mathbf{\Lambda}_2$, and
Reduction to $\mathcal{P}5$ / $\mathcal{P}6$ -/

/-- The first quadratic majorization surrogate $u_1(\mathbf{X}, \mathbf{X}^{(l)})$ for the
$\mathcal{P}4$ objective $\mathrm{vec}(\mathbf{X})^H \mathbf{\Lambda}_1 \mathrm{vec}(\mathbf{X})$
using $\mathbf{M}_1 = \lambda_1 \mathbf{I}$. -/
def u1Surrogate {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 : ℝ)
    (X X_l : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) : ℝ :=
  quadMajorizer (lambda1Matrix B K τ) ((lam1 : ℂ) • 1) (Matrix.vec X) (Matrix.vec X_l)

theorem u1Surrogate_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 : ℝ)
    (X X_l : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) :
    u1Surrogate B lam1 X X_l =
      quadMajorizer (lambda1Matrix B K τ) ((lam1 : ℂ) • 1) (Matrix.vec X) (Matrix.vec X_l) :=
  rfl

@[simp]
theorem u1Surrogate_self {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 : ℝ)
    (X_l : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) :
    u1Surrogate B lam1 X_l X_l = quadForm (lambda1Matrix B K τ) (Matrix.vec X_l) :=
  quadMajorizer_self _ _ _

/-- Whenever all weights satisfy $B_{m,n} \le 1$ and $\tau \le \lambda_1$, the matrix
$\lambda_1 \mathbf{I} - \mathbf{\Lambda}_1$ is positive semidefinite. -/
private theorem lam1_smul_one_sub_lambda1Matrix_posSemidef {J K τ : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} {lam1 : ℝ}
    (hB : ∀ m n : Fin J, B m n ≤ 1) (hlam1 : (τ : ℝ) ≤ lam1) :
    ((lam1 : ℂ) •
        (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
          ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ) -
      lambda1Matrix B K τ).PosSemidef := by
  have hdecomp :
      (lam1 : ℂ) •
          (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
            ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ) -
        lambda1Matrix B K τ =
      ((τ : ℂ) • 1 - lambda1Matrix B K τ) +
        ((lam1 - (τ : ℝ) : ℝ) : ℂ) • 1 := by
    have h1 : (((lam1 - (τ : ℝ) : ℝ) : ℂ) •
        (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
          ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ)) =
        (lam1 : ℂ) • 1 - (τ : ℂ) • 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, sub_smul]
    rw [h1, sub_add_sub_cancel']
  rw [hdecomp]
  refine (tau_smul_one_sub_lambda1Matrix_posSemidef K τ hB).add ?_
  have hnonneg : (0 : ℂ) ≤ ((lam1 - (τ : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast sub_nonneg.mpr hlam1
  exact PosSemidef.one.smul hnonneg

/-- When $B_{m,n} \le 1$ for all $m, n$ and $\tau \le \lambda_1$,
$u_1(\mathbf{X}, \mathbf{X}^{(l)})$ is a global majorizer of
$\mathbf{X} \mapsto \mathrm{vec}(\mathbf{X})^H \mathbf{\Lambda}_1 \mathrm{vec}(\mathbf{X})$. -/
theorem u1Surrogate_isGlobalMajorizer {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ} {lam1 : ℝ}
    (hB : ∀ m n : Fin J, B m n ≤ 1) (hlam1 : (τ : ℝ) ≤ lam1) :
    IsGlobalMajorizer
      (fun X : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ ↦
        quadForm (lambda1Matrix B K τ) (Matrix.vec X))
      (u1Surrogate B lam1) := by
  have hL : (lambda1Matrix B K τ).IsHermitian := lambda1Matrix_isHermitian B K τ
  have hM : ((lam1 : ℂ) •
      (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
        ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal lam1)
  have hML := lam1_smul_one_sub_lambda1Matrix_posSemidef (K := K) hB hlam1
  exact (quadMajorizer_isGlobalMajorizer hL hM hML).comp Matrix.vec

/-- Specialization of `u1Surrogate_isGlobalMajorizer` to the exact analytical maximum eigenvalue
$\lambda_1 = \tau$. -/
theorem u1Surrogate_tau_isGlobalMajorizer {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : ∀ m n : Fin J, B m n ≤ 1) :
    IsGlobalMajorizer
      (fun X : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ ↦
        quadForm (lambda1Matrix B K τ) (Matrix.vec X))
      (u1Surrogate B (τ : ℝ)) :=
  u1Surrogate_isGlobalMajorizer hB le_rfl

/-- Complex inner product decomposition of $\mathbf{x}^H \mathbf{x}$ as the sum of the user block
energies $\sum_{n=0}^{N-1} \|\mathbf{x}_n\|^2$. -/
theorem star_dotProduct_self_eq_ofReal_sum_seqNormSq {J K τ : ℕ}
    (x : UserIdx J K × Fin τ → ℂ) :
    star x ⬝ᵥ x = ((∑ n : UserIdx J K, seqNormSq (fun t ↦ x (n, t)) : ℝ) : ℂ) := by
  rw [dotProduct, Fintype.sum_prod_type, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [seqNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- The squared Euclidean norm $\mathrm{Re}(\mathbf{x}^H \mathbf{x})$ of a stacked vector
$\mathbf{x} \in \mathbb{C}^{\tau N}$ decomposes as the sum of the user block energies
$\sum_{n=0}^{N-1} \|\mathbf{x}_n\|^2$. -/
theorem star_dotProduct_self_eq_sum_seqNormSq {J K τ : ℕ}
    (x : UserIdx J K × Fin τ → ℂ) :
    (star x ⬝ᵥ x).re = ∑ n : UserIdx J K, seqNormSq (fun t ↦ x (n, t)) := by
  rw [star_dotProduct_self_eq_ofReal_sum_seqNormSq, Complex.ofReal_re]

/-- For any unit-energy pilot sequence set $\mathcal{S}$, the stacked pilot vector $\mathbf{x}$
satisfies $\mathbf{x}^H \mathbf{x} = JK$. -/
theorem star_stackPilotVec_dotProduct_self {J K τ : ℕ} {S : PilotSeqSet J K τ}
    (hS : IsUnitEnergyPilotSet S) :
    star (stackPilotVec S) ⬝ᵥ stackPilotVec S = (J : ℂ) * (K : ℂ) := by
  rw [star_dotProduct_self_eq_ofReal_sum_seqNormSq]
  have hunit : ∀ n : UserIdx J K, seqNormSq (fun t ↦ stackPilotVec S (n, t)) = 1 :=
    fun n ↦ hS n.1 n.2
  simp_rw [hunit]
  simp

/-- Real-valued norm identity $\mathrm{Re}(\mathbf{x}^H \mathbf{x}) = JK$ for the stacked pilot
vector of a unit-energy pilot sequence set. -/
theorem stackPilotVec_norm_eq {J K τ : ℕ} {S : PilotSeqSet J K τ}
    (hS : IsUnitEnergyPilotSet S) :
    (star (stackPilotVec S) ⬝ᵥ stackPilotVec S).re = (J : ℝ) * (K : ℝ) := by
  have h := congrArg Complex.re (star_stackPilotVec_dotProduct_self hS)
  have hcast : ((J : ℂ) * (K : ℂ)).re = (J : ℝ) * (K : ℝ) := by
    have h1 : (J : ℂ) * (K : ℂ) = (((J : ℝ) * (K : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.ofReal_re]
  exact h.trans hcast

/-- For any two stacked vectors $\mathbf{x}, \mathbf{y} \in \mathbb{C}^{\tau N}$, the Frobenius
inner product of their outer products satisfies
$\mathrm{vec}(\mathbf{x}\mathbf{x}^H)^H \mathrm{vec}(\mathbf{y}\mathbf{y}^H) =
(\mathbf{y}^H \mathbf{x})(\mathbf{x}^H \mathbf{y})$. -/
theorem star_vec_outerMatrix_dotProduct_vec_outerMatrix {J K τ : ℕ}
    (x y : UserIdx J K × Fin τ → ℂ) :
    star (Matrix.vec (outerMatrix x)) ⬝ᵥ Matrix.vec (outerMatrix y) =
      (star y ⬝ᵥ x) * (star x ⬝ᵥ y) := by
  rw [Matrix.star_vec_dotProduct_vec, (outerMatrix_isHermitian x).eq,
    Matrix.trace_mul_comm (outerMatrix x) (outerMatrix y), trace_mul_outerMatrix,
    outerMatrix_mulVec, dotProduct_smul, smul_eq_mul]

/-- The squared Frobenius norm of $\mathbf{X} = \mathbf{x}\mathbf{x}^H$ satisfies
$\mathrm{vec}(\mathbf{X})^H \mathrm{vec}(\mathbf{X}) = (\mathbf{x}^H \mathbf{x})^2$. -/
theorem star_vec_outerMatrix_dotProduct_self {J K τ : ℕ}
    (x : UserIdx J K × Fin τ → ℂ) :
    star (Matrix.vec (outerMatrix x)) ⬝ᵥ Matrix.vec (outerMatrix x) =
      (star x ⬝ᵥ x) ^ 2 := by
  rw [star_vec_outerMatrix_dotProduct_vec_outerMatrix, sq]

/-- For any unit-energy pilot sequence set $\mathcal{S}$, the vectorized outer product
$\mathrm{vec}(\mathbf{X})$ has constant squared norm $(JK)^2$. -/
theorem vec_outerMatrix_norm_eq {J K τ : ℕ} {S : PilotSeqSet J K τ}
    (hS : IsUnitEnergyPilotSet S) :
    (star (Matrix.vec (outerMatrix (stackPilotVec S))) ⬝ᵥ
      Matrix.vec (outerMatrix (stackPilotVec S))).re =
      ((J : ℝ) * (K : ℝ)) ^ 2 := by
  have h := star_vec_outerMatrix_dotProduct_self (stackPilotVec S)
  rw [star_stackPilotVec_dotProduct_self hS] at h
  have hcast : (((J : ℂ) * (K : ℂ)) ^ 2) = ((((J : ℝ) * (K : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, hcast, Complex.ofReal_re]

/-- For any unit-energy pilot sequence set $\mathcal{S}$, the leading term
$\mathrm{vec}(\mathbf{X})^H (\lambda_1 \mathbf{I}) \mathrm{vec}(\mathbf{X})$ of the first
majorizer $u_1(\mathbf{X}, \mathbf{X}^{(l)})$ equals the constant $\lambda_1 (JK)^2$. -/
theorem quadForm_smul_one_vec_outerMatrix {J K τ : ℕ} {S : PilotSeqSet J K τ}
    (hS : IsUnitEnergyPilotSet S) (lam1 : ℝ) :
    quadForm
      ((lam1 : ℂ) •
        (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
          ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ))
      (Matrix.vec (outerMatrix (stackPilotVec S))) =
      lam1 * ((J : ℝ) * (K : ℝ)) ^ 2 := by
  rw [quadForm_smul_one, vec_outerMatrix_norm_eq hS]

/-- The $\tau N \times \tau N$ matrix
$\mathbf{\Lambda}_2 = \sum_{i=1}^N \sum_{j=1}^N w_{i,j}\,\mathrm{vec}(\mathbf{U}_{ij})^H
\mathrm{vec}(\mathbf{X}^{(l)})\,\mathbf{U}_{ij}$ from the first majorization step. -/
def lambda2Matrix {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (X_l : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) :
    Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ :=
  ∑ i : UserIdx J K, ∑ j : UserIdx J K,
    ((weightMatrix B K i j : ℂ) *
      (star (Matrix.vec (crossBlockMatrix i j)) ⬝ᵥ Matrix.vec X_l)) •
      crossBlockMatrix i j

theorem lambda2Matrix_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (X_l : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) :
    lambda2Matrix B X_l =
      ∑ i : UserIdx J K, ∑ j : UserIdx J K,
        ((weightMatrix B K i j : ℂ) *
          (star (Matrix.vec (crossBlockMatrix i j)) ⬝ᵥ Matrix.vec X_l)) •
          crossBlockMatrix i j :=
  rfl

/-- Intrinsic bilinear identity connecting $\mathbf{\Lambda}_1$ and $\mathbf{\Lambda}_2$: for
$\mathbf{X} = \mathbf{x}\mathbf{x}^H$ and any matrix $\mathbf{X}^{(l)}$,
$\mathrm{vec}(\mathbf{X})^H \mathbf{\Lambda}_1 \mathrm{vec}(\mathbf{X}^{(l)}) =
\mathbf{x}^H \mathbf{\Lambda}_2 \mathbf{x}$. -/
theorem star_vec_outerMatrix_dotProduct_lambda1Matrix_mulVec {J K τ : ℕ}
    (B : Matrix (Fin J) (Fin J) ℝ) (x : UserIdx J K × Fin τ → ℂ)
    (X_l : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) :
    star (Matrix.vec (outerMatrix x)) ⬝ᵥ (lambda1Matrix B K τ *ᵥ Matrix.vec X_l) =
      star x ⬝ᵥ (lambda2Matrix B X_l *ᵥ x) := by
  have hlam1 : lambda1Matrix B K τ =
      ∑ i : UserIdx J K, ∑ j : UserIdx J K,
        (weightMatrix B K i j : ℂ) •
          Matrix.vecMulVec (Matrix.vec (crossBlockMatrix (τ := τ) i j))
            (star (Matrix.vec (crossBlockMatrix (τ := τ) i j))) := rfl
  have hvec : ∀ (u v w : (UserIdx J K × Fin τ) × (UserIdx J K × Fin τ) → ℂ),
      Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
    intro u v w
    ext p
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hlam1, lambda2Matrix_def]
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, hvec, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_vec_outerMatrix_dotProduct_vec_crossBlockMatrix]
  ring

/-- Complex algebraic equivalence between the linear surrogate term of $\mathcal{P}5$ and the
quadratic form of $\mathcal{P}6$:
$\mathrm{vec}(\mathbf{X})^H (\mathbf{\Lambda}_1 - \lambda_1 \mathbf{I})
\mathrm{vec}(\mathbf{X}^{(l)}) =
\mathbf{x}^H (\mathbf{\Lambda}_2 - \lambda_1 \mathbf{x}^{(l)}(\mathbf{x}^{(l)})^H)\mathbf{x}$. -/
theorem star_vec_outerMatrix_dotProduct_sub_eq {J K τ : ℕ}
    (B : Matrix (Fin J) (Fin J) ℝ) (lam1 : ℝ) (x x_l : UserIdx J K × Fin τ → ℂ) :
    star (Matrix.vec (outerMatrix x)) ⬝ᵥ
        ((lambda1Matrix B K τ - (lam1 : ℂ) • 1) *ᵥ Matrix.vec (outerMatrix x_l)) =
      star x ⬝ᵥ
        ((lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l) *ᵥ x) := by
  rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub,
    star_vec_outerMatrix_dotProduct_lambda1Matrix_mulVec, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_mulVec, outerMatrix_mulVec, dotProduct_smul, dotProduct_smul,
    star_vec_outerMatrix_dotProduct_vec_outerMatrix, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Exact equality between the objective of Problem $\mathcal{P}5$ and the objective of Problem
$\mathcal{P}6$:
$\mathrm{Re}\!\left(\mathrm{vec}(\mathbf{X})^H (\mathbf{\Lambda}_1 - \lambda_1 \mathbf{I})
\mathrm{vec}(\mathbf{X}^{(l)})\right) =
\mathrm{Re}\!\left(\mathbf{x}^H (\mathbf{\Lambda}_2 -
\lambda_1 \mathbf{x}^{(l)}(\mathbf{x}^{(l)})^H)\mathbf{x}\right)$. -/
theorem p5_objective_eq_p6_objective {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 : ℝ)
    (x x_l : UserIdx J K × Fin τ → ℂ) :
    (star (Matrix.vec (outerMatrix x)) ⬝ᵥ
        ((lambda1Matrix B K τ - (lam1 : ℂ) • 1) *ᵥ Matrix.vec (outerMatrix x_l))).re =
      quadForm (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l) x := by
  rw [quadForm_apply, star_vec_outerMatrix_dotProduct_sub_eq]

/-- Expansion of the first majorizer $u_1(\mathbf{X}, \mathbf{X}^{(l)})$ at any unit-energy pilot
sequence set $\mathcal{S}$ in terms of the $\mathcal{P}6$ quadratic objective and constants
independent of $\mathcal{S}$. -/
theorem u1Surrogate_outerMatrix_eq {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 : ℝ)
    {S : PilotSeqSet J K τ} (hS : IsUnitEnergyPilotSet S) (x_l : UserIdx J K × Fin τ → ℂ) :
    u1Surrogate B lam1 (outerMatrix (stackPilotVec S)) (outerMatrix x_l) =
      lam1 * ((J : ℝ) * (K : ℝ)) ^ 2 +
        2 * quadForm (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l)
          (stackPilotVec S) +
        quadForm ((lam1 : ℂ) • 1 - lambda1Matrix B K τ) (Matrix.vec (outerMatrix x_l)) := by
  rw [u1Surrogate_def, quadMajorizer_def, ← quadForm_apply,
    quadForm_smul_one_vec_outerMatrix hS, p5_objective_eq_p6_objective, ← quadForm_apply]

/-- Complex conjugation swaps the user indices in the cross-block quadratic form:
$(\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x})^* = \mathbf{x}^H \mathbf{U}_{ji} \mathbf{x}$. -/
theorem star_dotProduct_crossBlockMatrix_conj {J K τ : ℕ} (i j : UserIdx J K)
    (x : UserIdx J K × Fin τ → ℂ) :
    star (star x ⬝ᵥ (crossBlockMatrix i j *ᵥ x)) =
      star x ⬝ᵥ (crossBlockMatrix j i *ᵥ x) := by
  rw [star_dotProduct_crossBlockMatrix_mulVec, star_dotProduct_crossBlockMatrix_mulVec,
    star_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [star_mul, star_star, mul_comm]

/-- Complex conjugation swaps the user indices in the vectorized cross-block inner product with
$\mathrm{vec}(\mathbf{x}\mathbf{x}^H)$:
$(\mathrm{vec}(\mathbf{U}_{ij})^H \mathrm{vec}(\mathbf{X}))^* =
\mathrm{vec}(\mathbf{U}_{ji})^H \mathrm{vec}(\mathbf{X})$. -/
theorem star_star_vec_crossBlockMatrix_dotProduct_vec_outerMatrix {J K τ : ℕ}
    (i j : UserIdx J K) (x : UserIdx J K × Fin τ → ℂ) :
    star (star (Matrix.vec (crossBlockMatrix i j)) ⬝ᵥ Matrix.vec (outerMatrix x)) =
      star (Matrix.vec (crossBlockMatrix j i)) ⬝ᵥ Matrix.vec (outerMatrix x) := by
  rw [star_vec_crossBlockMatrix_dotProduct_vec_outerMatrix, star_star,
    star_vec_crossBlockMatrix_dotProduct_vec_outerMatrix,
    star_dotProduct_crossBlockMatrix_conj]

/-- The $(i, j)$ and $(j, i)$ unweighted summands
$\mathbf{x}^H (\mathrm{vec}(\mathbf{U}_{ij})^H \mathrm{vec}(\mathbf{X}^{(l)}) \mathbf{U}_{ij})
\mathbf{x}$ and
$\mathbf{x}^H (\mathrm{vec}(\mathbf{U}_{ji})^H \mathrm{vec}(\mathbf{X}^{(l)}) \mathbf{U}_{ji})
\mathbf{x}$ form a pair of complex conjugates. -/
theorem star_crossBlockMatrix_summand_eq {J K τ : ℕ} (i j : UserIdx J K)
    (x x_l : UserIdx J K × Fin τ → ℂ) :
    star
      (star x ⬝ᵥ
        (((star (Matrix.vec (crossBlockMatrix i j)) ⬝ᵥ Matrix.vec (outerMatrix x_l)) •
          crossBlockMatrix i j) *ᵥ x)) =
      star x ⬝ᵥ
        (((star (Matrix.vec (crossBlockMatrix j i)) ⬝ᵥ Matrix.vec (outerMatrix x_l)) •
          crossBlockMatrix j i) *ᵥ x) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, star_mul, mul_comm, smul_mulVec,
    dotProduct_smul, smul_eq_mul, star_star_vec_crossBlockMatrix_dotProduct_vec_outerMatrix,
    star_dotProduct_crossBlockMatrix_conj]

/-- When the interference power factor matrix $\mathbf{B}$ is symmetric, $\mathbf{\Lambda}_2$ is
Hermitian. -/
theorem lambda2Matrix_isHermitian {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (x_l : UserIdx J K × Fin τ → ℂ) :
    (lambda2Matrix B (outerMatrix x_l)).IsHermitian := by
  change (lambda2Matrix B (outerMatrix x_l))ᴴ = lambda2Matrix B (outerMatrix x_l)
  unfold lambda2Matrix
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_smul, crossBlockMatrix_conjTranspose]
  congr 1
  have hw : star (weightMatrix B K j i : ℂ) = (weightMatrix B K i j : ℂ) := by
    rw [weightMatrix_apply, weightMatrix_apply, hB.apply j.1 i.1]
    simp
  rw [star_mul, mul_comm, hw, star_star_vec_crossBlockMatrix_dotProduct_vec_outerMatrix]

/-- When $\mathbf{B}$ is symmetric, $\mathbf{x}^H \mathbf{\Lambda}_2 \mathbf{x}$ has zero
imaginary part (is purely real) for every $\mathbf{x} \in \mathbb{C}^{\tau N}$. -/
theorem star_dotProduct_lambda2Matrix_im_eq_zero {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (x x_l : UserIdx J K × Fin τ → ℂ) :
    (star x ⬝ᵥ (lambda2Matrix B (outerMatrix x_l) *ᵥ x)).im = 0 :=
  (lambda2Matrix_isHermitian hB x_l).im_star_dotProduct_mulVec_self x

/-! ### Section IV-C (Part 1): Kronecker Factorization of $\mathbf{\Lambda}_2$ -/

/-- The $N \times N$ reduced matrix $\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*$
whose Kronecker product with $\mathbf{I}_\tau$ equals $\mathbf{\Lambda}_2$. -/
def reducedLambda2Matrix {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) : Matrix (UserIdx J K) (UserIdx J K) ℂ :=
  Matrix.hadamard ((weightMatrix B K).map Complex.ofReal) ((systemGramMatrix S_l).map star)

theorem reducedLambda2Matrix_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) :
    reducedLambda2Matrix B S_l =
      Matrix.hadamard ((weightMatrix B K).map Complex.ofReal) ((systemGramMatrix S_l).map star) :=
  rfl

@[simp, grind =]
theorem reducedLambda2Matrix_apply {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) (i j : UserIdx J K) :
    reducedLambda2Matrix B S_l i j =
      (weightMatrix B K i j : ℂ) * star (systemGramMatrix S_l i j) :=
  rfl

/-- Kronecker product simplification of $\mathbf{\Lambda}_2$:
$\mathbf{\Lambda}_2 = (\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*) \otimes
\mathbf{I}_\tau$. -/
theorem lambda2Matrix_eq_kronecker_one {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) :
    lambda2Matrix B (outerMatrix (stackPilotVec S_l)) =
      Matrix.kroneckerMap (· * ·) (reducedLambda2Matrix B S_l) (1 : Matrix (Fin τ) (Fin τ) ℂ) := by
  ext p q
  rw [lambda2Matrix_def, Matrix.sum_apply, kroneckerMap_apply, reducedLambda2Matrix_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single p.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q.1]
    · rw [Matrix.smul_apply, crossBlockMatrix_apply, smul_eq_mul,
        star_vec_crossBlockMatrix_dotProduct_vec_outerMatrix,
        star_dotProduct_crossBlockMatrix_mulVec_stackPilotVec_eq_systemGramMatrix]
      by_cases ht : p.2 = q.2 <;> simp [ht]
    · intro j' _ hjj'
      rw [Matrix.smul_apply, crossBlockMatrix_apply, smul_eq_mul]
      simp [Ne.symm hjj']
    · intro hq
      exact (hq (Finset.mem_univ q.1)).elim
  · intro i' _ hii'
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [Matrix.smul_apply, crossBlockMatrix_apply, smul_eq_mul]
    simp [Ne.symm hii']
  · intro hp
    exact (hp (Finset.mem_univ p.1)).elim

/-- When $\mathbf{B}$ is symmetric, the $N \times N$ reduced matrix
$\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*$ is Hermitian. -/
theorem reducedLambda2Matrix_isHermitian {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (S_l : PilotSeqSet J K τ) :
    (reducedLambda2Matrix B S_l).IsHermitian := by
  ext i j
  change star (reducedLambda2Matrix B S_l j i) = reducedLambda2Matrix B S_l i j
  have hw : star (weightMatrix B K j i : ℂ) = (weightMatrix B K i j : ℂ) := by
    rw [weightMatrix_apply, weightMatrix_apply, hB.apply j.1 i.1]
    simp
  rw [reducedLambda2Matrix_apply, reducedLambda2Matrix_apply, star_mul, mul_comm, hw, star_star,
    systemGramMatrix_apply, systemGramMatrix_apply,
    conjTranspose_mul_apply, conjTranspose_mul_apply, star_star, seqInner_conj_symm]

/-- Any eigenvalue upper bound $\lambda_2 \mathbf{I}_N \succeq
\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*$ on the $N \times N$ reduced matrix
transfers directly to $\lambda_2 \mathbf{I}_{\tau N} \succeq \mathbf{\Lambda}_2$. -/
theorem smul_one_sub_lambda2Matrix_posSemidef_of_reduced {J K τ : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} {S_l : PilotSeqSet J K τ} {lam2 : ℝ}
    (h : ((lam2 : ℂ) • (1 : Matrix (UserIdx J K) (UserIdx J K) ℂ) -
      reducedLambda2Matrix B S_l).PosSemidef) :
    ((lam2 : ℂ) •
        (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix (stackPilotVec S_l))).PosSemidef := by
  rw [lambda2Matrix_eq_kronecker_one]
  exact smul_one_sub_kronecker_one_posSemidef h

/-- The unconjugated $N \times N$ reduced matrix
$\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})$ sharing the same spectrum as
`reducedLambda2Matrix B S_l`. -/
def reducedLambda2MatrixNoConj {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) : Matrix (UserIdx J K) (UserIdx J K) ℂ :=
  Matrix.hadamard ((weightMatrix B K).map Complex.ofReal) (systemGramMatrix S_l)

theorem reducedLambda2MatrixNoConj_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) :
    reducedLambda2MatrixNoConj B S_l =
      Matrix.hadamard ((weightMatrix B K).map Complex.ofReal) (systemGramMatrix S_l) :=
  rfl

@[simp, grind =]
theorem reducedLambda2MatrixNoConj_apply {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) (i j : UserIdx J K) :
    reducedLambda2MatrixNoConj B S_l i j =
      (weightMatrix B K i j : ℂ) * systemGramMatrix S_l i j :=
  rfl

/-- Entrywise complex conjugation maps the unconjugated reduced matrix
$\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})$ to
$\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*$. -/
theorem reducedLambda2Matrix_eq_map_star_noConj {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) :
    reducedLambda2Matrix B S_l = (reducedLambda2MatrixNoConj B S_l).map star := by
  ext i j
  rw [reducedLambda2Matrix_apply, Matrix.map_apply, reducedLambda2MatrixNoConj_apply,
    star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]

/-- When $\mathbf{B}$ is symmetric, the unconjugated $N \times N$ reduced matrix
$\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})$ is Hermitian. -/
theorem reducedLambda2MatrixNoConj_isHermitian {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (S_l : PilotSeqSet J K τ) :
    (reducedLambda2MatrixNoConj B S_l).IsHermitian := by
  have h := isHermitian_map_star (reducedLambda2Matrix_isHermitian hB S_l)
  have heq : (reducedLambda2Matrix B S_l).map star = reducedLambda2MatrixNoConj B S_l := by
    rw [reducedLambda2Matrix_eq_map_star_noConj]
    ext i j
    simp
  rwa [heq] at h

/-- Congruence of sorted maximum eigenvalues `eigenvalues₀ ⟨0, _⟩` for equal Hermitian matrices. -/
private theorem isHermitian_eigenvalues₀_zero_congr {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A B : Matrix m m ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  subst hAB
  rfl

/-- The concrete maximum eigenvalue $\lambda_2 = \lambda_{\max}(\mathbf{\Lambda}_2) =
\lambda_{\max}(\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*)$ computed from the
$N \times N$ Hermitian reduced matrix (defaulting to $0$ when the system is empty or the reduced
matrix is not Hermitian). -/
noncomputable def lambda2Max {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) : ℝ :=
  if h : (reducedLambda2Matrix B S_l).IsHermitian ∧ 0 < J ∧ 0 < K then
    have : Nonempty (UserIdx J K) := ⟨(⟨0, h.2.1⟩, ⟨0, h.2.2⟩)⟩
    h.1.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  else 0

/-- For symmetric $\mathbf{B}$ and $J, K > 0$, `lambda2Max B S_l` equals the largest sorted
eigenvalue of `reducedLambda2Matrix B S_l`. -/
theorem lambda2Max_eq_eigenvalues₀ {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (hJ : 0 < J) (hK : 0 < K) (S_l : PilotSeqSet J K τ) :
    have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
    lambda2Max B S_l =
      (reducedLambda2Matrix_isHermitian hB S_l).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
  dsimp only [lambda2Max]
  split_ifs with h
  · rfl
  · exact (h ⟨reducedLambda2Matrix_isHermitian hB S_l, hJ, hK⟩).elim

/-- For symmetric $\mathbf{B}$ and $J, K > 0$, `lambda2Max B S_l` equals the largest sorted
eigenvalue of the unconjugated reduced matrix
$\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})$. -/
theorem lambda2Max_eq_noConj_eigenvalues₀ {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (hJ : 0 < J) (hK : 0 < K) (S_l : PilotSeqSet J K τ) :
    have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
    lambda2Max B S_l =
      (reducedLambda2MatrixNoConj_isHermitian hB S_l).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
  rw [lambda2Max_eq_eigenvalues₀ hB hJ hK S_l]
  exact (isHermitian_eigenvalues₀_zero_congr
    (reducedLambda2Matrix_eq_map_star_noConj B S_l)
    (reducedLambda2Matrix_isHermitian hB S_l)
    (isHermitian_map_star (reducedLambda2MatrixNoConj_isHermitian hB S_l))).trans
    (isHermitian_map_star_max_eigenvalue (reducedLambda2MatrixNoConj_isHermitian hB S_l))

/-- Exact maximum-eigenvalue reduction from $\mathbf{\Lambda}_2 \in \mathbb{C}^{\tau N \times
\tau N}$ to the $N \times N$ Hermitian reduced matrix
$\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)})^*$. -/
theorem lambda2Matrix_max_eigenvalue_eq_reduced {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (hJ : 0 < J) (hK : 0 < K) (hτ : 0 < τ) (S_l : PilotSeqSet J K τ) :
    have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
    have : Nonempty (Fin τ) := ⟨⟨0, hτ⟩⟩
    (lambda2Matrix_isHermitian hB (stackPilotVec S_l)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (reducedLambda2Matrix_isHermitian hB S_l).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
  have : Nonempty (Fin τ) := ⟨⟨0, hτ⟩⟩
  exact (isHermitian_eigenvalues₀_zero_congr
    (lambda2Matrix_eq_kronecker_one B S_l)
    (lambda2Matrix_isHermitian hB (stackPilotVec S_l))
    ((reducedLambda2Matrix_isHermitian hB S_l).kronecker Matrix.isHermitian_one)).trans
    (isHermitian_kronecker_one_max_eigenvalue (reducedLambda2Matrix_isHermitian hB S_l))

/-- Exact spectral identity
$\lambda_{\max}(\mathbf{\Lambda}_2) =
\lambda_{\max}(\mathbf{W} \odot ((\mathcal{S}^{(l)})^H \mathcal{S}^{(l)}))$ reducing the
maximum-eigenvalue computation from $\tau N \times \tau N$ to $N \times N$ without entrywise
conjugation. -/
theorem lambda2Matrix_max_eigenvalue_eq_noConj {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (hJ : 0 < J) (hK : 0 < K) (hτ : 0 < τ) (S_l : PilotSeqSet J K τ) :
    have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
    have : Nonempty (Fin τ) := ⟨⟨0, hτ⟩⟩
    (lambda2Matrix_isHermitian hB (stackPilotVec S_l)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (reducedLambda2MatrixNoConj_isHermitian hB S_l).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
  have : Nonempty (Fin τ) := ⟨⟨0, hτ⟩⟩
  exact (lambda2Matrix_max_eigenvalue_eq_reduced hB hJ hK hτ S_l).trans
    ((lambda2Max_eq_eigenvalues₀ hB hJ hK S_l).symm.trans
      (lambda2Max_eq_noConj_eigenvalues₀ hB hJ hK S_l))

/-- For symmetric $\mathbf{B}$ and $J, K, \tau > 0$, the largest eigenvalue of $\mathbf{\Lambda}_2$
equals `lambda2Max B S_l`. -/
theorem lambda2Matrix_max_eigenvalue_eq_lambda2Max {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsSymm) (hJ : 0 < J) (hK : 0 < K) (hτ : 0 < τ) (S_l : PilotSeqSet J K τ) :
    have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
    have : Nonempty (Fin τ) := ⟨⟨0, hτ⟩⟩
    (lambda2Matrix_isHermitian hB (stackPilotVec S_l)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      lambda2Max B S_l := by
  have : Nonempty (UserIdx J K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
  have : Nonempty (Fin τ) := ⟨⟨0, hτ⟩⟩
  exact (lambda2Matrix_max_eigenvalue_eq_reduced hB hJ hK hτ S_l).trans
    (lambda2Max_eq_eigenvalues₀ hB hJ hK S_l).symm

/-- For any symmetric matrix $\mathbf{B}$ (with no dimension positivity assumptions),
`lambda2Max B S_l • I - reducedLambda2Matrix B S_l` is positive semidefinite. -/
theorem lambda2Max_smul_one_sub_reduced_posSemidef {J K τ : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : B.IsSymm) (S_l : PilotSeqSet J K τ) :
    ((lambda2Max B S_l : ℂ) • (1 : Matrix (UserIdx J K) (UserIdx J K) ℂ) -
      reducedLambda2Matrix B S_l).PosSemidef := by
  by_cases hJK : 0 < J ∧ 0 < K
  · have : Nonempty (UserIdx J K) := ⟨(⟨0, hJK.1⟩, ⟨0, hJK.2⟩)⟩
    rw [lambda2Max_eq_eigenvalues₀ hB hJK.1 hJK.2 S_l]
    exact isHermitian_eigenvalues₀_zero_smul_one_sub_posSemidef
      (reducedLambda2Matrix_isHermitian hB S_l)
  · have hzero : (lambda2Max B S_l : ℂ) • (1 : Matrix (UserIdx J K) (UserIdx J K) ℂ) -
        reducedLambda2Matrix B S_l = 0 := by
      ext ⟨j, k⟩ _
      exact (hJK ⟨lt_of_le_of_lt (Nat.zero_le _) j.isLt,
        lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩).elim
    rw [hzero]
    exact PosSemidef.zero

/-- Unconditional Loewner upper bound for $\mathbf{\Lambda}_2$: for any symmetric $\mathbf{B}$,
`lambda2Max B S_l • I - lambda2Matrix B (outerMatrix (stackPilotVec S_l))` is positive
semidefinite. -/
theorem lambda2Max_smul_one_sub_lambda2Matrix_posSemidef {J K τ : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : B.IsSymm) (S_l : PilotSeqSet J K τ) :
    ((lambda2Max B S_l : ℂ) •
        (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix (stackPilotVec S_l))).PosSemidef :=
  smul_one_sub_lambda2Matrix_posSemidef_of_reduced
    (lambda2Max_smul_one_sub_reduced_posSemidef hB S_l)

/-! ### Section IV-B (Part 3) & Section IV-C (Part 2): Second Majorization Step $u_2$, Proxy Vector
$\mathbf{y}$, and Problem $\mathcal{P}8$ Reformulation -/

/-- Since $\lambda_1 \mathbf{x}^{(l)}(\mathbf{x}^{(l)})^H \succeq \mathbf{0}$ for $\lambda_1 \ge 0$,
any upper bound $\lambda_2 \mathbf{I} \succeq \mathbf{\Lambda}_2$ also satisfies
$\lambda_2 \mathbf{I} \succeq \mathbf{\Lambda}_2 -
\lambda_1 \mathbf{x}^{(l)}(\mathbf{x}^{(l)})^H$. -/
theorem lam2_smul_one_sub_p6Matrix_posSemidef {J K τ : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} {lam1 lam2 : ℝ} {x_l : UserIdx J K × Fin τ → ℂ}
    (hlam1 : 0 ≤ lam1)
    (hlam2 : ((lam2 : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix x_l)).PosSemidef) :
    ((lam2 : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l)).PosSemidef := by
  rw [← sub_add]
  refine hlam2.add ?_
  have hnonneg : (0 : ℂ) ≤ (lam1 : ℂ) := by exact_mod_cast hlam1
  exact (outerMatrix_posSemidef x_l).smul hnonneg

/-- The second quadratic majorization surrogate $u_2(\mathbf{x}, \mathbf{x}^{(l)})$ for the
$\mathcal{P}6$ objective $\mathbf{x}^H (\mathbf{\Lambda}_2 -
\lambda_1 \mathbf{x}^{(l)}(\mathbf{x}^{(l)})^H)\mathbf{x}$ using $\mathbf{M}_2 = \lambda_2
\mathbf{I}$. -/
def u2Surrogate {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ)
    (x x_l : UserIdx J K × Fin τ → ℂ) : ℝ :=
  quadMajorizer (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l)
    ((lam2 : ℂ) • 1) x x_l

theorem u2Surrogate_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ)
    (x x_l : UserIdx J K × Fin τ → ℂ) :
    u2Surrogate B lam1 lam2 x x_l =
      quadMajorizer (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l)
        ((lam2 : ℂ) • 1) x x_l :=
  rfl

@[simp]
theorem u2Surrogate_self {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ)
    (x_l : UserIdx J K × Fin τ → ℂ) :
    u2Surrogate B lam1 lam2 x_l x_l =
      quadForm (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l) x_l :=
  quadMajorizer_self _ _ _

/-- When $\mathbf{B}$ is symmetric, $\lambda_1 \ge 0$, and
$\lambda_2 \mathbf{I} - \mathbf{\Lambda}_2$ is positive semidefinite, $u_2(\cdot, \mathbf{x}^{(l)})$
majorizes the $\mathcal{P}6$ objective at $\mathbf{x}^{(l)}$. -/
theorem u2Surrogate_isMajorizerOn {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {lam1 lam2 : ℝ} {x_l : UserIdx J K × Fin τ → ℂ}
    (hB : B.IsSymm) (hlam1 : 0 ≤ lam1)
    (hlam2 : ((lam2 : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix x_l)).PosSemidef)
    (X : Set (UserIdx J K × Fin τ → ℂ)) :
    IsMajorizerOn
      (quadForm (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l))
      (u2Surrogate B lam1 lam2) X x_l := by
  have hL : (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l).IsHermitian :=
    (lambda2Matrix_isHermitian hB x_l).sub
      ((outerMatrix_isHermitian x_l).smul (Complex.conj_ofReal lam1))
  have hM : ((lam2 : ℂ) •
      (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal lam2)
  have hML := lam2_smul_one_sub_p6Matrix_posSemidef hlam1 hlam2
  refine ⟨fun x _ ↦ ?_, u2Surrogate_self B lam1 lam2 x_l⟩
  rw [u2Surrogate_def]
  exact quadForm_le_quadMajorizer hL hM hML x x_l

/-- The proxy vector
$\mathbf{y} = -(\mathbf{\Lambda}_2 - \lambda_1 \mathbf{x}^{(l)}(\mathbf{x}^{(l)})^H -
\lambda_2 \mathbf{I})\mathbf{x}^{(l)} \in \mathbb{C}^{\tau N}$ in Problem $\mathcal{P}8$. -/
def proxyVec {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ)
    (x_l : UserIdx J K × Fin τ → ℂ) : UserIdx J K × Fin τ → ℂ :=
  -((lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l - (lam2 : ℂ) • 1) *ᵥ x_l)

theorem proxyVec_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ)
    (x_l : UserIdx J K × Fin τ → ℂ) :
    proxyVec B lam1 lam2 x_l =
      -((lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l -
        (lam2 : ℂ) • 1) *ᵥ x_l) :=
  rfl

/-- Fast $\mathcal{O}(N^2\tau)$ sparse evaluation of the proxy vector $\mathbf{y}$ when
$\mathcal{S}^{(l)}$ has unit-energy pilot sequences:
$\mathbf{y} = -\mathbf{\Lambda}_2 \mathbf{x}^{(l)} + (N\lambda_1 + \lambda_2)\mathbf{x}^{(l)}$. -/
theorem proxyVec_eq_sparse {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ)
    (S_l : PilotSeqSet J K τ) (hS_l : IsUnitEnergyPilotSet S_l) :
    proxyVec B lam1 lam2 (stackPilotVec S_l) =
      -(lambda2Matrix B (outerMatrix (stackPilotVec S_l)) *ᵥ stackPilotVec S_l) +
        ((((J * K : ℕ) : ℝ) * lam1 + lam2 : ℝ) : ℂ) • stackPilotVec S_l := by
  unfold proxyVec
  rw [sub_mulVec, sub_mulVec, smul_mulVec, outerMatrix_mulVec,
    star_stackPilotVec_dotProduct_self hS_l, smul_mulVec, one_mulVec]
  ext p
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Expansion of the squared Euclidean distance $\|\mathbf{a} - \mathbf{b}\|^2$ between two complex
sequences of length $\tau$:
$\|\mathbf{a} - \mathbf{b}\|^2 = \|\mathbf{a}\|^2 - 2\,\mathrm{Re}\langle \mathbf{a}, \mathbf{b}
\rangle + \|\mathbf{b}\|^2$. -/
theorem seqNormSq_sub {τ : ℕ} (a b : Fin τ → ℂ) :
    seqNormSq (fun t ↦ a t - b t) = seqNormSq a - 2 * (seqInner a b).re + seqNormSq b := by
  rw [seqNormSq_def, seqNormSq_def, seqNormSq_def, seqInner_def, Complex.re_sum]
  have hterm : ∀ t : Fin τ,
      ‖a t - b t‖ ^ 2 = ‖a t‖ ^ 2 - 2 * (a t * star (b t)).re + ‖b t‖ ^ 2 := by
    intro t
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.star_def]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The sum of the real parts of the block inner products $\sum_{n=0}^{N-1} \mathrm{Re}\langle
\mathbf{x}_n, \mathbf{y}_n \rangle$ equals $\mathrm{Re}(\mathbf{x}^H \mathbf{y})$. -/
theorem sum_seqInner_re_eq_star_dotProduct_re {J K τ : ℕ}
    (x y : UserIdx J K × Fin τ → ℂ) :
    (∑ n : UserIdx J K, (seqInner (fun t ↦ x (n, t)) (fun t ↦ y (n, t))).re) =
      (star x ⬝ᵥ y).re := by
  have h :
      star x ⬝ᵥ y =
        ∑ n : UserIdx J K, seqInner (fun t ↦ y (n, t)) (fun t ↦ x (n, t)) := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [seqInner_def]
    refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← seqInner_conj_symm, Complex.star_def, Complex.conj_re]

/-- Equivalence of Problem $\mathcal{P}7$ and Problem $\mathcal{P}8$: for any unit-energy pilot
sequence set $\mathcal{S}$ with stacked vector $\mathbf{x}$ and proxy vector $\mathbf{y}$,
$\sum_{n=0}^{N-1} \|\mathbf{x}_n - \mathbf{y}_n\|^2 = JK +
2\,\mathrm{Re}(\mathbf{x}^H (\mathbf{\Lambda}_2 - \lambda_1 \mathbf{x}^{(l)}(\mathbf{x}^{(l)})^H -
\lambda_2 \mathbf{I})\mathbf{x}^{(l)}) + \sum_{n=0}^{N-1} \|\mathbf{y}_n\|^2$. -/
theorem p8_objective_eq_p7_objective {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) {S : PilotSeqSet J K τ} (hS : IsUnitEnergyPilotSet S)
    (x_l : UserIdx J K × Fin τ → ℂ) :
    (∑ n : UserIdx J K,
        seqNormSq (fun t ↦ stackPilotVec S (n, t) - proxyVec B lam1 lam2 x_l (n, t))) =
      (J : ℝ) * (K : ℝ) +
        2 * (star (stackPilotVec S) ⬝ᵥ
          ((lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l -
            (lam2 : ℂ) • 1) *ᵥ x_l)).re +
        ∑ n : UserIdx J K, seqNormSq (fun t ↦ proxyVec B lam1 lam2 x_l (n, t)) := by
  simp_rw [seqNormSq_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnorm : (∑ n : UserIdx J K, seqNormSq (fun t ↦ stackPilotVec S (n, t))) =
      (J : ℝ) * (K : ℝ) := by
    rw [← star_dotProduct_self_eq_sum_seqNormSq, stackPilotVec_norm_eq hS]
  rw [hnorm, sum_seqInner_re_eq_star_dotProduct_re, proxyVec, dotProduct_neg, Complex.neg_re]
  ring

/-- Exact affine identity relating the second majorizer $u_2(\mathbf{x}, \mathbf{x}^{(l)})$ and the
separable squared-distance objective $\sum_{n=0}^{N-1} \|\mathbf{x}_n - \mathbf{y}_n\|^2$ of
Problem $\mathcal{P}8$ for any unit-energy pilot sequence set $\mathcal{S}$. -/
theorem u2Surrogate_eq_p8_objective {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) {S : PilotSeqSet J K τ} (hS : IsUnitEnergyPilotSet S)
    (x_l : UserIdx J K × Fin τ → ℂ) :
    u2Surrogate B lam1 lam2 (stackPilotVec S) x_l =
      (∑ n : UserIdx J K,
        seqNormSq (fun t ↦ stackPilotVec S (n, t) - proxyVec B lam1 lam2 x_l (n, t))) +
      ((lam2 - 1) * ((J : ℝ) * (K : ℝ)) -
        (∑ n : UserIdx J K, seqNormSq (fun t ↦ proxyVec B lam1 lam2 x_l (n, t))) +
        quadForm
          ((lam2 : ℂ) • 1 -
            (lambda2Matrix B (outerMatrix x_l) - (lam1 : ℂ) • outerMatrix x_l)) x_l) := by
  rw [u2Surrogate_def, quadMajorizer_def, p8_objective_eq_p7_objective B lam1 lam2 hS x_l,
    ← quadForm_apply, quadForm_smul_one, stackPilotVec_norm_eq hS, ← quadForm_apply]
  ring

end Papers.arxiv_2510_16792
