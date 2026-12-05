module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Optimal Control for Transformer
   Architectures: Enhancing Generalization, Robustness and Efficiency", arXiv:2505.13499 (v1),
   https://arxiv.org/abs/2505.13499v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic

/-!
# Core Definitions for Optimal Control of Transformer Architectures

This module formalizes the core architectural, linear-algebraic, loss-function, and optimal-control
definitions for `arXiv:2505.13499v1` under standard Lean axioms:

1. **Matrix vectorization, Frobenius geometry, and output operator norm**: isometric equivalence
   between $d \times n$ real hidden-state matrices equipped with the Frobenius norm and Euclidean
   vectors in $\mathbb{R}^{d \times n}$ and $\mathbb{R}^{dn}$, together with the Euclidean
   $2$-operator norm of output-layer weight matrices.
2. **Regression and classification terminal losses**: linear output layer with mean-squared error
   loss, and softmax output layer with cross-entropy / log-sum-exp loss over the probability
   simplex.
3. **Standard Transformer and OT-Transformer architectures**: token embeddings, multihead
   self-attention in both token-wise inner-product form and matrix form, feed-forward residual
   blocks, Euler-discretized OT-Transformer forward propagation with transport regularization, and
   continuous-time hidden-state ODE trajectories and control functionals.

## Main declarations

- `Papers.arxiv_2505_13499.vecMatrix`, `Papers.arxiv_2505_13499.unvecMatrix`,
  `Papers.arxiv_2505_13499.vecEquiv`, `Papers.arxiv_2505_13499.vecFlatEquiv`,
  `Papers.arxiv_2505_13499.frobeniusNorm`, `Papers.arxiv_2505_13499.frobeniusInner`,
  `Papers.arxiv_2505_13499.matrixGrad`
- `Papers.arxiv_2505_13499.outputLin`, `Papers.arxiv_2505_13499.outputOpNorm`
- `Papers.arxiv_2505_13499.softmaxVec`, `Papers.arxiv_2505_13499.logSumExpVec`,
  `Papers.arxiv_2505_13499.IsProbSimplexVec`, `Papers.arxiv_2505_13499.mseLoss`,
  `Papers.arxiv_2505_13499.regressionOutput`, `Papers.arxiv_2505_13499.regressionLoss`,
  `Papers.arxiv_2505_13499.crossEntropyLoss`, `Papers.arxiv_2505_13499.classificationOutput`,
  `Papers.arxiv_2505_13499.classificationLoss`
- `Papers.arxiv_2505_13499.AttentionHead`, `Papers.arxiv_2505_13499.TransformerBlock`,
  `Papers.arxiv_2505_13499.thickstunMHSACol`, `Papers.arxiv_2505_13499.matrixMHSAColWithLN`,
  `Papers.arxiv_2505_13499.selfAttentionCol`,
  `Papers.arxiv_2505_13499.standardTransformerForward`,
  `Papers.arxiv_2505_13499.otEulerTrajectory`, `Papers.arxiv_2505_13499.otDiscreteReg`,
  `Papers.arxiv_2505_13499.IsHiddenTrajectory`,
  `Papers.arxiv_2505_13499.controlSampleObjective`,
  `Papers.arxiv_2505_13499.controlHamiltonianVal`

## Source correspondence

- `main_arxiv_neurips2025.tex` (`arXiv:2505.13499v1`):
  `\label{sec:background}`, `\label{eq:Hamiltonian_raw}`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for statement-level notes
in downstream proof modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_13499

open Finset MeasureTheory Real
open scoped Matrix

/-! ### 1. Matrix Vectorization, Frobenius Norm, and Output Operator Norm -/

/-- Vectorization mapping a hidden-state matrix $X \in \mathbb{R}^{d \times n}$ to
`EuclideanSpace ℝ (Fin d × Fin n)`. -/
def vecMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : EuclideanSpace ℝ (Fin d × Fin n) :=
  WithLp.toLp 2 fun p : Fin d × Fin n ↦ X p.1 p.2

theorem vecMatrix_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    vecMatrix X = WithLp.toLp 2 fun p : Fin d × Fin n ↦ X p.1 p.2 := by
  rfl

@[simp, grind =]
theorem ofLp_vecMatrix_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (p : Fin d × Fin n) :
    (vecMatrix X).ofLp p = X p.1 p.2 := by
  rfl

/-- Inverse of `vecMatrix`, reshaping a vector in `EuclideanSpace ℝ (Fin d × Fin n)` into a
$d \times n$ matrix. -/
def unvecMatrix {d n : ℕ} (x : EuclideanSpace ℝ (Fin d × Fin n)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x.ofLp (i, j)

theorem unvecMatrix_def {d n : ℕ} (x : EuclideanSpace ℝ (Fin d × Fin n)) :
    unvecMatrix x = Matrix.of fun i j ↦ x.ofLp (i, j) := by
  rfl

@[simp, grind =]
theorem unvecMatrix_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d × Fin n)) (i : Fin d)
    (j : Fin n) : unvecMatrix x i j = x.ofLp (i, j) := by
  rfl

@[simp]
theorem unvecMatrix_vecMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    unvecMatrix (vecMatrix X) = X := by
  ext i j
  rfl

@[simp]
theorem vecMatrix_unvecMatrix {d n : ℕ} (x : EuclideanSpace ℝ (Fin d × Fin n)) :
    vecMatrix (unvecMatrix x) = x := by
  ext ⟨i, j⟩
  rfl

/-- Linear equivalence between $d \times n$ matrices and `EuclideanSpace ℝ (Fin d × Fin n)`. -/
def vecEquiv (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin n) where
  toFun := vecMatrix
  invFun := unvecMatrix
  map_add' X Y := by
    ext ⟨i, j⟩
    rfl
  map_smul' c X := by
    ext ⟨i, j⟩
    rfl
  left_inv := unvecMatrix_vecMatrix
  right_inv := vecMatrix_unvecMatrix

@[simp]
theorem vecEquiv_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    vecEquiv d n X = vecMatrix X := by
  rfl

@[simp]
theorem vecEquiv_symm_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d × Fin n)) :
    (vecEquiv d n).symm x = unvecMatrix x := by
  rfl

/-- Linear isometric equivalence flattening `EuclideanSpace ℝ (Fin d × Fin n)` onto
`EuclideanSpace ℝ (Fin (d * n))`. -/
def euclideanProdEquivFlat (d n : ℕ) :
    EuclideanSpace ℝ (Fin d × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d * n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv

@[simp]
theorem ofLp_euclideanProdEquivFlat_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d × Fin n))
    (k : Fin (d * n)) :
    (euclideanProdEquivFlat d n x).ofLp k = x.ofLp (finProdFinEquiv.symm k) := by
  rfl

/-- Flat vectorization $\mathrm{vec} : \mathbb{R}^{d \times n} \simeq \mathbb{R}^{dn}$ into
`EuclideanSpace ℝ (Fin (d * n))`. -/
def vecFlatEquiv (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d * n)) :=
  (vecEquiv d n).trans (euclideanProdEquivFlat d n).toLinearEquiv

@[simp]
theorem vecFlatEquiv_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    vecFlatEquiv d n X = euclideanProdEquivFlat d n (vecMatrix X) := by
  rfl

@[simp]
theorem vecFlatEquiv_symm_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin (d * n))) :
    (vecFlatEquiv d n).symm x = unvecMatrix ((euclideanProdEquivFlat d n).symm x) := by
  rfl

/-- Frobenius norm $\|X\|_F$ of a matrix $X \in \mathbb{R}^{d \times n}$, defined via Mathlib's
canonical `Matrix.frobeniusNormedAddCommGroup`. -/
def frobeniusNorm {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm X

theorem frobeniusNorm_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusNorm X =
      @Norm.norm (Matrix (Fin d) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm X := by
  rfl

/-- The Euclidean norm of `vecMatrix X` coincides with the Frobenius norm `frobeniusNorm X`. -/
@[simp]
theorem norm_vecMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖vecMatrix X‖ = frobeniusNorm X := by
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2]
  have hsum :
      (∑ p : Fin d × Fin n, ‖X p.1 p.2‖ ^ 2) =
        ∑ i : Fin d, ∑ j : Fin n, ‖X i j‖ ^ (2 : ℝ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    norm_cast
  rw [Real.sqrt_eq_rpow]
  simp_rw [ofLp_vecMatrix_apply]
  rw [hsum]

/-- Flat vectorization `vecFlatEquiv` preserves the Frobenius norm. -/
theorem norm_vecFlatEquiv {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖vecFlatEquiv d n X‖ = frobeniusNorm X := by
  rw [vecFlatEquiv_apply, LinearIsometryEquiv.norm_map, norm_vecMatrix]

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ frobeniusNorm X := by
  rw [← norm_vecMatrix]
  exact norm_nonneg _

@[simp]
theorem frobeniusNorm_zero (d n : ℕ) :
    frobeniusNorm (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := by
  rw [← norm_vecMatrix, ← vecEquiv_apply, map_zero, norm_zero]

/-- Symmetry of Frobenius distance. -/
theorem frobeniusNorm_sub_comm {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusNorm (X - Y) = frobeniusNorm (Y - X) := by
  rw [← norm_vecMatrix, ← norm_vecMatrix]
  change ‖vecEquiv d n X - vecEquiv d n Y‖ = ‖vecEquiv d n Y - vecEquiv d n X‖
  exact norm_sub_rev _ _

/-- Triangle inequality for the Frobenius norm. -/
theorem frobeniusNorm_add_le {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusNorm (X + Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  rw [← norm_vecMatrix, ← norm_vecMatrix, ← norm_vecMatrix]
  change ‖vecEquiv d n X + vecEquiv d n Y‖ ≤ ‖vecEquiv d n X‖ + ‖vecEquiv d n Y‖
  exact norm_add_le _ _

/-- Absolute homogeneity of the Frobenius norm under real scalar multiplication. -/
theorem frobeniusNorm_smul {d n : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusNorm (c • X) = |c| * frobeniusNorm X := by
  rw [← norm_vecMatrix, ← norm_vecMatrix]
  change ‖c • vecEquiv d n X‖ = |c| * ‖vecEquiv d n X‖
  rw [norm_smul, Real.norm_eq_abs]

theorem frobeniusNorm_eq_zero_iff {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ} :
    frobeniusNorm X = 0 ↔ X = 0 := by
  rw [← norm_vecMatrix, norm_eq_zero]
  change vecEquiv d n X = 0 ↔ X = 0
  exact LinearEquiv.map_eq_zero_iff (vecEquiv d n)

/-- Squared Frobenius norm equals the sum of squared entries. -/
theorem frobeniusNorm_sq {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusNorm X ^ 2 = ∑ i : Fin d, ∑ j : Fin n, X i j ^ 2 := by
  rw [← norm_vecMatrix, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Frobenius inner product $\langle X, Y \rangle_F = \sum_{i,j} X_{i,j} Y_{i,j}$ on
$\mathbb{R}^{d \times n}$. -/
def frobeniusInner {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin n, X i j * Y i j

theorem frobeniusInner_def {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusInner X Y = ∑ i : Fin d, ∑ j : Fin n, X i j * Y i j := by
  rfl

/-- `frobeniusInner X Y` coincides with the standard Euclidean inner product of `vecMatrix X` and
`vecMatrix Y`. -/
theorem inner_vecMatrix {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) :
    inner ℝ (vecMatrix X) (vecMatrix Y) = frobeniusInner X Y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, frobeniusInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Spatial Frobenius gradient of a scalar function $\Phi : \mathbb{R}^{d \times n} \to \mathbb{R}$,
transported from `gradient` on `EuclideanSpace ℝ (Fin d × Fin n)`. -/
def matrixGrad {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  unvecMatrix (gradient (fun x ↦ Φ (unvecMatrix x)) (vecMatrix X))

theorem matrixGrad_def {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    matrixGrad Φ X = unvecMatrix (gradient (fun x ↦ Φ (unvecMatrix x)) (vecMatrix X)) := by
  rfl

@[simp]
theorem vecMatrix_matrixGrad {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    vecMatrix (matrixGrad Φ X) = gradient (fun x ↦ Φ (unvecMatrix x)) (vecMatrix X) := by
  rw [matrixGrad_def, vecMatrix_unvecMatrix]

/-- Continuous linear map `EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ c` induced by an output-layer
weight matrix $\boldsymbol{\psi}_o \in \mathbb{R}^{c \times m}$. -/
def outputLin {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ c :=
  (Matrix.toEuclideanLin ψ_o).toContinuousLinearMap

theorem outputLin_def {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) :
    outputLin ψ_o = (Matrix.toEuclideanLin ψ_o).toContinuousLinearMap := by
  rfl

@[simp]
theorem ofLp_outputLin_apply {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) :
    (outputLin ψ_o x).ofLp = ψ_o *ᵥ x.ofLp := by
  rfl

/-- Euclidean $2$-operator norm $\|\boldsymbol{\psi}_o\|_2$ of an output-layer weight matrix
$\boldsymbol{\psi}_o$, defined via Mathlib's `Matrix.instL2OpNormedAddCommGroup`. -/
def outputOpNorm {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) : ℝ :=
  @Norm.norm (Matrix c m ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm ψ_o

theorem outputOpNorm_def {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) :
    outputOpNorm ψ_o =
      @Norm.norm (Matrix c m ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm ψ_o := by
  rfl

/-- `outputOpNorm ψ_o` equals the operator norm of `outputLin ψ_o` between Euclidean $L^2$
spaces. -/
theorem outputOpNorm_eq_opNorm_outputLin {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) :
    outputOpNorm ψ_o = ‖outputLin ψ_o‖ := by
  let _ : NormedAddCommGroup (Matrix c m ℝ) := Matrix.instL2OpNormedAddCommGroup
  exact Matrix.l2_opNorm_def ψ_o

/-- The Euclidean $2$-operator norm of an output-layer matrix is nonnegative. -/
theorem outputOpNorm_nonneg {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) :
    0 ≤ outputOpNorm ψ_o := by
  rw [outputOpNorm_eq_opNorm_outputLin]
  exact norm_nonneg _

/-- Operator $2$-norm equality $\|\boldsymbol{\psi}_o^\top\|_2 = \|\boldsymbol{\psi}_o\|_2$. -/
@[simp]
theorem outputOpNorm_transpose {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    [DecidableEq c] (ψ_o : Matrix c m ℝ) :
    outputOpNorm (ψ_oᵀ) = outputOpNorm ψ_o := by
  let _ : NormedAddCommGroup (Matrix c m ℝ) := Matrix.instL2OpNormedAddCommGroup
  let _ : NormedAddCommGroup (Matrix m c ℝ) := Matrix.instL2OpNormedAddCommGroup
  simpa [outputOpNorm_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose ψ_o)

/-- Submultiplicativity of `outputLin ψ_o` against `outputOpNorm ψ_o` on Euclidean vectors. -/
theorem norm_outputLin_le {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) :
    ‖outputLin ψ_o x‖ ≤ outputOpNorm ψ_o * ‖x‖ := by
  rw [outputOpNorm_eq_opNorm_outputLin]
  exact ContinuousLinearMap.le_opNorm (outputLin ψ_o) x

/-! ### 2. Softmax, Log-Sum-Exp, Regression Loss, and Classification Loss -/

/-- Euclidean softmax mapping $\mathrm{Softmax} : \mathbb{R}^m \to \mathbb{R}^m$, built on
`Finset.softmax` over `Finset.univ`. -/
def softmaxVec {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 ((Finset.univ : Finset (Fin m)).softmax z.ofLp)

theorem softmaxVec_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    softmaxVec z = WithLp.toLp 2 ((Finset.univ : Finset (Fin m)).softmax z.ofLp) := by
  rfl

@[simp, grind =]
theorem ofLp_softmaxVec_apply {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (softmaxVec z).ofLp i = (Finset.univ : Finset (Fin m)).softmax z.ofLp i := by
  rfl

/-- Log-sum-exp functional $\log(\sum_{i=1}^m e^{z_i})$ on `EuclideanSpace ℝ (Fin m)`, built on
`Finset.logSumExp` over `Finset.univ`. -/
def logSumExpVec {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (Finset.univ : Finset (Fin m)).logSumExp z.ofLp

theorem logSumExpVec_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    logSumExpVec z = (Finset.univ : Finset (Fin m)).logSumExp z.ofLp := by
  rfl

/-- Membership in the probability simplex $\Delta^{c-1} \subseteq \mathbb{R}^c$, defined via
`Finset.IsSimplexWeightOn` over `Finset.univ`. -/
def IsProbSimplexVec {c : ℕ} (y : EuclideanSpace ℝ (Fin c)) : Prop :=
  (Finset.univ : Finset (Fin c)).IsSimplexWeightOn y.ofLp

theorem isProbSimplexVec_def {c : ℕ} (y : EuclideanSpace ℝ (Fin c)) :
    IsProbSimplexVec y = (Finset.univ : Finset (Fin c)).IsSimplexWeightOn y.ofLp := by
  rfl

@[simp, grind =]
theorem isProbSimplexVec_iff {c : ℕ} {y : EuclideanSpace ℝ (Fin c)} :
    IsProbSimplexVec y ↔ (∀ i : Fin c, 0 ≤ y.ofLp i) ∧ ∑ i : Fin c, y.ofLp i = 1 := by
  simp [isProbSimplexVec_def, Finset.isSimplexWeightOn_iff]

/-- Linear regression output map $\hat{\mathbf{y}} = \boldsymbol{\psi}_o \mathbf{x}$. -/
def regressionOutput {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) : EuclideanSpace ℝ c :=
  outputLin ψ_o x

theorem regressionOutput_def {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) :
    regressionOutput ψ_o = outputLin ψ_o := by
  rfl

@[simp]
theorem regressionOutput_apply {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) :
    regressionOutput ψ_o x = outputLin ψ_o x := by
  rfl

/-- Mean-squared error loss $\mathrm{MSE}(\hat{\mathbf{y}}, \mathbf{y}) = \frac{1}{2}
\|\hat{\mathbf{y}} - \mathbf{y}\|_2^2$. -/
def mseLoss {c : Type*} [Fintype c] (yHat y : EuclideanSpace ℝ c) : ℝ :=
  (1 / 2 : ℝ) * ‖yHat - y‖ ^ 2

theorem mseLoss_def {c : Type*} [Fintype c] (yHat y : EuclideanSpace ℝ c) :
    mseLoss yHat y = (1 / 2 : ℝ) * ‖yHat - y‖ ^ 2 := by
  rfl

@[simp]
theorem mseLoss_apply {c : Type*} [Fintype c] (yHat y : EuclideanSpace ℝ c) :
    mseLoss yHat y = (1 / 2 : ℝ) * ‖yHat - y‖ ^ 2 := by
  rfl

/-- Regression terminal loss $G(\mathbf{x}, \mathbf{y}) = \frac{1}{2}\|\boldsymbol{\psi}_o\mathbf{x}
- \mathbf{y}\|_2^2$. -/
def regressionLoss {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ c) : ℝ :=
  mseLoss (regressionOutput ψ_o x) y

theorem regressionLoss_def {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ c) :
    regressionLoss ψ_o x y = (1 / 2 : ℝ) * ‖outputLin ψ_o x - y‖ ^ 2 := by
  rfl

@[simp]
theorem regressionLoss_apply {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ c) :
    regressionLoss ψ_o x y = (1 / 2 : ℝ) * ‖outputLin ψ_o x - y‖ ^ 2 := by
  rfl

/-- Classification and next-token prediction output map
$\hat{\mathbf{y}} = \mathrm{Softmax}(\boldsymbol{\psi}_o \mathbf{x})$. -/
def classificationOutput {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) : EuclideanSpace ℝ (Fin c) :=
  softmaxVec (outputLin ψ_o x)

theorem classificationOutput_def {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) :
    classificationOutput ψ_o = fun x ↦ softmaxVec (outputLin ψ_o x) := by
  rfl

@[simp]
theorem classificationOutput_apply {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) :
    classificationOutput ψ_o x = softmaxVec (outputLin ψ_o x) := by
  rfl

/-- Cross-entropy loss $-\mathbf{y}^\top \log(\hat{\mathbf{y}}) = -\sum_{i=1}^c y_i \log \hat{y}_i$.
-/
def crossEntropyLoss {c : ℕ} (yHat y : EuclideanSpace ℝ (Fin c)) : ℝ :=
  -∑ i : Fin c, y.ofLp i * Real.log (yHat.ofLp i)

theorem crossEntropyLoss_def {c : ℕ} (yHat y : EuclideanSpace ℝ (Fin c)) :
    crossEntropyLoss yHat y = -∑ i : Fin c, y.ofLp i * Real.log (yHat.ofLp i) := by
  rfl

@[simp]
theorem crossEntropyLoss_apply {c : ℕ} (yHat y : EuclideanSpace ℝ (Fin c)) :
    crossEntropyLoss yHat y = -∑ i : Fin c, y.ofLp i * Real.log (yHat.ofLp i) := by
  rfl

/-- Classification terminal loss $G(\mathbf{x}, \mathbf{y}) =
\mathrm{CrossEntropy}(\mathrm{Softmax}(\boldsymbol{\psi}_o \mathbf{x}), \mathbf{y})$. -/
def classificationLoss {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ (Fin c)) : ℝ :=
  crossEntropyLoss (classificationOutput ψ_o x) y

theorem classificationLoss_def {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ (Fin c)) :
    classificationLoss ψ_o x y = crossEntropyLoss (softmaxVec (outputLin ψ_o x)) y := by
  rfl

@[simp]
theorem classificationLoss_apply {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ (Fin c)) :
    classificationLoss ψ_o x y = crossEntropyLoss (softmaxVec (outputLin ψ_o x)) y := by
  rfl

/-! ### 3. Transformer Blocks, Multihead Self-Attention, and OT-Transformer Dynamics -/

/-- The $j$-th token column $\mathbf{x}_j \in \mathbb{R}^d$ of a matrix
$\mathbf{X} \in \mathbb{R}^{d \times n}$. -/
def tokenCol {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d ↦ X r j

theorem tokenCol_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    tokenCol X j = WithLp.toLp 2 fun r : Fin d ↦ X r j := by
  rfl

@[simp, grind =]
theorem ofLp_tokenCol_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) (r : Fin d) :
    (tokenCol X j).ofLp r = X r j := by
  rfl

/-- Assembles $n$ token column vectors in `EuclideanSpace ℝ (Fin d)` into a $d \times n$ matrix. -/
def ofTokenCols {d n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r j ↦ (cols j).ofLp r

theorem ofTokenCols_def {d n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofTokenCols cols = Matrix.of fun r j ↦ (cols j).ofLp r := by
  rfl

@[simp, grind =]
theorem ofTokenCols_apply {d n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin d)
    (j : Fin n) : ofTokenCols cols r j = (cols j).ofLp r := by
  rfl

@[simp]
theorem tokenCol_ofTokenCols {d n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    tokenCol (ofTokenCols cols) j = cols j := by
  ext r
  rfl

@[simp]
theorem ofTokenCols_tokenCol {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ofTokenCols (tokenCol X) = X := by
  ext r j
  rfl

/-- Columnwise token input embedding $\mathbf{x}_{0,j} = g_l(\mathbf{z}_j)$ mapping an input token
matrix $\mathbf{Z} \in \mathbb{R}^{d_f \times n}$ to $\mathbf{X}_0 \in \mathbb{R}^{d \times n}$. -/
def embedTokens {d_f d n : ℕ} (g_l : EuclideanSpace ℝ (Fin d_f) → EuclideanSpace ℝ (Fin d))
    (Z : Matrix (Fin d_f) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  ofTokenCols fun j ↦ g_l (tokenCol Z j)

theorem embedTokens_def {d_f d n : ℕ} (g_l : EuclideanSpace ℝ (Fin d_f) → EuclideanSpace ℝ (Fin d))
    (Z : Matrix (Fin d_f) (Fin n) ℝ) :
    embedTokens g_l Z = ofTokenCols fun j ↦ g_l (tokenCol Z j) := by
  rfl

@[simp]
theorem tokenCol_embedTokens {d_f d n : ℕ}
    (g_l : EuclideanSpace ℝ (Fin d_f) → EuclideanSpace ℝ (Fin d))
    (Z : Matrix (Fin d_f) (Fin n) ℝ) (j : Fin n) :
    tokenCol (embedTokens g_l Z) j = g_l (tokenCol Z j) :=
  tokenCol_ofTokenCols _ j

/-- A single self-attention head consisting of query, key, and value matrices
$\mathbf{Q}, \mathbf{K}, \mathbf{V} \in \mathbb{R}^{k \times d}$ and output projection matrix
$\mathbf{W} \in \mathbb{R}^{d \times k}$. -/
@[ext]
structure AttentionHead (d k : ℕ) where
  /-- Query matrix $\mathbf{Q} \in \mathbb{R}^{k \times d}$. -/
  query : Matrix (Fin k) (Fin d) ℝ
  /-- Key matrix $\mathbf{K} \in \mathbb{R}^{k \times d}$. -/
  key : Matrix (Fin k) (Fin d) ℝ
  /-- Value matrix $\mathbf{V} \in \mathbb{R}^{k \times d}$. -/
  value : Matrix (Fin k) (Fin d) ℝ
  /-- Head output weight matrix $\mathbf{W} \in \mathbb{R}^{d \times k}$. -/
  proj : Matrix (Fin d) (Fin k) ℝ

/-- Query linear map $Q(\mathbf{x}) = \mathbf{Q} \mathbf{x}$ of an attention head. -/
def AttentionHead.queryVec {d k : ℕ} (head : AttentionHead d k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  outputLin head.query x

/-- Key linear map $K(\mathbf{x}) = \mathbf{K} \mathbf{x}$ of an attention head. -/
def AttentionHead.keyVec {d k : ℕ} (head : AttentionHead d k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  outputLin head.key x

/-- Value linear map $V(\mathbf{x}) = \mathbf{V} \mathbf{x}$ of an attention head. -/
def AttentionHead.valueVec {d k : ℕ} (head : AttentionHead d k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  outputLin head.value x

@[simp]
theorem AttentionHead.ofLp_queryVec {d k : ℕ} (head : AttentionHead d k)
    (x : EuclideanSpace ℝ (Fin d)) :
    (head.queryVec x).ofLp = head.query *ᵥ x.ofLp := by
  rfl

@[simp]
theorem AttentionHead.ofLp_keyVec {d k : ℕ} (head : AttentionHead d k)
    (x : EuclideanSpace ℝ (Fin d)) :
    (head.keyVec x).ofLp = head.key *ᵥ x.ofLp := by
  rfl

@[simp]
theorem AttentionHead.ofLp_valueVec {d k : ℕ} (head : AttentionHead d k)
    (x : EuclideanSpace ℝ (Fin d)) :
    (head.valueVec x).ofLp = head.value *ᵥ x.ofLp := by
  rfl

/-- Token-to-token attention weight
$\alpha_{j,j'} = \mathrm{softmax}_{j'}\!\bigl(\langle Q(\mathbf{x}_j), K(\mathbf{x}_{j'}) \rangle /
\sqrt{k}\bigr)$. -/
def attentionWeight {d k n : ℕ} (head : AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ)
    (j j' : Fin n) : ℝ :=
  (Finset.univ : Finset (Fin n)).softmax
    (fun l : Fin n ↦
      inner ℝ (head.queryVec (tokenCol X j)) (head.keyVec (tokenCol X l)) / Real.sqrt k) j'

theorem attentionWeight_def {d k n : ℕ} (head : AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ)
    (j j' : Fin n) :
    attentionWeight head X j j' =
      (Finset.univ : Finset (Fin n)).softmax
        (fun l : Fin n ↦
          inner ℝ (head.queryVec (tokenCol X j)) (head.keyVec (tokenCol X l)) /
            Real.sqrt k) j' := by
  rfl

/-- Token-wise multihead self-attention update
$\mathbf{u}_j' = \sum_{h=1}^H \mathbf{W}^h \sum_{j'=1}^n \alpha_{j,j'}^{(h)}
V^{(h)}(\mathbf{x}_{j'})$. -/
def thickstunMHSAUpdate {d k n H : ℕ} (heads : Fin H → AttentionHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ h : Fin H,
    outputLin (heads h).proj
      (∑ j' : Fin n, attentionWeight (heads h) X j j' • (heads h).valueVec (tokenCol X j'))

theorem thickstunMHSAUpdate_def {d k n H : ℕ} (heads : Fin H → AttentionHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    thickstunMHSAUpdate heads X j =
      ∑ h : Fin H,
        outputLin (heads h).proj
          (∑ j' : Fin n,
            attentionWeight (heads h) X j j' • (heads h).valueVec (tokenCol X j')) := by
  rfl

/-- Token-wise multihead self-attention layer with residual skip connection and layer-normalization
operator `layerNorm`: $\mathbf{u}_j = \mathrm{LayerNorm}(\mathbf{x}_j + \mathbf{u}_j')$. -/
def thickstunMHSACol {d k n H : ℕ}
    (layerNorm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (heads : Fin H → AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  layerNorm (tokenCol X j + thickstunMHSAUpdate heads X j)

theorem thickstunMHSACol_def {d k n H : ℕ}
    (layerNorm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (heads : Fin H → AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    thickstunMHSACol layerNorm heads X j =
      layerNorm (tokenCol X j + thickstunMHSAUpdate heads X j) := by
  rfl

/-- Matrix-form multihead self-attention column with `layerNorm`:
$\mathrm{LayerNorm}\bigl(\mathbf{x}_j + \sum_{h=1}^H \mathbf{W}^h \mathbf{V}^h \mathbf{X}\,
\mathrm{softmax}\bigl(((\mathbf{K}^h \mathbf{X})^\top \mathbf{Q}^h \mathbf{x}_j)/\sqrt{k}\bigr)
\bigr)$. -/
def matrixMHSAColWithLN {d k n H : ℕ}
    (layerNorm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (heads : Fin H → AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  layerNorm
    (tokenCol X j +
      ∑ h : Fin H,
        WithLp.toLp 2
          (((heads h).proj * (heads h).value * X) *ᵥ
            (Finset.univ : Finset (Fin n)).softmax
              (fun j' : Fin n ↦
                ((((heads h).key * X)ᵀ *ᵥ ((heads h).query *ᵥ (tokenCol X j).ofLp)) j') /
                  Real.sqrt k)))

theorem matrixMHSAColWithLN_def {d k n H : ℕ}
    (layerNorm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (heads : Fin H → AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    matrixMHSAColWithLN layerNorm heads X j =
      layerNorm
        (tokenCol X j +
          ∑ h : Fin H,
            WithLp.toLp 2
              (((heads h).proj * (heads h).value * X) *ᵥ
                (Finset.univ : Finset (Fin n)).softmax
                  (fun j' : Fin n ↦
                    ((((heads h).key * X)ᵀ *ᵥ ((heads h).query *ᵥ (tokenCol X j).ofLp)) j') /
                      Real.sqrt k))) := by
  rfl

/-- Matrix-form multihead self-attention column omitting layer normalization (`layerNorm = id`). -/
def selfAttentionCol {d k n H : ℕ} (heads : Fin H → AttentionHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  matrixMHSAColWithLN id heads X j

theorem selfAttentionCol_def {d k n H : ℕ} (heads : Fin H → AttentionHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    selfAttentionCol heads X j = matrixMHSAColWithLN id heads X j := by
  rfl

/-- A Transformer block combining $H$-head self-attention with a token-wise feed-forward network
$g_f : \mathbb{R}^d \to \mathbb{R}^d$ and residual skip connections. -/
@[ext]
structure TransformerBlock (d k H : ℕ) where
  /-- Attention heads $\mathbf{Q}^h, \mathbf{K}^h, \mathbf{V}^h, \mathbf{W}^h$ ($h = 1,\dots,H$). -/
  heads : Fin H → AttentionHead d k
  /-- Token-wise feed-forward network $g_f : \mathbb{R}^d \to \mathbb{R}^d$. -/
  feedForward : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

/-- Evaluation of a single Transformer block on $\mathbf{X} \in \mathbb{R}^{d \times n}$:
$\mathbf{u}_j = \mathrm{SelfAttn}(\mathbf{X})_j$ followed by $\mathbf{x}_j' = \mathbf{u}_j +
g_f(\mathbf{u}_j)$. -/
def TransformerBlock.eval {d k H n : ℕ} (blk : TransformerBlock d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  ofTokenCols fun j ↦
    let u := selfAttentionCol blk.heads X j
    u + blk.feedForward u

theorem TransformerBlock.eval_def {d k H n : ℕ} (blk : TransformerBlock d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    blk.eval X =
      ofTokenCols fun j ↦
        let u := selfAttentionCol blk.heads X j
        u + blk.feedForward u := by
  rfl

@[simp]
theorem TransformerBlock.tokenCol_eval {d k H n : ℕ} (blk : TransformerBlock d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    tokenCol (blk.eval X) j =
      selfAttentionCol blk.heads X j + blk.feedForward (selfAttentionCol blk.heads X j) :=
  tokenCol_ofTokenCols _ j

/-- Sequential forward propagation $f_D \circ \dots \circ f_1$ through a list of Transformer blocks
(Standard Transformer forward pass). -/
def standardTransformerForward {d k H n : ℕ} (blocks : List (TransformerBlock d k H))
    (X₀ : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  blocks.foldl (fun X blk ↦ blk.eval X) X₀

theorem standardTransformerForward_def {d k H n : ℕ} (blocks : List (TransformerBlock d k H))
    (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    standardTransformerForward blocks X₀ = blocks.foldl (fun X blk ↦ blk.eval X) X₀ := by
  rfl

@[simp]
theorem standardTransformerForward_nil {d k H n : ℕ} (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    standardTransformerForward ([] : List (TransformerBlock d k H)) X₀ = X₀ := by
  rfl

@[simp]
theorem standardTransformerForward_cons {d k H n : ℕ} (blk : TransformerBlock d k H)
    (blocks : List (TransformerBlock d k H)) (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    standardTransformerForward (blk :: blocks) X₀ =
      standardTransformerForward blocks (blk.eval X₀) := by
  rfl

/-- Forward-Euler discretized trajectory $\mathbf{X}_{m+1} = \mathbf{X}_m + \Delta t \cdot
f(\mathbf{X}_m, t_m)$ on $[0, T]$ with step size $\Delta t = T / M$ and $t_m = m \Delta t$. -/
def otEulerTrajectory {d n : ℕ} (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) : ℕ → Matrix (Fin d) (Fin n) ℝ
  | 0 => X₀
  | m + 1 =>
    let dt := T / (M : ℝ)
    let Xm := otEulerTrajectory f T M X₀ m
    Xm + dt • f Xm ((m : ℝ) * dt)

@[simp]
theorem otEulerTrajectory_zero {d n : ℕ}
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otEulerTrajectory f T M X₀ 0 = X₀ := by
  rfl

@[simp]
theorem otEulerTrajectory_succ {d n : ℕ}
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ) (T : ℝ) (M m : ℕ)
    (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otEulerTrajectory f T M X₀ (m + 1) =
      otEulerTrajectory f T M X₀ m +
        (T / (M : ℝ)) • f (otEulerTrajectory f T M X₀ m) ((m : ℝ) * (T / (M : ℝ))) := by
  rfl

/-- Accumulated discrete transport energy $\Delta t \sum_{m=0}^{k-1} \|f(\mathbf{X}_m, t_m)\|_F^2$
along the forward-Euler trajectory (`reg` in Algorithm 1; scaled by $\lambda / 2$ in the training
objective). -/
def otDiscreteRegAux {d n : ℕ} (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let dt := T / (M : ℝ)
    otDiscreteRegAux f T M X₀ k +
      dt * frobeniusNorm (f (otEulerTrajectory f T M X₀ k) ((k : ℝ) * dt)) ^ 2

@[simp]
theorem otDiscreteRegAux_zero {d n : ℕ}
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otDiscreteRegAux f T M X₀ 0 = 0 := by
  rfl

@[simp]
theorem otDiscreteRegAux_succ {d n : ℕ}
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ) (T : ℝ) (M k : ℕ)
    (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otDiscreteRegAux f T M X₀ (k + 1) =
      otDiscreteRegAux f T M X₀ k +
        (T / (M : ℝ)) *
          frobeniusNorm (f (otEulerTrajectory f T M X₀ k) ((k : ℝ) * (T / (M : ℝ)))) ^ 2 := by
  rfl

/-- Total $M$-step discrete transport energy $\Delta t \sum_{m=0}^{M-1}
\|f(\mathbf{X}_m, t_m)\|_F^2$. -/
def otDiscreteReg {d n : ℕ} (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  (T / (M : ℝ)) *
    ∑ m ∈ Finset.range M,
      frobeniusNorm (f (otEulerTrajectory f T M X₀ m) ((m : ℝ) * (T / (M : ℝ)))) ^ 2

theorem otDiscreteReg_def {d n : ℕ} (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otDiscreteReg f T M X₀ =
      (T / (M : ℝ)) *
        ∑ m ∈ Finset.range M,
          frobeniusNorm (f (otEulerTrajectory f T M X₀ m) ((m : ℝ) * (T / (M : ℝ)))) ^ 2 := by
  rfl

/-- Per-sample discretized OT-Transformer training objective
$G(\mathbf{X}_M, \mathbf{y}) + \frac{\lambda \Delta t}{2}\sum_{m=0}^{M-1}
\|f(\mathbf{X}_m, t_m)\|_F^2$. -/
def otDiscreteSampleObjective {d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ)
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (lam T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) (y : Y) : ℝ :=
  G (otEulerTrajectory f T M X₀ M) y + (lam / 2) * otDiscreteReg f T M X₀

theorem otDiscreteSampleObjective_def {d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ)
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (lam T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) (y : Y) :
    otDiscreteSampleObjective G f lam T M X₀ y =
      G (otEulerTrajectory f T M X₀ M) y + (lam / 2) * otDiscreteReg f T M X₀ := by
  rfl

/-- Continuous-time ODE trajectory predicate $\dot{X}(t) = f(X(t), t)$ on $[t_0, T]$ with initial
value $X(t_0) = X_0$. -/
def IsHiddenTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (t₀ T : ℝ) (X₀ : E) (X : ℝ → E) : Prop :=
  X t₀ = X₀ ∧ ContinuousOn X (Set.Icc t₀ T) ∧
    ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt X (f (X t) t) (Set.Icc t₀ T) t

theorem isHiddenTrajectory_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (t₀ T : ℝ) (X₀ : E) (X : ℝ → E) :
    IsHiddenTrajectory f t₀ T X₀ X =
      (X t₀ = X₀ ∧ ContinuousOn X (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt X (f (X t) t) (Set.Icc t₀ T) t) := by
  rfl

@[simp, grind =]
theorem isHiddenTrajectory_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {t₀ T : ℝ} {X₀ : E} {X : ℝ → E} :
    IsHiddenTrajectory f t₀ T X₀ X ↔
      X t₀ = X₀ ∧ ContinuousOn X (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt X (f (X t) t) (Set.Icc t₀ T) t := by
  rfl

/-- Open-loop curve predicate $\dot{X}(t) = u(t)$ on $[t_0, T]$ with continuous control velocity
$u$ and initial condition $X(t_0) = X_0$. -/
def IsControlledCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t₀ T : ℝ) (X₀ : E) (X u : ℝ → E) : Prop :=
  X t₀ = X₀ ∧ ContinuousOn u (Set.Icc t₀ T) ∧
    ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt X (u t) (Set.Icc t₀ T) t

theorem isControlledCurve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t₀ T : ℝ) (X₀ : E) (X u : ℝ → E) :
    IsControlledCurve t₀ T X₀ X u =
      (X t₀ = X₀ ∧ ContinuousOn u (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt X (u t) (Set.Icc t₀ T) t) := by
  rfl

@[simp, grind =]
theorem isControlledCurve_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ T : ℝ} {X₀ : E} {X u : ℝ → E} :
    IsControlledCurve t₀ T X₀ X u ↔
      X t₀ = X₀ ∧ ContinuousOn u (Set.Icc t₀ T) ∧
        ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt X (u t) (Set.Icc t₀ T) t := by
  rfl

/-- Continuous-time per-sample optimal-control cost functional
$G(X(T), y) + \frac{\lambda}{2}\int_{t_0}^T \|u(s)\|^2\,ds$. -/
def controlSampleObjective {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) (lam t₀ T : ℝ) (y : Y) (X u : ℝ → E) : ℝ :=
  G (X T) y + (lam / 2) * ∫ s in t₀..T, ‖u s‖ ^ 2

theorem controlSampleObjective_def {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) (lam t₀ T : ℝ) (y : Y) (X u : ℝ → E) :
    controlSampleObjective G lam t₀ T y X u = G (X T) y + (lam / 2) * ∫ s in t₀..T, ‖u s‖ ^ 2 := by
  rfl

@[simp]
theorem controlSampleObjective_apply {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) (lam t₀ T : ℝ) (y : Y) (X u : ℝ → E) :
    controlSampleObjective G lam t₀ T y X u = G (X T) y + (lam / 2) * ∫ s in t₀..T, ‖u s‖ ^ 2 := by
  rfl

/-- Soft-constrained optimal-transport penalty objective
$\mu G(X(T), y) + \frac{1}{2}\int_0^T \|u(s)\|^2\,ds$ with terminal Lagrange multiplier $\mu$. -/
def softConstrainedSampleObjective {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) (μ T : ℝ) (y : Y) (X u : ℝ → E) : ℝ :=
  μ * G (X T) y + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2

theorem softConstrainedSampleObjective_def {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) (μ T : ℝ) (y : Y) (X u : ℝ → E) :
    softConstrainedSampleObjective G μ T y X u =
      μ * G (X T) y + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2 := by
  rfl

/-- Pointwise Hamiltonian integrand $-\langle P, v \rangle - \frac{\lambda}{2}\|v\|^2$ optimized
over velocities $v$ in the Pontryagin / HJB Hamiltonian. -/
def controlHamiltonianVal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (P v : E) : ℝ :=
  -inner ℝ P v - (lam / 2) * ‖v‖ ^ 2

theorem controlHamiltonianVal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (P v : E) :
    controlHamiltonianVal lam P v = -inner ℝ P v - (lam / 2) * ‖v‖ ^ 2 := by
  rfl

@[simp]
theorem controlHamiltonianVal_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (P v : E) :
    controlHamiltonianVal lam P v = -inner ℝ P v - (lam / 2) * ‖v‖ ^ 2 := by
  rfl

/-- Control Hamiltonian
$H_\lambda(P) = \sup_v \{ -\langle P, v \rangle - \frac{\lambda}{2}\|v\|^2 \}$
(well-defined as a finite supremum when $\lambda > 0$, or when $\lambda = 0$ and $P = 0$). -/
def controlHamiltonian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (P : E) : ℝ :=
  sSup (Set.range (controlHamiltonianVal lam P))

theorem controlHamiltonian_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (P : E) :
    controlHamiltonian lam P = sSup (Set.range (controlHamiltonianVal lam P)) := by
  rfl

end Papers.arxiv_2505_13499

end
