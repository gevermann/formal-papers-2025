module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parham Oveissi, Ankit Goel, "Model-free
   Dynamic Mode Adaptive Control using Matrix RLS", arXiv:2505.11844 (v1),
   https://arxiv.org/abs/2505.11844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix Recursive Least Squares, DMAC Identification, and DMDc Equivalence

This module formalizes the matrix recursive least squares (Matrix RLS) theory from Appendix IV-B,
the Dynamic Mode Adaptive Control (DMAC) online identification law from Section II-A, and the
equivalence with regularized Dynamic Mode Decomposition with control (DMDc) from Section II-B of
Parham Oveissi and Ankit Goel, *"Model-free Dynamic Mode Adaptive Control using Matrix RLS"*,
`arXiv:2505.11844v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `vecNormSq`, `frobInner`, `frobNormSq`: squared Euclidean vector norm, Frobenius matrix inner
  product $\langle A, B \rangle_{\mathrm{F}} = \mathrm{tr}(A^\mathrm{T} B)$, and squared Frobenius
  norm $\|M\|_{\mathrm{F}}^2 = \mathrm{tr}(M M^\mathrm{T})$.
* `traceQuadRight`, `traceQuadLeft`, `traceBilinear` and their Fréchet derivatives
  `hasFDerivAt_traceQuadRight`, `hasFDerivAt_traceQuadLeft`, `hasFDerivAt_traceBilinear`:
  exact Fréchet derivatives and Frobenius gradients of matrix trace functionals, together with
  $2 \times 2$ counterexamples `exists_counterexample_traceQuadLeft_grad` and
  `exists_counterexample_traceBilinear_grad` documenting the transpose and factor-order sensitivity.
* `rlsCost`, `rlsInfoMatrix`, `rlsCrossMatrix`, `rlsCovMatrix`, `rlsBatchMinimizer`:
  exponentially weighted matrix RLS cost function $J(k, \Theta)$, information matrix
  $\mathcal{X}_k$, cross-correlation matrix $\mathcal{Y}_k$, covariance matrix
  $\mathcal{P}_k = \mathcal{X}_k^{-1}$, and batch minimizer
  $\Theta_k = \mathcal{Y}_k^\mathrm{T} \mathcal{X}_k^{-1}$.
* `rlsCost_eq_trace_expansion`, `rlsInfoMatrix_posDef`, `rlsCost_sub_rlsCost_rlsBatchMinimizer`,
  `isMinOn_rlsCost_iff`, `hasFDerivAt_rlsCost`, `rlsCostGrad_eq_zero_iff`:
  quadratic trace expansion, positive definiteness and invertibility of $\mathcal{X}_k$,
  completing-the-square identity, strict global optimality of $\Theta_k$, and critical-point
  characterization via the Fréchet gradient.
* `rlsInfoMatrix_succ`, `rlsCrossMatrix_succ`, `rlsCovMatrix_succ`, `rlsBatchMinimizer_succ`:
  Sherman–Morrison–Woodbury covariance update and recursive RLS minimizer update.
* `sampleSignal`, `zeroOrderHold`, `zeroOrderHold_eq_of_mem_Ico`, `dmacRegressor`,
  `dmacParamMatrix`, `dmacCost`, `dmacMinimizer`, `dmacCovMatrix`, `dmacMinimizer_succ`,
  `dmacCovMatrix_succ`: sampled-data zero-order hold, block regressor/parameter representation,
  and recursive DMAC identification update, together with `dmacLiteralTypoCost` and counterexample
  `dmacMinimizer_ne_literalTypoMinimizer`.
* `stateSnapshotMatrix`, `nextStateSnapshotMatrix`, `inputSnapshotMatrix`, `dmdSnapshotRegressor`,
  `dmdCost`, `frobNormSq_nextStateSnapshot_sub`, `dmacCost_one_eq_dmdCost`,
  `isMinOn_dmdCost_iff`: snapshot matrices, Frobenius-to-column norm decomposition, and exact
  equivalence between the DMAC identification objective at $\lambda = 1$ and the regularized DMDc
  objective $J_{\mathrm{dmd}, k}$.

## Source correspondence

* Appendix IV-B (`RLS_appndx.tex`, `\label{appndx:matrix_RLS}`):
  * Equation `\eqref{eq:cost_def}` (`RLS_appndx.tex` lines 5–12) $\leftrightarrow$ `rlsCost`.
  * Equations (21)–(36) (`RLS_appndx.tex` lines 21–36) $\leftrightarrow$
    `rlsInfoMatrix`, `rlsCrossMatrix`, `rlsCost_eq_trace_expansion`.
  * Proposition IV.1 (`\label{prop:theta_k_def}`, `RLS_appndx.tex` lines 40–75) $\leftrightarrow$
    `rlsBatchMinimizer`, `rlsCost_sub_rlsCost_rlsBatchMinimizer`, `rlsCost_rlsBatchMinimizer_le`,
    `rlsCost_eq_min_iff`, `isMinOn_rlsCost_iff`, `hasFDerivAt_rlsCost`, `rlsCostGrad_eq_zero_iff`.
  * Proposition IV.2 (`\label{prop:theta_k_recursive}`, `RLS_appndx.tex` lines 79–183)
    $\leftrightarrow$ `rlsInfoMatrix_succ`, `rlsCrossMatrix_succ`, `rlsCovMatrix_zero`,
    `rlsCovMatrix_succ`, `rlsBatchMinimizer_succ`, `rlsBatchMinimizer_succ_vecMulVec`.
  * Proposition IV.3 (`\label{fact:trace_derivatives}`, `RLS_appndx.tex` lines 187–202)
    $\leftrightarrow$ `hasFDerivAt_traceQuadRight`, `hasFDerivAt_traceQuadLeft`,
    `hasFDerivAt_traceBilinear`, `traceQuadRightGrad_of_isSymm`, `traceBilinearGrad_of_isSymm`,
    `traceBilinearGrad_one`.
* Section II-A (`main_2025_02_22.tex` lines 204–300, `\label{sec:DMAC}`, `\label{sec:DynApprox}`):
  * Sampled output and zero-order hold (`main_2025_02_22.tex` lines 208–210) $\leftrightarrow$
    `sampleSignal`, `zeroOrderHold`, `zeroOrderHold_eq_of_mem_Ico`.
  * Equations `\eqref{eq:linear_approximation}` and `\eqref{eq:linear_approximation_AxForm_1}`
    (`main_2025_02_22.tex` lines 220–234) $\leftrightarrow$ `dmacRegressor`, `dmacParamMatrix`,
    `dmacParamMatrix_mulVec`, `extractA`, `extractB`, `dmacParamMatrix_extractA_extractB`.
  * Equation `\eqref{eq:J_k_def}`, Definition II.1, and Proposition II.1
    (`main_2025_02_22.tex` lines 238–294) $\leftrightarrow$ `dmacCost`, `dmacMinimizer`,
    `dmacCovMatrix`, `dmacMinimizer_zero`, `dmacCovMatrix_zero`, `isMinOn_dmacCost_iff`,
    `dmacMinimizer_succ`, `dmacCovMatrix_succ`.
* Section II-B (`main_2025_02_22.tex` lines 304–377):
  * Equations `\eqref{eq:linear_approximation_DMD}` and `\eqref{eq:linear_approximation_AxForm}`
    (`main_2025_02_22.tex` lines 322–357) $\leftrightarrow$ `stateSnapshotMatrix`,
    `nextStateSnapshotMatrix`, `inputSnapshotMatrix`, `dmdSnapshotRegressor`,
    `dmacParamMatrix_mul_dmdSnapshotRegressor`.
  * Equation `\eqref{eq:J_def_DMD}` and DMD–DMAC equivalence (`main_2025_02_22.tex` lines 360–376)
    $\leftrightarrow$ `dmdCost`, `frobNormSq_nextStateSnapshot_sub`, `dmacCost_one_eq_dmdCost`,
    `isMinOn_dmdCost_iff`.

## Formalization notes

1. In Proposition IV.3 (`RLS_appndx.tex` lines 190–198), the first identity writes
   $\frac{\partial}{\partial X} \mathrm{tr}(B X X^\mathrm{T}) = X (B + B^\mathrm{T})$ and the
   second writes $\frac{\partial}{\partial X} \mathrm{tr}(A X B) = A^\mathrm{T} B$. In reality,
   $X(B + B^\mathrm{T})$ is the Frobenius gradient of $\mathrm{tr}(B X^\mathrm{T} X)$ (which is how
   Proposition IV.1 actually applies it to $\mathrm{tr}(\mathcal{X}_k \Theta^\mathrm{T} \Theta)$ on
   line 59), whereas the gradient of $\mathrm{tr}(B X X^\mathrm{T})$ is $(B + B^\mathrm{T}) X$; and
   the gradient of $\mathrm{tr}(A X B)$ is $A^\mathrm{T} B^\mathrm{T}$ (which agrees with
   $A^\mathrm{T} B$ when $B = B^\mathrm{T}$, as in line 63 where $B = I$). Both discrepancies on
   non-commuting / asymmetric $2 \times 2$ matrices are proved in
   `exists_counterexample_traceQuadLeft_grad` and `exists_counterexample_traceBilinear_grad`.
2. In Equation `\eqref{eq:J_k_def}` (`main_2025_02_22.tex` line 240), the summand is printed with a
   fixed index $k$ as $\|\xi_k - \Theta \phi_{k-1}\|_2^2$ rather than the running index $i$
   ($\|\xi_i - \Theta \phi_{i-1}\|_2^2$, cf. Appendix IV-B equation `\eqref{eq:cost_def}`). We
   prove in `dmacMinimizer_ne_literalTypoMinimizer` that under the literal constant-$k$ summand,
   the unique global minimizer at $k = 2$ does not satisfy the recursive update of Proposition II.1.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2505_11844

variable {m n p nx ny nxi nu : Type*}

/-! ### Euclidean vector squared norm and Frobenius matrix inner product -/

section NormsAndInner

/-- The squared Euclidean norm $\|v\|_2^2 = v^\mathrm{T} v$ of a vector $v \in \mathbb{R}^n$. -/
def vecNormSq [Fintype n] (v : n → ℝ) : ℝ := v ⬝ᵥ v

theorem vecNormSq_def [Fintype n] (v : n → ℝ) : vecNormSq v = v ⬝ᵥ v := rfl

@[simp]
theorem vecNormSq_zero [Fintype n] : vecNormSq (0 : n → ℝ) = 0 := by
  simp [vecNormSq]

/-- The squared Euclidean norm equals the sum of squared components $\sum_i v_i^2$. -/
theorem vecNormSq_eq_sum [Fintype n] (v : n → ℝ) : vecNormSq v = ∑ i, (v i) ^ 2 := by
  simp [vecNormSq, dotProduct, sq]

/-- The squared Euclidean norm of any vector is nonnegative. -/
theorem vecNormSq_nonneg [Fintype n] (v : n → ℝ) : 0 ≤ vecNormSq v := by
  rw [vecNormSq_eq_sum]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- The squared Euclidean norm vanishes if and only if the vector is zero. -/
@[simp]
theorem vecNormSq_eq_zero_iff [Fintype n] (v : n → ℝ) : vecNormSq v = 0 ↔ v = 0 :=
  dotProduct_self_eq_zero

/-- Quadratic expansion $\|u - v\|_2^2 = \|u\|_2^2 + \|v\|_2^2 - 2 u^\mathrm{T} v$. -/
theorem vecNormSq_sub [Fintype n] (u v : n → ℝ) :
    vecNormSq (u - v) = vecNormSq u + vecNormSq v - 2 * (u ⬝ᵥ v) := by
  simp only [vecNormSq, sub_dotProduct, dotProduct_sub, dotProduct_comm v u]
  ring

/-- The Frobenius inner product $\langle A, B \rangle_{\mathrm{F}} = \mathrm{tr}(A^\mathrm{T} B)$
on real $m \times n$ matrices. -/
def frobInner [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ := (Aᵀ * B).trace

theorem frobInner_def [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = (Aᵀ * B).trace := rfl

/-- The Frobenius inner product is symmetric:
$\langle A, B \rangle_{\mathrm{F}} = \langle B, A \rangle_{\mathrm{F}}$. -/
theorem frobInner_comm [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by
  rw [frobInner, frobInner, ← trace_transpose (Aᵀ * B), transpose_mul, transpose_transpose,
    trace_mul_comm]

/-- Entrywise expansion of the Frobenius inner product
$\langle A, B \rangle_{\mathrm{F}} = \sum_i \sum_j A_{i j} B_{i j}$. -/
theorem frobInner_eq_sum [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobInner, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

@[simp] theorem frobInner_add_left [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by simp [frobInner, Matrix.add_mul]

@[simp] theorem frobInner_add_right [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by simp [frobInner, Matrix.mul_add]

@[simp] theorem frobInner_sub_left [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by simp [frobInner, Matrix.sub_mul]

@[simp] theorem frobInner_sub_right [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by simp [frobInner, Matrix.mul_sub]

@[simp] theorem frobInner_smul_left [Fintype m] [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by simp [frobInner]

@[simp] theorem frobInner_smul_right [Fintype m] [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by simp [frobInner]

@[simp] theorem frobInner_zero_left [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobInner 0 B = 0 := by simp [frobInner]

@[simp] theorem frobInner_zero_right [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A 0 = 0 := by simp [frobInner]

/-- Nondegeneracy of the Frobenius inner product: two matrices represent the same linear functional
$H \mapsto \langle G, H \rangle_{\mathrm{F}}$ if and only if they are equal. -/
theorem frobInner_eq_iff [Fintype m] [Fintype n] {G₁ G₂ : Matrix m n ℝ} :
    (∀ H, frobInner G₁ H = frobInner G₂ H) ↔ G₁ = G₂ := by
  simp only [frobInner]
  rw [← transpose_inj, ext_iff_trace_mul_right]

/-- The linear functional $H \mapsto \langle G, H \rangle_{\mathrm{F}}$ on $m \times n$ matrices. -/
def frobInnerLM [Fintype m] [Fintype n] (G : Matrix m n ℝ) : Matrix m n ℝ →ₗ[ℝ] ℝ where
  toFun := frobInner G
  map_add' := frobInner_add_right G
  map_smul' c H := by simp

@[simp]
theorem frobInnerLM_apply [Fintype m] [Fintype n] (G H : Matrix m n ℝ) :
    frobInnerLM G H = frobInner G H := rfl

/-- The continuous linear functional $H \mapsto \langle G, H \rangle_{\mathrm{F}}$ on
$m \times n$ matrices. -/
def frobInnerCLM [Fintype m] [Fintype n] (G : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  (frobInnerLM G).toContinuousLinearMap

@[simp]
theorem frobInnerCLM_apply [Fintype m] [Fintype n] (G H : Matrix m n ℝ) :
    frobInnerCLM G H = frobInner G H := rfl

/-- The squared Frobenius norm $\mathrm{tr}(M M^\mathrm{T})$ of a matrix $M$. -/
def frobNormSq [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ := (M * Mᵀ).trace

theorem frobNormSq_def [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = (M * Mᵀ).trace := rfl

/-- The squared Frobenius norm satisfies
$\mathrm{tr}(M M^\mathrm{T}) = \mathrm{tr}(M^\mathrm{T} M)$. -/
theorem frobNormSq_eq_trace_transpose_mul [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = (Mᵀ * M).trace :=
  trace_mul_comm M Mᵀ

/-- The squared Frobenius norm equals $\langle M, M \rangle_{\mathrm{F}}$. -/
theorem frobNormSq_eq_frobInner [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = frobInner M M :=
  frobNormSq_eq_trace_transpose_mul M

/-- The squared Frobenius norm equals the sum of squared matrix entries
$\sum_i \sum_j M_{i j}^2$. -/
theorem frobNormSq_eq_sum [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [frobNormSq_eq_frobInner, frobInner_eq_sum]
  simp [sq]

/-- The squared Frobenius norm is always nonnegative. -/
theorem frobNormSq_nonneg [Fintype m] [Fintype n] (M : Matrix m n ℝ) : 0 ≤ frobNormSq M := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j)

/-- The squared Frobenius norm vanishes if and only if the matrix is zero. -/
@[simp]
theorem frobNormSq_eq_zero_iff [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = 0 ↔ M = 0 := by
  simpa [frobNormSq] using trace_mul_conjTranspose_self_eq_zero_iff (A := M)

end NormsAndInner

/-! ### Trace Functional Fréchet Derivatives and Frobenius Gradients -/

section TraceDerivatives

/-- Given a real bilinear form $b$ on a finite-dimensional real normed space $E$, constructs the
associated continuous bilinear map $E \to_L E \to_L \mathbb{R}$. -/
private def toContinuousBilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

@[simp]
private theorem toContinuousBilinear_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : E) :
    toContinuousBilinear b x y = b x y := rfl

/-- General Fréchet derivative rule for a quadratic form $x \mapsto b(x, x)$ induced by a bilinear
form $b$ on a finite-dimensional real normed space. -/
private theorem hasFDerivAt_quadratic_of_bilinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (L : E →L[ℝ] ℝ) (x : E) (hL : ∀ h, L h = b x h + b h x) :
    HasFDerivAt (fun y => b y y) L x := by
  have hB : HasFDerivAt (fun y => b y y)
      ((toContinuousBilinear b).precompR E x (.id ℝ E) +
        (toContinuousBilinear b).precompL E (.id ℝ E) x) x :=
    (toContinuousBilinear b).hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  have hL' :
      (toContinuousBilinear b).precompR E x (.id ℝ E) +
        (toContinuousBilinear b).precompL E (.id ℝ E) x = L := by
    ext h
    exact (hL h).symm
  rwa [hL'] at hB

/-- The right quadratic trace functional $X \mapsto \mathrm{tr}(B X^\mathrm{T} X)$. -/
def traceQuadRight [Fintype m] [Fintype n] (B : Matrix n n ℝ) (X : Matrix m n ℝ) : ℝ :=
  (B * (Xᵀ * X)).trace

@[simp]
theorem traceQuadRight_def [Fintype m] [Fintype n] (B : Matrix n n ℝ) (X : Matrix m n ℝ) :
    traceQuadRight B X = (B * (Xᵀ * X)).trace := rfl

/-- Cyclic trace identity $\mathrm{tr}(B X^\mathrm{T} X) = \mathrm{tr}(X B X^\mathrm{T})$. -/
theorem traceQuadRight_eq_trace_mul_transpose [Fintype m] [Fintype n]
    (B : Matrix n n ℝ) (X : Matrix m n ℝ) :
    traceQuadRight B X = (X * B * Xᵀ).trace := by
  rw [traceQuadRight, ← Matrix.mul_assoc, trace_mul_cycle]

/-- The Frobenius gradient $X (B + B^\mathrm{T})$ of $X \mapsto \mathrm{tr}(B X^\mathrm{T} X)$. -/
def traceQuadRightGrad [Fintype n] (B : Matrix n n ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  X * (B + Bᵀ)

@[simp]
theorem traceQuadRightGrad_def [Fintype n] (B : Matrix n n ℝ) (X : Matrix m n ℝ) :
    traceQuadRightGrad B X = X * (B + Bᵀ) := rfl

/-- Bilinear polarization $(X, Y) \mapsto \mathrm{tr}(B X^\mathrm{T} Y)$ of `traceQuadRight`. -/
private def traceQuadRightBilin [Fintype m] [Fintype n] (B : Matrix n n ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => (B * (Xᵀ * Y)).trace
      map_add' := fun Y₁ Y₂ => by simp [Matrix.mul_add]
      map_smul' := fun c Y => by simp [Matrix.mul_smul] }
  map_add' X₁ X₂ := by ext Y; simp [Matrix.add_mul, Matrix.mul_add]
  map_smul' c X := by ext Y; simp [Matrix.smul_mul, Matrix.mul_smul]

/-- The Fréchet derivative of $X \mapsto \mathrm{tr}(B X^\mathrm{T} X)$ at $X$ is represented with
respect to the Frobenius inner product by $X (B + B^\mathrm{T})$. -/
theorem hasFDerivAt_traceQuadRight [Fintype m] [Fintype n]
    (B : Matrix n n ℝ) (X : Matrix m n ℝ) :
    HasFDerivAt (traceQuadRight B) (frobInnerCLM (traceQuadRightGrad B X)) X := by
  refine hasFDerivAt_quadratic_of_bilinear (traceQuadRightBilin B)
    (frobInnerCLM (traceQuadRightGrad B X)) X fun H => ?_
  change ((X * (B + Bᵀ))ᵀ * H).trace = (B * (Xᵀ * H)).trace + (B * (Hᵀ * X)).trace
  have h1 : (B * (Xᵀ * H)).trace = ((X * Bᵀ)ᵀ * H).trace := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have h2 : (B * (Hᵀ * X)).trace = ((X * B)ᵀ * H).trace := by
    rw [← trace_transpose (B * (Hᵀ * X)), transpose_mul, transpose_mul, transpose_transpose,
      trace_mul_comm, transpose_mul, Matrix.mul_assoc]
  rw [h1, h2, Matrix.mul_add, transpose_add, Matrix.add_mul, trace_add, add_comm]

/-- Evaluation of the Fréchet derivative of `traceQuadRight B` at direction $H$. -/
theorem fderiv_traceQuadRight_apply [Fintype m] [Fintype n]
    (B : Matrix n n ℝ) (X H : Matrix m n ℝ) :
    fderiv ℝ (traceQuadRight B) X H = frobInner (traceQuadRightGrad B X) H := by
  rw [(hasFDerivAt_traceQuadRight B X).fderiv, frobInnerCLM_apply]

/-- When $B$ is symmetric, the Frobenius gradient of $X \mapsto \mathrm{tr}(B X^\mathrm{T} X)$
simplifies to $2 X B$. -/
theorem traceQuadRightGrad_of_isSymm [Fintype n] {B : Matrix n n ℝ} (hB : B.IsSymm)
    (X : Matrix m n ℝ) :
    traceQuadRightGrad B X = (2 : ℝ) • (X * B) := by
  rw [traceQuadRightGrad, hB.eq, ← two_smul ℝ B, Matrix.mul_smul]

/-- The left quadratic trace functional $X \mapsto \mathrm{tr}(B X X^\mathrm{T})$. -/
def traceQuadLeft [Fintype m] [Fintype n] (B : Matrix m m ℝ) (X : Matrix m n ℝ) : ℝ :=
  (B * (X * Xᵀ)).trace

@[simp]
theorem traceQuadLeft_def [Fintype m] [Fintype n] (B : Matrix m m ℝ) (X : Matrix m n ℝ) :
    traceQuadLeft B X = (B * (X * Xᵀ)).trace := rfl

/-- The Frobenius gradient $(B + B^\mathrm{T}) X$ of $X \mapsto \mathrm{tr}(B X X^\mathrm{T})$. -/
def traceQuadLeftGrad [Fintype m] (B : Matrix m m ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  (B + Bᵀ) * X

@[simp]
theorem traceQuadLeftGrad_def [Fintype m] (B : Matrix m m ℝ) (X : Matrix m n ℝ) :
    traceQuadLeftGrad B X = (B + Bᵀ) * X := rfl

/-- Bilinear polarization $(X, Y) \mapsto \mathrm{tr}(B X Y^\mathrm{T})$ of `traceQuadLeft`. -/
private def traceQuadLeftBilin [Fintype m] [Fintype n] (B : Matrix m m ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => (B * (X * Yᵀ)).trace
      map_add' := fun Y₁ Y₂ => by simp [Matrix.mul_add]
      map_smul' := fun c Y => by simp [Matrix.mul_smul] }
  map_add' X₁ X₂ := by ext Y; simp [Matrix.add_mul, Matrix.mul_add]
  map_smul' c X := by ext Y; simp [Matrix.smul_mul, Matrix.mul_smul]

/-- The Fréchet derivative of $X \mapsto \mathrm{tr}(B X X^\mathrm{T})$ at $X$ is represented with
respect to the Frobenius inner product by $(B + B^\mathrm{T}) X$. -/
theorem hasFDerivAt_traceQuadLeft [Fintype m] [Fintype n]
    (B : Matrix m m ℝ) (X : Matrix m n ℝ) :
    HasFDerivAt (traceQuadLeft B) (frobInnerCLM (traceQuadLeftGrad B X)) X := by
  refine hasFDerivAt_quadratic_of_bilinear (traceQuadLeftBilin B)
    (frobInnerCLM (traceQuadLeftGrad B X)) X fun H => ?_
  change (((B + Bᵀ) * X)ᵀ * H).trace = (B * (X * Hᵀ)).trace + (B * (H * Xᵀ)).trace
  have h1 : (B * (X * Hᵀ)).trace = ((B * X)ᵀ * H).trace := by
    rw [← trace_transpose (B * (X * Hᵀ)), transpose_mul, transpose_mul, transpose_transpose,
      trace_mul_cycle, trace_mul_cycle, transpose_mul]
  have h2 : (B * (H * Xᵀ)).trace = ((Bᵀ * X)ᵀ * H).trace := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, transpose_mul, transpose_transpose]
  rw [h1, h2, Matrix.add_mul, transpose_add, Matrix.add_mul, trace_add]

/-- Evaluation of the Fréchet derivative of `traceQuadLeft B` at direction $H$. -/
theorem fderiv_traceQuadLeft_apply [Fintype m] [Fintype n]
    (B : Matrix m m ℝ) (X H : Matrix m n ℝ) :
    fderiv ℝ (traceQuadLeft B) X H = frobInner (traceQuadLeftGrad B X) H := by
  rw [(hasFDerivAt_traceQuadLeft B X).fderiv, frobInnerCLM_apply]

/-- When $B$ is symmetric, the Frobenius gradient of $X \mapsto \mathrm{tr}(B X X^\mathrm{T})$
simplifies to $2 B X$. -/
theorem traceQuadLeftGrad_of_isSymm [Fintype m] {B : Matrix m m ℝ} (hB : B.IsSymm)
    (X : Matrix m n ℝ) :
    traceQuadLeftGrad B X = (2 : ℝ) • (B * X) := by
  rw [traceQuadLeftGrad, hB.eq, ← two_smul ℝ B, Matrix.smul_mul]

/-- The linear trace functional $X \mapsto \mathrm{tr}(A X B)$. -/
def traceBilinear [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix p m ℝ) (B : Matrix n p ℝ) (X : Matrix m n ℝ) : ℝ :=
  (A * X * B).trace

@[simp]
theorem traceBilinear_def [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix p m ℝ) (B : Matrix n p ℝ) (X : Matrix m n ℝ) :
    traceBilinear A B X = (A * X * B).trace := rfl

/-- The Frobenius gradient $A^\mathrm{T} B^\mathrm{T}$ of $X \mapsto \mathrm{tr}(A X B)$. -/
def traceBilinearGrad [Fintype p] (A : Matrix p m ℝ) (B : Matrix n p ℝ) : Matrix m n ℝ :=
  Aᵀ * Bᵀ

theorem traceBilinearGrad_def [Fintype p] (A : Matrix p m ℝ) (B : Matrix n p ℝ) :
    traceBilinearGrad A B = Aᵀ * Bᵀ := rfl

/-- Algebraic identity
$\mathrm{tr}(A X B) = \langle A^\mathrm{T} B^\mathrm{T}, X \rangle_{\mathrm{F}}$. -/
theorem traceBilinear_eq_frobInner [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix p m ℝ) (B : Matrix n p ℝ) (X : Matrix m n ℝ) :
    traceBilinear A B X = frobInner (traceBilinearGrad A B) X := by
  rw [traceBilinear, frobInner, traceBilinearGrad, transpose_mul, transpose_transpose,
    transpose_transpose, trace_mul_cycle]

/-- The Fréchet derivative of $X \mapsto \mathrm{tr}(A X B)$ at $X$ is represented with respect to
the Frobenius inner product by $A^\mathrm{T} B^\mathrm{T}$. -/
theorem hasFDerivAt_traceBilinear [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix p m ℝ) (B : Matrix n p ℝ) (X : Matrix m n ℝ) :
    HasFDerivAt (traceBilinear A B) (frobInnerCLM (traceBilinearGrad A B)) X := by
  have hfun : traceBilinear A B = ⇑(frobInnerCLM (traceBilinearGrad A B)) := by
    ext H
    exact traceBilinear_eq_frobInner A B H
  rw [hfun]
  exact (frobInnerCLM (traceBilinearGrad A B)).hasFDerivAt

/-- Evaluation of the Fréchet derivative of `traceBilinear A B` at direction $H$. -/
theorem fderiv_traceBilinear_apply [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix p m ℝ) (B : Matrix n p ℝ) (X H : Matrix m n ℝ) :
    fderiv ℝ (traceBilinear A B) X H = frobInner (traceBilinearGrad A B) H := by
  rw [(hasFDerivAt_traceBilinear A B X).fderiv, frobInnerCLM_apply]

/-- When $B$ is symmetric, the Frobenius gradient of $X \mapsto \mathrm{tr}(A X B)$ equals
$A^\mathrm{T} B$. -/
theorem traceBilinearGrad_of_isSymm [Fintype n] (A : Matrix n m ℝ) {B : Matrix n n ℝ}
    (hB : B.IsSymm) :
    traceBilinearGrad A B = Aᵀ * B := by
  rw [traceBilinearGrad, hB.eq]

/-- When $B = I$, the Frobenius gradient of $X \mapsto \mathrm{tr}(A X)$ equals $A^\mathrm{T}$. -/
@[simp]
theorem traceBilinearGrad_one [Fintype n] [DecidableEq n] (A : Matrix n m ℝ) :
    traceBilinearGrad A (1 : Matrix n n ℝ) = Aᵀ := by
  rw [traceBilinearGrad, transpose_one, Matrix.mul_one]

/-- Counterexample showing that for $2 \times 2$ matrices $B$ and $X$, the Frobenius gradient
$(B + B^\mathrm{T}) X$ of $\mathrm{tr}(B X X^\mathrm{T})$ differs in general from
$X (B + B^\mathrm{T})$ (which is the gradient of $\mathrm{tr}(B X^\mathrm{T} X)$). -/
theorem exists_counterexample_traceQuadLeft_grad :
    ∃ (B X H : Matrix (Fin 2) (Fin 2) ℝ),
      traceQuadLeftGrad B X ≠ X * (B + Bᵀ) ∧
        fderiv ℝ (traceQuadLeft B) X H ≠ frobInner (X * (B + Bᵀ)) H := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  refine ⟨B, X, H, ?_, ?_⟩
  · intro h
    have h01 : traceQuadLeftGrad B X 0 1 = (X * (B + Bᵀ)) 0 1 := congrFun (congrFun h 0) 1
    simp only [traceQuadLeftGrad, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Fin.sum_univ_two] at h01
    norm_num [B, X] at h01
  · rw [fderiv_traceQuadLeft_apply]
    intro h
    simp only [traceQuadLeftGrad, frobInner, trace, diag_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Fin.sum_univ_two] at h
    norm_num [B, X, H] at h

/-- Counterexample showing that for $2 \times 2$ matrices $A$ and $B$ with $B$ asymmetric, the
Frobenius gradient $A^\mathrm{T} B^\mathrm{T}$ of $\mathrm{tr}(A X B)$ differs from
$A^\mathrm{T} B$. -/
theorem exists_counterexample_traceBilinear_grad :
    ∃ (A B H : Matrix (Fin 2) (Fin 2) ℝ),
      traceBilinearGrad A B ≠ Aᵀ * B ∧
        fderiv ℝ (traceBilinear A B) 0 H ≠ frobInner (Aᵀ * B) H := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  refine ⟨A, B, H, ?_, ?_⟩
  · intro h
    have h10 : traceBilinearGrad A B 1 0 = (Aᵀ * B) 1 0 := congrFun (congrFun h 1) 0
    norm_num [traceBilinearGrad, Matrix.mul_apply, Fin.sum_univ_two, A, B] at h10
  · rw [fderiv_traceBilinear_apply]
    intro h
    norm_num [traceBilinearGrad, frobInner, trace, diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, A, B, H] at h

end TraceDerivatives

/-! ### Appendix IV-B: Matrix Recursive Least Squares -/

section MatrixRLS

/-- Helper identity $\mathrm{tr}((u v^\mathrm{T}) M) = v^\mathrm{T} (M u)$ for rank-one outer
products. -/
theorem trace_vecMulVec_mul [Fintype nx] [Fintype ny]
    (u : nx → ℝ) (v : ny → ℝ) (M : Matrix ny nx ℝ) :
    (vecMulVec u v * M).trace = v ⬝ᵥ (M *ᵥ u) := by
  simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Helper identity
$\mathrm{tr}((u u^\mathrm{T}) (\Theta^\mathrm{T} \Theta)) = \|\Theta u\|_2^2$. -/
theorem trace_vecMulVec_mul_transpose_mul [Fintype nx] [Fintype ny]
    (u : nx → ℝ) (Theta : Matrix ny nx ℝ) :
    (vecMulVec u u * (Thetaᵀ * Theta)).trace = vecNormSq (Theta *ᵥ u) := by
  rw [trace_vecMulVec_mul, vecNormSq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Left multiplication of a rank-one outer product by a matrix:
$M (u v^\mathrm{T}) = (M u) v^\mathrm{T}$. -/
theorem mul_vecMulVec [Fintype nx] (M : Matrix ny nx ℝ) (u : nx → ℝ) (v : p → ℝ) :
    M * vecMulVec u v = vecMulVec (M *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- Right multiplication of a rank-one outer product by a matrix:
$(u v^\mathrm{T}) P = u (P^\mathrm{T} v)^\mathrm{T}$. -/
theorem vecMulVec_mul [Fintype nx] (u : ny → ℝ) (v : nx → ℝ) (P : Matrix nx p ℝ) :
    vecMulVec u v * P = vecMulVec u (Pᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Sandwich identity for a rank-one outer product:
$(u u^\mathrm{T}) P (u u^\mathrm{T}) = (u^\mathrm{T} P u) (u u^\mathrm{T})$. -/
theorem vecMulVec_mul_mul_vecMulVec [Fintype nx] (u : nx → ℝ) (P : Matrix nx nx ℝ) :
    vecMulVec u u * P * vecMulVec u u = (u ⬝ᵥ (P *ᵥ u)) • vecMulVec u u := by
  ext i j
  change ∑ a, (∑ b, u i * u b * P b a) * (u a * u j) =
    (∑ b, u b * ∑ a, P b a * u a) * (u i * u j)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The exponentially weighted Matrix RLS cost function
$J(k, \Theta) = \sum_{i=1}^k \lambda^{k-i} \|y_i - \Theta x_i\|_2^2 +
\lambda^k \mathrm{tr}(R_\Theta \Theta^\mathrm{T} \Theta)$. -/
def rlsCost [Fintype nx] [Fintype ny] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * vecNormSq (y i - Theta *ᵥ x i)) +
    lam ^ k * (R_Theta * (Thetaᵀ * Theta)).trace

@[simp]
theorem rlsCost_def [Fintype nx] [Fintype ny] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) :
    rlsCost lam R_Theta x y k Theta =
      (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * vecNormSq (y i - Theta *ᵥ x i)) +
        lam ^ k * (R_Theta * (Thetaᵀ * Theta)).trace := rfl

/-- Equivalent cyclic forms of the RLS regularization trace term:
$\mathrm{tr}(R_\Theta \Theta^\mathrm{T} \Theta) = \mathrm{tr}(\Theta R_\Theta \Theta^\mathrm{T}) =
\mathrm{tr}(\Theta^\mathrm{T} \Theta R_\Theta)$. -/
theorem rlsRegularizer_trace_eq [Fintype nx] [Fintype ny]
    (R_Theta : Matrix nx nx ℝ) (Theta : Matrix ny nx ℝ) :
    (R_Theta * (Thetaᵀ * Theta)).trace = (Theta * R_Theta * Thetaᵀ).trace ∧
      (R_Theta * (Thetaᵀ * Theta)).trace = (Thetaᵀ * Theta * R_Theta).trace :=
  ⟨traceQuadRight_eq_trace_mul_transpose R_Theta Theta, trace_mul_comm R_Theta (Thetaᵀ * Theta)⟩

/-- The RLS information matrix
$\mathcal{X}_k = \sum_{i=1}^k \lambda^{k-i} x_i x_i^\mathrm{T} + \lambda^k R_\Theta$. -/
def rlsInfoMatrix (lam : ℝ) (R_Theta : Matrix nx nx ℝ) (x : ℕ → nx → ℝ) (k : ℕ) :
    Matrix nx nx ℝ :=
  (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) • vecMulVec (x i) (x i)) + lam ^ k • R_Theta

/-- The RLS cross-correlation matrix
$\mathcal{Y}_k = \sum_{i=1}^k \lambda^{k-i} x_i y_i^\mathrm{T}$. -/
def rlsCrossMatrix (lam : ℝ) (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) :
    Matrix nx ny ℝ :=
  ∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) • vecMulVec (x i) (y i)

@[simp]
theorem rlsInfoMatrix_zero (lam : ℝ) (R_Theta : Matrix nx nx ℝ) (x : ℕ → nx → ℝ) :
    rlsInfoMatrix lam R_Theta x 0 = R_Theta := by
  simp [rlsInfoMatrix]

@[simp]
theorem rlsCrossMatrix_zero (lam : ℝ) (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) :
    rlsCrossMatrix lam x y 0 = 0 := by
  simp [rlsCrossMatrix]

/-- One-step recurrence $\mathcal{X}_{k+1} = \lambda \mathcal{X}_k + x_{k+1} x_{k+1}^\mathrm{T}$
for the RLS information matrix. -/
theorem rlsInfoMatrix_succ (lam : ℝ) (R_Theta : Matrix nx nx ℝ) (x : ℕ → nx → ℝ) (k : ℕ) :
    rlsInfoMatrix lam R_Theta x (k + 1) =
      lam • rlsInfoMatrix lam R_Theta x k + vecMulVec (x (k + 1)) (x (k + 1)) := by
  simp only [rlsInfoMatrix]
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
  have hsum :
      ∑ i ∈ Finset.Icc 1 k, lam ^ (k + 1 - i) • vecMulVec (x i) (x i) =
        lam • ∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) • vecMulVec (x i) (x i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    rw [Nat.succ_sub hik, pow_succ', mul_smul]
  rw [hsum, Nat.sub_self, pow_zero, one_smul, pow_succ', mul_smul, smul_add]
  abel

/-- One-step recurrence $\mathcal{Y}_{k+1} = \lambda \mathcal{Y}_k + x_{k+1} y_{k+1}^\mathrm{T}$
for the RLS cross-correlation matrix. -/
theorem rlsCrossMatrix_succ (lam : ℝ) (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) :
    rlsCrossMatrix lam x y (k + 1) =
      lam • rlsCrossMatrix lam x y k + vecMulVec (x (k + 1)) (y (k + 1)) := by
  simp only [rlsCrossMatrix]
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
  have hsum :
      ∑ i ∈ Finset.Icc 1 k, lam ^ (k + 1 - i) • vecMulVec (x i) (y i) =
        lam • ∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) • vecMulVec (x i) (y i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    rw [Nat.succ_sub hik, pow_succ', mul_smul]
  rw [hsum, Nat.sub_self, pow_zero, one_smul]

/-- Quadratic trace expansion of the Matrix RLS cost function:
$J(k, \Theta) = \sum_{i=1}^k \lambda^{k-i} y_i^\mathrm{T} y_i +
\mathrm{tr}(\mathcal{X}_k \Theta^\mathrm{T} \Theta) - 2 \mathrm{tr}(\mathcal{Y}_k \Theta)$. -/
theorem rlsCost_eq_trace_expansion [Fintype nx] [Fintype ny]
    (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) :
    rlsCost lam R_Theta x y k Theta =
      (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * (y i ⬝ᵥ y i)) +
        (rlsInfoMatrix lam R_Theta x k * (Thetaᵀ * Theta)).trace -
        2 * (rlsCrossMatrix lam x y k * Theta).trace := by
  simp only [rlsCost, rlsInfoMatrix, rlsCrossMatrix]
  rw [Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Finset.sum_mul, trace_sum]
  have hcross_sum :
      ((∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) • vecMulVec (x i) (y i)) * Theta).trace =
        ∑ i ∈ Finset.Icc 1 k, (lam ^ (k - i) • vecMulVec (x i) (y i) * Theta).trace := by
    rw [← trace_sum]
    congr 1
    induction Finset.Icc 1 k using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, Matrix.add_mul, ih]
  rw [hcross_sum]
  have hinfo :
      ∑ i ∈ Finset.Icc 1 k, (lam ^ (k - i) • vecMulVec (x i) (x i) * (Thetaᵀ * Theta)).trace =
        ∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * vecNormSq (Theta *ᵥ x i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_vecMulVec_mul_transpose_mul]
  have hcross :
      ∑ i ∈ Finset.Icc 1 k, (lam ^ (k - i) • vecMulVec (x i) (y i) * Theta).trace =
        ∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * (y i ⬝ᵥ (Theta *ᵥ x i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_vecMulVec_mul]
  rw [hinfo, hcross, Finset.mul_sum]
  have hsum :
      ∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * vecNormSq (y i - Theta *ᵥ x i) =
        (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * (y i ⬝ᵥ y i)) +
          (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * vecNormSq (Theta *ᵥ x i)) -
          ∑ i ∈ Finset.Icc 1 k, 2 * (lam ^ (k - i) * (y i ⬝ᵥ (Theta *ᵥ x i))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vecNormSq_sub, vecNormSq_def (y i)]
    ring
  rw [hsum]
  ring

/-- When $R_\Theta$ is symmetric, the RLS information matrix $\mathcal{X}_k$ is symmetric for all
$k \ge 0$. -/
theorem rlsInfoMatrix_isSymm (lam : ℝ) {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.IsSymm)
    (x : ℕ → nx → ℝ) (k : ℕ) :
    (rlsInfoMatrix lam R_Theta x k).IsSymm := by
  induction k with
  | zero => simpa using hR
  | succ k ih =>
    rw [rlsInfoMatrix_succ]
    refine (ih.smul lam).add ?_
    ext i j
    simp [vecMulVec_apply, mul_comm]

/-- When $\lambda > 0$ and $R_\Theta$ is positive definite, the RLS information matrix
$\mathcal{X}_k$ is positive definite for all $k \ge 0$. -/
theorem rlsInfoMatrix_posDef [Finite nx] {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix nx nx ℝ}
    (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (k : ℕ) :
    (rlsInfoMatrix lam R_Theta x k).PosDef := by
  induction k with
  | zero => simpa using hR
  | succ k ih =>
    rw [rlsInfoMatrix_succ]
    exact (ih.smul hlam).add_posSemidef (by simpa using posSemidef_vecMulVec_self_star (x (k + 1)))

/-- When $\lambda > 0$ and $R_\Theta$ is positive definite, $\mathcal{X}_k$ is invertible. -/
theorem rlsInfoMatrix_isUnit [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (k : ℕ) :
    IsUnit (rlsInfoMatrix lam R_Theta x k) :=
  (rlsInfoMatrix_posDef hlam hR x k).isUnit

/-- The RLS covariance matrix $\mathcal{P}_k \stackrel{\triangle}{=} \mathcal{X}_k^{-1}$. -/
def rlsCovMatrix [Fintype nx] [DecidableEq nx] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (k : ℕ) : Matrix nx nx ℝ :=
  (rlsInfoMatrix lam R_Theta x k)⁻¹

theorem rlsCovMatrix_def [Fintype nx] [DecidableEq nx] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (k : ℕ) :
    rlsCovMatrix lam R_Theta x k = (rlsInfoMatrix lam R_Theta x k)⁻¹ := rfl

/-- Initial condition $\mathcal{P}_0 = R_\Theta^{-1}$ for the RLS covariance matrix. -/
@[simp]
theorem rlsCovMatrix_zero [Fintype nx] [DecidableEq nx] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) :
    rlsCovMatrix lam R_Theta x 0 = R_Theta⁻¹ := by
  simp [rlsCovMatrix]

/-- When $\lambda > 0$ and $R_\Theta$ is positive definite, $\mathcal{P}_k = \mathcal{X}_k^{-1}$
is positive definite for all $k \ge 0$. -/
theorem rlsCovMatrix_posDef [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (k : ℕ) :
    (rlsCovMatrix lam R_Theta x k).PosDef :=
  (rlsInfoMatrix_posDef hlam hR x k).inv

/-- When $\lambda > 0$ and $R_\Theta$ is positive definite, $\mathcal{P}_k$ is symmetric. -/
theorem rlsCovMatrix_isSymm [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (k : ℕ) :
    (rlsCovMatrix lam R_Theta x k).IsSymm := by
  simpa [isHermitian_iff_isSymm] using (rlsCovMatrix_posDef hlam hR x k).isHermitian

/-- Right inverse identity $\mathcal{X}_k \mathcal{P}_k = I$. -/
theorem rlsInfoMatrix_mul_rlsCovMatrix [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (k : ℕ) :
    rlsInfoMatrix lam R_Theta x k * rlsCovMatrix lam R_Theta x k = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (rlsInfoMatrix_isUnit hlam hR x k))

/-- Left inverse identity $\mathcal{P}_k \mathcal{X}_k = I$. -/
theorem rlsCovMatrix_mul_rlsInfoMatrix [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (k : ℕ) :
    rlsCovMatrix lam R_Theta x k * rlsInfoMatrix lam R_Theta x k = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (rlsInfoMatrix_isUnit hlam hR x k))

/-! ### Proposition IV.1: Closed-Form Batch RLS Minimizer and Critical Point -/

/-- The closed-form batch Matrix RLS minimizer
$\Theta_k = \mathcal{Y}_k^\mathrm{T} \mathcal{X}_k^{-1}$. -/
def rlsBatchMinimizer [Fintype nx] [DecidableEq nx] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) : Matrix ny nx ℝ :=
  (rlsCrossMatrix lam x y k)ᵀ * (rlsInfoMatrix lam R_Theta x k)⁻¹

theorem rlsBatchMinimizer_def [Fintype nx] [DecidableEq nx] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) :
    rlsBatchMinimizer lam R_Theta x y k =
      (rlsCrossMatrix lam x y k)ᵀ * (rlsInfoMatrix lam R_Theta x k)⁻¹ := rfl

/-- Initial condition $\Theta_0 = 0$ for the batch RLS minimizer. -/
@[simp]
theorem rlsBatchMinimizer_zero [Fintype nx] [DecidableEq nx] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) :
    rlsBatchMinimizer lam R_Theta x y 0 = 0 := by
  simp [rlsBatchMinimizer]

/-- Normal equation $\Theta_k \mathcal{X}_k = \mathcal{Y}_k^\mathrm{T}$ satisfied by the batch
minimizer. -/
theorem rlsBatchMinimizer_mul_rlsInfoMatrix [Fintype nx] [DecidableEq nx] {lam : ℝ}
    (hlam : 0 < lam) {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) :
    rlsBatchMinimizer lam R_Theta x y k * rlsInfoMatrix lam R_Theta x k =
      (rlsCrossMatrix lam x y k)ᵀ := by
  rw [rlsBatchMinimizer, Matrix.mul_assoc, ← rlsCovMatrix_def,
    rlsCovMatrix_mul_rlsInfoMatrix hlam hR x k, Matrix.mul_one]

/-- Transposed normal equation $\mathcal{X}_k \Theta_k^\mathrm{T} = \mathcal{Y}_k$. -/
theorem rlsInfoMatrix_mul_rlsBatchMinimizer_transpose [Fintype nx] [DecidableEq nx] {lam : ℝ}
    (hlam : 0 < lam) {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) :
    rlsInfoMatrix lam R_Theta x k * (rlsBatchMinimizer lam R_Theta x y k)ᵀ =
      rlsCrossMatrix lam x y k := by
  have hsymm : (rlsInfoMatrix lam R_Theta x k).IsSymm := by
    simpa [isHermitian_iff_isSymm] using (rlsInfoMatrix_posDef hlam hR x k).isHermitian
  have h := congrArg transpose (rlsBatchMinimizer_mul_rlsInfoMatrix hlam hR x y k)
  rwa [transpose_mul, hsymm.eq, transpose_transpose] at h

/-- Diagonal entry expansion $(D X D^\mathrm{T})_{i i} = D_{i,:}^\mathrm{T} X D_{i,:}$. -/
theorem diag_mul_mul_transpose [Fintype nx] (D : Matrix ny nx ℝ) (X : Matrix nx nx ℝ) (i : ny) :
    (D * X * Dᵀ) i i = (D i) ⬝ᵥ (X *ᵥ (D i)) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- For a positive definite matrix $X$, $\mathrm{tr}(D X D^\mathrm{T}) \ge 0$ for all $D$. -/
theorem trace_mul_mul_transpose_nonneg [Fintype nx] [Fintype ny] {X : Matrix nx nx ℝ}
    (hX : X.PosDef) (D : Matrix ny nx ℝ) : 0 ≤ (D * X * Dᵀ).trace := by
  rw [trace]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [diag_apply, diag_mul_mul_transpose]
  exact hX.posSemidef.dotProduct_mulVec_nonneg (D i)

/-- For a positive definite matrix $X$, $\mathrm{tr}(D X D^\mathrm{T}) = 0 \iff D = 0$. -/
theorem trace_mul_mul_transpose_eq_zero_iff [Fintype nx] [Fintype ny] {X : Matrix nx nx ℝ}
    (hX : X.PosDef) (D : Matrix ny nx ℝ) : (D * X * Dᵀ).trace = 0 ↔ D = 0 := by
  rw [trace, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
    rw [diag_apply, diag_mul_mul_transpose]
    exact hX.posSemidef.dotProduct_mulVec_nonneg (D i))]
  simp only [Finset.mem_univ, diag_apply, diag_mul_mul_transpose, true_implies]
  constructor
  · intro h
    ext i j
    have hi : X *ᵥ D i = 0 := (hX.posSemidef.dotProduct_mulVec_zero_iff (x := D i)).mp (h i)
    have hDi : D i = 0 := hX.mulVec_injective (by simpa using hi)
    exact congrFun hDi j
  · rintro rfl i
    change (0 : nx → ℝ) ⬝ᵥ (X *ᵥ (0 : nx → ℝ)) = 0
    simp

/-- Completing-the-square identity for the Matrix RLS cost function around the batch minimizer
$\Theta_k = \mathcal{Y}_k^\mathrm{T} \mathcal{X}_k^{-1}$:
$J(k, \Theta) - J(k, \Theta_k) =
\mathrm{tr}((\Theta - \Theta_k) \mathcal{X}_k (\Theta - \Theta_k)^\mathrm{T})$. -/
theorem rlsCost_sub_rlsCost_rlsBatchMinimizer [Fintype nx] [Fintype ny] [DecidableEq nx]
    {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) :
    rlsCost lam R_Theta x y k Theta -
        rlsCost lam R_Theta x y k (rlsBatchMinimizer lam R_Theta x y k) =
      ((Theta - rlsBatchMinimizer lam R_Theta x y k) * rlsInfoMatrix lam R_Theta x k *
        (Theta - rlsBatchMinimizer lam R_Theta x y k)ᵀ).trace := by
  set Xk := rlsInfoMatrix lam R_Theta x k
  set Yk := rlsCrossMatrix lam x y k
  set Tk := rlsBatchMinimizer lam R_Theta x y k
  have hXTk : Xk * Tkᵀ = Yk := rlsInfoMatrix_mul_rlsBatchMinimizer_transpose hlam hR x y k
  have hTkX : Tk * Xk = Ykᵀ := rlsBatchMinimizer_mul_rlsInfoMatrix hlam hR x y k
  have hXTk' : Xkᵀ * Tkᵀ = Yk := by
    simpa [transpose_mul] using congrArg transpose hTkX
  rw [rlsCost_eq_trace_expansion lam R_Theta x y k Theta,
    rlsCost_eq_trace_expansion lam R_Theta x y k Tk,
    ← traceQuadRight_eq_trace_mul_transpose Xk (Theta - Tk)]
  simp only [traceQuadRight, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  have h1 : (Xk * (Tkᵀ * Theta)).trace = (Yk * Theta).trace := by
    rw [← Matrix.mul_assoc, hXTk]
  have h2 : (Xk * (Thetaᵀ * Tk)).trace = (Yk * Theta).trace := by
    rw [← trace_transpose (Xk * (Thetaᵀ * Tk)), transpose_mul, transpose_mul, transpose_transpose,
      trace_mul_cycle, hXTk']
  have h3 : (Xk * (Tkᵀ * Tk)).trace = (Yk * Tk).trace := by
    rw [← Matrix.mul_assoc, hXTk]
  rw [h1, h2, h3]
  ring

/-- Global optimality of the batch RLS minimizer
$\Theta_k = \mathcal{Y}_k^\mathrm{T} \mathcal{X}_k^{-1}$:
$J(k, \Theta_k) \le J(k, \Theta)$ for every matrix $\Theta$. -/
theorem rlsCost_rlsBatchMinimizer_le [Fintype nx] [Fintype ny] [DecidableEq nx]
    {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) :
    rlsCost lam R_Theta x y k (rlsBatchMinimizer lam R_Theta x y k) ≤
      rlsCost lam R_Theta x y k Theta := by
  rw [← sub_nonneg, rlsCost_sub_rlsCost_rlsBatchMinimizer hlam hR x y k Theta]
  exact trace_mul_mul_transpose_nonneg (rlsInfoMatrix_posDef hlam hR x k) _

/-- Strict uniqueness of the batch RLS minimizer: $J(k, \Theta) = J(k, \Theta_k)$ if and only if
$\Theta = \Theta_k$. -/
theorem rlsCost_eq_min_iff [Fintype nx] [Fintype ny] [DecidableEq nx]
    {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) :
    rlsCost lam R_Theta x y k Theta =
        rlsCost lam R_Theta x y k (rlsBatchMinimizer lam R_Theta x y k) ↔
      Theta = rlsBatchMinimizer lam R_Theta x y k := by
  rw [← sub_eq_zero, rlsCost_sub_rlsCost_rlsBatchMinimizer hlam hR x y k Theta,
    trace_mul_mul_transpose_eq_zero_iff (rlsInfoMatrix_posDef hlam hR x k), sub_eq_zero]

/-- Characterization of the global minimizer of the Matrix RLS cost function $J(k, \cdot)$:
a matrix $\Theta$ minimizes $J(k, \cdot)$ over all matrices if and only if
$\Theta = \mathcal{Y}_k^\mathrm{T} \mathcal{X}_k^{-1}$. -/
theorem isMinOn_rlsCost_iff [Fintype nx] [Fintype ny] [DecidableEq nx]
    {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) :
    (∀ T, rlsCost lam R_Theta x y k Theta ≤ rlsCost lam R_Theta x y k T) ↔
      Theta = (rlsCrossMatrix lam x y k)ᵀ * (rlsInfoMatrix lam R_Theta x k)⁻¹ := by
  rw [← rlsBatchMinimizer_def]
  constructor
  · intro h
    have hle := h (rlsBatchMinimizer lam R_Theta x y k)
    have hge := rlsCost_rlsBatchMinimizer_le hlam hR x y k Theta
    exact (rlsCost_eq_min_iff hlam hR x y k Theta).mp (le_antisymm hle hge)
  · rintro rfl T
    exact rlsCost_rlsBatchMinimizer_le hlam hR x y k T

/-- The Frobenius gradient
$\frac{\partial}{\partial \Theta} J(k, \Theta) =
2 \Theta \mathcal{X}_k - 2 \mathcal{Y}_k^\mathrm{T}$
of the Matrix RLS cost function. -/
def rlsCostGrad [Fintype nx] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) : Matrix ny nx ℝ :=
  (2 : ℝ) • (Theta * rlsInfoMatrix lam R_Theta x k - (rlsCrossMatrix lam x y k)ᵀ)

@[simp]
theorem rlsCostGrad_def [Fintype nx] (lam : ℝ) (R_Theta : Matrix nx nx ℝ)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) :
    rlsCostGrad lam R_Theta x y k Theta =
      (2 : ℝ) • (Theta * rlsInfoMatrix lam R_Theta x k - (rlsCrossMatrix lam x y k)ᵀ) := rfl

/-- The Fréchet derivative of $\Theta \mapsto J(k, \Theta)$ at $\Theta$ is represented with respect
to the Frobenius inner product by
$2 \Theta \mathcal{X}_k - 2 \mathcal{Y}_k^\mathrm{T}$. -/
theorem hasFDerivAt_rlsCost [Fintype nx] [Fintype ny]
    (lam : ℝ) {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.IsSymm)
    (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) (Theta : Matrix ny nx ℝ) :
    HasFDerivAt (rlsCost lam R_Theta x y k)
      (frobInnerCLM (rlsCostGrad lam R_Theta x y k Theta)) Theta := by
  classical
  set Xk := rlsInfoMatrix lam R_Theta x k
  set Yk := rlsCrossMatrix lam x y k
  have hXk : Xk.IsSymm := rlsInfoMatrix_isSymm lam hR x k
  have hquad := hasFDerivAt_traceQuadRight Xk Theta
  have hbilin := (hasFDerivAt_traceBilinear Yk (1 : Matrix nx nx ℝ) Theta).const_smul (2 : ℝ)
  have hdiff : HasFDerivAt
      (fun T => (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * (y i ⬝ᵥ y i)) +
        (traceQuadRight (m := ny) Xk - (2 : ℝ) • traceBilinear Yk (1 : Matrix nx nx ℝ)) T)
      (frobInnerCLM (traceQuadRightGrad Xk Theta) -
        (2 : ℝ) • frobInnerCLM (traceBilinearGrad Yk (1 : Matrix nx nx ℝ))) Theta :=
    (hquad.sub hbilin).const_add (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * (y i ⬝ᵥ y i))
  have hfun :
      (fun T => (∑ i ∈ Finset.Icc 1 k, lam ^ (k - i) * (y i ⬝ᵥ y i)) +
        (traceQuadRight (m := ny) Xk - (2 : ℝ) • traceBilinear Yk (1 : Matrix nx nx ℝ)) T) =
      rlsCost lam R_Theta x y k := by
    ext T
    rw [rlsCost_eq_trace_expansion]
    simp [traceQuadRight, traceBilinear, add_sub_assoc, Xk, Yk]
  have hL :
      frobInnerCLM (traceQuadRightGrad Xk Theta) -
        (2 : ℝ) • frobInnerCLM (traceBilinearGrad Yk (1 : Matrix nx nx ℝ)) =
      frobInnerCLM (rlsCostGrad lam R_Theta x y k Theta) := by
    rw [traceQuadRightGrad_of_isSymm hXk, traceBilinearGrad_one]
    ext H
    change frobInner ((2 : ℝ) • (Theta * Xk)) H - 2 * frobInner Ykᵀ H =
      frobInner (rlsCostGrad lam R_Theta x y k Theta) H
    simp only [rlsCostGrad, frobInner_smul_left, frobInner_sub_left, Xk, Yk]
    ring
  rwa [hfun, hL] at hdiff

/-- Setting the Frobenius gradient $\frac{\partial}{\partial \Theta} J(k, \Theta)$ equal to zero
uniquely yields the batch minimizer $\Theta = \mathcal{Y}_k^\mathrm{T} \mathcal{X}_k^{-1}$. -/
theorem rlsCostGrad_eq_zero_iff [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ)
    (k : ℕ) (Theta : Matrix ny nx ℝ) :
    rlsCostGrad lam R_Theta x y k Theta = 0 ↔
      Theta = (rlsCrossMatrix lam x y k)ᵀ * (rlsInfoMatrix lam R_Theta x k)⁻¹ := by
  rw [rlsCostGrad, smul_eq_zero_iff_right two_ne_zero, sub_eq_zero]
  constructor
  · intro h
    have hmul :
        Theta * rlsInfoMatrix lam R_Theta x k * rlsCovMatrix lam R_Theta x k =
          (rlsCrossMatrix lam x y k)ᵀ * rlsCovMatrix lam R_Theta x k :=
      congrArg (· * rlsCovMatrix lam R_Theta x k) h
    rwa [Matrix.mul_assoc, rlsInfoMatrix_mul_rlsCovMatrix hlam hR x k, Matrix.mul_one] at hmul
  · rintro rfl
    exact rlsBatchMinimizer_mul_rlsInfoMatrix hlam hR x y k

/-! ### Proposition IV.2: Recursive RLS Covariance and Minimizer Updates -/

/-- The RLS scalar innovation denominator
$\gamma_k = \lambda + x_k^\mathrm{T} \mathcal{P}_{k-1} x_k$. -/
def rlsGamma [Fintype nx] (lam : ℝ) (P : Matrix nx nx ℝ) (xk : nx → ℝ) : ℝ :=
  lam + xk ⬝ᵥ (P *ᵥ xk)

@[simp]
theorem rlsGamma_def [Fintype nx] (lam : ℝ) (P : Matrix nx nx ℝ) (xk : nx → ℝ) :
    rlsGamma lam P xk = lam + xk ⬝ᵥ (P *ᵥ xk) := rfl

/-- When $\lambda > 0$ and $P$ is positive semidefinite (in particular when $P$ is positive
definite), $\gamma_k = \lambda + x_k^\mathrm{T} P x_k > 0$. -/
theorem rlsGamma_pos [Fintype nx] {lam : ℝ} (hlam : 0 < lam) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (xk : nx → ℝ) : 0 < rlsGamma lam P xk :=
  add_pos_of_pos_of_nonneg hlam (hP.posSemidef.dotProduct_mulVec_nonneg xk)

/-- Sherman–Morrison–Woodbury recursive covariance update:
$\mathcal{P}_{k+1} = \lambda^{-1} \mathcal{P}_k -
\lambda^{-1} \gamma_{k+1}^{-1} \mathcal{P}_k x_{k+1} x_{k+1}^\mathrm{T} \mathcal{P}_k$. -/
theorem rlsCovMatrix_succ [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (k : ℕ) :
    rlsCovMatrix lam R_Theta x (k + 1) =
      lam⁻¹ • rlsCovMatrix lam R_Theta x k -
        (lam⁻¹ * (rlsGamma lam (rlsCovMatrix lam R_Theta x k) (x (k + 1)))⁻¹) •
          (rlsCovMatrix lam R_Theta x k * vecMulVec (x (k + 1)) (x (k + 1)) *
            rlsCovMatrix lam R_Theta x k) := by
  set Xk := rlsInfoMatrix lam R_Theta x k
  set Pk := rlsCovMatrix lam R_Theta x k
  set u := x (k + 1)
  set γ := rlsGamma lam Pk u
  set RHS := lam⁻¹ • Pk - (lam⁻¹ * γ⁻¹) • (Pk * vecMulVec u u * Pk)
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hPk : Pk.PosDef := rlsCovMatrix_posDef hlam hR x k
  have hγ0 : γ ≠ 0 := (rlsGamma_pos hlam hPk u).ne'
  have hXP : Xk * Pk = 1 := rlsInfoMatrix_mul_rlsCovMatrix hlam hR x k
  have hmul : rlsInfoMatrix lam R_Theta x (k + 1) * RHS = 1 := by
    rw [rlsInfoMatrix_succ]
    change (lam • Xk + vecMulVec u u) *
      (lam⁻¹ • Pk - (lam⁻¹ * γ⁻¹) • (Pk * vecMulVec u u * Pk)) = 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv_cancel₀ hlam0, one_smul, hXP, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc Xk, ← Matrix.mul_assoc Xk, hXP, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (vecMulVec u u),
      ← Matrix.mul_assoc (vecMulVec u u), vecMulVec_mul_mul_vecMulVec u Pk, Matrix.smul_mul,
      smul_smul]
    have hcoeff :
        -((lam * (lam⁻¹ * γ⁻¹)) • (vecMulVec u u * Pk)) +
          (lam⁻¹ • (vecMulVec u u * Pk) -
            (lam⁻¹ * γ⁻¹ * (u ⬝ᵥ (Pk *ᵥ u))) • (vecMulVec u u * Pk)) = 0 := by
      rw [← neg_smul, ← sub_smul, ← add_smul]
      suffices hscalar : -(lam * (lam⁻¹ * γ⁻¹)) + (lam⁻¹ - lam⁻¹ * γ⁻¹ * (u ⬝ᵥ (Pk *ᵥ u))) = 0 by
        rw [hscalar, zero_smul]
      have hγdef : u ⬝ᵥ (Pk *ᵥ u) = γ - lam := by
        simp [γ]
      rw [hγdef]
      field_simp
      ring
    rw [sub_eq_add_neg 1, add_assoc, hcoeff, add_zero]
  have hP_lhs : rlsCovMatrix lam R_Theta x (k + 1) *
      (rlsInfoMatrix lam R_Theta x (k + 1) * RHS) = RHS := by
    rw [← Matrix.mul_assoc, rlsCovMatrix_mul_rlsInfoMatrix hlam hR x (k + 1), Matrix.one_mul]
  rw [hmul, Matrix.mul_one] at hP_lhs
  exact hP_lhs

/-- Recursive update for the Matrix RLS minimizer in matrix multiplication form:
$\Theta_{k+1} = \Theta_k + (y_{k+1} - \Theta_k x_{k+1}) x_{k+1}^\mathrm{T} \mathcal{P}_{k+1}$. -/
theorem rlsBatchMinimizer_succ [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) :
    rlsBatchMinimizer lam R_Theta x y (k + 1) =
      rlsBatchMinimizer lam R_Theta x y k +
        vecMulVec (y (k + 1) - rlsBatchMinimizer lam R_Theta x y k *ᵥ x (k + 1)) (x (k + 1)) *
          rlsCovMatrix lam R_Theta x (k + 1) := by
  set Xk := rlsInfoMatrix lam R_Theta x k
  set Xk1 := rlsInfoMatrix lam R_Theta x (k + 1)
  set Pk1 := rlsCovMatrix lam R_Theta x (k + 1)
  set Yk := rlsCrossMatrix lam x y k
  set Tk := rlsBatchMinimizer lam R_Theta x y k
  set u := x (k + 1)
  set v := y (k + 1)
  have hTkX : Tk * Xk = Ykᵀ := rlsBatchMinimizer_mul_rlsInfoMatrix hlam hR x y k
  have hX1 : lam • Xk = Xk1 - vecMulVec u u :=
    eq_sub_of_add_eq (rlsInfoMatrix_succ lam R_Theta x k).symm
  have hY1 : (rlsCrossMatrix lam x y (k + 1))ᵀ = lam • Ykᵀ + vecMulVec v u := by
    rw [rlsCrossMatrix_succ, transpose_add, transpose_smul, transpose_vecMulVec]
  calc
    rlsBatchMinimizer lam R_Theta x y (k + 1)
      = (lam • Ykᵀ + vecMulVec v u) * Pk1 := by
        rw [rlsBatchMinimizer, ← rlsCovMatrix_def, hY1]
    _ = (Tk * (lam • Xk) + vecMulVec v u) * Pk1 := by
        rw [Matrix.mul_smul, hTkX]
    _ = (Tk * (Xk1 - vecMulVec u u) + vecMulVec v u) * Pk1 := by
        rw [hX1]
    _ = (Tk * Xk1 + (vecMulVec v u - vecMulVec (Tk *ᵥ u) u)) * Pk1 := by
        rw [Matrix.mul_sub, mul_vecMulVec]
        congr 1
        abel
    _ = Tk * (Xk1 * Pk1) + vecMulVec (v - Tk *ᵥ u) u * Pk1 := by
        have hsub : vecMulVec v u - vecMulVec (Tk *ᵥ u) u = vecMulVec (v - Tk *ᵥ u) u := by
          ext i j
          simp [vecMulVec_apply, sub_mul]
        rw [hsub, Matrix.add_mul, Matrix.mul_assoc]
    _ = Tk + vecMulVec (v - Tk *ᵥ u) u * Pk1 := by
        rw [rlsInfoMatrix_mul_rlsCovMatrix hlam hR x (k + 1), Matrix.mul_one]

/-- Outer-product form of the recursive Matrix RLS minimizer update:
$\Theta_{k+1} = \Theta_k +
\mathrm{vecMulVec}(y_{k+1} - \Theta_k x_{k+1}, \mathcal{P}_{k+1}^\mathrm{T} x_{k+1})$. -/
theorem rlsBatchMinimizer_succ_vecMulVec [Fintype nx] [DecidableEq nx] {lam : ℝ} (hlam : 0 < lam)
    {R_Theta : Matrix nx nx ℝ} (hR : R_Theta.PosDef) (x : ℕ → nx → ℝ) (y : ℕ → ny → ℝ) (k : ℕ) :
    rlsBatchMinimizer lam R_Theta x y (k + 1) =
      rlsBatchMinimizer lam R_Theta x y k +
        vecMulVec (y (k + 1) - rlsBatchMinimizer lam R_Theta x y k *ᵥ x (k + 1))
          ((rlsCovMatrix lam R_Theta x (k + 1))ᵀ *ᵥ x (k + 1)) := by
  rw [rlsBatchMinimizer_succ hlam hR x y k, vecMulVec_mul]

end MatrixRLS

/-! ### Section II-A: Dynamic Mode Approximation and DMAC Identification -/

section DMACIdentification

/-- Sampled continuous-time measurement $y_k \stackrel{\triangle}{=} y(k T_{\mathrm{s}})$. -/
def sampleSignal (T_s : ℝ) (y : ℝ → ny → ℝ) (k : ℕ) : ny → ℝ :=
  y ((k : ℝ) * T_s)

@[simp]
theorem sampleSignal_def (T_s : ℝ) (y : ℝ → ny → ℝ) (k : ℕ) :
    sampleSignal T_s y k = y ((k : ℝ) * T_s) := rfl

/-- Zero-order hold continuous-time control signal reconstructed from discrete-time inputs $u_k$
with sample period $T_{\mathrm{s}} > 0$. -/
def zeroOrderHold (T_s : ℝ) (u_d : ℕ → nu → ℝ) (t : ℝ) : nu → ℝ :=
  u_d ⌊t / T_s⌋₊

@[simp]
theorem zeroOrderHold_def (T_s : ℝ) (u_d : ℕ → nu → ℝ) (t : ℝ) :
    zeroOrderHold T_s u_d t = u_d ⌊t / T_s⌋₊ := rfl

/-- For sample time $T_{\mathrm{s}} > 0$, the zero-order hold signal satisfies $u(t) = u_k$ for all
$t \in [k T_{\mathrm{s}}, (k + 1) T_{\mathrm{s}})$. -/
theorem zeroOrderHold_eq_of_mem_Ico {T_s : ℝ} (hTs : 0 < T_s) (u_d : ℕ → nu → ℝ) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ico ((k : ℝ) * T_s) (((k + 1 : ℕ) : ℝ) * T_s)) :
    zeroOrderHold T_s u_d t = u_d k := by
  rcases ht with ⟨ht1, ht2⟩
  rw [zeroOrderHold]
  congr 1
  have hle : (k : ℝ) ≤ t / T_s := (le_div_iff₀ hTs).mpr ht1
  have hlt : t / T_s < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hTs]
    simpa [Nat.cast_add, Nat.cast_one] using ht2
  have hnonneg : 0 ≤ t / T_s := le_trans (Nat.cast_nonneg k) hle
  exact (Nat.floor_eq_iff hnonneg).mpr ⟨hle, hlt⟩

/-- The stacked DMAC regressor vector
$\phi_k = \begin{bmatrix} \xi_k \\ u_k \end{bmatrix} \in \mathbb{R}^{l_\xi + l_u}$. -/
def dmacRegressor (xi : nxi → ℝ) (u : nu → ℝ) : nxi ⊕ nu → ℝ :=
  Sum.elim xi u

@[simp]
theorem dmacRegressor_inl (xi : nxi → ℝ) (u : nu → ℝ) (i : nxi) :
    dmacRegressor xi u (Sum.inl i) = xi i := rfl

@[simp]
theorem dmacRegressor_inr (xi : nxi → ℝ) (u : nu → ℝ) (j : nu) :
    dmacRegressor xi u (Sum.inr j) = u j := rfl

/-- The horizontally concatenated DMAC parameter matrix
$\Theta = \begin{bmatrix} A & B \end{bmatrix} \in \mathbb{R}^{l_\xi \times (l_\xi + l_u)}$. -/
def dmacParamMatrix (A : Matrix nxi nxi ℝ) (B : Matrix nxi nu ℝ) : Matrix nxi (nxi ⊕ nu) ℝ :=
  Matrix.fromCols A B

/-- Extracts the state transition submatrix $A \in \mathbb{R}^{l_\xi \times l_\xi}$ from
$\Theta = \begin{bmatrix} A & B \end{bmatrix}$. -/
def extractA (Theta : Matrix nxi (nxi ⊕ nu) ℝ) : Matrix nxi nxi ℝ :=
  Theta.toCols₁

/-- Extracts the input submatrix $B \in \mathbb{R}^{l_\xi \times l_u}$ from
$\Theta = \begin{bmatrix} A & B \end{bmatrix}$. -/
def extractB (Theta : Matrix nxi (nxi ⊕ nu) ℝ) : Matrix nxi nu ℝ :=
  Theta.toCols₂

@[simp]
theorem extractA_dmacParamMatrix (A : Matrix nxi nxi ℝ) (B : Matrix nxi nu ℝ) :
    extractA (dmacParamMatrix A B) = A := rfl

@[simp]
theorem extractB_dmacParamMatrix (A : Matrix nxi nxi ℝ) (B : Matrix nxi nu ℝ) :
    extractB (dmacParamMatrix A B) = B := rfl

@[simp]
theorem dmacParamMatrix_extractA_extractB (Theta : Matrix nxi (nxi ⊕ nu) ℝ) :
    dmacParamMatrix (extractA Theta) (extractB Theta) = Theta :=
  Matrix.fromCols_toCols Theta

/-- Equivalence of the linear dynamic mode approximation $\xi_{k+1} = A \xi_k + B u_k$ and its
compact regressor form $\xi_{k+1} = \Theta \phi_k$. -/
theorem dmacParamMatrix_mulVec [Fintype nxi] [Fintype nu] (A : Matrix nxi nxi ℝ)
    (B : Matrix nxi nu ℝ) (xi : nxi → ℝ) (u : nu → ℝ) :
    dmacParamMatrix A B *ᵥ dmacRegressor xi u = A *ᵥ xi + B *ᵥ u :=
  Matrix.fromCols_mulVec_sumElim A B xi u

/-- The 1-indexed regressor sequence $i \mapsto \phi_{i-1} = \begin{bmatrix} \xi_{i-1} \\ u_{i-1}
\end{bmatrix}$ pairing regressor $\phi_{i-1}$ with next state $\xi_i$. -/
def dmacRegressorSeq (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (i : ℕ) : nxi ⊕ nu → ℝ :=
  dmacRegressor (xi (i - 1)) (u (i - 1))

@[simp]
theorem dmacRegressorSeq_succ (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    dmacRegressorSeq xi u (k + 1) = dmacRegressor (xi k) (u k) := rfl

/-- The DMAC identification cost function
$J_k(\Theta) = \sum_{i=1}^k \lambda^{k-i} \|\xi_i - \Theta \phi_{i-1}\|_2^2 +
\lambda^k \mathrm{tr}(\Theta R_\Theta \Theta^\mathrm{T})$. -/
def dmacCost [Fintype nxi] [Fintype nu] (lam : ℝ) (R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ)
    (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nxi (nxi ⊕ nu) ℝ) : ℝ :=
  rlsCost lam R_Theta (dmacRegressorSeq xi u) xi k Theta

theorem dmacCost_eq [Fintype nxi] [Fintype nu] (lam : ℝ)
    (R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ)
    (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nxi (nxi ⊕ nu) ℝ) :
    dmacCost lam R_Theta xi u k Theta =
      (∑ i ∈ Finset.Icc 1 k,
        lam ^ (k - i) * vecNormSq (xi i - Theta *ᵥ dmacRegressor (xi (i - 1)) (u (i - 1)))) +
      lam ^ k * (R_Theta * (Thetaᵀ * Theta)).trace := rfl

/-- The DMAC minimizer $\Theta_k = \arg\min_\Theta J_k(\Theta)$. -/
def dmacMinimizer [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu] (lam : ℝ)
    (R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ) (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    Matrix nxi (nxi ⊕ nu) ℝ :=
  rlsBatchMinimizer lam R_Theta (dmacRegressorSeq xi u) xi k

/-- The DMAC covariance matrix $\mathcal{P}_k$. -/
def dmacCovMatrix [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu] (lam : ℝ)
    (R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ) (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ :=
  rlsCovMatrix lam R_Theta (dmacRegressorSeq xi u) k

/-- The DMAC innovation scalar $\gamma_{k+1} = \lambda + \phi_k^\mathrm{T} \mathcal{P}_k \phi_k$. -/
def dmacGamma [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu] (lam : ℝ)
    (R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ) (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) : ℝ :=
  rlsGamma lam (dmacCovMatrix lam R_Theta xi u k) (dmacRegressor (xi k) (u k))

@[simp]
theorem dmacMinimizer_zero [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu] (lam : ℝ)
    (R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ) (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) :
    dmacMinimizer lam R_Theta xi u 0 = 0 :=
  rlsBatchMinimizer_zero lam R_Theta (dmacRegressorSeq xi u) xi

@[simp]
theorem dmacCovMatrix_zero [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu] (lam : ℝ)
    (R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ) (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) :
    dmacCovMatrix lam R_Theta xi u 0 = R_Theta⁻¹ :=
  rlsCovMatrix_zero lam R_Theta (dmacRegressorSeq xi u)

/-- Global optimality of the DMAC minimizer $\Theta_k$:
$J_k(\Theta_k) \le J_k(\Theta)$ for all $\Theta$. -/
theorem dmacCost_dmacMinimizer_le [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu]
    {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ} (hR : R_Theta.PosDef)
    (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nxi (nxi ⊕ nu) ℝ) :
    dmacCost lam R_Theta xi u k (dmacMinimizer lam R_Theta xi u k) ≤
      dmacCost lam R_Theta xi u k Theta :=
  rlsCost_rlsBatchMinimizer_le hlam hR (dmacRegressorSeq xi u) xi k Theta

/-- Strict uniqueness of the DMAC minimizer $\Theta_k$. -/
theorem isMinOn_dmacCost_iff [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu]
    {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ} (hR : R_Theta.PosDef)
    (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nxi (nxi ⊕ nu) ℝ) :
    (∀ T, dmacCost lam R_Theta xi u k Theta ≤ dmacCost lam R_Theta xi u k T) ↔
      Theta = dmacMinimizer lam R_Theta xi u k :=
  isMinOn_rlsCost_iff hlam hR (dmacRegressorSeq xi u) xi k Theta

/-- Recursive DMAC parameter update:
$\Theta_{k+1} = \Theta_k + (\xi_{k+1} - \Theta_k \phi_k) \phi_k^\mathrm{T} \mathcal{P}_{k+1}$. -/
theorem dmacMinimizer_succ [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu]
    {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ} (hR : R_Theta.PosDef)
    (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    dmacMinimizer lam R_Theta xi u (k + 1) =
      dmacMinimizer lam R_Theta xi u k +
        vecMulVec (xi (k + 1) - dmacMinimizer lam R_Theta xi u k *ᵥ dmacRegressor (xi k) (u k))
          (dmacRegressor (xi k) (u k)) * dmacCovMatrix lam R_Theta xi u (k + 1) :=
  rlsBatchMinimizer_succ hlam hR (dmacRegressorSeq xi u) xi k

/-- Recursive DMAC covariance update:
$\mathcal{P}_{k+1} = \lambda^{-1} \mathcal{P}_k -
\lambda^{-1} \gamma_{k+1}^{-1} \mathcal{P}_k \phi_k \phi_k^\mathrm{T} \mathcal{P}_k$. -/
theorem dmacCovMatrix_succ [Fintype nxi] [Fintype nu] [DecidableEq nxi] [DecidableEq nu]
    {lam : ℝ} (hlam : 0 < lam) {R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ} (hR : R_Theta.PosDef)
    (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    dmacCovMatrix lam R_Theta xi u (k + 1) =
      lam⁻¹ • dmacCovMatrix lam R_Theta xi u k -
        (lam⁻¹ * (dmacGamma lam R_Theta xi u k)⁻¹) •
          (dmacCovMatrix lam R_Theta xi u k *
            vecMulVec (dmacRegressor (xi k) (u k)) (dmacRegressor (xi k) (u k)) *
            dmacCovMatrix lam R_Theta xi u k) :=
  rlsCovMatrix_succ hlam hR (dmacRegressorSeq xi u) k

/-- The literal constant-$k$ summand cost printed in Equation `\eqref{eq:J_k_def}`:
$\sum_{i=0}^k \lambda^{k-i} \|\xi_k - \Theta \phi_{k-1}\|_2^2 +
\lambda^k \mathrm{tr}(R_\Theta \Theta^\mathrm{T} \Theta)$, where the summand uses fixed index $k$
instead of the running index $i$. -/
def dmacLiteralTypoCost [Fintype nxi] [Fintype nu] (lam : ℝ)
    (R_Theta : Matrix (nxi ⊕ nu) (nxi ⊕ nu) ℝ)
    (xi : ℕ → nxi → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nxi (nxi ⊕ nu) ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k + 1),
    lam ^ (k - i) * vecNormSq (xi k - Theta *ᵥ dmacRegressor (xi (k - 1)) (u (k - 1)))) +
    lam ^ k * (R_Theta * (Thetaᵀ * Theta)).trace

/-- Counterexample demonstrating that under the literal constant-$k$ summand of Equation
`\eqref{eq:J_k_def}`, the unique global minimizer at $k = 2$ does not coincide with the recursive
DMAC estimator of Proposition II.1. -/
theorem dmacMinimizer_ne_literalTypoMinimizer :
    ∃ (xi : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ),
      (∀ Theta, dmacLiteralTypoCost 1 1 xi u 2 0 ≤ dmacLiteralTypoCost 1 1 xi u 2 Theta) ∧
        (∀ Theta, dmacLiteralTypoCost 1 1 xi u 2 Theta = dmacLiteralTypoCost 1 1 xi u 2 0 ↔
          Theta = 0) ∧
        dmacMinimizer 1 1 xi u 2 ≠ 0 := by
  let xi : ℕ → Fin 1 → ℝ := fun k => if k ≤ 1 then ![1] else 0
  let u : ℕ → Fin 1 → ℝ := fun _ => 0
  have h0 : dmacLiteralTypoCost 1 1 xi u 2 0 = 0 := by
    simp [dmacLiteralTypoCost, xi]
  refine ⟨xi, u, ?_, ?_, ?_⟩
  · intro Theta
    rw [h0]
    refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) ?_
    · rw [one_pow, one_mul]
      exact vecNormSq_nonneg _
    · rw [one_pow, one_mul, Matrix.one_mul, ← frobNormSq_eq_trace_transpose_mul]
      exact frobNormSq_nonneg Theta
  · intro Theta
    rw [h0]
    constructor
    · intro h
      have hnonneg1 :
          0 ≤ ∑ i ∈ Finset.range (2 + 1),
            (1 : ℝ) ^ (2 - i) * vecNormSq (xi 2 - Theta *ᵥ dmacRegressor (xi 1) (u 1)) :=
        Finset.sum_nonneg fun i _ => by
          rw [one_pow, one_mul]
          exact vecNormSq_nonneg _
      have hnonneg2 : 0 ≤ (1 : ℝ) ^ 2 * ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
          (Thetaᵀ * Theta)).trace := by
        rw [one_pow, one_mul, Matrix.one_mul, ← frobNormSq_eq_trace_transpose_mul]
        exact frobNormSq_nonneg Theta
      have hcost :
          (∑ i ∈ Finset.range (2 + 1),
            (1 : ℝ) ^ (2 - i) * vecNormSq (xi 2 - Theta *ᵥ dmacRegressor (xi 1) (u 1))) +
          (1 : ℝ) ^ 2 * ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
            (Thetaᵀ * Theta)).trace = 0 := h
      have h2 : (1 : ℝ) ^ 2 * ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
          (Thetaᵀ * Theta)).trace = 0 := by
        linarith
      have htr : (Thetaᵀ * Theta).trace = 0 := by
        simpa using h2
      rwa [← frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_zero_iff] at htr
    · rintro rfl
      exact h0
  · intro hmin
    have hY := rlsBatchMinimizer_mul_rlsInfoMatrix (lam := 1) zero_lt_one
      (R_Theta := (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) PosDef.one
      (dmacRegressorSeq xi u) xi 2
    change dmacMinimizer 1 1 xi u 2 = 0 at hmin
    rw [dmacMinimizer] at hmin
    rw [hmin, Matrix.zero_mul] at hY
    have hentry : (0 : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 0 (Sum.inl 0) =
        (rlsCrossMatrix 1 (dmacRegressorSeq xi u) xi 2)ᵀ 0 (Sum.inl 0) :=
      congrFun (congrFun hY 0) (Sum.inl 0)
    have hIcc : Finset.Icc 1 2 = {1, 2} := rfl
    norm_num [rlsCrossMatrix, hIcc, dmacRegressorSeq, dmacRegressor, vecMulVec_apply,
      xi, u] at hentry

end DMACIdentification

/-! ### Section II-B: Connection with Dynamic Mode Decomposition (DMDc) -/

section DMDEquivalence

/-- The state snapshot matrix $X_k = \begin{bmatrix} x_0 & x_1 & \cdots & x_{k-1} \end{bmatrix}
\in \mathbb{R}^{l_x \times k}$ whose $j$-th column ($j \in \{0, \dots, k-1\}$) is the state vector
$x_j$. -/
def stateSnapshotMatrix (x : ℕ → nx → ℝ) (k : ℕ) : Matrix nx (Fin k) ℝ :=
  fun r j => x j.val r

/-- The shifted next-state snapshot matrix
$X_{k+1} = \begin{bmatrix} x_1 & x_2 & \cdots & x_k \end{bmatrix} \in \mathbb{R}^{l_x \times k}$
whose $j$-th column ($j \in \{0, \dots, k-1\}$) is the next state vector $x_{j+1}$. -/
def nextStateSnapshotMatrix (x : ℕ → nx → ℝ) (k : ℕ) : Matrix nx (Fin k) ℝ :=
  fun r j => x (j.val + 1) r

/-- The input snapshot matrix $U_k = \begin{bmatrix} u_0 & u_1 & \cdots & u_{k-1} \end{bmatrix}
\in \mathbb{R}^{l_u \times k}$ whose $j$-th column ($j \in \{0, \dots, k-1\}$) is the control input
$u_j$. -/
def inputSnapshotMatrix (u : ℕ → nu → ℝ) (k : ℕ) : Matrix nu (Fin k) ℝ :=
  fun r j => u j.val r

/-- The stacked DMDc regressor snapshot matrix
$\mathcal{X}_k = \begin{bmatrix} X_k \\ U_k \end{bmatrix} \in \mathbb{R}^{(l_x + l_u) \times k}$. -/
def dmdSnapshotRegressor (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    Matrix (nx ⊕ nu) (Fin k) ℝ :=
  Matrix.fromRows (stateSnapshotMatrix x k) (inputSnapshotMatrix u k)

/-- Block multiplication identity $\Theta \mathcal{X}_k = A X_k + B U_k$ connecting the separated
DMDc state-input equation and its stacked regressor matrix form. -/
theorem dmacParamMatrix_mul_dmdSnapshotRegressor [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    dmacParamMatrix A B * dmdSnapshotRegressor x u k =
      A * stateSnapshotMatrix x k + B * inputSnapshotMatrix u k :=
  Matrix.fromCols_mul_fromRows A B (stateSnapshotMatrix x k) (inputSnapshotMatrix u k)

/-- Column-wise evaluation of the DMDc prediction residual $X_{k+1} - \Theta \mathcal{X}_k$:
its $j$-th column equals $x_{j+1} - \Theta \chi_j$ where $\chi_j = \begin{bmatrix} x_j \\ u_j
\end{bmatrix}$. -/
theorem nextStateSnapshot_sub_apply [Fintype nx] [Fintype nu]
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ)
    (Theta : Matrix nx (nx ⊕ nu) ℝ) (r : nx) (j : Fin k) :
    (nextStateSnapshotMatrix x k - Theta * dmdSnapshotRegressor x u k) r j =
      (x (j.val + 1) - Theta *ᵥ dmacRegressor (x j.val) (u j.val)) r := by
  simp only [Matrix.sub_apply, nextStateSnapshotMatrix, Matrix.mul_apply, dmdSnapshotRegressor,
    Pi.sub_apply, mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s with s | s <;> rfl

/-- The regularized DMDc cost function
$J_{\mathrm{dmd}, k}(\Theta) = \|X_{k+1} - \Theta \mathcal{X}_k\|_{\mathrm{F}}^2 +
\mathrm{tr}(R_\Theta \Theta^\mathrm{T} \Theta)$. -/
def dmdCost [Fintype nx] [Fintype nu] (R_Theta : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nx (nx ⊕ nu) ℝ) : ℝ :=
  frobNormSq (nextStateSnapshotMatrix x k - Theta * dmdSnapshotRegressor x u k) +
    (R_Theta * (Thetaᵀ * Theta)).trace

@[simp]
theorem dmdCost_def [Fintype nx] [Fintype nu] (R_Theta : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nx (nx ⊕ nu) ℝ) :
    dmdCost R_Theta x u k Theta =
      frobNormSq (nextStateSnapshotMatrix x k - Theta * dmdSnapshotRegressor x u k) +
        (R_Theta * (Thetaᵀ * Theta)).trace := rfl

/-- Decomposition of the squared Frobenius norm $\|X_{k+1} - \Theta \mathcal{X}_k\|_{\mathrm{F}}^2$
into the sum of squared Euclidean norms of the $k$ snapshot residual columns indexed over
$\mathrm{Fin}\ k$:
$\|X_{k+1} - \Theta \mathcal{X}_k\|_{\mathrm{F}}^2 =
\sum_{j=0}^{k-1} \|x_{j+1} - \Theta \chi_j\|_2^2$. -/
theorem frobNormSq_nextStateSnapshot_sub_eq_sum_fin [Fintype nx] [Fintype nu]
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ)
    (Theta : Matrix nx (nx ⊕ nu) ℝ) :
    frobNormSq (nextStateSnapshotMatrix x k - Theta * dmdSnapshotRegressor x u k) =
      ∑ j : Fin k, vecNormSq (x (j.val + 1) - Theta *ᵥ dmacRegressor (x j.val) (u j.val)) := by
  rw [frobNormSq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecNormSq_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [nextStateSnapshot_sub_apply]

/-- Decomposition of $\|X_{k+1} - \Theta \mathcal{X}_k\|_{\mathrm{F}}^2$ into the 1-indexed sum
$\sum_{i=1}^k \|x_i - \Theta \chi_{i-1}\|_2^2$. -/
theorem frobNormSq_nextStateSnapshot_sub [Fintype nx] [Fintype nu]
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ)
    (Theta : Matrix nx (nx ⊕ nu) ℝ) :
    frobNormSq (nextStateSnapshotMatrix x k - Theta * dmdSnapshotRegressor x u k) =
      ∑ i ∈ Finset.Icc 1 k,
        vecNormSq (x i - Theta *ᵥ dmacRegressor (x (i - 1)) (u (i - 1))) := by
  rw [frobNormSq_nextStateSnapshot_sub_eq_sum_fin]
  refine Finset.sum_bij (fun (j : Fin k) _ => j.val + 1) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j.val, Nat.succ_le_of_lt j.isLt⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    refine ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hi1⟩
  · intro j _
    simp

/-- Exact equivalence between the DMAC identification cost $J_k(\Theta)$ at forgetting factor
$\lambda = 1$ and the regularized DMDc cost $J_{\mathrm{dmd}, k}(\Theta)$. -/
theorem dmacCost_one_eq_dmdCost [Fintype nx] [Fintype nu]
    (R_Theta : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nx (nx ⊕ nu) ℝ) :
    dmacCost 1 R_Theta x u k Theta = dmdCost R_Theta x u k Theta := by
  simp only [dmacCost_eq, dmdCost_def, one_pow, one_mul, frobNormSq_nextStateSnapshot_sub]

/-- At forgetting factor $\lambda = 1$ and for positive definite $R_\Theta$, the recursive DMAC
minimizer $\Theta_k$ is the unique global minimizer of the regularized DMDc objective
$J_{\mathrm{dmd}, k}$. -/
theorem isMinOn_dmdCost_iff [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu]
    {R_Theta : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hR : R_Theta.PosDef)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (Theta : Matrix nx (nx ⊕ nu) ℝ) :
    (∀ T, dmdCost R_Theta x u k Theta ≤ dmdCost R_Theta x u k T) ↔
      Theta = dmacMinimizer 1 R_Theta x u k := by
  simp only [← dmacCost_one_eq_dmdCost]
  exact isMinOn_dmacCost_iff zero_lt_one hR x u k Theta

end DMDEquivalence

end Papers.arxiv_2505_11844
