module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Problem Setup, Algorithms, Assumptions, and Properties (`arXiv:2508.08658`)

Formalizes the decentralized online resource allocation framework of Sections 2–5 of
Runhua Wang, Qing Ling, Hoi-To Wai, and Zhi Tian, *Byzantine-Resilient Decentralized Online
Resource Allocation* (`arXiv:2508.08658`), using canonical carriers (`EuclideanSpace ℝ (Fin d)`,
`SimpleGraph`, `Matrix.doublyStochastic`, `Matrix.rowStochastic`, `Matrix.Norms.L2Operator`,
`Matrix.Norms.Frobenius`, and `Optimization.metricProj`).

## Main declarations

- `Gtilde`, `Gbenign`: time-varying local coupling constraint functions `\widetilde{G}_i^t` and
  `G_i^t`.
- `alg1PrimalDual`, `alg1Primal`, `alg1Dual`, `alg1DualHalf`: Algorithm 1 (attack-free).
- `alg2PrimalDual`, `alg2Primal`, `alg2Dual`, `alg2DualHalf`: Algorithm 2 (Byzantine-resilient).
- `PropertyOne`, `PropertyTwo`: contraction and norm-boundedness properties of robust aggregation
  rules.
- `AssumptionOne`, `AssumptionTwo`, `skewness`: regularity, graph connectivity, spectral
  contraction constants `\widetilde{\kappa}`, `\kappa`, and weight skewness `\chi`.
- `IsInstOptimal`, `dynamicRegret`, `constraintViolation`: instantaneous benchmarks and
  performance metrics (`\widetilde{R}_{\mathcal{M}}^T`, `R_{\mathcal{H}}^T`,
  `\widetilde{V}_{\mathcal{M}}^T`, `V_{\mathcal{H}}^T`).
- `primalStep_isMinOn`, `dualMat`, `frobNorm_center_dualMat_sq`,
  `frobNorm_mul_le_l2OpNorm_mul_frobenius`: primal optimality and matrix consensus lemmas.

## Source correspondence

- `main.tex`: Section 2 (`\label{sec 2}`), Section 3
  (`\label{sec 3}`, `\label{alg1}`), Section 4 (`\label{sec 4}`, `\label{d1}`, `\label{d2}`,
  `\label{alg2}`), and Section 5 (`\label{a1}`, `\label{a3}`, `\label{sec 5}`).

-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Matrix Norms and Consensus Matrix Helpers -/

section MatrixHelpers

/-- Euclidean `ℓ²` operator norm on `Matrix m n ℝ`, fixing `Matrix.Norms.L2Operator`. -/
noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Definitional unfolding of `l2OpNorm`. -/
theorem l2OpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    l2OpNorm A = @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := rfl

/-- `l2OpNorm A` is always nonnegative. -/
theorem l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ l2OpNorm A := by
  rw [l2OpNorm_def]
  open scoped Matrix.Norms.L2Operator in exact norm_nonneg A

/-- Frobenius norm on `Matrix m n ℝ`, fixing `Matrix.Norms.Frobenius`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A

/-- Definitional unfolding of `frobNorm`. -/
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := rfl

/-- `frobNorm A` is always nonnegative. -/
theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : 0 ≤ frobNorm A := by
  rw [frobNorm_def]
  open scoped Matrix.Norms.Frobenius in exact norm_nonneg A

/-- All-ones matrix `1 * 1ᵀ` of dimension `m × n`. -/
def onesMat (m n : Type*) : Matrix m n ℝ := Matrix.of fun _ _ ↦ 1

/-- Normalized averaging matrix `n⁻¹ • (1 * 1ᵀ)` on index type `n`. -/
noncomputable def avgMat (n : Type*) [Fintype n] : Matrix n n ℝ :=
  ((Fintype.card n : ℝ)⁻¹) • onesMat n n

/-- Entry evaluation of `onesMat`. -/
@[simp] theorem onesMat_apply {m n : Type*} (i : m) (j : n) : onesMat m n i j = 1 := rfl

/-- Entry evaluation of `avgMat`. -/
@[simp] theorem avgMat_apply {n : Type*} [Fintype n] (i j : n) :
    avgMat n i j = (Fintype.card n : ℝ)⁻¹ := by
  simp [avgMat]

/-- Matrix representation `Λ : Matrix n (Fin d) ℝ` of a family of `d`-dimensional vectors. -/
def dualMat {n : Type*} {d : ℕ} (x : n → EuclideanSpace ℝ (Fin d)) : Matrix n (Fin d) ℝ :=
  Matrix.of fun i k ↦ (x i).ofLp k

/-- Entry evaluation of `dualMat`. -/
@[simp] theorem dualMat_apply {n : Type*} {d : ℕ} (x : n → EuclideanSpace ℝ (Fin d))
    (i : n) (k : Fin d) : dualMat x i k = (x i).ofLp k := rfl

/-- Average vector `(Fintype.card n)⁻¹ • ∑ i, x i` over index type `n`. -/
noncomputable def avgVec {n : Type*} [Fintype n] {d : ℕ}
    (x : n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((Fintype.card n : ℝ)⁻¹) • ∑ i : n, x i

/-- Definitional formula for `avgVec`. -/
theorem avgVec_def {n : Type*} [Fintype n] {d : ℕ}
    (x : n → EuclideanSpace ℝ (Fin d)) :
    avgVec x = ((Fintype.card n : ℝ)⁻¹) • ∑ i : n, x i := rfl

/-- Squared Frobenius norm of `dualMat x` equals the sum of squared vector norms. -/
theorem frobNorm_dualMat_sq {n : Type*} [Fintype n] {d : ℕ}
    (x : n → EuclideanSpace ℝ (Fin d)) :
    frobNorm (dualMat x) ^ 2 = ∑ i : n, ‖x i‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  change ‖dualMat x‖ ^ 2 = ∑ i : n, ‖x i‖ ^ 2
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [sq, Real.norm_eq_abs]

/-- `avgMat n * dualMat x` equals `dualMat (fun _ ↦ avgVec x)`. -/
theorem avgMat_mul_dualMat {n : Type*} [Fintype n] {d : ℕ}
    (x : n → EuclideanSpace ℝ (Fin d)) :
    avgMat n * dualMat x = dualMat (fun _ ↦ avgVec x) := by
  ext i k
  simp [Matrix.mul_apply, avgMat_apply, dualMat_apply, avgVec, Finset.mul_sum]

/-- `W * dualMat x` equals `dualMat (fun i ↦ ∑ j, W i j • x j)`. -/
theorem mul_dualMat {m n : Type*} [Fintype n] {d : ℕ}
    (W : Matrix m n ℝ) (x : n → EuclideanSpace ℝ (Fin d)) :
    W * dualMat x = dualMat (fun i ↦ ∑ j : n, W i j • x j) := by
  ext i k
  simp [Matrix.mul_apply, dualMat_apply]

/-- Subtraction distributes over `dualMat`. -/
theorem dualMat_sub {n : Type*} {d : ℕ} (x y : n → EuclideanSpace ℝ (Fin d)) :
    dualMat (fun i ↦ x i - y i) = dualMat x - dualMat y := by
  ext i k; simp [dualMat_apply]

/-- Addition distributes over `dualMat`. -/
theorem dualMat_add {n : Type*} {d : ℕ} (x y : n → EuclideanSpace ℝ (Fin d)) :
    dualMat (fun i ↦ x i + y i) = dualMat x + dualMat y := by
  ext i k; simp [dualMat_apply]

/-- Scalar multiplication distributes over `dualMat`. -/
theorem dualMat_smul {n : Type*} {d : ℕ} (c : ℝ) (x : n → EuclideanSpace ℝ (Fin d)) :
    dualMat (fun i ↦ c • x i) = c • dualMat x := by
  ext i k; simp [dualMat_apply]

/-- Consensus error `‖Λ - (1/n) 1 1ᵀ Λ‖_F^2` equals `∑ i, ‖x i - avgVec x‖^2`. -/
theorem frobNorm_center_dualMat_sq {n : Type*} [Fintype n] {d : ℕ}
    (x : n → EuclideanSpace ℝ (Fin d)) :
    frobNorm (dualMat x - avgMat n * dualMat x) ^ 2 = ∑ i : n, ‖x i - avgVec x‖ ^ 2 := by
  rw [avgMat_mul_dualMat, ← dualMat_sub, frobNorm_dualMat_sq]

/-- Submultiplicativity `‖A * B‖_F ≤ ‖A‖_op * ‖B‖_F` between Frobenius and `ℓ²` operator norm. -/
theorem frobNorm_mul_le_l2OpNorm_mul_frobNorm {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    frobNorm (A * B) ≤ l2OpNorm A * frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  change ‖A * B‖ ≤ l2OpNorm A * ‖B‖
  have hop0 : 0 ≤ l2OpNorm A := l2OpNorm_nonneg A
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hop0 (norm_nonneg _))).mp ?_
  have hsq (M : Matrix m p ℝ) : ‖M‖ ^ 2 = ∑ k : p, ∑ i : m, (M i k) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul,
      RCLike.re_to_real, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsqB : ‖B‖ ^ 2 = ∑ k : p, ∑ j : n, (B j k) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul,
      RCLike.re_to_real, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [mul_pow, hsq (A * B), hsqB, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let col : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm (fun j ↦ B j k)
  have hmul :
      ∑ i : m, ((A * B) i k) ^ 2 =
        ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ col)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [col, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hcol : ∑ j : n, (B j k) ^ 2 = ‖col‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [col]
  rw [hmul, hcol]
  open scoped Matrix.Norms.L2Operator in
  have hvec := A.l2_opNorm_mulVec col
  have hsq_le : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ col)‖ ^ 2 ≤ (l2OpNorm A * ‖col‖) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hvec hvec (norm_nonneg _) (mul_nonneg hop0 (norm_nonneg _))
  simpa [mul_pow] using hsq_le

/-- `ℓ²` operator norm is bounded above by the Frobenius norm (`‖A‖_op ≤ ‖A‖_F`). -/
theorem l2OpNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : l2OpNorm A ≤ frobNorm A := by
  have hop0 : 0 ≤ l2OpNorm A := l2OpNorm_nonneg A
  have hf0 : 0 ≤ frobNorm A := frobNorm_nonneg A
  rw [l2OpNorm_def]
  open scoped Matrix.Norms.L2Operator in
  change ‖A‖ ≤ frobNorm A
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hf0 fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf0 (norm_nonneg _))).mp ?_
  have hf_sq : frobNorm A ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    change ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ^ 2 ≤ (frobNorm A * ‖x‖) ^ 2
  rw [mul_pow, hf_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)

/-- Submultiplicativity of Frobenius norm: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_F`. -/
theorem frobNorm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  classical
  exact (frobNorm_mul_le_l2OpNorm_mul_frobNorm A B).trans
    (mul_le_mul_of_nonneg_right (l2OpNorm_le_frobNorm A) (frobNorm_nonneg B))

/-- Squared submultiplicativity `‖A * B‖_F^2 ≤ ‖A‖_op^2 * ‖B‖_F^2`. -/
theorem frobNorm_mul_sq_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    frobNorm (A * B) ^ 2 ≤ l2OpNorm A ^ 2 * frobNorm B ^ 2 := by
  have h := frobNorm_mul_le_l2OpNorm_mul_frobNorm A B
  have hop : 0 ≤ l2OpNorm A := l2OpNorm_nonneg A
  have hf : 0 ≤ frobNorm B := frobNorm_nonneg B
  rw [← mul_pow]
  exact pow_le_pow_left₀ (frobNorm_nonneg _) h 2

/-- Idempotence of the averaging matrix: `avgMat n * avgMat n = avgMat n` for nonempty `n`. -/
theorem avgMat_mul_self {n : Type*} [Fintype n] [Nonempty n] :
    avgMat n * avgMat n = avgMat n := by
  ext i j
  have hc : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.mul_apply, avgMat_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hc]

/-- Frobenius norm squared of `avgMat n` equals `1` for nonempty `n`. -/
theorem frobNorm_avgMat_sq {n : Type*} [Fintype n] [Nonempty n] :
    frobNorm (avgMat n) ^ 2 = 1 := by
  open scoped Matrix.Norms.Frobenius in
  change ‖avgMat n‖ ^ 2 = 1
  have hc : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
  simp only [avgMat_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hc]

/-- Row-stochastic averaging preserves `avgMat`: `W * avgMat n = avgMat n`. -/
theorem mul_avgMat_of_rowStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W ∈ Matrix.rowStochastic ℝ n) :
    W * avgMat n = avgMat n := by
  ext i j
  simp only [Matrix.mul_apply, avgMat_apply, ← Finset.sum_mul,
    Matrix.sum_row_of_mem_rowStochastic hW i, one_mul]

/-- Column-stochastic averaging preserves `avgMat`: `avgMat n * W = avgMat n`. -/
theorem avgMat_mul_of_colStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W ∈ Matrix.colStochastic ℝ n) :
    avgMat n * W = avgMat n := by
  ext i j
  simp only [Matrix.mul_apply, avgMat_apply, ← Finset.mul_sum,
    Matrix.sum_col_of_mem_colStochastic hW j, mul_one]

/-- Doubly stochastic averaging preserves `avgMat` on the left. -/
theorem avgMat_mul_of_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W ∈ doublyStochastic ℝ n) :
    avgMat n * W = avgMat n :=
  avgMat_mul_of_colStochastic
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hW).2

/-- Doubly stochastic averaging preserves `avgMat` on the right. -/
theorem mul_avgMat_of_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W ∈ doublyStochastic ℝ n) :
    W * avgMat n = avgMat n :=
  mul_avgMat_of_rowStochastic
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hW).1

/-- Skewness `\chi = H⁻¹ ‖Eᵀ 1 - 1‖²` measuring deviation from column stochasticity. -/
noncomputable def skewness {V : Type*} (H : Finset V) (E : Matrix ↥H ↥H ℝ) : ℝ :=
  ((H.card : ℝ)⁻¹) * ∑ j : ↥H, ((∑ i : ↥H, E i j) - 1) ^ 2

/-- Definitional formula for `skewness`. -/
theorem skewness_def {V : Type*} (H : Finset V) (E : Matrix ↥H ↥H ℝ) :
    skewness H E = ((H.card : ℝ)⁻¹) * ∑ j : ↥H, ((∑ i : ↥H, E i j) - 1) ^ 2 := rfl

/-- Skewness is always nonnegative. -/
theorem skewness_nonneg {V : Type*} (H : Finset V) (E : Matrix ↥H ↥H ℝ) :
    0 ≤ skewness H E := by
  unfold skewness
  positivity

end MatrixHelpers

/-! ### 2. Problem Formulation and Algorithms 1–2 -/

section ProblemAndAlgorithms

/-- Local coupling constraint `\widetilde{G}_i^t(P) = (1/M)(P - D^t)` for all agents. -/
noncomputable def Gtilde (V : Type*) [Fintype V] {d : ℕ}
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (P : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((Fintype.card V : ℝ)⁻¹) • (P - D t)

/-- Definitional formula for `Gtilde`. -/
theorem Gtilde_def (V : Type*) [Fintype V] {d : ℕ}
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (P : EuclideanSpace ℝ (Fin d)) :
    Gtilde V D t P = ((Fintype.card V : ℝ)⁻¹) • (P - D t) := rfl

/-- Benign local coupling constraint `G_i^t(P) = (1/H)(P - D^t)`. -/
noncomputable def Gbenign {V : Type*} (H : Finset V) {d : ℕ}
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (P : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((H.card : ℝ)⁻¹) • (P - D t)

/-- Definitional formula for `Gbenign`. -/
theorem Gbenign_def {V : Type*} (H : Finset V) {d : ℕ}
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (P : EuclideanSpace ℝ (Fin d)) :
    Gbenign H D t P = ((H.card : ℝ)⁻¹) • (P - D t) := rfl

/-- Exact scaling relation `\widetilde{G}_i^t(P) = (H / M) G_i^t(P)` for `0 < H`. -/
theorem Gtilde_eq_smul_Gbenign {V : Type*} [Fintype V] {H : Finset V} (hH : H.Nonempty)
    {d : ℕ} (D : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (P : EuclideanSpace ℝ (Fin d)) :
    Gtilde V D t P = ((H.card : ℝ) / (Fintype.card V : ℝ)) • Gbenign H D t P := by
  have hHpos : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.card_pos.ne'
  have hscalar : (H.card : ℝ) / (Fintype.card V : ℝ) * (H.card : ℝ)⁻¹ = (Fintype.card V : ℝ)⁻¹ := by
    field_simp [hHpos]
  rw [Gtilde_def, Gbenign_def, smul_smul, hscalar]

/-- Difference of `Gtilde` cancels the demand vector `D^t`. -/
theorem Gtilde_sub_Gtilde (V : Type*) [Fintype V] {d : ℕ}
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (P Q : EuclideanSpace ℝ (Fin d)) :
    Gtilde V D t P - Gtilde V D t Q = ((Fintype.card V : ℝ)⁻¹) • (P - Q) := by
  simp [Gtilde_def, smul_sub]

/-- Difference of `Gbenign` cancels the demand vector `D^t`. -/
theorem Gbenign_sub_Gbenign {V : Type*} (H : Finset V) {d : ℕ}
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (P Q : EuclideanSpace ℝ (Fin d)) :
    Gbenign H D t P - Gbenign H D t Q = ((H.card : ℝ)⁻¹) • (P - Q) := by
  simp [Gbenign_def, smul_sub]

/-- Primal surrogate objective `L_i^t(P) = ⟨P - P_i^t, ∇ C_i^t(P_i^t) + λ_i^t / M⟩ +
‖P - P_i^t‖² / (2α)`. -/
noncomputable def primalSurrogate {d : ℕ} (M : ℕ) (α : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) (P0 lam P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪P - P0, gradient C P0 + ((M : ℝ)⁻¹) • lam⟫_ℝ + (2 * α)⁻¹ * ‖P - P0‖ ^ 2

/-- Definitional formula for `primalSurrogate`. -/
theorem primalSurrogate_def {d : ℕ} (M : ℕ) (α : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) (P0 lam P : EuclideanSpace ℝ (Fin d)) :
    primalSurrogate M α C P0 lam P =
      ⟪P - P0, gradient C P0 + ((M : ℝ)⁻¹) • lam⟫_ℝ + (2 * α)⁻¹ * ‖P - P0‖ ^ 2 := rfl

/-- One primal update step `argmin_{P ∈ Ω_i} L_i^t(P)`, realized via `Optimization.metricProj`. -/
noncomputable def primalStep {d : ℕ} (M : ℕ) (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → ℝ) (P0 lam : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Optimization.metricProj Ω (P0 - α • (gradient C P0 + ((M : ℝ)⁻¹) • lam))

/-- Definitional formula for `primalStep`. -/
theorem primalStep_def {d : ℕ} (M : ℕ) (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → ℝ) (P0 lam : EuclideanSpace ℝ (Fin d)) :
    primalStep M α Ω C P0 lam =
      Optimization.metricProj Ω (P0 - α • (gradient C P0 + ((M : ℝ)⁻¹) • lam)) := rfl

/-- The primal update lies in `Ω` whenever `Ω` is nonempty, closed, and convex. -/
theorem primalStep_mem {d : ℕ} {M : ℕ} {α : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) (P0 lam : EuclideanSpace ℝ (Fin d)) :
    primalStep M α Ω C P0 lam ∈ Ω :=
  Optimization.metricProj_mem hne hclosed hconv _

/-- Strong convexity optimality inequality for `primalStep` (corresponding to `\label{proof-t2-2}`
and `\label{proof-t1-2}`): for `0 < α` and nonempty closed convex `Ω`, `primalStep` minimizes
`primalSurrogate` on `Ω` with the quadratic gap `(2α)⁻¹ ‖P - P⁺‖²`. -/
theorem primalSurrogate_add_le {d : ℕ} {M : ℕ} {α : ℝ} (hα : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (C : EuclideanSpace ℝ (Fin d) → ℝ)
    (P0 lam : EuclideanSpace ℝ (Fin d)) {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Ω) :
    primalSurrogate M α C P0 lam (primalStep M α Ω C P0 lam) +
        (2 * α)⁻¹ * ‖P - primalStep M α Ω C P0 lam‖ ^ 2 ≤
      primalSurrogate M α C P0 lam P := by
  let g : EuclideanSpace ℝ (Fin d) := gradient C P0 + ((M : ℝ)⁻¹) • lam
  let Q : EuclideanSpace ℝ (Fin d) := primalStep M α Ω C P0 lam
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (P0 - α • g) hP
  change ⟪(P0 - α • g) - Q, P - Q⟫_ℝ ≤ 0 at hvi
  have hsplit : (P0 - α • g) - Q = -(Q - P0) - α • g := by abel
  rw [hsplit, inner_sub_left, inner_neg_left, inner_smul_left] at hvi
  simp only [RCLike.conj_to_real] at hvi
  have hnorm_sq :
      ‖P - P0‖ ^ 2 = ‖P - Q‖ ^ 2 + ‖Q - P0‖ ^ 2 + 2 * ⟪Q - P0, P - Q⟫_ℝ := by
    have hdiff : P - P0 = (P - Q) + (Q - P0) := by abel
    rw [hdiff, norm_add_sq_real, real_inner_comm (P - Q) (Q - P0)]
    ring
  have hlin : ⟪P - P0, g⟫_ℝ = ⟪Q - P0, g⟫_ℝ + ⟪P - Q, g⟫_ℝ := by
    rw [show P - P0 = (Q - P0) + (P - Q) by abel, inner_add_left]
  have hinner_g : α * ⟪P - Q, g⟫_ℝ ≥ -⟪Q - P0, P - Q⟫_ℝ := by
    rw [real_inner_comm g (P - Q)]
    linarith
  have hdiv : -(α⁻¹) * ⟪Q - P0, P - Q⟫_ℝ ≤ ⟪P - Q, g⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hinner_g (inv_pos.mpr hα).le
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h1
    linarith
  dsimp only [primalSurrogate, g, Q] at hnorm_sq hlin hdiv ⊢
  have h2α : (2 * α)⁻¹ * (2 * ⟪Q - P0, P - Q⟫_ℝ) = α⁻¹ * ⟪Q - P0, P - Q⟫_ℝ := by
    field_simp [hα.ne']
  rw [hlin, hnorm_sq, mul_add, mul_add, h2α]
  linarith

/-- Consequently, `primalStep` attains the minimum of `primalSurrogate` over `Ω`. -/
theorem primalStep_isMinOn {d : ℕ} {M : ℕ} {α : ℝ} (hα : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (C : EuclideanSpace ℝ (Fin d) → ℝ)
    (P0 lam : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (primalSurrogate M α C P0 lam) Ω (primalStep M α Ω C P0 lam) := by
  intro P hP
  have hle := primalSurrogate_add_le (M := M) hα hne hclosed hconv C P0 lam hP
  have hnn : 0 ≤ (2 * α)⁻¹ * ‖P - primalStep M α Ω C P0 lam‖ ^ 2 := by positivity
  exact le_of_add_le_of_nonneg_left hle hnn

/-- Coupled sequence `(P^t, λ^t)` generated by Algorithm 1 (`\label{alg1}`). -/
noncomputable def alg1PrimalDual {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) : ℕ → (V → EuclideanSpace ℝ (Fin d)) × (V → EuclideanSpace ℝ (Fin d))
  | 0 => (0, 0)
  | t + 1 =>
      let prev := alg1PrimalDual Ω C D Etilde α β θ t
      let Pnext : V → EuclideanSpace ℝ (Fin d) := fun i ↦
        primalStep (Fintype.card V) α (Ω i) (C i t) (prev.1 i) (prev.2 i)
      let lamHalf : V → EuclideanSpace ℝ (Fin d) := fun i ↦
        prev.2 i + β • (Gtilde V D t (prev.1 i) - θ • prev.2 i)
      let lamNext : V → EuclideanSpace ℝ (Fin d) := fun i ↦ ∑ j : V, Etilde i j • lamHalf j
      (Pnext, lamNext)

/-- Primal trajectory `P_i^t` of Algorithm 1. -/
noncomputable def alg1Primal {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (t : ℕ) (i : V) : EuclideanSpace ℝ (Fin d) :=
  (alg1PrimalDual Ω C D Etilde α β θ t).1 i

/-- Dual trajectory `\lambda_i^t` of Algorithm 1. -/
noncomputable def alg1Dual {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (t : ℕ) (i : V) : EuclideanSpace ℝ (Fin d) :=
  (alg1PrimalDual Ω C D Etilde α β θ t).2 i

/-- Intermediate dual variable `\lambda_i^{t+1/2}` of Algorithm 1. -/
noncomputable def alg1DualHalf {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (t : ℕ) (i : V) : EuclideanSpace ℝ (Fin d) :=
  alg1Dual Ω C D Etilde α β θ t i +
    β • (Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i) -
      θ • alg1Dual Ω C D Etilde α β θ t i)

@[simp] theorem alg1Primal_zero {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (i : V) :
    alg1Primal Ω C D Etilde α β θ 0 i = 0 := rfl

@[simp] theorem alg1Dual_zero {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (i : V) :
    alg1Dual Ω C D Etilde α β θ 0 i = 0 := rfl

theorem alg1Primal_succ {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (t : ℕ) (i : V) :
    alg1Primal Ω C D Etilde α β θ (t + 1) i =
      primalStep (Fintype.card V) α (Ω i) (C i t)
        (alg1Primal Ω C D Etilde α β θ t i)
        (alg1Dual Ω C D Etilde α β θ t i) := rfl

theorem alg1DualHalf_def {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (t : ℕ) (i : V) :
    alg1DualHalf Ω C D Etilde α β θ t i =
      alg1Dual Ω C D Etilde α β θ t i +
        β • (Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i) -
          θ • alg1Dual Ω C D Etilde α β θ t i) := rfl

theorem alg1Dual_succ {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (t : ℕ) (i : V) :
    alg1Dual Ω C D Etilde α β θ (t + 1) i =
      ∑ j : V, Etilde i j • alg1DualHalf Ω C D Etilde α β θ t j := rfl

/-- For `1 ≤ t`, `alg1Primal ... t i ∈ Ω i` whenever `Ω i` is nonempty, closed, and convex. -/
theorem alg1Primal_mem {V : Type*} [Fintype V] {d : ℕ}
    {Ω : V → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) {t : ℕ} (ht : 1 ≤ t) (i : V) :
    alg1Primal Ω C D Etilde α β θ t i ∈ Ω i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [alg1Primal_succ]
  exact primalStep_mem (hne i) (hclosed i) (hconv i) _ _ _

/-- When `D 0 = 0`, the time-1 dual variables in Algorithm 1 all vanish: `\lambda_i^1 = 0`. -/
@[simp] theorem alg1Dual_one {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    {D : ℕ → EuclideanSpace ℝ (Fin d)} (hD0 : D 0 = 0) (Etilde : Matrix V V ℝ)
    (α β θ : ℝ) (i : V) :
    alg1Dual Ω C D Etilde α β θ 1 i = 0 := by
  rw [alg1Dual_succ]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [alg1DualHalf_def, Gtilde_def, hD0]

/-- Coupled benign sequence `(P^t, λ^t)` generated by Algorithm 2 (`\label{alg2}`).
`byzMsg t i j` specifies the message sent by neighbor `j` to benign agent `i` at step `t` when
`j ∉ H`. -/
noncomputable def alg2PrimalDual {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) : ℕ → (↥H → EuclideanSpace ℝ (Fin d)) × (↥H → EuclideanSpace ℝ (Fin d))
  | 0 => (0, 0)
  | t + 1 =>
      let prev := alg2PrimalDual H Ω C D agg byzMsg α β θ t
      let Pnext : ↥H → EuclideanSpace ℝ (Fin d) := fun i ↦
        primalStep (Fintype.card V) α (Ω i.1) (C i.1 t) (prev.1 i) (prev.2 i)
      let lamHalf : ↥H → EuclideanSpace ℝ (Fin d) := fun i ↦
        prev.2 i + β • (Gtilde V D t (prev.1 i) - θ • prev.2 i)
      let lamNext : ↥H → EuclideanSpace ℝ (Fin d) := fun i ↦
        agg i (lamHalf i) fun j ↦
          @dite (EuclideanSpace ℝ (Fin d)) (j ∈ H) (Classical.propDecidable _)
            (fun hj ↦ lamHalf ⟨j, hj⟩) (fun _ ↦ byzMsg t i j)
      (Pnext, lamNext)

/-- Benign primal trajectory `P_i^t` (`i ∈ H`) of Algorithm 2. -/
noncomputable def alg2Primal {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i : ↥H) : EuclideanSpace ℝ (Fin d) :=
  (alg2PrimalDual H Ω C D agg byzMsg α β θ t).1 i

/-- Benign dual trajectory `\lambda_i^t` (`i ∈ H`) of Algorithm 2. -/
noncomputable def alg2Dual {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i : ↥H) : EuclideanSpace ℝ (Fin d) :=
  (alg2PrimalDual H Ω C D agg byzMsg α β θ t).2 i

/-- Intermediate benign dual variable `\lambda_i^{t+1/2}` (`i ∈ H`) of Algorithm 2. -/
noncomputable def alg2DualHalf {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i : ↥H) : EuclideanSpace ℝ (Fin d) :=
  alg2Dual H Ω C D agg byzMsg α β θ t i +
    β • (Gtilde V D t (alg2Primal H Ω C D agg byzMsg α β θ t i) -
      θ • alg2Dual H Ω C D agg byzMsg α β θ t i)

/-- Received message `\check{\lambda}_j^{t+1/2}` seen by benign agent `i` at step `t`. -/
noncomputable def alg2Received {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i : ↥H) (j : V) : EuclideanSpace ℝ (Fin d) :=
  @dite (EuclideanSpace ℝ (Fin d)) (j ∈ H) (Classical.propDecidable _)
    (fun hj ↦ alg2DualHalf H Ω C D agg byzMsg α β θ t ⟨j, hj⟩)
    (fun _ ↦ byzMsg t i j)

/-- Benign neighbor `j ∈ H` transmits its exact intermediate dual variable `alg2DualHalf`. -/
theorem alg2Received_of_mem {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i : ↥H) {j : V} (hj : j ∈ H) :
    alg2Received H Ω C D agg byzMsg α β θ t i j =
      alg2DualHalf H Ω C D agg byzMsg α β θ t ⟨j, hj⟩ := by
  simp [alg2Received, hj]

/-- Evaluation of `alg2Received` on a benign agent `j : ↥H`. -/
@[simp] theorem alg2Received_benign {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i j : ↥H) :
    alg2Received H Ω C D agg byzMsg α β θ t i j.1 =
      alg2DualHalf H Ω C D agg byzMsg α β θ t j := by
  simp [alg2Received, j.2]

@[simp] theorem alg2Primal_zero {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (i : ↥H) :
    alg2Primal H Ω C D agg byzMsg α β θ 0 i = 0 := rfl

@[simp] theorem alg2Dual_zero {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (i : ↥H) :
    alg2Dual H Ω C D agg byzMsg α β θ 0 i = 0 := rfl

theorem alg2Primal_succ {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i : ↥H) :
    alg2Primal H Ω C D agg byzMsg α β θ (t + 1) i =
      primalStep (Fintype.card V) α (Ω i.1) (C i.1 t)
        (alg2Primal H Ω C D agg byzMsg α β θ t i)
        (alg2Dual H Ω C D agg byzMsg α β θ t i) := rfl

theorem alg2DualHalf_def {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i : ↥H) :
    alg2DualHalf H Ω C D agg byzMsg α β θ t i =
      alg2Dual H Ω C D agg byzMsg α β θ t i +
        β • (Gtilde V D t (alg2Primal H Ω C D agg byzMsg α β θ t i) -
          θ • alg2Dual H Ω C D agg byzMsg α β θ t i) := rfl

theorem alg2Dual_succ {V : Type*} [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (t : ℕ) (i : ↥H) :
    alg2Dual H Ω C D agg byzMsg α β θ (t + 1) i =
      agg i (alg2DualHalf H Ω C D agg byzMsg α β θ t i)
        (alg2Received H Ω C D agg byzMsg α β θ t i) := rfl

/-- For `1 ≤ t`, `alg2Primal ... t i ∈ Ω i.1` when `Ω` is nonempty, closed, and convex. -/
theorem alg2Primal_mem {V : Type*} [Fintype V] {d : ℕ} {H : Finset V}
    {Ω : V → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) {t : ℕ} (ht : 1 ≤ t) (i : ↥H) :
    alg2Primal H Ω C D agg byzMsg α β θ t i ∈ Ω i.1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [alg2Primal_succ]
  exact primalStep_mem (hne i.1) (hclosed i.1) (hconv i.1) _ _ _

end ProblemAndAlgorithms

/-! ### 3. Robust Aggregation Properties 1–2 and Assumptions 1–2 -/

section PropertiesAndAssumptions

/-- Benign closed neighborhood `(\mathcal{N}_i \cap \mathcal{H}) \cup \{i\}` of a benign agent
`i : ↥H`. -/
noncomputable def benignClosedNbrs {V : Type*} (G : SimpleGraph V) (H : Finset V)
    (i : ↥H) : Finset ↥H :=
  @Finset.filter ↥H (fun j : ↥H ↦ G.Adj i.1 j.1 ∨ j = i) (Classical.decPred _) Finset.univ

@[simp] theorem mem_benignClosedNbrs {V : Type*} (G : SimpleGraph V) (H : Finset V)
    (i j : ↥H) :
    j ∈ benignClosedNbrs G H i ↔ G.Adj i.1 j.1 ∨ j = i := by
  simp [benignClosedNbrs]

theorem self_mem_benignClosedNbrs {V : Type*} (G : SimpleGraph V) (H : Finset V)
    (i : ↥H) : i ∈ benignClosedNbrs G H i :=
  (mem_benignClosedNbrs G H i i).mpr (Or.inr rfl)

/-- Property 1 (`\label{d1}`): contraction of `agg` toward row-stochastic benign weighted average
`\bar{λ}_i` with constant `ρ ≥ 0` and benign weight matrix `E`. -/
structure PropertyOne {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V) (H : Finset V)
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (E : Matrix ↥H ↥H ℝ) : Prop where
  ρ_nonneg : 0 ≤ ρ
  E_pos_of_mem : ∀ i j : ↥H, j ∈ benignClosedNbrs G H i → 0 < E i j ∧ E i j ≤ 1
  E_zero_of_notMem : ∀ i j : ↥H, j ∉ benignClosedNbrs G H i → E i j = 0
  E_row_sum : ∀ i : ↥H, ∑ j : ↥H, E i j = 1
  contraction : ∀ (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d))
      (msg : V → EuclideanSpace ℝ (Fin d)),
    (∀ j : ↥H, msg j.1 = lam j) →
      ‖agg i (lam i) msg - ∑ j : ↥H, E i j • lam j‖ ^ 2 ≤
        ρ * ∑ j : ↥H, E i j * ‖lam j - ∑ k : ↥H, E i k • lam k‖ ^ 2

/-- Any weight matrix `E` witnessing `PropertyOne` is row stochastic. -/
theorem PropertyOne.rowStochastic {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {H : Finset V}
    {agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ} {E : Matrix ↥H ↥H ℝ} (h : PropertyOne G H agg ρ E) :
    E ∈ Matrix.rowStochastic ℝ ↥H := by
  classical
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, h.E_row_sum⟩
  by_cases hj : j ∈ benignClosedNbrs G H i
  · exact (h.E_pos_of_mem i j hj).1.le
  · rw [h.E_zero_of_notMem i j hj]

/-- Property 2 (`\label{d2}`): the norm of `agg` is bounded by the maximal norm among benign
closed neighbors `(\mathcal{N}_i \cap \mathcal{H}) \cup \{i\}`. -/
def PropertyTwo {V : Type*} {d : ℕ} (G : SimpleGraph V) (H : Finset V)
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d)),
    (∀ j : ↥H, msg j.1 = lam j) →
      ‖agg i (lam i) msg‖ ≤
        (benignClosedNbrs G H i).sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦ ‖lam j‖

/-- When `D 0 = 0` and `agg` satisfies `PropertyTwo`, time-1 dual variables in Algorithm 2
vanish. -/
theorem alg2Dual_one {V : Type*} [Fintype V] {d : ℕ} {G : SimpleGraph V} {H : Finset V}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    {D : ℕ → EuclideanSpace ℝ (Fin d)} (hD0 : D 0 = 0)
    {agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (hP2 : PropertyTwo G H agg)
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) (i : ↥H) :
    alg2Dual H Ω C D agg byzMsg α β θ 1 i = 0 := by
  rw [alg2Dual_succ]
  have hzero : ∀ j : ↥H, alg2DualHalf H Ω C D agg byzMsg α β θ 0 j = 0 := fun j ↦ by
    simp [alg2DualHalf_def, Gtilde_def, hD0]
  have hagree : ∀ j : ↥H,
      alg2Received H Ω C D agg byzMsg α β θ 0 i j.1 =
        alg2DualHalf H Ω C D agg byzMsg α β θ 0 j := fun j ↦
    alg2Received_benign H Ω C D agg byzMsg α β θ 0 i j
  have hle := hP2 i (alg2DualHalf H Ω C D agg byzMsg α β θ 0)
    (alg2Received H Ω C D agg byzMsg α β θ 0 i) hagree
  have hsup : ((benignClosedNbrs G H i).sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦
      ‖alg2DualHalf H Ω C D agg byzMsg α β θ 0 j‖) ≤ 0 :=
    Finset.sup'_le _ _ fun j _ ↦ by simp [hzero j]
  exact norm_le_zero_iff.mp (hle.trans hsup)

/-- Assumption 1 (`\label{a1}`): nonempty compact convex constraint sets `Ω_i`, convex
differentiable local costs `C_i^t` on `Ω_i`, positive bounds `F, R, φ, ψ̃, ψ` on `Ω_i`. -/
structure AssumptionOne {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (H : Finset V)
    (F R φ ψTilde ψ : ℝ) : Prop where
  F_pos : 0 < F
  R_pos : 0 < R
  φ_pos : 0 < φ
  ψTilde_pos : 0 < ψTilde
  ψ_pos : 0 < ψ
  omega_nonempty : ∀ i, (Ω i).Nonempty
  omega_compact : ∀ i, IsCompact (Ω i)
  omega_convex : ∀ i, Convex ℝ (Ω i)
  cost_convex : ∀ i t, ConvexOn ℝ (Ω i) (C i t)
  cost_diff : ∀ i t, ∀ P ∈ Ω i, DifferentiableAt ℝ (C i t) P
  cost_bound : ∀ i t, ∀ P ∈ Ω i, |C i t P| ≤ F
  diam_bound : ∀ i, ∀ x ∈ Ω i, ∀ y ∈ Ω i, ‖x - y‖ ≤ R
  grad_bound : ∀ i t, ∀ P ∈ Ω i, ‖gradient (C i t) P‖ ≤ φ
  gtilde_bound : ∀ i t, ∀ P ∈ Ω i, ‖Gtilde V D t P‖ ≤ ψTilde
  gbenign_bound : ∀ i t, ∀ P ∈ Ω i, ‖Gbenign H D t P‖ ≤ ψ

/-- Assumption 2 (`\label{a3}`): connected graph `\widetilde{\mathcal{G}}` and benign subgraph
`\mathcal{G}`, doubly stochastic `\widetilde{E}`, row stochastic `E`, and spectral constants
`\widetilde{\kappa} < 1`, `\kappa < 1`. -/
structure AssumptionTwo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : Finset V) (Etilde : Matrix V V ℝ) (E : Matrix ↥H ↥H ℝ)
    (κtilde κ : ℝ) : Prop where
  graph_connected : G.Connected
  benign_connected : (G.induce (H : Set V)).Connected
  Etilde_doublyStochastic : Etilde ∈ doublyStochastic ℝ V
  Etilde_pos_iff : ∀ i j : V, 0 < Etilde i j ↔ G.Adj i j ∨ i = j
  E_rowStochastic : E ∈ Matrix.rowStochastic ℝ ↥H
  κtilde_def : κtilde = l2OpNorm (Etilde - avgMat V) ^ 2
  κtilde_lt_one : κtilde < 1
  κ_def : κ = l2OpNorm (E - avgMat ↥H * E) ^ 2
  κ_lt_one : κ < 1

theorem AssumptionTwo.κtilde_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : Finset V} {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ}
    {κtilde κ : ℝ} (h : AssumptionTwo G H Etilde E κtilde κ) : 0 ≤ κtilde := by
  rw [h.κtilde_def]; positivity

theorem AssumptionTwo.κ_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : Finset V} {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ}
    {κtilde κ : ℝ} (h : AssumptionTwo G H Etilde E κtilde κ) : 0 ≤ κ := by
  rw [h.κ_def]; positivity

theorem AssumptionTwo.nonempty_V {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : Finset V} {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ}
    {κtilde κ : ℝ} (h : AssumptionTwo G H Etilde E κtilde κ) : Nonempty V :=
  h.graph_connected.nonempty

theorem AssumptionTwo.nonempty_H_coe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : Finset V} {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ}
    {κtilde κ : ℝ} (h : AssumptionTwo G H Etilde E κtilde κ) : Nonempty ↥H :=
  h.benign_connected.nonempty

theorem AssumptionTwo.H_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : Finset V} {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ}
    {κtilde κ : ℝ} (h : AssumptionTwo G H Etilde E κtilde κ) : H.Nonempty := by
  obtain ⟨⟨i, hi⟩⟩ := h.benign_connected.nonempty
  exact ⟨i, hi⟩

theorem AssumptionOne.cost_tangent {V : Type*} [Fintype V] {d : ℕ}
    {Ω : V → Set (EuclideanSpace ℝ (Fin d))}
    {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : ℕ → EuclideanSpace ℝ (Fin d)} {H : Finset V}
    {F R φ ψTilde ψ : ℝ} (h : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (i : V) (t : ℕ) {P Q : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Ω i) (hQ : Q ∈ Ω i) :
    C i t P + ⟪gradient (C i t) P, Q - P⟫_ℝ ≤ C i t Q := by
  have htan := (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt
    (h.omega_convex i) (fun x hx ↦ (h.cost_diff i t x hx).hasGradientAt)).mp
    (h.cost_convex i t)
  exact htan P hP Q hQ

/-- Instantaneous feasibility and optimality for a subset `S : Finset V` at time `t`. -/
def IsInstOptimal {V : Type*} {d : ℕ} (S : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d)))
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (Pstar : ↥S → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : ↥S, Pstar i ∈ Ω i.1) ∧
  (∑ i : ↥S, g t (Pstar i) = 0) ∧
  (∀ Q : ↥S → EuclideanSpace ℝ (Fin d),
    (∀ i : ↥S, Q i ∈ Ω i.1) → (∑ i : ↥S, g t (Q i) = 0) →
      ∑ i : ↥S, C i.1 t (Pstar i) ≤ ∑ i : ↥S, C i.1 t (Q i))

/-- Dynamic regret over `t = 1, ..., T` (using `t ∈ Finset.Icc 1 T`). -/
def dynamicRegret {V : Type*} {d : ℕ} (S : Finset V)
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P Pstar : ℕ → ↥S → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥S, C i.1 t (P t i) -
    ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥S, C i.1 t (Pstar t i)

/-- Definitional formula for `dynamicRegret`. -/
theorem dynamicRegret_def {V : Type*} {d : ℕ} (S : Finset V)
    (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P Pstar : ℕ → ↥S → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    dynamicRegret S C P Pstar T =
      ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥S, C i.1 t (P t i) -
        ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥S, C i.1 t (Pstar t i) := rfl

/-- Accumulative constraint violation `‖∑_{t=1}^T ∑_{i ∈ S} g^t(P_i^t)‖`. -/
noncomputable def constraintViolation {V : Type*} {d : ℕ} (S : Finset V)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : ℕ → ↥S → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ‖∑ t ∈ Finset.Icc 1 T, ∑ i : ↥S, g t (P t i)‖

/-- Definitional formula for `constraintViolation`. -/
theorem constraintViolation_def {V : Type*} {d : ℕ} (S : Finset V)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : ℕ → ↥S → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    constraintViolation S g P T =
      ‖∑ t ∈ Finset.Icc 1 T, ∑ i : ↥S, g t (P t i)‖ := rfl

/-- Under `AssumptionOne`, dynamic regret over `S` satisfies `|dynamicRegret| ≤ 2 * |S| * F * T`. -/
theorem abs_dynamicRegret_le {V : Type*} {d : ℕ} (S : Finset V)
    {Ω : V → Set (EuclideanSpace ℝ (Fin d))}
    {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {F : ℝ}
    (hΩ : ∀ i t, ∀ Q ∈ Ω i, |C i t Q| ≤ F)
    {P Pstar : ℕ → ↥S → EuclideanSpace ℝ (Fin d)} (T : ℕ)
    (hP : ∀ t ∈ Finset.Icc 1 T, ∀ i : ↥S, P t i ∈ Ω i.1)
    (hPs : ∀ t ∈ Finset.Icc 1 T, ∀ i : ↥S, Pstar t i ∈ Ω i.1) :
    |dynamicRegret S C P Pstar T| ≤ 2 * (S.card : ℝ) * F * (T : ℝ) := by
  have hsum :
      dynamicRegret S C P Pstar T =
        ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥S, (C i.1 t (P t i) - C i.1 t (Pstar t i)) := by
    simp [dynamicRegret, Finset.sum_sub_distrib]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ t ∈ Finset.Icc 1 T, |∑ i : ↥S, (C i.1 t (P t i) - C i.1 t (Pstar t i))|
        ≤ ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥S, |C i.1 t (P t i) - C i.1 t (Pstar t i)| :=
          Finset.sum_le_sum fun t _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.Icc 1 T, ∑ _i : ↥S, (2 * F) := by
          refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := hΩ i.1 t (P t i) (hP t ht i)
          have h2 := hΩ i.1 t (Pstar t i) (hPs t ht i)
          exact (abs_sub _ _).trans (by linarith)
    _ = 2 * (S.card : ℝ) * F * (T : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
          ring

end PropertiesAndAssumptions

end Papers.arxiv_2508_08658
