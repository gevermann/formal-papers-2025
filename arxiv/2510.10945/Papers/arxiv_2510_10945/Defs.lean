module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, Xi Chen, "A
   Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching",
   arXiv:2510.10945, https://arxiv.org/abs/2510.10945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.CompositeError.Basic
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Core Definitions for Zeroth-Order Optimization via Oblivious Randomized Sketching

Core mathematical definitions, standing assumptions, algorithms, and estimators from Sections 2–6
of Haishan Ye, Xiangyu Chang, and Xi Chen, *A Unified Zeroth-Order Optimization Framework via
Oblivious Randomized Sketching* (`arXiv:2510.10945`).

All definitions are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
`EuclideanSpace ℝ (Fin d)`, `Matrix (Fin d) (Fin ℓ) ℝ` with `Matrix.Norms.L2Operator`,
`Matrix.PosDef`/`Matrix.PosSemidef`, `CFC.sqrt`, `StrongConvexOn`, `Optimization.HasQuadSmooth`,
`Optimization.hessianMatrix`, `gradient`, and `Matrix.IsHadamard`.

## Main declarations

* `Papers.arxiv_2510_10945.frobNormSq`, `Papers.arxiv_2510_10945.matrixEnergyNormSq`,
  `Papers.arxiv_2510_10945.colVec`, `Papers.arxiv_2510_10945.rankOneMat`
* `Papers.arxiv_2510_10945.IsConvexQuadratic` (Assumption 1, `ass:phi`)
* `Papers.arxiv_2510_10945.IsBoundedNoise` (Assumption 3, `ass:zeta`)
* `Papers.arxiv_2510_10945.HasHessianLipschitz` (Assumption 5, `ass:mL`)
* `Papers.arxiv_2510_10945.zoGradEst` (Eq. `eq:g`),
  `Papers.arxiv_2510_10945.zoGradIter` (Algorithm 1, `alg:SA`)
* `Papers.arxiv_2510_10945.hessianZoGradEst` (repaired Eq. `eq:tg`),
  `Papers.arxiv_2510_10945.hessianZoGradEstLiteral` (literal Eq. `eq:tg` with `1 / ℓ`),
  `Papers.arxiv_2510_10945.hessianZoIter` (Algorithm 2, `alg:alg2`)
* `Papers.arxiv_2510_10945.IsObliviousSketch` (Definition 1, `def:ske`)
* `Papers.arxiv_2510_10945.zoTraceEst` (Eq. `eq:H`)
* `Papers.arxiv_2510_10945.walshHadamard`, `Papers.arxiv_2510_10945.isHadamard_walshHadamard`
-/

public section

namespace Papers.arxiv_2510_10945

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open MeasureTheory

/-! ### 1. Matrix Frobenius squared norm, energy norm, columns, and rank-one embedding -/

/-- Squared Frobenius norm `∑ i, ∑ j, A i j ^ 2` of a real matrix `A : Matrix m n ℝ`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j ^ 2

/-- Definitional unfolding of `frobNormSq`. -/
lemma frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = ∑ i : m, ∑ j : n, A i j ^ 2 := by rfl

/-- Nonnegativity of `frobNormSq`. -/
lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobNormSq` is invariant under transposition. -/
@[simp] lemma frobNormSq_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  simp only [frobNormSq_def, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- `frobNormSq A` equals `(Aᵀ * A).trace`. -/
lemma frobNormSq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNormSq A = (Aᵀ * A).trace := by
  simp only [frobNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    sq]
  exact Finset.sum_comm

/-- `frobNormSq A` equals `(A * Aᵀ).trace`. -/
lemma frobNormSq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNormSq A = (A * Aᵀ).trace := by
  simp only [frobNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    sq]

/-- `frobNormSq` of the identity matrix `1 : Matrix n n ℝ` equals `Fintype.card n`. -/
@[simp] lemma frobNormSq_one {n : Type*} [Fintype n] [DecidableEq n] :
    frobNormSq (1 : Matrix n n ℝ) = (Fintype.card n : ℝ) := by
  rw [frobNormSq_eq_trace_transpose_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.trace_one]

/-- The `i`-th column of `S : Matrix (Fin d) (Fin ℓ) ℝ` as an element of
`EuclideanSpace ℝ (Fin d)`. -/
def colVec {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) (i : Fin ℓ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ S j i)

/-- Definitional unfolding of `colVec`. -/
lemma colVec_def {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) (i : Fin ℓ) :
    colVec S i = WithLp.toLp 2 (fun j ↦ S j i) := by rfl

/-- Coordinate evaluation of `colVec`. -/
@[simp] lemma colVec_apply {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) (i : Fin ℓ) (j : Fin d) :
    (colVec S i).ofLp j = S j i := by rfl

/-- Squared Euclidean norm of `colVec S i` is the sum of squared entries in column `i`. -/
lemma norm_colVec_sq {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) (i : Fin ℓ) :
    ‖colVec S i‖ ^ 2 = ∑ j : Fin d, S j i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [colVec_apply, Real.norm_eq_abs, sq_abs]

/-- `frobNormSq S` equals the sum of squared Euclidean norms of the columns of `S`. -/
lemma frobNormSq_eq_sum_norm_colVec_sq {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) :
    frobNormSq S = ∑ i : Fin ℓ, ‖colVec S i‖ ^ 2 := by
  simp_rw [frobNormSq_def, norm_colVec_sq]
  exact Finset.sum_comm

/-- Inner product of `x` with column `i` of `S` equals the `i`-th entry of `Sᵀ x`. -/
lemma inner_colVec {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin ℓ) : ⟪x, colVec S i⟫ = (Sᵀ.toEuclideanLin x).ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, colVec_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    Matrix.transpose_apply]

/-- Summing `v i • colVec S i` equals `S.toEuclideanLin v`. -/
lemma sum_smul_colVec {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    ∑ i : Fin ℓ, v.ofLp i • colVec S i = S.toEuclideanLin v := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    colVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Summing `⟪g, colVec S i⟫ • colVec S i` equals `(S * Sᵀ).toEuclideanLin g`. -/
lemma sum_inner_colVec_smul_colVec {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin ℓ, ⟪g, colVec S i⟫ • colVec S i = (S * Sᵀ).toEuclideanLin g := by
  have h1 : ∑ i : Fin ℓ, ⟪g, colVec S i⟫ • colVec S i =
      S.toEuclideanLin (Sᵀ.toEuclideanLin g) := by
    rw [← sum_smul_colVec]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [inner_colVec]
  rw [h1]
  ext j
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Squared `A`-energy norm `‖x‖_A^2 = ⟪x, A x⟫` for a matrix `A : Matrix (Fin d) (Fin d) ℝ`
and vector `x : EuclideanSpace ℝ (Fin d)`. -/
def matrixEnergyNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, A.toEuclideanLin x⟫

/-- Definitional unfolding of `matrixEnergyNormSq`. -/
lemma matrixEnergyNormSq_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matrixEnergyNormSq A x = ⟪x, A.toEuclideanLin x⟫ := by rfl

/-- `matrixEnergyNormSq` at `0` vanishes. -/
@[simp] lemma matrixEnergyNormSq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixEnergyNormSq A 0 = 0 := by
  simp [matrixEnergyNormSq_def]

/-- `matrixEnergyNormSq` is even: `‖-x‖_A^2 = ‖x‖_A^2`. -/
@[simp] lemma matrixEnergyNormSq_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matrixEnergyNormSq A (-x) = matrixEnergyNormSq A x := by
  simp [matrixEnergyNormSq_def]

/-- `matrixEnergyNormSq` scales quadratically: `‖c • x‖_A^2 = c ^ 2 * ‖x‖_A^2`. -/
@[simp] lemma matrixEnergyNormSq_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matrixEnergyNormSq A (c • x) = c ^ 2 * matrixEnergyNormSq A x := by
  simp only [matrixEnergyNormSq_def, map_smul, inner_smul_left, inner_smul_right,
    conj_trivial]
  ring

/-- `matrixEnergyNormSq` for the identity matrix equals `‖x‖ ^ 2`. -/
@[simp] lemma matrixEnergyNormSq_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    matrixEnergyNormSq (1 : Matrix (Fin d) (Fin d) ℝ) x = ‖x‖ ^ 2 := by
  rw [matrixEnergyNormSq_def]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
    ext i
    simp
  rw [h1]
  exact real_inner_self_eq_norm_sq x

/-- For a positive semidefinite matrix `A`, `matrixEnergyNormSq A x = ‖A^{1/2} x‖ ^ 2`. -/
lemma matrixEnergyNormSq_eq_norm_sqrt_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    matrixEnergyNormSq A x = ‖(CFC.sqrt A).toEuclideanLin x‖ ^ 2 := by
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hT : (CFC.sqrt A)ᵀ = CFC.sqrt A := hsqrt_psd.isHermitian
  have hmul : CFC.sqrt A * (CFC.sqrt A)ᵀ = A := hA.sqrt_mul_transpose_sqrt
  rw [matrixEnergyNormSq_def, ← real_inner_self_eq_norm_sq]
  change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ =
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) x,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) x⟫
  rw [Matrix.inner_toEuclideanCLM, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.ofLp_toEuclideanCLM]
  calc x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)
      = x.ofLp ⬝ᵥ ((CFC.sqrt A * (CFC.sqrt A)ᵀ) *ᵥ x.ofLp) := by rw [hmul]
    _ = x.ofLp ⬝ᵥ (CFC.sqrt A *ᵥ ((CFC.sqrt A)ᵀ *ᵥ x.ofLp)) := by rw [Matrix.mulVec_mulVec]
    _ = (x.ofLp ᵥ* CFC.sqrt A) ⬝ᵥ ((CFC.sqrt A)ᵀ *ᵥ x.ofLp) := by rw [Matrix.dotProduct_mulVec]
    _ = ((CFC.sqrt A)ᵀ *ᵥ x.ofLp) ⬝ᵥ ((CFC.sqrt A)ᵀ *ᵥ x.ofLp) := by
          rw [Matrix.mulVec_transpose]
    _ = (CFC.sqrt A *ᵥ x.ofLp) ⬝ᵥ (CFC.sqrt A *ᵥ x.ofLp) := by rw [hT]

/-- Nonnegativity of `matrixEnergyNormSq A x` for positive semidefinite `A`. -/
lemma matrixEnergyNormSq_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ matrixEnergyNormSq A x := by
  rw [matrixEnergyNormSq_eq_norm_sqrt_sq hA]
  exact sq_nonneg _

/-- Parallelogram bound `‖u + v‖_A^2 ≤ 2 ‖u‖_A^2 + 2 ‖v‖_A^2` for positive semidefinite `A`. -/
lemma matrixEnergyNormSq_add_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : EuclideanSpace ℝ (Fin d)) :
    matrixEnergyNormSq A (u + v) ≤ 2 * matrixEnergyNormSq A u + 2 * matrixEnergyNormSq A v := by
  rw [matrixEnergyNormSq_eq_norm_sqrt_sq hA, matrixEnergyNormSq_eq_norm_sqrt_sq hA,
    matrixEnergyNormSq_eq_norm_sqrt_sq hA, map_add]
  set a : ℝ := ‖(CFC.sqrt A).toEuclideanLin u‖
  set b : ℝ := ‖(CFC.sqrt A).toEuclideanLin v‖
  set c : ℝ := ‖(CFC.sqrt A).toEuclideanLin u + (CFC.sqrt A).toEuclideanLin v‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have htri : c ≤ a + b := norm_add_le _ _
  nlinarith [sq_nonneg (a - b)]

/-- Rank-one embedding of a vector `v ∈ ℝ^d` into `Matrix (Fin d) (Fin d) ℝ` placing `v` in
column `0` (for `0 < d`) and zeros elsewhere. -/
def rankOneMat {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if j = ⟨0, hd⟩ then v.ofLp i else 0

/-- Definitional unfolding of `rankOneMat`. -/
lemma rankOneMat_def {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    rankOneMat hd v = Matrix.of fun i j ↦ if j = ⟨0, hd⟩ then v.ofLp i else 0 := by rfl

/-- Entry evaluation of `rankOneMat`. -/
@[simp] lemma rankOneMat_apply {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    rankOneMat hd v i j = if j = ⟨0, hd⟩ then v.ofLp i else 0 := by rfl

/-! ### 2. Problem Assumptions (Section 2.2) -/

/-- **Assumption 1** (`ass:phi`, `Sec2_Problem_Setting.tex:26-32`):
`φ` is convex quadratic with Hessian matrix `A : Matrix (Fin d) (Fin d) ℝ` satisfying
`0 ≼ A ≼ L • I` (`L > 0`) and exact second-order expansion
`φ(y) = φ(x) + ⟪∇φ(x), y - x⟫ + (1/2) ‖y - x‖_A^2`. -/
def IsConvexQuadratic {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (L : ℝ) : Prop :=
  0 < L ∧ A.PosSemidef ∧ (L • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef ∧
    Differentiable ℝ φ ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      φ y = φ x + ⟪gradient φ x, y - x⟫ + (1 / 2 : ℝ) * matrixEnergyNormSq A (y - x)

/-- Unfolding characterization of `IsConvexQuadratic`. -/
@[simp] lemma isConvexQuadratic_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} {L : ℝ} :
    IsConvexQuadratic φ A L ↔
      0 < L ∧ A.PosSemidef ∧ (L • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef ∧
        Differentiable ℝ φ ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          φ y = φ x + ⟪gradient φ x, y - x⟫ + (1 / 2 : ℝ) * matrixEnergyNormSq A (y - x) := by
  rfl

/-- **Assumption 3** (`ass:zeta`, `Sec2_Problem_Setting.tex:40-42`):
the noisy zeroth-order oracle `f` approximates `φ` uniformly within `σ ≥ 0`:
`|f(x) - φ(x)| ≤ σ` for all `x ∈ ℝ^d`. -/
def IsBoundedNoise {d : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ x : EuclideanSpace ℝ (Fin d), |f x - φ x| ≤ σ

/-- Unfolding characterization of `IsBoundedNoise`. -/
@[simp] lemma isBoundedNoise_iff {d : ℕ} {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {σ : ℝ} :
    IsBoundedNoise f φ σ ↔ 0 ≤ σ ∧ ∀ x : EuclideanSpace ℝ (Fin d), |f x - φ x| ≤ σ := by
  rfl

/-- **Assumption 5** (`ass:mL`, `Sec2_Problem_Setting.tex:51-56`):
`φ` is `C^2` with `Lhat`-Lipschitz continuous Hessian in spectral (`L2Operator`) norm:
`‖∇^2 φ(x) - ∇^2 φ(y)‖_2 ≤ Lhat * ‖x - y‖`. -/
def HasHessianLipschitz {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lhat : ℝ) : Prop :=
  0 ≤ Lhat ∧ ContDiff ℝ 2 φ ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖Optimization.hessianMatrix φ x - Optimization.hessianMatrix φ y‖ ≤ Lhat * ‖x - y‖

/-- Unfolding characterization of `HasHessianLipschitz`. -/
@[simp] lemma hasHessianLipschitz_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Lhat : ℝ} :
    HasHessianLipschitz φ Lhat ↔
      0 ≤ Lhat ∧ ContDiff ℝ 2 φ ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          ‖Optimization.hessianMatrix φ x - Optimization.hessianMatrix φ y‖ ≤ Lhat * ‖x - y‖ := by
  rfl

/-! ### 3. Gradient Estimators, Algorithms 1–2, Oblivious Sketching, and Trace Estimator -/

/-- Central finite-difference sketched gradient estimator (`eq:g`,
`Sec2_Problem_Setting.tex:75`):
`g(x) = ∑ i, ((f(x + α s_i) - f(x - α s_i)) / (2 α)) • s_i`. -/
def zoGradEst {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin ℓ, ((f (x + α • colVec S i) - f (x - α • colVec S i)) / (2 * α)) • colVec S i

/-- Definitional unfolding of `zoGradEst`. -/
lemma zoGradEst_def {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zoGradEst f S α x =
      ∑ i : Fin ℓ, ((f (x + α • colVec S i) - f (x - α • colVec S i)) / (2 * α)) •
        colVec S i := by rfl

/-- Algorithm 1 (`alg:SA`, `Sec3_convegence_convex_quad.tex:12-34`):
gradient-based zeroth-order optimization iterate `x_{t+1} = x_t - η_t g_t(x_t)`. -/
def zoGradIter {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    let xt := zoGradIter f S α η x₀ t
    xt - η t • zoGradEst f (S t) α xt

/-- Base step of `zoGradIter`. -/
@[simp] lemma zoGradIter_zero {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    zoGradIter f S α η x₀ 0 = x₀ := by rfl

/-- Inductive step of `zoGradIter`. -/
@[simp] lemma zoGradIter_succ {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    zoGradIter f S α η x₀ (t + 1) =
      zoGradIter f S α η x₀ t - η t • zoGradEst f (S t) α (zoGradIter f S α η x₀ t) := by rfl

/-- Repaired Hessian-aware sketched descent direction (`eq:tg`, `Sec4_Hessian_Aware.tex:16`
without the spurious `1 / ℓ` factor, matching `lem:tg_prop` and `appendix.tex:140`):
`g̃(x) = ∑ i, ((f(x + α H^{-1/2} s_i) - f(x - α H^{-1/2} s_i)) / (2 α)) • (H^{-1/2} s_i)`. -/
def hessianZoGradEst {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let HinvSqrt := (CFC.sqrt H)⁻¹
  ∑ i : Fin ℓ,
    ((f (x + α • HinvSqrt.toEuclideanLin (colVec S i)) -
      f (x - α • HinvSqrt.toEuclideanLin (colVec S i))) / (2 * α)) •
      HinvSqrt.toEuclideanLin (colVec S i)

/-- Definitional unfolding of `hessianZoGradEst`. -/
lemma hessianZoGradEst_def {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianZoGradEst f H S α x =
      ∑ i : Fin ℓ,
        ((f (x + α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)) -
          f (x - α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i))) / (2 * α)) •
          (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i) := by rfl

/-- Literal Eq. `eq:tg` (`Sec4_Hessian_Aware.tex:16, 34`) retaining the extra `1 / ℓ` factor,
defined explicitly to state the counterexample in `README.md#formalization-notes`. -/
def hessianZoGradEstLiteral {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((ℓ : ℝ)⁻¹) • hessianZoGradEst f H S α x

/-- Definitional unfolding of `hessianZoGradEstLiteral`. -/
lemma hessianZoGradEstLiteral_def {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianZoGradEstLiteral f H S α x = ((ℓ : ℝ)⁻¹) • hessianZoGradEst f H S α x := by rfl

/-- Algorithm 2 (`alg:alg2`, `Sec4_Hessian_Aware.tex:23-44`):
Hessian-aware zeroth-order iterate `x_{t+1} = x_t - η_t g̃_t(x_t)`. -/
def hessianZoIter {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ)
    (α : ℝ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    let xt := hessianZoIter f H S α η x₀ t
    xt - η t • hessianZoGradEst f (H t) (S t) α xt

/-- Base step of `hessianZoIter`. -/
@[simp] lemma hessianZoIter_zero {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ)
    (α : ℝ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    hessianZoIter f H S α η x₀ 0 = x₀ := by rfl

/-- Inductive step of `hessianZoIter`. -/
@[simp] lemma hessianZoIter_succ {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ)
    (α : ℝ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    hessianZoIter f H S α η x₀ (t + 1) =
      hessianZoIter f H S α η x₀ t -
        η t • hessianZoGradEst f (H t) (S t) α (hessianZoIter f H S α η x₀ t) := by rfl

/-- **Definition 1** (`def:ske`, `Sec2_Problem_Setting.tex:133-138`):
A random sketching matrix `S : Ω → Matrix (Fin d) (Fin ℓ) ℝ` on `(Ω, P)` is an oblivious
`(γ, k, δ)`-random sketching matrix for matrix product if `0 < γ ≤ 1`, `1 ≤ k`, `0 < δ`, and for
every deterministic `A : Matrix (Fin d) (Fin d) ℝ`,
`P.real {ω | ‖Aᵀ * S ω * (S ω)ᵀ * A - Aᵀ * A‖ ≤ γ * (‖A‖ ^ 2 + frobNormSq A / k)} ≥ 1 - δ`. -/
def IsObliviousSketch {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    (P : Measure Ω) (S : Ω → Matrix (Fin d) (Fin ℓ) ℝ) (γ k δ : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ 1 ≤ k ∧ 0 < δ ∧
    ∀ A : Matrix (Fin d) (Fin d) ℝ,
      1 - δ ≤
        P.real {ω | ‖Aᵀ * S ω * (S ω)ᵀ * A - Aᵀ * A‖ ≤ γ * (‖A‖ ^ 2 + frobNormSq A / k)}

/-- Unfolding characterization of `IsObliviousSketch`. -/
@[simp] lemma isObliviousSketch_iff {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} {γ k δ : ℝ} :
    IsObliviousSketch P S γ k δ ↔
      0 < γ ∧ γ ≤ 1 ∧ 1 ≤ k ∧ 0 < δ ∧
        ∀ A : Matrix (Fin d) (Fin d) ℝ,
          1 - δ ≤
            P.real {ω | ‖Aᵀ * S ω * (S ω)ᵀ * A - Aᵀ * A‖ ≤ γ * (‖A‖ ^ 2 + frobNormSq A / k)} := by
  rfl

/-- Zeroth-order Hessian trace estimator (`eq:H`, `Sec6_Trace_Estimation.tex:24`):
`τ(x, S) = ∑ i, (f(x + α s_i) + f(x - α s_i) - 2 f(x)) / α^2`. -/
def zoTraceEst {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin ℓ, (f (x + α • colVec S i) + f (x - α • colVec S i) - 2 * f x) / α ^ 2

/-- Definitional unfolding of `zoTraceEst`. -/
lemma zoTraceEst_def {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zoTraceEst f S α x =
      ∑ i : Fin ℓ, (f (x + α • colVec S i) + f (x - α • colVec S i) - 2 * f x) / α ^ 2 := by
  rfl

/-! ### 4. Walsh–Hadamard Matrices for SRHT -/

/-- Recursive Sylvester–Walsh–Hadamard matrix of order `2 ^ m` with entries in `{-1, +1}`. -/
def walshHadamard : (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ
  | 0 => Matrix.of fun _ _ ↦ (1 : ℝ)
  | m + 1 =>
    let H2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    let e : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
      finProdFinEquiv.trans (finCongr (by ring))
    Matrix.reindex e e (Matrix.kronecker H2 (walshHadamard m))

/-- Every `walshHadamard m` is a real Hadamard matrix (`Matrix.IsHadamard`). -/
theorem isHadamard_walshHadamard : ∀ m : ℕ, (walshHadamard m).IsHadamard
  | 0 => by
    refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j ↦ ?_) ?_
      (by simp [isRegular_iff_ne_zero])
    · rw [Unitary.mem_iff]
      simp [walshHadamard]
    · ext i j
      fin_cases i; fin_cases j
      simp [walshHadamard, Matrix.mul_apply]
  | m + 1 => by
    have hH2 : (Matrix.of ![![(1 : ℝ), 1], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℝ).IsHadamard := by
      refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j ↦ ?_) ?_
        (by rw [Fintype.card_fin]; norm_num [isRegular_iff_ne_zero])
      · rw [Unitary.mem_iff]
        fin_cases i <;> fin_cases j <;> simp
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    exact (hH2.kronecker (isHadamard_walshHadamard m)).reindex _ _

/-- Every entry of a real Hadamard matrix squares to `1`. -/
lemma isHadamard_entry_sq {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHadamard) (i j : n) : H i j ^ 2 = 1 := by
  have hmem := hH.apply_mem i j
  rw [Unitary.mem_iff] at hmem
  simpa [sq] using hmem.1

end

end Papers.arxiv_2510_10945
