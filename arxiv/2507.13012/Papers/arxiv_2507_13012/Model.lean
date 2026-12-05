module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolin Du, Yisheng Song, "A Nonparallel
   Support Tensor Machine for Binary Classification based Large Margin Distribution and
   Iterative Optimization", arXiv:2507.13012 (v1), https://arxiv.org/abs/2507.13012. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_13012.TensorAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LMD-NPSTM Model Construction, Margin Statistics, and Mode-`j` Variable Transformation

This module formalizes the LMD-NPSTM binary classification model construction from Section 3.1
of Zhuolin Du and Yisheng Song (`arXiv:2507.13012v1`, Equations (3.1)–(3.2) and (3.8)–(3.21)):
hyperplane evaluations, class-wise margin means and margin variances, the exact centering-matrix
representation of margin variance alongside the paper's simplified diagonal variance surrogate,
the primal optimization problems, the `A^{1/2}` change of variables transforming mode-`j` CP
subproblems into vectorized SVM-type quadratic programs, and the sample/Gram/Hessian matrices
used by the Representer and Wolfe dual theorems.

## Main declarations

* `Papers.arxiv_2507_13012.hyperplaneVal`, `Papers.arxiv_2507_13012.innerVec`,
  `Papers.arxiv_2507_13012.marginVec`, `Papers.arxiv_2507_13012.marginMean`,
  `Papers.arxiv_2507_13012.marginVar`, `Papers.arxiv_2507_13012.marginVarDiag`:
  hyperplane evaluations, margin mean, exact margin variance, and diagonal variance proxy.
* `Papers.arxiv_2507_13012.centeringMat`, `Papers.arxiv_2507_13012.diagVarMat`,
  `Papers.arxiv_2507_13012.marginVar_eq_quadForm_centeringMat`,
  `Papers.arxiv_2507_13012.posSemidef_centeringMat`,
  `Papers.arxiv_2507_13012.posSemidef_diagVarMat`: exact repaired quadratic form of the margin
  variance and positive semidefiniteness of both variance weighting matrices.
* `Papers.arxiv_2507_13012.lmdPrimalObj`, `Papers.arxiv_2507_13012.IsLmdPrimalFeasible`,
  `Papers.arxiv_2507_13012.IsModeSubOpt`, `Papers.arxiv_2507_13012.optSlack`:
  primal objective, feasibility constraints, mode-`j` subproblem optimality, and optimal hinge
  slacks.
* `Papers.arxiv_2507_13012.gramOther`, `Papers.arxiv_2507_13012.gramSqrt`,
  `Papers.arxiv_2507_13012.gramInvSqrt`, `Papers.arxiv_2507_13012.tildeFactor`,
  `Papers.arxiv_2507_13012.tildeSampleMat`,
  `Papers.arxiv_2507_13012.trace_cp_reg_eq_dotProduct_vec_tildeFactor`,
  `Papers.arxiv_2507_13012.trace_cp_sample_eq_dotProduct_vec_tilde`:
  `A^{1/2}` / `A^{-1/2}` change-of-variables identities (Equations (3.14)–(3.16) and (3.18)–(3.20)).
* `Papers.arxiv_2507_13012.vecSubObj`, `Papers.arxiv_2507_13012.IsVecSubFeasible`,
  `Papers.arxiv_2507_13012.IsVecSubOpt`, `Papers.arxiv_2507_13012.isModeSubOpt_iff_isVecSubOpt`:
  vectorized mode-`j` subproblem (Equations (3.17), (3.21)) and bijective equivalence with the
  mode-`j` CP subproblem (Equations (3.12), (3.13)).
* `Papers.arxiv_2507_13012.sameMat`, `Papers.arxiv_2507_13012.oppMat`,
  `Papers.arxiv_2507_13012.sampleMatrix`, `Papers.arxiv_2507_13012.gramSampleMat`,
  `Papers.arxiv_2507_13012.sameKernelMat`, `Papers.arxiv_2507_13012.oppKernelMat`,
  `Papers.arxiv_2507_13012.primalHessian`, `Papers.arxiv_2507_13012.coeffHessian`,
  `Papers.arxiv_2507_13012.posDef_primalHessian`,
  `Papers.arxiv_2507_13012.posDef_coeffHessian_iff`:
  sample/kernel/Hessian matrices and exact characterization of positive definiteness.

## Source correspondence

Compiled source `STM1.tex` (`arXiv:2507.13012v1`):
* Equations (3.1)–(3.2) (L329–386): `hyperplaneVal`, `marginVec`, `marginMean`, `marginVar`,
  `marginVar_eq_sub_sq_sum`, `marginVar_eq_quadForm_centeringMat`, `marginVarDiag`.
* Equations (3.7)–(3.13) (L424–508): `lmdPrimalObj`, `IsLmdPrimalFeasible`, `IsModeSubOpt`.
* Equations (3.14)–(3.21) (L510–572): `gramOther`, `gramSqrt`, `gramInvSqrt`, `tildeFactor`,
  `tildeSampleMat`, `trace_cp_reg_eq_dotProduct_vec_tildeFactor`,
  `trace_cp_sample_eq_dotProduct_vec_tilde`, `vecSubObj`, `isModeSubOpt_iff_isVecSubOpt`.

## Formalization Notes

* Equation (3.2) (`STM1.tex:363-386`) simplifies the empirical margin variance to
  `((m - 1) / m^2) * ∑_p ⟨𝒲, 𝒳_p⟩^2`, omitting cross terms in `(∑_p γ_p)^2`. This module proves
  the exact centering-matrix identity `marginVar_eq_quadForm_centeringMat` and parameterizes the
  primal subproblems by a general symmetric positive semidefinite matrix `S`, supporting both
  `centeringMat` (true variance) and `diagVarMat` (paper surrogate). See
  `README.md#formalization-notes` and `ErrataAndWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2507_13012

open scoped Matrix

/-! ### 1. Hyperplanes, Margin Mean, and Exact vs. Diagonal Margin Variance -/

/-- Evaluation `f(𝒳) = ⟨𝒲, 𝒳⟩` of a linear tensor hyperplane defined by weight tensor `𝒲`. -/
def hyperplaneVal {M : ℕ} {I : Fin M → ℕ} (𝒲 𝒳 : Tensor I) : ℝ :=
  Matrix.frobeniusInner 𝒲 𝒳

/-- Definitional expansion of `hyperplaneVal`. -/
theorem hyperplaneVal_def {M : ℕ} {I : Fin M → ℕ} (𝒲 𝒳 : Tensor I) :
    hyperplaneVal 𝒲 𝒳 = Matrix.frobeniusInner 𝒲 𝒳 := by rfl

/-- Vector of inner products `p ↦ ⟨𝒲, 𝒳_p⟩` of a weight tensor `𝒲` against a sample family `𝒳`. -/
def innerVec {M m : ℕ} {I : Fin M → ℕ} (𝒳 : Fin m → Tensor I) (𝒲 : Tensor I) : Fin m → ℝ :=
  fun p ↦ Matrix.frobeniusInner 𝒲 (𝒳 p)

/-- Definitional expansion of `innerVec`. -/
theorem innerVec_def {M m : ℕ} {I : Fin M → ℕ} (𝒳 : Fin m → Tensor I) (𝒲 : Tensor I) :
    innerVec 𝒳 𝒲 = fun p ↦ Matrix.frobeniusInner 𝒲 (𝒳 p) := by rfl

/-- Entrywise evaluation of `innerVec`. -/
@[simp, grind =]
theorem innerVec_apply {M m : ℕ} {I : Fin M → ℕ} (𝒳 : Fin m → Tensor I) (𝒲 : Tensor I)
    (p : Fin m) :
    innerVec 𝒳 𝒲 p = Matrix.frobeniusInner 𝒲 (𝒳 p) := by rfl

/-- Pointwise margin vector `γ_p = y_p ⟨𝒲, 𝒳_p⟩` for a labeled tensor sample family. -/
def marginVec {M m : ℕ} {I : Fin M → ℕ} (y : Fin m → ℝ) (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) : Fin m → ℝ :=
  fun p ↦ y p * Matrix.frobeniusInner 𝒲 (𝒳 p)

/-- Definitional expansion of `marginVec`. -/
theorem marginVec_def {M m : ℕ} {I : Fin M → ℕ} (y : Fin m → ℝ) (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) :
    marginVec y 𝒳 𝒲 = fun p ↦ y p * Matrix.frobeniusInner 𝒲 (𝒳 p) := by rfl

/-- Entrywise evaluation of `marginVec`. -/
@[simp, grind =]
theorem marginVec_apply {M m : ℕ} {I : Fin M → ℕ} (y : Fin m → ℝ) (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) (p : Fin m) :
    marginVec y 𝒳 𝒲 p = y p * Matrix.frobeniusInner 𝒲 (𝒳 p) := by rfl

/-- Empirical margin mean `γ̄ = (1 / m) ∑_{p=1}^m y_p ⟨𝒲, 𝒳_p⟩`. -/
noncomputable def marginMean {M m : ℕ} {I : Fin M → ℕ} (y : Fin m → ℝ) (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) : ℝ :=
  (1 / (m : ℝ)) * ∑ p : Fin m, marginVec y 𝒳 𝒲 p

/-- Definitional expansion of `marginMean`. -/
theorem marginMean_def {M m : ℕ} {I : Fin M → ℕ} (y : Fin m → ℝ) (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) :
    marginMean y 𝒳 𝒲 = (1 / (m : ℝ)) * ∑ p : Fin m, marginVec y 𝒳 𝒲 p := by rfl

/-- Empirical margin variance `γ̂ = (1 / m) ∑_{p=1}^m (γ_p - γ̄)^2`. -/
noncomputable def marginVar {M m : ℕ} {I : Fin M → ℕ} (y : Fin m → ℝ) (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) : ℝ :=
  (1 / (m : ℝ)) * ∑ p : Fin m, (marginVec y 𝒳 𝒲 p - marginMean y 𝒳 𝒲) ^ 2

/-- Definitional expansion of `marginVar`. -/
theorem marginVar_def {M m : ℕ} {I : Fin M → ℕ} (y : Fin m → ℝ) (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) :
    marginVar y 𝒳 𝒲 =
      (1 / (m : ℝ)) * ∑ p : Fin m, (marginVec y 𝒳 𝒲 p - marginMean y 𝒳 𝒲) ^ 2 := by rfl

/-- The empirical margin variance is always nonnegative. -/
theorem marginVar_nonneg {M m : ℕ} {I : Fin M → ℕ} (y : Fin m → ℝ) (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) :
    0 ≤ marginVar y 𝒳 𝒲 := by
  rw [marginVar_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Simplified diagonal variance proxy `((m - 1) / m^2) ∑_p ⟨𝒲, 𝒳_p⟩^2`. -/
noncomputable def marginVarDiag {M m : ℕ} {I : Fin M → ℕ} (𝒳 : Fin m → Tensor I)
    (𝒲 : Tensor I) : ℝ :=
  (((m : ℝ) - 1) / (m : ℝ) ^ 2) * ∑ p : Fin m, Matrix.frobeniusInner 𝒲 (𝒳 p) ^ 2

/-- Definitional expansion of `marginVarDiag`. -/
theorem marginVarDiag_def {M m : ℕ} {I : Fin M → ℕ} (𝒳 : Fin m → Tensor I) (𝒲 : Tensor I) :
    marginVarDiag 𝒳 𝒲 =
      (((m : ℝ) - 1) / (m : ℝ) ^ 2) * ∑ p : Fin m, Matrix.frobeniusInner 𝒲 (𝒳 p) ^ 2 := by rfl

/-- Exact centering quadratic-form matrix `(1 / m) I_m - (1 / m^2) e eᵀ` representing the true
empirical variance `(1 / m) ∑_i (v_i - v̄)^2`. -/
noncomputable def centeringMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
    (1 / (m : ℝ) ^ 2) • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional expansion of `centeringMat`. -/
theorem centeringMat_def (m : ℕ) :
    centeringMat m =
      (1 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        (1 / (m : ℝ) ^ 2) • Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

/-- Entrywise evaluation of `centeringMat`. -/
@[simp, grind =]
theorem centeringMat_apply (m : ℕ) (i j : Fin m) :
    centeringMat m i j = (if i = j then 1 / (m : ℝ) else 0) - 1 / (m : ℝ) ^ 2 := by
  simp [centeringMat_def, Matrix.one_apply]

/-- `centeringMat m` is symmetric. -/
theorem isSymm_centeringMat (m : ℕ) : (centeringMat m).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, eq_comm]

private lemma isHermitian_of_isSymm {α : Type*} {A : Matrix α α ℝ} (h : A.IsSymm) :
    A.IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq

private lemma dotProduct_centeringMat_mulVec_sub_sq (m : ℕ) (v : Fin m → ℝ) :
    v ⬝ᵥ (centeringMat m *ᵥ v) =
      (1 / (m : ℝ)) * (∑ i : Fin m, v i ^ 2) - (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, v i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, centeringMat_apply, sub_mul, Finset.sum_sub_distrib,
    mul_sub, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sq]
    ring

/-- Quadratic form of `centeringMat m` equals the empirical variance of `v : Fin m → ℝ`. -/
theorem dotProduct_centeringMat_mulVec (m : ℕ) (v : Fin m → ℝ) :
    v ⬝ᵥ (centeringMat m *ᵥ v) =
      (1 / (m : ℝ)) * ∑ i : Fin m, (v i - (1 / (m : ℝ)) * ∑ j : Fin m, v j) ^ 2 := by
  rw [dotProduct_centeringMat_mulVec_sub_sq]
  by_cases hm : m = 0
  · subst hm; simp
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  set s := ∑ j : Fin m, v j
  have hexp : ∑ i : Fin m, (v i - (1 / (m : ℝ)) * s) ^ 2 =
      (∑ i : Fin m, v i ^ 2) - (2 / (m : ℝ)) * s ^ 2 + (1 / (m : ℝ)) * s ^ 2 := by
    have h1 : ∀ i : Fin m, (v i - (1 / (m : ℝ)) * s) ^ 2 =
        v i ^ 2 - (2 / (m : ℝ)) * s * v i + (1 / (m : ℝ) ^ 2) * s ^ 2 := fun i ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ∑ i : Fin m, v i = s := rfl
    rw [hs]
    field_simp [hmR]
  rw [hexp]
  field_simp [hmR]
  ring

/-- `centeringMat m` is positive semidefinite for all `m : ℕ`. -/
theorem posSemidef_centeringMat (m : ℕ) : (centeringMat m).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm (isSymm_centeringMat m), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_centeringMat_mulVec]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Diagonal variance weighting matrix `((m - 1) / m^2) I_m` associated with `marginVarDiag`. -/
noncomputable def diagVarMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (((m : ℝ) - 1) / (m : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional expansion of `diagVarMat`. -/
theorem diagVarMat_def (m : ℕ) :
    diagVarMat m = (((m : ℝ) - 1) / (m : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- Entrywise evaluation of `diagVarMat`. -/
@[simp, grind =]
theorem diagVarMat_apply (m : ℕ) (i j : Fin m) :
    diagVarMat m i j = if i = j then ((m : ℝ) - 1) / (m : ℝ) ^ 2 else 0 := by
  simp [diagVarMat_def, Matrix.one_apply]

/-- `diagVarMat m` is symmetric. -/
theorem isSymm_diagVarMat (m : ℕ) : (diagVarMat m).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, eq_comm]

/-- Quadratic form of `diagVarMat m` equals `((m - 1) / m^2) ∑_i v_i^2`. -/
theorem dotProduct_diagVarMat_mulVec (m : ℕ) (v : Fin m → ℝ) :
    v ⬝ᵥ (diagVarMat m *ᵥ v) = (((m : ℝ) - 1) / (m : ℝ) ^ 2) * ∑ i : Fin m, v i ^ 2 := by
  rw [diagVarMat_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp [dotProduct, sq]

/-- `diagVarMat m` is positive semidefinite for all `m ≥ 1`. -/
theorem posSemidef_diagVarMat {m : ℕ} (hm : 1 ≤ m) : (diagVarMat m).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm (isSymm_diagVarMat m), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_diagVarMat_mulVec]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact expansion of the empirical margin variance for binary labels `y_p ∈ {-1, 1}`:
`γ̂ = (1 / m) ∑_p ⟨𝒲, 𝒳_p⟩^2 - (1 / m^2) (∑_p y_p ⟨𝒲, 𝒳_p⟩)^2`. -/
theorem marginVar_eq_sub_sq_sum {M m : ℕ} {I : Fin M → ℕ} {y : Fin m → ℝ}
    (hy : ∀ p, y p ^ 2 = 1) (𝒳 : Fin m → Tensor I) (𝒲 : Tensor I) :
    marginVar y 𝒳 𝒲 =
      (1 / (m : ℝ)) * (∑ p : Fin m, Matrix.frobeniusInner 𝒲 (𝒳 p) ^ 2) -
        (1 / (m : ℝ) ^ 2) * (∑ p : Fin m, y p * Matrix.frobeniusInner 𝒲 (𝒳 p)) ^ 2 := by
  rw [marginVar_def, marginMean_def, ← dotProduct_centeringMat_mulVec,
    dotProduct_centeringMat_mulVec_sub_sq]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [marginVec_apply, mul_pow, hy p, one_mul]

/-- Exact centering-matrix quadratic form for the true margin variance when all class labels equal
a common sign `s ∈ {-1, 1}` (covering both positive class `y₁ = 1` and negative class `y₂ = -1`). -/
theorem marginVar_eq_quadForm_centeringMat {M m : ℕ} {I : Fin M → ℕ} {s : ℝ} (hs : s ^ 2 = 1)
    (𝒳 : Fin m → Tensor I) (𝒲 : Tensor I) :
    marginVar (fun _ ↦ s) 𝒳 𝒲 = innerVec 𝒳 𝒲 ⬝ᵥ (centeringMat m *ᵥ innerVec 𝒳 𝒲) := by
  rw [marginVar_eq_sub_sq_sum (fun _ ↦ hs), dotProduct_centeringMat_mulVec_sub_sq]
  simp only [innerVec_apply]
  congr 2
  rw [← Finset.mul_sum, mul_pow, hs, one_mul]

/-- Quadratic-form identity for the simplified diagonal variance proxy `marginVarDiag`. -/
theorem marginVarDiag_eq_quadForm_diagVarMat {M m : ℕ} {I : Fin M → ℕ}
    (𝒳 : Fin m → Tensor I) (𝒲 : Tensor I) :
    marginVarDiag 𝒳 𝒲 = innerVec 𝒳 𝒲 ⬝ᵥ (diagVarMat m *ᵥ innerVec 𝒳 𝒲) := by
  rw [marginVarDiag_def, dotProduct_diagVarMat_mulVec]
  rfl

/-! ### 2. Unified LMD-NPSTM Primal Optimization Problem -/

/-- Unified LMD-NPSTM primal objective for either hyperplane subproblem, parameterized by a
symmetric positive semidefinite variance weighting matrix `S` (`centeringMat` for the true
empirical margin variance, `diagVarMat` for the diagonal surrogate). -/
noncomputable def lmdPrimalObj {M m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ) (𝒲 : Tensor I) (ξ : Fin m_opp → ℝ) : ℝ :=
  (1 / 2) * (∑ p : Fin m_same, Matrix.frobeniusInner 𝒲 (X_same p) ^ 2) +
    (c_reg / 2) * Matrix.frobeniusNorm 𝒲 ^ 2 +
    lam_var * (innerVec X_opp 𝒲 ⬝ᵥ (S *ᵥ innerVec X_opp 𝒲)) -
    lam_mean * marginMean y_opp X_opp 𝒲 +
    c_slack * ∑ q : Fin m_opp, ξ q

/-- Definitional expansion of `lmdPrimalObj`. -/
theorem lmdPrimalObj_def {M m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ) (𝒲 : Tensor I) (ξ : Fin m_opp → ℝ) :
    lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean 𝒲 ξ =
      (1 / 2) * (∑ p : Fin m_same, Matrix.frobeniusInner 𝒲 (X_same p) ^ 2) +
        (c_reg / 2) * Matrix.frobeniusNorm 𝒲 ^ 2 +
        lam_var * (innerVec X_opp 𝒲 ⬝ᵥ (S *ᵥ innerVec X_opp 𝒲)) -
        lam_mean * marginMean y_opp X_opp 𝒲 +
        c_slack * ∑ q : Fin m_opp, ξ q := by rfl

/-- Specialization of `lmdPrimalObj` with `S = centeringMat m_opp` agrees verbatim with the true
margin-variance primal objective for uniform opposite-class labels `s ∈ {-1, 1}`. -/
theorem lmdPrimalObj_centeringMat {M m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    {s : ℝ} (hs : s ^ 2 = 1) (c_reg c_slack lam_var lam_mean : ℝ)
    (𝒲 : Tensor I) (ξ : Fin m_opp → ℝ) :
    lmdPrimalObj X_same X_opp (fun _ ↦ s) (centeringMat m_opp)
        c_reg c_slack lam_var lam_mean 𝒲 ξ =
      (1 / 2) * (∑ p : Fin m_same, Matrix.frobeniusInner 𝒲 (X_same p) ^ 2) +
        (c_reg / 2) * Matrix.frobeniusNorm 𝒲 ^ 2 +
        lam_var * marginVar (fun _ ↦ s) X_opp 𝒲 -
        lam_mean * marginMean (fun _ ↦ s) X_opp 𝒲 +
        c_slack * ∑ q : Fin m_opp, ξ q := by
  rw [lmdPrimalObj_def, marginVar_eq_quadForm_centeringMat hs]

/-- Specialization of `lmdPrimalObj` with `S = diagVarMat m_opp` matches the simplified
diagonal-variance objective using `marginVarDiag`. -/
theorem lmdPrimalObj_diagVarMat {M m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (c_reg c_slack lam_var lam_mean : ℝ)
    (𝒲 : Tensor I) (ξ : Fin m_opp → ℝ) :
    lmdPrimalObj X_same X_opp y_opp (diagVarMat m_opp)
        c_reg c_slack lam_var lam_mean 𝒲 ξ =
      (1 / 2) * (∑ p : Fin m_same, Matrix.frobeniusInner 𝒲 (X_same p) ^ 2) +
        (c_reg / 2) * Matrix.frobeniusNorm 𝒲 ^ 2 +
        lam_var * marginVarDiag X_opp 𝒲 -
        lam_mean * marginMean y_opp X_opp 𝒲 +
        c_slack * ∑ q : Fin m_opp, ξ q := by
  rw [lmdPrimalObj_def, marginVarDiag_eq_quadForm_diagVarMat]

/-- Primal feasibility constraints `-⟨𝒲, X_opp q⟩ + ξ q ≥ 1` and `ξ q ≥ 0` for all `q`. -/
def IsLmdPrimalFeasible {M m_opp : ℕ} {I : Fin M → ℕ}
    (X_opp : Fin m_opp → Tensor I) (𝒲 : Tensor I) (ξ : Fin m_opp → ℝ) : Prop :=
  (∀ q : Fin m_opp, 1 ≤ -Matrix.frobeniusInner 𝒲 (X_opp q) + ξ q) ∧
  (∀ q : Fin m_opp, 0 ≤ ξ q)

/-- Definitional expansion of `IsLmdPrimalFeasible`. -/
theorem isLmdPrimalFeasible_def {M m_opp : ℕ} {I : Fin M → ℕ}
    (X_opp : Fin m_opp → Tensor I) (𝒲 : Tensor I) (ξ : Fin m_opp → ℝ) :
    IsLmdPrimalFeasible X_opp 𝒲 ξ =
      ((∀ q : Fin m_opp, 1 ≤ -Matrix.frobeniusInner 𝒲 (X_opp q) + ξ q) ∧
        (∀ q : Fin m_opp, 0 ≤ ξ q)) := by rfl

/-- Characterization of `IsLmdPrimalFeasible`. -/
@[simp]
theorem isLmdPrimalFeasible_iff {M m_opp : ℕ} {I : Fin M → ℕ}
    {X_opp : Fin m_opp → Tensor I} {𝒲 : Tensor I} {ξ : Fin m_opp → ℝ} :
    IsLmdPrimalFeasible X_opp 𝒲 ξ ↔
      (∀ q : Fin m_opp, 1 ≤ -Matrix.frobeniusInner 𝒲 (X_opp q) + ξ q) ∧
      (∀ q : Fin m_opp, 0 ≤ ξ q) := by rfl

/-- Optimal hinge slack vector `ξ_q = max 0 (1 + z_q)` associated to inner products `z`. -/
def optSlack {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ :=
  fun q ↦ max 0 (1 + z q)

/-- Definitional expansion of `optSlack`. -/
theorem optSlack_def {m : ℕ} (z : Fin m → ℝ) :
    optSlack z = fun q ↦ max 0 (1 + z q) := by rfl

/-- Entrywise evaluation of `optSlack`. -/
@[simp, grind =]
theorem optSlack_apply {m : ℕ} (z : Fin m → ℝ) (q : Fin m) :
    optSlack z q = max 0 (1 + z q) := by rfl

/-- For any weight tensor `𝒲`, `(𝒲, optSlack (innerVec X_opp 𝒲))` is primal feasible. -/
theorem isLmdPrimalFeasible_optSlack {M m_opp : ℕ} {I : Fin M → ℕ}
    (X_opp : Fin m_opp → Tensor I) (𝒲 : Tensor I) :
    IsLmdPrimalFeasible X_opp 𝒲 (optSlack (innerVec X_opp 𝒲)) := by
  refine ⟨fun q ↦ ?_, fun q ↦ le_max_left 0 _⟩
  have h : 1 + Matrix.frobeniusInner 𝒲 (X_opp q) ≤ max 0 (1 + Matrix.frobeniusInner 𝒲 (X_opp q)) :=
    le_max_right 0 _
  simp only [optSlack_apply, innerVec_apply]
  linarith

/-- Any feasible slack vector dominates `optSlack` coordinatewise. -/
theorem optSlack_le_of_feasible {m : ℕ} {z ξ : Fin m → ℝ}
    (h1 : ∀ q, 1 ≤ -z q + ξ q) (h2 : ∀ q, 0 ≤ ξ q) (q : Fin m) :
    optSlack z q ≤ ξ q := by
  rw [optSlack_apply, max_le_iff]
  exact ⟨h2 q, by linarith [h1 q]⟩

/-- Optimality of `(Uj, ξ)` for the mode-`j` CP subproblem with all other mode factors `U k`
(`k ≠ j`) held fixed. -/
def IsModeSubOpt {M R m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M)
    (Uj : Matrix (Fin (I j)) (Fin R) ℝ) (ξ : Fin m_opp → ℝ) : Prop :=
  IsLmdPrimalFeasible X_opp (cpTensor (Function.update U j Uj)) ξ ∧
  ∀ (Vj : Matrix (Fin (I j)) (Fin R) ℝ) (η : Fin m_opp → ℝ),
    IsLmdPrimalFeasible X_opp (cpTensor (Function.update U j Vj)) η →
    lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
        (cpTensor (Function.update U j Uj)) ξ ≤
      lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
        (cpTensor (Function.update U j Vj)) η

/-- Definitional expansion of `IsModeSubOpt`. -/
theorem isModeSubOpt_def {M R m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M)
    (Uj : Matrix (Fin (I j)) (Fin R) ℝ) (ξ : Fin m_opp → ℝ) :
    IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U j Uj ξ =
      (IsLmdPrimalFeasible X_opp (cpTensor (Function.update U j Uj)) ξ ∧
        ∀ (Vj : Matrix (Fin (I j)) (Fin R) ℝ) (η : Fin m_opp → ℝ),
          IsLmdPrimalFeasible X_opp (cpTensor (Function.update U j Vj)) η →
          lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
              (cpTensor (Function.update U j Uj)) ξ ≤
            lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
              (cpTensor (Function.update U j Vj)) η) := by rfl

/-! ### 3. `A^{1/2}` Change of Variables and Mode-`j` Subproblem -/

/-- Gram matrix `A = (U^{(-j)})ᵀ U^{(-j)} ∈ ℝ^{R × R}` of the other-mode Khatri–Rao factor. -/
def gramOther {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  U_minusᵀ * U_minus

/-- Definitional expansion of `gramOther`. -/
theorem gramOther_def {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    gramOther U_minus = U_minusᵀ * U_minus := by rfl

/-- `gramOther U_minus` is always symmetric. -/
theorem isSymm_gramOther {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    (gramOther U_minus).IsSymm := by
  rw [gramOther_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `gramOther U_minus` is always positive semidefinite. -/
theorem posSemidef_gramOther {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    (gramOther U_minus).PosSemidef := by
  simpa [gramOther_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self U_minus

/-- `gramOther U_minus` is positive definite if and only if `U_minus` has full column rank
(injective `mulVec`). -/
theorem posDef_gramOther_iff_injective {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    (gramOther U_minus).PosDef ↔ Function.Injective U_minus.mulVec := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ v₁ v₂ hv
    by_contra hne
    have hsub : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
    have h0 := hpos hsub
    have hmv : U_minus *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    have hq : star (v₁ - v₂) ⬝ᵥ (gramOther U_minus *ᵥ (v₁ - v₂)) = 0 := by
      rw [gramOther_def, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero, dotProduct_zero]
    linarith
  · intro hinj
    refine ⟨isHermitian_of_isSymm (isSymm_gramOther U_minus), fun {v} hv ↦ ?_⟩
    have hmv : U_minus *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      exact hinj (by simpa [Matrix.mulVec_zero] using h0)
    have hdot : star v ⬝ᵥ (gramOther U_minus *ᵥ v) = (U_minus *ᵥ v) ⬝ᵥ (U_minus *ᵥ v) := by
      rw [star_trivial, gramOther_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hdot]
    exact Matrix.dotProduct_self_star_pos_iff.mpr hmv

/-- Symmetric positive semidefinite square root `A^{1/2}` of `gramOther U_minus`, built on
`Matrix.posSemidefRpow` (`PaperLib.Analysis.Matrix.FractionalPower`). -/
noncomputable def gramSqrt {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    Matrix (Fin R) (Fin R) ℝ :=
  Matrix.posSemidefRpow (1 / 2 : ℝ) (gramOther U_minus)

/-- Definitional expansion of `gramSqrt`. -/
theorem gramSqrt_def {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    gramSqrt U_minus = Matrix.posSemidefRpow (1 / 2 : ℝ) (gramOther U_minus) := by rfl

/-- Inverse square root `A^{-1/2}` of `gramOther U_minus`. -/
noncomputable def gramInvSqrt {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    Matrix (Fin R) (Fin R) ℝ :=
  Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (gramOther U_minus)

/-- Definitional expansion of `gramInvSqrt`. -/
theorem gramInvSqrt_def {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    gramInvSqrt U_minus = Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (gramOther U_minus) := by rfl

/-- `gramSqrt U_minus` is symmetric. -/
theorem isSymm_gramSqrt {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    (gramSqrt U_minus).IsSymm :=
  Matrix.isSymm_posSemidefRpow _ _

/-- `gramInvSqrt U_minus` is symmetric. -/
theorem isSymm_gramInvSqrt {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    (gramInvSqrt U_minus).IsSymm :=
  Matrix.isSymm_posSemidefRpow _ _

/-- `A^{1/2} A^{1/2} = A`. -/
theorem gramSqrt_mul_gramSqrt {d R : ℕ} (U_minus : Matrix (Fin d) (Fin R) ℝ) :
    gramSqrt U_minus * gramSqrt U_minus = gramOther U_minus := by
  have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by ring
  rw [gramSqrt_def, Matrix.posSemidefRpow_mul_posSemidefRpow (posSemidef_gramOther U_minus), h1]
  exact Matrix.posSemidefRpow_one (isHermitian_of_isSymm (isSymm_gramOther U_minus))

/-- `A^{1/2} A^{-1/2} = I` whenever `A = (U^{(-j)})ᵀ U^{(-j)}` is positive definite. -/
theorem gramSqrt_mul_gramInvSqrt {d R : ℕ} {U_minus : Matrix (Fin d) (Fin R) ℝ}
    (hA : (gramOther U_minus).PosDef) :
    gramSqrt U_minus * gramInvSqrt U_minus = 1 := by
  have h0 : (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 := by ring
  rw [gramSqrt_def, gramInvSqrt_def,
    Matrix.posSemidefRpow_mul_posSemidefRpow hA.posSemidef, h0]
  exact Matrix.posSemidefRpow_zero_of_posDef hA

/-- `A^{-1/2} A^{1/2} = I` whenever `A = (U^{(-j)})ᵀ U^{(-j)}` is positive definite. -/
theorem gramInvSqrt_mul_gramSqrt {d R : ℕ} {U_minus : Matrix (Fin d) (Fin R) ℝ}
    (hA : (gramOther U_minus).PosDef) :
    gramInvSqrt U_minus * gramSqrt U_minus = 1 := by
  have h0 : -(1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 := by ring
  rw [gramSqrt_def, gramInvSqrt_def,
    Matrix.posSemidefRpow_mul_posSemidefRpow hA.posSemidef, h0]
  exact Matrix.posSemidefRpow_zero_of_posDef hA

/-- Transformed factor matrix `Ũ^{(j)} = U^{(j)} A^{1/2}`. -/
noncomputable def tildeFactor {I_j d R : ℕ}
    (U_minus : Matrix (Fin d) (Fin R) ℝ) (Uj : Matrix (Fin I_j) (Fin R) ℝ) :
    Matrix (Fin I_j) (Fin R) ℝ :=
  Uj * gramSqrt U_minus

/-- Definitional expansion of `tildeFactor`. -/
theorem tildeFactor_def {I_j d R : ℕ}
    (U_minus : Matrix (Fin d) (Fin R) ℝ) (Uj : Matrix (Fin I_j) (Fin R) ℝ) :
    tildeFactor U_minus Uj = Uj * gramSqrt U_minus := by rfl

/-- Transformed data matrix `X̃^{(j)} = X^{(j)} U^{(-j)} A^{-1/2}`. -/
noncomputable def tildeSampleMat {I_j d R : ℕ}
    (U_minus : Matrix (Fin d) (Fin R) ℝ) (Xj : Matrix (Fin I_j) (Fin d) ℝ) :
    Matrix (Fin I_j) (Fin R) ℝ :=
  Xj * U_minus * gramInvSqrt U_minus

/-- Definitional expansion of `tildeSampleMat`. -/
theorem tildeSampleMat_def {I_j d R : ℕ}
    (U_minus : Matrix (Fin d) (Fin R) ℝ) (Xj : Matrix (Fin I_j) (Fin d) ℝ) :
    tildeSampleMat U_minus Xj = Xj * U_minus * gramInvSqrt U_minus := by rfl

/-- Recovery of `U^{(j)}` from `Ũ^{(j)}`: `Ũ^{(j)} A^{-1/2} = U^{(j)}` when `A ≻ 0`. -/
theorem tildeFactor_mul_gramInvSqrt {I_j d R : ℕ} {U_minus : Matrix (Fin d) (Fin R) ℝ}
    (hA : (gramOther U_minus).PosDef) (Uj : Matrix (Fin I_j) (Fin R) ℝ) :
    tildeFactor U_minus Uj * gramInvSqrt U_minus = Uj := by
  rw [tildeFactor_def, Matrix.mul_assoc, gramSqrt_mul_gramInvSqrt hA, Matrix.mul_one]

/-- Inverse direction: `tildeFactor U_minus (W * A^{-1/2}) = W` when `A ≻ 0`. -/
theorem tildeFactor_of_mul_gramInvSqrt {I_j d R : ℕ} {U_minus : Matrix (Fin d) (Fin R) ℝ}
    (hA : (gramOther U_minus).PosDef) (W : Matrix (Fin I_j) (Fin R) ℝ) :
    tildeFactor U_minus (W * gramInvSqrt U_minus) = W := by
  rw [tildeFactor_def, Matrix.mul_assoc, gramInvSqrt_mul_gramSqrt hA, Matrix.mul_one]

/-- Regularization trace identity under the `A^{1/2}` change of variables:
`Tr(U^{(j)} (U^{(-j)})ᵀ U^{(-j)} (U^{(j)})ᵀ) = vec(Ũ^{(j)})ᵀ vec(Ũ^{(j)})`. -/
theorem trace_cp_reg_eq_dotProduct_vec_tildeFactor {I_j d R : ℕ}
    (U_minus : Matrix (Fin d) (Fin R) ℝ) (Uj : Matrix (Fin I_j) (Fin R) ℝ) :
    (Uj * U_minusᵀ * (Uj * U_minusᵀ)ᵀ).trace =
      (tildeFactor U_minus Uj).vec ⬝ᵥ (tildeFactor U_minus Uj).vec := by
  rw [dotProduct_vec_eq_trace_mul_transpose, tildeFactor_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_gramSqrt U_minus).eq]
  have h1 : Uj * U_minusᵀ * (U_minus * Ujᵀ) = Uj * (gramOther U_minus) * Ujᵀ := by
    simp only [gramOther_def, Matrix.mul_assoc]
  have h2 : Uj * gramSqrt U_minus * (gramSqrt U_minus * Ujᵀ) =
      Uj * (gramSqrt U_minus * gramSqrt U_minus) * Ujᵀ := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2, gramSqrt_mul_gramSqrt]

/-- Data inner-product identity under the `A^{1/2}` / `A^{-1/2}` change of variables:
`Tr(U^{(j)} (U^{(-j)})ᵀ (X^{(j)})ᵀ) = vec(Ũ^{(j)})ᵀ vec(X̃^{(j)})`
whenever `A = (U^{(-j)})ᵀ U^{(-j)}` is positive definite. -/
theorem trace_cp_sample_eq_dotProduct_vec_tilde {I_j d R : ℕ}
    {U_minus : Matrix (Fin d) (Fin R) ℝ} (hA : (gramOther U_minus).PosDef)
    (Uj : Matrix (Fin I_j) (Fin R) ℝ) (Xj : Matrix (Fin I_j) (Fin d) ℝ) :
    (Uj * U_minusᵀ * Xjᵀ).trace =
      (tildeFactor U_minus Uj).vec ⬝ᵥ (tildeSampleMat U_minus Xj).vec := by
  rw [dotProduct_vec_eq_trace_mul_transpose, tildeFactor_def, tildeSampleMat_def,
    Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_gramInvSqrt U_minus).eq]
  have h : Uj * gramSqrt U_minus * (gramInvSqrt U_minus * (U_minusᵀ * Xjᵀ)) =
      Uj * (gramSqrt U_minus * gramInvSqrt U_minus) * (U_minusᵀ * Xjᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [h, gramSqrt_mul_gramInvSqrt hA, Matrix.mul_one, Matrix.mul_assoc]

/-- Vectorized transformed sample `vec(X̃^{(j)}) : Fin R × Fin (I j) → ℝ` for mode `j`. -/
noncomputable def tildeSampleVec {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M) (𝒳 : Tensor I) :
    Fin R × Fin (I j) → ℝ :=
  (tildeSampleMat (otherModesKhatriRao U j) (modeMatricize j 𝒳)).vec

/-- Definitional expansion of `tildeSampleVec`. -/
theorem tildeSampleVec_def {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M) (𝒳 : Tensor I) :
    tildeSampleVec U j 𝒳 =
      (tildeSampleMat (otherModesKhatriRao U j) (modeMatricize j 𝒳)).vec := by rfl

/-- Tensor inner product between a CP weight tensor (with mode `j` updated to `Uj`) and a sample
tensor `𝒳` equals `vec(Ũ^{(j)}) ⬝ᵥ vec(X̃^{(j)})`. -/
theorem frobeniusInner_cpTensor_update_eq_dotProduct_tilde {M R : ℕ} {I : Fin M → ℕ}
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef)
    (Uj : Matrix (Fin (I j)) (Fin R) ℝ) (𝒳 : Tensor I) :
    Matrix.frobeniusInner (cpTensor (Function.update U j Uj)) 𝒳 =
      (tildeFactor (otherModesKhatriRao U j) Uj).vec ⬝ᵥ tildeSampleVec U j 𝒳 := by
  rw [frobeniusInner_eq_trace_modeMatricize_mul_transpose j, modeMatricize_cpTensor,
    Function.update_self, otherModesKhatriRao_update_self, tildeSampleVec_def]
  exact trace_cp_sample_eq_dotProduct_vec_tilde hA Uj (modeMatricize j 𝒳)

/-- Squared Frobenius norm of a CP weight tensor (with mode `j` updated to `Uj`) equals
`vec(Ũ^{(j)}) ⬝ᵥ vec(Ũ^{(j)})`. -/
theorem sq_frobeniusNorm_cpTensor_update_eq_dotProduct_tilde {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M)
    (Uj : Matrix (Fin (I j)) (Fin R) ℝ) :
    Matrix.frobeniusNorm (cpTensor (Function.update U j Uj)) ^ 2 =
      (tildeFactor (otherModesKhatriRao U j) Uj).vec ⬝ᵥ
        (tildeFactor (otherModesKhatriRao U j) Uj).vec := by
  rw [sq_frobeniusNorm_eq_trace_modeMatricize_mul_transpose j, modeMatricize_cpTensor,
    Function.update_self, otherModesKhatriRao_update_self]
  exact trace_cp_reg_eq_dotProduct_vec_tildeFactor (otherModesKhatriRao U j) Uj

/-! ### 4. Vectorized Subproblem and Sample/Hessian Matrices -/

section SampleMatrices
variable {ι : Type*} {m_same m_opp : ℕ}

/-- Matrix `X̃ : Matrix ι (Fin m_same) ℝ` whose columns are the vectorized same-class samples. -/
def sameMat (X_vec : Fin m_same → ι → ℝ) : Matrix ι (Fin m_same) ℝ :=
  Matrix.of fun i p ↦ X_vec p i

/-- Definitional expansion of `sameMat`. -/
theorem sameMat_def (X_vec : Fin m_same → ι → ℝ) :
    sameMat X_vec = Matrix.of fun i p ↦ X_vec p i := by rfl

/-- Entrywise evaluation of `sameMat`. -/
@[simp, grind =]
theorem sameMat_apply (X_vec : Fin m_same → ι → ℝ) (i : ι) (p : Fin m_same) :
    sameMat X_vec i p = X_vec p i := by rfl

/-- Matrix `Ỹ : Matrix ι (Fin m_opp) ℝ` whose columns are the vectorized opposite-class samples. -/
def oppMat (Y_vec : Fin m_opp → ι → ℝ) : Matrix ι (Fin m_opp) ℝ :=
  Matrix.of fun i q ↦ Y_vec q i

/-- Definitional expansion of `oppMat`. -/
theorem oppMat_def (Y_vec : Fin m_opp → ι → ℝ) :
    oppMat Y_vec = Matrix.of fun i q ↦ Y_vec q i := by rfl

/-- Entrywise evaluation of `oppMat`. -/
@[simp, grind =]
theorem oppMat_apply (Y_vec : Fin m_opp → ι → ℝ) (i : ι) (q : Fin m_opp) :
    oppMat Y_vec i q = Y_vec q i := by rfl

/-- Combined sample matrix `V^{(j)} ∈ ℝ^{ι × (m_same + m_opp)}` whose columns are all transformed
samples `X_vec` followed by `Y_vec`. -/
def sampleMatrix (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) :
    Matrix ι (Fin m_same ⊕ Fin m_opp) ℝ :=
  Matrix.of fun i s ↦ Sum.elim X_vec Y_vec s i

/-- Definitional expansion of `sampleMatrix`. -/
theorem sampleMatrix_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) :
    sampleMatrix X_vec Y_vec = Matrix.of fun i s ↦ Sum.elim X_vec Y_vec s i := by rfl

/-- Entrywise evaluation of `sampleMatrix` on left (same-class) columns. -/
@[simp, grind =]
theorem sampleMatrix_apply_inl (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (i : ι) (p : Fin m_same) :
    sampleMatrix X_vec Y_vec i (Sum.inl p) = X_vec p i := by rfl

/-- Entrywise evaluation of `sampleMatrix` on right (opposite-class) columns. -/
@[simp, grind =]
theorem sampleMatrix_apply_inr (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (i : ι) (q : Fin m_opp) :
    sampleMatrix X_vec Y_vec i (Sum.inr q) = Y_vec q i := by rfl

/-- Primal-space quadratic Hessian `Q = X̃ X̃ᵀ + c_reg I + 2 λ_var Ỹ S Ỹᵀ` in `w`-space. -/
def primalHessian [DecidableEq ι] (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg lam_var : ℝ) : Matrix ι ι ℝ :=
  sameMat X_vec * (sameMat X_vec)ᵀ + c_reg • (1 : Matrix ι ι ℝ) +
    (2 * lam_var) • (oppMat Y_vec * S * (oppMat Y_vec)ᵀ)

/-- Definitional expansion of `primalHessian`. -/
theorem primalHessian_def [DecidableEq ι] (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg lam_var : ℝ) :
    primalHessian X_vec Y_vec S c_reg lam_var =
      sameMat X_vec * (sameMat X_vec)ᵀ + c_reg • (1 : Matrix ι ι ℝ) +
        (2 * lam_var) • (oppMat Y_vec * S * (oppMat Y_vec)ᵀ) := by rfl

end SampleMatrices

section VectorizedSubproblem
variable {ι : Type*} [Fintype ι] {m_same m_opp : ℕ}

/-- Applying `(sameMat X_vec)ᵀ` to `w` produces the vector of inner products `p ↦ w ⬝ᵥ X_vec p`. -/
@[simp]
theorem transpose_sameMat_mulVec (X_vec : Fin m_same → ι → ℝ) (w : ι → ℝ) (p : Fin m_same) :
    ((sameMat X_vec)ᵀ *ᵥ w) p = w ⬝ᵥ X_vec p := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sameMat_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Applying `(oppMat Y_vec)ᵀ` to `w` produces the vector of inner products `q ↦ w ⬝ᵥ Y_vec q`. -/
@[simp]
theorem transpose_oppMat_mulVec (Y_vec : Fin m_opp → ι → ℝ) (w : ι → ℝ) (q : Fin m_opp) :
    ((oppMat Y_vec)ᵀ *ᵥ w) q = w ⬝ᵥ Y_vec q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, oppMat_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Gram matrix `K = (V^{(j)})ᵀ V^{(j)}` of all transformed samples. -/
def gramSampleMat (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) :
    Matrix (Fin m_same ⊕ Fin m_opp) (Fin m_same ⊕ Fin m_opp) ℝ :=
  (sampleMatrix X_vec Y_vec)ᵀ * sampleMatrix X_vec Y_vec

/-- Definitional expansion of `gramSampleMat`. -/
theorem gramSampleMat_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) :
    gramSampleMat X_vec Y_vec = (sampleMatrix X_vec Y_vec)ᵀ * sampleMatrix X_vec Y_vec := by rfl

/-- Same-class kernel matrix `K₁ = X̃ᵀ V^{(j)}` / `K₂ = Ȳᵀ V^{(j)}`. -/
def sameKernelMat (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) :
    Matrix (Fin m_same) (Fin m_same ⊕ Fin m_opp) ℝ :=
  (sameMat X_vec)ᵀ * sampleMatrix X_vec Y_vec

/-- Definitional expansion of `sameKernelMat`. -/
theorem sameKernelMat_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) :
    sameKernelMat X_vec Y_vec = (sameMat X_vec)ᵀ * sampleMatrix X_vec Y_vec := by rfl

/-- Opposite-class kernel matrix `M₁ = Ỹᵀ V^{(j)}` / `M₂ = X̄ᵀ V^{(j)}`. -/
def oppKernelMat (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) :
    Matrix (Fin m_opp) (Fin m_same ⊕ Fin m_opp) ℝ :=
  (oppMat Y_vec)ᵀ * sampleMatrix X_vec Y_vec

/-- Definitional expansion of `oppKernelMat`. -/
theorem oppKernelMat_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) :
    oppKernelMat X_vec Y_vec = (oppMat Y_vec)ᵀ * sampleMatrix X_vec Y_vec := by rfl

/-- Objective of the vectorized mode-`j` subproblem. -/
noncomputable def vecSubObj (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ) (w : ι → ℝ) (ξ : Fin m_opp → ℝ) : ℝ :=
  (1 / 2) * (∑ p : Fin m_same, (w ⬝ᵥ X_vec p) ^ 2) +
    (c_reg / 2) * (w ⬝ᵥ w) +
    lam_var * (((oppMat Y_vec)ᵀ *ᵥ w) ⬝ᵥ (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w))) -
    (lam_mean / (m_opp : ℝ)) * (∑ q : Fin m_opp, y_opp q * (w ⬝ᵥ Y_vec q)) +
    c_slack * ∑ q : Fin m_opp, ξ q

/-- Definitional expansion of `vecSubObj`. -/
theorem vecSubObj_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ) (w : ι → ℝ) (ξ : Fin m_opp → ℝ) :
    vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ =
      (1 / 2) * (∑ p : Fin m_same, (w ⬝ᵥ X_vec p) ^ 2) +
        (c_reg / 2) * (w ⬝ᵥ w) +
        lam_var * (((oppMat Y_vec)ᵀ *ᵥ w) ⬝ᵥ (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w))) -
        (lam_mean / (m_opp : ℝ)) * (∑ q : Fin m_opp, y_opp q * (w ⬝ᵥ Y_vec q)) +
        c_slack * ∑ q : Fin m_opp, ξ q := by rfl

/-- Feasibility predicate for the vectorized mode-`j` subproblem:
`-wᵀ Y_vec q + ξ q ≥ 1` and `ξ q ≥ 0` for all `q`. -/
def IsVecSubFeasible (Y_vec : Fin m_opp → ι → ℝ) (w : ι → ℝ) (ξ : Fin m_opp → ℝ) : Prop :=
  (∀ q : Fin m_opp, 1 ≤ -(w ⬝ᵥ Y_vec q) + ξ q) ∧ (∀ q : Fin m_opp, 0 ≤ ξ q)

/-- Definitional expansion of `IsVecSubFeasible`. -/
theorem isVecSubFeasible_def (Y_vec : Fin m_opp → ι → ℝ) (w : ι → ℝ) (ξ : Fin m_opp → ℝ) :
    IsVecSubFeasible Y_vec w ξ =
      ((∀ q : Fin m_opp, 1 ≤ -(w ⬝ᵥ Y_vec q) + ξ q) ∧ (∀ q : Fin m_opp, 0 ≤ ξ q)) := by rfl

/-- Characterization of `IsVecSubFeasible`. -/
@[simp]
theorem isVecSubFeasible_iff {Y_vec : Fin m_opp → ι → ℝ} {w : ι → ℝ} {ξ : Fin m_opp → ℝ} :
    IsVecSubFeasible Y_vec w ξ ↔
      (∀ q : Fin m_opp, 1 ≤ -(w ⬝ᵥ Y_vec q) + ξ q) ∧ (∀ q : Fin m_opp, 0 ≤ ξ q) := by rfl

/-- Optimality predicate for the vectorized mode-`j` subproblem. -/
def IsVecSubOpt (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ) (w : ι → ℝ) (ξ : Fin m_opp → ℝ) : Prop :=
  IsVecSubFeasible Y_vec w ξ ∧
  ∀ (w' : ι → ℝ) (η : Fin m_opp → ℝ), IsVecSubFeasible Y_vec w' η →
    vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ ≤
      vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w' η

/-- Definitional expansion of `IsVecSubOpt`. -/
theorem isVecSubOpt_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ) (w : ι → ℝ) (ξ : Fin m_opp → ℝ) :
    IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ =
      (IsVecSubFeasible Y_vec w ξ ∧
        ∀ (w' : ι → ℝ) (η : Fin m_opp → ℝ), IsVecSubFeasible Y_vec w' η →
          vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ ≤
            vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w' η) := by rfl

/-- Coefficient-space quadratic Hessian `G = K₁ᵀ K₁ + c_reg K + 2 λ_var M₁ᵀ S M₁` in `β`-space. -/
def coeffHessian (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg lam_var : ℝ) :
    Matrix (Fin m_same ⊕ Fin m_opp) (Fin m_same ⊕ Fin m_opp) ℝ :=
  (sameKernelMat X_vec Y_vec)ᵀ * sameKernelMat X_vec Y_vec +
    c_reg • gramSampleMat X_vec Y_vec +
    (2 * lam_var) • ((oppKernelMat X_vec Y_vec)ᵀ * S * oppKernelMat X_vec Y_vec)

/-- Definitional expansion of `coeffHessian`. -/
theorem coeffHessian_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg lam_var : ℝ) :
    coeffHessian X_vec Y_vec S c_reg lam_var =
      (sameKernelMat X_vec Y_vec)ᵀ * sameKernelMat X_vec Y_vec +
        c_reg • gramSampleMat X_vec Y_vec +
        (2 * lam_var) • ((oppKernelMat X_vec Y_vec)ᵀ * S * oppKernelMat X_vec Y_vec) := by rfl

/-- Congruence identity `G = Vᵀ Q V` linking the coefficient-space Hessian to the primal-space
Hessian. -/
theorem coeffHessian_eq_transpose_mul_primalHessian_mul [DecidableEq ι]
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg lam_var : ℝ) :
    coeffHessian X_vec Y_vec S c_reg lam_var =
      (sampleMatrix X_vec Y_vec)ᵀ * primalHessian X_vec Y_vec S c_reg lam_var *
        sampleMatrix X_vec Y_vec := by
  simp only [coeffHessian_def, primalHessian_def, sameKernelMat_def, oppKernelMat_def,
    gramSampleMat_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Quadratic-form expansion of `primalHessian` matches the quadratic terms of `vecSubObj`. -/
theorem dotProduct_primalHessian_mulVec [DecidableEq ι]
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg lam_var : ℝ) (w : ι → ℝ) :
    (1 / 2) * (w ⬝ᵥ (primalHessian X_vec Y_vec S c_reg lam_var *ᵥ w)) =
      (1 / 2) * (∑ p : Fin m_same, (w ⬝ᵥ X_vec p) ^ 2) +
        (c_reg / 2) * (w ⬝ᵥ w) +
        lam_var * (((oppMat Y_vec)ᵀ *ᵥ w) ⬝ᵥ (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w))) := by
  rw [primalHessian_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : w ⬝ᵥ ((sameMat X_vec * (sameMat X_vec)ᵀ) *ᵥ w) =
      ∑ p : Fin m_same, (w ⬝ᵥ X_vec p) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.transpose_transpose (sameMat X_vec), Matrix.vecMul_transpose,
      Matrix.transpose_transpose]
    simp only [dotProduct, transpose_sameMat_mulVec, sq]
  have h2 : w ⬝ᵥ ((oppMat Y_vec * S * (oppMat Y_vec)ᵀ) *ᵥ w) =
      ((oppMat Y_vec)ᵀ *ᵥ w) ⬝ᵥ (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose (oppMat Y_vec),
      Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [h1, h2]
  ring

omit [Fintype ι] in
/-- `primalHessian` is unconditionally symmetric positive definite whenever `0 < c_reg`,
`0 ≤ lam_var`, and `S` is positive semidefinite (no sample-rank restriction needed). -/
theorem posDef_primalHessian [Finite ι] [DecidableEq ι]
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    {S : Matrix (Fin m_opp) (Fin m_opp) ℝ} (hS : S.PosSemidef)
    {c_reg lam_var : ℝ} (hc : 0 < c_reg) (hlam : 0 ≤ lam_var) :
    (primalHessian X_vec Y_vec S c_reg lam_var).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsymm : (primalHessian X_vec Y_vec S c_reg lam_var).IsSymm := by
    rw [primalHessian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, hS.isHermitian.isSymm.eq, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm hsymm, fun {w} hw ↦ ?_⟩
  have hq := dotProduct_primalHessian_mulVec X_vec Y_vec S c_reg lam_var w
  have h1 : 0 ≤ ∑ p : Fin m_same, (w ⬝ᵥ X_vec p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 < w ⬝ᵥ w := Matrix.dotProduct_self_star_pos_iff.mpr hw
  have hSdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 ((oppMat Y_vec)ᵀ *ᵥ w)
  have h3 : 0 ≤ ((oppMat Y_vec)ᵀ *ᵥ w) ⬝ᵥ (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w)) := by
    simpa [star_trivial] using hSdot
  have hhalf : 0 < (1 / 2) * (w ⬝ᵥ (primalHessian X_vec Y_vec S c_reg lam_var *ᵥ w)) := by
    rw [hq]
    have hreg : 0 < (c_reg / 2) * (w ⬝ᵥ w) := mul_pos (half_pos hc) h2
    have hvar : 0 ≤ lam_var * (((oppMat Y_vec)ᵀ *ᵥ w) ⬝ᵥ (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w))) :=
      mul_nonneg hlam h3
    linarith
  rw [star_trivial]
  linarith

/-- `coeffHessian` is always symmetric positive semidefinite for `0 ≤ c_reg`, `0 ≤ lam_var`, and
positive semidefinite `S`. -/
theorem posSemidef_coeffHessian
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    {S : Matrix (Fin m_opp) (Fin m_opp) ℝ} (hS : S.PosSemidef)
    {c_reg lam_var : ℝ} (hc : 0 ≤ c_reg) (hlam : 0 ≤ lam_var) :
    (coeffHessian X_vec Y_vec S c_reg lam_var).PosSemidef := by
  classical
  have hsymm : (coeffHessian X_vec Y_vec S c_reg lam_var).IsSymm := by
    rw [coeffHessian_eq_transpose_mul_primalHessian_mul]
    have hQ : (primalHessian X_vec Y_vec S c_reg lam_var).IsSymm := by
      rw [primalHessian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, hS.isHermitian.isSymm.eq, Matrix.mul_assoc]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQ.eq, Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm hsymm, fun β ↦ ?_⟩
  rw [star_trivial, coeffHessian_eq_transpose_mul_primalHessian_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  set w := sampleMatrix X_vec Y_vec *ᵥ β
  have hq := dotProduct_primalHessian_mulVec X_vec Y_vec S c_reg lam_var w
  have h1 : 0 ≤ ∑ p : Fin m_same, (w ⬝ᵥ X_vec p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  have hSdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 ((oppMat Y_vec)ᵀ *ᵥ w)
  have h3 : 0 ≤ ((oppMat Y_vec)ᵀ *ᵥ w) ⬝ᵥ (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w)) := by
    simpa [star_trivial] using hSdot
  have hreg : 0 ≤ (c_reg / 2) * (w ⬝ᵥ w) := mul_nonneg (div_nonneg hc (by norm_num)) h2
  linarith [hreg, mul_nonneg hlam h3]

/-- Exact characterization of when `G = coeffHessian` is positive definite (and hence nonsingular):
for `0 < c_reg`, `0 ≤ lam_var`, and `S.PosSemidef`, `G` is positive definite if and only if the
sample matrix `V^{(j)}` has full column rank (`Function.Injective V.mulVec`). -/
theorem posDef_coeffHessian_iff
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    {S : Matrix (Fin m_opp) (Fin m_opp) ℝ} (hS : S.PosSemidef)
    {c_reg lam_var : ℝ} (hc : 0 < c_reg) (hlam : 0 ≤ lam_var) :
    (coeffHessian X_vec Y_vec S c_reg lam_var).PosDef ↔
      Function.Injective (sampleMatrix X_vec Y_vec).mulVec := by
  classical
  have hQ : (primalHessian X_vec Y_vec S c_reg lam_var).PosDef :=
    posDef_primalHessian X_vec Y_vec hS hc hlam
  have hQdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hG⟩ β₁ β₂ hβ
    by_contra hne
    have hsub : β₁ - β₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hG hsub
    have hmv : sampleMatrix X_vec Y_vec *ᵥ (β₁ - β₂) = 0 := by
      rw [Matrix.mulVec_sub, hβ, sub_self]
    have hzero :
        star (β₁ - β₂) ⬝ᵥ (coeffHessian X_vec Y_vec S c_reg lam_var *ᵥ (β₁ - β₂)) = 0 := by
      rw [coeffHessian_eq_transpose_mul_primalHessian_mul, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero,
        Matrix.mulVec_zero, dotProduct_zero]
    linarith
  · intro hinj
    refine ⟨(posSemidef_coeffHessian X_vec Y_vec hS hc.le hlam).isHermitian, fun {β} hβ ↦ ?_⟩
    rw [star_trivial, coeffHessian_eq_transpose_mul_primalHessian_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    have hw : sampleMatrix X_vec Y_vec *ᵥ β ≠ 0 := by
      intro h0
      exact hβ (hinj (by simpa [Matrix.mulVec_zero] using h0))
    simpa [star_trivial] using hQdot hw

end VectorizedSubproblem

/-! ### 5. Equivalence of Mode-`j` CP Subproblem and Vectorized Subproblem -/

/-- The mode-`j` CP primal objective equals the vectorized subproblem objective evaluated at
`w = vec(Ũ^{(j)})`. -/
theorem lmdPrimalObj_cpTensor_update_eq_vecSubObj {M R m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef)
    (Uj : Matrix (Fin (I j)) (Fin R) ℝ) (ξ : Fin m_opp → ℝ) :
    lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
        (cpTensor (Function.update U j Uj)) ξ =
      vecSubObj (fun p ↦ tildeSampleVec U j (X_same p)) (fun q ↦ tildeSampleVec U j (X_opp q))
        y_opp S c_reg c_slack lam_var lam_mean
        (tildeFactor (otherModesKhatriRao U j) Uj).vec ξ := by
  rw [lmdPrimalObj_def, vecSubObj_def, marginMean_def,
    sq_frobeniusNorm_cpTensor_update_eq_dotProduct_tilde]
  have hsame : ∀ p : Fin m_same,
      Matrix.frobeniusInner (cpTensor (Function.update U j Uj)) (X_same p) =
        (tildeFactor (otherModesKhatriRao U j) Uj).vec ⬝ᵥ tildeSampleVec U j (X_same p) :=
    fun p ↦ frobeniusInner_cpTensor_update_eq_dotProduct_tilde hA Uj (X_same p)
  have hopp : ∀ q : Fin m_opp,
      Matrix.frobeniusInner (cpTensor (Function.update U j Uj)) (X_opp q) =
        (tildeFactor (otherModesKhatriRao U j) Uj).vec ⬝ᵥ tildeSampleVec U j (X_opp q) :=
    fun q ↦ frobeniusInner_cpTensor_update_eq_dotProduct_tilde hA Uj (X_opp q)
  have hvec_eq : innerVec X_opp (cpTensor (Function.update U j Uj)) =
      (oppMat (fun q ↦ tildeSampleVec U j (X_opp q)))ᵀ *ᵥ
        (tildeFactor (otherModesKhatriRao U j) Uj).vec := by
    funext q
    rw [innerVec_apply, transpose_oppMat_mulVec, hopp q]
  simp_rw [hsame, marginVec_apply, hopp, hvec_eq]
  ring

/-- Mode-`j` CP primal feasibility is equivalent to vectorized subproblem feasibility at
`w = vec(Ũ^{(j)})`. -/
theorem isLmdPrimalFeasible_cpTensor_update_iff_vec {M R m_opp : ℕ} {I : Fin M → ℕ}
    (X_opp : Fin m_opp → Tensor I)
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef)
    (Uj : Matrix (Fin (I j)) (Fin R) ℝ) (ξ : Fin m_opp → ℝ) :
    IsLmdPrimalFeasible X_opp (cpTensor (Function.update U j Uj)) ξ ↔
      IsVecSubFeasible (fun q ↦ tildeSampleVec U j (X_opp q))
        (tildeFactor (otherModesKhatriRao U j) Uj).vec ξ := by
  simp only [isLmdPrimalFeasible_iff, isVecSubFeasible_iff,
    frobeniusInner_cpTensor_update_eq_dotProduct_tilde hA]

/-- Bijective optimality equivalence between the mode-`j` CP subproblem and the vectorized
subproblem: `(Uj, ξ)` is optimal for mode `j` if and only if `(vec(Ũ^{(j)}), ξ)` is optimal for the
vectorized subproblem. -/
theorem isModeSubOpt_iff_isVecSubOpt {M R m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef)
    (Uj : Matrix (Fin (I j)) (Fin R) ℝ) (ξ : Fin m_opp → ℝ) :
    IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U j Uj ξ ↔
      IsVecSubOpt (fun p ↦ tildeSampleVec U j (X_same p))
        (fun q ↦ tildeSampleVec U j (X_opp q)) y_opp S c_reg c_slack lam_var lam_mean
        (tildeFactor (otherModesKhatriRao U j) Uj).vec ξ := by
  rw [isModeSubOpt_def, isVecSubOpt_def,
    isLmdPrimalFeasible_cpTensor_update_iff_vec X_opp hA]
  refine and_congr_right fun _ ↦ ⟨fun h w' η hη ↦ ?_, fun h Vj η hη ↦ ?_⟩
  · set Wmat : Matrix (Fin (I j)) (Fin R) ℝ := (Matrix.vecLinearEquiv ℝ (Fin (I j)) (Fin R)).symm w'
    set Vj := Wmat * gramInvSqrt (otherModesKhatriRao U j)
    have htilde : (tildeFactor (otherModesKhatriRao U j) Vj).vec = w' := by
      rw [tildeFactor_of_mul_gramInvSqrt hA, ← Matrix.coe_vecLinearEquiv (R := ℝ)]
      exact (Matrix.vecLinearEquiv ℝ (Fin (I j)) (Fin R)).apply_symm_apply w'
    have hfeas : IsLmdPrimalFeasible X_opp (cpTensor (Function.update U j Vj)) η := by
      rw [isLmdPrimalFeasible_cpTensor_update_iff_vec X_opp hA, htilde]
      exact hη
    have hle := h Vj η hfeas
    rwa [lmdPrimalObj_cpTensor_update_eq_vecSubObj X_same X_opp y_opp S _ _ _ _ hA Uj ξ,
      lmdPrimalObj_cpTensor_update_eq_vecSubObj X_same X_opp y_opp S _ _ _ _ hA Vj η, htilde] at hle
  · have hfeas : IsVecSubFeasible (fun q ↦ tildeSampleVec U j (X_opp q))
        (tildeFactor (otherModesKhatriRao U j) Vj).vec η :=
      (isLmdPrimalFeasible_cpTensor_update_iff_vec X_opp hA Vj η).mp hη
    have hle := h _ η hfeas
    rwa [← lmdPrimalObj_cpTensor_update_eq_vecSubObj X_same X_opp y_opp S _ _ _ _ hA Uj ξ,
      ← lmdPrimalObj_cpTensor_update_eq_vecSubObj X_same X_opp y_opp S _ _ _ _ hA Vj η] at hle

end Papers.arxiv_2507_13012
