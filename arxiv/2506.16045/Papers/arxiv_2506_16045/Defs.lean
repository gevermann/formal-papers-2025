module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linwan Feng, David Shirokoff, Wooyoung
   Choi, "Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi
   Equations", arXiv:2506.16045v1, https://arxiv.org/abs/2506.16045v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Core Block Matrices, Essential Extrema, and Pointwise Loewner Bounds

This module develops the shared algebraic and measure-theoretic infrastructure for the
preconditioner analysis of the two-dimensional Serre-Green-Naghdi equations in `arXiv:2506.16045v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_16045.lambdaPlus`, `Papers.arxiv_2506_16045.lambdaMinus`,
  `Papers.arxiv_2506_16045.numberMatrix`: eigenvalues `(4 ± √13) / 6` and spectral Loewner
  bounds (`numberMatrix_loewner_lower`, `numberMatrix_loewner_upper`) of the constant symmetric
  $2 \times 2$ matrix with entries `1`, `1/2`, `1/2`, and `1/3`.
* `Papers.arxiv_2506_16045.precondBlockMatrix`, `Papers.arxiv_2506_16045.sgnBlockMatrix`,
  `Papers.arxiv_2506_16045.sgnReducedMatrix`: pointwise $3 \times 3$ and reduced $2 \times 2$
  symmetric coefficient matrices representing the constant-coefficient Riesz preconditioner and
  variable-coefficient Serre-Green-Naghdi elliptic operator.
* `Papers.arxiv_2506_16045.householderAlign2D`, `Papers.arxiv_2506_16045.alignBlockMatrix`:
  planar Householder reflection aligning the bathymetry gradient with the second coordinate axis
  and its $3 \times 3$ orthogonal block extension decoupling `sgnBlockMatrix`.
* `Papers.arxiv_2506_16045.gradHMax`, `Papers.arxiv_2506_16045.etaMax`,
  `Papers.arxiv_2506_16045.etaMin`: essential extrema of the bathymetry gradient norm and wave
  depth over an arbitrary measure space, together with essential bounds on cubes and quadratic
  gradient combinations.
* `Papers.arxiv_2506_16045.sigmaStar`, `Papers.arxiv_2506_16045.alphaStar`,
  `Papers.arxiv_2506_16045.kappaUb`, `Papers.arxiv_2506_16045.sigmaStarStar`,
  `Papers.arxiv_2506_16045.alphaStarStar`, `Papers.arxiv_2506_16045.kappaUbStarStar`:
  optimal and decoupled replacement preconditioner coefficients and analytical condition-number
  upper bounds.
* `Papers.arxiv_2506_16045.feasibleSetS`, `Papers.arxiv_2506_16045.gammaStarP`,
  `Papers.arxiv_2506_16045.ae_loewner_sgnBlockMatrix_sigmaStar`,
  `Papers.arxiv_2506_16045.mem_feasibleSetS_sigmaStar`,
  `Papers.arxiv_2506_16045.ae_loewner_sgnBlockMatrix_sigmaStarStar`,
  `Papers.arxiv_2506_16045.mem_feasibleSetS_sigmaStarStar`: convex linear-matrix-inequality
  feasible set, optimal condition-number factor, and almost-everywhere pointwise Loewner bounds.

## Source correspondence

* Section 4, Equations `(4.6)`–`(4.8)`: `gradHMax`, `etaMax`, `etaMin`, `sigmaStar`, `alphaStar`,
  `kappaUb`.
* Section 4, Remark 4, Equations `(4.11)`–`(4.12)`: `sigmaStarStar`, `alphaStarStar`,
  `kappaUbStarStar`, `sigmaStar_le_sigmaStarStar`, `kappaUb_le_kappaUbStarStar`,
  `ae_loewner_sgnBlockMatrix_sigmaStarStar`.
* Appendix A, Equations `(A.2)`–`(A.7)` and Step 1 `(MI)`: `sgnBlockMatrix`, `householderAlign2D`,
  `alignBlockMatrix`, `sgnReducedMatrix`, `numberMatrix`, `lambdaPlus`, `lambdaMinus`,
  `ae_loewner_sgnBlockMatrix_sigmaStar`.
* Appendix B, Optimization Problem `(P)` and Equation `(B.2)`: `feasibleSetS`, `gammaStarP`,
  `posSemidef_precondBlockMatrix_sub_sgnBlockMatrix_iff`,
  `posSemidef_smul_sgnBlockMatrix_sub_precondBlockMatrix_iff`, `mem_feasibleSetS_sigmaStar`,
  `mem_feasibleSetS_sigmaStarStar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16045

open MeasureTheory
open scoped ENNReal Matrix ComplexOrder

/-! ## Eigenvalues and $2 \times 2$ Number Matrix -/

/-- Larger eigenvalue `(4 + √13) / 6` of the constant $2 \times 2$ number matrix. -/
noncomputable def lambdaPlus : ℝ := (4 + Real.sqrt 13) / 6
theorem lambdaPlus_def : lambdaPlus = (4 + Real.sqrt 13) / 6 := by rfl

/-- Smaller eigenvalue `(4 - √13) / 6` of the constant $2 \times 2$ number matrix. -/
noncomputable def lambdaMinus : ℝ := (4 - Real.sqrt 13) / 6
theorem lambdaMinus_def : lambdaMinus = (4 - Real.sqrt 13) / 6 := by rfl

/-- Constant symmetric $2 \times 2$ matrix with entries `1`, `1/2`, `1/2`, and `1/3`. -/
noncomputable def numberMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 2], ![1 / 2, 1 / 3]]
theorem numberMatrix_def : numberMatrix = Matrix.of ![![1, 1 / 2], ![1 / 2, 1 / 3]] := by rfl
@[simp] theorem numberMatrix_00 : numberMatrix 0 0 = 1 := by rfl
@[simp] theorem numberMatrix_01 : numberMatrix 0 1 = 1 / 2 := by rfl
@[simp] theorem numberMatrix_10 : numberMatrix 1 0 = 1 / 2 := by rfl
@[simp] theorem numberMatrix_11 : numberMatrix 1 1 = 1 / 3 := by rfl

/-- Strict positivity of the smaller eigenvalue `lambdaMinus`. -/
theorem lambdaMinus_pos : 0 < lambdaMinus := by
  rw [lambdaMinus_def]
  have hsqrt : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  linarith

/-- The smaller eigenvalue `lambdaMinus` is strictly less than `1`. -/
theorem lambdaMinus_lt_one : lambdaMinus < 1 := by
  rw [lambdaMinus_def]; linarith [Real.sqrt_nonneg 13]

/-- The larger eigenvalue `lambdaPlus` is strictly greater than `1`. -/
theorem one_lt_lambdaPlus : 1 < lambdaPlus := by
  rw [lambdaPlus_def]
  have hsqrt : 2 < Real.sqrt 13 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  linarith

/-- Strict positivity of the larger eigenvalue `lambdaPlus`. -/
theorem lambdaPlus_pos : 0 < lambdaPlus := lt_trans zero_lt_one one_lt_lambdaPlus

/-- Strict ordering `lambdaMinus < lambdaPlus`. -/
theorem lambdaMinus_lt_lambdaPlus : lambdaMinus < lambdaPlus :=
  lt_trans lambdaMinus_lt_one one_lt_lambdaPlus

/-- Trace identity `lambdaPlus + lambdaMinus = 4 / 3`. -/
theorem lambdaPlus_add_lambdaMinus : lambdaPlus + lambdaMinus = 4 / 3 := by
  rw [lambdaPlus_def, lambdaMinus_def]; ring

/-- Determinant identity `lambdaPlus * lambdaMinus = 1 / 12`. -/
theorem lambdaPlus_mul_lambdaMinus : lambdaPlus * lambdaMinus = 1 / 12 := by
  rw [lambdaPlus_def, lambdaMinus_def]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by positivity)]

/-- Explicit radical ratio `(4 + √13) / (4 - √13)` for `lambdaPlus / lambdaMinus`. -/
theorem lambdaPlus_div_lambdaMinus :
    lambdaPlus / lambdaMinus = (4 + Real.sqrt 13) / (4 - Real.sqrt 13) := by
  rw [lambdaPlus_def, lambdaMinus_def]; field_simp

/-- The spectral ratio `lambdaPlus / lambdaMinus` is strictly greater than `1`. -/
theorem one_lt_lambdaPlus_div_lambdaMinus : 1 < lambdaPlus / lambdaMinus :=
  (one_lt_div lambdaMinus_pos).mpr lambdaMinus_lt_lambdaPlus

/-- Symmetry of `numberMatrix`. -/
theorem isSymm_numberMatrix : numberMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Hermitian symmetry of `numberMatrix` over `ℝ`. -/
theorem isHermitian_numberMatrix : numberMatrix.IsHermitian := isSymm_numberMatrix

private theorem lambdaMinus_char_eq :
    (1 - lambdaMinus) * (1 / 3 - lambdaMinus) = (1 / 2 : ℝ) ^ 2 := by
  rw [lambdaMinus_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by positivity)]

private theorem lambdaPlus_char_eq :
    (lambdaPlus - 1) * (lambdaPlus - 1 / 3) = (1 / 2 : ℝ) ^ 2 := by
  rw [lambdaPlus_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by positivity)]

/-- Lower Loewner spectral bound `lambdaMinus • I ≤ numberMatrix`. -/
theorem numberMatrix_loewner_lower :
    (numberMatrix - lambdaMinus • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x ↦ ?_
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, star_trivial, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, numberMatrix_00,
    numberMatrix_01, numberMatrix_10, numberMatrix_11, mul_one, zero_ne_one, one_ne_zero,
    ↓reduceIte, mul_zero, sub_zero]
  have ha : 0 < 1 - lambdaMinus := sub_pos.mpr lambdaMinus_lt_one
  have hident : (1 - lambdaMinus) *
      (x 0 * ((1 - lambdaMinus) * x 0 + 1 / 2 * x 1) +
        x 1 * (1 / 2 * x 0 + (1 / 3 - lambdaMinus) * x 1)) =
      ((1 - lambdaMinus) * x 0 + 1 / 2 * x 1) ^ 2 := by
    linear_combination x 1 ^ 2 * lambdaMinus_char_eq
  by_contra hlt
  linarith [mul_neg_of_pos_of_neg ha (lt_of_not_ge hlt),
    sq_nonneg ((1 - lambdaMinus) * x 0 + 1 / 2 * x 1)]

/-- Upper Loewner spectral bound `numberMatrix ≤ lambdaPlus • I`. -/
theorem numberMatrix_loewner_upper :
    (lambdaPlus • (1 : Matrix (Fin 2) (Fin 2) ℝ) - numberMatrix).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x ↦ ?_
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, star_trivial, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, numberMatrix_00,
    numberMatrix_01, numberMatrix_10, numberMatrix_11, mul_one, zero_ne_one, one_ne_zero,
    ↓reduceIte, mul_zero, zero_sub]
  have ha : 0 < lambdaPlus - 1 := sub_pos.mpr one_lt_lambdaPlus
  have hident : (lambdaPlus - 1) *
      (x 0 * ((lambdaPlus - 1) * x 0 + -(1 / 2) * x 1) +
        x 1 * (-(1 / 2) * x 0 + (lambdaPlus - 1 / 3) * x 1)) =
      ((lambdaPlus - 1) * x 0 - 1 / 2 * x 1) ^ 2 := by
    linear_combination x 1 ^ 2 * lambdaPlus_char_eq
  by_contra hlt
  linarith [mul_neg_of_pos_of_neg ha (lt_of_not_ge hlt),
    sq_nonneg ((lambdaPlus - 1) * x 0 - 1 / 2 * x 1)]

/-! ## Variable-Coefficient Block Matrices and Householder Alignment -/

/-- Constant-coefficient $3 \times 3$ diagonal preconditioner block `diag(σ, σ, α)`. -/
def precondBlockMatrix (σ α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![σ, σ, α]
theorem precondBlockMatrix_def (σ α : ℝ) :
    precondBlockMatrix σ α = Matrix.diagonal ![σ, σ, α] := by rfl
@[simp] theorem precondBlockMatrix_00 (σ α : ℝ) : precondBlockMatrix σ α 0 0 = σ := by rfl
@[simp] theorem precondBlockMatrix_11 (σ α : ℝ) : precondBlockMatrix σ α 1 1 = σ := by rfl
@[simp] theorem precondBlockMatrix_22 (σ α : ℝ) : precondBlockMatrix σ α 2 2 = α := by rfl
@[simp] theorem precondBlockMatrix_apply_of_ne (σ α : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    precondBlockMatrix σ α i j = 0 := Matrix.diagonal_apply_ne _ hij

/-- Symmetry of `precondBlockMatrix σ α`. -/
theorem isSymm_precondBlockMatrix (σ α : ℝ) : (precondBlockMatrix σ α).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Hermitian symmetry of `precondBlockMatrix σ α`. -/
theorem isHermitian_precondBlockMatrix (σ α : ℝ) : (precondBlockMatrix σ α).IsHermitian :=
  isSymm_precondBlockMatrix σ α

/-- Scalar multiplication distributes into the diagonal parameters of `precondBlockMatrix`. -/
theorem smul_precondBlockMatrix (c σ α : ℝ) :
    c • precondBlockMatrix σ α = precondBlockMatrix (c * σ) (c * α) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Subtraction of two diagonal preconditioner blocks subtracts their parameters. -/
theorem sub_precondBlockMatrix (σ₁ α₁ σ₂ α₂ : ℝ) :
    precondBlockMatrix σ₁ α₁ - precondBlockMatrix σ₂ α₂ =
      precondBlockMatrix (σ₁ - σ₂) (α₁ - α₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem posSemidef_precondBlockMatrix_iff {σ α : ℝ} :
    (precondBlockMatrix σ α).PosSemidef ↔ 0 ≤ σ ∧ 0 ≤ α := by
  rw [precondBlockMatrix_def, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp

/-- Pointwise $3 \times 3$ variable-coefficient symmetric matrix representing the elliptic
Serre-Green-Naghdi bilinear form in `(u₁, u₂, ∇ · u)` coordinates. -/
noncomputable def sgnBlockMatrix (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![ηVal * (1 + g.ofLp 0 * g.ofLp 0), ηVal * (g.ofLp 0 * g.ofLp 1),
        (1 / 2) * ηVal ^ 2 * g.ofLp 0],
      ![ηVal * (g.ofLp 1 * g.ofLp 0), ηVal * (1 + g.ofLp 1 * g.ofLp 1),
        (1 / 2) * ηVal ^ 2 * g.ofLp 1],
      ![(1 / 2) * ηVal ^ 2 * g.ofLp 0, (1 / 2) * ηVal ^ 2 * g.ofLp 1, (1 / 3) * ηVal ^ 3]]
theorem sgnBlockMatrix_def (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g = Matrix.of
      ![![ηVal * (1 + g.ofLp 0 * g.ofLp 0), ηVal * (g.ofLp 0 * g.ofLp 1),
          (1 / 2) * ηVal ^ 2 * g.ofLp 0],
        ![ηVal * (g.ofLp 1 * g.ofLp 0), ηVal * (1 + g.ofLp 1 * g.ofLp 1),
          (1 / 2) * ηVal ^ 2 * g.ofLp 1],
        ![(1 / 2) * ηVal ^ 2 * g.ofLp 0, (1 / 2) * ηVal ^ 2 * g.ofLp 1,
          (1 / 3) * ηVal ^ 3]] := by rfl
@[simp] theorem sgnBlockMatrix_00 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 0 0 = ηVal * (1 + g.ofLp 0 * g.ofLp 0) := by rfl
@[simp] theorem sgnBlockMatrix_01 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 0 1 = ηVal * (g.ofLp 0 * g.ofLp 1) := by rfl
@[simp] theorem sgnBlockMatrix_02 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 0 2 = (1 / 2) * ηVal ^ 2 * g.ofLp 0 := by rfl
@[simp] theorem sgnBlockMatrix_10 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 1 0 = ηVal * (g.ofLp 1 * g.ofLp 0) := by rfl
@[simp] theorem sgnBlockMatrix_11 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 1 1 = ηVal * (1 + g.ofLp 1 * g.ofLp 1) := by rfl
@[simp] theorem sgnBlockMatrix_12 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 1 2 = (1 / 2) * ηVal ^ 2 * g.ofLp 1 := by rfl
@[simp] theorem sgnBlockMatrix_20 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 2 0 = (1 / 2) * ηVal ^ 2 * g.ofLp 0 := by rfl
@[simp] theorem sgnBlockMatrix_21 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 2 1 = (1 / 2) * ηVal ^ 2 * g.ofLp 1 := by rfl
@[simp] theorem sgnBlockMatrix_22 (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sgnBlockMatrix ηVal g 2 2 = (1 / 3) * ηVal ^ 3 := by rfl

/-- Leading $2 \times 2$ velocity-velocity block of `sgnBlockMatrix`. -/
theorem sgnBlockMatrix_castSucc_castSucc (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) :
    sgnBlockMatrix ηVal g i.castSucc j.castSucc =
      ηVal * ((if i = j then 1 else 0) + g.ofLp i * g.ofLp j) := by
  fin_cases i <;> fin_cases j <;> simp

/-- Off-diagonal `(i, 2)` velocity-divergence entries of `sgnBlockMatrix`. -/
theorem sgnBlockMatrix_castSucc_last (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sgnBlockMatrix ηVal g i.castSucc 2 = (1 / 2) * ηVal ^ 2 * g.ofLp i := by fin_cases i <;> simp

/-- Off-diagonal `(2, j)` divergence-velocity entries of `sgnBlockMatrix`. -/
theorem sgnBlockMatrix_last_castSucc (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    sgnBlockMatrix ηVal g 2 j.castSucc = (1 / 2) * ηVal ^ 2 * g.ofLp j := by fin_cases j <;> simp

/-- Symmetry of `sgnBlockMatrix ηVal g`. -/
theorem isSymm_sgnBlockMatrix (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    (sgnBlockMatrix ηVal g).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Hermitian symmetry of `sgnBlockMatrix ηVal g`. -/
theorem isHermitian_sgnBlockMatrix (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    (sgnBlockMatrix ηVal g).IsHermitian := isSymm_sgnBlockMatrix ηVal g

@[simp] theorem sgnBlockMatrix_zero_right (ηVal : ℝ) :
    sgnBlockMatrix ηVal 0 = precondBlockMatrix ηVal ((1 / 3) * ηVal ^ 3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Reduced $2 \times 2$ symmetric matrix obtained after aligning the bathymetry gradient with
the second coordinate axis. -/
noncomputable def sgnReducedMatrix (ηVal gradNorm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![ηVal + ηVal * gradNorm ^ 2, (1 / 2) * ηVal ^ 2 * gradNorm],
    ![(1 / 2) * ηVal ^ 2 * gradNorm, (1 / 3) * ηVal ^ 3]]
theorem sgnReducedMatrix_def (ηVal gradNorm : ℝ) :
    sgnReducedMatrix ηVal gradNorm =
      Matrix.of ![![ηVal + ηVal * gradNorm ^ 2, (1 / 2) * ηVal ^ 2 * gradNorm],
        ![(1 / 2) * ηVal ^ 2 * gradNorm, (1 / 3) * ηVal ^ 3]] := by rfl
@[simp] theorem sgnReducedMatrix_00 (ηVal gradNorm : ℝ) :
    sgnReducedMatrix ηVal gradNorm 0 0 = ηVal + ηVal * gradNorm ^ 2 := by rfl
@[simp] theorem sgnReducedMatrix_01 (ηVal gradNorm : ℝ) :
    sgnReducedMatrix ηVal gradNorm 0 1 = (1 / 2) * ηVal ^ 2 * gradNorm := by rfl
@[simp] theorem sgnReducedMatrix_10 (ηVal gradNorm : ℝ) :
    sgnReducedMatrix ηVal gradNorm 1 0 = (1 / 2) * ηVal ^ 2 * gradNorm := by rfl
@[simp] theorem sgnReducedMatrix_11 (ηVal gradNorm : ℝ) :
    sgnReducedMatrix ηVal gradNorm 1 1 = (1 / 3) * ηVal ^ 3 := by rfl

/-- Symmetry of `sgnReducedMatrix ηVal gradNorm`. -/
theorem isSymm_sgnReducedMatrix (ηVal gradNorm : ℝ) :
    (sgnReducedMatrix ηVal gradNorm).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Hermitian symmetry of `sgnReducedMatrix ηVal gradNorm`. -/
theorem isHermitian_sgnReducedMatrix (ηVal gradNorm : ℝ) :
    (sgnReducedMatrix ηVal gradNorm).IsHermitian := isSymm_sgnReducedMatrix ηVal gradNorm

/-- Factorization of `sgnReducedMatrix` via diagonal congruence of `numberMatrix`. -/
theorem sgnReducedMatrix_eq_blockFactor (ηVal gradNorm : ℝ) :
    sgnReducedMatrix ηVal gradNorm = Matrix.diagonal ![ηVal, 0] +
      ηVal • (Matrix.diagonal ![gradNorm, ηVal] * numberMatrix *
        Matrix.diagonal ![gradNorm, ηVal]) := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, sgnReducedMatrix_00, sgnReducedMatrix_01, sgnReducedMatrix_10,
    sgnReducedMatrix_11, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, numberMatrix_00, numberMatrix_01, numberMatrix_10,
    numberMatrix_11, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Lower diagonal Loewner bound on `sgnReducedMatrix` via `lambdaMinus`. -/
theorem sgnReducedMatrix_loewner_lower {ηVal : ℝ} (hη : 0 ≤ ηVal) (gradNorm : ℝ) :
    (sgnReducedMatrix ηVal gradNorm -
      Matrix.diagonal ![ηVal + lambdaMinus * ηVal * gradNorm ^ 2,
        lambdaMinus * ηVal ^ 3]).PosSemidef := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![gradNorm, ηVal]
  convert (numberMatrix_loewner_lower.conjTranspose_mul_mul_same D).smul hη using 1
  rw [← Matrix.ext_iff]
  simp only [D, Fin.forall_fin_two, sgnReducedMatrix_00, sgnReducedMatrix_01, sgnReducedMatrix_10,
    sgnReducedMatrix_11, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
    numberMatrix_00, numberMatrix_01, numberMatrix_10, numberMatrix_11, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_trivial, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
    one_ne_zero]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Upper diagonal Loewner bound on `sgnReducedMatrix` via `lambdaPlus`. -/
theorem sgnReducedMatrix_loewner_upper {ηVal : ℝ} (hη : 0 ≤ ηVal) (gradNorm : ℝ) :
    (Matrix.diagonal ![ηVal + lambdaPlus * ηVal * gradNorm ^ 2, lambdaPlus * ηVal ^ 3] -
      sgnReducedMatrix ηVal gradNorm).PosSemidef := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![gradNorm, ηVal]
  convert (numberMatrix_loewner_upper.conjTranspose_mul_mul_same D).smul hη using 1
  rw [← Matrix.ext_iff]
  simp only [D, Fin.forall_fin_two, sgnReducedMatrix_00, sgnReducedMatrix_01, sgnReducedMatrix_10,
    sgnReducedMatrix_11, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
    numberMatrix_00, numberMatrix_01, numberMatrix_10, numberMatrix_11, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_trivial, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
    one_ne_zero]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Planar Householder reflection aligning a vector `g ∈ ℝ²` with `(0, ‖g‖)`. -/
noncomputable def householderAlign2D (g : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.householder (g - ‖g‖ • EuclideanSpace.single 1 1)
theorem householderAlign2D_def (g : EuclideanSpace ℝ (Fin 2)) :
    householderAlign2D g = Matrix.householder (g - ‖g‖ • EuclideanSpace.single 1 1) := by rfl

/-- Symmetry of the planar Householder alignment matrix `householderAlign2D g`. -/
theorem isSymm_householderAlign2D (g : EuclideanSpace ℝ (Fin 2)) :
    (householderAlign2D g).IsSymm := Matrix.isHermitian_householder _
@[simp] theorem transpose_householderAlign2D (g : EuclideanSpace ℝ (Fin 2)) :
    (householderAlign2D g)ᵀ = householderAlign2D g := isSymm_householderAlign2D g

/-- Orthogonality `(householderAlign2D g)ᵀ * householderAlign2D g = 1`. -/
theorem householderAlign2D_mul_self (g : EuclideanSpace ℝ (Fin 2)) :
    (householderAlign2D g)ᵀ * householderAlign2D g = 1 := by
  rw [transpose_householderAlign2D, householderAlign2D_def]; exact Matrix.householder_mul_self _

/-- Right-transpose orthogonality `householderAlign2D g * (householderAlign2D g)ᵀ = 1`. -/
theorem householderAlign2D_self_mul_transpose (g : EuclideanSpace ℝ (Fin 2)) :
    householderAlign2D g * (householderAlign2D g)ᵀ = 1 := by
  rw [transpose_householderAlign2D, householderAlign2D_def]; exact Matrix.householder_mul_self _

/-- Coordinate alignment `(householderAlign2D g)ᵀ g = (0, ‖g‖)`. -/
theorem householderAlign2D_mulVec (g : EuclideanSpace ℝ (Fin 2)) :
    (householderAlign2D g)ᵀ.mulVec g.ofLp = ![0, ‖g‖] := by
  rw [transpose_householderAlign2D, householderAlign2D_def]
  set v : EuclideanSpace ℝ (Fin 2) := g - ‖g‖ • EuclideanSpace.single 1 1
  have hnorm_sq : ‖g‖ ^ 2 = g.ofLp 0 ^ 2 + g.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  by_cases hv : v = 0
  · rw [hv, Matrix.householder_zero, Matrix.one_mulVec]
    have hg : g = ‖g‖ • EuclideanSpace.single 1 1 := sub_eq_zero.mp hv
    have hg0 := congr_fun (congr_arg WithLp.ofLp hg) 0
    have hg1 := congr_fun (congr_arg WithLp.ofLp hg) 1
    simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue,
      zero_ne_one, ↓reduceIte, mul_zero, mul_one] at hg0 hg1
    rw [funext_iff, Fin.forall_fin_two]; exact ⟨by simp [hg0], by simp [hg1]⟩
  · rw [Matrix.householder_of_ne_zero hv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hv0 : v.ofLp 0 = g.ofLp 0 := by simp [v]
    have hv1 : v.ofLp 1 = g.ofLp 1 - ‖g‖ := by simp [v]
    have hv_sq : ‖v‖ ^ 2 = 2 * (‖g‖ ^ 2 - ‖g‖ * g.ofLp 1) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hv0, hv1]; nlinarith [hnorm_sq]
    have h2den : 2 * (‖g‖ ^ 2 - ‖g‖ * g.ofLp 1) ≠ 0 :=
      hv_sq ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hcoeff : 2 / ‖v‖ ^ 2 * (‖g‖ ^ 2 - ‖g‖ * g.ofLp 1) = 1 := by
      rw [hv_sq, div_mul_eq_mul_div, div_self h2den]
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.vecMulVec_apply, star_trivial, smul_eq_mul, Matrix.cons_val_zero, Fin.isValue,
        hv0, hv1]
      linear_combination -g.ofLp 0 * hcoeff + (2 / ‖v‖ ^ 2) * g.ofLp 0 * hnorm_sq
    · simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.vecMulVec_apply, star_trivial, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.isValue, hv0, hv1]
      linear_combination -(g.ofLp 1 - ‖g‖) * hcoeff +
        (2 / ‖v‖ ^ 2) * (g.ofLp 1 - ‖g‖) * hnorm_sq

/-- Inverse alignment identity `householderAlign2D g (0, ‖g‖) = g`. -/
theorem mulVec_householderAlign2D (g : EuclideanSpace ℝ (Fin 2)) :
    (householderAlign2D g).mulVec ![0, ‖g‖] = g.ofLp := by
  rw [← householderAlign2D_mulVec g, Matrix.mulVec_mulVec,
    householderAlign2D_self_mul_transpose, Matrix.one_mulVec]

/-- Block-orthogonal $3 \times 3$ alignment matrix `diag(R(g)ᵀ, 1)`. -/
noncomputable def alignBlockMatrix (g : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(householderAlign2D g)ᵀ 0 0, (householderAlign2D g)ᵀ 0 1, 0],
    ![(householderAlign2D g)ᵀ 1 0, (householderAlign2D g)ᵀ 1 1, 0], ![0, 0, 1]]
theorem alignBlockMatrix_def (g : EuclideanSpace ℝ (Fin 2)) :
    alignBlockMatrix g =
      Matrix.of ![![(householderAlign2D g)ᵀ 0 0, (householderAlign2D g)ᵀ 0 1, 0],
        ![(householderAlign2D g)ᵀ 1 0, (householderAlign2D g)ᵀ 1 1, 0], ![0, 0, 1]] := by rfl

/-- Symmetry of `alignBlockMatrix g`. -/
theorem isSymm_alignBlockMatrix (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g).IsSymm := by
  ext i j
  have h01 : householderAlign2D g 1 0 = householderAlign2D g 0 1 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (isSymm_householderAlign2D g) 0) 1
  fin_cases i <;> fin_cases j <;> simp [alignBlockMatrix_def, h01]
@[simp] theorem transpose_alignBlockMatrix (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g)ᵀ = alignBlockMatrix g := isSymm_alignBlockMatrix g

/-- Orthogonality `(alignBlockMatrix g)ᵀ * alignBlockMatrix g = 1`. -/
theorem alignBlockMatrix_transpose_mul_self (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g)ᵀ * alignBlockMatrix g = 1 := by
  have hR := householderAlign2D_mul_self g
  rw [transpose_householderAlign2D] at hR
  have hsymm : householderAlign2D g 1 0 = householderAlign2D g 0 1 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (isSymm_householderAlign2D g) 0) 1
  have h00 := congr_fun (congr_fun hR 0) 0
  have h01 := congr_fun (congr_fun hR 0) 1
  have h10 := congr_fun (congr_fun hR 1) 0
  have h11 := congr_fun (congr_fun hR 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, hsymm] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alignBlockMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, hsymm] <;> linarith

/-- Right-transpose orthogonality `alignBlockMatrix g * (alignBlockMatrix g)ᵀ = 1`. -/
theorem alignBlockMatrix_mul_transpose_self (g : EuclideanSpace ℝ (Fin 2)) :
    alignBlockMatrix g * (alignBlockMatrix g)ᵀ = 1 := by
  simpa only [transpose_alignBlockMatrix] using alignBlockMatrix_transpose_mul_self g

/-- Orthogonal invariance of `precondBlockMatrix σ α` under conjugation by `alignBlockMatrix g`. -/
theorem alignBlockMatrix_conj_precondBlockMatrix (g : EuclideanSpace ℝ (Fin 2)) (σ α : ℝ) :
    (alignBlockMatrix g)ᵀ * precondBlockMatrix σ α * alignBlockMatrix g =
      precondBlockMatrix σ α := by
  have hR := householderAlign2D_mul_self g
  rw [transpose_householderAlign2D] at hR
  have hsymm : householderAlign2D g 1 0 = householderAlign2D g 0 1 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (isSymm_householderAlign2D g) 0) 1
  have h00 := congr_fun (congr_fun hR 0) 0
  have h01 := congr_fun (congr_fun hR 0) 1
  have h11 := congr_fun (congr_fun hR 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, hsymm] at h00 h01 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, alignBlockMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_three, hsymm]
  · linear_combination σ * h00
  · linear_combination σ * h01
  · linear_combination σ * h01
  · linear_combination σ * h11

/-- Conjugation by `alignBlockMatrix g` preserves positive semidefiniteness. -/
theorem posSemidef_alignBlockMatrix_conj_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    (g : EuclideanSpace ℝ (Fin 2)) :
    ((alignBlockMatrix g)ᵀ * M * alignBlockMatrix g).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conjTranspose_mul_mul_same (alignBlockMatrix g)⟩
  have h2 := h.conjTranspose_mul_mul_same (alignBlockMatrix g)ᵀ
  have hsq : alignBlockMatrix g * alignBlockMatrix g = 1 := by
    simpa only [transpose_alignBlockMatrix] using alignBlockMatrix_transpose_mul_self g
  have hconj : ((alignBlockMatrix g)ᵀ)ᴴ = alignBlockMatrix g := by
    rw [transpose_alignBlockMatrix, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_alignBlockMatrix]
  have hmul : ((alignBlockMatrix g)ᵀ)ᴴ * ((alignBlockMatrix g)ᵀ * M * alignBlockMatrix g) *
      (alignBlockMatrix g)ᵀ = M := by
    rw [hconj, transpose_alignBlockMatrix]
    calc alignBlockMatrix g * (alignBlockMatrix g * M * alignBlockMatrix g) * alignBlockMatrix g
        = (alignBlockMatrix g * alignBlockMatrix g) * M *
            (alignBlockMatrix g * alignBlockMatrix g) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hsq, Matrix.one_mul, Matrix.mul_one]
  rwa [hmul] at h2

/-- Block-diagonalization of `sgnBlockMatrix ηVal g` into `ηVal ⊕ sgnReducedMatrix ηVal ‖g‖`
under conjugation by `alignBlockMatrix g`. -/
theorem alignBlockMatrix_conj_sgnBlockMatrix (ηVal : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g)ᵀ * sgnBlockMatrix ηVal g * alignBlockMatrix g =
      Matrix.of ![![ηVal, 0, 0],
        ![0, sgnReducedMatrix ηVal ‖g‖ 0 0, sgnReducedMatrix ηVal ‖g‖ 0 1],
        ![0, sgnReducedMatrix ηVal ‖g‖ 1 0, sgnReducedMatrix ηVal ‖g‖ 1 1]] := by
  have hmv := householderAlign2D_mulVec g
  have hmv0 : (householderAlign2D g)ᵀ 0 0 * g.ofLp 0 +
      (householderAlign2D g)ᵀ 0 1 * g.ofLp 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hmv 0
  have hmv1 : (householderAlign2D g)ᵀ 1 0 * g.ofLp 0 +
      (householderAlign2D g)ᵀ 1 1 * g.ofLp 1 = ‖g‖ := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hmv 1
  have hR := householderAlign2D_mul_self g
  have hsymm : householderAlign2D g 1 0 = householderAlign2D g 0 1 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (isSymm_householderAlign2D g) 0) 1
  rw [transpose_householderAlign2D] at hR hmv0 hmv1
  have h00 := congr_fun (congr_fun hR 0) 0
  have h01 := congr_fun (congr_fun hR 0) 1
  have h11 := congr_fun (congr_fun hR 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, hsymm] at h00 h01 h11 hmv0 hmv1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, alignBlockMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_three, hsymm]
  · linear_combination ηVal * h00 + ηVal * (householderAlign2D g 0 0 * g.ofLp 0 +
      householderAlign2D g 0 1 * g.ofLp 1) * hmv0
  · linear_combination ηVal * h01 + ηVal * (householderAlign2D g 0 1 * g.ofLp 0 +
      householderAlign2D g 1 1 * g.ofLp 1) * hmv0
  · linear_combination (1 / 2) * ηVal ^ 2 * hmv0
  · linear_combination ηVal * h01 + ηVal * (householderAlign2D g 0 1 * g.ofLp 0 +
      householderAlign2D g 1 1 * g.ofLp 1) * hmv0
  · linear_combination ηVal * h11 + ηVal * (householderAlign2D g 0 1 * g.ofLp 0 +
      householderAlign2D g 1 1 * g.ofLp 1 + ‖g‖) * hmv1
  · linear_combination (1 / 2) * ηVal ^ 2 * hmv1
  · linear_combination (1 / 2) * ηVal ^ 2 * hmv0
  · linear_combination (1 / 2) * ηVal ^ 2 * hmv1

@[simp] theorem alignBlockMatrix_conj_sgnBlockMatrix_00 (ηVal : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g * sgnBlockMatrix ηVal g * alignBlockMatrix g) 0 0 = ηVal := by
  have h := alignBlockMatrix_conj_sgnBlockMatrix ηVal g
  rw [transpose_alignBlockMatrix] at h; rw [h]; rfl
@[simp] theorem alignBlockMatrix_conj_sgnBlockMatrix_01 (ηVal : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g * sgnBlockMatrix ηVal g * alignBlockMatrix g) 0 1 = 0 := by
  have h := alignBlockMatrix_conj_sgnBlockMatrix ηVal g
  rw [transpose_alignBlockMatrix] at h; rw [h]; rfl
@[simp] theorem alignBlockMatrix_conj_sgnBlockMatrix_02 (ηVal : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g * sgnBlockMatrix ηVal g * alignBlockMatrix g) 0 2 = 0 := by
  have h := alignBlockMatrix_conj_sgnBlockMatrix ηVal g
  rw [transpose_alignBlockMatrix] at h; rw [h]; rfl
@[simp] theorem alignBlockMatrix_conj_sgnBlockMatrix_10 (ηVal : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g * sgnBlockMatrix ηVal g * alignBlockMatrix g) 1 0 = 0 := by
  have h := alignBlockMatrix_conj_sgnBlockMatrix ηVal g
  rw [transpose_alignBlockMatrix] at h; rw [h]; rfl
@[simp] theorem alignBlockMatrix_conj_sgnBlockMatrix_20 (ηVal : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    (alignBlockMatrix g * sgnBlockMatrix ηVal g * alignBlockMatrix g) 2 0 = 0 := by
  have h := alignBlockMatrix_conj_sgnBlockMatrix ηVal g
  rw [transpose_alignBlockMatrix] at h; rw [h]; rfl
@[simp] theorem alignBlockMatrix_conj_sgnBlockMatrix_succ_succ (ηVal : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    (alignBlockMatrix g * sgnBlockMatrix ηVal g * alignBlockMatrix g) i.succ j.succ =
      sgnReducedMatrix ηVal ‖g‖ i j := by
  have h := alignBlockMatrix_conj_sgnBlockMatrix ηVal g
  rw [transpose_alignBlockMatrix] at h; rw [h]; fin_cases i <;> fin_cases j <;> rfl

private theorem posSemidef_block_one_two_iff {b₀ : ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.IsSymm) :
    (Matrix.of ![![b₀, 0, 0], ![0, B 0 0, B 0 1], ![0, B 1 0, B 1 1]]).PosSemidef ↔
      0 ≤ b₀ ∧ B.PosSemidef := by
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![b₀, 0, 0], ![0, B 0 0, B 0 1], ![0, B 1 0, B 1 1]]
  constructor
  · intro hM
    refine ⟨by simpa [M] using hM.diag_nonneg (i := 0), ?_⟩
    convert hM.submatrix Fin.succ using 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨hb₀, hBpsd⟩
    have hB10 : B 1 0 = B 0 1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hB 0) 1
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [M, hB10]) fun x ↦ ?_
    have hquad := hBpsd.dotProduct_mulVec_nonneg (fun i ↦ x i.succ)
    have hsplit : star x ⬝ᵥ (M *ᵥ x) =
        b₀ * x 0 ^ 2 + star (fun i : Fin 2 ↦ x i.succ) ⬝ᵥ (B *ᵥ fun i : Fin 2 ↦ x i.succ) := by
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        Pi.star_apply, star_trivial, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]; ring
    rw [hsplit]; exact add_nonneg (mul_nonneg hb₀ (sq_nonneg _)) hquad

/-- Equivalence reducing the upper $3 \times 3$ Loewner bound `sgnBlockMatrix ≤ precondBlockMatrix`
to `ηVal ≤ σ` and the $2 \times 2$ reduced bound `sgnReducedMatrix ≤ diag(σ, α)`. -/
theorem posSemidef_precondBlockMatrix_sub_sgnBlockMatrix_iff {σ α ηVal : ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} :
    (precondBlockMatrix σ α - sgnBlockMatrix ηVal g).PosSemidef ↔
      ηVal ≤ σ ∧ (Matrix.diagonal ![σ, α] - sgnReducedMatrix ηVal ‖g‖).PosSemidef := by
  rw [← posSemidef_alignBlockMatrix_conj_iff g]
  have hconj : (alignBlockMatrix g)ᵀ * (precondBlockMatrix σ α - sgnBlockMatrix ηVal g) *
      alignBlockMatrix g =
      Matrix.of ![![σ - ηVal, 0, 0],
        ![0, (Matrix.diagonal ![σ, α] - sgnReducedMatrix ηVal ‖g‖) 0 0,
          (Matrix.diagonal ![σ, α] - sgnReducedMatrix ηVal ‖g‖) 0 1],
        ![0, (Matrix.diagonal ![σ, α] - sgnReducedMatrix ηVal ‖g‖) 1 0,
          (Matrix.diagonal ![σ, α] - sgnReducedMatrix ηVal ‖g‖) 1 1]] := by
    rw [Matrix.mul_sub, Matrix.sub_mul, alignBlockMatrix_conj_precondBlockMatrix,
      alignBlockMatrix_conj_sgnBlockMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hconj, posSemidef_block_one_two_iff
    ((Matrix.isSymm_diagonal _).sub (isSymm_sgnReducedMatrix _ _)), sub_nonneg]

/-- Equivalence reducing the scaled lower $3 \times 3$ Loewner bound
`precondBlockMatrix ≤ γ • sgnBlockMatrix` to `σ ≤ γ * ηVal` and the $2 \times 2$ reduced bound. -/
theorem posSemidef_smul_sgnBlockMatrix_sub_precondBlockMatrix_iff {γ σ α ηVal : ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} :
    (γ • sgnBlockMatrix ηVal g - precondBlockMatrix σ α).PosSemidef ↔
      σ ≤ γ * ηVal ∧ (γ • sgnReducedMatrix ηVal ‖g‖ - Matrix.diagonal ![σ, α]).PosSemidef := by
  rw [← posSemidef_alignBlockMatrix_conj_iff g]
  have hconj : (alignBlockMatrix g)ᵀ * (γ • sgnBlockMatrix ηVal g - precondBlockMatrix σ α) *
      alignBlockMatrix g =
      Matrix.of ![![γ * ηVal - σ, 0, 0],
        ![0, (γ • sgnReducedMatrix ηVal ‖g‖ - Matrix.diagonal ![σ, α]) 0 0,
          (γ • sgnReducedMatrix ηVal ‖g‖ - Matrix.diagonal ![σ, α]) 0 1],
        ![0, (γ • sgnReducedMatrix ηVal ‖g‖ - Matrix.diagonal ![σ, α]) 1 0,
          (γ • sgnReducedMatrix ηVal ‖g‖ - Matrix.diagonal ![σ, α]) 1 1]] := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      alignBlockMatrix_conj_precondBlockMatrix, alignBlockMatrix_conj_sgnBlockMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hconj, posSemidef_block_one_two_iff
    (((isSymm_sgnReducedMatrix _ _).smul γ).sub (Matrix.isSymm_diagonal _)), sub_nonneg]

/-- Equivalence reducing the unscaled lower $3 \times 3$ Loewner bound
`precondBlockMatrix ≤ sgnBlockMatrix` to `σ ≤ ηVal` and the $2 \times 2$ reduced bound. -/
theorem posSemidef_sgnBlockMatrix_sub_precondBlockMatrix_iff {σ α ηVal : ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} :
    (sgnBlockMatrix ηVal g - precondBlockMatrix σ α).PosSemidef ↔
      σ ≤ ηVal ∧ (sgnReducedMatrix ηVal ‖g‖ - Matrix.diagonal ![σ, α]).PosSemidef := by
  simpa using posSemidef_smul_sgnBlockMatrix_sub_precondBlockMatrix_iff
    (γ := 1) (σ := σ) (α := α) (ηVal := ηVal) (g := g)

/-! ## Essential Extrema, Preconditioner Coefficients, and Pointwise Loewner Bounds -/

section MeasureBounds

variable {X : Type*} [MeasurableSpace X]

/-- Essential supremum of the Euclidean norm of the bathymetry gradient field. -/
noncomputable def gradHMax (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) : ℝ :=
  essSup (fun x ↦ ‖gradH x‖) μ
theorem gradHMax_def (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    gradHMax gradH μ = essSup (fun x ↦ ‖gradH x‖) μ := by rfl

/-- Essential supremum of the wave depth field `η`. -/
noncomputable def etaMax (η : X → ℝ) (μ : Measure X) : ℝ := essSup η μ
theorem etaMax_def (η : X → ℝ) (μ : Measure X) : etaMax η μ = essSup η μ := by rfl

/-- Essential infimum of the wave depth field `η`, defined via `-essSup (-η)`. -/
noncomputable def etaMin (η : X → ℝ) (μ : Measure X) : ℝ := -essSup (fun x ↦ -η x) μ
theorem etaMin_def (η : X → ℝ) (μ : Measure X) :
    etaMin η μ = -essSup (fun x ↦ -η x) μ := by rfl

private theorem isBoundedUnder_norm_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    {f : X → E} {μ : Measure X} (hf : MemLp f ∞ μ) :
    Filter.IsBoundedUnder (· ≤ ·) (ae μ) (fun x ↦ ‖f x‖) := by
  have hlt : eLpNormEssSup f μ < ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
  refine ⟨(C : ℝ), ?_⟩
  rw [Filter.eventually_map] at hC ⊢; exact hC.mono fun _ hx ↦ hx

private theorem isBoundedUnder_of_memLp_top {η : X → ℝ} {μ : Measure X} (hη : MemLp η ∞ μ) :
    Filter.IsBoundedUnder (· ≤ ·) (ae μ) η := by
  obtain ⟨C, hC⟩ := isBoundedUnder_norm_of_memLp_top hη
  refine ⟨C, ?_⟩
  rw [Filter.eventually_map] at hC ⊢
  exact hC.mono fun x hx ↦ (le_abs_self (η x)).trans (by simpa [Real.norm_eq_abs] using hx)

private theorem isCoboundedUnder_of_ae_lower {f : X → ℝ} {μ : Measure X} [NeZero μ]
    {m : ℝ} (hm : ∀ᵐ x ∂μ, m ≤ f x) : Filter.IsCoboundedUnder (· ≤ ·) (ae μ) f := by
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  refine ⟨m, fun b hb ↦ ?_⟩
  rw [Filter.eventually_map] at hb
  obtain ⟨_, hx1, hx2⟩ := (hm.and hb).exists
  exact hx1.trans hx2

/-- Almost-everywhere upper bound `η x ≤ etaMax η μ` for `η ∈ L^∞(μ)`. -/
theorem ae_le_etaMax {η : X → ℝ} {μ : Measure X} (hη : MemLp η ∞ μ) :
    ∀ᵐ x ∂μ, η x ≤ etaMax η μ := by
  rw [etaMax_def]; exact ae_le_essSup (isBoundedUnder_of_memLp_top hη)

/-- Almost-everywhere lower bound `etaMin η μ ≤ η x` for `η ∈ L^∞(μ)`. -/
theorem etaMin_le_ae {η : X → ℝ} {μ : Measure X} (hη : MemLp η ∞ μ) :
    ∀ᵐ x ∂μ, etaMin η μ ≤ η x := by
  have hneg : ∀ᵐ x ∂μ, -η x ≤ essSup (fun y ↦ -η y) μ :=
    ae_le_essSup (isBoundedUnder_of_memLp_top hη.neg)
  exact hneg.mono fun _ hx ↦ by linarith [etaMin_def η μ]

/-- Almost-everywhere bound `‖gradH x‖ ≤ gradHMax gradH μ` for `gradH ∈ L^∞(μ)`. -/
theorem ae_norm_le_gradHMax {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    (hgrad : MemLp gradH ∞ μ) : ∀ᵐ x ∂μ, ‖gradH x‖ ≤ gradHMax gradH μ := by
  rw [gradHMax_def]; exact ae_le_essSup (isBoundedUnder_norm_of_memLp_top hgrad)

/-- Ordering `etaMin η μ ≤ etaMax η μ` over a nonzero measure space. -/
theorem etaMin_le_etaMax {η : X → ℝ} {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ) :
    etaMin η μ ≤ etaMax η μ := by
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  obtain ⟨_, hmin, hmax⟩ := ((etaMin_le_ae hη).and (ae_le_etaMax hη)).exists
  exact hmin.trans hmax

/-- Strict positivity of `etaMax η μ` when `0 < etaMin η μ` and `μ ≠ 0`. -/
theorem etaMax_pos {η : X → ℝ} {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ)
    (hmin : 0 < etaMin η μ) : 0 < etaMax η μ := hmin.trans_le (etaMin_le_etaMax hη)

/-- Almost-everywhere strict positivity of `η` when `0 < etaMin η μ`. -/
theorem ae_eta_pos {η : X → ℝ} {μ : Measure X} (hη : MemLp η ∞ μ)
    (hmin : 0 < etaMin η μ) : ∀ᵐ x ∂μ, 0 < η x :=
  (etaMin_le_ae hη).mono fun _ hx ↦ hmin.trans_le hx

/-- Least essential upper-bound property of `etaMax η μ`. -/
theorem etaMax_le_of_ae_le {η : X → ℝ} {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ)
    {c : ℝ} (hc : ∀ᵐ x ∂μ, η x ≤ c) : etaMax η μ ≤ c := by
  rw [etaMax_def]; exact essSup_le_of_ae_le c hc (isCoboundedUnder_of_ae_lower (etaMin_le_ae hη))

/-- Greatest essential lower-bound property of `etaMin η μ`. -/
theorem le_etaMin_of_ae_le {η : X → ℝ} {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ)
    {c : ℝ} (hc : ∀ᵐ x ∂μ, c ≤ η x) : c ≤ etaMin η μ := by
  have hneg_c : ∀ᵐ x ∂μ, -η x ≤ -c := hc.mono fun _ hx ↦ neg_le_neg hx
  have hneg_low : ∀ᵐ x ∂μ, -etaMax η μ ≤ -η x := (ae_le_etaMax hη).mono fun _ hx ↦ neg_le_neg hx
  have hsup := essSup_le_of_ae_le (-c) hneg_c (isCoboundedUnder_of_ae_lower hneg_low)
  linarith [etaMin_def η μ]

/-- Almost-everywhere upper bound `η x ^ 3 ≤ etaMax η μ ^ 3` when `0 < etaMin η μ`. -/
theorem ae_pow_three_le_etaMax_pow_three {η : X → ℝ} {μ : Measure X}
    (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ) : ∀ᵐ x ∂μ, η x ^ 3 ≤ etaMax η μ ^ 3 :=
  ((ae_eta_pos hη hmin).and (ae_le_etaMax hη)).mono fun _ ⟨hpos, hx⟩ ↦
    pow_le_pow_left₀ hpos.le hx 3

/-- Almost-everywhere lower bound `etaMin η μ ^ 3 ≤ η x ^ 3` when `0 < etaMin η μ`. -/
theorem etaMin_pow_three_le_ae_pow_three {η : X → ℝ} {μ : Measure X}
    (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ) : ∀ᵐ x ∂μ, etaMin η μ ^ 3 ≤ η x ^ 3 :=
  (etaMin_le_ae hη).mono fun _ hx ↦ pow_le_pow_left₀ hmin.le hx 3

/-- Essential upper bounds on `η³` bound `(etaMax η μ)³` when `0 < etaMin η μ`. -/
theorem etaMax_pow_three_le_of_ae_le {η : X → ℝ} {μ : Measure X} [NeZero μ]
    (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ) {c : ℝ} (hc : ∀ᵐ x ∂μ, η x ^ 3 ≤ c) :
    etaMax η μ ^ 3 ≤ c := by
  by_contra hcontra
  push Not at hcontra
  set M := etaMax η μ
  have hM : 0 < M := etaMax_pos hη hmin
  have hcont : ContinuousAt (fun s : ℝ ↦ s ^ 3) M :=
    (continuous_pow 3 : Continuous fun s : ℝ ↦ s ^ 3).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hcont (M ^ 3 - c) (sub_pos.mpr hcontra)
  set δ := min (δ₁ / 2) (M / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hM)
  have ht_pos : 0 < M - δ := sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hM))
  have hdist : dist (M - δ) M < δ₁ := by
    rw [Real.dist_eq, show M - δ - M = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hct : c < (M - δ) ^ 3 := by
    linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hδ₁ hdist)).1]
  have hae_le_t : ∀ᵐ x ∂μ, η x ≤ M - δ := hc.mono fun x hx ↦ by
    by_contra hxt; linarith [pow_lt_pow_left₀ (lt_of_not_ge hxt) ht_pos.le (by decide : 3 ≠ 0)]
  linarith [etaMax_le_of_ae_le hη hae_le_t]

/-- Essential lower bounds on `η³` bound `(etaMin η μ)³` from below when `0 < etaMin η μ`. -/
theorem le_etaMin_pow_three_of_ae_le {η : X → ℝ} {μ : Measure X} [NeZero μ]
    (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ) {c : ℝ} (hc : ∀ᵐ x ∂μ, c ≤ η x ^ 3) :
    c ≤ etaMin η μ ^ 3 := by
  by_contra hcontra
  push Not at hcontra
  set m := etaMin η μ
  have hcont : ContinuousAt (fun s : ℝ ↦ s ^ 3) m :=
    (continuous_pow 3 : Continuous fun s : ℝ ↦ s ^ 3).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hcont (c - m ^ 3) (sub_pos.mpr hcontra)
  set δ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  have hdist : dist (m + δ) m < δ₁ := by
    rw [Real.dist_eq, show m + δ - m = δ by ring, abs_of_pos hδ_pos]
    exact half_lt_self hδ₁_pos
  have htc : (m + δ) ^ 3 < c := by
    linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hδ₁ hdist)).2]
  have ht_le_ae : ∀ᵐ x ∂μ, m + δ ≤ η x := ((ae_eta_pos hη hmin).and hc).mono fun x ⟨hpos, hx⟩ ↦ by
    by_contra hxt; linarith [pow_lt_pow_left₀ (lt_of_not_ge hxt) hpos.le (by decide : 3 ≠ 0)]
  linarith [le_etaMin_of_ae_le hη ht_le_ae]

/-- Pointwise a.e. bound of `η + k * η * ‖gradH‖ ^ 2` by its essential supremum for `0 ≤ k`. -/
theorem ae_eta_add_mul_grad_sq_le_essSup {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure X} {k : ℝ} (hk : 0 ≤ k) (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) :
    ∀ᵐ x ∂μ, η x + k * η x * ‖gradH x‖ ^ 2 ≤
      essSup (fun y ↦ η y + k * η y * ‖gradH y‖ ^ 2) μ := by
  refine ae_le_essSup ⟨etaMax η μ * (1 + k * gradHMax gradH μ ^ 2), ?_⟩
  rw [Filter.eventually_map]
  refine ((ae_eta_pos hη hmin).and ((ae_le_etaMax hη).and
      (ae_norm_le_gradHMax hgrad))).mono fun x ⟨hpos, hxη, hxg⟩ ↦ ?_
  have hsq : ‖gradH x‖ ^ 2 ≤ gradHMax gradH μ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (gradH x)]) hxg
  have hprod := mul_le_mul hxη hsq (sq_nonneg _) (hpos.le.trans hxη)
  linarith [mul_le_mul_of_nonneg_left hprod hk]

/-- Essential upper bounds on `η + k * η * ‖gradH‖ ^ 2` bound its essential supremum for `0 ≤ k`. -/
theorem essSup_eta_add_mul_grad_sq_le_of_ae_le {η : X → ℝ}
    {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X} [NeZero μ] {k : ℝ} (hk : 0 ≤ k)
    (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ) {c : ℝ}
    (hc : ∀ᵐ x ∂μ, η x + k * η x * ‖gradH x‖ ^ 2 ≤ c) :
    essSup (fun y ↦ η y + k * η y * ‖gradH y‖ ^ 2) μ ≤ c := by
  refine essSup_le_of_ae_le c hc (isCoboundedUnder_of_ae_lower (m := etaMin η μ) ?_)
  refine ((etaMin_le_ae hη).and (ae_eta_pos hη hmin)).mono fun x ⟨hmin_le, hpos⟩ ↦ ?_
  linarith [mul_nonneg (mul_nonneg hk hpos.le) (sq_nonneg ‖gradH x‖)]

/-- Nonnegativity of `gradHMax gradH μ` over a nonzero measure space. -/
theorem gradHMax_nonneg {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X} [NeZero μ]
    (hgrad : MemLp gradH ∞ μ) : 0 ≤ gradHMax gradH μ := by
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  obtain ⟨x, hx⟩ := (ae_norm_le_gradHMax hgrad).exists
  exact (norm_nonneg (gradH x)).trans hx

/-- Vanishing of `gradHMax gradH μ` characterizes almost-everywhere flat bathymetry `gradH =ᵐ 0`. -/
theorem gradHMax_eq_zero_iff {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X} [NeZero μ]
    (hgrad : MemLp gradH ∞ μ) : gradHMax gradH μ = 0 ↔ gradH =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ (ae_norm_le_gradHMax hgrad).mono fun _ hx ↦ norm_le_zero_iff.mp (h0 ▸ hx),
    fun hae ↦ ?_⟩
  have hnorm : (fun x ↦ ‖gradH x‖) =ᵐ[μ] fun _ ↦ (0 : ℝ) := hae.mono fun _ hx ↦ by simp [hx]
  rw [gradHMax_def, essSup_congr_ae hnorm, essSup_const']

/-- Preconditioner mass coefficient `σ*` for flat and variable bathymetry. -/
noncomputable def sigmaStar (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : ℝ :=
  if gradHMax gradH μ = 0 then etaMax η μ
  else essSup (fun x ↦ η x + lambdaPlus * η x * ‖gradH x‖ ^ 2) μ
theorem sigmaStar_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    sigmaStar η gradH μ = if gradHMax gradH μ = 0 then etaMax η μ
      else essSup (fun x ↦ η x + lambdaPlus * η x * ‖gradH x‖ ^ 2) μ := by rfl

/-- Preconditioner div-grad coefficient `α*` for flat and variable bathymetry. -/
noncomputable def alphaStar (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : ℝ :=
  if gradHMax gradH μ = 0 then (1 / 3) * etaMax η μ ^ 3 else lambdaPlus * etaMax η μ ^ 3
theorem alphaStar_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    alphaStar η gradH μ =
      if gradHMax gradH μ = 0 then (1 / 3) * etaMax η μ ^ 3
      else lambdaPlus * etaMax η μ ^ 3 := by rfl

/-- Analytical upper bound `κ_ub` on the preconditioned condition number. -/
noncomputable def kappaUb (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) : ℝ :=
  if gradHMax gradH μ = 0 then (etaMax η μ / etaMin η μ) ^ 3
  else max (sigmaStar η gradH μ / etaMin η μ)
    ((lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3)
theorem kappaUb_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    kappaUb η gradH μ = if gradHMax gradH μ = 0 then (etaMax η μ / etaMin η μ) ^ 3
      else max (sigmaStar η gradH μ / etaMin η μ)
        ((lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3) := by rfl

/-- Decoupled replacement preconditioner mass coefficient `σ**`. -/
noncomputable def sigmaStarStar (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : ℝ := etaMax η μ * (1 + lambdaPlus * gradHMax gradH μ ^ 2)
theorem sigmaStarStar_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    sigmaStarStar η gradH μ = etaMax η μ * (1 + lambdaPlus * gradHMax gradH μ ^ 2) := by rfl

/-- Decoupled replacement preconditioner div-grad coefficient `α**`. -/
noncomputable def alphaStarStar (η : X → ℝ) (μ : Measure X) : ℝ := lambdaPlus * etaMax η μ ^ 3
theorem alphaStarStar_def (η : X → ℝ) (μ : Measure X) :
    alphaStarStar η μ = lambdaPlus * etaMax η μ ^ 3 := by rfl

/-- Decoupled replacement upper bound on the preconditioned condition number. -/
noncomputable def kappaUbStarStar (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : ℝ :=
  max ((etaMax η μ / etaMin η μ) * (1 + lambdaPlus * gradHMax gradH μ ^ 2))
    ((lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3)
theorem kappaUbStarStar_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    kappaUbStarStar η gradH μ =
      max ((etaMax η μ / etaMin η μ) * (1 + lambdaPlus * gradHMax gradH μ ^ 2))
        ((lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3) := by rfl

/-- Almost-everywhere bound `η + lambdaPlus * η * ‖gradH‖² ≤ sigmaStar η gradH μ`. -/
theorem ae_le_sigmaStar {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    ∀ᵐ x ∂μ, η x + lambdaPlus * η x * ‖gradH x‖ ^ 2 ≤ sigmaStar η gradH μ := by
  rw [sigmaStar_def]; split_ifs with h0
  · exact ((ae_le_etaMax hη).and ((gradHMax_eq_zero_iff hgrad).mp h0)).mono
      fun _ ⟨hxη, hxg⟩ ↦ by simp [hxg, hxη]
  · exact ae_eta_add_mul_grad_sq_le_essSup lambdaPlus_pos.le hη hgrad hmin

/-- Lower bound `etaMax η μ ≤ sigmaStar η gradH μ`. -/
theorem etaMax_le_sigmaStar {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    etaMax η μ ≤ sigmaStar η gradH μ := by
  refine etaMax_le_of_ae_le hη (((ae_eta_pos hη hmin).and (ae_le_sigmaStar hη hgrad hmin)).mono
    fun x ⟨hpos, hx⟩ ↦ ?_)
  linarith [mul_nonneg (mul_nonneg lambdaPlus_pos.le hpos.le) (sq_nonneg ‖gradH x‖)]

/-- Strict positivity of `sigmaStar η gradH μ`. -/
theorem sigmaStar_pos {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    0 < sigmaStar η gradH μ :=
  (etaMax_pos hη hmin).trans_le (etaMax_le_sigmaStar hη hgrad hmin)

/-- Strict positivity of `alphaStar η gradH μ`. -/
theorem alphaStar_pos {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    [NeZero μ] (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ) : 0 < alphaStar η gradH μ := by
  have hmax := etaMax_pos hη hmin; have hlp := lambdaPlus_pos
  rw [alphaStar_def]; split_ifs <;> positivity

/-- The analytical condition-number bound `kappaUb η gradH μ` is at least `1`. -/
theorem one_le_kappaUb {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    1 ≤ kappaUb η gradH μ := by
  have hratio : 1 ≤ etaMax η μ / etaMin η μ := (one_le_div hmin).mpr (etaMin_le_etaMax hη)
  rw [kappaUb_def]; split_ifs
  · exact one_le_pow₀ hratio
  · exact le_max_of_le_left
      ((one_le_div hmin).mpr ((etaMin_le_etaMax hη).trans (etaMax_le_sigmaStar hη hgrad hmin)))

/-- Strict positivity of `kappaUb η gradH μ`. -/
theorem kappaUb_pos {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    0 < kappaUb η gradH μ := zero_lt_one.trans_le (one_le_kappaUb hη hgrad hmin)

/-- The optimal mass coefficient `sigmaStar` is bounded above by the decoupled `sigmaStarStar`. -/
theorem sigmaStar_le_sigmaStarStar {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) : sigmaStar η gradH μ ≤ sigmaStarStar η gradH μ := by
  rw [sigmaStar_def, sigmaStarStar_def]; split_ifs with h0
  · simp [h0]
  · refine essSup_eta_add_mul_grad_sq_le_of_ae_le lambdaPlus_pos.le hη hmin ?_
    refine ((ae_eta_pos hη hmin).and ((ae_le_etaMax hη).and
        (ae_norm_le_gradHMax hgrad))).mono fun x ⟨hpos, hxη, hxg⟩ ↦ ?_
    have hsq : ‖gradH x‖ ^ 2 ≤ gradHMax gradH μ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (gradH x)]) hxg
    have hprod := mul_le_mul hxη hsq (sq_nonneg _) (hpos.le.trans hxη)
    linarith [mul_le_mul_of_nonneg_left hprod lambdaPlus_pos.le]

/-- Strict positivity of `sigmaStarStar η gradH μ`. -/
theorem sigmaStarStar_pos {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    0 < sigmaStarStar η gradH μ :=
  (sigmaStar_pos hη hgrad hmin).trans_le (sigmaStar_le_sigmaStarStar hη hgrad hmin)

/-- Strict positivity of `alphaStarStar η μ`. -/
theorem alphaStarStar_pos {η : X → ℝ} {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ)
    (hmin : 0 < etaMin η μ) : 0 < alphaStarStar η μ := by
  rw [alphaStarStar_def]; exact mul_pos lambdaPlus_pos (pow_pos (etaMax_pos hη hmin) 3)

/-- The optimal condition-number bound `kappaUb` does not exceed the decoupled bound
`kappaUbStarStar`. -/
theorem kappaUb_le_kappaUbStarStar {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) : kappaUb η gradH μ ≤ kappaUbStarStar η gradH μ := by
  rw [kappaUb_def, kappaUbStarStar_def]; split_ifs with h0
  · refine le_max_of_le_right ?_
    exact le_mul_of_one_le_left (pow_nonneg (div_nonneg (etaMax_pos hη hmin).le hmin.le) 3)
      one_lt_lambdaPlus_div_lambdaMinus.le
  · refine max_le (le_max_of_le_left ?_) (le_max_right _ _)
    have hsig := sigmaStar_le_sigmaStarStar hη hgrad hmin
    rw [sigmaStarStar_def, ← mul_div_right_comm] at *
    exact div_le_div_of_nonneg_right hsig hmin.le

/-- The decoupled condition-number bound `kappaUbStarStar η gradH μ` is at least `1`. -/
theorem one_le_kappaUbStarStar {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) : 1 ≤ kappaUbStarStar η gradH μ :=
  (one_le_kappaUb hη hgrad hmin).trans (kappaUb_le_kappaUbStarStar hη hgrad hmin)

/-- Strict positivity of `kappaUbStarStar η gradH μ`. -/
theorem kappaUbStarStar_pos {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X}
    [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    0 < kappaUbStarStar η gradH μ := zero_lt_one.trans_le (one_le_kappaUbStarStar hη hgrad hmin)

/-- Convex linear-matrix-inequality feasible set of triples `(σ, α, γ) ∈ ℝ³` bounding
`sgnBlockMatrix` almost everywhere in the Loewner order. -/
def feasibleSetS (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    Set (ℝ × ℝ × ℝ) :=
  {p | ∀ᵐ x ∂μ,
    (precondBlockMatrix p.1 p.2.1 - sgnBlockMatrix (η x) (gradH x)).PosSemidef ∧
      (p.2.2 • sgnBlockMatrix (η x) (gradH x) - precondBlockMatrix p.1 p.2.1).PosSemidef}
theorem feasibleSetS_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    feasibleSetS η gradH μ = {p | ∀ᵐ x ∂μ,
      (precondBlockMatrix p.1 p.2.1 - sgnBlockMatrix (η x) (gradH x)).PosSemidef ∧
        (p.2.2 • sgnBlockMatrix (η x) (gradH x) -
          precondBlockMatrix p.1 p.2.1).PosSemidef} := by rfl
@[simp] theorem mem_feasibleSetS_iff {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure X} {p : ℝ × ℝ × ℝ} :
    p ∈ feasibleSetS η gradH μ ↔ ∀ᵐ x ∂μ,
      (precondBlockMatrix p.1 p.2.1 - sgnBlockMatrix (η x) (gradH x)).PosSemidef ∧
        (p.2.2 • sgnBlockMatrix (η x) (gradH x) - precondBlockMatrix p.1 p.2.1).PosSemidef := by rfl

/-- Infimum condition-number factor `γ*_P` over all feasible constant-coefficient preconditioner
parameters in `feasibleSetS`. -/
noncomputable def gammaStarP (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : ℝ := sInf ((fun p : ℝ × ℝ × ℝ ↦ p.2.2) '' feasibleSetS η gradH μ)
theorem gammaStarP_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    gammaStarP η gradH μ = sInf ((fun p : ℝ × ℝ × ℝ ↦ p.2.2) '' feasibleSetS η gradH μ) := by rfl

private theorem posSemidef_diagonal_two_sub {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) :
    (Matrix.diagonal ![a₁, b₁] - Matrix.diagonal ![a₂, b₂]).PosSemidef := by
  have heq : Matrix.diagonal ![a₁, b₁] - Matrix.diagonal ![a₂, b₂] =
      Matrix.diagonal ![a₁ - a₂, b₁ - b₂] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [sub_nonneg, ha, hb]

private theorem ae_loewner_of_inner_bounds {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure X} (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ) {σ α γ : ℝ} (hγ : 0 < γ)
    (hσ_low : ∀ᵐ x ∂μ, η x + lambdaPlus * η x * ‖gradH x‖ ^ 2 ≤ σ) (hσ_up : σ ≤ γ * etaMin η μ)
    (hα_low : lambdaPlus * etaMax η μ ^ 3 ≤ α) (hα_up : α ≤ γ * (lambdaMinus * etaMin η μ ^ 3)) :
    ∀ᵐ x ∂μ, (precondBlockMatrix σ α - sgnBlockMatrix (η x) (gradH x)).PosSemidef ∧
      (sgnBlockMatrix (η x) (gradH x) - γ⁻¹ • precondBlockMatrix σ α).PosSemidef := by
  have hinv_σ : γ⁻¹ * σ ≤ etaMin η μ := (inv_mul_le_iff₀ hγ).mpr hσ_up
  have hinv_α : γ⁻¹ * α ≤ lambdaMinus * etaMin η μ ^ 3 := (inv_mul_le_iff₀ hγ).mpr hα_up
  refine ((ae_eta_pos hη hmin).and ((etaMin_le_ae hη).and
      ((ae_pow_three_le_etaMax_pow_three hη hmin).and
        ((etaMin_pow_three_le_ae_pow_three hη hmin).and hσ_low)))).mono ?_
  rintro x ⟨hpos, hmin_x, hpow_max, hpow_min, hσx⟩
  constructor
  · rw [posSemidef_precondBlockMatrix_sub_sgnBlockMatrix_iff]
    refine ⟨by linarith [mul_nonneg (mul_nonneg lambdaPlus_pos.le hpos.le) (sq_nonneg ‖gradH x‖)],
      ?_⟩
    have hαx := (mul_le_mul_of_nonneg_left hpow_max lambdaPlus_pos.le).trans hα_low
    have hsum : Matrix.diagonal ![σ, α] - sgnReducedMatrix (η x) ‖gradH x‖ =
        (Matrix.diagonal ![σ, α] -
          Matrix.diagonal ![η x + lambdaPlus * η x * ‖gradH x‖ ^ 2, lambdaPlus * η x ^ 3]) +
        (Matrix.diagonal ![η x + lambdaPlus * η x * ‖gradH x‖ ^ 2, lambdaPlus * η x ^ 3] -
          sgnReducedMatrix (η x) ‖gradH x‖) := by abel
    rw [hsum]
    exact (posSemidef_diagonal_two_sub hσx hαx).add
      (sgnReducedMatrix_loewner_upper hpos.le ‖gradH x‖)
  · rw [smul_precondBlockMatrix, posSemidef_sgnBlockMatrix_sub_precondBlockMatrix_iff]
    refine ⟨hinv_σ.trans hmin_x, ?_⟩
    have hd0 : γ⁻¹ * σ ≤ η x + lambdaMinus * η x * ‖gradH x‖ ^ 2 := by
      linarith [hinv_σ.trans hmin_x,
        mul_nonneg (mul_nonneg lambdaMinus_pos.le hpos.le) (sq_nonneg ‖gradH x‖)]
    have hd1 := hinv_α.trans (mul_le_mul_of_nonneg_left hpow_min lambdaMinus_pos.le)
    have hsum : sgnReducedMatrix (η x) ‖gradH x‖ - Matrix.diagonal ![γ⁻¹ * σ, γ⁻¹ * α] =
        (sgnReducedMatrix (η x) ‖gradH x‖ -
          Matrix.diagonal ![η x + lambdaMinus * η x * ‖gradH x‖ ^ 2, lambdaMinus * η x ^ 3]) +
        (Matrix.diagonal ![η x + lambdaMinus * η x * ‖gradH x‖ ^ 2, lambdaMinus * η x ^ 3] -
          Matrix.diagonal ![γ⁻¹ * σ, γ⁻¹ * α]) := by abel
    rw [hsum]
    exact (sgnReducedMatrix_loewner_lower hpos.le ‖gradH x‖).add
      (posSemidef_diagonal_two_sub hd0 hd1)

/-- Almost-everywhere pointwise $3 \times 3$ Loewner bounds `(kappaUb)⁻¹ A* ≤ M(x) ≤ A*` for the
optimal preconditioner coefficients `(sigmaStar, alphaStar, kappaUb)`. -/
theorem ae_loewner_sgnBlockMatrix_sigmaStar {η : X → ℝ}
    {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ)
    (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    ∀ᵐ x ∂μ,
      (precondBlockMatrix (sigmaStar η gradH μ) (alphaStar η gradH μ) -
        sgnBlockMatrix (η x) (gradH x)).PosSemidef ∧
      (sgnBlockMatrix (η x) (gradH x) -
        (kappaUb η gradH μ)⁻¹ •
          precondBlockMatrix (sigmaStar η gradH μ) (alphaStar η gradH μ)).PosSemidef := by
  by_cases h0 : gradHMax gradH μ = 0
  · have hgrad0 : gradH =ᵐ[μ] 0 := (gradHMax_eq_zero_iff hgrad).mp h0
    have hsig : sigmaStar η gradH μ = etaMax η μ := by simp [sigmaStar_def, h0]
    have halp : alphaStar η gradH μ = (1 / 3) * etaMax η μ ^ 3 := by simp [alphaStar_def, h0]
    have hkap : kappaUb η gradH μ = (etaMax η μ / etaMin η μ) ^ 3 := by simp [kappaUb_def, h0]
    have hmax_pos : 0 < etaMax η μ := etaMax_pos hη hmin
    have hmin_le_max : etaMin η μ ≤ etaMax η μ := etaMin_le_etaMax hη
    refine (hgrad0.and ((etaMin_le_ae hη).and ((ae_le_etaMax hη).and
        ((ae_pow_three_le_etaMax_pow_three hη hmin).and
          (etaMin_pow_three_le_ae_pow_three hη hmin))))).mono ?_
    rintro x ⟨hxg, hmin_x, hmax_x, hpow_max, hpow_min⟩
    simp only [Pi.zero_apply] at hxg
    rw [hsig, halp, hkap, hxg, sgnBlockMatrix_zero_right]
    constructor
    · rw [sub_precondBlockMatrix, posSemidef_precondBlockMatrix_iff]
      exact ⟨sub_nonneg.mpr hmax_x, by linarith⟩
    · rw [smul_precondBlockMatrix, sub_precondBlockMatrix, posSemidef_precondBlockMatrix_iff]
      refine ⟨sub_nonneg.mpr ?_, sub_nonneg.mpr ?_⟩
      · have hr_le_one : etaMin η μ / etaMax η μ ≤ 1 := (div_le_one hmax_pos).mpr hmin_le_max
        have hr_nonneg : 0 ≤ etaMin η μ / etaMax η μ := div_nonneg hmin.le hmax_pos.le
        have hpow_le : (etaMin η μ / etaMax η μ) ^ 3 ≤ etaMin η μ / etaMax η μ := by
          calc (etaMin η μ / etaMax η μ) ^ 3
              = (etaMin η μ / etaMax η μ) * (etaMin η μ / etaMax η μ) ^ 2 := by ring
            _ ≤ (etaMin η μ / etaMax η μ) * 1 :=
                mul_le_mul_of_nonneg_left (by nlinarith) hr_nonneg
            _ = etaMin η μ / etaMax η μ := mul_one _
        rw [← inv_pow, inv_div]
        exact (mul_le_mul_of_nonneg_right hpow_le hmax_pos.le).trans
          ((div_mul_cancel₀ _ hmax_pos.ne').trans_le hmin_x)
      · have hinv_alp : ((etaMax η μ / etaMin η μ) ^ 3)⁻¹ * ((1 / 3) * etaMax η μ ^ 3) =
            (1 / 3) * etaMin η μ ^ 3 := by
          have := hmax_pos.ne'; have := hmin.ne'; field_simp
        rw [hinv_alp]; linarith
  · have halp : alphaStar η gradH μ = lambdaPlus * etaMax η μ ^ 3 := by simp [alphaStar_def, h0]
    have hkap : kappaUb η gradH μ = max (sigmaStar η gradH μ / etaMin η μ)
        ((lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3) := by simp [kappaUb_def, h0]
    refine ae_loewner_of_inner_bounds hη hmin (kappaUb_pos hη hgrad hmin)
      (ae_le_sigmaStar hη hgrad hmin) ?_ (by linarith) ?_
    · rw [hkap]; exact (div_le_iff₀ hmin).mp (le_max_left _ _)
    · rw [halp, hkap]
      have hden_pos : 0 < lambdaMinus * etaMin η μ ^ 3 := mul_pos lambdaMinus_pos (pow_pos hmin 3)
      have hfrac : (lambdaPlus * etaMax η μ ^ 3) / (lambdaMinus * etaMin η μ ^ 3) =
          (lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3 := by
        rw [div_pow, mul_div_mul_comm]
      exact (div_le_iff₀ hden_pos).mp (hfrac.trans_le (le_max_right _ _))

/-- Feasibility of `(sigmaStar, alphaStar, kappaUb)` in the LMI constraint set `feasibleSetS`. -/
theorem mem_feasibleSetS_sigmaStar {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) :
    (sigmaStar η gradH μ, alphaStar η gradH μ, kappaUb η gradH μ) ∈ feasibleSetS η gradH μ := by
  rw [mem_feasibleSetS_iff]
  have hkap_pos := kappaUb_pos hη hgrad hmin
  refine (ae_loewner_sgnBlockMatrix_sigmaStar hη hgrad hmin).mono fun x ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩
  have hscaled := h2.smul hkap_pos.le
  rwa [smul_sub, smul_smul, mul_inv_cancel₀ hkap_pos.ne', one_smul] at hscaled

/-- Almost-everywhere pointwise $3 \times 3$ Loewner bounds
`(kappaUbStarStar)⁻¹ A** ≤ M(x) ≤ A**` for the decoupled replacement coefficients
`(sigmaStarStar, alphaStarStar, kappaUbStarStar)`. -/
theorem ae_loewner_sgnBlockMatrix_sigmaStarStar {η : X → ℝ}
    {gradH : X → EuclideanSpace ℝ (Fin 2)} {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ)
    (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    ∀ᵐ x ∂μ,
      (precondBlockMatrix (sigmaStarStar η gradH μ) (alphaStarStar η μ) -
        sgnBlockMatrix (η x) (gradH x)).PosSemidef ∧
      (sgnBlockMatrix (η x) (gradH x) -
        (kappaUbStarStar η gradH μ)⁻¹ •
          precondBlockMatrix (sigmaStarStar η gradH μ) (alphaStarStar η μ)).PosSemidef := by
  refine ae_loewner_of_inner_bounds hη hmin (kappaUbStarStar_pos hη hgrad hmin) ?_ ?_
    (by rw [alphaStarStar_def]) ?_
  · exact (ae_le_sigmaStar hη hgrad hmin).mono fun _ hx ↦
      hx.trans (sigmaStar_le_sigmaStarStar hη hgrad hmin)
  · rw [sigmaStarStar_def, kappaUbStarStar_def]
    exact (div_le_iff₀ hmin).mp ((mul_div_right_comm _ _ _).trans_le (le_max_left _ _))
  · rw [alphaStarStar_def, kappaUbStarStar_def]
    have hden_pos : 0 < lambdaMinus * etaMin η μ ^ 3 := mul_pos lambdaMinus_pos (pow_pos hmin 3)
    have hfrac : (lambdaPlus * etaMax η μ ^ 3) / (lambdaMinus * etaMin η μ ^ 3) =
        (lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3 := by
      rw [div_pow, mul_div_mul_comm]
    exact (div_le_iff₀ hden_pos).mp (hfrac.trans_le (le_max_right _ _))

/-- Feasibility of `(sigmaStarStar, alphaStarStar, kappaUbStarStar)` in `feasibleSetS`. -/
theorem mem_feasibleSetS_sigmaStarStar {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) :
    (sigmaStarStar η gradH μ, alphaStarStar η μ, kappaUbStarStar η gradH μ) ∈
      feasibleSetS η gradH μ := by
  rw [mem_feasibleSetS_iff]
  have hkap_pos := kappaUbStarStar_pos hη hgrad hmin
  refine (ae_loewner_sgnBlockMatrix_sigmaStarStar hη hgrad hmin).mono fun x ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩
  have hscaled := h2.smul hkap_pos.le
  rwa [smul_sub, smul_smul, mul_inv_cancel₀ hkap_pos.ne', one_smul] at hscaled

end MeasureBounds

end Papers.arxiv_2506_16045
