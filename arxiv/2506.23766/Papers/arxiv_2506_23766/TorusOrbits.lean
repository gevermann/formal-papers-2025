module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766, https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Papers.arxiv_2506_23766.IntegralBasis
public import Papers.arxiv_2506_23766.GramMatrices
public import PaperLib.NumberTheory.NumberField.LatticeShape
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torus Orbits and `GL_3(ℤ)` Reduction for Shapes of Pure Quartic Fields

This file connects the Minkowski Gram matrices of pure quartic fields (`GramMatrices.lean`) and
Funakura integral bases (`IntegralBasis.lean`) to `NumberField.shape` in `ShapeSpace 3`, removes
the `b`-dependence in Types I and V via explicit `GL_3(ℤ) × GO_3(ℝ)` reductions, and proves
exact step-weight integrals on the box `W(R₁, R₂)`.

## Main declarations

* `Papers.arxiv_2506_23766.torusDiagParam`, `torusHalfDiagParam`, `torusMat`,
  `torusOrbitPoint`: diagonal torus parameter matrices and `D(x₁, x₂)` of determinant `1`.
* `Papers.arxiv_2506_23766.torusGL`, `torusNormPosDef`, `torusShape`: `GL_3(ℝ)` representative,
  normalized positive-definite matrix in `NormPosDefMatrix 3`, and shape in `ShapeSpace 3`.
* `Papers.arxiv_2506_23766.shape_pureQuarticField_eq_torusShape`: exact equality between
  `NumberField.shape (PureQuarticField (tripleValue a b c))` (cast along `finrank = 4`) and
  `torusShape (quarticTypeOf (tripleValue a b c)) b (|a| / c) b`.
* `Papers.arxiv_2506_23766.canonicalChangeMatrixThree`, `canonicalTorusGL`,
  `canonicalTorusShape`, `changeMatrixThree_I_reduction`, `changeMatrixThree_V_reduction`,
  `torusShape_eq_canonicalTorusShape`, `shape_pureQuarticField_eq_canonicalTorusShape`:
  `b`-independent canonical torus orbits and explicit `GL_3(ℤ) × GO_3(ℝ)` reductions.
* `Papers.arxiv_2506_23766.shapeParams`, `lambdaParams`, `canonicalTorusOrbit`, `wTorusSet`,
  `integral_wTorus_area`, `integral_step_natFloor`, `integral_wTorus_step_weight`: torus locus
  and exact step-function integrals on `W(R₁, R₂)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 1.2 (`Apr_14.tex:402-425`) and Section 4 (`Apr_14.tex:1018-1078`) of `Apr_14.tex`.

## Formalization Notes

* For integer `R₂ = n ≥ 1`, `∫_{1}^{n} w(⌊x₂⌋) dx₂ = ∑_{k ∈ [1, n)} w(k)` (`Finset.Ico 1 n`),
  differing by the `k = n` term from `∑_{k=1}^{n} w(k)` in `Apr_14.tex:1076`.
-/

public section

open NumberField
open scoped Matrix

namespace Papers.arxiv_2506_23766

/-! ### 1. Torus Parameter Matrices, `torusGL`, and `torusNormPosDef` -/

/-- Diagonal torus parameter matrix `diag(1 / x₂, √(1 / x₁), √x₁)` in Funakura's `(α, β, γ)`
slot order, matching `torusDiagMatrix a b c` at `(x₁, x₂) = (|a| / c, b)`. -/
noncomputable def torusDiagParam (x₁ x₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1 / x₂, Real.sqrt (1 / x₁), Real.sqrt x₁]

theorem torusDiagParam_def (x₁ x₂ : ℝ) :
    torusDiagParam x₁ x₂ = Matrix.diagonal ![1 / x₂, Real.sqrt (1 / x₁), Real.sqrt x₁] := by
  rfl

/-- Positive square-root diagonal factor `diag(√(1 / x₂), (1 / x₁)^{1/4}, x₁^{1/4})`. -/
noncomputable def torusHalfDiagParam (x₁ x₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![Real.sqrt (1 / x₂), Real.sqrt (Real.sqrt (1 / x₁)), Real.sqrt (Real.sqrt x₁)]

theorem torusHalfDiagParam_def (x₁ x₂ : ℝ) :
    torusHalfDiagParam x₁ x₂ =
      Matrix.diagonal
        ![Real.sqrt (1 / x₂), Real.sqrt (Real.sqrt (1 / x₁)), Real.sqrt (Real.sqrt x₁)] := by
  rfl

/-- Determinant-one diagonal torus matrix `x₂^{1/3} · diag(1 / x₂, √(1 / x₁), √x₁)`. -/
noncomputable def torusMat (x₁ x₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (x₂ ^ ((1 : ℝ) / 3)) • torusDiagParam x₁ x₂

theorem torusMat_def (x₁ x₂ : ℝ) :
    torusMat x₁ x₂ = (x₂ ^ ((1 : ℝ) / 3)) • torusDiagParam x₁ x₂ := by
  rfl

/-- The diagonal torus orbit matrix `D(x₁, x₂) = x₂^{1/3} · diag(x₁⁻¹, x₂⁻¹, x₁)` from
`Apr_14.tex:1052` (in the paper's `(β, α, γ)` slot order with `x₁ = √(|a| / c)`). -/
noncomputable def torusOrbitPoint (x₁ x₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (x₂ ^ ((1 : ℝ) / 3)) • Matrix.diagonal ![x₁⁻¹, x₂⁻¹, x₁]

theorem torusOrbitPoint_def (x₁ x₂ : ℝ) :
    torusOrbitPoint x₁ x₂ = (x₂ ^ ((1 : ℝ) / 3)) • Matrix.diagonal ![x₁⁻¹, x₂⁻¹, x₁] := by
  rfl

/-- At `(x₁, x₂) = (|a| / c, b)`, `torusDiagParam` coincides with `torusDiagMatrix a b c`. -/
theorem torusDiagParam_eq_torusDiagMatrix {a b c : ℤ} (ha : a ≠ 0) (hc : 0 < c) :
    torusDiagParam (|(a : ℝ)| / (c : ℝ)) (b : ℝ) = torusDiagMatrix a b c := by
  have haR : (|(a : ℝ)| : ℝ) ≠ 0 := (abs_pos.mpr (Int.cast_ne_zero.mpr ha)).ne'
  have hcR : (c : ℝ) ≠ 0 := (Int.cast_pos.mpr hc).ne'
  rw [torusDiagParam_def, torusDiagMatrix_def]
  congr 1; ext i; fin_cases i
  · rfl
  · change Real.sqrt (1 / (|(a : ℝ)| / (c : ℝ))) = Real.sqrt ((c : ℝ) / |(a : ℝ)|)
    congr 1; field_simp [haR, hcR]
  · rfl

/-- `torusHalfDiagParam x₁ x₂ * (torusHalfDiagParam x₁ x₂)ᵀ = torusDiagParam x₁ x₂` for
`x₁, x₂ > 0`. -/
theorem torusHalfDiagParam_mul_transpose {x₁ x₂ : ℝ} (_hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    torusHalfDiagParam x₁ x₂ * (torusHalfDiagParam x₁ x₂)ᵀ = torusDiagParam x₁ x₂ := by
  rw [torusHalfDiagParam_def, torusDiagParam_def, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i
  · change Real.sqrt (1 / x₂) * Real.sqrt (1 / x₂) = 1 / x₂
    exact Real.mul_self_sqrt (one_div_nonneg.mpr hx₂.le)
  · change Real.sqrt (Real.sqrt (1 / x₁)) * Real.sqrt (Real.sqrt (1 / x₁)) = Real.sqrt (1 / x₁)
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  · change Real.sqrt (Real.sqrt x₁) * Real.sqrt (Real.sqrt x₁) = Real.sqrt x₁
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)

/-- Determinant of `torusDiagParam x₁ x₂` equals `1 / x₂` for `0 < x₁`. -/
theorem det_torusDiagParam {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    (torusDiagParam x₁ x₂).det = 1 / x₂ := by
  rw [torusDiagParam_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_assoc, ← Real.sqrt_mul (one_div_nonneg.mpr hx₁.le), one_div_mul_cancel hx₁.ne',
    Real.sqrt_one, mul_one]

/-- Determinant of `torusHalfDiagParam x₁ x₂` equals `√(1 / x₂)` for `0 < x₁`, `0 < x₂`. -/
theorem det_torusHalfDiagParam {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (_hx₂ : 0 < x₂) :
    (torusHalfDiagParam x₁ x₂).det = Real.sqrt (1 / x₂) := by
  rw [torusHalfDiagParam_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_assoc, ← Real.sqrt_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (one_div_nonneg.mpr hx₁.le), one_div_mul_cancel hx₁.ne',
    Real.sqrt_one, Real.sqrt_one, mul_one]

/-- Determinant of `torusMat x₁ x₂` equals `1` for `0 < x₁`, `0 < x₂`. -/
theorem det_torusMat {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (torusMat x₁ x₂).det = 1 := by
  rw [torusMat_def, Matrix.det_smul, Fintype.card_fin, det_torusDiagParam hx₁]
  have hpow : (x₂ ^ ((1 : ℝ) / 3)) ^ 3 = x₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₂.le]; norm_num
  rw [hpow, mul_one_div_cancel hx₂.ne']

/-- Determinant of `torusOrbitPoint x₁ x₂` equals `1` for `0 < x₁`, `0 < x₂`. -/
theorem det_torusOrbitPoint {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (torusOrbitPoint x₁ x₂).det = 1 := by
  rw [torusOrbitPoint_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_diagonal,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpow : (x₂ ^ ((1 : ℝ) / 3)) ^ 3 = x₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₂.le]; norm_num
  rw [hpow]; field_simp [hx₁.ne', hx₂.ne']

/-- Unimodular permutation matrix in `GL (Fin 3) ℤ` swapping coordinates `0` and `1`
(mapping Funakura's `(α, β, γ)` order to the paper's `(β, α, γ)` order). -/
def perm01GL : GL (Fin 3) ℤ :=
  ⟨Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]],
   Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Conjugating `torusMat (x₁ ^ 2) x₂` by `perm01GL` yields `torusOrbitPoint x₁ x₂`
(`D(x₁, x₂)`) for every `0 < x₁`. -/
theorem torusOrbitPoint_eq_perm_conj_torusMat {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    ((perm01GL : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast) * torusMat (x₁ ^ 2) x₂ *
      ((perm01GL : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast)ᵀ = torusOrbitPoint x₁ x₂ := by
  have hsq1 : Real.sqrt (x₁ ^ 2) = x₁ := Real.sqrt_sq hx₁.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [perm01GL, torusMat_def, torusDiagParam_def, torusOrbitPoint_def, Matrix.mul_apply,
      Fin.sum_univ_three, hsq1, one_div]

private lemma det_changeMatrixThree_real_eq (t : QuarticType) (b : ℤ) :
    ((changeMatrixThree t b).map ((↑) : ℚ → ℝ)).det = ((changeMatrixThree t b).det : ℝ) :=
  (RingHom.map_det (Rat.castHom ℝ) (changeMatrixThree t b)).symm

private lemma det_changeMatrixThree_real_ne_zero (t : QuarticType) (b : ℤ) :
    ((changeMatrixThree t b).map ((↑) : ℚ → ℝ)).det ≠ 0 := by
  rw [det_changeMatrixThree_real_eq, det_changeMatrixThree]
  cases t <;> norm_num

private lemma det_torusGL_mat_ne_zero (t : QuarticType) (b : ℤ) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) * torusHalfDiagParam x₁ x₂).det ≠ 0 := by
  rw [Matrix.det_mul, det_torusHalfDiagParam hx₁ hx₂]
  exact mul_ne_zero (det_changeMatrixThree_real_ne_zero t b)
    (Real.sqrt_pos.mpr (one_div_pos.mpr hx₂)).ne'

/-- Invertible `3 × 3` real matrix `C_{t,3}(b) * torusHalfDiagParam x₁ x₂` representing the
torus-orbit point in `GL (Fin 3) ℝ`. -/
noncomputable def torusGL (t : QuarticType) (b : ℤ) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) : GL (Fin 3) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) * torusHalfDiagParam x₁ x₂)
    (det_torusGL_mat_ne_zero t b hx₁ hx₂)

@[simp]
theorem coe_torusGL (t : QuarticType) (b : ℤ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ((torusGL t b hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      ((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) * torusHalfDiagParam x₁ x₂ := by
  rfl

/-- `torusGL * torusGLᵀ = C_{t,3}(b) * torusDiagParam x₁ x₂ * C_{t,3}(b)ᵀ`. -/
theorem torusGL_mul_transpose (t : QuarticType) (b : ℤ) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ((torusGL t b hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        ((torusGL t b hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      ((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) * torusDiagParam x₁ x₂ *
        ((changeMatrixThree t b).map ((↑) : ℚ → ℝ))ᵀ := by
  rw [coe_torusGL, Matrix.transpose_mul]
  calc
    ((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) * torusHalfDiagParam x₁ x₂ *
        ((torusHalfDiagParam x₁ x₂)ᵀ * ((changeMatrixThree t b).map ((↑) : ℚ → ℝ))ᵀ)
        = ((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) *
            (torusHalfDiagParam x₁ x₂ * (torusHalfDiagParam x₁ x₂)ᵀ) *
            ((changeMatrixThree t b).map ((↑) : ℚ → ℝ))ᵀ := by simp only [Matrix.mul_assoc]
    _ = ((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) * torusDiagParam x₁ x₂ *
          ((changeMatrixThree t b).map ((↑) : ℚ → ℝ))ᵀ := by
          rw [torusHalfDiagParam_mul_transpose hx₁ hx₂]

/-- The determinant-one positive-definite matrix in `NumberField.NormPosDefMatrix 3` associated
to `torusGL t b hx₁ hx₂`, equal to
`(x₂ ^ (1/3) * |det C_{t,3}(b)| ^ (-2/3)) • (C_{t,3}(b) * torusDiagParam x₁ x₂ * C_{t,3}(b)ᵀ)`. -/
noncomputable def torusNormPosDef (t : QuarticType) (b : ℤ) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) : NormPosDefMatrix 3 :=
  let C : Matrix (Fin 3) (Fin 3) ℝ := (changeMatrixThree t b).map ((↑) : ℚ → ℝ)
  let c : ℝ := x₂ ^ ((1 : ℝ) / 3) * |((changeMatrixThree t b).det : ℝ)| ^ (-(2 : ℝ) / 3)
  have hdetC_pos : 0 < |((changeMatrixThree t b).det : ℝ)| := by
    rw [← det_changeMatrixThree_real_eq, abs_pos]
    exact det_changeMatrixThree_real_ne_zero t b
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos hx₂ _) (Real.rpow_pos_of_pos hdetC_pos _)
  { mat := c • (C * torusDiagParam x₁ x₂ * Cᵀ)
    posDef := by
      let A := torusGL t b hx₁ hx₂
      rw [(torusGL_mul_transpose t b hx₁ hx₂).symm]
      have hinj : Function.Injective (A : Matrix (Fin 3) (Fin 3) ℝ).vecMul := by
        intro x y hxy
        have h := congrArg (· ᵥ* ((A⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) hxy
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at h
        change x ᵥ* ((A * A⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
          y ᵥ* ((A * A⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) at h
        simpa using h
      have hpos : ((A : Matrix (Fin 3) (Fin 3) ℝ) *
          (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).PosDef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.PosDef.mul_conjTranspose_self (A : Matrix (Fin 3) (Fin 3) ℝ) hinj
      exact hpos.smul hc_pos
    det_eq_one := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        det_torusDiagParam hx₁, det_changeMatrixThree_real_eq]
      have hpow1 : (x₂ ^ ((1 : ℝ) / 3)) ^ 3 = x₂ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx₂.le]; norm_num
      have hpow2 : (|((changeMatrixThree t b).det : ℝ)| ^ (-(2 : ℝ) / 3)) ^ 3 =
          |((changeMatrixThree t b).det : ℝ)| ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdetC_pos.le]; congr 1; ring
      have hsq : ((changeMatrixThree t b).det : ℝ) * (1 / x₂) *
          ((changeMatrixThree t b).det : ℝ) =
          |((changeMatrixThree t b).det : ℝ)| ^ (2 : ℝ) * (1 / x₂) := by
        rw [Real.rpow_two, sq_abs]; ring
      dsimp only [c]
      rw [mul_pow, hpow1, hpow2, hsq]
      calc
        x₂ * |((changeMatrixThree t b).det : ℝ)| ^ (-(2 : ℝ)) *
            (|((changeMatrixThree t b).det : ℝ)| ^ (2 : ℝ) * (1 / x₂))
            = (x₂ * (1 / x₂)) *
                (|((changeMatrixThree t b).det : ℝ)| ^ (-(2 : ℝ)) *
                  |((changeMatrixThree t b).det : ℝ)| ^ (2 : ℝ)) := by ring
        _ = 1 * |((changeMatrixThree t b).det : ℝ)| ^ (-(2 : ℝ) + 2) := by
              rw [mul_one_div_cancel hx₂.ne', ← Real.rpow_add hdetC_pos]
        _ = 1 := by norm_num }

/-- Explicit matrix formula for `torusNormPosDef`. -/
theorem torusNormPosDef_mat (t : QuarticType) (b : ℤ) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (torusNormPosDef t b hx₁ hx₂).mat =
      (x₂ ^ ((1 : ℝ) / 3) * |((changeMatrixThree t b).det : ℝ)| ^ (-(2 : ℝ) / 3)) •
        (((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) * torusDiagParam x₁ x₂ *
          ((changeMatrixThree t b).map ((↑) : ℚ → ℝ))ᵀ) := by
  rfl

/-- For Type II, `(torusNormPosDef .II b hx₁ hx₂).mat` equals `torusMat x₁ x₂`. -/
theorem torusNormPosDef_II_mat (b : ℤ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (torusNormPosDef .II b hx₁ hx₂).mat = torusMat x₁ x₂ := by
  have hC : ((changeMatrixThree .II b).map ((↑) : ℚ → ℝ)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [changeMatrixThree_apply]
  rw [torusNormPosDef_mat, det_changeMatrixThree, hC, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, torusMat_def]
  norm_num

/-! ### 2. `torusShape` and Exact Equality with `NumberField.shape (PureQuarticField m)` -/

/-- Row frame in `EuclideanSpace ℝ (Fin 3)` formed by the rows of a `3 × 3` real matrix. -/
noncomputable def torusRowFrame (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ WithLp.toLp 2 (A i)

/-- The Gram matrix of `torusRowFrame A` equals `A * Aᵀ`. -/
theorem gram_torusRowFrame (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.gram ℝ (torusRowFrame A) = A * Aᵀ := by
  ext i j
  rw [Matrix.gram_apply, torusRowFrame, torusRowFrame, PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.transpose_apply, mul_comm]

/-- For every `A : GL (Fin 3) ℝ`, `torusRowFrame A` is `ℝ`-linearly independent. -/
theorem linearIndependent_torusRowFrame (A : GL (Fin 3) ℝ) :
    LinearIndependent ℝ (torusRowFrame (A : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : c ᵥ* (A : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, torusRowFrame] at hk
    simpa [Matrix.vecMul, dotProduct] using hk
  have hc0 : c = 0 := by
    have h := congrArg (· ᵥ* ((A⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) hvec
    rw [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h
    change c ᵥ* ((A * A⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 0 at h
    simpa using h
  intro i
  exact congrFun hc0 i

private lemma gramShape_rowFrame_mul_left (U : GL (Fin 3) ℤ) (A : GL (Fin 3) ℝ) :
    NumberField.gramShape (by omega)
        (linearIndependent_torusRowFrame
          (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U * A)) =
      NumberField.gramShape (by omega) (linearIndependent_torusRowFrame A) := by
  have hrow : torusRowFrame ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U * A :
        GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      fun i ↦ ∑ j : Fin 3, ((U : Matrix (Fin 3) (Fin 3) ℤ) i j : ℝ) •
        torusRowFrame (A : Matrix (Fin 3) (Fin 3) ℝ) j := by
    funext i; ext k
    simp only [torusRowFrame, Units.val_mul, Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hli' : LinearIndependent ℝ (fun i : Fin 3 ↦ ∑ j : Fin 3,
      ((U : Matrix (Fin 3) (Fin 3) ℤ) i j : ℝ) •
        torusRowFrame (A : Matrix (Fin 3) (Fin 3) ℝ) j) := by
    rw [← hrow]; exact linearIndependent_torusRowFrame _
  have h1 : NumberField.gramShape (by omega)
      (linearIndependent_torusRowFrame
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U * A)) =
      NumberField.gramShape (by omega) hli' := by
    refine NumberField.gramShape_eq_of_gram_eq_smul (by omega) _ hli' one_pos ?_
    rw [one_smul, hrow]
  exact h1.trans
    (NumberField.gramShape_mulVec (by omega) U (linearIndependent_torusRowFrame A) hli')

private lemma gramShape_rowFrame_mul_right (A : GL (Fin 3) ℝ) {O : GL (Fin 3) ℝ}
    (hO : O ∈ NumberField.generalOrthogonalGroup 3) :
    NumberField.gramShape (by omega) (linearIndependent_torusRowFrame (A * O)) =
      NumberField.gramShape (by omega) (linearIndependent_torusRowFrame A) := by
  obtain ⟨c, hc_pos, hO_eq⟩ :=
    NumberField.mul_transpose_eq_smul_one_of_mem_generalOrthogonalGroup hO
  refine NumberField.gramShape_eq_of_gram_eq_smul (by omega) _ _ hc_pos ?_
  rw [gram_torusRowFrame, gram_torusRowFrame, Units.val_mul, Matrix.transpose_mul]
  calc
    (A : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ) *
        ((O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)
        = (A : Matrix (Fin 3) (Fin 3) ℝ) *
            ((O : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *
            (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (A : Matrix (Fin 3) (Fin 3) ℝ) * (c • 1) * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
          rw [hO_eq]
    _ = c • ((A : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := by simp

/-- The point in `NumberField.ShapeSpace 3` on the torus orbit of type `t` and integer `b`
evaluated at `(x₁, x₂)` (totalized to `ShapeSpace.mk 1` outside `0 < x₁ ∧ 0 < x₂`). -/
noncomputable def torusShape (t : QuarticType) (b : ℤ) (x₁ x₂ : ℝ) : ShapeSpace 3 :=
  if h : 0 < x₁ ∧ 0 < x₂ then
    NumberField.gramShape (by omega) (linearIndependent_torusRowFrame (torusGL t b h.1 h.2))
  else
    ShapeSpace.mk 1

theorem torusShape_of_pos (t : QuarticType) (b : ℤ) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    torusShape t b x₁ x₂ =
      NumberField.gramShape (by omega)
        (linearIndependent_torusRowFrame (torusGL t b hx₁ hx₂)) := by
  simp [torusShape, hx₁, hx₂]

theorem torusShape_of_not_pos (t : QuarticType) (b : ℤ) {x₁ x₂ : ℝ}
    (h : ¬ (0 < x₁ ∧ 0 < x₂)) :
    torusShape t b x₁ x₂ = ShapeSpace.mk 1 := by
  simp [torusShape, h]

private lemma shapeSpace_cast_gramShape_three {n : ℕ} (hn : n = 3)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {v₁ : Fin n → E₁} (hv₁ : LinearIndependent ℝ v₁)
    {v₂ : Fin 3 → E₂} (hv₂ : LinearIndependent ℝ v₂)
    {s : ℝ} (hs : 0 < s)
    (hgram : ∀ i j : Fin n,
      @inner ℝ E₁ _ (v₁ i) (v₁ j) =
        s * @inner ℝ E₂ _ (v₂ (Fin.cast hn i)) (v₂ (Fin.cast hn j))) :
    (congrArg ShapeSpace hn) ▸ NumberField.gramShape (by omega) hv₁ =
      NumberField.gramShape (by omega) hv₂ := by
  subst hn
  refine NumberField.gramShape_eq_of_gram_eq_smul (by omega) hv₁ hv₂ hs ?_
  ext i j
  simp only [Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul]
  exact hgram i j

private noncomputable def funakuraTraceZeroBasis {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    Module.Basis (Fin 3) ℤ
      (NumberField.traceZeroSubmodule (PureQuarticField (tripleValue a b c))) := by
  let K := PureQuarticField (tripleValue a b c)
  have hne := normal_ne_zero hF
  have hfin : Module.finrank ℚ K = 4 := finrank_pureQuarticField hne.2.1 hne.2.2
  let bInt : Module.Basis (Fin 4) ℤ (𝓞 K) := funakuraIntegralBasis hF
  have hb0 : bInt 0 = 1 := Subtype.ext <| by
    change ((funakuraIntegralBasis hF 0 : 𝓞 K) : K) = 1
    rw [coe_funakuraIntegralBasis_apply, funakuraBasisVec_zero]
  refine Module.Basis.mk
    (v := fun i : Fin 3 ↦ ⟨NumberField.traceZeroMap K (bInt i.succ), ⟨bInt i.succ, rfl⟩⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro w hw i
    have hsum : (∑ j : Fin 3, w j • NumberField.traceZeroMap K (bInt j.succ)) = 0 := by
      have := congrArg Subtype.val hw; simpa using this
    have hcomb : NumberField.traceZeroMap K (∑ j : Fin 3, w j • bInt j.succ) = 0 := by
      rw [map_sum]; simpa only [map_smul] using hsum
    simp only [NumberField.traceZeroMap_apply, hfin, sub_eq_zero] at hcomb
    have hsum_eq : (∑ j : Fin 3, ((4 : ℤ) * w j) • bInt j.succ) =
        (Algebra.trace ℤ (𝓞 K) (∑ j : Fin 3, w j • bInt j.succ)) • bInt 0 := by
      rw [hb0]
      calc
        ∑ j : Fin 3, ((4 : ℤ) * w j) • bInt j.succ
            = (4 : ℤ) • ∑ j : Fin 3, w j • bInt j.succ := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (smul_smul _ _ _).symm
        _ = (Algebra.trace ℤ (𝓞 K) (∑ j : Fin 3, w j • bInt j.succ)) • (1 : 𝓞 K) := hcomb
    have hlin := Fintype.linearIndependent_iff.mp bInt.linearIndependent
    let u : Fin 4 → ℤ :=
      Fin.cons (-Algebra.trace ℤ (𝓞 K) (∑ j : Fin 3, w j • bInt j.succ))
        (fun j : Fin 3 ↦ (4 : ℤ) * w j)
    have hu : ∑ k : Fin 4, u k • bInt k = 0 := by
      rw [Fin.sum_univ_succ]; simp only [u, Fin.cons_zero, Fin.cons_succ, neg_smul]
      rw [hsum_eq, neg_add_cancel]
    have hi0 := hlin u hu i.succ
    simp only [u, Fin.cons_succ] at hi0
    omega
  · rintro ⟨y, ⟨x, rfl⟩⟩ _
    obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (bInt.span_eq ▸ Submodule.mem_top (x := x))
    have hy_eq : NumberField.traceZeroMap K x =
        ∑ j : Fin 3, w j.succ • NumberField.traceZeroMap K (bInt j.succ) := by
      rw [← hw, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_succ, map_add, map_smul,
        hb0, NumberField.traceZeroMap_one, smul_zero, zero_add, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨Finsupp.onFinset Finset.univ
      (fun j ↦ w j.succ) (fun _ _ ↦ Finset.mem_univ _), ?_⟩
    apply Subtype.ext
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finsupp.onFinset_apply, Submodule.coe_sum, SetLike.val_smul]
    exact hy_eq.symm

private lemma coe_funakuraTraceZeroBasis_apply {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] (i : Fin 3) :
    ((funakuraTraceZeroBasis hF i : 𝓞 (PureQuarticField (tripleValue a b c))) :
        PureQuarticField (tripleValue a b c)) =
      4 * funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i.succ -
        Algebra.trace ℚ (PureQuarticField (tripleValue a b c))
          (funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i.succ) •
          (1 : PureQuarticField (tripleValue a b c)) := by
  let K := PureQuarticField (tripleValue a b c)
  have hne := normal_ne_zero hF
  have hfin : Module.finrank ℚ K = 4 := finrank_pureQuarticField hne.2.1 hne.2.2
  have hmk : (funakuraTraceZeroBasis hF i : 𝓞 K) =
      NumberField.traceZeroMap K (funakuraIntegralBasis hF i.succ) := by
    dsimp [funakuraTraceZeroBasis]; erw [Module.Basis.coe_mk]
  rw [hmk, NumberField.traceZeroMap_apply, hfin]
  have hcoe_sub :
      ((((4 : ℕ) : ℤ) • funakuraIntegralBasis hF i.succ -
          (Algebra.trace ℤ (𝓞 K) (funakuraIntegralBasis hF i.succ)) • (1 : 𝓞 K) : 𝓞 K) : K) =
        ((4 : ℕ) : ℤ) • ((funakuraIntegralBasis hF i.succ : 𝓞 K) : K) -
          (Algebra.trace ℤ (𝓞 K) (funakuraIntegralBasis hF i.succ)) • (1 : K) := by
    push_cast; rfl
  rw [hcoe_sub, coe_funakuraIntegralBasis_apply]
  have htr : ((Algebra.trace ℤ (𝓞 K) (funakuraIntegralBasis hF i.succ) : ℤ) : ℚ) =
      Algebra.trace ℚ K (funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i.succ) := by
    rw [Algebra.coe_trace_int, coe_funakuraIntegralBasis_apply]
  have hsmul1 : ((4 : ℕ) : ℤ) •
      funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i.succ =
      4 * funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i.succ := by
    rw [zsmul_eq_mul]; norm_num
  have hsmul2 : (Algebra.trace ℤ (𝓞 K) (funakuraIntegralBasis hF i.succ)) • (1 : K) =
      Algebra.trace ℚ K (funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i.succ) •
        (1 : K) := by
    rw [← htr, zsmul_eq_mul, Algebra.smul_def, mul_one, mul_one]
    exact (map_intCast (algebraMap ℚ K) _).symm
  rw [hsmul1, hsmul2]

/-- Exact equality between `NumberField.shape (PureQuarticField (tripleValue a b c))` (cast along
`finrank = 4`) and `torusShape (quarticTypeOf (tripleValue a b c)) b (|a| / c) b` for every triple
`(a, b, c)` in Funakura normal form. -/
theorem shape_pureQuarticField_eq_torusShape {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    let hfin : Module.finrank ℚ (PureQuarticField (tripleValue a b c)) - 1 = 3 := by
      have hne := normal_ne_zero hF
      rw [finrank_pureQuarticField hne.2.1 hne.2.2]
    (congrArg ShapeSpace hfin) ▸ NumberField.shape (PureQuarticField (tripleValue a b c)) =
      torusShape (quarticTypeOf (tripleValue a b c)) b (|(a : ℝ)| / (c : ℝ)) (b : ℝ) := by
  intro hfin
  let K := PureQuarticField (tripleValue a b c)
  have hT : IsTripleNorm a b c := ((isFunakuraNormal_iff a b c).mp hF).1
  rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, hb, hc, ha, _, _⟩
  have hfin4 : Module.finrank ℚ K = 4 := finrank_pureQuarticField hb.ne' hc.ne'
  have hr : 1 < Module.finrank ℚ K := by omega
  have hx₁ : 0 < |(a : ℝ)| / (c : ℝ) :=
    div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr ha)) (Int.cast_pos.mpr hc)
  have hx₂ : 0 < (b : ℝ) := Int.cast_pos.mpr hb
  let bTZ : Module.Basis (Fin (Module.finrank ℚ K - 1)) ℤ (NumberField.traceZeroSubmodule K) :=
    (funakuraTraceZeroBasis hF).reindex (finCongr hfin.symm)
  rw [NumberField.shape_eq_gramShape_of_basis K (hr := hr) bTZ,
    torusShape_of_pos _ b hx₁ hx₂]
  have hs_pos : 0 < (64 * |(a : ℝ)| * (b : ℝ) * (c : ℝ)) := by
    have haR : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
    have hcR : 0 < (c : ℝ) := Int.cast_pos.mpr hc
    positivity
  refine shapeSpace_cast_gramShape_three hfin _ _ hs_pos fun i j ↦ ?_
  have hij := congrArg
    (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M (Fin.cast hfin i) (Fin.cast hfin j))
    (gram_traceZero_funakuraBasisVec_eq_smul_torus
      (quarticTypeOf (tripleValue a b c)) ha hb hc)
  have hbTZ_eq : ∀ k : Fin (Module.finrank ℚ K - 1),
      NumberField.canonicalEuclidean K ((bTZ k : 𝓞 K) : K) =
        minkowskiVec (4 * funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c
            (Fin.cast hfin k).succ -
          Algebra.trace ℚ K (funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c
            (Fin.cast hfin k).succ) • (1 : K)) := fun k ↦ by
    have hre : bTZ k = funakuraTraceZeroBasis hF (Fin.cast hfin k) := by
      simp [bTZ, Module.Basis.reindex_apply]
    rw [hre, coe_funakuraTraceZeroBasis_apply, minkowskiVec_def]; rfl
  rw [hbTZ_eq i, hbTZ_eq j]
  have hrow_gram := congrArg
    (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M (Fin.cast hfin i) (Fin.cast hfin j))
    ((gram_torusRowFrame ((torusGL (quarticTypeOf (tripleValue a b c)) b hx₁ hx₂ : GL (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)).trans
      (torusGL_mul_transpose (quarticTypeOf (tripleValue a b c)) b hx₁ hx₂))
  simp only [Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul] at hij hrow_gram
  rw [hij, hrow_gram, torusDiagParam_eq_torusDiagMatrix ha hc]

/-! ### 3. Canonical `GL_3(ℤ) × GO_3(ℝ)` Reduction of `b`-Dependence -/

/-- Canonical integer parameter `b₀(t)` (`2` for Type V, `1` for Types I–IV). -/
def canonicalB : QuarticType → ℤ
  | .V => 2
  | _  => 1

@[simp] theorem canonicalB_I : canonicalB .I = 1 := by rfl
@[simp] theorem canonicalB_II : canonicalB .II = 1 := by rfl
@[simp] theorem canonicalB_III : canonicalB .III = 1 := by rfl
@[simp] theorem canonicalB_IV : canonicalB .IV = 1 := by rfl
@[simp] theorem canonicalB_V : canonicalB .V = 2 := by rfl

/-- Canonical `b`-independent `3 × 3` change-of-basis matrix `C_{t,3}` for each Funakura type:
`b = 1` for Types I–IV and `b = 2` for Type V. -/
noncomputable def canonicalChangeMatrixThree (t : QuarticType) : Matrix (Fin 3) (Fin 3) ℚ :=
  changeMatrixThree t (canonicalB t)

theorem canonicalChangeMatrixThree_def (t : QuarticType) :
    canonicalChangeMatrixThree t = changeMatrixThree t (canonicalB t) := by
  rfl

/-- For Types II, III, and IV, `changeMatrixThree t b` is independent of `b`. -/
theorem changeMatrixThree_eq_canonical_of_II_III_IV (b : ℤ) :
    changeMatrixThree .II b = canonicalChangeMatrixThree .II ∧
      changeMatrixThree .III b = canonicalChangeMatrixThree .III ∧
      changeMatrixThree .IV b = canonicalChangeMatrixThree .IV := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [canonicalChangeMatrixThree, changeMatrixThree_apply]

/-- Canonical `b`-independent `GL (Fin 3) ℝ` torus representative. -/
noncomputable def canonicalTorusGL (t : QuarticType) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) : GL (Fin 3) ℝ :=
  torusGL t (canonicalB t) hx₁ hx₂

theorem canonicalTorusGL_def (t : QuarticType) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    canonicalTorusGL t hx₁ hx₂ = torusGL t (canonicalB t) hx₁ hx₂ := by
  rfl

/-- Canonical `b`-independent torus shape in `NumberField.ShapeSpace 3`. -/
noncomputable def canonicalTorusShape (t : QuarticType) (x₁ x₂ : ℝ) : ShapeSpace 3 :=
  torusShape t (canonicalB t) x₁ x₂

theorem canonicalTorusShape_def (t : QuarticType) (x₁ x₂ : ℝ) :
    canonicalTorusShape t x₁ x₂ = torusShape t (canonicalB t) x₁ x₂ := by
  rfl

private def diagSignGL (s0 s1 s2 : ℝ) (h0 : s0 * s0 = 1) (h1 : s1 * s1 = 1) (h2 : s2 * s2 = 1) :
    GL (Fin 3) ℝ :=
  ⟨Matrix.diagonal ![s0, s1, s2], Matrix.diagonal ![s0, s1, s2],
   by
     rw [Matrix.diagonal_mul_diagonal]
     ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2],
   by
     rw [Matrix.diagonal_mul_diagonal]
     ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]⟩

private lemma diagSignGL_mul_transpose (s0 s1 s2 : ℝ) (h0 : s0 * s0 = 1) (h1 : s1 * s1 = 1)
    (h2 : s2 * s2 = 1) :
    ((diagSignGL s0 s1 s2 h0 h1 h2 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        ((diagSignGL s0 s1 s2 h0 h1 h2 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
  simp only [diagSignGL, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

private lemma diagSignGL_mem_GO (s0 s1 s2 : ℝ) (h0 : s0 * s0 = 1) (h1 : s1 * s1 = 1)
    (h2 : s2 * s2 = 1) :
    diagSignGL s0 s1 s2 h0 h1 h2 ∈ NumberField.generalOrthogonalGroup 3 := by
  rw [NumberField.mem_generalOrthogonalGroup_iff]
  refine ⟨1, one_pos, ?_⟩
  simp only [diagSignGL, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, one_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

private lemma diagSignGL_comm_torusHalfDiagParam (s0 s1 s2 : ℝ)
    (h0 : s0 * s0 = 1) (h1 : s1 * s1 = 1) (h2 : s2 * s2 = 1) (x₁ x₂ : ℝ) :
    ((diagSignGL s0 s1 s2 h0 h1 h2 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        torusHalfDiagParam x₁ x₂ =
      torusHalfDiagParam x₁ x₂ *
        ((diagSignGL s0 s1 s2 h0 h1 h2 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp only [diagSignGL, torusHalfDiagParam_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [mul_comm]

private def lowerUnipGL (u0 u1 : ℤ) : GL (Fin 3) ℤ :=
  ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![u0, u1, 1]],
   Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-u0, -u1, 1]],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private def typeIReflectGL (k : ℤ) : GL (Fin 3) ℤ :=
  ⟨Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, -(k + 1), 1]],
   Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, -(k + 1), 1]],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private def typeVReflectGL (q : ℤ) : GL (Fin 3) ℤ :=
  ⟨Matrix.of ![![-1, 0, 0], ![0, -1, 0], ![q, -2 * (q + 1), 1]],
   Matrix.of ![![-1, 0, 0], ![0, -1, 0], ![q, -2 * (q + 1), 1]],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Explicit `GL_3(ℤ) × GO_3(ℝ)` reduction of `changeMatrixThree .I b` to
`canonicalChangeMatrixThree .I` for every odd `b`, with orthogonal diagonal `O ∈ GO_3(ℝ)`
commuting with `torusHalfDiagParam`. -/
theorem changeMatrixThree_I_reduction {b : ℤ} (hb : Odd b) :
    ∃ (U : GL (Fin 3) ℤ) (O : GL (Fin 3) ℝ),
      O ∈ NumberField.generalOrthogonalGroup 3 ∧
      (O : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 ∧
      (∀ x₁ x₂ : ℝ,
        (O : Matrix (Fin 3) (Fin 3) ℝ) * torusHalfDiagParam x₁ x₂ =
          torusHalfDiagParam x₁ x₂ * (O : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *
          ((changeMatrixThree .I b).map ((↑) : ℚ → ℝ)) *
          (O : Matrix (Fin 3) (Fin 3) ℝ) =
        (canonicalChangeMatrixThree .I).map ((↑) : ℚ → ℝ) := by
  obtain ⟨r, rfl⟩ := hb
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨lowerUnipGL 0 (-k), 1, Subgroup.one_mem _, by simp, fun _ _ ↦ by simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerUnipGL, canonicalChangeMatrixThree, changeMatrixThree_apply, Matrix.mul_apply,
        Fin.sum_univ_three]; ring
  · refine ⟨typeIReflectGL k,
      diagSignGL 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
      diagSignGL_mem_GO _ _ _ _ _ _,
      diagSignGL_mul_transpose _ _ _ _ _ _,
      diagSignGL_comm_torusHalfDiagParam _ _ _ _ _ _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [typeIReflectGL, diagSignGL, canonicalChangeMatrixThree, changeMatrixThree_apply,
        Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Explicit `GL_3(ℤ) × GO_3(ℝ)` reduction of `changeMatrixThree .V b` to
`canonicalChangeMatrixThree .V` whenever `b % 4 = 2`, with orthogonal diagonal `O ∈ GO_3(ℝ)`
commuting with `torusHalfDiagParam`. -/
theorem changeMatrixThree_V_reduction {b : ℤ} (hb : b % 4 = 2) :
    ∃ (U : GL (Fin 3) ℤ) (O : GL (Fin 3) ℝ),
      O ∈ NumberField.generalOrthogonalGroup 3 ∧
      (O : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 ∧
      (∀ x₁ x₂ : ℝ,
        (O : Matrix (Fin 3) (Fin 3) ℝ) * torusHalfDiagParam x₁ x₂ =
          torusHalfDiagParam x₁ x₂ * (O : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *
          ((changeMatrixThree .V b).map ((↑) : ℚ → ℝ)) *
          (O : Matrix (Fin 3) (Fin 3) ℝ) =
        (canonicalChangeMatrixThree .V).map ((↑) : ℚ → ℝ) := by
  have hb8 : b % 8 = 2 ∨ b % 8 = 6 := by omega
  rcases hb8 with h2 | h6
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, b = 8 * q + 2 := ⟨b / 8, by omega⟩
    refine ⟨lowerUnipGL q (-2 * q), 1, Subgroup.one_mem _, by simp, fun _ _ ↦ by simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerUnipGL, canonicalChangeMatrixThree, changeMatrixThree_apply, Matrix.mul_apply,
        Fin.sum_univ_three] <;> ring
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, b = 8 * q + 6 := ⟨b / 8, by omega⟩
    refine ⟨typeVReflectGL q,
      diagSignGL (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num),
      diagSignGL_mem_GO _ _ _ _ _ _,
      diagSignGL_mul_transpose _ _ _ _ _ _,
      diagSignGL_comm_torusHalfDiagParam _ _ _ _ _ _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [typeVReflectGL, diagSignGL, canonicalChangeMatrixThree, changeMatrixThree_apply,
        Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- For any Funakura-normal triple of Type I, `b` is odd. -/
theorem odd_b_of_isFunakuraNormal_type_I {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .I) : Odd b := by
  have h8 : ¬ (8 : ℤ) ∣ tripleValue a b c := not_eight_dvd_of_isFunakuraNormal hF
  have hm1 : tripleValue a b c % 8 = 1 :=
    ((quarticTypeOf_eq_iff_of_not_eight_dvd h8).1).mp ht
  rw [tripleValue_def] at hm1
  by_contra hnb
  rw [Int.not_odd_iff_even] at hnb
  obtain ⟨k, rfl⟩ := hnb
  have : a * (k + k) ^ 2 * c ^ 3 = 2 * (2 * a * k ^ 2 * c ^ 3) := by ring
  omega

/-- For any Funakura-normal triple of Type V, `b % 4 = 2`. -/
theorem mod_four_eq_two_of_isFunakuraNormal_type_V {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .V) : b % 4 = 2 := by
  have h8 : ¬ (8 : ℤ) ∣ tripleValue a b c := not_eight_dvd_of_isFunakuraNormal hF
  have hm28 : tripleValue a b c % 32 = 28 :=
    ((quarticTypeOf_eq_iff_of_not_eight_dvd h8).2.2.2.2).mp ht
  rw [tripleValue_def] at hm28
  rcases (isFunakuraNormal_iff a b c).mp hF with ⟨hT, _, hc_odd, _⟩
  rcases (isTripleNorm_iff a b c).mp hT with ⟨hsa, hsb, _, _, _, _, _, _, _, _, _⟩
  have hb4 : b % 4 ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact Int.prime_two.not_isUnit (hsb 2 ⟨k, by rw [hk]; ring⟩)
  have ha4 : a % 4 ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact Int.prime_two.not_isUnit (hsa 2 ⟨k, by rw [hk]; ring⟩)
  have hb_even : b % 2 = 0 := by
    by_contra hne
    obtain ⟨s, rfl⟩ := hc_odd
    have hb1 : b = 2 * (b / 2) + 1 := by omega
    have h4m : (a * b ^ 2 * (2 * s + 1) ^ 3) % 4 = 0 := by omega
    have hodd : (b ^ 2 * (2 * s + 1) ^ 3) % 2 = 1 := by rw [hb1]; ring_nf; omega
    have ha_r : a = 4 * (a / 4) + a % 4 := by omega
    have hbc_r : b ^ 2 * (2 * s + 1) ^ 3 =
        4 * ((b ^ 2 * (2 * s + 1) ^ 3) / 4) + (b ^ 2 * (2 * s + 1) ^ 3) % 4 := by omega
    have hmod : (a * (b ^ 2 * (2 * s + 1) ^ 3)) % 4 = 0 := by
      simpa [mul_assoc] using h4m
    have hcases : (b ^ 2 * (2 * s + 1) ^ 3) % 4 = 1 ∨
        (b ^ 2 * (2 * s + 1) ^ 3) % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · rw [ha_r, hbc_r, h1] at hmod; ring_nf at hmod; omega
    · rw [ha_r, hbc_r, h3] at hmod; ring_nf at hmod; omega
  omega

private lemma torusGL_reduction_of_isFunakuraNormal {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    let t := quarticTypeOf (tripleValue a b c)
    ∃ (U : GL (Fin 3) ℤ) (O : GL (Fin 3) ℝ),
      O ∈ NumberField.generalOrthogonalGroup 3 ∧
      (O : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U * torusGL t b hx₁ hx₂ * O =
        canonicalTorusGL t hx₁ hx₂ := by
  intro t
  have hred : ∃ (U : GL (Fin 3) ℤ) (O : GL (Fin 3) ℝ),
      O ∈ NumberField.generalOrthogonalGroup 3 ∧
      (O : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 ∧
      (∀ y₁ y₂ : ℝ, (O : Matrix (Fin 3) (Fin 3) ℝ) * torusHalfDiagParam y₁ y₂ =
        torusHalfDiagParam y₁ y₂ * (O : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *
          ((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) *
          (O : Matrix (Fin 3) (Fin 3) ℝ) =
        (canonicalChangeMatrixThree t).map ((↑) : ℚ → ℝ) := by
    cases ht : t
    · exact changeMatrixThree_I_reduction (odd_b_of_isFunakuraNormal_type_I hF ht)
    · refine ⟨1, 1, Subgroup.one_mem _, by simp, fun _ _ ↦ by simp, ?_⟩
      simp [(changeMatrixThree_eq_canonical_of_II_III_IV b).1]
    · refine ⟨1, 1, Subgroup.one_mem _, by simp, fun _ _ ↦ by simp, ?_⟩
      simp [(changeMatrixThree_eq_canonical_of_II_III_IV b).2.1]
    · refine ⟨1, 1, Subgroup.one_mem _, by simp, fun _ _ ↦ by simp, ?_⟩
      simp [(changeMatrixThree_eq_canonical_of_II_III_IV b).2.2]
    · exact changeMatrixThree_V_reduction (mod_four_eq_two_of_isFunakuraNormal_type_V hF ht)
  obtain ⟨U, O, hO, hOOt, hcomm, hmat⟩ := hred
  refine ⟨U, O, hO, hOOt, Units.ext ?_⟩
  change ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) *
      (((changeMatrixThree t b).map ((↑) : ℚ → ℝ)) * torusHalfDiagParam x₁ x₂) *
      (O : Matrix (Fin 3) (Fin 3) ℝ) =
    ((changeMatrixThree t (canonicalB t)).map ((↑) : ℚ → ℝ)) * torusHalfDiagParam x₁ x₂
  rw [← canonicalChangeMatrixThree_def t, ← hmat]
  simp only [Matrix.mul_assoc, hcomm x₁ x₂]

/-- Direct `GL_3(ℤ) \ GL_3(ℝ) / GO_3(ℝ)` double-coset equality
`ShapeSpace.mk (torusGL t b hx₁ hx₂) = ShapeSpace.mk (canonicalTorusGL t hx₁ hx₂)` for every
Funakura-normal triple. -/
theorem torusGL_shapeSpace_mk_eq_canonical {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ShapeSpace.mk (torusGL (quarticTypeOf (tripleValue a b c)) b hx₁ hx₂) =
      ShapeSpace.mk (canonicalTorusGL (quarticTypeOf (tripleValue a b c)) hx₁ hx₂) := by
  obtain ⟨U, O, hO, _, hGL⟩ := torusGL_reduction_of_isFunakuraNormal hF hx₁ hx₂
  rw [ShapeSpace.eq_iff]
  exact ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U,
    (NumberField.mem_glIntSubgroupReal_iff _).mpr ⟨U, rfl⟩, O, hO, hGL⟩

/-- Explicit `GL (Fin 3) ℤ` congruence equivalence between `torusNormPosDef t b` and the
`b`-independent `torusNormPosDef t (canonicalB t)` for every Funakura-normal triple. -/
theorem torusNormPosDef_orbit_eq_canonical {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ∃ U : GL (Fin 3) ℤ,
      U • torusNormPosDef (quarticTypeOf (tripleValue a b c)) b hx₁ hx₂ =
        torusNormPosDef (quarticTypeOf (tripleValue a b c))
          (canonicalB (quarticTypeOf (tripleValue a b c))) hx₁ hx₂ := by
  set t := quarticTypeOf (tripleValue a b c)
  obtain ⟨U, O, _, hOOt, hGL⟩ := torusGL_reduction_of_isFunakuraNormal hF hx₁ hx₂
  refine ⟨U, ?_⟩
  ext i j
  rw [NormPosDefMatrix.smul_mat, torusNormPosDef_mat, torusNormPosDef_mat,
    det_changeMatrixThree t b, det_changeMatrixThree t (canonicalB t),
    ← torusGL_mul_transpose t b hx₁ hx₂, ← torusGL_mul_transpose t (canonicalB t) hx₁ hx₂]
  have hmat :
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *
        (((torusGL t b hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          ((torusGL t b hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *
        ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      ((torusGL t (canonicalB t) hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        ((torusGL t (canonicalB t) hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    have hGL' := congrArg (fun g : GL (Fin 3) ℝ ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) hGL
    rw [canonicalTorusGL_def] at hGL'
    rw [← hGL']
    simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    have hmid :
        (O : Matrix (Fin 3) (Fin 3) ℝ) * ((O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          (((torusGL t b hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
            ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
              Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) =
        ((torusGL t b hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
      rw [← Matrix.mul_assoc (O : Matrix (Fin 3) (Fin 3) ℝ), hOOt, Matrix.one_mul]
    rw [hmid]
  rw [Matrix.mul_smul, Matrix.smul_mul, hmat]

/-- Elimination of `b`-dependence in `NumberField.ShapeSpace 3`: for every Funakura-normal triple
`(a, b, c)`, `torusShape t b x₁ x₂ = canonicalTorusShape t x₁ x₂`. -/
theorem torusShape_eq_canonicalTorusShape {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (x₁ x₂ : ℝ) :
    torusShape (quarticTypeOf (tripleValue a b c)) b x₁ x₂ =
      canonicalTorusShape (quarticTypeOf (tripleValue a b c)) x₁ x₂ := by
  set t := quarticTypeOf (tripleValue a b c)
  rw [canonicalTorusShape_def]
  by_cases hpos : 0 < x₁ ∧ 0 < x₂
  · rcases hpos with ⟨hx₁, hx₂⟩
    rw [torusShape_of_pos t b hx₁ hx₂, torusShape_of_pos t (canonicalB t) hx₁ hx₂]
    obtain ⟨U, O, hO, _, hGL⟩ := torusGL_reduction_of_isFunakuraNormal hF hx₁ hx₂
    rw [canonicalTorusGL_def] at hGL
    calc
      NumberField.gramShape (by omega) (linearIndependent_torusRowFrame (torusGL t b hx₁ hx₂))
          = NumberField.gramShape (by omega) (linearIndependent_torusRowFrame
              (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U * torusGL t b hx₁ hx₂)) :=
            (gramShape_rowFrame_mul_left U (torusGL t b hx₁ hx₂)).symm
      _ = NumberField.gramShape (by omega) (linearIndependent_torusRowFrame
              (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U * torusGL t b hx₁ hx₂ * O)) :=
            (gramShape_rowFrame_mul_right _ hO).symm
      _ = NumberField.gramShape (by omega)
            (linearIndependent_torusRowFrame (torusGL t (canonicalB t) hx₁ hx₂)) := by rw [hGL]
  · rw [torusShape_of_not_pos t b hpos, torusShape_of_not_pos t (canonicalB t) hpos]

/-- Main torus-orbit theorem: for every Funakura-normal triple `(a, b, c)`, the shape of
`PureQuarticField (tripleValue a b c)` lies on the `b`-independent canonical torus orbit of its
Funakura type `t`, parametrized purely by `(|a| / c, b)`. -/
theorem shape_pureQuarticField_eq_canonicalTorusShape {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    let hfin : Module.finrank ℚ (PureQuarticField (tripleValue a b c)) - 1 = 3 := by
      have hne := normal_ne_zero hF
      rw [finrank_pureQuarticField hne.2.1 hne.2.2]
    (congrArg ShapeSpace hfin) ▸ NumberField.shape (PureQuarticField (tripleValue a b c)) =
      canonicalTorusShape (quarticTypeOf (tripleValue a b c))
        (|(a : ℝ)| / (c : ℝ)) (b : ℝ) := by
  intro hfin
  exact (shape_pureQuarticField_eq_torusShape hF).trans
    (torusShape_eq_canonicalTorusShape hF _ _)

/-! ### 4. Torus Orbit Locus, Shape Parameters, and Step-Weight Integrals on `W(R₁, R₂)` -/

/-- The shape parameter pair `(|a| / c, b) ∈ ℝ × ℝ` attached to `(a, b, c)`. -/
noncomputable def shapeParams (a b c : ℤ) : ℝ × ℝ :=
  (|(a : ℝ)| / (c : ℝ), (b : ℝ))

theorem shapeParams_def (a b c : ℤ) :
    shapeParams a b c = (|(a : ℝ)| / (c : ℝ), (b : ℝ)) := by
  rfl

/-- The paper's shape parameters `λ(m) = (√(c / |a|), 1 / b)` (`Apr_14.tex:413, 1029`). -/
noncomputable def lambdaParams (a b c : ℤ) : ℝ × ℝ :=
  (Real.sqrt ((c : ℝ) / |(a : ℝ)|), 1 / (b : ℝ))

theorem lambdaParams_def (a b c : ℤ) :
    lambdaParams a b c = (Real.sqrt ((c : ℝ) / |(a : ℝ)|), 1 / (b : ℝ)) := by
  rfl

/-- Algebraic relation between `lambdaParams` and `shapeParams`:
`λ₁² = 1 / (|a| / c)` and `λ₂ = 1 / b`. -/
theorem lambdaParams_rel {a b c : ℤ} (ha : a ≠ 0) (hc : 0 < c) :
    (lambdaParams a b c).1 ^ 2 = 1 / (shapeParams a b c).1 ∧
      (lambdaParams a b c).2 = 1 / (shapeParams a b c).2 := by
  have haR : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
  have hcR : 0 < (c : ℝ) := Int.cast_pos.mpr hc
  refine ⟨?_, rfl⟩
  rw [lambdaParams_def, shapeParams_def, Real.sq_sqrt (div_nonneg hcR.le haR.le)]
  field_simp [haR.ne', hcR.ne']

/-- The canonical torus orbit in `NumberField.ShapeSpace 3` for Funakura type `t`, traced by
`canonicalTorusShape t x₁ x₂` over `(x₁, x₂) ∈ [1, ∞)²`. -/
def canonicalTorusOrbit (t : QuarticType) : Set (ShapeSpace 3) :=
  { s | ∃ x₁ x₂ : ℝ, 1 ≤ x₁ ∧ 1 ≤ x₂ ∧ s = canonicalTorusShape t x₁ x₂ }

@[simp]
theorem mem_canonicalTorusOrbit_iff (t : QuarticType) (s : ShapeSpace 3) :
    s ∈ canonicalTorusOrbit t ↔
      ∃ x₁ x₂ : ℝ, 1 ≤ x₁ ∧ 1 ≤ x₂ ∧ s = canonicalTorusShape t x₁ x₂ :=
  Iff.rfl

/-- Every Funakura-normal pure quartic field with `c ≤ |a|` has its shape in
`canonicalTorusOrbit (quarticTypeOf (tripleValue a b c))`. -/
theorem mem_canonicalTorusOrbit_of_isFunakuraNormal {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (hle : c.natAbs ≤ a.natAbs)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    let hfin : Module.finrank ℚ (PureQuarticField (tripleValue a b c)) - 1 = 3 := by
      have hne := normal_ne_zero hF
      rw [finrank_pureQuarticField hne.2.1 hne.2.2]
    ((congrArg ShapeSpace hfin) ▸ NumberField.shape (PureQuarticField (tripleValue a b c))) ∈
      canonicalTorusOrbit (quarticTypeOf (tripleValue a b c)) := by
  intro hfin
  have hT : IsTripleNorm a b c := ((isFunakuraNormal_iff a b c).mp hF).1
  rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, hb, hc, _, _, _⟩
  have hcR : 0 < (c : ℝ) := Int.cast_pos.mpr hc
  have hx₁ : 1 ≤ |(a : ℝ)| / (c : ℝ) := by
    rw [one_le_div hcR, ← abs_of_pos hcR]
    have hnat : ((c.natAbs : ℤ) : ℝ) ≤ ((a.natAbs : ℤ) : ℝ) := by exact_mod_cast hle
    simpa [Int.natCast_natAbs, Int.cast_abs] using hnat
  have hx₂ : 1 ≤ (b : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ b by omega)
  exact ⟨|(a : ℝ)| / (c : ℝ), (b : ℝ), hx₁, hx₂,
    shape_pureQuarticField_eq_canonicalTorusShape hF⟩

/-- Parameter box `W(R₁, R₂) = { (x₁, x₂) | 1 ≤ x₁² ≤ R₁, 1 ≤ x₂ ≤ R₂ }` (`Apr_14.tex:1072`). -/
def wTorusSet (R₁ R₂ : ℝ) : Set (ℝ × ℝ) :=
  { p | 1 ≤ p.1 ^ 2 ∧ p.1 ^ 2 ≤ R₁ ∧ 1 ≤ p.2 ∧ p.2 ≤ R₂ }

@[simp]
theorem mem_wTorusSet_iff (R₁ R₂ : ℝ) (p : ℝ × ℝ) :
    p ∈ wTorusSet R₁ R₂ ↔ 1 ≤ p.1 ^ 2 ∧ p.1 ^ 2 ≤ R₁ ∧ 1 ≤ p.2 ∧ p.2 ≤ R₂ :=
  Iff.rfl

/-- Exact `x₁`-integral `∫_{1}^{√R₁} (1 / x₁) dx₁ = (1 / 2) log R₁` for `1 ≤ R₁`. -/
theorem integral_inv_one_to_sqrt {R₁ : ℝ} (hR₁ : 1 ≤ R₁) :
    ∫ x₁ in (1 : ℝ)..Real.sqrt R₁, (1 / x₁) = (1 / 2) * Real.log R₁ := by
  have hsq : 1 ≤ Real.sqrt R₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR₁
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (Real.sqrt R₁) := by
    rw [Set.uIcc_of_le hsq]; rintro ⟨h1, _⟩; linarith
  have hint : ∫ x₁ in (1 : ℝ)..Real.sqrt R₁, x₁⁻¹ = Real.log (Real.sqrt R₁ / 1) :=
    integral_inv h0
  simp only [one_div]
  rw [hint, div_one, Real.log_sqrt (by linarith : (0 : ℝ) ≤ R₁)]
  ring

/-- Area integral over the box `W(R₁, R₂)` with measure `dx₁ / x₁ · dx₂`:
`∫_{1}^{R₂} ∫_{1}^{√R₁} (1 / x₁) dx₁ dx₂ = (1 / 2) log R₁ · (R₂ - 1)`. -/
theorem integral_wTorus_area {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) :
    ∫ _x₂ in (1 : ℝ)..R₂, ∫ x₁ in (1 : ℝ)..Real.sqrt R₁, (1 / x₁) =
      (1 / 2) * Real.log R₁ * (R₂ - 1) := by
  simp_rw [integral_inv_one_to_sqrt hR₁]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma intervalIntegrable_and_integral_unit_step (w : ℕ → ℝ) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ w ⌊x⌋₊) MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) ∧
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), w ⌊x⌋₊ = w k := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hne : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ ((k + 1 : ℕ) : ℝ) := by
    simp [MeasureTheory.ae_iff]
  have hcongr : ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      x ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) → w ⌊x⌋₊ = w k := by
    filter_upwards [hne] with x hx hmem
    rw [Set.uIoc_of_le hle] at hmem
    have hlt : x < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne hmem.2 hx
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hmem.1.le
    have hfl : ⌊x⌋₊ = k := (Nat.floor_eq_iff hx0).mpr ⟨hmem.1.le, by simpa using hlt⟩
    rw [hfl]
  refine ⟨?_, ?_⟩
  · refine (intervalIntegrable_const (c := w k)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hcongr] with x hx hmem
    exact (hx hmem).symm
  · rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
    push_cast; ring

private lemma intervalIntegrable_and_integral_step_natFloor (w : ℕ → ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      IntervalIntegrable (fun x : ℝ ↦ w ⌊x⌋₊) MeasureTheory.volume (1 : ℝ) (n : ℝ) ∧
        ∫ x in (1 : ℝ)..(n : ℝ), w ⌊x⌋₊ = ∑ k ∈ Finset.Ico 1 n, w k := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨by simp, by simp⟩
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      obtain ⟨hint_m, hval_m⟩ := ih hm1
      obtain ⟨hint_step, hval_step⟩ := intervalIntegrable_and_integral_unit_step w m
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_m, hval_step,
        Finset.sum_Ico_succ_top hm1]

/-- Exact step-function integral formula on `[1, n]` for any arithmetic weight `w : ℕ → ℝ` and
integer `n ≥ 1`: `∫_{1}^{n} w(⌊x₂⌋₊) dx₂ = ∑_{k ∈ [1, n)} w(k)` (clarifying the upper-endpoint
shift relative to `∑_{k=1}^{n}` in `Apr_14.tex:1076`). -/
theorem integral_step_natFloor (w : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x₂ in (1 : ℝ)..(n : ℝ), w ⌊x₂⌋₊ = ∑ k ∈ Finset.Ico 1 n, w k :=
  (intervalIntegrable_and_integral_step_natFloor w n hn).2

/-- Exact iterated torus-box integral with step weight `w(⌊x₂⌋₊) / x₁` over
`[1, √R₁] × [1, n]` for `1 ≤ R₁` and integer `n ≥ 1`:
`∫_{1}^{n} ∫_{1}^{√R₁} (w(⌊x₂⌋₊) / x₁) dx₁ dx₂ = (1 / 2) log R₁ · ∑_{k ∈ [1, n)} w(k)`. -/
theorem integral_wTorus_step_weight (w : ℕ → ℝ) {R₁ : ℝ} (hR₁ : 1 ≤ R₁) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x₂ in (1 : ℝ)..(n : ℝ), ∫ x₁ in (1 : ℝ)..Real.sqrt R₁, (w ⌊x₂⌋₊ / x₁) =
      (1 / 2) * Real.log R₁ * ∑ k ∈ Finset.Ico 1 n, w k := by
  have hinner : ∀ x₂ : ℝ,
      ∫ x₁ in (1 : ℝ)..Real.sqrt R₁, (w ⌊x₂⌋₊ / x₁) =
        w ⌊x₂⌋₊ * ((1 / 2) * Real.log R₁) := fun x₂ ↦ by
    have hdiv : (fun x₁ : ℝ ↦ w ⌊x₂⌋₊ / x₁) = fun x₁ : ℝ ↦ w ⌊x₂⌋₊ * (1 / x₁) := by
      ext x₁; ring
    rw [hdiv, intervalIntegral.integral_const_mul, integral_inv_one_to_sqrt hR₁]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_step_natFloor w hn]
  ring

end Papers.arxiv_2506_23766
