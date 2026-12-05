module

/- Source paper attribution (adapted work):
Markus Dannemüller and Tim Netzer, "Lifts of Operator Systems",
arXiv:2508.15348 (v1), https://arxiv.org/abs/2508.15348v1,
DOI: 10.4171/jncg/682.
Copyright © 2025 Markus Dannemüller and Tim Netzer.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranty (see Section 5 of CC BY 4.0).
This Lean 4 formalization is an AI-generated adaptation of the source paper
and does not imply endorsement by the authors. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic

/-!
# Choi–Hillar–Nie Non-SOS Positive Matrix Polynomial

Formalizes the $3 \times 3$ homogeneous degree-$2$ real symmetric matrix polynomial in three
variables $(x, y, z)$ from Section 4 of Markus Dannemüller and Tim Netzer, *Lifts of Operator
Systems* (`arXiv:2508.15348v1`), following Hillar–Nie and Choi:
$$H(x, y, z) = \begin{pmatrix}
  2z^2 + x^2 & -xy & -xz \\
  -xy & 2x^2 + y^2 & -yz \\
  -xz & -yz & z^2 + 2y^2
\end{pmatrix}.$$

## Main declarations

Inside `namespace Papers.arxiv_2508_15348.OperatorSystem`:

- **Matrix polynomial & basic properties**: `choiMatrixPoly`, `choiMatrixPolyComplex`,
  `choiMatrixEval`, `choiMatrixEvalReal`, `isHermitian_choiMatrixEval`,
  `isHomogeneous_choiMatrixPoly`, `choiMatrixEval_smul`.
- **Global positive semidefiniteness**: `choiQuadForm_nonneg`, `posSemidef_choiMatrixEval`,
  `posSemidef_choiMatrixEvalReal`.
- **Scalar Choi biquadratic form**: `choiBiquadraticPoly`, `eval_choiBiquadraticPoly`,
  `eval_choiBiquadraticPoly_nonneg`, `not_isSumOfHermitianSquares_choiBiquadraticPoly`.
- **Matrix sums of Hermitian squares**: `polyConjTranspose`, `IsSumOfHermitianSquares`,
  `isSumOfHermitianSquares_iff_algebraic`, `not_isSumOfHermitianSquares_choiMatrixPoly`.
- **Degree-$\le 2$ Veronese translation closure**: `veroneseDegTwoBasis`, `choiTranslateCoeffs`,
  `choiMatrixEval_sub_in_veroneseSpan`.

## Source correspondence

Corresponds to `main.tex`:
- Section 4 Example (`lines 252–262`): `choiMatrixPoly`, `choiMatrixPolyComplex`,
  `choiMatrixEval`, `isHermitian_choiMatrixEval`, `isHomogeneous_choiMatrixPoly`,
  `posSemidef_choiMatrixEval`, `choiBiquadraticPoly`, `eval_choiBiquadraticPoly_nonneg`,
  `not_isSumOfHermitianSquares_choiBiquadraticPoly`, `IsSumOfHermitianSquares`,
  `isSumOfHermitianSquares_iff_algebraic`, `not_isSumOfHermitianSquares_choiMatrixPoly`.
- Translation-closure witness for `\label{cor:obstruction}` (`lines 266–270`):
  `veroneseDegTwoBasis`, `choiMatrixEval_sub_in_veroneseSpan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_15348.OperatorSystem

open MvPolynomial
open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Matrix polynomial definitions and basic properties -/

section Definitions

/-- The $3 \times 3$ real symmetric homogeneous degree-$2$ Choi–Hillar–Nie matrix polynomial
in three variables $(x, y, z) = (X_0, X_1, X_2)$:
$$H(x, y, z) = \begin{pmatrix}
  2z^2 + x^2 & -xy & -xz \\
  -xy & 2x^2 + y^2 & -yz \\
  -xz & -yz & z^2 + 2y^2
\end{pmatrix}.$$ -/
noncomputable def choiMatrixPoly : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => C 2 * X 2 ^ 2 + X 0 ^ 2 | 0, 1 => -(X 0 * X 1) | 0, 2 => -(X 0 * X 2)
    | 1, 0 => -(X 0 * X 1) | 1, 1 => C 2 * X 0 ^ 2 + X 1 ^ 2 | 1, 2 => -(X 1 * X 2)
    | 2, 0 => -(X 0 * X 2) | 2, 1 => -(X 1 * X 2) | 2, 2 => X 2 ^ 2 + C 2 * X 1 ^ 2

/-- Definitional formula for `OperatorSystem.choiMatrixPoly`. -/
theorem choiMatrixPoly_def :
    choiMatrixPoly = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => C 2 * X 2 ^ 2 + X 0 ^ 2 | 0, 1 => -(X 0 * X 1) | 0, 2 => -(X 0 * X 2)
      | 1, 0 => -(X 0 * X 1) | 1, 1 => C 2 * X 0 ^ 2 + X 1 ^ 2 | 1, 2 => -(X 1 * X 2)
      | 2, 0 => -(X 0 * X 2) | 2, 1 => -(X 1 * X 2) | 2, 2 => X 2 ^ 2 + C 2 * X 1 ^ 2 := rfl

@[simp, grind =] lemma choiMatrixPoly_00 :
    choiMatrixPoly 0 0 = C 2 * X 2 ^ 2 + X 0 ^ 2 := rfl
@[simp, grind =] lemma choiMatrixPoly_01 : choiMatrixPoly 0 1 = -(X 0 * X 1) := rfl
@[simp, grind =] lemma choiMatrixPoly_02 : choiMatrixPoly 0 2 = -(X 0 * X 2) := rfl
@[simp, grind =] lemma choiMatrixPoly_10 : choiMatrixPoly 1 0 = -(X 0 * X 1) := rfl
@[simp, grind =] lemma choiMatrixPoly_11 :
    choiMatrixPoly 1 1 = C 2 * X 0 ^ 2 + X 1 ^ 2 := rfl
@[simp, grind =] lemma choiMatrixPoly_12 : choiMatrixPoly 1 2 = -(X 1 * X 2) := rfl
@[simp, grind =] lemma choiMatrixPoly_20 : choiMatrixPoly 2 0 = -(X 0 * X 2) := rfl
@[simp, grind =] lemma choiMatrixPoly_21 : choiMatrixPoly 2 1 = -(X 1 * X 2) := rfl
@[simp, grind =] lemma choiMatrixPoly_22 :
    choiMatrixPoly 2 2 = X 2 ^ 2 + C 2 * X 1 ^ 2 := rfl

/-- `OperatorSystem.choiMatrixPoly` is a symmetric polynomial matrix. -/
theorem choiMatrixPoly_isSymm : choiMatrixPoly.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The complexification of `OperatorSystem.choiMatrixPoly`, viewing its entries in
`MvPolynomial (Fin 3) ℂ` via `Complex.ofRealHom`. -/
noncomputable def choiMatrixPolyComplex : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ) :=
  choiMatrixPoly.map (MvPolynomial.map Complex.ofRealHom)

/-- Definitional formula for `OperatorSystem.choiMatrixPolyComplex`. -/
theorem choiMatrixPolyComplex_def :
    choiMatrixPolyComplex = choiMatrixPoly.map (MvPolynomial.map Complex.ofRealHom) := rfl

@[simp, grind =] lemma choiMatrixPolyComplex_apply (i j : Fin 3) :
    choiMatrixPolyComplex i j = MvPolynomial.map Complex.ofRealHom (choiMatrixPoly i j) := rfl

/-- Pointwise evaluation of `OperatorSystem.choiMatrixPoly` at `p : Fin 3 → ℝ`, valued in
`Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def choiMatrixEval (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  choiMatrixPolyComplex.map (MvPolynomial.eval fun i ↦ (p i : ℂ))

/-- Definitional formula for `OperatorSystem.choiMatrixEval`. -/
theorem choiMatrixEval_def (p : Fin 3 → ℝ) :
    choiMatrixEval p = choiMatrixPolyComplex.map (MvPolynomial.eval fun i ↦ (p i : ℂ)) := rfl

private lemma eval_map_ofReal {σ : Type*} (p : σ → ℝ) (q : MvPolynomial σ ℝ) :
    MvPolynomial.eval (fun i ↦ (p i : ℂ)) (MvPolynomial.map Complex.ofRealHom q) =
      (MvPolynomial.eval p q : ℂ) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval]
  have h := MvPolynomial.hom_eval₂ q (RingHom.id ℝ) Complex.ofRealHom p
  simpa only [RingHom.comp_id, Complex.ofRealHom_eq_coe, MvPolynomial.coe_eval₂Hom] using h.symm

@[simp, grind =] lemma choiMatrixEval_apply (p : Fin 3 → ℝ) (i j : Fin 3) :
    choiMatrixEval p i j = (MvPolynomial.eval p (choiMatrixPoly i j) : ℂ) := by
  simp only [choiMatrixEval, choiMatrixPolyComplex, Matrix.map_apply]
  exact eval_map_ofReal p (choiMatrixPoly i j)

/-- Pointwise real evaluation of `OperatorSystem.choiMatrixPoly` at `p : Fin 3 → ℝ`. -/
noncomputable def choiMatrixEvalReal (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  choiMatrixPoly.map (MvPolynomial.eval p)

/-- Definitional formula for `OperatorSystem.choiMatrixEvalReal`. -/
theorem choiMatrixEvalReal_def (p : Fin 3 → ℝ) :
    choiMatrixEvalReal p = choiMatrixPoly.map (MvPolynomial.eval p) := rfl

@[simp, grind =] lemma choiMatrixEvalReal_apply (p : Fin 3 → ℝ) (i j : Fin 3) :
    choiMatrixEvalReal p i j = MvPolynomial.eval p (choiMatrixPoly i j) := rfl

/-- `OperatorSystem.choiMatrixEval p` is Hermitian for every `p : Fin 3 → ℝ`. -/
theorem isHermitian_choiMatrixEval (p : Fin 3 → ℝ) : (choiMatrixEval p).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, choiMatrixEval_apply, Complex.star_def,
    Complex.conj_ofReal]
  have hsym := congrFun (congrFun choiMatrixPoly_isSymm i) j
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]

/-- Every entry of `OperatorSystem.choiMatrixPoly` is homogeneous of degree `2`. -/
theorem isHomogeneous_choiMatrixPoly : ∀ i j : Fin 3, (choiMatrixPoly i j).IsHomogeneous 2 := by
  intro i j; fin_cases i <;> fin_cases j
  · exact ((isHomogeneous_X_pow (R := ℝ) 2 2).C_mul 2).add (isHomogeneous_X_pow (R := ℝ) 0 2)
  · exact ((isHomogeneous_X (R := ℝ) 0).mul (isHomogeneous_X (R := ℝ) 1)).neg
  · exact ((isHomogeneous_X (R := ℝ) 0).mul (isHomogeneous_X (R := ℝ) 2)).neg
  · exact ((isHomogeneous_X (R := ℝ) 0).mul (isHomogeneous_X (R := ℝ) 1)).neg
  · exact ((isHomogeneous_X_pow (R := ℝ) 0 2).C_mul 2).add (isHomogeneous_X_pow (R := ℝ) 1 2)
  · exact ((isHomogeneous_X (R := ℝ) 1).mul (isHomogeneous_X (R := ℝ) 2)).neg
  · exact ((isHomogeneous_X (R := ℝ) 0).mul (isHomogeneous_X (R := ℝ) 2)).neg
  · exact ((isHomogeneous_X (R := ℝ) 1).mul (isHomogeneous_X (R := ℝ) 2)).neg
  · exact (isHomogeneous_X_pow (R := ℝ) 2 2).add ((isHomogeneous_X_pow (R := ℝ) 1 2).C_mul 2)

/-- Every entry of `OperatorSystem.choiMatrixPolyComplex` is homogeneous of degree `2`. -/
theorem isHomogeneous_choiMatrixPolyComplex :
    ∀ i j : Fin 3, (choiMatrixPolyComplex i j).IsHomogeneous 2 :=
  fun i j ↦ (isHomogeneous_choiMatrixPoly i j).map Complex.ofRealHom

/-- Scaling property of `OperatorSystem.choiMatrixEval`:
$H(t p) = t^2 H(p)$ for every $t \in \mathbb{R}$ and $p \in \mathbb{R}^3$. -/
theorem choiMatrixEval_smul (t : ℝ) (p : Fin 3 → ℝ) :
    choiMatrixEval (t • p) = ((t ^ 2 : ℝ) : ℂ) • choiMatrixEval p := by
  ext i j
  simp only [choiMatrixEval_apply, Matrix.smul_apply, smul_eq_mul]
  norm_cast
  fin_cases i <;> fin_cases j <;>
    simp [choiMatrixPoly, Pi.smul_apply, smul_eq_mul] <;> ring

end Definitions

/-! ### Global positive semidefiniteness -/

section PosSemidef

/-- The real quadratic form associated with `OperatorSystem.choiMatrixEvalReal p` is globally
nonnegative on `ℝ^3 × ℝ^3`:
$$a^2(2z^2 + x^2) + b^2(2x^2 + y^2) + c^2(z^2 + 2y^2) - 2abxy - 2acxz - 2bcyz \ge 0.$$ -/
theorem choiQuadForm_nonneg (a b c x y z : ℝ) :
    0 ≤ (2 * z ^ 2 + x ^ 2) * a ^ 2 + (2 * x ^ 2 + y ^ 2) * b ^ 2 +
        (z ^ 2 + 2 * y ^ 2) * c ^ 2 - 2 * a * b * x * y - 2 * a * c * x * z -
        2 * b * c * y * z := by
  set F := (2 * z ^ 2 + x ^ 2) * a ^ 2 + (2 * x ^ 2 + y ^ 2) * b ^ 2 +
      (z ^ 2 + 2 * y ^ 2) * c ^ 2 - 2 * a * b * x * y - 2 * a * c * x * z -
      2 * b * c * y * z
  set A := 2 * z ^ 2 + x ^ 2
  have hA_nonneg : 0 ≤ A := by positivity
  by_cases hA : A = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    have hF : F = y ^ 2 * b ^ 2 + 2 * y ^ 2 * c ^ 2 := by dsimp only [F]; rw [hx, hz]; ring
    rw [hF]; positivity
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
    set B := 4 * x ^ 2 * z ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * x ^ 4
    set C_term := 2 * y * z ^ 3 + 2 * x ^ 2 * y * z
    set D := 2 * z ^ 4 + 4 * y ^ 2 * z ^ 2 + 2 * x ^ 2 * y ^ 2
    have hstep1 : A * F = (A * a - x * y * b - x * z * c) ^ 2 +
        (B * b ^ 2 - 2 * C_term * b * c + D * c ^ 2) := by dsimp only [F, A, B, C_term, D]; ring
    by_cases hB : B = 0
    · have hx : x = 0 := eq_zero_of_pow_eq_zero (n := 4)
        (by nlinarith [sq_nonneg (x * z), sq_nonneg (y * z), sq_nonneg (x ^ 2)])
      have hyz : y * z = 0 := eq_zero_of_pow_eq_zero (n := 2)
        (by nlinarith [sq_nonneg (x * z), sq_nonneg (x ^ 2)])
      have hC : C_term = 0 := by
        dsimp only [C_term]
        have h1 : 2 * y * z ^ 3 = 2 * (y * z) * z ^ 2 := by ring
        rw [h1, hx, hyz]; ring
      exact nonneg_of_mul_nonneg_right (by
        rw [hstep1, hB, hC]; have hD : 0 ≤ D := by positivity
        nlinarith [sq_nonneg (A * a - x * y * b - x * z * c), sq_nonneg c]) hA_pos
    · have hB_pos : 0 < B := lt_of_le_of_ne (by positivity) (Ne.symm hB)
      have hstep2 : B * (B * b ^ 2 - 2 * C_term * b * c + D * c ^ 2) =
          (B * b - C_term * c) ^ 2 +
          4 * A * (x ^ 2 * z ^ 4 + x ^ 2 * y ^ 2 * z ^ 2 + y ^ 4 * z ^ 2 + x ^ 4 * y ^ 2) *
            c ^ 2 := by dsimp only [A, B, C_term, D]; ring
      have hdet : 0 ≤ 4 * A * (x ^ 2 * z ^ 4 + x ^ 2 * y ^ 2 * z ^ 2 + y ^ 4 * z ^ 2 +
          x ^ 4 * y ^ 2) * c ^ 2 := by positivity
      have hQ : 0 ≤ B * b ^ 2 - 2 * C_term * b * c + D * c ^ 2 :=
        nonneg_of_mul_nonneg_right (by rw [hstep2]; nlinarith [sq_nonneg (B * b - C_term * c)])
          hB_pos
      exact nonneg_of_mul_nonneg_right
        (by rw [hstep1]; nlinarith [sq_nonneg (A * a - x * y * b - x * z * c)]) hA_pos

private lemma dotProduct_choiMatrixEvalReal_mulVec (p v : Fin 3 → ℝ) :
    v ⬝ᵥ (choiMatrixEvalReal p *ᵥ v) =
      (2 * p 2 ^ 2 + p 0 ^ 2) * v 0 ^ 2 + (2 * p 0 ^ 2 + p 1 ^ 2) * v 1 ^ 2 +
      (p 2 ^ 2 + 2 * p 1 ^ 2) * v 2 ^ 2 - 2 * v 0 * v 1 * p 0 * p 1 -
      2 * v 0 * v 2 * p 0 * p 2 - 2 * v 1 * v 2 * p 1 * p 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, choiMatrixEvalReal_apply,
    choiMatrixPoly_00, choiMatrixPoly_01, choiMatrixPoly_02, choiMatrixPoly_10,
    choiMatrixPoly_11, choiMatrixPoly_12, choiMatrixPoly_20, choiMatrixPoly_21,
    choiMatrixPoly_22, map_add, map_mul, map_neg, map_pow, eval_C, eval_X]
  ring

private lemma realSymm_complex_quadForm (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm)
    (w : Fin 3 → ℂ) :
    star w ⬝ᵥ (M.map Complex.ofRealHom *ᵥ w) =
      (((fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ fun i ↦ (w i).re) +
        (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ fun i ↦ (w i).im) : ℝ) : ℂ) := by
  have hsym : ∀ i j, M i j = M j i := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM j) i
  apply Complex.ext <;>
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofRealHom_eq_coe, Complex.ofReal_re,
      Complex.ofReal_im]
  · ring
  · rw [hsym 1 0, hsym 2 0, hsym 2 1]; ring

/-- The Choi–Hillar–Nie matrix polynomial is globally positive semidefinite over `ℂ`:
`(choiMatrixEval p).PosSemidef` for every `p : Fin 3 → ℝ`. -/
theorem posSemidef_choiMatrixEval (p : Fin 3 → ℝ) : (choiMatrixEval p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_choiMatrixEval p) fun w ↦ ?_
  have hmap : choiMatrixEval p = (choiMatrixEvalReal p).map Complex.ofRealHom := by
    ext i j; simp [choiMatrixEval_apply, choiMatrixEvalReal_apply]
  have hsym : (choiMatrixEvalReal p).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, choiMatrixEvalReal_apply]
    have h := congrFun (congrFun choiMatrixPoly_isSymm i) j
    simp only [Matrix.transpose_apply] at h; rw [h]
  rw [hmap, realSymm_complex_quadForm _ hsym w, Complex.nonneg_iff]
  refine ⟨?_, by simp⟩
  simp only [Complex.ofReal_re, dotProduct_choiMatrixEvalReal_mulVec]
  exact add_nonneg (choiQuadForm_nonneg _ _ _ _ _ _) (choiQuadForm_nonneg _ _ _ _ _ _)

/-- The real evaluation `OperatorSystem.choiMatrixEvalReal p` is globally positive semidefinite
over `ℝ` for every `p : Fin 3 → ℝ`. -/
theorem posSemidef_choiMatrixEvalReal (p : Fin 3 → ℝ) : (choiMatrixEvalReal p).PosSemidef := by
  have hsym : (choiMatrixEvalReal p).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j; simp only [Matrix.transpose_apply, choiMatrixEvalReal_apply]
    have h := congrFun (congrFun choiMatrixPoly_isSymm i) j
    simp only [Matrix.transpose_apply] at h; rw [h]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
  simpa only [star_trivial, dotProduct_choiMatrixEvalReal_mulVec] using
    choiQuadForm_nonneg (v 0) (v 1) (v 2) (p 0) (p 1) (p 2)

end PosSemidef

/-! ### Scalar Choi biquadratic form and non-SOS proof -/

section Biquadratic

/-- The scalar Choi biquadratic polynomial $v^\top H(x, y, z) v$ in six variables
`Fin 3 ⊕ Fin 3`, where `Sum.inl i` represents $v_i \in \{a, b, c\}$ and `Sum.inr j` represents
$x_j \in \{x, y, z\}$. -/
noncomputable def choiBiquadraticPoly : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    X (Sum.inl i) * X (Sum.inl j) * MvPolynomial.rename Sum.inr (choiMatrixPoly i j)

/-- Definitional formula for `OperatorSystem.choiBiquadraticPoly`. -/
theorem choiBiquadraticPoly_def :
    choiBiquadraticPoly = ∑ i : Fin 3, ∑ j : Fin 3,
      X (Sum.inl i) * X (Sum.inl j) * MvPolynomial.rename Sum.inr (choiMatrixPoly i j) := rfl

/-- Pointwise evaluation of `OperatorSystem.choiBiquadraticPoly` at `(v, p)` equals
$v^\top H(p) v$. -/
theorem eval_choiBiquadraticPoly (v p : Fin 3 → ℝ) :
    MvPolynomial.eval (Sum.elim v p) choiBiquadraticPoly =
      v ⬝ᵥ (choiMatrixEvalReal p *ᵥ v) := by
  simp only [choiBiquadraticPoly, map_sum, map_mul, eval_X, Sum.elim_inl,
    MvPolynomial.eval_rename]
  have hcomp : Sum.elim v p ∘ Sum.inr = p := by ext j; rfl
  rw [hcomp]
  simp only [dotProduct, Matrix.mulVec, choiMatrixEvalReal_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit expanded evaluation of `OperatorSystem.choiBiquadraticPoly`. -/
theorem eval_choiBiquadraticPoly_eq (v p : Fin 3 → ℝ) :
    MvPolynomial.eval (Sum.elim v p) choiBiquadraticPoly =
      (2 * p 2 ^ 2 + p 0 ^ 2) * v 0 ^ 2 + (2 * p 0 ^ 2 + p 1 ^ 2) * v 1 ^ 2 +
      (p 2 ^ 2 + 2 * p 1 ^ 2) * v 2 ^ 2 - 2 * v 0 * v 1 * p 0 * p 1 -
      2 * v 0 * v 2 * p 0 * p 2 - 2 * v 1 * v 2 * p 1 * p 2 := by
  rw [eval_choiBiquadraticPoly, dotProduct_choiMatrixEvalReal_mulVec]

/-- `OperatorSystem.choiBiquadraticPoly` is globally nonnegative on `ℝ^3 × ℝ^3`. -/
theorem eval_choiBiquadraticPoly_nonneg (v p : Fin 3 → ℝ) :
    0 ≤ MvPolynomial.eval (Sum.elim v p) choiBiquadraticPoly := by
  rw [eval_choiBiquadraticPoly_eq]
  exact choiQuadForm_nonneg (v 0) (v 1) (v 2) (p 0) (p 1) (p 2)

private lemma eval_polyConj_ofReal {σ : Type*} (x : σ → ℝ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) p) =
      star (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, Complex.star_def]
  have h := MvPolynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) (fun i ↦ (x i : ℂ))
  simpa only [RingHom.comp_id, Complex.conj_ofReal, MvPolynomial.coe_eval₂Hom] using h.symm

private lemma mvPolynomial_eq_of_eval_ofReal {σ : Type*} {p q : MvPolynomial σ ℂ}
    (h : ∀ x : σ → ℝ, MvPolynomial.eval (fun i ↦ (x i : ℂ)) p =
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) q) : p = q := by
  have hinf : (Set.range (Complex.ofReal : ℝ → ℂ)).Infinite :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  refine MvPolynomial.funext_set (fun _ ↦ Set.range Complex.ofReal) (fun _ ↦ hinf) fun z hz ↦ ?_
  choose x hx using fun i ↦ hz i (Set.mem_univ i)
  rw [← funext hx]; exact h x

private lemma star_mul_re_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma complex_eq_zero_of_sum_star_mul_re_eq_zero {k : ℕ} {z : Fin k → ℂ}
    (h : ∑ r : Fin k, (star (z r) * z r).re = 0) (r : Fin k) : z r = 0 := by
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ star_mul_re_nonneg (z r')).mp
    h r (Finset.mem_univ r)
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add] at hr
  exact Complex.ext (by simp; nlinarith [sq_nonneg (z r).re, sq_nonneg (z r).im])
    (by simp; nlinarith [sq_nonneg (z r).re, sq_nonneg (z r).im])

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (g : ι → Polynomial R) (n : ℕ) : (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n :=
  map_sum (Polynomial.lcoeff R n) g s

private lemma poly_finset_sum_eval {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → Polynomial R) (a : R) : (∑ i ∈ s, g i).eval a = ∑ i ∈ s, (g i).eval a :=
  map_sum (Polynomial.evalRingHom a) g s

private lemma eval_mvPoly_line_scale {σ : Type*} (q : MvPolynomial σ ℂ)
    (g : σ → Polynomial ℂ) (s : ℝ) :
    (MvPolynomial.aeval g q).eval (s : ℂ) =
      MvPolynomial.eval (fun i ↦ (g i).eval (s : ℂ)) q := by
  change Polynomial.evalRingHom (s : ℂ) (MvPolynomial.aeval g q) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.evalRingHom (s : ℂ)).comp (algebraMap ℂ (Polynomial ℂ)) =
      RingHom.id ℂ := by ext x; simp
  rw [hcomp]; rfl

/-- If univariate complex polynomials `P r` satisfy
`∑ r, |P_r(t)|² = c₀ + c₁ * t + c₂ * t²` for all `t ∈ ℝ`, then each `P r` has degree at most `1`,
so `P_r(t) = P_r(0) + t * (P_r(1) - P_r(0))`. -/
private lemma eval_complex_poly_deg_le_one_of_quad_bound {k : ℕ}
    (P : Fin k → Polynomial ℂ) (c₀ c₁ c₂ : ℝ)
    (hquad : ∀ t : ℝ, (∑ r : Fin k, (star ((P r).eval (t : ℂ)) * (P r).eval (t : ℂ)).re) =
      c₀ + c₁ * t + c₂ * t ^ 2) :
    ∀ (r : Fin k) (t : ℝ),
      (P r).eval (t : ℂ) = (P r).eval 0 + (t : ℂ) * ((P r).eval 1 - (P r).eval 0) := by
  let Q : Polynomial ℂ := ∑ r : Fin k, (P r).map (starRingEnd ℂ) * P r
  let R : Polynomial ℂ := Polynomial.C (c₀ : ℂ) + Polynomial.C (c₁ : ℂ) * Polynomial.X +
    Polynomial.C (c₂ : ℂ) * Polynomial.X ^ 2
  have hQ_eq : Q = R := by
    apply sub_eq_zero.mp; apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨t, rfl⟩
    change (Q - R).eval (t : ℂ) = 0
    simp only [Q, R, Polynomial.eval_sub, poly_finset_sum_eval, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    have hconj : ∀ r : Fin k, ((P r).map (starRingEnd ℂ)).eval (t : ℂ) =
        star ((P r).eval (t : ℂ)) := fun r ↦ by
      rw [Complex.star_def, ← Polynomial.eval₂_eq_eval_map]
      have h := Polynomial.hom_eval₂ (P r) (RingHom.id ℂ) (starRingEnd ℂ) (t : ℂ)
      simpa only [RingHom.comp_id, Complex.conj_ofReal, Polynomial.eval₂_id] using h.symm
    simp_rw [hconj]
    apply Complex.ext
    · rw [Complex.re_sum, hquad t]
      simp only [Complex.add_re, Complex.mul_re, pow_two, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [Complex.im_sum]
      simp only [Complex.add_im, Complex.mul_im, pow_two, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero]
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hdeg_le : ∀ r : Fin k, (P r).natDegree ≤ 1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨r₀, hr₀⟩ := hnot
    obtain ⟨rMax, _, hrMax⟩ := (Finset.univ : Finset (Fin k)).exists_max_image
      (fun r ↦ (P r).natDegree) ⟨r₀, Finset.mem_univ r₀⟩
    set d := (P rMax).natDegree
    have hd_gt : 1 < d := lt_of_lt_of_le hr₀ (hrMax r₀ (Finset.mem_univ r₀))
    have hQ2d : Q.coeff (d + d) = 0 := by
      rw [hQ_eq]; simp only [R, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      simp [show d ≠ 0 by omega, show 1 ≠ d + d by omega, show d + d ≠ 2 by omega]
    have hcoeff_sum : Q.coeff (d + d) =
        ∑ r : Fin k, star ((P r).coeff d) * (P r).coeff d := by
      simp only [Q, poly_finset_sum_coeff, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single (d, d)]
      · simp [Polynomial.coeff_map]
      · rintro ⟨a, b⟩ hab hne
        have hab_eq : a + b = d + d := Finset.mem_antidiagonal.mp hab
        have hle_r : (P r).natDegree ≤ d := hrMax r (Finset.mem_univ r)
        have hcase : d < a ∨ d < b := by
          by_contra hle; push Not at hle; exact hne (Prod.ext (by omega) (by omega))
        rcases hcase with ha | hb
        · rw [Polynomial.coeff_map,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle_r ha), map_zero, zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle_r hb), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : d + d = d + d)) hmem
    rw [hcoeff_sum] at hQ2d
    have hlead0 : (P rMax).coeff d = 0 :=
      complex_eq_zero_of_sum_star_mul_re_eq_zero
        (by simpa [Complex.re_sum] using congrArg Complex.re hQ2d) rMax
    exact (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [d, h0] at hd_gt)) hlead0
  intro r t
  have hP_aff :
      P r = Polynomial.C ((P r).coeff 0) + Polynomial.C ((P r).coeff 1) * Polynomial.X := by
    ext n; rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg_le r; omega)]; simp
  rw [hP_aff]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, add_zero, mul_one]; ring

/-- Any map `g : (Fin 3 → ℝ) → ℂ` with `g 0 = 0` that is affine on every real line is additive. -/
private lemma add_of_line_affine (g : (Fin 3 → ℝ) → ℂ) (hg0 : g 0 = 0)
    (haff : ∀ (u w : Fin 3 → ℝ) (t : ℝ), g (u + t • w) = g u + (t : ℂ) * (g (u + w) - g u))
    (u w : Fin 3 → ℝ) : g (u + w) = g u + g w := by
  have h1 := haff 0 u 2
  have h2 := haff 0 w 2
  have h3 := haff ((2 : ℝ) • u) (w - u) 2
  simp only [zero_add, hg0, sub_zero] at h1 h2
  have h2eq : (2 : ℝ) • u + (2 : ℝ) • (w - u) = (2 : ℝ) • w := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1eq : (2 : ℝ) • u + (w - u) = u + w := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h2eq, h1eq, h1, h2] at h3
  have hmul : (2 : ℂ) * g (u + w) = (2 : ℂ) * (g u + g w) := by
    push_cast at h3; linear_combination -h3
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hmul

/-- A family of bilinear functions `ev r : ℝ³ → ℝ³ → ℂ` cannot represent `choiBiquadraticPoly` as
`∑ r, |ev r v x|²`: the vanishing off-diagonal terms force the `3 × 3` Gram matrix on the
diagonal basis pairs to have `(1, 1, 1)` quadratic value `-3 < 0`. -/
private lemma choi_bilinear_non_sos {k : ℕ} (ev : Fin k → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ)
    (hre_hp : ∀ v x : Fin 3 → ℝ,
      MvPolynomial.eval (Sum.elim v x) choiBiquadraticPoly =
        ∑ r : Fin k, (star (ev r v x) * ev r v x).re)
    (hadd_v : ∀ v₀ v₁ x r, ev r (v₀ + v₁) x = ev r v₀ x + ev r v₁ x)
    (hadd_x : ∀ v x₀ x₁ r, ev r v (x₀ + x₁) = ev r v x₀ + ev r v x₁)
    (hsmul_v : ∀ r (s : ℝ) v x, ev r (s • v) x = (s : ℂ) * ev r v x)
    (hsmul_x : ∀ r (t : ℝ) v x, ev r v (t • x) = (t : ℂ) * ev r v x) : False := by
  let c : Fin k → Fin 3 → Fin 3 → ℂ := fun r i j ↦ ev r (Pi.single i 1) (Pi.single j 1)
  have hzero : ∀ (i j : Fin 3),
      MvPolynomial.eval (Sum.elim (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)))
        choiBiquadraticPoly = 0 → ∀ r : Fin k, c r i j = 0 := fun i j h0 ↦
    complex_eq_zero_of_sum_star_mul_re_eq_zero (by rw [← hre_hp, h0])
  have hc01 : ∀ r, c r 0 1 = 0 := hzero 0 1 (by rw [eval_choiBiquadraticPoly_eq]; simp)
  have hc12 : ∀ r, c r 1 2 = 0 := hzero 1 2 (by rw [eval_choiBiquadraticPoly_eq]; simp)
  have hc20 : ∀ r, c r 2 0 = 0 := hzero 2 0 (by rw [eval_choiBiquadraticPoly_eq]; simp)
  have hsq : ∀ i : Fin 3, (∑ r : Fin k, (star (c r i i) * c r i i).re) = 1 := fun i ↦ by
    have h1 := hre_hp (Pi.single i 1) (Pi.single i 1)
    rw [← h1, eval_choiBiquadraticPoly_eq]; fin_cases i <;> simp
  have hcross : ∀ (i j : Fin 3) (hij : i ≠ j), (∀ r, c r i j = 0) →
      (∑ r : Fin k, (star (c r i i) * c r j j).re) = -1 := by
    intro i j hij hcij
    let vVec : ℝ → Fin 3 → ℝ := fun s ↦ Pi.single i 1 + s • Pi.single j 1
    let xVec : ℝ → Fin 3 → ℝ := fun t ↦ Pi.single i 1 + t • Pi.single j 1
    have hev : ∀ (r : Fin k) (s t : ℝ),
        ev r (vVec s) (xVec t) =
          c r i i + (s : ℂ) * c r j i + (s : ℂ) * (t : ℂ) * c r j j := fun r s t ↦ by
      simp only [vVec, xVec, hadd_v, hadd_x, hsmul_v, hsmul_x, c, hcij r, mul_zero, add_zero]; ring
    let Q : ℝ → ℝ → ℝ := fun s t ↦
      MvPolynomial.eval (Sum.elim (vVec s) (xVec t)) choiBiquadraticPoly
    have hQ : ∀ s t : ℝ, Q s t = ∑ r : Fin k,
        (star (c r i i + (s : ℂ) * c r j i + (s : ℂ) * (t : ℂ) * c r j j) *
          (c r i i + (s : ℂ) * c r j i + (s : ℂ) * (t : ℂ) * c r j j)).re := fun s t ↦ by
      simpa only [Q, hev] using hre_hp (vVec s) (xVec t)
    have hrhs : Q 1 1 - Q 1 (-1) - Q (-1) 1 + Q (-1) (-1) =
        8 * ∑ r : Fin k, (star (c r i i) * c r j j).re := by
      rw [hQ, hQ, hQ, hQ, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Complex.star_def, Complex.ofReal_one, Complex.ofReal_neg, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]; ring
    have hlhs : Q 1 1 - Q 1 (-1) - Q (-1) 1 + Q (-1) (-1) = -8 := by
      simp only [Q, vVec, xVec, eval_choiBiquadraticPoly_eq]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)
    linarith
  have h00 := hsq 0; have h11 := hsq 1; have h22 := hsq 2
  have h01 := hcross 0 1 (by decide) hc01
  have h12 := hcross 1 2 (by decide) hc12
  have h20 := hcross 2 0 (by decide) hc20
  have hnonneg : 0 ≤ ∑ r : Fin k,
      (star (c r 0 0 + c r 1 1 + c r 2 2) * (c r 0 0 + c r 1 1 + c r 2 2)).re :=
    Finset.sum_nonneg fun r _ ↦ star_mul_re_nonneg _
  have hexpand : (∑ r : Fin k,
      (star (c r 0 0 + c r 1 1 + c r 2 2) * (c r 0 0 + c r 1 1 + c r 2 2)).re) =
      (∑ r : Fin k, (star (c r 0 0) * c r 0 0).re) +
      (∑ r : Fin k, (star (c r 1 1) * c r 1 1).re) +
      (∑ r : Fin k, (star (c r 2 2) * c r 2 2).re) +
      2 * (∑ r : Fin k, (star (c r 0 0) * c r 1 1).re) +
      2 * (∑ r : Fin k, (star (c r 1 1) * c r 2 2).re) +
      2 * (∑ r : Fin k, (star (c r 2 2) * c r 0 0).re) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im]; ring
  linarith

/-- The scalar Choi biquadratic polynomial `OperatorSystem.choiBiquadraticPoly` is NOT a sum of
Hermitian squares of complex polynomials on `ℝ^3 × ℝ^3`. -/
theorem not_isSumOfHermitianSquares_choiBiquadraticPoly :
    ¬ ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin 3 ⊕ Fin 3) ℂ),
      ∀ v x : Fin 3 → ℝ,
        (MvPolynomial.eval (Sum.elim v x) choiBiquadraticPoly : ℂ) =
          ∑ r : Fin k,
            star (MvPolynomial.eval (fun i ↦ ((Sum.elim v x i : ℝ) : ℂ)) (p r)) *
              MvPolynomial.eval (fun i ↦ ((Sum.elim v x i : ℝ) : ℂ)) (p r) := by
  rintro ⟨k, p, hp⟩
  let ev : Fin k → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ := fun r v x ↦
    MvPolynomial.eval (fun i ↦ ((Sum.elim v x i : ℝ) : ℂ)) (p r)
  have hre_hp : ∀ v x : Fin 3 → ℝ,
      MvPolynomial.eval (Sum.elim v x) choiBiquadraticPoly =
        ∑ r : Fin k, (star (ev r v x) * ev r v x).re := fun v x ↦ by
    simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re (hp v x)
  have haff_v : ∀ (v₀ v₁ x : Fin 3 → ℝ) (r : Fin k) (t : ℝ),
      ev r (v₀ + t • v₁) x = ev r v₀ x + (t : ℂ) * (ev r (v₀ + v₁) x - ev r v₀ x) := by
    intro v₀ v₁ x r t
    let P : Fin k → Polynomial ℂ := fun r' ↦
      MvPolynomial.aeval (Sum.elim
        (fun i ↦ Polynomial.C (v₀ i : ℂ) + Polynomial.C (v₁ i : ℂ) * Polynomial.X)
        (fun j ↦ Polynomial.C (x j : ℂ))) (p r')
    have hP : ∀ (r' : Fin k) (s : ℝ), (P r').eval (s : ℂ) = ev r' (v₀ + s • v₁) x := fun r' s ↦ by
      rw [eval_mvPoly_line_scale]
      refine congrArg (fun f ↦ MvPolynomial.eval f (p r')) (funext fun u ↦ ?_)
      cases u with
      | inl i =>
        simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
          Complex.ofReal_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]; ring
      | inr j => simp only [Sum.elim_inr, Polynomial.eval_C]
    have hquad : ∀ s : ℝ,
        (∑ r' : Fin k, (star ((P r').eval (s : ℂ)) * (P r').eval (s : ℂ)).re) =
          MvPolynomial.eval (Sum.elim v₀ x) choiBiquadraticPoly +
          ((MvPolynomial.eval (Sum.elim (v₀ + v₁) x) choiBiquadraticPoly -
            MvPolynomial.eval (Sum.elim (v₀ - v₁) x) choiBiquadraticPoly) / 2) * s +
          MvPolynomial.eval (Sum.elim v₁ x) choiBiquadraticPoly * s ^ 2 := fun s ↦ by
      simp_rw [hP, ← hre_hp, eval_choiBiquadraticPoly_eq]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa only [← Complex.ofReal_zero, ← Complex.ofReal_one, hP, zero_smul, add_zero, one_smul]
      using eval_complex_poly_deg_le_one_of_quad_bound P _ _ _ hquad r t
  have haff_x : ∀ (v x₀ x₁ : Fin 3 → ℝ) (r : Fin k) (t : ℝ),
      ev r v (x₀ + t • x₁) = ev r v x₀ + (t : ℂ) * (ev r v (x₀ + x₁) - ev r v x₀) := by
    intro v x₀ x₁ r t
    let P : Fin k → Polynomial ℂ := fun r' ↦
      MvPolynomial.aeval (Sum.elim (fun i ↦ Polynomial.C (v i : ℂ))
        (fun j ↦ Polynomial.C (x₀ j : ℂ) + Polynomial.C (x₁ j : ℂ) * Polynomial.X)) (p r')
    have hP : ∀ (r' : Fin k) (s : ℝ), (P r').eval (s : ℂ) = ev r' v (x₀ + s • x₁) := fun r' s ↦ by
      rw [eval_mvPoly_line_scale]
      refine congrArg (fun f ↦ MvPolynomial.eval f (p r')) (funext fun u ↦ ?_)
      cases u with
      | inl i => simp only [Sum.elim_inl, Polynomial.eval_C]
      | inr j =>
        simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
          Complex.ofReal_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]; ring
    have hquad : ∀ s : ℝ,
        (∑ r' : Fin k, (star ((P r').eval (s : ℂ)) * (P r').eval (s : ℂ)).re) =
          MvPolynomial.eval (Sum.elim v x₀) choiBiquadraticPoly +
          ((MvPolynomial.eval (Sum.elim v (x₀ + x₁)) choiBiquadraticPoly -
            MvPolynomial.eval (Sum.elim v (x₀ - x₁)) choiBiquadraticPoly) / 2) * s +
          MvPolynomial.eval (Sum.elim v x₁) choiBiquadraticPoly * s ^ 2 := fun s ↦ by
      simp_rw [hP, ← hre_hp, eval_choiBiquadraticPoly_eq]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa only [← Complex.ofReal_zero, ← Complex.ofReal_one, hP, zero_smul, add_zero, one_smul]
      using eval_complex_poly_deg_le_one_of_quad_bound P _ _ _ hquad r t
  have hev_zero_l : ∀ r x, ev r 0 x = 0 := fun r x ↦
    complex_eq_zero_of_sum_star_mul_re_eq_zero (by
      rw [← hre_hp 0 x, eval_choiBiquadraticPoly_eq]; simp) r
  have hev_zero_r : ∀ r v, ev r v 0 = 0 := fun r v ↦
    complex_eq_zero_of_sum_star_mul_re_eq_zero (by
      rw [← hre_hp v 0, eval_choiBiquadraticPoly_eq]; simp) r
  exact choi_bilinear_non_sos ev hre_hp
    (fun v₀ v₁ x r ↦ add_of_line_affine (fun v ↦ ev r v x) (hev_zero_l r x)
      (fun u w t ↦ haff_v u w x r t) v₀ v₁)
    (fun v x₀ x₁ r ↦ add_of_line_affine (fun x ↦ ev r v x) (hev_zero_r r v)
      (fun u w t ↦ haff_x v u w r t) x₀ x₁)
    (fun r s v x ↦ by simpa only [zero_add, hev_zero_l, sub_zero] using haff_v 0 v x r s)
    (fun r t v x ↦ by simpa only [zero_add, hev_zero_r, sub_zero] using haff_x v 0 x r t)

end Biquadratic

/-! ### Matrix sums of Hermitian squares and non-SOS theorem -/

section MatrixSOS

/-- The conjugate transpose of a matrix of complex multivariate polynomials, obtained by
transposing and applying complex conjugation coefficientwise. -/
noncomputable def polyConjTranspose {n d t : ℕ}
    (P : Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)) :
    Matrix (Fin t) (Fin d) (MvPolynomial (Fin n) ℂ) :=
  (P.map (MvPolynomial.map (starRingEnd ℂ)))ᵀ

/-- Definitional formula for `OperatorSystem.polyConjTranspose`. -/
theorem polyConjTranspose_def {n d t : ℕ}
    (P : Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)) :
    polyConjTranspose P = (P.map (MvPolynomial.map (starRingEnd ℂ)))ᵀ := rfl

@[simp, grind =] lemma polyConjTranspose_apply {n d t : ℕ}
    (P : Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)) (i : Fin t) (j : Fin d) :
    polyConjTranspose P i j = MvPolynomial.map (starRingEnd ℂ) (P j i) := rfl

/-- Evaluating `OperatorSystem.polyConjTranspose P` at a real point `x : Fin n → ℝ` agrees
with the matrix conjugate transpose of the evaluated matrix. -/
theorem map_eval_polyConjTranspose {n d t : ℕ}
    (P : Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℝ) :
    (polyConjTranspose P).map (MvPolynomial.eval fun i ↦ (x i : ℂ)) =
      (P.map (MvPolynomial.eval fun i ↦ (x i : ℂ)))ᴴ := by
  ext i j
  simp only [Matrix.map_apply, polyConjTranspose_apply, Matrix.conjTranspose_apply]
  exact eval_polyConj_ofReal x (P j i)

/-- A square matrix polynomial `H : Matrix (Fin t) (Fin t) (MvPolynomial (Fin n) ℂ)` is a
*sum of Hermitian squares* if there exist `k d : ℕ` and matrix polynomials
`P : Fin k → Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)` such that
`H(x) = ∑ r, P_r(x)^* P_r(x)` for all `x : Fin n → ℝ`. -/
def IsSumOfHermitianSquares {n t : ℕ}
    (H : Matrix (Fin t) (Fin t) (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∃ (k d : ℕ) (P : Fin k → Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)),
    ∀ x : Fin n → ℝ,
      H.map (MvPolynomial.eval fun i ↦ (x i : ℂ)) =
        ∑ r : Fin k,
          ((P r).map (MvPolynomial.eval fun i ↦ (x i : ℂ)))ᴴ *
            ((P r).map (MvPolynomial.eval fun i ↦ (x i : ℂ)))

/-- Definitional formula for `OperatorSystem.IsSumOfHermitianSquares`. -/
theorem isSumOfHermitianSquares_def {n t : ℕ}
    (H : Matrix (Fin t) (Fin t) (MvPolynomial (Fin n) ℂ)) :
    IsSumOfHermitianSquares H =
      (∃ (k d : ℕ) (P : Fin k → Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)),
        ∀ x : Fin n → ℝ,
          H.map (MvPolynomial.eval fun i ↦ (x i : ℂ)) =
            ∑ r : Fin k,
              ((P r).map (MvPolynomial.eval fun i ↦ (x i : ℂ)))ᴴ *
                ((P r).map (MvPolynomial.eval fun i ↦ (x i : ℂ)))) := rfl

/-- Characterization of `OperatorSystem.IsSumOfHermitianSquares`. -/
@[simp, grind =] theorem isSumOfHermitianSquares_iff {n t : ℕ}
    (H : Matrix (Fin t) (Fin t) (MvPolynomial (Fin n) ℂ)) :
    IsSumOfHermitianSquares H ↔
      ∃ (k d : ℕ) (P : Fin k → Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)),
        ∀ x : Fin n → ℝ,
          H.map (MvPolynomial.eval fun i ↦ (x i : ℂ)) =
            ∑ r : Fin k,
              ((P r).map (MvPolynomial.eval fun i ↦ (x i : ℂ)))ᴴ *
                ((P r).map (MvPolynomial.eval fun i ↦ (x i : ℂ))) := Iff.rfl

/-- Pointwise sum-of-Hermitian-squares on `ℝ^n` is equivalent to the algebraic polynomial
matrix identity `H = ∑ r, polyConjTranspose (P r) * P r`. -/
theorem isSumOfHermitianSquares_iff_algebraic {n t : ℕ}
    (H : Matrix (Fin t) (Fin t) (MvPolynomial (Fin n) ℂ)) :
    IsSumOfHermitianSquares H ↔
      ∃ (k d : ℕ) (P : Fin k → Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ)),
        H = ∑ r : Fin k, polyConjTranspose (P r) * P r := by
  constructor
  · rintro ⟨k, d, P, hP⟩
    refine ⟨k, d, P, Matrix.ext fun i j ↦ mvPolynomial_eq_of_eval_ofReal fun x ↦ ?_⟩
    have hx := congrFun (congrFun (hP x) i) j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply] at hx
    rw [hx, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, polyConjTranspose_apply]
    exact congrArg (· * _) (eval_polyConj_ofReal x (P r l i)).symm
  · rintro ⟨k, d, P, rfl⟩
    refine ⟨k, d, P, fun x ↦ Matrix.ext fun i j ↦ ?_⟩
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, map_sum, map_mul, polyConjTranspose_apply]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦
      congrArg (· * _) (eval_polyConj_ofReal x (P r l i))

/-- The Choi–Hillar–Nie matrix polynomial `OperatorSystem.choiMatrixPolyComplex` is NOT a sum of
Hermitian squares of matrix polynomials. -/
theorem not_isSumOfHermitianSquares_choiMatrixPoly :
    ¬ IsSumOfHermitianSquares choiMatrixPolyComplex := by
  rintro ⟨k, d, P, hP⟩
  apply not_isSumOfHermitianSquares_choiBiquadraticPoly
  let q : Fin k → Fin d → MvPolynomial (Fin 3 ⊕ Fin 3) ℂ := fun r l ↦
    ∑ j : Fin 3, X (Sum.inl j) * MvPolynomial.rename Sum.inr (P r l j)
  refine ⟨k * d, fun idx ↦
    q (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, fun v x ↦ ?_⟩
  have hquad : (MvPolynomial.eval (Sum.elim v x) choiBiquadraticPoly : ℂ) =
      (fun j ↦ (v j : ℂ)) ⬝ᵥ (choiMatrixEval x *ᵥ fun j ↦ (v j : ℂ)) := by
    rw [eval_choiBiquadraticPoly]
    simp only [dotProduct, Matrix.mulVec, choiMatrixEval_apply, choiMatrixEvalReal_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hquad, choiMatrixEval_def, hP x, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Matrix.sum_mulVec, dotProduct_sum, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set A : Matrix (Fin d) (Fin 3) ℂ := (P r).map (MvPolynomial.eval fun i ↦ (x i : ℂ))
  have hv_star : star (fun j : Fin 3 ↦ (v j : ℂ)) = fun j : Fin 3 ↦ (v j : ℂ) := by ext j; simp
  have hev : ∀ l : Fin d, MvPolynomial.eval (fun s ↦ ((Sum.elim v x s : ℝ) : ℂ)) (q r l) =
      (A *ᵥ fun j ↦ (v j : ℂ)) l := fun l ↦ by
    simp only [q, map_sum, map_mul, eval_X, Sum.elim_inl, MvPolynomial.eval_rename,
      Matrix.mulVec, dotProduct, A, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp : (fun s ↦ ((Sum.elim v x s : ℝ) : ℂ)) ∘ Sum.inr = fun i ↦ (x i : ℂ) := by
      ext i; rfl
    rw [hcomp, mul_comm]
  calc (fun j ↦ (v j : ℂ)) ⬝ᵥ ((Aᴴ * A) *ᵥ fun j ↦ (v j : ℂ))
      = star (fun j ↦ (v j : ℂ)) ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ fun j ↦ (v j : ℂ))) := by
        rw [hv_star, Matrix.mulVec_mulVec]
    _ = star (A *ᵥ fun j ↦ (v j : ℂ)) ⬝ᵥ (A *ᵥ fun j ↦ (v j : ℂ)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    _ = ∑ l : Fin d, star (MvPolynomial.eval (fun s ↦ ((Sum.elim v x s : ℝ) : ℂ)) (q r l)) *
          MvPolynomial.eval (fun s ↦ ((Sum.elim v x s : ℝ) : ℂ)) (q r l) := by
        simp only [dotProduct, Pi.star_apply, hev]

end MatrixSOS

/-! ### Degree-$\le 2$ Veronese basis and translation invariance -/

section VeroneseTranslation

/-- The $10$ monomials of degree $\le 2$ in three real variables $(x, y, z) = (X_0, X_1, X_2)$:
`1, x, y, z, x^2, y^2, z^2, x*y, x*z, y*z`. -/
noncomputable def veroneseDegTwoBasis : Fin 10 → MvPolynomial (Fin 3) ℝ
  | 0 => 1 | 1 => X 0 | 2 => X 1 | 3 => X 2
  | 4 => X 0 ^ 2 | 5 => X 1 ^ 2 | 6 => X 2 ^ 2
  | 7 => X 0 * X 1 | 8 => X 0 * X 2 | 9 => X 1 * X 2

/-- Definitional formula for `OperatorSystem.veroneseDegTwoBasis`. -/
theorem veroneseDegTwoBasis_def :
    veroneseDegTwoBasis = fun
      | (0 : Fin 10) => (1 : MvPolynomial (Fin 3) ℝ)
      | 1 => X 0 | 2 => X 1 | 3 => X 2
      | 4 => X 0 ^ 2 | 5 => X 1 ^ 2 | 6 => X 2 ^ 2
      | 7 => X 0 * X 1 | 8 => X 0 * X 2 | 9 => X 1 * X 2 := rfl

@[simp, grind =] lemma veroneseDegTwoBasis_0 : veroneseDegTwoBasis 0 = 1 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_1 : veroneseDegTwoBasis 1 = X 0 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_2 : veroneseDegTwoBasis 2 = X 1 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_3 : veroneseDegTwoBasis 3 = X 2 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_4 : veroneseDegTwoBasis 4 = X 0 ^ 2 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_5 : veroneseDegTwoBasis 5 = X 1 ^ 2 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_6 : veroneseDegTwoBasis 6 = X 2 ^ 2 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_7 : veroneseDegTwoBasis 7 = X 0 * X 1 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_8 : veroneseDegTwoBasis 8 = X 0 * X 2 := rfl
@[simp, grind =] lemma veroneseDegTwoBasis_9 : veroneseDegTwoBasis 9 = X 1 * X 2 := rfl

/-- Real symmetric coefficient matrices expressing the translated Choi–Hillar–Nie matrix
polynomial $H(x - u)$ in the $10$-element degree-$\le 2$ Veronese basis. -/
noncomputable def choiTranslateCoeffsReal (u : Fin 3 → ℝ) : Fin 10 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => choiMatrixEvalReal u
  | 1 => Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -2 * u 0 | 0, 1 => u 1 | 0, 2 => u 2
      | 1, 0 => u 1 | 1, 1 => -4 * u 0 | 1, 2 => 0
      | 2, 0 => u 2 | 2, 1 => 0 | 2, 2 => 0
  | 2 => Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0 | 0, 1 => u 0 | 0, 2 => 0
      | 1, 0 => u 0 | 1, 1 => -2 * u 1 | 1, 2 => u 2
      | 2, 0 => 0 | 2, 1 => u 2 | 2, 2 => -4 * u 1
  | 3 => Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -4 * u 2 | 0, 1 => 0 | 0, 2 => u 0
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => u 1
      | 2, 0 => u 0 | 2, 1 => u 1 | 2, 2 => -2 * u 2
  | 4 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 2 | _, _ => 0
  | 5 => Matrix.of fun i j ↦ match i, j with | 1, 1 => 1 | 2, 2 => 2 | _, _ => 0
  | 6 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 2, 2 => 1 | _, _ => 0
  | 7 => Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => -1 | _, _ => 0
  | 8 => Matrix.of fun i j ↦ match i, j with | 0, 2 => -1 | 2, 0 => -1 | _, _ => 0
  | 9 => Matrix.of fun i j ↦ match i, j with | 1, 2 => -1 | 2, 1 => -1 | _, _ => 0

/-- Explicit Hermitian $3 \times 3$ coefficient matrices expressing the translated Choi–Hillar–Nie
matrix polynomial $H(x - u)$ in the $10$-element degree-$\le 2$ Veronese basis
`OperatorSystem.veroneseDegTwoBasis`. -/
noncomputable def choiTranslateCoeffs (u : Fin 3 → ℝ) (k : Fin 10) : Matrix (Fin 3) (Fin 3) ℂ :=
  (choiTranslateCoeffsReal u k).map Complex.ofRealHom

/-- Definitional formula for `OperatorSystem.choiTranslateCoeffs`. -/
theorem choiTranslateCoeffs_def (u : Fin 3 → ℝ) (k : Fin 10) :
    choiTranslateCoeffs u k = (choiTranslateCoeffsReal u k).map Complex.ofRealHom := rfl

@[simp, grind =] lemma choiTranslateCoeffs_apply (u : Fin 3 → ℝ) (k : Fin 10) (i j : Fin 3) :
    choiTranslateCoeffs u k i j = (choiTranslateCoeffsReal u k i j : ℂ) := rfl

/-- Every coefficient matrix `OperatorSystem.choiTranslateCoeffs u k` is Hermitian. -/
theorem isHermitian_choiTranslateCoeffs (u : Fin 3 → ℝ) (k : Fin 10) :
    (choiTranslateCoeffs u k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, choiTranslateCoeffs_apply, Complex.star_def,
    Complex.conj_ofReal]
  fin_cases k
  · simp only [choiTranslateCoeffsReal, choiMatrixEvalReal_apply]
    have h := congrFun (congrFun choiMatrixPoly_isSymm i) j
    simp only [Matrix.transpose_apply] at h; rw [h]
  all_goals fin_cases i <;> fin_cases j <;> rfl

/-- Translation-closure witness for the Section 4 obstruction corollary: for every `u : Fin 3 → ℝ`,
there exist Hermitian matrices `A : Fin 10 → Matrix (Fin 3) (Fin 3) ℂ` such that
$H(x - u) = \sum_{k=0}^{9} q_k(x) A_k$ for all $x \in \mathbb{R}^3$, where $q_k$ are the $10$
monomials of degree $\le 2$ in `OperatorSystem.veroneseDegTwoBasis`. -/
theorem choiMatrixEval_sub_in_veroneseSpan (u : Fin 3 → ℝ) :
    ∃ A : Fin 10 → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ k, (A k).IsHermitian) ∧
      ∀ x : Fin 3 → ℝ,
        choiMatrixEval (x - u) =
          ∑ k : Fin 10, ((MvPolynomial.eval x (veroneseDegTwoBasis k) : ℝ) : ℂ) • A k := by
  refine ⟨choiTranslateCoeffs u, isHermitian_choiTranslateCoeffs u, fun x ↦ ?_⟩
  ext i j
  simp only [choiMatrixEval_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    choiTranslateCoeffs_apply]
  norm_cast
  have hsum : ∀ f : Fin 10 → ℝ,
      (∑ k : Fin 10, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    intro f
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
    ring
  rw [hsum]
  fin_cases i <;> fin_cases j <;>
    simp [choiMatrixPoly, choiTranslateCoeffsReal, veroneseDegTwoBasis,
      choiMatrixEvalReal_apply, Pi.sub_apply] <;> ring

end VeroneseTranslation

end Papers.arxiv_2508_15348.OperatorSystem
