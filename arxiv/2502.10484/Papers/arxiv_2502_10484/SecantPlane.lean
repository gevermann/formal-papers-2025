module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhibin Yan, "When Tangent Plane = Limit of
   Secant Plane", arXiv:2502.10484 (v1), https://arxiv.org/abs/2502.10484v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10484.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Algebraic and Geometric Properties of Secant Planes

Determinant formulas, angle-determinant identities, secant plane interpolation and uniqueness,
and the normalized inverse factorization from Zhibin Yan, *"When Tangent Plane = Limit of Secant
Plane"* (`arXiv:2502.10484v1`).

## Main declarations

- `Papers.arxiv_2502_10484.det_secantIncrementMatrix`: explicit determinant formula for the
  $2 \times 2$ increment matrix.
- `Papers.arxiv_2502_10484.sin_angle_mul_norm_mul_norm_eq_abs_det`: identity
  $\sin \theta \cdot \|A - P\| \cdot \|B - P\| = |\det [A - P \quad B - P]|$.
- `Papers.arxiv_2502_10484.abs_det_normalized_eq_sin_angle`: identity
  $|\det [\frac{A - P}{\|A - P\|} \quad \frac{B - P}{\|B - P\|}]| = \sin \theta$.
- `Papers.arxiv_2502_10484.secantPlaneEval_self`, `secantPlaneEval_left`,
  `secantPlaneEval_right`, `secantPlaneEval_unique`: interpolation and uniqueness of the secant
  plane through $(P, f(P))$, $(A, f(A))$, and $(B, f(B))$.
- `Papers.arxiv_2502_10484.secantIncrementMatrix_inv_eq_diagonal_mul_normalized_inv`: diagonal
  factorization of the inverse increment matrix.
- `Papers.arxiv_2502_10484.abs_secantSlopeMatrix_sub_entry_le`: quantitative entrywise bound on
  the difference between the secant slope matrix and a Jacobian matrix $J$.

## Source correspondence

- `TangentPlane.tex`, lines 184–262 (Eqs. `\ref{EqDiag}` and `\ref{KeyInverse}`): inverse matrix
  factorization and entrywise $1/p$ bound.
- `TangentPlane.tex`, lines 328–345: interpolation of $(P, f(P))$, $(A, f(A))$, $(B, f(B))$ by
  the secant plane.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_10484

open InnerProductGeometry

public section

/-- Explicit $2 \times 2$ determinant formula
$$\det \begin{bmatrix} A_0 - P_0 & B_0 - P_0 \\ A_1 - P_1 & B_1 - P_1 \end{bmatrix}
= (A_0 - P_0)(B_1 - P_1) - (B_0 - P_0)(A_1 - P_1).$$ -/
theorem det_secantIncrementMatrix (P A B : EuclideanSpace ℝ (Fin 2)) :
    (secantIncrementMatrix P A B).det =
      (A 0 - P 0) * (B 1 - P 1) - (B 0 - P 0) * (A 1 - P 1) := by
  rw [secantIncrementMatrix_def, Matrix.det_fin_two]
  simp

/-- Lagrange's identity in $\mathbb{R}^2$:
$\langle u, u \rangle \langle v, v \rangle - \langle u, v \rangle^2 = (u_0 v_1 - v_0 u_1)^2$. -/
theorem inner_self_mul_sub_inner_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ u v =
      (u 0 * v 1 - v 0 * u 1) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

/-- The determinant of the increment matrix satisfies
$$\sin \angle(A - P, B - P) \cdot (\|A - P\| \cdot \|B - P\|)
= |\det(\mathrm{secantIncrementMatrix}\ P\ A\ B)|.$$ -/
theorem sin_angle_mul_norm_mul_norm_eq_abs_det (P A B : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (angle (A - P) (B - P)) * (‖A - P‖ * ‖B - P‖) =
      |(secantIncrementMatrix P A B).det| := by
  rw [sin_angle_mul_norm_mul_norm, inner_self_mul_sub_inner_sq, Real.sqrt_sq_eq_abs,
    det_secantIncrementMatrix]
  rfl

/-- The normalized $2 \times 2$ direction matrix whose columns are
$\frac{A - P}{\|A - P\|}$ and $\frac{B - P}{\|B - P\|}$. -/
noncomputable def normalizedIncrementMatrix (P A B : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  secantIncrementMatrix P (P + ‖A - P‖⁻¹ • (A - P)) (P + ‖B - P‖⁻¹ • (B - P))

theorem normalizedIncrementMatrix_def (P A B : EuclideanSpace ℝ (Fin 2)) :
    normalizedIncrementMatrix P A B =
      secantIncrementMatrix P (P + ‖A - P‖⁻¹ • (A - P)) (P + ‖B - P‖⁻¹ • (B - P)) := by
  unfold normalizedIncrementMatrix
  rfl

@[simp]
theorem normalizedIncrementMatrix_apply_zero (P A B : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    normalizedIncrementMatrix P A B i 0 = ‖A - P‖⁻¹ * (A i - P i) := by
  unfold normalizedIncrementMatrix
  simp

@[simp]
theorem normalizedIncrementMatrix_apply_one (P A B : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    normalizedIncrementMatrix P A B i 1 = ‖B - P‖⁻¹ * (B i - P i) := by
  unfold normalizedIncrementMatrix
  simp

/-- Determinant of the normalized increment matrix:
$$\det \begin{bmatrix} \frac{A - P}{\|A - P\|} & \frac{B - P}{\|B - P\|} \end{bmatrix}
= \|A - P\|^{-1} \|B - P\|^{-1} \det(\mathrm{secantIncrementMatrix}\ P\ A\ B).$$ -/
theorem det_normalizedIncrementMatrix (P A B : EuclideanSpace ℝ (Fin 2)) :
    (normalizedIncrementMatrix P A B).det =
      ‖A - P‖⁻¹ * ‖B - P‖⁻¹ * (secantIncrementMatrix P A B).det := by
  rw [Matrix.det_fin_two, det_secantIncrementMatrix]
  simp only [normalizedIncrementMatrix_apply_zero, normalizedIncrementMatrix_apply_one]
  ring

/-- For nonzero displacements $A - P$ and $B - P$,
$$\left|\det \begin{bmatrix} \frac{A - P}{\|A - P\|} & \frac{B - P}{\|B - P\|} \end{bmatrix}\right|
= \sin \angle(A - P, B - P).$$ -/
theorem abs_det_normalized_eq_sin_angle {P A B : EuclideanSpace ℝ (Fin 2)}
    (hA : A ≠ P) (hB : B ≠ P) :
    |(normalizedIncrementMatrix P A B).det| = Real.sin (angle (A - P) (B - P)) := by
  have hAnorm : ‖A - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA)
  have hBnorm : ‖B - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hB)
  rw [det_normalizedIncrementMatrix, abs_mul, abs_mul, abs_inv, abs_inv,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
    ← sin_angle_mul_norm_mul_norm_eq_abs_det]
  field_simp [hAnorm, hBnorm]

/-- If $A \ne P$, $B \ne P$, and $\sin \angle(A - P, B - P) \ge p > 0$, then the $2 \times 2$
increment matrix has nonzero determinant. -/
theorem det_secantIncrementMatrix_ne_zero {P A B : EuclideanSpace ℝ (Fin 2)} {p : ℝ}
    (hp : 0 < p) (hA : A ≠ P) (hB : B ≠ P)
    (hsin : p ≤ Real.sin (angle (A - P) (B - P))) :
    (secantIncrementMatrix P A B).det ≠ 0 := by
  have hAnorm : 0 < ‖A - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA)
  have hBnorm : 0 < ‖B - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hB)
  have hpos : 0 < p * (‖A - P‖ * ‖B - P‖) := mul_pos hp (mul_pos hAnorm hBnorm)
  have hle : p * (‖A - P‖ * ‖B - P‖) ≤ |(secantIncrementMatrix P A B).det| := by
    rw [← sin_angle_mul_norm_mul_norm_eq_abs_det]
    exact mul_le_mul_of_nonneg_right hsin (mul_nonneg hAnorm.le hBnorm.le)
  exact abs_pos.mp (lt_of_lt_of_le hpos hle)

/-- Multiplying the secant slope matrix by the increment matrix recovers the row vector of
function increments whenever the increment matrix is nonsingular. -/
theorem secantSlopeMatrix_mul_secantIncrementMatrix (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {P A B : EuclideanSpace ℝ (Fin 2)} (hdet : (secantIncrementMatrix P A B).det ≠ 0) :
    secantSlopeMatrix f P A B * secantIncrementMatrix P A B = secantValueRow f P A B := by
  rw [secantSlopeMatrix_def,
    Matrix.nonsing_inv_mul_cancel_right (A := secantIncrementMatrix P A B)
      (secantValueRow f P A B) (isUnit_iff_ne_zero.mpr hdet)]

/-- The secant plane passes through $(P, f(P))$. -/
@[simp]
theorem secantPlaneEval_self (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B : EuclideanSpace ℝ (Fin 2)) :
    secantPlaneEval f P A B P = f P := by
  rw [secantPlaneEval_def]
  simp

/-- When the increment matrix is nonsingular, the secant plane passes through $(A, f(A))$. -/
theorem secantPlaneEval_left (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {P A B : EuclideanSpace ℝ (Fin 2)} (hdet : (secantIncrementMatrix P A B).det ≠ 0) :
    secantPlaneEval f P A B A = f A := by
  have hmul := congr_fun (congr_fun (secantSlopeMatrix_mul_secantIncrementMatrix f hdet) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, secantIncrementMatrix_apply_zero,
    secantValueRow_apply_zero] at hmul
  rw [secantPlaneEval_def]
  linarith

/-- When the increment matrix is nonsingular, the secant plane passes through $(B, f(B))$. -/
theorem secantPlaneEval_right (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {P A B : EuclideanSpace ℝ (Fin 2)} (hdet : (secantIncrementMatrix P A B).det ≠ 0) :
    secantPlaneEval f P A B B = f B := by
  have hmul := congr_fun (congr_fun (secantSlopeMatrix_mul_secantIncrementMatrix f hdet) 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, secantIncrementMatrix_apply_one,
    secantValueRow_apply_one] at hmul
  rw [secantPlaneEval_def]
  linarith

/-- Uniqueness of the secant plane: if an affine function
$Q \mapsto c + \alpha(Q_0 - P_0) + \beta(Q_1 - P_1)$ agrees with $f$ at $P$, $A$, and $B$ and
$\det(\mathrm{secantIncrementMatrix}\ P\ A\ B) \ne 0$, then $c = f(P)$ and
$[\alpha \quad \beta] = \mathrm{secantSlopeMatrix}\ f\ P\ A\ B$. -/
theorem secantPlaneEval_unique (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {P A B : EuclideanSpace ℝ (Fin 2)} (hdet : (secantIncrementMatrix P A B).det ≠ 0)
    {c α β : ℝ}
    (hP : c + α * (P 0 - P 0) + β * (P 1 - P 1) = f P)
    (hA : c + α * (A 0 - P 0) + β * (A 1 - P 1) = f A)
    (hB : c + α * (B 0 - P 0) + β * (B 1 - P 1) = f B) :
    c = f P ∧ α = secantSlopeMatrix f P A B 0 0 ∧ β = secantSlopeMatrix f P A B 0 1 := by
  have hc : c = f P := by simpa using hP
  let M : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then α else β
  have hMmul : M * secantIncrementMatrix P A B = secantValueRow f P A B := by
    ext i j
    fin_cases i
    fin_cases j
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
        one_ne_zero]
      change α * secantIncrementMatrix P A B 0 0 + β * secantIncrementMatrix P A B 1 0 =
        secantValueRow f P A B 0 0
      simp only [secantIncrementMatrix_apply_zero, secantValueRow_apply_zero]
      linarith
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
        one_ne_zero]
      change α * secantIncrementMatrix P A B 0 1 + β * secantIncrementMatrix P A B 1 1 =
        secantValueRow f P A B 0 1
      simp only [secantIncrementMatrix_apply_one, secantValueRow_apply_one]
      linarith
  have hMeq : M = secantSlopeMatrix f P A B := by
    rw [secantSlopeMatrix_def, ← hMmul,
      Matrix.mul_nonsing_inv_cancel_right (A := secantIncrementMatrix P A B)
        M (isUnit_iff_ne_zero.mpr hdet)]
  refine ⟨hc, ?_, ?_⟩
  · simpa [M] using congr_fun (congr_fun hMeq 0) 0
  · simpa [M] using congr_fun (congr_fun hMeq 0) 1

/-- Factorization of the increment matrix as normalized direction matrix times diagonal norm
matrix:
$$\begin{bmatrix} A - P & B - P \end{bmatrix}
= \begin{bmatrix} \frac{A - P}{\|A - P\|} & \frac{B - P}{\|B - P\|} \end{bmatrix}
\begin{bmatrix} \|A - P\| & 0 \\ 0 & \|B - P\| \end{bmatrix}.$$ -/
theorem secantIncrementMatrix_eq_normalized_mul_diagonal {P A B : EuclideanSpace ℝ (Fin 2)}
    (hA : A ≠ P) (hB : B ≠ P) :
    secantIncrementMatrix P A B =
      normalizedIncrementMatrix P A B * Matrix.diagonal ![‖A - P‖, ‖B - P‖] := by
  have hAnorm : ‖A - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA)
  have hBnorm : ‖B - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hB)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hAnorm, hBnorm]

/-- Inverse factorization of the increment matrix:
$$\begin{bmatrix} A - P & B - P \end{bmatrix}^{-1}
= \begin{bmatrix} \|A - P\|^{-1} & 0 \\ 0 & \|B - P\|^{-1} \end{bmatrix}
\begin{bmatrix} \frac{A - P}{\|A - P\|} & \frac{B - P}{\|B - P\|} \end{bmatrix}^{-1}.$$ -/
theorem secantIncrementMatrix_inv_eq_diagonal_mul_normalized_inv
    {P A B : EuclideanSpace ℝ (Fin 2)} (hA : A ≠ P) (hB : B ≠ P)
    (hdet : (secantIncrementMatrix P A B).det ≠ 0) :
    (secantIncrementMatrix P A B)⁻¹ =
      Matrix.diagonal ![‖A - P‖⁻¹, ‖B - P‖⁻¹] * (normalizedIncrementMatrix P A B)⁻¹ := by
  have hAnorm : ‖A - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA)
  have hBnorm : ‖B - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hB)
  have hdetNorm : (normalizedIncrementMatrix P A B).det ≠ 0 := by
    rw [det_normalizedIncrementMatrix]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hAnorm) (inv_ne_zero hBnorm)) hdet
  have hprod :
      secantIncrementMatrix P A B *
        (Matrix.diagonal ![‖A - P‖⁻¹, ‖B - P‖⁻¹] * (normalizedIncrementMatrix P A B)⁻¹) = 1 := by
    rw [secantIncrementMatrix_eq_normalized_mul_diagonal hA hB, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal ![‖A - P‖, ‖B - P‖])]
    have hdiag :
        Matrix.diagonal ![‖A - P‖, ‖B - P‖] * Matrix.diagonal ![‖A - P‖⁻¹, ‖B - P‖⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hAnorm, hBnorm]
    rw [hdiag, Matrix.one_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetNorm)]
  have hunit : IsUnit (secantIncrementMatrix P A B) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  exact hunit.mul_right_inj.mp
    ((Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)).trans hprod.symm)

/-- Explicit formula for the inverse of the normalized $2 \times 2$ increment matrix. -/
theorem normalizedIncrementMatrix_inv_eq (P A B : EuclideanSpace ℝ (Fin 2)) :
    (normalizedIncrementMatrix P A B)⁻¹ =
      (normalizedIncrementMatrix P A B).det⁻¹ • (normalizedIncrementMatrix P A B).adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- Every entry of the inverse of the normalized increment matrix has absolute value at most
$p^{-1}$ whenever $\sin \angle(A - P, B - P) \ge p > 0$. -/
theorem abs_normalizedIncrementMatrix_inv_entry_le {P A B : EuclideanSpace ℝ (Fin 2)} {p : ℝ}
    (hp : 0 < p) (hA : A ≠ P) (hB : B ≠ P)
    (hsin : p ≤ Real.sin (angle (A - P) (B - P))) (i j : Fin 2) :
    |(normalizedIncrementMatrix P A B)⁻¹ i j| ≤ p⁻¹ := by
  have hAnorm : 0 < ‖A - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA)
  have hBnorm : 0 < ‖B - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hB)
  have hcoordA : ∀ r : Fin 2, |A r - P r| ≤ ‖A - P‖ := fun r ↦ by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (A - P) r
  have hcoordB : ∀ r : Fin 2, |B r - P r| ≤ ‖B - P‖ := fun r ↦ by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (B - P) r
  have hadj : |(normalizedIncrementMatrix P A B).adjugate i j| ≤ 1 := by
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp [abs_neg, inv_mul_le_one_of_le₀, hcoordA, hcoordB, hAnorm.le, hBnorm.le]
  rw [normalizedIncrementMatrix_inv_eq, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_det_normalized_eq_sin_angle hA hB]
  calc
    (Real.sin (angle (A - P) (B - P)))⁻¹ * |(normalizedIncrementMatrix P A B).adjugate i j|
      ≤ (Real.sin (angle (A - P) (B - P)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hadj (inv_nonneg.mpr (sin_angle_nonneg _ _))
    _ = (Real.sin (angle (A - P) (B - P)))⁻¹ := mul_one _
    _ ≤ p⁻¹ := inv_anti₀ hp hsin

/-- Exact algebraic decomposition of $\mathrm{secantSlopeMatrix}\ f\ P\ A\ B - J$:
$$\mathrm{secantSlopeMatrix}\ f\ P\ A\ B - J =
\begin{bmatrix} \frac{f(A) - f(P) - J(A - P)}{\|A - P\|} &
\frac{f(B) - f(P) - J(B - P)}{\|B - P\|} \end{bmatrix}
\begin{bmatrix} \frac{A - P}{\|A - P\|} & \frac{B - P}{\|B - P\|} \end{bmatrix}^{-1}.$$ -/
theorem secantSlopeMatrix_sub_eq (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {P A B : EuclideanSpace ℝ (Fin 2)} (hA : A ≠ P) (hB : B ≠ P)
    (hdet : (secantIncrementMatrix P A B).det ≠ 0) (J : Matrix (Fin 1) (Fin 2) ℝ) :
    secantSlopeMatrix f P A B - J =
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then (f A - f P - jacobianCLM J (A - P)) / ‖A - P‖
        else (f B - f P - jacobianCLM J (B - P)) / ‖B - P‖) *
      (normalizedIncrementMatrix P A B)⁻¹ := by
  have hJ : J = J * secantIncrementMatrix P A B * (secantIncrementMatrix P A B)⁻¹ :=
    (Matrix.mul_nonsing_inv_cancel_right (A := secantIncrementMatrix P A B)
      J (isUnit_iff_ne_zero.mpr hdet)).symm
  rw [secantSlopeMatrix_def]
  nth_rw 1 [hJ]
  rw [← Matrix.sub_mul,
    secantIncrementMatrix_inv_eq_diagonal_mul_normalized_inv hA hB hdet, ← Matrix.mul_assoc]
  refine congr_arg (· * (normalizedIncrementMatrix P A B)⁻¹) ?_
  ext i j
  fin_cases i
  fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one, zero_ne_one, not_false_eq_true,
      one_ne_zero, mul_zero, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, secantValueRow_apply_zero, secantValueRow_apply_one,
      secantIncrementMatrix_apply_zero, secantIncrementMatrix_apply_one, Matrix.of_apply,
      ↓reduceIte, jacobianCLM_apply, PiLp.sub_apply, div_eq_mul_inv]

/-- Entrywise error bound between the secant slope matrix and a Jacobian matrix $J$ when
$\sin \angle(A - P, B - P) \ge p > 0$. -/
theorem abs_secantSlopeMatrix_sub_entry_le (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {P A B : EuclideanSpace ℝ (Fin 2)} {p : ℝ}
    (hp : 0 < p) (hA : A ≠ P) (hB : B ≠ P)
    (hsin : p ≤ Real.sin (angle (A - P) (B - P)))
    (J : Matrix (Fin 1) (Fin 2) ℝ) (j : Fin 2) :
    |(secantSlopeMatrix f P A B - J) 0 j| ≤
      p⁻¹ * (|f A - f P - jacobianCLM J (A - P)| / ‖A - P‖ +
        |f B - f P - jacobianCLM J (B - P)| / ‖B - P‖) := by
  have hdet := det_secantIncrementMatrix_ne_zero hp hA hB hsin
  rw [secantSlopeMatrix_sub_eq f hA hB hdet J, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero]
  have h0 := abs_normalizedIncrementMatrix_inv_entry_le hp hA hB hsin 0 j
  have h1 := abs_normalizedIncrementMatrix_inv_entry_le hp hA hB hsin 1 j
  calc
    |(f A - f P - jacobianCLM J (A - P)) / ‖A - P‖ * (normalizedIncrementMatrix P A B)⁻¹ 0 j +
        (f B - f P - jacobianCLM J (B - P)) / ‖B - P‖ *
          (normalizedIncrementMatrix P A B)⁻¹ 1 j|
      ≤ |(f A - f P - jacobianCLM J (A - P)) / ‖A - P‖ *
          (normalizedIncrementMatrix P A B)⁻¹ 0 j| +
          |(f B - f P - jacobianCLM J (B - P)) / ‖B - P‖ *
            (normalizedIncrementMatrix P A B)⁻¹ 1 j| :=
        abs_add_le _ _
    _ = |f A - f P - jacobianCLM J (A - P)| / ‖A - P‖ *
          |(normalizedIncrementMatrix P A B)⁻¹ 0 j| +
        |f B - f P - jacobianCLM J (B - P)| / ‖B - P‖ *
          |(normalizedIncrementMatrix P A B)⁻¹ 1 j| := by
        simp [abs_mul, abs_div, abs_of_nonneg (norm_nonneg _)]
    _ ≤ |f A - f P - jacobianCLM J (A - P)| / ‖A - P‖ * p⁻¹ +
          |f B - f P - jacobianCLM J (B - P)| / ‖B - P‖ * p⁻¹ := by
        gcongr
    _ = p⁻¹ * (|f A - f P - jacobianCLM J (A - P)| / ‖A - P‖ +
          |f B - f P - jacobianCLM J (B - P)| / ‖B - P‖) := by
        ring

end

end Papers.arxiv_2502_10484
