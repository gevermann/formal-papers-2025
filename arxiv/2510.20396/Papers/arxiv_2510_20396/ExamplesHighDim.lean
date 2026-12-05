module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Handan Oztekin, "A review on
   the Vn-slant helices in lightlike cone Qn+1 En+2", arXiv:2510.20396,
   https://arxiv.org/abs/2510.20396. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20396.HarmonicCurvatureODE
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit $n = 4$ $V_4$-Slant Helix in $\mathbb{Q}^5 \subset E_1^6$

This module constructs an explicit unit-speed lightlike-cone Frenet curve `exampleCurve4` on
$I = \mathbb{R}$ in $\mathbb{Q}^5 \subset E_1^6$ ($n = 4$) with constant nonzero cone curvatures
$\kappa = (3/2, -2, -4, 2)$ and constant nonzero cone torsions $\tau = (2, 2, 2)$, together with
the unit spacelike axis $W = (0, 0, 0, 0, 1, 0)$ ($\eta_5 = 2/3$). This establishes joint
non-vacuity of all higher-dimensional ($n \ge 3$ and $n \ge 4$) theorems in the formalization.

## Main declarations

* `example4X`, `example4V1`, `example4V2`, `example4V3`, `example4V4`, `example4Y`: explicit
  asymptotic orthonormal moving frame along the $n = 4$ curve in $E_1^6$.
* `exampleCurve4`: `LightlikeConeFrenetCurve 4 Set.univ` with $\kappa = (3/2, -2, -4, 2)$ and
  $\tau = (2, 2, 2)$.
* `example4Axis`, `exampleSlantHelix4`, `exampleCurve4_isVnSlantHelix`: $V_4$-slant helix
  witness on `exampleCurve4`.
* `exampleCurve4_deriv_V_mid_witness`, `exampleCurve4_deriv_frameCoeff_mid_witness`,
  `exampleCurve4_frameCoeff_mid_integral_witness`,
  `exampleSlantHelix4_harmonicCurv_recurrence_witness`,
  `exampleSlantHelix4_deriv_harmonicCurv_mid_witness`,
  `exampleSlantHelix4_normalizedHarmonicCurv_mid_integral_witness`: concrete non-vacuity
  instantiation witnesses for all $n \ge 3$ and $n \ge 4$ theorems.
-/

public section

namespace Papers.arxiv_2510_20396

open Real

/-! ### 1. Explicit $n = 4$ Frame Vector Fields in $E_1^6$ -/

/-- Explicit lightlike-cone curve $x : \mathbb{R} \to \mathbb{Q}^5 \subset E_1^6$ ($n = 4$). -/
noncomputable def example4X (s : ℝ) : Fin 6 → ℝ :=
  ![16 / 27 * s ^ 2 + sin (3 * s) / 9 - 4 / 243 * cos (3 * s) + 4 / 243,
    16 / 27 * s ^ 2 - 2 / 3 * s - 4 / 243 * cos (3 * s) + 4 / 243,
    37 / 27 * s ^ 2 - 4 / 3 * s + 2 / 9 * sin (3 * s) + 125 / 972 * cos (3 * s) + 1333 / 972,
    -(4 / 9) * s ^ 2 - 8 / 81 * cos (3 * s) + 8 / 81, 2 / 3 * s,
    -(5 / 3) * s ^ 2 + 4 / 3 * s - 2 / 9 * sin (3 * s) - 13 / 108 * cos (3 * s) - 149 / 108]

theorem example4X_def (s : ℝ) : example4X s =
    ![16 / 27 * s ^ 2 + sin (3 * s) / 9 - 4 / 243 * cos (3 * s) + 4 / 243,
      16 / 27 * s ^ 2 - 2 / 3 * s - 4 / 243 * cos (3 * s) + 4 / 243,
      37 / 27 * s ^ 2 - 4 / 3 * s + 2 / 9 * sin (3 * s) + 125 / 972 * cos (3 * s) + 1333 / 972,
      -(4 / 9) * s ^ 2 - 8 / 81 * cos (3 * s) + 8 / 81, 2 / 3 * s,
      -(5 / 3) * s ^ 2 + 4 / 3 * s - 2 / 9 * sin (3 * s) - 13 / 108 * cos (3 * s) - 149 / 108] :=
  by rfl

/-- First spacelike frame vector $V_1(s) = x'(s)$ along `example4X`. -/
noncomputable def example4V1 (s : ℝ) : Fin 6 → ℝ :=
  ![32 / 27 * s + 4 / 81 * sin (3 * s) + 1 / 3 * cos (3 * s),
    32 / 27 * s + 4 / 81 * sin (3 * s) - 2 / 3,
    74 / 27 * s - 125 / 324 * sin (3 * s) + 2 / 3 * cos (3 * s) - 4 / 3,
    -(8 / 9) * s + 8 / 27 * sin (3 * s), 2 / 3,
    -(10 / 3) * s + 13 / 36 * sin (3 * s) - 2 / 3 * cos (3 * s) + 4 / 3]

theorem example4V1_def (s : ℝ) : example4V1 s =
    ![32 / 27 * s + 4 / 81 * sin (3 * s) + 1 / 3 * cos (3 * s),
      32 / 27 * s + 4 / 81 * sin (3 * s) - 2 / 3,
      74 / 27 * s - 125 / 324 * sin (3 * s) + 2 / 3 * cos (3 * s) - 4 / 3,
      -(8 / 9) * s + 8 / 27 * sin (3 * s), 2 / 3,
      -(10 / 3) * s + 13 / 36 * sin (3 * s) - 2 / 3 * cos (3 * s) + 4 / 3] := by rfl

/-- Second spacelike frame vector $V_2(s)$ along `example4X`. -/
noncomputable def example4V2 (s : ℝ) : Fin 6 → ℝ :=
  ![-(32 / 27) * s ^ 2 - 8 / 27 * s - 10 / 81 * sin (3 * s) + 170 / 243 * cos (3 * s) - 8 / 243,
    -(32 / 27) * s ^ 2 + 28 / 27 * s + 8 / 81 * sin (3 * s) + 8 / 243 * cos (3 * s) + 154 / 243,
    -(74 / 27) * s ^ 2 + 107 / 54 * s - 197 / 162 * sin (3 * s) + 523 / 486 * cos (3 * s) -
      685 / 486,
    8 / 9 * s ^ 2 + 2 / 9 * s + 16 / 27 * sin (3 * s) + 16 / 81 * cos (3 * s) - 16 / 81,
    1 / 3 - 4 / 3 * s,
    10 / 3 * s ^ 2 - 11 / 6 * s + 7 / 6 * sin (3 * s) - 59 / 54 * cos (3 * s) + 77 / 54]

theorem example4V2_def (s : ℝ) : example4V2 s =
    ![-(32 / 27) * s ^ 2 - 8 / 27 * s - 10 / 81 * sin (3 * s) + 170 / 243 * cos (3 * s) - 8 / 243,
      -(32 / 27) * s ^ 2 + 28 / 27 * s + 8 / 81 * sin (3 * s) + 8 / 243 * cos (3 * s) + 154 / 243,
      -(74 / 27) * s ^ 2 + 107 / 54 * s - 197 / 162 * sin (3 * s) + 523 / 486 * cos (3 * s) -
        685 / 486,
      8 / 9 * s ^ 2 + 2 / 9 * s + 16 / 27 * sin (3 * s) + 16 / 81 * cos (3 * s) - 16 / 81,
      1 / 3 - 4 / 3 * s,
      10 / 3 * s ^ 2 - 11 / 6 * s + 7 / 6 * sin (3 * s) - 59 / 54 * cos (3 * s) + 77 / 54] :=
  by rfl

/-- Third spacelike frame vector $V_3(s)$ along `example4X`. -/
noncomputable def example4V3 (s : ℝ) : Fin 6 → ℝ :=
  ![16 / 27 * s ^ 2 - 8 / 9 * sin (3 * s) + 32 / 243 * cos (3 * s) - 32 / 243,
    16 / 27 * s ^ 2 - 2 / 3 * s + 32 / 243 * cos (3 * s) - 32 / 243,
    37 / 27 * s ^ 2 - 4 / 3 * s - 16 / 9 * sin (3 * s) - 250 / 243 * cos (3 * s) + 250 / 243,
    -(4 / 9) * s ^ 2 + 64 / 81 * cos (3 * s) + 17 / 81, 2 / 3 * s,
    -(5 / 3) * s ^ 2 + 4 / 3 * s + 16 / 9 * sin (3 * s) + 26 / 27 * cos (3 * s) - 26 / 27]

theorem example4V3_def (s : ℝ) : example4V3 s =
    ![16 / 27 * s ^ 2 - 8 / 9 * sin (3 * s) + 32 / 243 * cos (3 * s) - 32 / 243,
      16 / 27 * s ^ 2 - 2 / 3 * s + 32 / 243 * cos (3 * s) - 32 / 243,
      37 / 27 * s ^ 2 - 4 / 3 * s - 16 / 9 * sin (3 * s) - 250 / 243 * cos (3 * s) + 250 / 243,
      -(4 / 9) * s ^ 2 + 64 / 81 * cos (3 * s) + 17 / 81, 2 / 3 * s,
      -(5 / 3) * s ^ 2 + 4 / 3 * s + 16 / 9 * sin (3 * s) + 26 / 27 * cos (3 * s) - 26 / 27] :=
  by rfl

/-- Fourth spacelike frame vector $V_4(s)$ along `example4X`. -/
noncomputable def example4V4 (s : ℝ) : Fin 6 → ℝ :=
  ![8 / 27 * s - 8 / 81 * sin (3 * s) - 2 / 3 * cos (3 * s),
    8 / 27 * s - 8 / 81 * sin (3 * s) + 1 / 3,
    37 / 54 * s + 125 / 162 * sin (3 * s) - 4 / 3 * cos (3 * s) + 2 / 3,
    -(2 / 9) * s - 16 / 27 * sin (3 * s), 2 / 3,
    -(5 / 6) * s - 13 / 18 * sin (3 * s) + 4 / 3 * cos (3 * s) - 2 / 3]

theorem example4V4_def (s : ℝ) : example4V4 s =
    ![8 / 27 * s - 8 / 81 * sin (3 * s) - 2 / 3 * cos (3 * s),
      8 / 27 * s - 8 / 81 * sin (3 * s) + 1 / 3,
      37 / 54 * s + 125 / 162 * sin (3 * s) - 4 / 3 * cos (3 * s) + 2 / 3,
      -(2 / 9) * s - 16 / 27 * sin (3 * s), 2 / 3,
      -(5 / 6) * s - 13 / 18 * sin (3 * s) + 4 / 3 * cos (3 * s) - 2 / 3] := by rfl

/-- Transversal null frame vector $y(s)$ along `example4X`. -/
noncomputable def example4Y (s : ℝ) : Fin 6 → ℝ :=
  ![-(40 / 27) * s ^ 2 - 16 / 27 * s + 149 / 162 * sin (3 * s) + 298 / 243 * cos (3 * s) -
      298 / 243,
    -(40 / 27) * s ^ 2 + 29 / 27 * s + 16 / 81 * sin (3 * s) - 26 / 243 * cos (3 * s) + 26 / 243,
    -(185 / 54) * s ^ 2 + 53 / 27 * s - 8 / 81 * sin (3 * s) + 6809 / 1944 * cos (3 * s) -
      6809 / 1944,
    10 / 9 * s ^ 2 + 4 / 9 * s + 32 / 27 * sin (3 * s) - 52 / 81 * cos (3 * s) + 52 / 81,
    2 / 3 - 5 / 3 * s,
    25 / 6 * s ^ 2 - 5 / 3 * s - 745 / 216 * cos (3 * s) + 889 / 216]

theorem example4Y_def (s : ℝ) : example4Y s =
    ![-(40 / 27) * s ^ 2 - 16 / 27 * s + 149 / 162 * sin (3 * s) + 298 / 243 * cos (3 * s) -
        298 / 243,
      -(40 / 27) * s ^ 2 + 29 / 27 * s + 16 / 81 * sin (3 * s) - 26 / 243 * cos (3 * s) + 26 / 243,
      -(185 / 54) * s ^ 2 + 53 / 27 * s - 8 / 81 * sin (3 * s) + 6809 / 1944 * cos (3 * s) -
        6809 / 1944,
      10 / 9 * s ^ 2 + 4 / 9 * s + 32 / 27 * sin (3 * s) - 52 / 81 * cos (3 * s) + 52 / 81,
      2 / 3 - 5 / 3 * s,
      25 / 6 * s ^ 2 - 5 / 3 * s - 745 / 216 * cos (3 * s) + 889 / 216] := by rfl

/-! ### 2. Lorentzian Inner-Product Verification in $E_1^6$ -/

/-- Coordinate expansion of the Lorentzian inner product on $E_1^6$. -/
theorem lorentzInner_six (u v : Fin 6 → ℝ) :
    lorentzInner 4 u v =
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 - u 5 * v 5 := by
  rw [lorentzInner_apply, Fin.sum_univ_five]; rfl

private lemma ex4_x_null (s : ℝ) : lorentzInner 4 (example4X s) (example4X s) = 0 := by
  rw [lorentzInner_six]; simp only [example4X_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_y_null (s : ℝ) : lorentzInner 4 (example4Y s) (example4Y s) = 0 := by
  rw [lorentzInner_six]; simp only [example4Y_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_x_y (s : ℝ) : lorentzInner 4 (example4X s) (example4Y s) = 1 := by
  rw [lorentzInner_six]; simp only [example4X_def, example4Y_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_x_V1 (s : ℝ) : lorentzInner 4 (example4X s) (example4V1 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4X_def, example4V1_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf
private lemma ex4_x_V2 (s : ℝ) : lorentzInner 4 (example4X s) (example4V2 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4X_def, example4V2_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_x_V3 (s : ℝ) : lorentzInner 4 (example4X s) (example4V3 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4X_def, example4V3_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_x_V4 (s : ℝ) : lorentzInner 4 (example4X s) (example4V4 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4X_def, example4V4_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf
private lemma ex4_y_V1 (s : ℝ) : lorentzInner 4 (example4Y s) (example4V1 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4Y_def, example4V1_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_y_V2 (s : ℝ) : lorentzInner 4 (example4Y s) (example4V2 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4Y_def, example4V2_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_y_V3 (s : ℝ) : lorentzInner 4 (example4Y s) (example4V3 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4Y_def, example4V3_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_y_V4 (s : ℝ) : lorentzInner 4 (example4Y s) (example4V4 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4Y_def, example4V4_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_V1_V1 (s : ℝ) : lorentzInner 4 (example4V1 s) (example4V1 s) = 1 := by
  rw [lorentzInner_six]; simp only [example4V1_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_V1_V2 (s : ℝ) : lorentzInner 4 (example4V1 s) (example4V2 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4V1_def, example4V2_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_V1_V3 (s : ℝ) : lorentzInner 4 (example4V1 s) (example4V3 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4V1_def, example4V3_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf
private lemma ex4_V1_V4 (s : ℝ) : lorentzInner 4 (example4V1 s) (example4V4 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4V1_def, example4V4_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_V2_V2 (s : ℝ) : lorentzInner 4 (example4V2 s) (example4V2 s) = 1 := by
  rw [lorentzInner_six]; simp only [example4V2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_V2_V3 (s : ℝ) : lorentzInner 4 (example4V2 s) (example4V3 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4V2_def, example4V3_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_V2_V4 (s : ℝ) : lorentzInner 4 (example4V2 s) (example4V4 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4V2_def, example4V4_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_V3_V3 (s : ℝ) : lorentzInner 4 (example4V3 s) (example4V3 s) = 1 := by
  rw [lorentzInner_six]; simp only [example4V3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring
private lemma ex4_V3_V4 (s : ℝ) : lorentzInner 4 (example4V3 s) (example4V4 s) = 0 := by
  rw [lorentzInner_six]; simp only [example4V3_def, example4V4_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring_nf
private lemma ex4_V4_V4 (s : ℝ) : lorentzInner 4 (example4V4 s) (example4V4 s) = 1 := by
  rw [lorentzInner_six]; simp only [example4V4_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring_nf; rw [Real.sin_sq]; ring

/-- Asymptotic orthonormal frame $\{x(s), V_1(s), V_2(s), V_3(s), V_4(s), y(s)\}$ along
`example4X` on $\mathbb{R}$. -/
noncomputable def exampleFrame4 (s : ℝ) : AsymptoticOrthoFrame 4 where
  x := example4X s
  y := example4Y s
  V i := match i.1 with
    | 0 => example4V1 s | 1 => example4V2 s | 2 => example4V3 s | _ => example4V4 s
  x_null := ex4_x_null s
  y_null := ex4_y_null s
  x_inner_y := ex4_x_y s
  x_inner_V i := by
    fin_cases i <;>
      [exact ex4_x_V1 s; exact ex4_x_V2 s; exact ex4_x_V3 s; exact ex4_x_V4 s]
  y_inner_V i := by
    fin_cases i <;>
      [exact ex4_y_V1 s; exact ex4_y_V2 s; exact ex4_y_V3 s; exact ex4_y_V4 s]
  V_orthonormal i j := by
    fin_cases i
    · fin_cases j <;> dsimp only <;>
        [exact ex4_V1_V1 s; exact ex4_V1_V2 s; exact ex4_V1_V3 s; exact ex4_V1_V4 s]
    · fin_cases j <;> dsimp only <;>
        [exact (PseudoEuclidean.lorentzInner_comm _ _ _).trans (ex4_V1_V2 s);
         exact ex4_V2_V2 s; exact ex4_V2_V3 s; exact ex4_V2_V4 s]
    · fin_cases j <;> dsimp only <;>
        [exact (PseudoEuclidean.lorentzInner_comm _ _ _).trans (ex4_V1_V3 s);
         exact (PseudoEuclidean.lorentzInner_comm _ _ _).trans (ex4_V2_V3 s);
         exact ex4_V3_V3 s; exact ex4_V3_V4 s]
    · fin_cases j <;> dsimp only <;>
        [exact (PseudoEuclidean.lorentzInner_comm _ _ _).trans (ex4_V1_V4 s);
         exact (PseudoEuclidean.lorentzInner_comm _ _ _).trans (ex4_V2_V4 s);
         exact (PseudoEuclidean.lorentzInner_comm _ _ _).trans (ex4_V3_V4 s);
         exact ex4_V4_V4 s]

theorem exampleFrame4_x (s : ℝ) : (exampleFrame4 s).x = example4X s := by rfl
theorem exampleFrame4_y (s : ℝ) : (exampleFrame4 s).y = example4Y s := by rfl
theorem exampleFrame4_V_zero (s : ℝ) : (exampleFrame4 s).V ⟨0, by omega⟩ = example4V1 s := by rfl
theorem exampleFrame4_V_one (s : ℝ) : (exampleFrame4 s).V ⟨1, by omega⟩ = example4V2 s := by rfl
theorem exampleFrame4_V_two (s : ℝ) : (exampleFrame4 s).V ⟨2, by omega⟩ = example4V3 s := by rfl
theorem exampleFrame4_V_three (s : ℝ) : (exampleFrame4 s).V ⟨3, by omega⟩ = example4V4 s := by rfl

/-! ### 3. Differentiation and `LightlikeConeFrenetCurve 4 Set.univ` -/

private lemma hdPoly {f : ℝ → ℝ} (a b c d e : ℝ) {f' s : ℝ}
    (hf : ∀ t, f t - (a * t ^ 2 + b * t + c * sin (3 * t) + d * cos (3 * t) + e) = 0)
    (hf' : f' - (2 * a * s + b + 3 * c * cos (3 * s) - 3 * d * sin (3 * s)) = 0) :
    HasDerivAt f f' s := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s :=
    ((hid.mul hid).congr_of_eventuallyEq (Filter.Eventually.of_forall sq)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t ↦ a * t ^ 2 + b * t) (2 * a * s + b) s :=
    ((hsq.const_mul a).add (hid.const_mul b)).congr_deriv (by ring)
  have hsin : HasDerivAt (fun t ↦ c * sin (3 * t)) (3 * c * cos (3 * s)) s :=
    (((Real.hasDerivAt_sin (3 * s)).comp s (hid.const_mul 3)).const_mul c).congr_deriv (by ring)
  have hcos : HasDerivAt (fun t ↦ d * cos (3 * t)) (-(3 * d * sin (3 * s))) s :=
    (((Real.hasDerivAt_cos (3 * s)).comp s (hid.const_mul 3)).const_mul d).congr_deriv (by ring)
  have htot := ((h1.add hsin).add hcos).add (hasDerivAt_const s e)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · exact sub_eq_zero.mp (hf t)
  · rw [sub_eq_zero.mp hf']; ring

private lemma vec6_0 {a b c d e f : ℝ} : ![a, b, c, d, e, f] ⟨0, by omega⟩ = a := rfl
private lemma vec6_1 {a b c d e f : ℝ} : ![a, b, c, d, e, f] ⟨1, by omega⟩ = b := rfl
private lemma vec6_2 {a b c d e f : ℝ} : ![a, b, c, d, e, f] ⟨2, by omega⟩ = c := rfl
private lemma vec6_3 {a b c d e f : ℝ} : ![a, b, c, d, e, f] ⟨3, by omega⟩ = d := rfl
private lemma vec6_4 {a b c d e f : ℝ} : ![a, b, c, d, e, f] ⟨4, by omega⟩ = e := rfl
private lemma vec6_5 {a b c d e f : ℝ} : ![a, b, c, d, e, f] ⟨5, by omega⟩ = f := rfl

private lemma hasDerivAt_example4X (s : ℝ) : HasDerivAt example4X (example4V1 s) s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hdPoly (16/27) 0 (1/9) (-(4/243)) (4/243)
      (fun _ ↦ by rw [example4X_def, vec6_0]; ring) (by rw [example4V1_def, vec6_0]; ring)
  · exact hdPoly (16/27) (-(2/3)) 0 (-(4/243)) (4/243)
      (fun _ ↦ by rw [example4X_def, vec6_1]; ring) (by rw [example4V1_def, vec6_1]; ring)
  · exact hdPoly (37/27) (-(4/3)) (2/9) (125/972) (1333/972)
      (fun _ ↦ by rw [example4X_def, vec6_2]; ring) (by rw [example4V1_def, vec6_2]; ring)
  · exact hdPoly (-(4/9)) 0 0 (-(8/81)) (8/81)
      (fun _ ↦ by rw [example4X_def, vec6_3]; ring) (by rw [example4V1_def, vec6_3]; ring)
  · exact hdPoly 0 (2/3) 0 0 0
      (fun _ ↦ by rw [example4X_def, vec6_4]; ring) (by rw [example4V1_def, vec6_4]; ring)
  · exact hdPoly (-(5/3)) (4/3) (-(2/9)) (-(13/108)) (-(149/108))
      (fun _ ↦ by rw [example4X_def, vec6_5]; ring) (by rw [example4V1_def, vec6_5]; ring)

private lemma hasDerivAt_example4V1 (s : ℝ) :
    HasDerivAt example4V1 ((3 / 2 : ℝ) • example4X s - example4Y s + (2 : ℝ) • example4V2 s) s := by
  rw [hasDerivAt_pi]; intro i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · exact hdPoly 0 (32/27) (4/81) (1/3) 0 (fun _ ↦ by simp only [example4V1_def, vec6_0]; ring)
      (by simp only [example4X_def, example4Y_def, example4V2_def, vec6_0]; ring)
  · exact hdPoly 0 (32/27) (4/81) 0 (-(2/3)) (fun _ ↦ by simp only [example4V1_def, vec6_1]; ring)
      (by simp only [example4X_def, example4Y_def, example4V2_def, vec6_1]; ring)
  · exact hdPoly 0 (74/27) (-(125/324)) (2/3) (-(4/3))
      (fun _ ↦ by simp only [example4V1_def, vec6_2]; ring)
      (by simp only [example4X_def, example4Y_def, example4V2_def, vec6_2]; ring)
  · exact hdPoly 0 (-(8/9)) (8/27) 0 0 (fun _ ↦ by simp only [example4V1_def, vec6_3]; ring)
      (by simp only [example4X_def, example4Y_def, example4V2_def, vec6_3]; ring)
  · exact hdPoly 0 0 0 0 (2/3) (fun _ ↦ by simp only [example4V1_def, vec6_4]; ring)
      (by simp only [example4X_def, example4Y_def, example4V2_def, vec6_4]; ring)
  · exact hdPoly 0 (-(10/3)) (13/36) (-(2/3)) (4/3)
      (fun _ ↦ by simp only [example4V1_def, vec6_5]; ring)
      (by simp only [example4X_def, example4Y_def, example4V2_def, vec6_5]; ring)

private lemma hasDerivAt_example4V2 (s : ℝ) :
    HasDerivAt example4V2
      ((-2 : ℝ) • example4X s - (2 : ℝ) • example4V1 s + (2 : ℝ) • example4V3 s) s := by
  rw [hasDerivAt_pi]; intro i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · exact hdPoly (-(32/27)) (-(8/27)) (-(10/81)) (170/243) (-(8/243))
      (fun _ ↦ by simp only [example4V2_def, vec6_0]; ring)
      (by simp only [example4X_def, example4V1_def, example4V3_def, vec6_0]; ring)
  · exact hdPoly (-(32/27)) (28/27) (8/81) (8/243) (154/243)
      (fun _ ↦ by simp only [example4V2_def, vec6_1]; ring)
      (by simp only [example4X_def, example4V1_def, example4V3_def, vec6_1]; ring)
  · exact hdPoly (-(74/27)) (107/54) (-(197/162)) (523/486) (-(685/486))
      (fun _ ↦ by simp only [example4V2_def, vec6_2]; ring)
      (by simp only [example4X_def, example4V1_def, example4V3_def, vec6_2]; ring)
  · exact hdPoly (8/9) (2/9) (16/27) (16/81) (-(16/81))
      (fun _ ↦ by simp only [example4V2_def, vec6_3]; ring)
      (by simp only [example4X_def, example4V1_def, example4V3_def, vec6_3]; ring)
  · exact hdPoly 0 (-(4/3)) 0 0 (1/3) (fun _ ↦ by simp only [example4V2_def, vec6_4]; ring)
      (by simp only [example4X_def, example4V1_def, example4V3_def, vec6_4]; ring)
  · exact hdPoly (10/3) (-(11/6)) (7/6) (-(59/54)) (77/54)
      (fun _ ↦ by simp only [example4V2_def, vec6_5]; ring)
      (by simp only [example4X_def, example4V1_def, example4V3_def, vec6_5]; ring)

private lemma hasDerivAt_example4V3 (s : ℝ) :
    HasDerivAt example4V3
      ((-4 : ℝ) • example4X s - (2 : ℝ) • example4V2 s + (2 : ℝ) • example4V4 s) s := by
  rw [hasDerivAt_pi]; intro i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · exact hdPoly (16/27) 0 (-(8/9)) (32/243) (-(32/243))
      (fun _ ↦ by simp only [example4V3_def, vec6_0]; ring)
      (by simp only [example4X_def, example4V2_def, example4V4_def, vec6_0]; ring)
  · exact hdPoly (16/27) (-(2/3)) 0 (32/243) (-(32/243))
      (fun _ ↦ by simp only [example4V3_def, vec6_1]; ring)
      (by simp only [example4X_def, example4V2_def, example4V4_def, vec6_1]; ring)
  · exact hdPoly (37/27) (-(4/3)) (-(16/9)) (-(250/243)) (250/243)
      (fun _ ↦ by simp only [example4V3_def, vec6_2]; ring)
      (by simp only [example4X_def, example4V2_def, example4V4_def, vec6_2]; ring)
  · exact hdPoly (-(4/9)) 0 0 (64/81) (17/81) (fun _ ↦ by simp only [example4V3_def, vec6_3]; ring)
      (by simp only [example4X_def, example4V2_def, example4V4_def, vec6_3]; ring)
  · exact hdPoly 0 (2/3) 0 0 0 (fun _ ↦ by simp only [example4V3_def, vec6_4]; ring)
      (by simp only [example4X_def, example4V2_def, example4V4_def, vec6_4]; ring)
  · exact hdPoly (-(5/3)) (4/3) (16/9) (26/27) (-(26/27))
      (fun _ ↦ by simp only [example4V3_def, vec6_5]; ring)
      (by simp only [example4X_def, example4V2_def, example4V4_def, vec6_5]; ring)

private lemma hasDerivAt_example4V4 (s : ℝ) :
    HasDerivAt example4V4 ((2 : ℝ) • example4X s - (2 : ℝ) • example4V3 s) s := by
  rw [hasDerivAt_pi]; intro i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · exact hdPoly 0 (8/27) (-(8/81)) (-(2/3)) 0
      (fun _ ↦ by simp only [example4V4_def, vec6_0]; ring)
      (by simp only [example4X_def, example4V3_def, vec6_0]; ring)
  · exact hdPoly 0 (8/27) (-(8/81)) 0 (1/3) (fun _ ↦ by simp only [example4V4_def, vec6_1]; ring)
      (by simp only [example4X_def, example4V3_def, vec6_1]; ring)
  · exact hdPoly 0 (37/54) (125/162) (-(4/3)) (2/3)
      (fun _ ↦ by simp only [example4V4_def, vec6_2]; ring)
      (by simp only [example4X_def, example4V3_def, vec6_2]; ring)
  · exact hdPoly 0 (-(2/9)) (-(16/27)) 0 0 (fun _ ↦ by simp only [example4V4_def, vec6_3]; ring)
      (by simp only [example4X_def, example4V3_def, vec6_3]; ring)
  · exact hdPoly 0 0 0 0 (2/3) (fun _ ↦ by simp only [example4V4_def, vec6_4]; ring)
      (by simp only [example4X_def, example4V3_def, vec6_4]; ring)
  · exact hdPoly 0 (-(5/6)) (-(13/18)) (4/3) (-(2/3))
      (fun _ ↦ by simp only [example4V4_def, vec6_5]; ring)
      (by simp only [example4X_def, example4V3_def, vec6_5]; ring)

private lemma hasDerivAt_example4Y (s : ℝ) :
    HasDerivAt example4Y
      (-((3 / 2 : ℝ) • example4V1 s + (-2 : ℝ) • example4V2 s +
        (-4 : ℝ) • example4V3 s + (2 : ℝ) • example4V4 s)) s := by
  rw [hasDerivAt_pi]; intro i
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · exact hdPoly (-(40/27)) (-(16/27)) (149/162) (298/243) (-(298/243))
      (fun _ ↦ by simp only [example4Y_def, vec6_0]; ring)
      (by simp only [example4V1_def, example4V2_def, example4V3_def, example4V4_def, vec6_0]; ring)
  · exact hdPoly (-(40/27)) (29/27) (16/81) (-(26/243)) (26/243)
      (fun _ ↦ by simp only [example4Y_def, vec6_1]; ring)
      (by simp only [example4V1_def, example4V2_def, example4V3_def, example4V4_def, vec6_1]; ring)
  · exact hdPoly (-(185/54)) (53/27) (-(8/81)) (6809/1944) (-(6809/1944))
      (fun _ ↦ by simp only [example4Y_def, vec6_2]; ring)
      (by simp only [example4V1_def, example4V2_def, example4V3_def, example4V4_def, vec6_2]; ring)
  · exact hdPoly (10/9) (4/9) (32/27) (-(52/81)) (52/81)
      (fun _ ↦ by simp only [example4Y_def, vec6_3]; ring)
      (by simp only [example4V1_def, example4V2_def, example4V3_def, example4V4_def, vec6_3]; ring)
  · exact hdPoly 0 (-(5/3)) 0 0 (2/3) (fun _ ↦ by simp only [example4Y_def, vec6_4]; ring)
      (by simp only [example4V1_def, example4V2_def, example4V3_def, example4V4_def, vec6_4]; ring)
  · exact hdPoly (25/6) (-(5/3)) 0 (-(745/216)) (889/216)
      (fun _ ↦ by simp only [example4Y_def, vec6_5]; ring)
      (by simp only [example4V1_def, example4V2_def, example4V3_def, example4V4_def, vec6_5]; ring)

private lemma fn4X : (fun t ↦ (exampleFrame4 t).x) = example4X := funext exampleFrame4_x
private lemma fn4Y : (fun t ↦ (exampleFrame4 t).y) = example4Y := funext exampleFrame4_y
private lemma fn4V0 : (fun t ↦ (exampleFrame4 t).V ⟨0, by omega⟩) = example4V1 :=
  funext exampleFrame4_V_zero
private lemma fn4V1 : (fun t ↦ (exampleFrame4 t).V ⟨1, by omega⟩) = example4V2 :=
  funext exampleFrame4_V_one
private lemma fn4V2 : (fun t ↦ (exampleFrame4 t).V ⟨2, by omega⟩) = example4V3 :=
  funext exampleFrame4_V_two
private lemma fn4V3 : (fun t ↦ (exampleFrame4 t).V ⟨3, by omega⟩) = example4V4 :=
  funext exampleFrame4_V_three

/-- Explicit $n = 4$ unit-speed lightlike-cone Frenet curve on $\mathbb{R}$ in
$\mathbb{Q}^5 \subset E_1^6$ with constant curvatures $\kappa = (3/2, -2, -4, 2)$ and constant
torsions $\tau = (2, 2, 2)$. -/
noncomputable def exampleCurve4 : LightlikeConeFrenetCurve 4 Set.univ where
  dim_ge_two := by omega
  frame := exampleFrame4
  κ i _ := match i.1 with | 0 => 3 / 2 | 1 => -2 | 2 => -4 | _ => 2
  τ _ _ := 2
  x_diff s _ := by rw [fn4X]; exact (hasDerivAt_example4X s).differentiableAt
  y_diff s _ := by rw [fn4Y]; exact (hasDerivAt_example4Y s).differentiableAt
  V_diff i s _ := by
    fin_cases i
    · rw [fn4V0]; exact (hasDerivAt_example4V1 s).differentiableAt
    · rw [fn4V1]; exact (hasDerivAt_example4V2 s).differentiableAt
    · rw [fn4V2]; exact (hasDerivAt_example4V3 s).differentiableAt
    · rw [fn4V3]; exact (hasDerivAt_example4V4 s).differentiableAt
  deriv_x s _ := by rw [fn4X, exampleFrame4_V_zero]; exact (hasDerivAt_example4X s).deriv
  deriv_V_first s _ := by
    rw [fn4V0, exampleFrame4_x, exampleFrame4_y, exampleFrame4_V_one]
    exact (hasDerivAt_example4V1 s).deriv
  deriv_V_mid i hi1 hi2 s _ := by
    have hi : i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl
    · rw [fn4V1, exampleFrame4_x, exampleFrame4_V_zero, exampleFrame4_V_two]
      exact (hasDerivAt_example4V2 s).deriv
    · rw [fn4V2, exampleFrame4_x, exampleFrame4_V_one, exampleFrame4_V_three]
      exact (hasDerivAt_example4V3 s).deriv
  deriv_V_last s _ := by
    have h3 : (⟨4 - 1, by omega⟩ : Fin 4) = ⟨3, by omega⟩ := rfl
    have h2 : (⟨4 - 2, by omega⟩ : Fin 4) = ⟨2, by omega⟩ := rfl
    rw [h3, h2, fn4V3, exampleFrame4_x, exampleFrame4_V_two]
    exact (hasDerivAt_example4V4 s).deriv
  deriv_y s _ := by
    rw [fn4Y, (hasDerivAt_example4Y s).deriv, Fin.sum_univ_four]; rfl

theorem exampleCurve4_x (s : ℝ) : exampleCurve4.x s = example4X s := by rfl
theorem exampleCurve4_y (s : ℝ) : exampleCurve4.y s = example4Y s := by rfl
theorem exampleCurve4_V_zero (s : ℝ) : exampleCurve4.V ⟨0, by omega⟩ s = example4V1 s := by rfl
theorem exampleCurve4_V_one (s : ℝ) : exampleCurve4.V ⟨1, by omega⟩ s = example4V2 s := by rfl
theorem exampleCurve4_V_two (s : ℝ) : exampleCurve4.V ⟨2, by omega⟩ s = example4V3 s := by rfl
theorem exampleCurve4_V_three (s : ℝ) : exampleCurve4.V ⟨3, by omega⟩ s = example4V4 s := by rfl
theorem exampleCurve4_κ_zero (s : ℝ) : exampleCurve4.κ ⟨0, by omega⟩ s = 3 / 2 := by rfl
theorem exampleCurve4_κ_one (s : ℝ) : exampleCurve4.κ ⟨1, by omega⟩ s = -2 := by rfl
theorem exampleCurve4_κ_two (s : ℝ) : exampleCurve4.κ ⟨2, by omega⟩ s = -4 := by rfl
theorem exampleCurve4_κ_three (s : ℝ) : exampleCurve4.κ ⟨3, by omega⟩ s = 2 := by rfl
theorem exampleCurve4_τ (j : Fin 3) (s : ℝ) : exampleCurve4.τ j s = 2 := by rfl

/-! ### 4. $V_4$-Slant Helix Witness and Higher-Dimensional Instantiations -/

/-- Unit spacelike axis vector $W = (0, 0, 0, 0, 1, 0) \in E_1^6$. -/
def example4Axis : Fin 6 → ℝ := ![0, 0, 0, 0, 1, 0]

theorem example4Axis_def : example4Axis = ![0, 0, 0, 0, 1, 0] := by rfl

/-- Genuine $V_4$-slant helix witness on `exampleCurve4` with axis `example4Axis` and
$\eta_5 = \langle V_4(s), W \rangle = 2/3$. -/
noncomputable def exampleSlantHelix4 : VnSlantHelix exampleCurve4 where
  hI := isOpen_univ
  W := example4Axis
  η_last := 2 / 3
  κ_ne_zero i _ _ := by
    fin_cases i <;> [rw [exampleCurve4_κ_zero]; rw [exampleCurve4_κ_one];
      rw [exampleCurve4_κ_two]; rw [exampleCurve4_κ_three]] <;> norm_num
  τ_ne_zero j _ _ := by rw [exampleCurve4_τ]; norm_num
  W_unit := by
    change |lorentzInner 4 example4Axis example4Axis| = 1
    rw [lorentzInner_six]; simp [example4Axis_def]
  η_last_ne_zero := by norm_num
  V_last_inner_W s _ := by
    rw [exampleCurve4_V_three, lorentzInner_six]; simp [example4V4_def, example4Axis_def]

theorem exampleSlantHelix4_W : exampleSlantHelix4.W = example4Axis := by rfl
theorem exampleSlantHelix4_η_last : exampleSlantHelix4.η_last = 2 / 3 := by rfl

/-- Non-vacuity witness: `exampleCurve4` satisfies `IsVnSlantHelix`. -/
theorem exampleCurve4_isVnSlantHelix : IsVnSlantHelix exampleCurve4 := by
  rw [isVnSlantHelix_iff]; exact ⟨exampleSlantHelix4⟩

/-- Constant second frame coefficient $\eta_2(s) = \langle V_1(s), W \rangle = 2/3$ along
`exampleSlantHelix4`. -/
theorem exampleSlantHelix4_eta2_eq (s : ℝ) :
    lorentzInner 4 (exampleCurve4.V ⟨0, by omega⟩ s) exampleSlantHelix4.W = 2 / 3 := by
  rw [exampleSlantHelix4_W, exampleCurve4_V_zero, lorentzInner_six]
  simp [example4V1_def, example4Axis_def]

/-- First frame coefficient $\eta_1(1) = \langle W, y(1) \rangle = -1$ along `exampleCurve4`
with axis `example4Axis`. -/
theorem exampleSlantHelix4_eta1_at_one : frameCoeff exampleCurve4 example4Axis 1 1 = -1 := by
  rw [frameCoeff_one, exampleCurve4_y, lorentzInner_six]
  simp [example4Y_def, example4Axis_def]; norm_num

private lemma ex4_eta2_ne_zero (s : ℝ) :
    lorentzInner 4 (exampleCurve4.V ⟨0, by omega⟩ s) exampleSlantHelix4.W ≠ 0 := by
  rw [exampleSlantHelix4_eta2_eq s]; norm_num

private lemma ex4_mu_zero (s : ℝ) : exampleSlantHelix4.harmonicLogDeriv s = 0 :=
  exampleSlantHelix4.harmonicLogDeriv_eq_zero_of_const_eta2 (by norm_num)
    (fun t _ ↦ exampleSlantHelix4_eta2_eq t) (Set.mem_univ s)

/-- Non-vacuity witness for `LightlikeConeFrenetCurve.deriv_V_mid` at $i = 1, 2$ and $s = 1$. -/
theorem exampleCurve4_deriv_V_mid_witness :
    (deriv (fun t ↦ (exampleCurve4.frame t).V ⟨1, by omega⟩) 1 =
      exampleCurve4.κ ⟨1, by omega⟩ 1 • (exampleCurve4.frame 1).x -
        exampleCurve4.τ ⟨0, by omega⟩ 1 • (exampleCurve4.frame 1).V ⟨0, by omega⟩ +
        exampleCurve4.τ ⟨1, by omega⟩ 1 • (exampleCurve4.frame 1).V ⟨2, by omega⟩) ∧
    (deriv (fun t ↦ (exampleCurve4.frame t).V ⟨2, by omega⟩) 1 =
      exampleCurve4.κ ⟨2, by omega⟩ 1 • (exampleCurve4.frame 1).x -
        exampleCurve4.τ ⟨1, by omega⟩ 1 • (exampleCurve4.frame 1).V ⟨1, by omega⟩ +
        exampleCurve4.τ ⟨2, by omega⟩ 1 • (exampleCurve4.frame 1).V ⟨3, by omega⟩) :=
  ⟨exampleCurve4.deriv_V_mid 1 (by omega) (by omega) 1 (Set.mem_univ 1),
    exampleCurve4.deriv_V_mid 2 (by omega) (by omega) 1 (Set.mem_univ 1)⟩

/-- Non-vacuity witness for `deriv_frameCoeff_mid` at $i = 1$ and $s = 1$. -/
theorem exampleCurve4_deriv_frameCoeff_mid_witness :
    deriv (frameCoeff exampleCurve4 example4Axis 3) 1 =
      exampleCurve4.κ ⟨1, by omega⟩ 1 * frameCoeff exampleCurve4 example4Axis 6 1 -
        exampleCurve4.τ ⟨0, by omega⟩ 1 * frameCoeff exampleCurve4 example4Axis 2 1 +
        exampleCurve4.τ ⟨1, by omega⟩ 1 * frameCoeff exampleCurve4 example4Axis 4 1 :=
  deriv_frameCoeff_mid exampleCurve4 example4Axis 1 (by omega) (by omega) (Set.mem_univ 1)

/-- Non-vacuity witness for `frameCoeff_mid_integral` at $i = 1$ on $[0, 1]$. -/
theorem exampleCurve4_frameCoeff_mid_integral_witness :
    (∫ t in (0 : ℝ)..1,
      (exampleCurve4.κ ⟨1, by omega⟩ t * frameCoeff exampleCurve4 example4Axis 6 t -
        exampleCurve4.τ ⟨0, by omega⟩ t * frameCoeff exampleCurve4 example4Axis 2 t +
        exampleCurve4.τ ⟨1, by omega⟩ t * frameCoeff exampleCurve4 example4Axis 4 t)) =
      frameCoeff exampleCurve4 example4Axis 3 1 - frameCoeff exampleCurve4 example4Axis 3 0 := by
  refine frameCoeff_mid_integral exampleCurve4 example4Axis 1 (by omega) (by omega)
    (Set.subset_univ _) ?_
  have heq : (fun t ↦
      exampleCurve4.κ ⟨1, by omega⟩ t * frameCoeff exampleCurve4 example4Axis 6 t -
        exampleCurve4.τ ⟨0, by omega⟩ t * frameCoeff exampleCurve4 example4Axis 2 t +
        exampleCurve4.τ ⟨1, by omega⟩ t * frameCoeff exampleCurve4 example4Axis 4 t) =
      fun _ ↦ -(4 / 3 : ℝ) := by
    ext t
    have h6 : frameCoeff exampleCurve4 example4Axis 6 t = 2 / 3 * t := by
      rw [frameCoeff_last, exampleCurve4_x, lorentzInner_six]
      simp [example4X_def, example4Axis_def]
    have h2 : frameCoeff exampleCurve4 example4Axis 2 t = 2 / 3 := by
      have hv := frameCoeff_V exampleCurve4 example4Axis ⟨0, by omega⟩ t
      rw [zero_add] at hv
      rw [hv, exampleCurve4_V_zero, lorentzInner_six]; simp [example4V1_def, example4Axis_def]
    have h4 : frameCoeff exampleCurve4 example4Axis 4 t = 2 / 3 * t := by
      have hv := frameCoeff_V exampleCurve4 example4Axis ⟨2, by omega⟩ t
      rw [show (2 + 2 : ℕ) = 4 from rfl] at hv
      rw [hv, exampleCurve4_V_two, lorentzInner_six]; simp [example4V3_def, example4Axis_def]
    rw [exampleCurve4_κ_one, exampleCurve4_τ, exampleCurve4_τ, h6, h2, h4]; ring
  rw [heq]; exact continuousOn_const

/-- Non-vacuity witness for `VnSlantHelix.harmonicCurv_recurrence` ($m = 2, 3$),
`VnSlantHelix.axis_eq_harmonicCurv_recurrence` ($i = 0, 1$), and
`VnSlantHelix.axis_eq_harmonicCurv_of_three_le` at $s = 1$. -/
theorem exampleSlantHelix4_harmonicCurv_recurrence_witness :
    (exampleSlantHelix4.harmonicCurv 2 1 =
      (1 / exampleCurve4.τ ⟨0, by omega⟩ 1) *
        (exampleCurve4.τ ⟨1, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 4 1 +
          exampleCurve4.κ ⟨1, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1 -
          deriv (exampleSlantHelix4.harmonicCurv 3) 1 +
          exampleSlantHelix4.harmonicCurv 3 1 *
            (exampleSlantHelix4.harmonicCurv 6 1 -
              exampleCurve4.τ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 3 1 -
              exampleCurve4.κ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1))) ∧
    (exampleSlantHelix4.harmonicCurv 3 1 =
      (1 / exampleCurve4.τ ⟨1, by omega⟩ 1) *
        (exampleCurve4.τ ⟨2, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 5 1 +
          exampleCurve4.κ ⟨2, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1 -
          deriv (exampleSlantHelix4.harmonicCurv 4) 1 +
          exampleSlantHelix4.harmonicCurv 4 1 *
            (exampleSlantHelix4.harmonicCurv 6 1 -
              exampleCurve4.τ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 3 1 -
              exampleCurve4.κ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1))) ∧
    (exampleSlantHelix4.harmonicCurv 2 1 • exampleCurve4.V ⟨0, by omega⟩ 1 =
      ((1 / exampleCurve4.τ ⟨0, by omega⟩ 1) *
        (exampleCurve4.τ ⟨1, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 4 1 +
          exampleCurve4.κ ⟨1, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1 -
          deriv (exampleSlantHelix4.harmonicCurv 3) 1 +
          exampleSlantHelix4.harmonicCurv 3 1 *
            (exampleSlantHelix4.harmonicCurv 6 1 -
              exampleCurve4.τ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 3 1 -
              exampleCurve4.κ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1))) •
        exampleCurve4.V ⟨0, by omega⟩ 1) ∧
    (exampleSlantHelix4.harmonicCurv 3 1 • exampleCurve4.V ⟨1, by omega⟩ 1 =
      ((1 / exampleCurve4.τ ⟨1, by omega⟩ 1) *
        (exampleCurve4.τ ⟨2, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 5 1 +
          exampleCurve4.κ ⟨2, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1 -
          deriv (exampleSlantHelix4.harmonicCurv 4) 1 +
          exampleSlantHelix4.harmonicCurv 4 1 *
            (exampleSlantHelix4.harmonicCurv 6 1 -
              exampleCurve4.τ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 3 1 -
              exampleCurve4.κ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1))) •
        exampleCurve4.V ⟨1, by omega⟩ 1) ∧
    (exampleSlantHelix4.W =
      lorentzInner 4 (exampleCurve4.V ⟨0, by omega⟩ 1) exampleSlantHelix4.W •
        (exampleSlantHelix4.harmonicCurv 6 1 • exampleCurve4.x 1 +
          exampleSlantHelix4.harmonicCurv 1 1 • exampleCurve4.y 1 +
          (∑ i : Fin 2,
            ((1 / exampleCurve4.τ ⟨i.1, by omega⟩ 1) *
              (exampleCurve4.τ ⟨i.1 + 1, by omega⟩ 1 *
                  exampleSlantHelix4.harmonicCurv (i.1 + 4) 1 +
                exampleCurve4.κ ⟨i.1 + 1, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1 -
                deriv (exampleSlantHelix4.harmonicCurv (i.1 + 3)) 1 +
                exampleSlantHelix4.harmonicCurv (i.1 + 3) 1 *
                  (exampleSlantHelix4.harmonicCurv 6 1 -
                    exampleCurve4.τ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 3 1 -
                    exampleCurve4.κ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1))) •
              exampleCurve4.V ⟨i.1, by omega⟩ 1) +
          ((exampleCurve4.κ ⟨3, by omega⟩ 1 / exampleCurve4.τ ⟨2, by omega⟩ 1) *
            exampleSlantHelix4.harmonicCurv 1 1) • exampleCurve4.V ⟨2, by omega⟩ 1 +
          exampleSlantHelix4.harmonicCurv 5 1 • exampleCurve4.V ⟨3, by omega⟩ 1)) :=
  ⟨exampleSlantHelix4.harmonicCurv_recurrence 2 (by omega) (by omega) (Set.mem_univ 1)
      (ex4_eta2_ne_zero 1),
    exampleSlantHelix4.harmonicCurv_recurrence 3 (by omega) (by omega) (Set.mem_univ 1)
      (ex4_eta2_ne_zero 1),
    exampleSlantHelix4.axis_eq_harmonicCurv_recurrence 0 (by omega) (Set.mem_univ 1)
      (ex4_eta2_ne_zero 1),
    exampleSlantHelix4.axis_eq_harmonicCurv_recurrence 1 (by omega) (Set.mem_univ 1)
      (ex4_eta2_ne_zero 1),
    exampleSlantHelix4.axis_eq_harmonicCurv_of_three_le (by omega) (Set.mem_univ 1)
      (ex4_eta2_ne_zero 1)⟩

/-- Non-vacuity witness for `VnSlantHelix.deriv_harmonicCurv_mid` at $i = 1, 2$ and $s = 1$. -/
theorem exampleSlantHelix4_deriv_harmonicCurv_mid_witness :
    (deriv (exampleSlantHelix4.harmonicCurv 3) 1 =
      exampleCurve4.κ ⟨1, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1 -
        exampleCurve4.τ ⟨0, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 2 1 +
        exampleCurve4.τ ⟨1, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 4 1 -
        exampleSlantHelix4.harmonicLogDeriv 1 * exampleSlantHelix4.harmonicCurv 3 1) ∧
    (deriv (exampleSlantHelix4.harmonicCurv 4) 1 =
      exampleCurve4.κ ⟨2, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 1 1 -
        exampleCurve4.τ ⟨1, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 3 1 +
        exampleCurve4.τ ⟨2, by omega⟩ 1 * exampleSlantHelix4.harmonicCurv 5 1 -
        exampleSlantHelix4.harmonicLogDeriv 1 * exampleSlantHelix4.harmonicCurv 4 1) :=
  ⟨exampleSlantHelix4.deriv_harmonicCurv_mid 1 (by omega) (by omega) (Set.mem_univ 1)
      (ex4_eta2_ne_zero 1),
    exampleSlantHelix4.deriv_harmonicCurv_mid 2 (by omega) (by omega) (Set.mem_univ 1)
      (ex4_eta2_ne_zero 1)⟩

/-- Non-vacuity witness for `VnSlantHelix.normalizedHarmonicCurv_mid_integral` at $i = 1$ on
$[0, 1]$. -/
theorem exampleSlantHelix4_normalizedHarmonicCurv_mid_integral_witness :
    exampleSlantHelix4.normalizedHarmonicCurv 3 1 -
      exampleSlantHelix4.normalizedHarmonicCurv 3 0 =
        ∫ t in (0 : ℝ)..1,
          (exampleCurve4.κ ⟨1, by omega⟩ t * exampleSlantHelix4.normalizedHarmonicCurv 1 t -
            exampleCurve4.τ ⟨0, by omega⟩ t * exampleSlantHelix4.normalizedHarmonicCurv 2 t +
            exampleCurve4.τ ⟨1, by omega⟩ t * exampleSlantHelix4.normalizedHarmonicCurv 4 t) := by
  refine exampleSlantHelix4.normalizedHarmonicCurv_mid_integral 1 (by omega) (by omega)
    (Set.subset_univ _) (fun t _ ↦ ex4_eta2_ne_zero t) (fun t _ ↦ ex4_mu_zero t) ?_
  have heq : (fun t ↦
      exampleCurve4.κ ⟨1, by omega⟩ t * exampleSlantHelix4.normalizedHarmonicCurv 1 t -
        exampleCurve4.τ ⟨0, by omega⟩ t * exampleSlantHelix4.normalizedHarmonicCurv 2 t +
        exampleCurve4.τ ⟨1, by omega⟩ t * exampleSlantHelix4.normalizedHarmonicCurv 4 t) =
      fun _ ↦ (-2 : ℝ) := by
    ext t
    have hη₂ := ex4_eta2_ne_zero t
    have hG1 : exampleSlantHelix4.normalizedHarmonicCurv 1 t = t := by
      rw [exampleSlantHelix4.normalizedHarmonicCurv_eq_self 1 hη₂,
        exampleSlantHelix4.harmonicCurv_one, exampleSlantHelix4_eta2_eq t,
        exampleSlantHelix4_W, exampleCurve4_x, lorentzInner_six]
      simp [example4X_def, example4Axis_def]
    have hG2 : exampleSlantHelix4.normalizedHarmonicCurv 2 t = 1 :=
      exampleSlantHelix4.normalizedHarmonicCurv_two hη₂
    have hG4 : exampleSlantHelix4.normalizedHarmonicCurv 4 t = t := by
      rw [exampleSlantHelix4.normalizedHarmonicCurv_eq_self 4 hη₂]
      have hv := exampleSlantHelix4.harmonicCurv_V ⟨2, by omega⟩ t
      rw [hv, exampleSlantHelix4_eta2_eq t, exampleSlantHelix4_W, exampleCurve4_V_two,
        lorentzInner_six]
      simp [example4V3_def, example4Axis_def]
    rw [exampleCurve4_κ_one, exampleCurve4_τ, exampleCurve4_τ, hG1, hG2, hG4]; ring
  rw [heq]; exact intervalIntegrable_const

end Papers.arxiv_2510_20396
