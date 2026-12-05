module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lehavi, Brian Osserman, "A polynomial
   formula for the perspective four points problem", arXiv:2501.13058v2,
   https://arxiv.org/abs/2501.13058, DOI: https://doi.org/10.1007/s11263-025-02660-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Papers.arxiv_2501_13058.Elimination
public import Papers.arxiv_2501_13058.Geometry

import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Perspective Four-Point Example and Nonvanishing

This module formalizes Section 5 Example `\label{ex:example}`, the nonvanishing half of Lemma
`\label{lma:linear}`, and the coplanar nonvanishing remark (lines 852--864) of David Lehavi and
Brian Osserman, *A polynomial formula for the perspective four points problem*
(`arXiv:2501.13058v2`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13058.exA`, `Papers.arxiv_2501_13058.exC`,
  `Papers.arxiv_2501_13058.exB`, `Papers.arxiv_2501_13058.exD`,
  `Papers.arxiv_2501_13058.exZSq`
* `Papers.arxiv_2501_13058.evalCoeff_ex`, `Papers.arxiv_2501_13058.evalCoeff_ex_swap`,
  `Papers.arxiv_2501_13058.evalLinearSlope_ex`,
  `Papers.arxiv_2501_13058.evalLinearConst_ex`, `Papers.arxiv_2501_13058.evalLinear_ex_iff`
* `Papers.arxiv_2501_13058.exampleP3D`, `Papers.arxiv_2501_13058.examplePCanvas`,
  `Papers.arxiv_2501_13058.exampleLineVecs`, `Papers.arxiv_2501_13058.exampleLines`,
  `Papers.arxiv_2501_13058.exampleZ`, `Papers.arxiv_2501_13058.exampleZOrig`
* `Papers.arxiv_2501_13058.exampleZ_satisfiesIncidence`,
  `Papers.arxiv_2501_13058.originalCanvasDepth_examplePCanvas`,
  `Papers.arxiv_2501_13058.exampleQuad_root`,
  `Papers.arxiv_2501_13058.exampleLinear_iff`,
  `Papers.arxiv_2501_13058.exampleQuad_unique_common_root`,
  `Papers.arxiv_2501_13058.exampleQuad_gcd_eq_X_sub`,
  `Papers.arxiv_2501_13058.example_exists_rigid_transform`
* `Papers.arxiv_2501_13058.lma_linear_nonvanishing`,
  `Papers.arxiv_2501_13058.lma_linear_nonvanishing_lines`,
  `Papers.arxiv_2501_13058.remark_coplanar_nonvanishing`

## Source correspondence

* `four_point_correspondence.tex` (Section `\label{s:solving}`):
  - Example `\label{ex:example}`: `exampleP3D`, `examplePCanvas`, `exampleLines`,
    `exampleZ`, `exampleZOrig`, `exampleZ_satisfiesIncidence`, `exampleLinear_iff`,
    `exampleQuad_unique_common_root`, `exampleQuad_gcd_eq_X_sub`, `example_exists_rigid_transform`.
  - Lemma `\label{lma:linear}` (nonvanishing half): `lma_linear_nonvanishing`,
    `lma_linear_nonvanishing_lines`.
  - Remark (lines 852--864): `remark_coplanar_nonvanishing`.

## Formalization Notes

None (using `linearSwap 3 = Equiv.swap 0 1` from `Elimination.lean` for `ℓ₃`; see
`Elimination.lean` regarding `τ₁₂(Q₃) = -Q₃`).
-/

public section

namespace Papers.arxiv_2501_13058

open scoped RealInnerProductSpace LinearAlgebra.Projectivization Polynomial

open Polynomial (C X)

/-! ### 1. Exact rational coordinates and coefficient evaluations -/

/-- Exact rational 3D opposite-edge squared distances `a = (1, 2, 1)` of Example 5.3. -/
def exA : Fin 3 → ℚ := ![1, 2, 1]

/-- Definitional unfolding of `exA`. -/
theorem exA_def : exA = ![1, 2, 1] := by rfl

/-- Exact rational 3D apex squared distances `c = (9, 10, 11)` of Example 5.3. -/
def exC : Fin 3 → ℚ := ![9, 10, 11]

/-- Definitional unfolding of `exC`. -/
theorem exC_def : exC = ![9, 10, 11] := by rfl

/-- Exact rational projective diagonal invariants `b = (6, 99/25, 45/8)` of Example 5.3. -/
def exB : Fin 3 → ℚ := ![6, 99/25, 45/8]

/-- Definitional unfolding of `exB`. -/
theorem exB_def : exB = ![6, 99/25, 45/8] := by rfl

/-- Exact rational projective off-diagonal invariants `d = (9/2, 21/4, 24/5)` of Example 5.3. -/
def exD : Fin 3 → ℚ := ![9/2, 21/4, 24/5]

/-- Definitional unfolding of `exD`. -/
theorem exD_def : exD = ![9/2, 21/4, 24/5] := by rfl

/-- Exact rational squared rotated depths `(1, 25/9, 16/9, 9)` of Example 5.3. -/
def exZSq : Fin 4 → ℚ := ![1, 25/9, 16/9, 9]

/-- Definitional unfolding of `exZSq`. -/
theorem exZSq_def : exZSq = ![1, 25/9, 16/9, 9] := by rfl

private lemma fin3_vec_zero {α : Type*} (x0 x1 x2 : α) : (![x0, x1, x2] : Fin 3 → α) 0 = x0 := rfl
private lemma fin3_vec_one {α : Type*} (x0 x1 x2 : α) : (![x0, x1, x2] : Fin 3 → α) 1 = x1 := rfl
private lemma fin3_vec_two {α : Type*} (x0 x1 x2 : α) : (![x0, x1, x2] : Fin 3 → α) 2 = x2 := rfl

private lemma comp_swap_zero_one {α : Type*} (f : Fin 3 → α) :
    f ∘ Equiv.swap 0 1 = ![f 1, f 0, f 2] := by ext k; fin_cases k <;> rfl

private lemma comp_swap_zero_two {α : Type*} (f : Fin 3 → α) :
    f ∘ Equiv.swap 0 2 = ![f 2, f 1, f 0] := by ext k; fin_cases k <;> rfl

private lemma comp_linearSwap_eval {α : Type*} (f : Fin 3 → α) :
    (f ∘ linearSwap 0 = ![f 0, f 2, f 1]) ∧
    ((f ∘ linearSwap 1) ∘ Equiv.swap 0 1 = ![f 1, f 2, f 0]) ∧
    ((f ∘ linearSwap 2) ∘ Equiv.swap 0 2 = ![f 2, f 0, f 1]) ∧
    (f ∘ linearSwap 3 = ![f 1, f 0, f 2]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> rfl)

/-- Exact rational values of the twelve quadratic coefficients `evalCoeff i j exA exC exB exD`. -/
theorem evalCoeff_ex (i : Fin 4) (j : Fin 3) :
    evalCoeff i j exA exC exB exD =
      (![![-1944 / 5, 10449 / 25, -729 / 25],
         ![2457 / 2, -13122 / 25, 37179 / 1250],
         ![45792 / 125, -67068 / 125, 37179 / 200],
         ![-317844 / 25, 128871 / 50, -6471 / 50]] : Fin 4 → Fin 3 → ℚ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [evalCoeff_def, exA_def, exC_def, exB_def, exD_def,
      comp_swap_zero_one, comp_swap_zero_two, fin3_vec_zero, fin3_vec_one, fin3_vec_two] <;>
    simp only [evalX00_def, evalX01_def, evalX02_def, evalX30_def, evalX31_def, evalX32_def,
      fin3_vec_zero, fin3_vec_one, fin3_vec_two] <;>
    norm_num

/-- Exact rational values of `evalCoeff i j` on the `linearSwap i`-permuted example data. -/
theorem evalCoeff_ex_swap (i : Fin 4) (j : Fin 3) :
    evalCoeff i j (exA ∘ linearSwap i) (exC ∘ linearSwap i)
        (exB ∘ linearSwap i) (exD ∘ linearSwap i) =
      (![![-4617 / 25, 5103 / 40, 11421 / 200],
         ![189, -1458 / 125, -63423 / 3125],
         ![44334 / 25, -350649 / 200, 680157 / 1600],
         ![-134136 / 25, 25596 / 25, -1188 / 25]] : Fin 4 → Fin 3 → ℚ) i j := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [(comp_linearSwap_eval exA).1, (comp_linearSwap_eval exC).1,
      (comp_linearSwap_eval exB).1, (comp_linearSwap_eval exD).1]
    fin_cases j <;>
      simp only [evalCoeff_def, evalX00_def, evalX01_def, evalX02_def,
        exA_def, exC_def, exB_def, exD_def, fin3_vec_zero, fin3_vec_one, fin3_vec_two] <;>
      norm_num
  · rw [evalCoeff_one, (comp_linearSwap_eval exA).2.1, (comp_linearSwap_eval exC).2.1,
      (comp_linearSwap_eval exB).2.1, (comp_linearSwap_eval exD).2.1]
    fin_cases j <;>
      simp only [evalCoeff_def, evalX00_def, evalX01_def, evalX02_def,
        exA_def, exC_def, exB_def, exD_def, fin3_vec_zero, fin3_vec_one, fin3_vec_two] <;>
      norm_num
  · rw [evalCoeff_two, (comp_linearSwap_eval exA).2.2.1, (comp_linearSwap_eval exC).2.2.1,
      (comp_linearSwap_eval exB).2.2.1, (comp_linearSwap_eval exD).2.2.1]
    fin_cases j <;>
      simp only [evalCoeff_def, evalX00_def, evalX01_def, evalX02_def,
        exA_def, exC_def, exB_def, exD_def, fin3_vec_zero, fin3_vec_one, fin3_vec_two] <;>
      norm_num
  · rw [(comp_linearSwap_eval exA).2.2.2, (comp_linearSwap_eval exC).2.2.2,
      (comp_linearSwap_eval exB).2.2.2, (comp_linearSwap_eval exD).2.2.2]
    fin_cases j <;>
      simp only [evalCoeff_def, evalX30_def, evalX31_def, evalX32_def,
        exA_def, exC_def, exB_def, exD_def, fin3_vec_zero, fin3_vec_one, fin3_vec_two] <;>
      norm_num

/-- Every quadratic leading coefficient `evalCoeff i 2 exA exC exB exD` is nonzero. -/
theorem evalCoeff_two_ex_ne_zero (i : Fin 4) : evalCoeff i 2 exA exC exB exD ≠ 0 := by
  rw [evalCoeff_ex]; fin_cases i <;> norm_num

/-- Every quadratic constant coefficient `evalCoeff i 0 exA exC exB exD` is nonzero. -/
theorem evalCoeff_zero_ex_ne_zero (i : Fin 4) : evalCoeff i 0 exA exC exB exD ≠ 0 := by
  rw [evalCoeff_ex]; fin_cases i <;> norm_num

/-- Exact rational values of the linear elimination slopes `evalLinearSlope i exA exC exB exD`. -/
theorem evalLinearSlope_ex (i : Fin 4) :
    evalLinearSlope i exA exC exB exD =
      (![17242308 / 625, 859340097 / 78125, 19567126179 / 200000, 6266484 / 625] :
        Fin 4 → ℚ) i := by
  rw [evalLinearSlope_def, evalCoeff_ex_swap i 2, evalCoeff_ex i 1,
    evalCoeff_ex i 2, evalCoeff_ex_swap i 1]
  fin_cases i <;> norm_num

/-- Every linear elimination slope `evalLinearSlope i exA exC exB exD` is nonzero. -/
theorem evalLinearSlope_ex_ne_zero (i : Fin 4) : evalLinearSlope i exA exC exB exD ≠ 0 := by
  rw [evalLinearSlope_ex]; fin_cases i <;> norm_num

/-- Exact rational values of `evalLinearConst i exA exC exB exD`. -/
theorem evalLinearConst_ex (i : Fin 4) :
    evalLinearConst i exA exC exB exD =
      (![-17242308 / 625, -95482233 / 3125, -2174125131 / 12500, -56398356 / 625] :
        Fin 4 → ℚ) i := by
  rw [evalLinearConst_def, evalCoeff_ex_swap i 2, evalCoeff_ex i 0,
    evalCoeff_ex i 2, evalCoeff_ex_swap i 0]
  fin_cases i <;> norm_num

/-- Exact relation `evalLinearConst i = -exZSq i * evalLinearSlope i` on the example data. -/
theorem evalLinearConst_ex_eq_neg_mul (i : Fin 4) :
    evalLinearConst i exA exC exB exD = -(exZSq i) * evalLinearSlope i exA exC exB exD := by
  rw [evalLinearConst_ex, evalLinearSlope_ex, exZSq_def]; fin_cases i <;> norm_num

/-- Every linear elimination constant `evalLinearConst i exA exC exB exD` is nonzero. -/
theorem evalLinearConst_ex_ne_zero (i : Fin 4) : evalLinearConst i exA exC exB exD ≠ 0 := by
  rw [evalLinearConst_ex]; fin_cases i <;> norm_num

/-- Exact linear equation solution over `ℚ`: `ℓᵢ(x) = 0 ↔ x = exZSq i`. -/
theorem evalLinear_ex_iff (i : Fin 4) (x : ℚ) :
    evalLinearSlope i exA exC exB exD * x + evalLinearConst i exA exC exB exD = 0 ↔
      x = exZSq i := by
  rw [evalLinearConst_ex_eq_neg_mul]
  have hfac : evalLinearSlope i exA exC exB exD * x +
      -(exZSq i) * evalLinearSlope i exA exC exB exD =
      evalLinearSlope i exA exC exB exD * (x - exZSq i) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (evalLinearSlope_ex_ne_zero i), sub_eq_zero]

/-- Linear equation `z₀² - 1 = 0` from Example 5.3 over `ℚ`. -/
theorem evalLinear_ex_zero_iff (x : ℚ) :
    evalLinearSlope 0 exA exC exB exD * x + evalLinearConst 0 exA exC exB exD = 0 ↔ x = 1 :=
  evalLinear_ex_iff 0 x

/-- Linear equation `9 z₁² - 25 = 0` from Example 5.3 over `ℚ`. -/
theorem evalLinear_ex_one_iff (x : ℚ) :
    evalLinearSlope 1 exA exC exB exD * x +
      evalLinearConst 1 exA exC exB exD = 0 ↔ x = 25 / 9 :=
  evalLinear_ex_iff 1 x

/-- Linear equation `9 z₂² - 16 = 0` from Example 5.3 over `ℚ`. -/
theorem evalLinear_ex_two_iff (x : ℚ) :
    evalLinearSlope 2 exA exC exB exD * x +
      evalLinearConst 2 exA exC exB exD = 0 ↔ x = 16 / 9 :=
  evalLinear_ex_iff 2 x

/-- Linear equation `z₃² - 9 = 0` from Example 5.3 over `ℚ`. -/
theorem evalLinear_ex_three_iff (x : ℚ) :
    evalLinearSlope 3 exA exC exB exD * x + evalLinearConst 3 exA exC exB exD = 0 ↔ x = 9 :=
  evalLinear_ex_iff 3 x

/-- Each `exZSq i` is a root of the quadratic `Qᵢ` over `ℚ`. -/
theorem evalQuad_ex_root (i : Fin 4) :
    evalCoeff i 2 exA exC exB exD * exZSq i ^ 2 +
      evalCoeff i 1 exA exC exB exD * exZSq i +
      evalCoeff i 0 exA exC exB exD = 0 := by
  rw [evalCoeff_ex i 2, evalCoeff_ex i 1, evalCoeff_ex i 0, exZSq_def]
  fin_cases i <;> norm_num

/-- Each `exZSq i` is a root of the transposed quadratic `τ_{linearSwap i} Qᵢ` over `ℚ`. -/
theorem evalQuad_ex_swap_root (i : Fin 4) :
    evalCoeff i 2 (exA ∘ linearSwap i) (exC ∘ linearSwap i)
        (exB ∘ linearSwap i) (exD ∘ linearSwap i) * exZSq i ^ 2 +
      evalCoeff i 1 (exA ∘ linearSwap i) (exC ∘ linearSwap i)
        (exB ∘ linearSwap i) (exD ∘ linearSwap i) * exZSq i +
      evalCoeff i 0 (exA ∘ linearSwap i) (exC ∘ linearSwap i)
        (exB ∘ linearSwap i) (exD ∘ linearSwap i) = 0 := by
  rw [evalCoeff_ex_swap i 2, evalCoeff_ex_swap i 1, evalCoeff_ex_swap i 0, exZSq_def]
  fin_cases i <;> norm_num

/-! ### 2. Concrete 3D points, canvas points, and projective lines -/

/-- The four 3D points `P₀ = (0,0,0), P₁ = (1,0,0), P₂ = (1,1,0), P₃ = (0,0,3)` of Example 5.3. -/
noncomputable def exampleP3D : Fin 4 → Euc3 :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 0, 3]]

/-- Definitional unfolding of `exampleP3D`. -/
theorem exampleP3D_def :
    exampleP3D =
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
        WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 0, 3]] := by rfl

/-- The four `z = 1` canvas points `(2,1,1), (17/13, 9/13, 1), (11/15, 4/5, 1), (1/2, -11/16, 1)`
of Example 5.3. -/
noncomputable def examplePCanvas : Fin 4 → Euc3 :=
  ![WithLp.toLp 2 ![2, 1, 1], WithLp.toLp 2 ![17 / 13, 9 / 13, 1],
    WithLp.toLp 2 ![11 / 15, 4 / 5, 1], WithLp.toLp 2 ![1 / 2, -11 / 16, 1]]

/-- Definitional unfolding of `examplePCanvas`. -/
theorem examplePCanvas_def :
    examplePCanvas =
      ![WithLp.toLp 2 ![2, 1, 1], WithLp.toLp 2 ![17 / 13, 9 / 13, 1],
        WithLp.toLp 2 ![11 / 15, 4 / 5, 1], WithLp.toLp 2 ![1 / 2, -11 / 16, 1]] := by rfl

/-- The integer projective line representatives `(2,1,1), (17,9,13), (11,12,15), (8,-11,16)` of
Example 5.3. -/
noncomputable def exampleLineVecs : Fin 4 → Euc3 :=
  ![WithLp.toLp 2 ![2, 1, 1], WithLp.toLp 2 ![17, 9, 13],
    WithLp.toLp 2 ![11, 12, 15], WithLp.toLp 2 ![8, -11, 16]]

/-- Definitional unfolding of `exampleLineVecs`. -/
theorem exampleLineVecs_def :
    exampleLineVecs =
      ![WithLp.toLp 2 ![2, 1, 1], WithLp.toLp 2 ![17, 9, 13],
        WithLp.toLp 2 ![11, 12, 15], WithLp.toLp 2 ![8, -11, 16]] := by rfl

/-- Every vector in `exampleLineVecs` is nonzero. -/
theorem exampleLineVecs_ne_zero (i : Fin 4) : exampleLineVecs i ≠ 0 := by
  intro h
  have h2 : exampleLineVecs i 2 = 0 := by rw [h]; rfl
  rw [exampleLineVecs_def] at h2
  fin_cases i <;> norm_num at h2

/-- The four projective lines `Lᵢ ∈ ℙ ℝ Euc3` spanned by `exampleLineVecs`. -/
noncomputable def exampleLines : Fin 4 → ℙ ℝ Euc3 :=
  fun i ↦ Projectivization.mk ℝ (exampleLineVecs i) (exampleLineVecs_ne_zero i)

/-- Definitional unfolding of `exampleLines`. -/
theorem exampleLines_def (i : Fin 4) :
    exampleLines i = Projectivization.mk ℝ (exampleLineVecs i) (exampleLineVecs_ne_zero i) := by
  rfl

private lemma euc3_inner_eq (u v : Euc3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma euc3_norm_sub_sq (u v : Euc3) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma euc3_norm_sq (u : Euc3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

/-- Every point of `examplePCanvas` lies on the `z = 1` camera canvas. -/
theorem examplePCanvas_isOnCanvas (i : Fin 4) : IsOnCanvas (examplePCanvas i) := by
  rw [isOnCanvas_def, examplePCanvas_def]; fin_cases i <;> rfl

/-- Each projective line `exampleLines i` equals the line spanned by `examplePCanvas i`. -/
theorem exampleLines_eq_mk_canvas (i : Fin 4) :
    exampleLines i =
      Projectivization.mk ℝ (examplePCanvas i) (examplePCanvas_isOnCanvas i).ne_zero := by
  rw [exampleLines_def, Projectivization.mk_eq_mk_iff]
  fin_cases i
  · refine ⟨Units.mk0 1 one_ne_zero, ?_⟩
    ext k; rw [examplePCanvas_def, exampleLineVecs_def]; fin_cases k <;> norm_num
  · refine ⟨Units.mk0 13 (by norm_num), ?_⟩
    ext k; rw [examplePCanvas_def, exampleLineVecs_def]; fin_cases k <;> norm_num
  · refine ⟨Units.mk0 15 (by norm_num), ?_⟩
    ext k; rw [examplePCanvas_def, exampleLineVecs_def]; fin_cases k <;> norm_num
  · refine ⟨Units.mk0 16 (by norm_num), ?_⟩
    ext k; rw [examplePCanvas_def, exampleLineVecs_def]; fin_cases k <;> norm_num

/-- None of the canvas points `examplePCanvas i` is orthogonal to `examplePCanvas 3`. -/
theorem examplePCanvas_inner_three_ne_zero (i : Fin 4) :
    ⟪examplePCanvas i, examplePCanvas 3⟫ ≠ 0 := by
  rw [euc3_inner_eq, examplePCanvas_def]; fin_cases i <;> norm_num

/-- The projective line quadruple `exampleLines` satisfies `IsNonOrthogonalLines`. -/
theorem exampleLines_isNonOrthogonalLines : IsNonOrthogonalLines exampleLines := by
  intro i
  rw [exampleLines_eq_mk_canvas i, exampleLines_eq_mk_canvas 3, nonOrthogonalLine_mk_iff]
  exact examplePCanvas_inner_three_ne_zero i

/-- Evaluation of `ptsA exampleP3D` matching `(1, 2, 1)`. -/
theorem ptsA_exampleP3D : ptsA exampleP3D = fun i ↦ (exA i : ℝ) := by
  ext i; rw [ptsA_def, euc3_norm_sub_sq, exampleP3D_def, exA_def]; fin_cases i <;> norm_num

/-- Evaluation of `ptsC exampleP3D` matching `(9, 10, 11)`. -/
theorem ptsC_exampleP3D : ptsC exampleP3D = fun i ↦ (exC i : ℝ) := by
  ext i; rw [ptsC_def, euc3_norm_sub_sq, exampleP3D_def, exC_def]; fin_cases i <;> norm_num

/-- Evaluation of `canvasB examplePCanvas` matching `(6, 99/25, 45/8)`. -/
theorem canvasB_examplePCanvas : canvasB examplePCanvas = fun i ↦ (exB i : ℝ) := by
  ext i; rw [canvasB_def, lineRatioB_def, euc3_inner_eq, euc3_inner_eq, euc3_inner_eq,
    examplePCanvas_def, exB_def]; fin_cases i <;> norm_num

/-- Evaluation of `canvasD examplePCanvas` matching `(9/2, 21/4, 24/5)`. -/
theorem canvasD_examplePCanvas : canvasD examplePCanvas = fun i ↦ (exD i : ℝ) := by
  ext i; rw [canvasD_def, lineRatioD_def, euc3_inner_eq, euc3_inner_eq, euc3_inner_eq,
    euc3_inner_eq, examplePCanvas_def, exD_def]; fin_cases i <;> norm_num

/-- Evaluation of `linesB exampleLines` matching `(6, 99/25, 45/8)`. -/
theorem linesB_exampleLines : linesB exampleLines = fun i ↦ (exB i : ℝ) := by
  ext i
  have hmk : exampleLines =
      fun k ↦ Projectivization.mk ℝ (examplePCanvas k) (examplePCanvas_isOnCanvas k).ne_zero :=
    funext exampleLines_eq_mk_canvas
  rw [hmk, ← canvasB_eq_linesB examplePCanvas (fun k ↦ (examplePCanvas_isOnCanvas k).ne_zero) i,
    canvasB_examplePCanvas]

/-- Evaluation of `linesD exampleLines` matching `(9/2, 21/4, 24/5)`. -/
theorem linesD_exampleLines : linesD exampleLines = fun i ↦ (exD i : ℝ) := by
  ext i
  have hmk : exampleLines =
      fun k ↦ Projectivization.mk ℝ (examplePCanvas k) (examplePCanvas_isOnCanvas k).ne_zero :=
    funext exampleLines_eq_mk_canvas
  rw [hmk, ← canvasD_eq_linesD examplePCanvas (fun k ↦ (examplePCanvas_isOnCanvas k).ne_zero) i,
    canvasD_examplePCanvas]

/-! ### 3. Rotated and original depths, polynomial roots, and rigid reconstruction -/

/-- Exact rotated-canvas depths `(1, 5/3, 4/3, 3)` of Example 5.3. -/
noncomputable def exampleZ : Fin 4 → ℝ := ![1, 5 / 3, 4 / 3, 3]

/-- Definitional unfolding of `exampleZ`. -/
theorem exampleZ_def : exampleZ = ![1, 5 / 3, 4 / 3, 3] := by rfl

/-- Exact original-canvas depths `(1, 13/7, 15/7, 16/7)` of Example 5.3. -/
noncomputable def exampleZOrig : Fin 4 → ℝ := ![1, 13 / 7, 15 / 7, 16 / 7]

/-- Definitional unfolding of `exampleZOrig`. -/
theorem exampleZOrig_def : exampleZOrig = ![1, 13 / 7, 15 / 7, 16 / 7] := by rfl

/-- Every squared depth `exampleZ i ^ 2` equals the cast of `exZSq i`. -/
theorem exampleZ_sq_eq (i : Fin 4) : exampleZ i ^ 2 = (exZSq i : ℝ) := by
  rw [exampleZ_def, exZSq_def]; fin_cases i <;> norm_num

/-- Every rotated depth `exampleZ i` is strictly positive. -/
theorem exampleZ_pos (i : Fin 4) : 0 < exampleZ i := by
  rw [exampleZ_def]; fin_cases i <;> norm_num

/-- All pairwise products `exampleZ i * exampleZ j` are strictly positive. -/
theorem exampleZ_mul_pos (i j : Fin 4) : 0 < exampleZ i * exampleZ j :=
  mul_pos (exampleZ_pos i) (exampleZ_pos j)

/-- Every original-canvas depth `exampleZOrig i` is strictly positive. -/
theorem exampleZOrig_pos (i : Fin 4) : 0 < exampleZOrig i := by
  rw [exampleZOrig_def]; fin_cases i <;> norm_num

/-- `exampleZ` satisfies all six quadratic incidence equations for
`(exampleP3D, examplePCanvas)`. -/
theorem exampleZ_satisfiesIncidence :
    SatisfiesIncidence (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) exampleZ := by
  rw [satisfiesIncidence_def, ptsA_exampleP3D, ptsC_exampleP3D,
    canvasB_examplePCanvas, canvasD_examplePCanvas,
    exA_def, exC_def, exB_def, exD_def, exampleZ_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num

/-- `exampleZ` satisfies `SatisfiesIncidence` for `(exampleP3D, exampleLines)`. -/
theorem exampleZ_satisfiesIncidence_lines :
    SatisfiesIncidence (ptsA exampleP3D) (ptsC exampleP3D)
      (linesB exampleLines) (linesD exampleLines) exampleZ := by
  rw [linesB_exampleLines, linesD_exampleLines, ← canvasB_examplePCanvas, ← canvasD_examplePCanvas]
  exact exampleZ_satisfiesIncidence

/-- Rescaling `exampleZ` via `originalCanvasDepth` produces `exampleZOrig`. -/
theorem originalCanvasDepth_examplePCanvas (i : Fin 4) :
    originalCanvasDepth examplePCanvas exampleZ i = exampleZOrig i := by
  have hnorm3 : ‖examplePCanvas 3‖ = 21 / 16 := by
    have hsq : ‖examplePCanvas 3‖ ^ 2 = (21 / 16 : ℝ) ^ 2 := by
      rw [euc3_norm_sq, examplePCanvas_def]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  rw [originalCanvasDepth_def, hnorm3, euc3_inner_eq, examplePCanvas_def, exampleZ_def,
    exampleZOrig_def]
  fin_cases i <;> norm_num

private lemma ex_cast_evalCoeff (i : Fin 4) (j : Fin 3) :
    evalCoeff i j (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) =
      ((evalCoeff i j exA exC exB exD : ℚ) : ℝ) := by
  rw [ptsA_exampleP3D, ptsC_exampleP3D, canvasB_examplePCanvas, canvasD_examplePCanvas]
  exact (map_evalCoeff (Rat.castHom ℝ) i j exA exC exB exD).symm

private lemma ex_cast_evalCoeff_swap (i : Fin 4) (j : Fin 3) :
    evalCoeff i j ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
        ((canvasB examplePCanvas) ∘ linearSwap i)
        ((canvasD examplePCanvas) ∘ linearSwap i) =
      ((evalCoeff i j (exA ∘ linearSwap i) (exC ∘ linearSwap i)
        (exB ∘ linearSwap i) (exD ∘ linearSwap i) : ℚ) : ℝ) := by
  rw [ptsA_exampleP3D, ptsC_exampleP3D, canvasB_examplePCanvas, canvasD_examplePCanvas]
  exact (map_evalCoeff (Rat.castHom ℝ) i j _ _ _ _).symm

private lemma ex_cast_evalLinearSlope (i : Fin 4) :
    evalLinearSlope i (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) =
      ((evalLinearSlope i exA exC exB exD : ℚ) : ℝ) := by
  rw [evalLinearSlope_def, evalLinearSlope_def, ex_cast_evalCoeff_swap, ex_cast_evalCoeff,
    ex_cast_evalCoeff, ex_cast_evalCoeff_swap]
  push_cast; rfl

private lemma ex_cast_evalLinearConst (i : Fin 4) :
    evalLinearConst i (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) =
      ((evalLinearConst i exA exC exB exD : ℚ) : ℝ) := by
  rw [evalLinearConst_def, evalLinearConst_def, ex_cast_evalCoeff_swap, ex_cast_evalCoeff,
    ex_cast_evalCoeff, ex_cast_evalCoeff_swap]
  push_cast; rfl

private lemma ex_evalLinearSlope_ne_zero (i : Fin 4) :
    evalLinearSlope i (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0 := by
  rw [ex_cast_evalLinearSlope]
  exact (Rat.cast_ne_zero (α := ℝ)).mpr (evalLinearSlope_ex_ne_zero i)

private lemma ex_evalCoeff_two_ne_zero (i : Fin 4) :
    evalCoeff i 2 (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0 := by
  rw [ex_cast_evalCoeff]
  exact (Rat.cast_ne_zero (α := ℝ)).mpr (evalCoeff_two_ex_ne_zero i)

/-- Each `(exampleZ i) ^ 2` is a root of the evaluated quadratic `Qᵢ` over `ℝ`. -/
theorem exampleQuad_root (i : Fin 4) :
    evalCoeff i 2 (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) * (exampleZ i ^ 2) ^ 2 +
      evalCoeff i 1 (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) * (exampleZ i ^ 2) +
      evalCoeff i 0 (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) = 0 := by
  rw [ex_cast_evalCoeff, ex_cast_evalCoeff, ex_cast_evalCoeff, exampleZ_sq_eq]
  exact_mod_cast evalQuad_ex_root i

/-- Each `(exampleZ i) ^ 2` is the unique root of the evaluated linear equation `ℓᵢ(x) = 0`. -/
theorem exampleLinear_iff (i : Fin 4) (x : ℝ) :
    evalLinearSlope i (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) * x +
      evalLinearConst i (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) = 0 ↔
      x = exampleZ i ^ 2 := by
  rw [ex_cast_evalLinearSlope, ex_cast_evalLinearConst, exampleZ_sq_eq,
    evalLinearConst_ex_eq_neg_mul]
  push_cast
  have hne : ((evalLinearSlope i exA exC exB exD : ℚ) : ℝ) ≠ 0 :=
    (Rat.cast_ne_zero (α := ℝ)).mpr (evalLinearSlope_ex_ne_zero i)
  have hfac : ((evalLinearSlope i exA exC exB exD : ℚ) : ℝ) * x +
      -(exZSq i : ℝ) * ((evalLinearSlope i exA exC exB exD : ℚ) : ℝ) =
      ((evalLinearSlope i exA exC exB exD : ℚ) : ℝ) * (x - (exZSq i : ℝ)) := by ring
  rw [hfac, mul_eq_zero, or_iff_right hne, sub_eq_zero]

/-- Each `(exampleZ i) ^ 2` is the unique common root of `Qᵢ` and `τ_{linearSwap i} Qᵢ`. -/
theorem exampleQuad_unique_common_root (i : Fin 4) (x : ℝ) :
    (evalCoeff i 2 (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) * x ^ 2 +
      evalCoeff i 1 (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) * x +
      evalCoeff i 0 (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) = 0 ∧
     evalCoeff i 2 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
        ((canvasB examplePCanvas) ∘ linearSwap i)
        ((canvasD examplePCanvas) ∘ linearSwap i) * x ^ 2 +
      evalCoeff i 1 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
        ((canvasB examplePCanvas) ∘ linearSwap i)
        ((canvasD examplePCanvas) ∘ linearSwap i) * x +
      evalCoeff i 0 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
        ((canvasB examplePCanvas) ∘ linearSwap i)
        ((canvasD examplePCanvas) ∘ linearSwap i) = 0) ↔
      x = exampleZ i ^ 2 := by
  constructor
  · rintro ⟨hq1, hq2⟩
    rw [← exampleLinear_iff i x, evalLinearSlope_def, evalLinearConst_def]
    linear_combination
      evalCoeff i 2 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
        ((canvasB examplePCanvas) ∘ linearSwap i)
        ((canvasD examplePCanvas) ∘ linearSwap i) * hq1 -
      evalCoeff i 2 (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) * hq2
  · rintro rfl
    refine ⟨exampleQuad_root i, ?_⟩
    rw [ex_cast_evalCoeff_swap, ex_cast_evalCoeff_swap, ex_cast_evalCoeff_swap, exampleZ_sq_eq]
    exact_mod_cast evalQuad_ex_swap_root i

/-- Univariate quadratic polynomial `Qᵢ(x) ∈ ℝ[X]` evaluated on the Example 5.3 coordinates. -/
noncomputable def exampleQuadPoly (i : Fin 4) : ℝ[X] :=
  C (evalCoeff i 2 (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas)) * X ^ 2 +
    C (evalCoeff i 1 (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas)) * X +
    C (evalCoeff i 0 (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas))

/-- Definitional unfolding of `exampleQuadPoly`. -/
theorem exampleQuadPoly_def (i : Fin 4) :
    exampleQuadPoly i =
      C (evalCoeff i 2 (ptsA exampleP3D) (ptsC exampleP3D)
          (canvasB examplePCanvas) (canvasD examplePCanvas)) * X ^ 2 +
        C (evalCoeff i 1 (ptsA exampleP3D) (ptsC exampleP3D)
          (canvasB examplePCanvas) (canvasD examplePCanvas)) * X +
        C (evalCoeff i 0 (ptsA exampleP3D) (ptsC exampleP3D)
          (canvasB examplePCanvas) (canvasD examplePCanvas)) := by rfl

/-- Univariate swapped quadratic `(τ_{linearSwap i} Qᵢ)(x) ∈ ℝ[X]` on Example 5.3. -/
noncomputable def exampleQuadPolySwap (i : Fin 4) : ℝ[X] :=
  C (evalCoeff i 2 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
      ((canvasB examplePCanvas) ∘ linearSwap i)
      ((canvasD examplePCanvas) ∘ linearSwap i)) * X ^ 2 +
    C (evalCoeff i 1 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
      ((canvasB examplePCanvas) ∘ linearSwap i)
      ((canvasD examplePCanvas) ∘ linearSwap i)) * X +
    C (evalCoeff i 0 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
      ((canvasB examplePCanvas) ∘ linearSwap i)
      ((canvasD examplePCanvas) ∘ linearSwap i))

/-- Definitional unfolding of `exampleQuadPolySwap`. -/
theorem exampleQuadPolySwap_def (i : Fin 4) :
    exampleQuadPolySwap i =
      C (evalCoeff i 2 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
          ((canvasB examplePCanvas) ∘ linearSwap i)
          ((canvasD examplePCanvas) ∘ linearSwap i)) * X ^ 2 +
        C (evalCoeff i 1 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
          ((canvasB examplePCanvas) ∘ linearSwap i)
          ((canvasD examplePCanvas) ∘ linearSwap i)) * X +
        C (evalCoeff i 0 ((ptsA exampleP3D) ∘ linearSwap i) ((ptsC exampleP3D) ∘ linearSwap i)
          ((canvasB examplePCanvas) ∘ linearSwap i)
          ((canvasD examplePCanvas) ∘ linearSwap i)) := by rfl

/-- The normalized GCD of `Qᵢ` and `τ_{linearSwap i} Qᵢ` on Example 5.3 is the linear factor
`X - exampleZ i ^ 2`. -/
theorem exampleQuad_gcd_eq_X_sub (i : Fin 4) :
    normalize (EuclideanDomain.gcd (exampleQuadPoly i) (exampleQuadPolySwap i)) =
      X - C (exampleZ i ^ 2) := by
  classical
  let A := ptsA exampleP3D; let C0 := ptsC exampleP3D
  let B := canvasB examplePCanvas; let D := canvasD examplePCanvas
  let r := exampleZ i ^ 2; let slope := evalLinearSlope i A C0 B D
  have hr_roots := (exampleQuad_unique_common_root i r).mpr rfl
  have hp_root : (exampleQuadPoly i).IsRoot r := by
    change (exampleQuadPoly i).eval r = 0
    rw [exampleQuadPoly_def]; simp [hr_roots.1]
  have hq_root : (exampleQuadPolySwap i).IsRoot r := by
    change (exampleQuadPolySwap i).eval r = 0
    rw [exampleQuadPolySwap_def]; simp [hr_roots.2]
  have hp_ne : exampleQuadPoly i ≠ 0 := by
    intro h0
    have hev : (exampleQuadPoly i).eval 0 = 0 := by rw [h0]; simp
    rw [exampleQuadPoly_def] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add, ex_cast_evalCoeff] at hev
    exact evalCoeff_zero_ex_ne_zero i ((Rat.cast_eq_zero (α := ℝ)).mp hev)
  have hslope_ne : slope ≠ 0 := ex_evalLinearSlope_ne_zero i
  have hconst_eq : evalLinearConst i A C0 B D = -r * slope := by
    dsimp only [r, slope, A, C0, B, D]
    rw [ex_cast_evalLinearConst, ex_cast_evalLinearSlope, exampleZ_sq_eq,
      evalLinearConst_ex_eq_neg_mul]
    push_cast; rfl
  have hcomb : C (evalCoeff i 2 (A ∘ linearSwap i) (C0 ∘ linearSwap i)
        (B ∘ linearSwap i) (D ∘ linearSwap i)) * exampleQuadPoly i -
      C (evalCoeff i 2 A C0 B D) * exampleQuadPolySwap i =
      C slope * (X - C r) := by
    rw [exampleQuadPoly_def, exampleQuadPolySwap_def]
    have h1 : C (evalCoeff i 2 (A ∘ linearSwap i) (C0 ∘ linearSwap i)
          (B ∘ linearSwap i) (D ∘ linearSwap i)) *
          (C (evalCoeff i 2 A C0 B D) * X ^ 2 + C (evalCoeff i 1 A C0 B D) * X +
            C (evalCoeff i 0 A C0 B D)) -
        C (evalCoeff i 2 A C0 B D) *
          (C (evalCoeff i 2 (A ∘ linearSwap i) (C0 ∘ linearSwap i)
            (B ∘ linearSwap i) (D ∘ linearSwap i)) * X ^ 2 +
            C (evalCoeff i 1 (A ∘ linearSwap i) (C0 ∘ linearSwap i)
              (B ∘ linearSwap i) (D ∘ linearSwap i)) * X +
            C (evalCoeff i 0 (A ∘ linearSwap i) (C0 ∘ linearSwap i)
              (B ∘ linearSwap i) (D ∘ linearSwap i))) =
        C slope * X + C (evalLinearConst i A C0 B D) := by
      dsimp only [slope]; rw [evalLinearSlope_def, evalLinearConst_def]
      simp only [Polynomial.C_sub, Polynomial.C_mul]; ring
    rw [h1, hconst_eq, Polynomial.C_mul, Polynomial.C_neg]; ring
  let g := EuclideanDomain.gcd (exampleQuadPoly i) (exampleQuadPolySwap i)
  have hr_dvd_g : X - C r ∣ g := EuclideanDomain.dvd_gcd
    (Polynomial.dvd_iff_isRoot.mpr hp_root) (Polynomial.dvd_iff_isRoot.mpr hq_root)
  have hg_dvd_comb : g ∣ C slope * (X - C r) := by
    rw [← hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  have hg_dvd_r : g ∣ X - C r := (Polynomial.isUnit_C.mpr hslope_ne.isUnit).dvd_mul_left.mp
    hg_dvd_comb
  have hg_ne : g ≠ 0 := fun hg0 ↦ hp_ne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
  exact Polynomial.eq_of_monic_of_associated (Polynomial.monic_normalize hg_ne)
    (Polynomial.monic_X_sub_C r) ((normalize_associated g).trans (associated_of_dvd_dvd
      hg_dvd_r hr_dvd_g))

/-- Existence of a rigid transformation `T : Euc3 ≃ᵃⁱ[ℝ] Euc3` mapping `exampleP3D i` to
`exampleZOrig i • examplePCanvas i` strictly in front of the camera. -/
theorem example_exists_rigid_transform :
    ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3,
      (∀ i : Fin 4, T (exampleP3D i) = exampleZOrig i • examplePCanvas i) ∧
        (∀ i : Fin 4, 0 < (T (exampleP3D i)) 2) := by
  let Q : Fin 4 → Euc3 := fun i ↦ exampleZOrig i • examplePCanvas i
  have hdist : ∀ i j : Fin 4, dist (exampleP3D i) (exampleP3D j) ^ 2 = dist (Q i) (Q j) ^ 2 := by
    intro i j
    rw [dist_eq_norm, dist_eq_norm, euc3_norm_sub_sq, euc3_norm_sub_sq]
    simp only [Q, PiLp.smul_apply, smul_eq_mul, exampleP3D_def, exampleZOrig_def,
      examplePCanvas_def]
    fin_cases i <;> fin_cases j <;> norm_num
  obtain ⟨T, hT⟩ := tetrahedron_determined_up_to_rigid_of_dist_sq_eq exampleP3D Q hdist
  refine ⟨T, hT, fun i ↦ ?_⟩
  rw [hT i]
  change exampleZOrig i * examplePCanvas i 2 > 0
  rw [(examplePCanvas_isOnCanvas i : examplePCanvas i 2 = 1), mul_one]
  exact exampleZOrig_pos i

/-! ### 4. Nonvanishing of linear equations and coplanar remark -/

/-- Nonvanishing half of Lemma `\label{lma:linear}` (canvas-point form): there exists a genuine
front-of-camera solvable perspective configuration `(P, p, T)` for which all four linear slopes
`evalLinearSlope i`, all four quadratic leading coefficients `evalCoeff i 2`, and all three
off-diagonal projective invariants `canvasD p m` are nonzero. -/
theorem lma_linear_nonvanishing :
    ∃ (P p : Fin 4 → Euc3) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3),
      (∀ i, IsOnCanvas (p i)) ∧ (∀ i, ⟪p i, p 3⟫ ≠ 0) ∧
      (∀ i, T (P i) ≠ 0) ∧ (∀ i, ∃ z : ℝ, 0 < z ∧ T (P i) = z • p i) ∧
      (∀ i, 0 < (T (P i)) 2) ∧
      (∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
      (∀ i : Fin 4, evalCoeff i 2 (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
      (∀ m : Fin 3, canvasD p m ≠ 0) := by
  obtain ⟨T, hT, hTfront⟩ := example_exists_rigid_transform
  refine ⟨exampleP3D, examplePCanvas, T, examplePCanvas_isOnCanvas,
    examplePCanvas_inner_three_ne_zero, ?_, fun i ↦ ⟨exampleZOrig i, exampleZOrig_pos i, hT i⟩,
    hTfront, ex_evalLinearSlope_ne_zero, ex_evalCoeff_two_ne_zero, ?_⟩
  · intro i h0; have h2 := hTfront i; rw [h0] at h2; exact absurd h2 (by norm_num)
  · intro m; rw [canvasD_examplePCanvas, exD_def]; fin_cases m <;> norm_num

/-- Nonvanishing half of Lemma `\label{lma:linear}` (projective-line form): there exists a genuine
front-of-camera solvable perspective configuration `(P, L, T)` with `IsNonOrthogonalLines L` for
which all `evalLinearSlope i`, `evalCoeff i 2`, and `linesD L m` are nonzero. -/
theorem lma_linear_nonvanishing_lines :
    ∃ (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3),
      IsNonOrthogonalLines L ∧ (∀ i, T (P i) ≠ 0) ∧ (∀ i, T (P i) ∈ (L i).submodule) ∧
      (∀ i, 0 < (T (P i)) 2) ∧
      (∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (linesB L) (linesD L) ≠ 0) ∧
      (∀ i : Fin 4, evalCoeff i 2 (ptsA P) (ptsC P) (linesB L) (linesD L) ≠ 0) ∧
      (∀ m : Fin 3, linesD L m ≠ 0) := by
  obtain ⟨T, hT, hTfront⟩ := example_exists_rigid_transform
  refine ⟨exampleP3D, exampleLines, T, exampleLines_isNonOrthogonalLines, ?_, ?_, hTfront,
    ?_, ?_, ?_⟩
  · intro i h0; have h2 := hTfront i; rw [h0] at h2; exact absurd h2 (by norm_num)
  · intro i
    rw [exampleLines_eq_mk_canvas i, Projectivization.submodule_mk, Submodule.mem_span_singleton]
    exact ⟨exampleZOrig i, (hT i).symm⟩
  · intro i; rw [linesB_exampleLines, linesD_exampleLines, ← canvasB_examplePCanvas,
      ← canvasD_examplePCanvas]; exact ex_evalLinearSlope_ne_zero i
  · intro i; rw [linesB_exampleLines, linesD_exampleLines, ← canvasB_examplePCanvas,
      ← canvasD_examplePCanvas]; exact ex_evalCoeff_two_ne_zero i
  · intro m; rw [linesD_exampleLines, exD_def]; fin_cases m <;> norm_num

/-- Remark (lines 852--864): even on a coplanar `z = 1` canvas quadruple (whose `5 × 5`
Cayley--Menger determinant vanishes identically), the evaluated quadratic polynomials `Qᵢ`,
linear equations `ℓᵢ`, and multivariate polynomials `quadPolyAtDepthSq ℝ i`, `linearElim ℝ i`,
`linearElimSlope ℝ i`, and `coeffPoly i 2` are all nonzero. -/
theorem remark_coplanar_nonvanishing :
    (cayleyMengerMatrix examplePCanvas).det = 0 ∧
    (planarCayleyMengerMatrix (linesB exampleLines) (linesD exampleLines)).det = 0 ∧
    (∀ i : Fin 4, evalLinearSlope i (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0) ∧
    (∀ i : Fin 4, evalCoeff i 2 (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0) ∧
    (∀ i : Fin 4, linearElimSlope ℝ i ≠ 0 ∧ linearElim ℝ i ≠ 0 ∧
      coeffPoly i 2 ≠ 0 ∧ quadPolyAtDepthSq ℝ i ≠ 0) := by
  refine ⟨cayleyMengerDet_eq_zero_of_isOnCanvas examplePCanvas examplePCanvas_isOnCanvas,
    planarCayleyMengerDet_eq_zero exampleLines exampleLines_isNonOrthogonalLines,
    ex_evalLinearSlope_ne_zero, ex_evalCoeff_two_ne_zero, fun i ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h0
    have hev := congrArg (MvPolynomial.eval (coordVal (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas))) h0
    rw [eval_linearElimSlope, map_zero] at hev
    exact ex_evalLinearSlope_ne_zero i hev
  · intro h0
    have hev := congrArg (MvPolynomial.eval (fullVal (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) (0 : Fin 4 → ℝ))) h0
    rw [linearElim_def, map_add, map_mul, map_pow, MvPolynomial.eval_X, fullVal_z,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_add, map_zero, coordToFullAlgHom_def, MvPolynomial.eval_rename] at hev
    have hcomp : fullVal (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) (0 : Fin 4 → ℝ) ∘ FullVar.coord =
        coordVal (ptsA exampleP3D) (ptsC exampleP3D)
          (canvasB examplePCanvas) (canvasD examplePCanvas) := by funext v; simp
    rw [hcomp, eval_linearElimConst, ex_cast_evalLinearConst] at hev
    exact evalLinearConst_ex_ne_zero i ((Rat.cast_eq_zero (α := ℝ)).mp hev)
  · intro h0
    have hev := congrArg (MvPolynomial.aeval (coordVal exA exC exB exD)) h0
    rw [aeval_coeffPoly, map_zero] at hev
    exact evalCoeff_two_ex_ne_zero i hev
  · intro h0
    have hev := congrArg (MvPolynomial.eval (fullVal (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) (0 : Fin 4 → ℝ))) h0
    rw [eval_quadPolyAtDepthSq, map_zero, Pi.zero_apply,
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, mul_zero, add_zero, zero_add, ex_cast_evalCoeff] at hev
    exact evalCoeff_zero_ex_ne_zero i ((Rat.cast_eq_zero (α := ℝ)).mp hev)

end Papers.arxiv_2501_13058
