module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.FiniteGaussBorel
public import Papers.arxiv_2507_17694.JacobiPineiroExamples
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Bivariate Jacobi–Piñeiro Matrix-Case Moment Truncation, Polynomials, and Biorthogonality

Formalizes the `q = 2, p = 2` matrix-case bivariate Jacobi–Piñeiro study case on
`bivariateTriangle` (`α = 0`, `γq = ![0, 1 / 2]`, `βq = ![0, 1]`, `γp = ![1, 1 / 2]`,
`βp = ![1, 1 / 2]`): strict positivity of `𝒞₂, 𝒞₃, 𝒞₄`, closed-form moment blocks `m^{i, j}`, the
`6 × 6` moment matrix `M^{[6]}` on blocks `(0, 0), (1, 0), (1, 1)` and its nonsymmetric
Gauss–Borel (`LDU`) factorization, the `2 × 2` matrix polynomials `B_{(1, 0)}`, `B_{(1, 1)}`,
`A_{(1, 0)}`, `A_{(1, 1)}`, and `6 × 6` biorthogonality over `closure bivariateTriangle` and
`bivariateTriangle`, proved under standard Lean axioms.

## Main declarations

* `jacobiPineiroEx2ConstC2`, `jacobiPineiroEx2ConstC3`, `jacobiPineiroEx2ConstC4` and `_pos`.
* `jacobiPineiro_matrixCase_momentBlock_eq`, `_one_zero`, `_zero_one`, `_two_zero`, `_one_one`,
  `_zero_two`, `jacobiPineiroEx2Moment6`, `jacobiPineiroEx2L6`, `jacobiPineiroEx2H6`,
  `jacobiPineiroEx2U6`, and `isGaussBorel_jacobiPineiroEx2Moment6`.
* `jacobiPineiroEx2PolyB6`, `jacobiPineiroEx2PolyA6`, `jacobiPineiroEx2PolyB10`,
  `jacobiPineiroEx2PolyB11`, `jacobiPineiroEx2PolyA10`, `jacobiPineiroEx2PolyA11`,
  `jacobiPineiroEx2_biorthogonality_closure`, `jacobiPineiroEx2_biorthogonality`, and
  `jacobiPineiroEx2_A11_const_sign_erratum`.

## Source correspondence and errata

* Section 6, Example 2 (`arXiv:2507.17694v2`, lines 1823–1875).
* On line 1863 of `arXiv:2507.17694v2`, the constant term of entry `(0, 1)` of `A_{(1, 1)}(x)` is
  printed with `+` instead of `-`; with `+`, its integral against row `0` of `B_{(0, 0)}(x)` is
  `𝒞₄ (45045 π / 128) (225 π² - 1217 π + 1625) > 0` (`jacobiPineiroEx2_A11_const_sign_erratum`).
-/

public section

open MeasureTheory Set
open scoped Matrix Real

namespace Papers.arxiv_2507_17694

/-! ### 1. Finite-Index Helpers and Normalization Constants `𝒞₂, 𝒞₃, 𝒞₄` -/

private lemma forall_fin_six {P : Fin 6 → Prop} :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, fun ⟨h0, h1, h2, h3, h4, h5⟩ i ↦ ?_⟩
  fin_cases i; exacts [h0, h1, h2, h3, h4, h5]

private lemma sum_fin_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ k : Fin 6, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_two]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = _; abel

private lemma grlexEquiv_symm_div2_fin6 (c : Fin 6) :
    (grlexEquiv.symm (c.1 / 2)).1 = ![(0, 0), (0, 0), (1, 0), (1, 0), (1, 1), (1, 1)] c := by
  revert c; rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [Matrix.cons_val, Fin.val_zero, Fin.val_one]
     refine (grlexRel_iff_grlexEquiv_symm _ _ _).mp ⟨by omega, ?_⟩
     simp only [triNum_zero, triNum_one]) <;> omega

private lemma mod2_fin6 (c : Fin 6) :
    (⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ![0, 1, 0, 1, 0, 1] c := by
  revert c; rw [forall_fin_six]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Normalization constant `𝒞₂ = 1 / (-286 + 95 π)` in the `q = 2, p = 2` matrix polynomials. -/
noncomputable def jacobiPineiroEx2ConstC2 : ℝ := 1 / (-286 + 95 * Real.pi)

/-- Unfolded definition of `jacobiPineiroEx2ConstC2`. -/
theorem jacobiPineiroEx2ConstC2_def :
    jacobiPineiroEx2ConstC2 = 1 / (-286 + 95 * Real.pi) := by rfl

/-- Strict positivity of `-286 + 95 π` and `jacobiPineiroEx2ConstC2`. -/
theorem jacobiPineiroEx2ConstC2_pos :
    0 < -286 + 95 * Real.pi ∧ 0 < jacobiPineiroEx2ConstC2 := by
  have hd : 0 < -286 + 95 * Real.pi := by linarith [Real.pi_gt_d4]
  exact ⟨hd, by rw [jacobiPineiroEx2ConstC2_def]; positivity⟩

/-- Normalization constant `𝒞₃ = 1 / ((11 π - 26) (-3 + π))` in the `q = 2, p = 2` polynomials. -/
noncomputable def jacobiPineiroEx2ConstC3 : ℝ := 1 / ((11 * Real.pi - 26) * (-3 + Real.pi))

/-- Unfolded definition of `jacobiPineiroEx2ConstC3`. -/
theorem jacobiPineiroEx2ConstC3_def :
    jacobiPineiroEx2ConstC3 = 1 / ((11 * Real.pi - 26) * (-3 + Real.pi)) := by rfl

/-- Strict positivity of `11 π - 26`, `-3 + π`, their product, and `jacobiPineiroEx2ConstC3`. -/
theorem jacobiPineiroEx2ConstC3_pos :
    0 < 11 * Real.pi - 26 ∧ 0 < -3 + Real.pi ∧
      0 < (11 * Real.pi - 26) * (-3 + Real.pi) ∧ 0 < jacobiPineiroEx2ConstC3 := by
  have h1 : 0 < 11 * Real.pi - 26 := by linarith [Real.pi_gt_d4]
  have h2 : 0 < -3 + Real.pi := by linarith [Real.pi_gt_d4]
  exact ⟨h1, h2, mul_pos h1 h2, by rw [jacobiPineiroEx2ConstC3_def]; positivity⟩

/-- Normalization constant `𝒞₄ = 1 / (540 π³ - 4362 π² + 11693 π - 10400)`. -/
noncomputable def jacobiPineiroEx2ConstC4 : ℝ :=
  1 / (540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400)

/-- Unfolded definition of `jacobiPineiroEx2ConstC4`. -/
theorem jacobiPineiroEx2ConstC4_def :
    jacobiPineiroEx2ConstC4 =
      1 / (540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400) := by rfl

/-- Strict positivity of `540 π³ - 4362 π² + 11693 π - 10400` and `jacobiPineiroEx2ConstC4`. -/
theorem jacobiPineiroEx2ConstC4_pos :
    0 < 540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400 ∧
      0 < jacobiPineiroEx2ConstC4 := by
  have hcube : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by decide)
  have hsq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by decide)
  have hd : 0 < 540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400 := by
    linarith [Real.pi_gt_d4, hcube, hsq]
  exact ⟨hd, by rw [jacobiPineiroEx2ConstC4_def]; positivity⟩

/-! ### 2. Moment Blocks `m^{i, j}` (`i + j ≤ 2`) and Truncated `6 × 6` Moment Matrix `M^{[6]}` -/

/-- Closed-form factorial and `π` evaluation of `jacobiPineiroMomentBlock` (`q = 2, p = 2`). -/
theorem jacobiPineiro_matrixCase_momentBlock_eq (i j : ℕ) :
    jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] i j =
      Matrix.of
        ![![(i.factorial : ℝ) * ((j + 1).factorial : ℝ) / ((i + j + 4).factorial : ℝ),
            (i.factorial : ℝ) * ((2 * j + 2).factorial : ℝ) * Real.pi /
              (2 * 4 ^ (j + 1) * ((j + 1).factorial : ℝ) * ((i + j + 3).factorial : ℝ))],
          ![2 * (i.factorial : ℝ) * ((2 * j + 4).factorial : ℝ) * 4 ^ (i + 4) *
              ((i + j + 6).factorial : ℝ) /
              (((j + 2).factorial : ℝ) * ((2 * (i + j + 6)).factorial : ℝ)),
            3 * (i.factorial : ℝ) * ((j + 1).factorial : ℝ) * 4 ^ (i + j + 4) *
              ((i + j + 5).factorial : ℝ) / ((2 * (i + j + 5)).factorial : ℝ)]] := by
  have hπ : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    rw [jacobiPineiroMomentBlock_apply_eq_gamma jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1 i j, Matrix.of_apply] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 0 + 1 + 0 + 1 + 3 =
        ((i + j + 4 : ℕ) : ℝ) + 1 by push_cast; ring,
      show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 0 + 1 + 1 = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      show (0 : ℝ) + 1 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial (j + 1),
      Real.Gamma_nat_eq_factorial 1, Real.Gamma_nat_eq_factorial (i + j + 4)]; norm_num
  · rw [show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 0 + 1 / 2 + 0 + 1 / 2 + 3 =
        ((i + j + 3 : ℕ) : ℝ) + 1 by push_cast; ring,
      show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 0 + 1 / 2 + 1 = ((j + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      show (0 : ℝ) + 1 / 2 + 1 = ((1 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_add_half_eq_factorial (j + 1),
      Real.Gamma_nat_add_half_eq_factorial 1, Real.Gamma_nat_eq_factorial (i + j + 3),
      show 2 * (j + 1) = 2 * j + 2 by omega, show (Nat.factorial (2 * 1) : ℝ) = 2 by norm_num,
      show (Nat.factorial 1 : ℝ) = 1 by norm_num, pow_one]
    have hf1 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((i + j + 3).factorial : ℝ) ≠ 0 := by positivity
    have hp4 : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    field_simp [hf1, hf2, hp4]; rw [hsq]; ring
  · rw [show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 1 / 2 + 1 + 1 + 1 + 3 =
        ((i + j + 6 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 1 / 2 + 1 + 1 = ((j + 2 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      show (1 : ℝ) + 1 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_add_half_eq_factorial (j + 2),
      Real.Gamma_nat_eq_factorial 2, Real.Gamma_nat_add_half_eq_factorial (i + j + 6),
      show 2 * (j + 2) = 2 * j + 4 by omega, show (Nat.factorial 2 : ℝ) = 2 by norm_num,
      show (4 : ℝ) ^ (i + j + 6) = 4 ^ (i + 4) * 4 ^ (j + 2) by
        rw [← pow_add, show i + 4 + (j + 2) = i + j + 6 by omega]]
    have hf1 : ((j + 2).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((i + j + 6).factorial : ℝ) ≠ 0 := by positivity
    have hf3 : ((2 * (i + j + 6)).factorial : ℝ) ≠ 0 := by positivity
    have hp1 : (4 : ℝ) ^ (j + 2) ≠ 0 := by positivity
    have hp2 : (4 : ℝ) ^ (i + 4) ≠ 0 := by positivity
    field_simp [hπ, hf1, hf2, hf3, hp1, hp2]
  · rw [show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 1 / 2 + 1 / 2 + 1 + 1 / 2 + 3 =
        ((i + j + 5 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
      show (j : ℝ) + 1 / 2 + 1 / 2 + 1 = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      show (1 : ℝ) + 1 / 2 + 1 = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial (j + 1),
      Real.Gamma_nat_add_half_eq_factorial 2, Real.Gamma_nat_add_half_eq_factorial (i + j + 5),
      show (Nat.factorial (2 * 2) : ℝ) = 24 by norm_num,
      show (Nat.factorial 2 : ℝ) = 2 by norm_num, show (4 : ℝ) ^ 2 = 16 by norm_num,
      show (4 : ℝ) ^ (i + j + 5) = 4 ^ (i + j + 4) * 4 by rw [pow_succ]]
    have hf1 : ((i + j + 5).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((2 * (i + j + 5)).factorial : ℝ) ≠ 0 := by positivity
    have hp4 : (4 : ℝ) ^ (i + j + 4) ≠ 0 := by positivity
    field_simp [hπ, hf1, hf2, hp4]; ring

/-- Exact `(1, 0)` `2 × 2` moment block `m^{1, 0}` (`q = 2, p = 2`). -/
theorem jacobiPineiro_matrixCase_momentBlock_one_zero :
    jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 1 0 =
      Matrix.of ![![(1 / 120 : ℝ), Real.pi / 96], ![64 / 45045, 16 / 3465]] := by
  rw [jacobiPineiro_matrixCase_momentBlock_eq]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (simp only [Matrix.of_apply, Matrix.cons_val]; first | (norm_num; done) | (norm_num; ring))

/-- Exact `(0, 1)` `2 × 2` moment block `m^{0, 1}` (`q = 2, p = 2`). -/
theorem jacobiPineiro_matrixCase_momentBlock_zero_one :
    jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 1 =
      Matrix.of ![![(1 / 60 : ℝ), Real.pi / 64], ![32 / 9009, 32 / 3465]] := by
  rw [jacobiPineiro_matrixCase_momentBlock_eq]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (simp only [Matrix.of_apply, Matrix.cons_val]; first | (norm_num; done) | (norm_num; ring))

/-- Exact `(2, 0)` `2 × 2` moment block `m^{2, 0}` (`q = 2, p = 2`). -/
theorem jacobiPineiro_matrixCase_momentBlock_two_zero :
    jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 2 0 =
      Matrix.of ![![(1 / 360 : ℝ), Real.pi / 240], ![256 / 675675, 64 / 45045]] := by
  rw [jacobiPineiro_matrixCase_momentBlock_eq]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (simp only [Matrix.of_apply, Matrix.cons_val]; first | (norm_num; done) | (norm_num; ring))

/-- Exact `(1, 1)` `2 × 2` moment block `m^{1, 1}` (`q = 2, p = 2`). -/
theorem jacobiPineiro_matrixCase_momentBlock_one_one :
    jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 1 1 =
      Matrix.of ![![(1 / 360 : ℝ), Real.pi / 320], ![64 / 135135, 64 / 45045]] := by
  rw [jacobiPineiro_matrixCase_momentBlock_eq]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (simp only [Matrix.of_apply, Matrix.cons_val]; first | (norm_num; done) | (norm_num; ring))

/-- Exact `(0, 2)` `2 × 2` moment block `m^{0, 2}` (`q = 2, p = 2`). -/
theorem jacobiPineiro_matrixCase_momentBlock_zero_two :
    jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 2 =
      Matrix.of ![![(1 / 120 : ℝ), Real.pi / 128], ![32 / 19305, 64 / 15015]] := by
  rw [jacobiPineiro_matrixCase_momentBlock_eq]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (simp only [Matrix.of_apply, Matrix.cons_val]; first | (norm_num; done) | (norm_num; ring))

private noncomputable abbrev ex2SignedMeasure : Fin 2 → Fin 2 → SignedMeasure (ℝ × ℝ) :=
  jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
    jacobiPineiro_matrixCase_example_admissible.1
    jacobiPineiro_matrixCase_example_admissible.2.1
    jacobiPineiro_matrixCase_example_admissible.2.2.1

/-- The `6 × 6` truncated Jacobi–Piñeiro moment matrix `M^{[6]}` (`q = 2, p = 2`) across the first
three graded-lexicographic blocks `(0, 0), (1, 0), (1, 1)`. -/
noncomputable def jacobiPineiroEx2Moment6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r c ↦
    let μ := jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
      jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1
      ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
    (∫ x in closure bivariateTriangle,
        monomialMatrixEval 2 x r.1 ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ *
          monomialMatrixEval 2 x c.1 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
        ∂μ.toJordanDecomposition.posPart) -
      (∫ x in closure bivariateTriangle,
        monomialMatrixEval 2 x r.1 ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ *
          monomialMatrixEval 2 x c.1 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
        ∂μ.toJordanDecomposition.negPart)

/-- Unfolded matrix definition of `jacobiPineiroEx2Moment6`. -/
theorem jacobiPineiroEx2Moment6_def :
    jacobiPineiroEx2Moment6 = Matrix.of fun r c ↦
      let μ := jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
        jacobiPineiro_matrixCase_example_admissible.1
        jacobiPineiro_matrixCase_example_admissible.2.1
        jacobiPineiro_matrixCase_example_admissible.2.2.1
        ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
      (∫ x in closure bivariateTriangle,
          monomialMatrixEval 2 x r.1 ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ *
            monomialMatrixEval 2 x c.1 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
          ∂μ.toJordanDecomposition.posPart) -
        (∫ x in closure bivariateTriangle,
          monomialMatrixEval 2 x r.1 ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ *
            monomialMatrixEval 2 x c.1 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
          ∂μ.toJordanDecomposition.negPart) := by rfl

/-- Entrywise formula for `jacobiPineiroEx2Moment6`. -/
@[simp, grind =]
theorem jacobiPineiroEx2Moment6_apply (r c : Fin 6) :
    jacobiPineiroEx2Moment6 r c =
      let μ := jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
        jacobiPineiro_matrixCase_example_admissible.1
        jacobiPineiro_matrixCase_example_admissible.2.1
        jacobiPineiro_matrixCase_example_admissible.2.2.1
        ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
      (∫ x in closure bivariateTriangle,
          monomialMatrixEval 2 x r.1 ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ *
            monomialMatrixEval 2 x c.1 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
          ∂μ.toJordanDecomposition.posPart) -
        (∫ x in closure bivariateTriangle,
          monomialMatrixEval 2 x r.1 ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ *
            monomialMatrixEval 2 x c.1 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
          ∂μ.toJordanDecomposition.negPart) := by rfl

/-- Entrywise identification of `jacobiPineiroEx2Moment6` with `jacobiPineiroMomentBlock`. -/
theorem jacobiPineiroEx2Moment6_apply_eq_momentBlock (r c : Fin 6) :
    jacobiPineiroEx2Moment6 r c =
      jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
        (((grlexEquiv.symm (r.1 / 2)).1.1 - (grlexEquiv.symm (r.1 / 2)).1.2) +
          ((grlexEquiv.symm (c.1 / 2)).1.1 - (grlexEquiv.symm (c.1 / 2)).1.2))
        ((grlexEquiv.symm (r.1 / 2)).1.2 + (grlexEquiv.symm (c.1 / 2)).1.2)
        ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩ := by
  let pr := (grlexEquiv.symm (r.1 / 2)).1; let pc := (grlexEquiv.symm (c.1 / 2)).1
  have hfun : (fun x : ℝ × ℝ ↦ monomialMatrixEval 2 x r.1 ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ *
        monomialMatrixEval 2 x c.1 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩) =
      fun x : ℝ × ℝ ↦ x.1 ^ ((pr.1 - pr.2) + (pc.1 - pc.2)) * x.2 ^ (pr.2 + pc.2) := by
    ext x; rw [monomialMatrixEval_apply, monomialMatrixEval_apply, monomialMatrix_apply,
      monomialMatrix_apply]
    simp only [↓reduceIte, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, pr, pc, pow_add]; ring
  rw [jacobiPineiroEx2Moment6_apply]; dsimp only
  rw [hfun, integral_closure_monomial_jacobiPineiroSignedMeasureMatrix]

/-- Matrix-integral representation of `jacobiPineiroEx2Moment6` summing over `b, a : Fin 2`. -/
theorem jacobiPineiroEx2Moment6_eq_monomialMatrixEval_integral :
    jacobiPineiroEx2Moment6 =
      Matrix.of fun r c : Fin 6 ↦
        ∑ b : Fin 2, ∑ a : Fin 2,
          ((∫ x in closure bivariateTriangle,
              monomialMatrixEval 2 x r.1 b * monomialMatrixEval 2 x c.1 a
              ∂(jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
                jacobiPineiro_matrixCase_example_admissible.1
                jacobiPineiro_matrixCase_example_admissible.2.1
                jacobiPineiro_matrixCase_example_admissible.2.2.1
                b a).toJordanDecomposition.posPart) -
            (∫ x in closure bivariateTriangle,
              monomialMatrixEval 2 x r.1 b * monomialMatrixEval 2 x c.1 a
              ∂(jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
                jacobiPineiro_matrixCase_example_admissible.1
                jacobiPineiro_matrixCase_example_admissible.2.1
                jacobiPineiro_matrixCase_example_admissible.2.2.1
                b a).toJordanDecomposition.negPart)) := by
  have hv (n : ℕ) (k : Fin 2) (h : n % 2 ≠ (k : ℕ)) (x : ℝ × ℝ) :
      monomialMatrixEval 2 x n k = 0 := by
    rw [monomialMatrixEval_apply, monomialMatrix_apply,
      ite_eq_right_iff.mpr (fun hk ↦ False.elim (h hk)), map_zero]
  refine Matrix.ext fun r c ↦ ?_
  let br : Fin 2 := ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩
  let ac : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
  rw [Matrix.of_apply, Finset.sum_eq_single br]
  · rw [Finset.sum_eq_single ac]
    · rfl
    · intro a _ hne
      simp_rw [hv c.1 a (fun hEq ↦ hne (Fin.ext hEq.symm)), mul_zero]; simp
    · exact fun hac ↦ False.elim (hac (Finset.mem_univ ac))
  · intro b _ hne; refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp_rw [hv r.1 b (fun hEq ↦ hne (Fin.ext hEq.symm)), zero_mul]; simp
  · exact fun hbr ↦ False.elim (hbr (Finset.mem_univ br))

/-- Explicit evaluation of all 36 entries of `jacobiPineiroEx2Moment6` in `ℚ[π]`. -/
theorem jacobiPineiroEx2Moment6_eq :
    jacobiPineiroEx2Moment6 =
      Matrix.of
        ![![(1 / 24 : ℝ), Real.pi / 24, 1 / 120, Real.pi / 96, 1 / 60, Real.pi / 64],
          ![32 / 3465, 8 / 315, 64 / 45045, 16 / 3465, 32 / 9009, 32 / 3465],
          ![1 / 120, Real.pi / 96, 1 / 360, Real.pi / 240, 1 / 360, Real.pi / 320],
          ![64 / 45045, 16 / 3465, 256 / 675675, 64 / 45045, 64 / 135135, 64 / 45045],
          ![1 / 60, Real.pi / 64, 1 / 360, Real.pi / 320, 1 / 120, Real.pi / 128],
          ![32 / 9009, 32 / 3465, 64 / 135135, 64 / 45045, 32 / 19305, 64 / 15015]] := by
  refine Matrix.ext (forall_fin_six.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
    (rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [jacobiPineiroEx2Moment6_apply_eq_momentBlock]
       simp only [grlexEquiv_symm_div2_fin6, mod2_fin6, jacobiPineiro_matrixCase_momentBlock_eq,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
         Matrix.cons_val]
       first | (norm_num; done) | (norm_num; ring)))

/-! ### 3. Nonsymmetric Gauss–Borel (`LDU`) Factorization of `M^{[6]}` -/

/-- Entry table of the `6 × 6` unit-lower-triangular factor `(S⁻¹)^{[6]}` (`q = 2, p = 2`). -/
noncomputable abbrev jacobiPineiroEx2L6Entries : Fin 6 → Fin 6 → ℝ :=
  ![![1, 0, 0, 0, 0, 0], ![256 / 1155, 1, 0, 0, 0, 0],
    ![1 / 5, -231 * Real.pi / (256 * (-11 + 4 * Real.pi)), 1, 0, 0, 0],
    ![512 / 15015, 2 * (-13 + 4 * Real.pi) / (13 * (-11 + 4 * Real.pi)),
      2048 * (-65 + 22 * Real.pi) / (3003 * (-286 + 95 * Real.pi)), 1, 0, 0],
    ![2 / 5, 231 * Real.pi / (512 * (-11 + 4 * Real.pi)), -1 / 2, 0, 1, 0],
    ![256 / 3003, 4 * (-13 + 5 * Real.pi) / (13 * (-11 + 4 * Real.pi)),
      256 * (247 - 80 * Real.pi) / (3003 * (-286 + 95 * Real.pi)),
      -(60 * Real.pi ^ 2 - 319 * Real.pi + 416) /
        (12 * ((11 * Real.pi - 26) * (-3 + Real.pi))),
      512 * (180 * Real.pi ^ 2 - 959 * Real.pi + 1261) /
        (45045 * ((11 * Real.pi - 26) * (-3 + Real.pi))), 1]]

/-- Explicit `6 × 6` unit-lower-triangular Gauss–Borel factor `(S⁻¹)^{[6]}` of `M^{[6]}`. -/
noncomputable def jacobiPineiroEx2L6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of jacobiPineiroEx2L6Entries

/-- Unfolded matrix definition of `jacobiPineiroEx2L6`. -/
theorem jacobiPineiroEx2L6_def :
    jacobiPineiroEx2L6 = Matrix.of jacobiPineiroEx2L6Entries := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx2L6`. -/
@[simp, grind =] theorem jacobiPineiroEx2L6_apply (r c : Fin 6) :
    jacobiPineiroEx2L6 r c = jacobiPineiroEx2L6Entries r c := by rfl

/-- Diagonal pivot table `H^{[6]}` of `M^{[6]}` (`q = 2, p = 2`). -/
noncomputable abbrev jacobiPineiroEx2H6Entries : Fin 6 → ℝ :=
  ![1 / 24, -8 * (-11 + 4 * Real.pi) / 3465,
    (-286 + 95 * Real.pi) / (23400 * (-11 + 4 * Real.pi)),
    -32 * ((11 * Real.pi - 26) * (-3 + Real.pi)) / (15015 * (-286 + 95 * Real.pi)), 1 / 720,
    -4 * (540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400) /
      (675675 * ((11 * Real.pi - 26) * (-3 + Real.pi)))]

/-- Diagonal pivot vector `H^{[6]}` of `M^{[6]}` (`q = 2, p = 2`). -/
noncomputable def jacobiPineiroEx2H6 : Fin 6 → ℝ := jacobiPineiroEx2H6Entries

/-- Unfolded vector definition of `jacobiPineiroEx2H6`. -/
theorem jacobiPineiroEx2H6_def : jacobiPineiroEx2H6 = jacobiPineiroEx2H6Entries := by rfl

/-- Component lookup formula for `jacobiPineiroEx2H6`. -/
@[simp, grind =] theorem jacobiPineiroEx2H6_apply (k : Fin 6) :
    jacobiPineiroEx2H6 k = jacobiPineiroEx2H6Entries k := by rfl

/-- Entry table of the `6 × 6` upper-unitriangular factor `(S̄⁻ᵀ)^{[6]}` (`q = 2, p = 2`). -/
noncomputable abbrev jacobiPineiroEx2U6Entries : Fin 6 → Fin 6 → ℝ :=
  ![![1, Real.pi, 1 / 5, Real.pi / 4, 2 / 5, 3 * Real.pi / 8],
    ![0, 1, 12 / (65 * (-11 + 4 * Real.pi)), (-2 + Real.pi) / (-11 + 4 * Real.pi),
      4 / (65 * (-11 + 4 * Real.pi)), (-8 + 3 * Real.pi) / (2 * (-11 + 4 * Real.pi))],
    ![0, 0, 1, 585 * Real.pi * (-3 + Real.pi) / (4 * (-286 + 95 * Real.pi)),
      11 * (13 - 5 * Real.pi) / (-286 + 95 * Real.pi),
      195 * Real.pi * (8 - 3 * Real.pi) / (8 * (-286 + 95 * Real.pi))],
    ![0, 0, 0, 1, 8 * (13 - 5 * Real.pi) / (45 * ((11 * Real.pi - 26) * (-3 + Real.pi))),
      (8 - 3 * Real.pi) / (6 * (-3 + Real.pi))],
    ![0, 0, 0, 0, 1, 9 * Real.pi / 8], ![0, 0, 0, 0, 0, 1]]

/-- Explicit `6 × 6` upper-unitriangular Gauss–Borel factor `(S̄⁻ᵀ)^{[6]}` of `M^{[6]}`. -/
noncomputable def jacobiPineiroEx2U6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of jacobiPineiroEx2U6Entries

/-- Unfolded matrix definition of `jacobiPineiroEx2U6`. -/
theorem jacobiPineiroEx2U6_def :
    jacobiPineiroEx2U6 = Matrix.of jacobiPineiroEx2U6Entries := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx2U6`. -/
@[simp, grind =] theorem jacobiPineiroEx2U6_apply (r c : Fin 6) :
    jacobiPineiroEx2U6 r c = jacobiPineiroEx2U6Entries r c := by rfl

private noncomputable abbrev ex2HS6Entries : Fin 6 → Fin 6 → ℝ :=
  ![![1 / 24, Real.pi / 24, 1 / 120, Real.pi / 96, 1 / 60, Real.pi / 64],
    ![0, -8 * (-11 + 4 * Real.pi) / 3465, -32 / 75075, 8 * (2 - Real.pi) / 3465,
      -32 / 225225, 4 * (8 - 3 * Real.pi) / 3465],
    ![0, 0, (-286 + 95 * Real.pi) / (23400 * (-11 + 4 * Real.pi)),
      Real.pi * (-3 + Real.pi) / (160 * (-11 + 4 * Real.pi)),
      11 * (13 - 5 * Real.pi) / (23400 * (-11 + 4 * Real.pi)),
      Real.pi * (8 - 3 * Real.pi) / (960 * (-11 + 4 * Real.pi))],
    ![0, 0, 0, -32 * ((11 * Real.pi - 26) * (-3 + Real.pi)) / (15015 * (-286 + 95 * Real.pi)),
      -256 * (13 - 5 * Real.pi) / (675675 * (-286 + 95 * Real.pi)),
      -16 * (11 * Real.pi - 26) * (8 - 3 * Real.pi) / (45045 * (-286 + 95 * Real.pi))],
    ![0, 0, 0, 0, 1 / 720, Real.pi / 640],
    ![0, 0, 0, 0, 0,
      -4 * (540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400) /
        (675675 * ((11 * Real.pi - 26) * (-3 + Real.pi)))]]

private lemma diagonal_jacobiPineiroEx2H6_mul_U6 :
    Matrix.diagonal jacobiPineiroEx2H6 * jacobiPineiroEx2U6 = Matrix.of ex2HS6Entries := by
  have hd1 : -11 + 4 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC1_pos.1.ne'
  have hd2 : -286 + 95 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC2_pos.1.ne'
  have hd3a : 11 * Real.pi - 26 ≠ 0 := jacobiPineiroEx2ConstC3_pos.1.ne'
  have hd3b : -3 + Real.pi ≠ 0 := jacobiPineiroEx2ConstC3_pos.2.1.ne'
  refine Matrix.ext (forall_fin_six.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
    (rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [Matrix.diagonal_mul, jacobiPineiroEx2H6_apply, jacobiPineiroEx2U6_apply,
        Matrix.of_apply, jacobiPineiroEx2H6Entries, jacobiPineiroEx2U6Entries, ex2HS6Entries,
        Matrix.cons_val]
       first | (norm_num; done) | (field_simp [hd1, hd2, hd3a, hd3b]; done) |
         (field_simp [hd1, hd2, hd3a, hd3b]; ring)))

/-- **Exact nonsymmetric Gauss–Borel (`LDU`) factorization of `jacobiPineiroEx2Moment6`**. -/
theorem isGaussBorel_jacobiPineiroEx2Moment6 :
    jacobiPineiroEx2Moment6.IsGaussBorel
      jacobiPineiroEx2L6 jacobiPineiroEx2H6 jacobiPineiroEx2U6 := by
  have hp1 : 0 < -11 + Real.pi * 4 := by linarith [jacobiPineiroEx2ConstC1_pos.1]
  have hp2 : 0 < -286 + Real.pi * 95 := by linarith [jacobiPineiroEx2ConstC2_pos.1]
  have hp3a : 0 < -26 + Real.pi * 11 := by linarith [jacobiPineiroEx2ConstC3_pos.1]
  have hp3b : 0 < -3 + Real.pi := jacobiPineiroEx2ConstC3_pos.2.1
  have hp4 : 0 < 540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400 :=
    jacobiPineiroEx2ConstC4_pos.1
  have hp12 : 0 < 3146 - Real.pi * 2189 + Real.pi ^ 2 * 380 := by
    have : 3146 - Real.pi * 2189 + Real.pi ^ 2 * 380 =
        (-11 + Real.pi * 4) * (-286 + Real.pi * 95) := by ring
    rw [this]; positivity
  have hp23 : 0 < 7436 - Real.pi * 5616 + Real.pi ^ 2 * 1045 := by
    have : 7436 - Real.pi * 5616 + Real.pi ^ 2 * 1045 =
        (-286 + Real.pi * 95) * (-26 + Real.pi * 11) := by ring
    rw [this]; positivity
  have hp3ab : 0 < 78 - Real.pi * 59 + Real.pi ^ 2 * 11 := by
    have : 78 - Real.pi * 59 + Real.pi ^ 2 * 11 =
        (-26 + Real.pi * 11) * (-3 + Real.pi) := by ring
    rw [this]; positivity
  rw [Matrix.isGaussBorel_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnitLowerTriangular_def]; refine ⟨?_, ?_⟩
    · change ∀ i j : Fin 6, i < j → jacobiPineiroEx2L6 i j = 0
      rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [forall_fin_six]; simp only [Fin.lt_def, Fin.val_zero, Fin.val_one,
          jacobiPineiroEx2L6_apply, jacobiPineiroEx2L6Entries, Matrix.cons_val]; norm_num)
    · rw [forall_fin_six]
      simp only [jacobiPineiroEx2L6_apply, jacobiPineiroEx2L6Entries, Matrix.cons_val]; norm_num
  · rw [Matrix.isUpperUnitriangular_def]; refine ⟨?_, ?_⟩
    · change ∀ i j : Fin 6, j < i → jacobiPineiroEx2U6 i j = 0
      rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [forall_fin_six]; simp only [Fin.lt_def, Fin.val_zero, Fin.val_one,
          jacobiPineiroEx2U6_apply, jacobiPineiroEx2U6Entries, Matrix.cons_val]; norm_num)
    · rw [forall_fin_six]
      simp only [jacobiPineiroEx2U6_apply, jacobiPineiroEx2U6Entries, Matrix.cons_val]; norm_num
  · rw [forall_fin_six]
    simp only [isUnit_iff_ne_zero, jacobiPineiroEx2H6_apply, jacobiPineiroEx2H6Entries,
      Matrix.cons_val]
    have h1' : 0 < -11 + 4 * Real.pi := jacobiPineiroEx2ConstC1_pos.1
    have h2' : 0 < -286 + 95 * Real.pi := jacobiPineiroEx2ConstC2_pos.1
    have h3a' : 0 < 11 * Real.pi - 26 := jacobiPineiroEx2ConstC3_pos.1
    exact ⟨by norm_num, by positivity, by positivity,
      div_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (by positivity), by norm_num,
      div_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (by positivity)⟩
  · rw [jacobiPineiroEx2Moment6_eq, Matrix.mul_assoc, diagonal_jacobiPineiroEx2H6_mul_U6]
    have hd1' : -11 + 4 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC1_pos.1.ne'
    have hd2' : -286 + 95 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC2_pos.1.ne'
    have hd3a' : 11 * Real.pi - 26 ≠ 0 := jacobiPineiroEx2ConstC3_pos.1.ne'
    have hd3b' : -3 + Real.pi ≠ 0 := hp3b.ne'
    refine Matrix.ext (forall_fin_six.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
      (rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Matrix.mul_apply, sum_fin_six, jacobiPineiroEx2L6_apply, Matrix.of_apply,
           jacobiPineiroEx2L6Entries, ex2HS6Entries, Matrix.cons_val, zero_mul, mul_zero, add_zero]
         first
         | done
         | (norm_num; done)
         | (generalize hd1_eq : (-11 + 4 * Real.pi) = x1
            generalize hd2_eq : (-286 + 95 * Real.pi) = x2
            generalize hd3a_eq : (11 * Real.pi - 26) = x3a
            generalize hd3b_eq : (-3 + Real.pi) = x3b
            have hx1 : x1 ≠ 0 := hd1_eq ▸ hd1'
            have hx2 : x2 ≠ 0 := hd2_eq ▸ hd2'
            have hx3a : x3a ≠ 0 := hd3a_eq ▸ hd3a'
            have hx3b : x3b ≠ 0 := hd3b_eq ▸ hd3b'
            field_simp (disch := assumption); subst x1 x2 x3a x3b; ring1)))

/-- Every leading principal minor of `jacobiPineiroEx2Moment6` of order `k ≤ 6` is nonzero. -/
theorem leadingPrincipalMinor_jacobiPineiroEx2Moment6_ne_zero {k : ℕ} (hk : k ≤ 6) :
    jacobiPineiroEx2Moment6.leadingPrincipalMinor hk ≠ 0 :=
  isGaussBorel_jacobiPineiroEx2Moment6.leadingPrincipalMinor_ne_zero hk

/-! ### 4. Matrix Polynomials `B_{(1,0)}, B_{(1,1)}, A_{(1,0)}, A_{(1,1)}` and Biorthogonality -/

private noncomputable abbrev ex2S6Entries : Fin 6 → Fin 6 → ℝ :=
  ![![1, 0, 0, 0, 0, 0], ![-256 / 1155, 1, 0, 0, 0, 0],
    ![-jacobiPineiroEx2ConstC1 / 5 * (-11 + 5 * Real.pi),
      jacobiPineiroEx2ConstC1 * (231 * Real.pi / 256), 1, 0, 0, 0],
    ![jacobiPineiroEx2ConstC2 * (1024 * Real.pi / 273 - 4096 / 385),
      -2 * jacobiPineiroEx2ConstC2 * (9 * Real.pi - 26),
      -jacobiPineiroEx2ConstC2 * (2048 / 3003 * (-65 + 22 * Real.pi)), 1, 0, 0],
    ![-1 / 2, 0, 1 / 2, 0, 1, 0],
    ![jacobiPineiroEx2ConstC3 *
        (1024 / 1001 * Real.pi ^ 2 - 241408 / 45045 * Real.pi + 24064 / 3465),
      -jacobiPineiroEx2ConstC3 / 6 * (30 * Real.pi ^ 2 - 159 * Real.pi + 208),
      -jacobiPineiroEx2ConstC3 * (512 / 45045 * (90 * Real.pi ^ 2 - 467 * Real.pi + 598)),
      jacobiPineiroEx2ConstC3 / 12 * (60 * Real.pi ^ 2 - 319 * Real.pi + 416),
      -jacobiPineiroEx2ConstC3 * (512 / 45045 * (180 * Real.pi ^ 2 - 959 * Real.pi + 1261)), 1]]

private noncomputable abbrev ex2V6Entries : Fin 6 → Fin 6 → ℝ :=
  ![![24, jacobiPineiroEx2ConstC1 * (3465 * Real.pi / 8),
      jacobiPineiroEx2ConstC2 * (-360 * (40 * Real.pi - 143)),
      -jacobiPineiroEx2ConstC3 * (45045 * Real.pi / 128) * (-91 + 30 * Real.pi),
      -48 * jacobiPineiroEx2ConstC3 * (75 * Real.pi ^ 2 - 424 * Real.pi + 585),
      -jacobiPineiroEx2ConstC4 *
        (135135 * Real.pi / 32 * (225 * Real.pi ^ 2 - 1217 * Real.pi + 1625))],
    ![0, -jacobiPineiroEx2ConstC1 * (3465 / 8), -4320 * jacobiPineiroEx2ConstC2,
      jacobiPineiroEx2ConstC3 * (-195195 / 8 + 255255 * Real.pi / 32),
      jacobiPineiroEx2ConstC3 * (-64 * (7 * Real.pi - 17)),
      jacobiPineiroEx2ConstC4 * (45045 / 8 * (144 * Real.pi ^ 2 - 779 * Real.pi + 1040))],
    ![0, 0, jacobiPineiroEx2ConstC2 * (23400 * (-11 + 4 * Real.pi)),
      8783775 * Real.pi / (128 * (11 * Real.pi - 26)),
      720 * (-13 + 5 * Real.pi) / (11 * Real.pi - 26),
      jacobiPineiroEx2ConstC4 * (6081075 / 32 * (-13 + 5 * Real.pi) * Real.pi * (-3 + Real.pi))],
    ![0, 0, 0, -jacobiPineiroEx2ConstC3 * (15015 / 32 * (-286 + 95 * Real.pi)),
      jacobiPineiroEx2ConstC3 * (128 * (-13 + 5 * Real.pi)),
      -jacobiPineiroEx2ConstC4 * (45045 / 8 * (135 * Real.pi ^ 2 - 752 * Real.pi + 1040))],
    ![0, 0, 0, 0, 720,
      jacobiPineiroEx2ConstC4 * (6081075 * Real.pi / (32 * jacobiPineiroEx2ConstC3))],
    ![0, 0, 0, 0, 0, -jacobiPineiroEx2ConstC4 * (675675 / (4 * jacobiPineiroEx2ConstC3))]]

private lemma ex2S6_eq_inv : jacobiPineiroEx2L6⁻¹ = Matrix.of ex2S6Entries := by
  have hd1 : -11 + Real.pi * 4 ≠ 0 := by linarith [jacobiPineiroEx2ConstC1_pos.1]
  have hd1' : -11 + 4 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC1_pos.1.ne'
  have hd2 : -286 + Real.pi * 95 ≠ 0 := by linarith [jacobiPineiroEx2ConstC2_pos.1]
  have hd2' : -286 + 95 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC2_pos.1.ne'
  have hd3a : -26 + Real.pi * 11 ≠ 0 := by linarith [jacobiPineiroEx2ConstC3_pos.1]
  have hd3a' : 11 * Real.pi - 26 ≠ 0 := jacobiPineiroEx2ConstC3_pos.1.ne'
  have hd3b : -3 + Real.pi ≠ 0 := jacobiPineiroEx2ConstC3_pos.2.1.ne'
  refine Matrix.inv_eq_left_inv ?_
  refine Matrix.ext (forall_fin_six.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
    (rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (conv_rhs => norm_num [Matrix.one_apply]
       simp only [Matrix.mul_apply, sum_fin_six, Matrix.of_apply, jacobiPineiroEx2L6_apply,
         jacobiPineiroEx2L6Entries, ex2S6Entries, Matrix.cons_val, jacobiPineiroEx2ConstC1_def,
         jacobiPineiroEx2ConstC2_def, jacobiPineiroEx2ConstC3_def, zero_mul, mul_zero, add_zero,
         zero_add]
       first
       | done
       | (norm_num; done)
       | (field_simp (disch := first | assumption | positivity |
           (intro h; push_cast at h; norm_num at h; linarith [Real.pi_gt_d4])); done)
       | (field_simp (disch := first | assumption | positivity |
           (intro h; push_cast at h; norm_num at h; linarith [Real.pi_gt_d4])); ring1)))

private lemma ex2V6_eq :
    jacobiPineiroEx2U6⁻¹ * Matrix.diagonal (fun k ↦ (jacobiPineiroEx2H6 k)⁻¹) =
      Matrix.of ex2V6Entries := by
  have hd1' : -11 + 4 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC1_pos.1.ne'
  have hd2' : -286 + 95 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC2_pos.1.ne'
  have hd3a' : 11 * Real.pi - 26 ≠ 0 := jacobiPineiroEx2ConstC3_pos.1.ne'
  have hd3b' : -3 + Real.pi ≠ 0 := jacobiPineiroEx2ConstC3_pos.2.1.ne'
  have hd4 : 540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400 ≠ 0 :=
    jacobiPineiroEx2ConstC4_pos.1.ne'
  have hprod : Matrix.of ex2HS6Entries * Matrix.of ex2V6Entries = 1 := by
    refine Matrix.ext (forall_fin_six.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
      (rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (conv_rhs => norm_num [Matrix.one_apply]
         simp only [Matrix.mul_apply, sum_fin_six, Matrix.of_apply, ex2HS6Entries, ex2V6Entries,
           Matrix.cons_val, jacobiPineiroEx2ConstC1_def, jacobiPineiroEx2ConstC2_def,
           jacobiPineiroEx2ConstC3_def, jacobiPineiroEx2ConstC4_def, zero_mul, mul_zero, add_zero,
           zero_add]
         first
         | done
         | (norm_num; done)
         | (generalize hd1_eq : (-11 + 4 * Real.pi) = x1
            generalize hd2_eq : (-286 + 95 * Real.pi) = x2
            generalize hd3a_eq : (11 * Real.pi - 26) = x3a
            generalize hd3b_eq : (-3 + Real.pi) = x3b
            generalize hd4_eq :
              (540 * Real.pi ^ 3 - 4362 * Real.pi ^ 2 + 11693 * Real.pi - 10400) = x4
            have hx1 : x1 ≠ 0 := hd1_eq ▸ hd1'
            have hx2 : x2 ≠ 0 := hd2_eq ▸ hd2'
            have hx3a : x3a ≠ 0 := hd3a_eq ▸ hd3a'
            have hx3b : x3b ≠ 0 := hd3b_eq ▸ hd3b'
            have hx4 : x4 ≠ 0 := hd4_eq ▸ hd4
            field_simp (disch := assumption); subst x1 x2 x3a x3b x4; ring1)))
  rw [← diagonal_jacobiPineiroEx2H6_mul_U6] at hprod
  have hdiag : Matrix.diagonal (fun k ↦ (jacobiPineiroEx2H6 k)⁻¹) *
      Matrix.diagonal jacobiPineiroEx2H6 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 6) (α := ℝ) using 2
    ext k; exact inv_mul_cancel₀ (isGaussBorel_jacobiPineiroEx2Moment6.diag_ne_zero k)
  calc
    jacobiPineiroEx2U6⁻¹ * Matrix.diagonal (fun k ↦ (jacobiPineiroEx2H6 k)⁻¹)
      = jacobiPineiroEx2U6⁻¹ * Matrix.diagonal (fun k ↦ (jacobiPineiroEx2H6 k)⁻¹) *
          (Matrix.diagonal jacobiPineiroEx2H6 * jacobiPineiroEx2U6 * Matrix.of ex2V6Entries) := by
            rw [hprod, Matrix.mul_one]
    _ = jacobiPineiroEx2U6⁻¹ *
          (Matrix.diagonal (fun k ↦ (jacobiPineiroEx2H6 k)⁻¹) *
            Matrix.diagonal jacobiPineiroEx2H6) *
          jacobiPineiroEx2U6 * Matrix.of ex2V6Entries := by simp only [Matrix.mul_assoc]
    _ = Matrix.of ex2V6Entries := by
          rw [hdiag, Matrix.mul_one,
            isGaussBorel_jacobiPineiroEx2Moment6.isUpperUnitriangular.inv_mul, Matrix.one_mul]

/-- Truncated `6 × 2` type-II polynomial matrix `(B(x))^{[6]} = (S)^{[6]} (X_{[2]}(x))^{[6]}`
(`q = 2, p = 2`). -/
noncomputable def jacobiPineiroEx2PolyB6 : Matrix (Fin 6) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  (jacobiPineiroEx2L6⁻¹.map MvPolynomial.C) *
    Matrix.of (fun (r : Fin 6) (b : Fin 2) ↦ monomialMatrix 2 r.1 b)

/-- Unfolded matrix definition of `jacobiPineiroEx2PolyB6`. -/
theorem jacobiPineiroEx2PolyB6_def :
    jacobiPineiroEx2PolyB6 =
      (jacobiPineiroEx2L6⁻¹.map MvPolynomial.C) *
        Matrix.of (fun (r : Fin 6) (b : Fin 2) ↦ monomialMatrix 2 r.1 b) := by rfl

/-- Truncated `2 × 6` type-I polynomial matrix
`(A(x))^{[6]} = (X_{[2]}(x)ᵀ)^{[6]} (S̄ᵀ H⁻¹)^{[6]}` (`q = 2, p = 2`). -/
noncomputable def jacobiPineiroEx2PolyA6 : Matrix (Fin 2) (Fin 6) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of (fun (a : Fin 2) (c : Fin 6) ↦ monomialMatrix 2 c.1 a) *
    ((jacobiPineiroEx2U6⁻¹ * Matrix.diagonal (fun i ↦ (jacobiPineiroEx2H6 i)⁻¹)).map
      MvPolynomial.C)

/-- Unfolded matrix definition of `jacobiPineiroEx2PolyA6`. -/
theorem jacobiPineiroEx2PolyA6_def :
    jacobiPineiroEx2PolyA6 =
      Matrix.of (fun (a : Fin 2) (c : Fin 6) ↦ monomialMatrix 2 c.1 a) *
        ((jacobiPineiroEx2U6⁻¹ * Matrix.diagonal (fun i ↦ (jacobiPineiroEx2H6 i)⁻¹)).map
          MvPolynomial.C) := by rfl

private lemma polyB6_eq_sum (m : Fin 6) (b : Fin 2) :
    jacobiPineiroEx2PolyB6 m b =
      ∑ r : Fin 6, MvPolynomial.C (ex2S6Entries m r) * monomialMatrix 2 r.1 b := by
  rw [jacobiPineiroEx2PolyB6_def, ex2S6_eq_inv, Matrix.mul_apply]
  simp only [Matrix.map_apply, Matrix.of_apply]

private lemma polyA6_eq_sum (a : Fin 2) (n : Fin 6) :
    jacobiPineiroEx2PolyA6 a n =
      ∑ c : Fin 6, monomialMatrix 2 c.1 a * MvPolynomial.C (ex2V6Entries c n) := by
  rw [jacobiPineiroEx2PolyA6_def, ex2V6_eq, Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.map_apply]

private lemma monomialMatrix_two_zero_fin6 (c : Fin 6) :
    monomialMatrix 2 c.1 0 = ![1, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1, 0] c := by
  revert c; rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [monomialMatrix_apply, grlexEquiv_symm_div2_fin6]
     simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val]; norm_num)

private lemma monomialMatrix_two_one_fin6 (c : Fin 6) :
    monomialMatrix 2 c.1 1 = ![0, 1, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1] c := by
  revert c; rw [forall_fin_six]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [monomialMatrix_apply, grlexEquiv_symm_div2_fin6]
     simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val]; norm_num)

private lemma polyB6_eval_entry (m : Fin 6) (b : Fin 2) :
    jacobiPineiroEx2PolyB6 m b =
      if b = 0 then
        MvPolynomial.C (ex2S6Entries m 0) +
          MvPolynomial.C (ex2S6Entries m 2) * MvPolynomial.X 0 +
          MvPolynomial.C (ex2S6Entries m 4) * MvPolynomial.X 1
      else
        MvPolynomial.C (ex2S6Entries m 1) +
          MvPolynomial.C (ex2S6Entries m 3) * MvPolynomial.X 0 +
          MvPolynomial.C (ex2S6Entries m 5) * MvPolynomial.X 1 := by
  fin_cases b
  · rw [polyB6_eq_sum, sum_fin_six]
    simp only [Fin.zero_eta, ↓reduceIte, monomialMatrix_two_zero_fin6, Matrix.cons_val, mul_one,
      mul_zero, add_zero]
  · rw [polyB6_eq_sum, sum_fin_six]
    simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, monomialMatrix_two_one_fin6, Matrix.cons_val,
      mul_one, mul_zero, add_zero, zero_add]

private lemma polyA6_eval_entry (a : Fin 2) (n : Fin 6) :
    jacobiPineiroEx2PolyA6 a n =
      if a = 0 then
        MvPolynomial.C (ex2V6Entries 0 n) +
          MvPolynomial.C (ex2V6Entries 2 n) * MvPolynomial.X 0 +
          MvPolynomial.C (ex2V6Entries 4 n) * MvPolynomial.X 1
      else
        MvPolynomial.C (ex2V6Entries 1 n) +
          MvPolynomial.C (ex2V6Entries 3 n) * MvPolynomial.X 0 +
          MvPolynomial.C (ex2V6Entries 5 n) * MvPolynomial.X 1 := by
  fin_cases a
  · rw [polyA6_eq_sum, sum_fin_six]
    simp only [Fin.zero_eta, ↓reduceIte, monomialMatrix_two_zero_fin6, Matrix.cons_val, one_mul,
      zero_mul, add_zero]; ring
  · rw [polyA6_eq_sum, sum_fin_six]
    simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, monomialMatrix_two_one_fin6, Matrix.cons_val,
      one_mul, zero_mul, add_zero, zero_add]; ring

private lemma fin6_cast2 (r : Fin 2) : Fin.castLE (by decide) r = (![0, 1] r : Fin 6) := by
  fin_cases r <;> rfl

private lemma fin6_add2 (r : Fin 2) : (⟨2 + r.1, by omega⟩ : Fin 6) = ![2, 3] r := by
  fin_cases r <;> rfl

private lemma fin6_add4 (r : Fin 2) : (⟨4 + r.1, by omega⟩ : Fin 6) = ![4, 5] r := by
  fin_cases r <;> rfl

/-- The leading `(0, 0)` `2 × 2` block of `jacobiPineiroEx2PolyB6` coincides with
`jacobiPineiroEx2PolyB00`. -/
theorem jacobiPineiroEx2PolyB6_block0_eq_B00 :
    Matrix.of (fun r b : Fin 2 ↦ jacobiPineiroEx2PolyB6 (Fin.castLE (by decide) r) b) =
      jacobiPineiroEx2PolyB00 := by
  rw [jacobiPineiroEx2PolyB00_eq]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (rw [Matrix.of_apply, Matrix.of_apply, fin6_cast2, polyB6_eval_entry]
     dsimp only [ex2S6Entries, Matrix.cons_val]; simp)

/-- The leading `(0, 0)` `2 × 2` block of `jacobiPineiroEx2PolyA6` coincides with
`jacobiPineiroEx2PolyA00`. -/
theorem jacobiPineiroEx2PolyA6_block0_eq_A00 :
    Matrix.of (fun a c : Fin 2 ↦ jacobiPineiroEx2PolyA6 a (Fin.castLE (by decide) c)) =
      jacobiPineiroEx2PolyA00 := by
  rw [jacobiPineiroEx2PolyA00_eq]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (rw [Matrix.of_apply, Matrix.of_apply, fin6_cast2, polyA6_eval_entry]
     dsimp only [ex2V6Entries, Matrix.cons_val]; simp)

/-- The `(1, 0)` `2 × 2` type-II matrix polynomial `B_{(1, 0)}(x)` (rows `2, 3` of `B^{[6]}`). -/
noncomputable def jacobiPineiroEx2PolyB10 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun r b ↦ jacobiPineiroEx2PolyB6 ⟨2 + r.1, by omega⟩ b

/-- Unfolded matrix definition of `jacobiPineiroEx2PolyB10`. -/
theorem jacobiPineiroEx2PolyB10_def :
    jacobiPineiroEx2PolyB10 =
      Matrix.of fun r b ↦ jacobiPineiroEx2PolyB6 ⟨2 + r.1, by omega⟩ b := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx2PolyB10`. -/
@[simp, grind =] theorem jacobiPineiroEx2PolyB10_apply (r b : Fin 2) :
    jacobiPineiroEx2PolyB10 r b = jacobiPineiroEx2PolyB6 ⟨2 + r.1, by omega⟩ b := by rfl

/-- Explicit closed-form formula for `B_{(1, 0)}(x)` (`X 0 = x`, `X 1 = y`). -/
theorem jacobiPineiroEx2PolyB10_eq :
    let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
    let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    jacobiPineiroEx2PolyB10 =
      Matrix.of
        ![![C (-jacobiPineiroEx2ConstC1 / 5 * (-11 + 5 * Real.pi)) + x,
            C (jacobiPineiroEx2ConstC1 * (231 * Real.pi / 256))],
          ![C jacobiPineiroEx2ConstC2 *
              (C (1024 * Real.pi / 273 - 4096 / 385) -
                C (2048 / 3003 * (-65 + 22 * Real.pi)) * x),
            C (-2 * jacobiPineiroEx2ConstC2 * (9 * Real.pi - 26)) + x]] := by
  dsimp only
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (rw [jacobiPineiroEx2PolyB10_apply, Matrix.of_apply, fin6_add2, polyB6_eval_entry]
     dsimp only [ex2S6Entries, Matrix.cons_val]; first | (simp; done) | (simp; ring))

/-- The `(1, 1)` `2 × 2` type-II matrix polynomial `B_{(1, 1)}(x)` (rows `4, 5` of `B^{[6]}`). -/
noncomputable def jacobiPineiroEx2PolyB11 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun r b ↦ jacobiPineiroEx2PolyB6 ⟨4 + r.1, by omega⟩ b

/-- Unfolded matrix definition of `jacobiPineiroEx2PolyB11`. -/
theorem jacobiPineiroEx2PolyB11_def :
    jacobiPineiroEx2PolyB11 =
      Matrix.of fun r b ↦ jacobiPineiroEx2PolyB6 ⟨4 + r.1, by omega⟩ b := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx2PolyB11`. -/
@[simp, grind =] theorem jacobiPineiroEx2PolyB11_apply (r b : Fin 2) :
    jacobiPineiroEx2PolyB11 r b = jacobiPineiroEx2PolyB6 ⟨4 + r.1, by omega⟩ b := by rfl

/-- Explicit closed-form formula for `B_{(1, 1)}(x)` (`X 0 = x`, `X 1 = y`). -/
theorem jacobiPineiroEx2PolyB11_eq :
    let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
    let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    jacobiPineiroEx2PolyB11 =
      Matrix.of
        ![![C (-1 / 2) + C (1 / 2) * x + y, 0],
          ![C jacobiPineiroEx2ConstC3 *
              (C (1024 / 1001 * Real.pi ^ 2 - 241408 / 45045 * Real.pi + 24064 / 3465) -
                C (512 / 45045 * (90 * Real.pi ^ 2 - 467 * Real.pi + 598)) * x -
                C (512 / 45045 * (180 * Real.pi ^ 2 - 959 * Real.pi + 1261)) * y),
            C (-jacobiPineiroEx2ConstC3 / 6 * (30 * Real.pi ^ 2 - 159 * Real.pi + 208)) +
              C (jacobiPineiroEx2ConstC3 / 12 * (60 * Real.pi ^ 2 - 319 * Real.pi + 416)) * x +
              y]] := by
  dsimp only
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (rw [jacobiPineiroEx2PolyB11_apply, Matrix.of_apply, fin6_add4, polyB6_eval_entry]
     dsimp only [ex2S6Entries, Matrix.cons_val]; first | (simp; done) | (simp; ring))

/-- The `(1, 0)` `2 × 2` type-I matrix polynomial `A_{(1, 0)}(x)` (cols `2, 3` of `A^{[6]}`). -/
noncomputable def jacobiPineiroEx2PolyA10 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun a c ↦ jacobiPineiroEx2PolyA6 a ⟨2 + c.1, by omega⟩

/-- Unfolded matrix definition of `jacobiPineiroEx2PolyA10`. -/
theorem jacobiPineiroEx2PolyA10_def :
    jacobiPineiroEx2PolyA10 =
      Matrix.of fun a c ↦ jacobiPineiroEx2PolyA6 a ⟨2 + c.1, by omega⟩ := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx2PolyA10`. -/
@[simp, grind =] theorem jacobiPineiroEx2PolyA10_apply (a c : Fin 2) :
    jacobiPineiroEx2PolyA10 a c = jacobiPineiroEx2PolyA6 a ⟨2 + c.1, by omega⟩ := by rfl

/-- Explicit closed-form formula for `A_{(1, 0)}(x)` (`X 0 = x`, `X 1 = y`). -/
theorem jacobiPineiroEx2PolyA10_eq :
    let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
    let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    jacobiPineiroEx2PolyA10 =
      Matrix.of
        ![![C jacobiPineiroEx2ConstC2 *
              (C (-360 * (40 * Real.pi - 143)) + C (23400 * (-11 + 4 * Real.pi)) * x),
            C (-jacobiPineiroEx2ConstC3 * (45045 * Real.pi / 128) * (-91 + 30 * Real.pi)) +
              C (8783775 * Real.pi / (128 * (11 * Real.pi - 26))) * x],
          ![C (-4320 * jacobiPineiroEx2ConstC2),
            C jacobiPineiroEx2ConstC3 *
              (C (-195195 / 8 + 255255 * Real.pi / 32) -
                C (15015 / 32 * (-286 + 95 * Real.pi)) * x)]] := by
  dsimp only
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (rw [jacobiPineiroEx2PolyA10_apply, Matrix.of_apply, fin6_add2, polyA6_eval_entry]
     dsimp only [ex2V6Entries, Matrix.cons_val]; first | (simp; done) | (simp; ring))

/-- The `(1, 1)` `2 × 2` type-I matrix polynomial `A_{(1, 1)}(x)` (cols `4, 5` of `A^{[6]}`). -/
noncomputable def jacobiPineiroEx2PolyA11 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun a c ↦ jacobiPineiroEx2PolyA6 a ⟨4 + c.1, by omega⟩

/-- Unfolded matrix definition of `jacobiPineiroEx2PolyA11`. -/
theorem jacobiPineiroEx2PolyA11_def :
    jacobiPineiroEx2PolyA11 =
      Matrix.of fun a c ↦ jacobiPineiroEx2PolyA6 a ⟨4 + c.1, by omega⟩ := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx2PolyA11`. -/
@[simp, grind =] theorem jacobiPineiroEx2PolyA11_apply (a c : Fin 2) :
    jacobiPineiroEx2PolyA11 a c = jacobiPineiroEx2PolyA6 a ⟨4 + c.1, by omega⟩ := by rfl

/-- Explicit closed-form formula for `A_{(1, 1)}(x)` (`X 0 = x`, `X 1 = y`), with the leading
minus sign on the constant term of entry `(0, 1)`. -/
theorem jacobiPineiroEx2PolyA11_eq :
    let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
    let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    jacobiPineiroEx2PolyA11 =
      Matrix.of
        ![![C (-48 * jacobiPineiroEx2ConstC3 * (75 * Real.pi ^ 2 - 424 * Real.pi + 585)) +
              C (720 * (-13 + 5 * Real.pi) / (11 * Real.pi - 26)) * x + C 720 * y,
            C (-jacobiPineiroEx2ConstC4 *
                (135135 * Real.pi / 32 * (225 * Real.pi ^ 2 - 1217 * Real.pi + 1625))) +
              C (jacobiPineiroEx2ConstC4 *
                (6081075 / 32 * (-13 + 5 * Real.pi) * Real.pi * (-3 + Real.pi))) * x +
              C (jacobiPineiroEx2ConstC4 *
                (6081075 * Real.pi / (32 * jacobiPineiroEx2ConstC3))) * y],
          ![C jacobiPineiroEx2ConstC3 *
              (C (-64 * (7 * Real.pi - 17)) + C (128 * (-13 + 5 * Real.pi)) * x),
            C jacobiPineiroEx2ConstC4 *
              (C (45045 / 8 * (144 * Real.pi ^ 2 - 779 * Real.pi + 1040)) -
                C (45045 / 8 * (135 * Real.pi ^ 2 - 752 * Real.pi + 1040)) * x -
                C (675675 / (4 * jacobiPineiroEx2ConstC3)) * y)]] := by
  dsimp only
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (rw [jacobiPineiroEx2PolyA11_apply, Matrix.of_apply, fin6_add4, polyA6_eval_entry]
     dsimp only [ex2V6Entries, Matrix.cons_val]; first | (simp; done) | (simp; ring))

/-- **Exact `6 × 6` biorthogonality over `closure bivariateTriangle`** (`q = 2, p = 2`):
integrating `(B(x))^{[6]} dμ(x) (A(x))^{[6]}` gives the `6 × 6` identity matrix `I₆`. -/
theorem jacobiPineiroEx2_biorthogonality_closure :
    Matrix.of (fun m n : Fin 6 ↦
      ∑ b : Fin 2, ∑ a : Fin 2,
        ((∫ x in closure bivariateTriangle,
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB6 m b) *
              MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA6 a n)
            ∂(jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
              jacobiPineiro_matrixCase_example_admissible.1
              jacobiPineiro_matrixCase_example_admissible.2.1
              jacobiPineiro_matrixCase_example_admissible.2.2.1
              b a).toJordanDecomposition.posPart) -
          (∫ x in closure bivariateTriangle,
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB6 m b) *
              MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA6 a n)
            ∂(jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
              jacobiPineiro_matrixCase_example_admissible.1
              jacobiPineiro_matrixCase_example_admissible.2.1
              jacobiPineiro_matrixCase_example_admissible.2.2.1
              b a).toJordanDecomposition.negPart))) =
      (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  let S : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of ex2S6Entries
  let V : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of ex2V6Entries
  have halg : S * (jacobiPineiroEx2Moment6 * V) = 1 := by
    rw [← Matrix.mul_assoc]; dsimp only [S, V]
    rw [← ex2S6_eq_inv, ← ex2V6_eq, isGaussBorel_jacobiPineiroEx2Moment6.inv_mul_eq_diagonal_mul]
    calc
      Matrix.diagonal jacobiPineiroEx2H6 * jacobiPineiroEx2U6 *
          (jacobiPineiroEx2U6⁻¹ * Matrix.diagonal (fun k ↦ (jacobiPineiroEx2H6 k)⁻¹))
        = Matrix.diagonal jacobiPineiroEx2H6 * (jacobiPineiroEx2U6 * jacobiPineiroEx2U6⁻¹) *
            Matrix.diagonal (fun k ↦ (jacobiPineiroEx2H6 k)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal jacobiPineiroEx2H6 *
            Matrix.diagonal (fun k ↦ (jacobiPineiroEx2H6 k)⁻¹) := by
          rw [isGaussBorel_jacobiPineiroEx2Moment6.isUpperUnitriangular.mul_inv, Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one (n := Fin 6) (α := ℝ) using 2
          ext k; exact mul_inv_cancel₀ (isGaussBorel_jacobiPineiroEx2Moment6.diag_ne_zero k)
  refine Matrix.ext fun m n ↦ ?_
  rw [Matrix.of_apply, ← halg]
  have hint (b a : Fin 2) (r c : Fin 6) :
      IntegrableOn (fun x : ℝ × ℝ ↦
        (S m r * V c n) * (monomialMatrixEval 2 x r.1 b * monomialMatrixEval 2 x c.1 a))
        (closure bivariateTriangle)
        (jacobiPineiroMeasure 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] b a) := by
    have hfun : (fun x : ℝ × ℝ ↦
          (S m r * V c n) * (monomialMatrixEval 2 x r.1 b * monomialMatrixEval 2 x c.1 a)) =
        fun x ↦ MvPolynomial.eval ![x.1, x.2]
          (MvPolynomial.C (S m r * V c n) * (monomialMatrix 2 r.1 b * monomialMatrix 2 c.1 a)) := by
      ext x; simp only [map_mul, MvPolynomial.eval_C, monomialMatrixEval_apply]
    rw [hfun]
    exact integrableOn_closure_mvPolynomial_jacobiPineiroMeasure
      jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1 _ b a
  have hexpand (b a : Fin 2) (x : ℝ × ℝ) :
      MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB6 m b) *
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA6 a n) =
        ∑ r : Fin 6, ∑ c : Fin 6,
          (S m r * V c n) * (monomialMatrixEval 2 x r.1 b * monomialMatrixEval 2 x c.1 a) := by
    rw [polyB6_eq_sum, polyA6_eq_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [S, V, Matrix.of_apply, map_mul, MvPolynomial.eval_C, monomialMatrixEval_apply]
    ring
  have hsum_ba (b a : Fin 2) :
      (∫ x in closure bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB6 m b) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA6 a n)
          ∂(ex2SignedMeasure b a).toJordanDecomposition.posPart) -
        (∫ x in closure bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB6 m b) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA6 a n)
          ∂(ex2SignedMeasure b a).toJordanDecomposition.negPart) =
        ∑ r : Fin 6, ∑ c : Fin 6, S m r *
          ((∫ x in closure bivariateTriangle,
              monomialMatrixEval 2 x r.1 b * monomialMatrixEval 2 x c.1 a
              ∂(ex2SignedMeasure b a).toJordanDecomposition.posPart) -
            (∫ x in closure bivariateTriangle,
              monomialMatrixEval 2 x r.1 b * monomialMatrixEval 2 x c.1 a
              ∂(ex2SignedMeasure b a).toJordanDecomposition.negPart)) * V c n := by
    simp only [ex2SignedMeasure, posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
      negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix, Measure.restrict_zero,
      integral_zero_measure, sub_zero, hexpand b a]
    rw [integral_finsetSum _ (fun r _ ↦ integrable_finsetSum _ fun c _ ↦ hint b a r c)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ (fun c _ ↦ hint b a r c)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [integral_const_mul]; ring
  change (∑ b : Fin 2, ∑ a : Fin 2,
      ((∫ x in closure bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB6 m b) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA6 a n)
          ∂(ex2SignedMeasure b a).toJordanDecomposition.posPart) -
        (∫ x in closure bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB6 m b) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA6 a n)
          ∂(ex2SignedMeasure b a).toJordanDecomposition.negPart))) = _
  simp_rw [hsum_ba]; simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrc := congr_fun₂ jacobiPineiroEx2Moment6_eq_monomialMatrixEval_integral r c
  rw [Matrix.of_apply] at hrc; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  dsimp only [ex2SignedMeasure]; rw [← hrc, mul_assoc]

/-- **Exact `6 × 6` biorthogonality over `bivariateTriangle`** (`q = 2, p = 2`). -/
theorem jacobiPineiroEx2_biorthogonality :
    Matrix.of (fun m n : Fin 6 ↦
      ∑ b : Fin 2, ∑ a : Fin 2,
        (∫ x in bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB6 m b) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA6 a n) *
            jacobiPineiroDensity 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] x b a)) =
      (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  rw [← jacobiPineiroEx2_biorthogonality_closure]
  refine Matrix.ext fun m n ↦ ?_; simp only [Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
    (integral_closure_bivariateTriangle_jacobiPineiroSignedMeasureMatrix
      jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1 _ b a).symm

/-- **Constant-term sign erratum verification for `A_{(1, 1)}(x)`**: if entry `(0, 1)` of
`A_{(1, 1)}(x)` uses `+𝒞₄ (135135 π / 32) (225 π² - 1217 π + 1625)` on its constant term, then
integrating row `0` of `B_{(0, 0)}(x)` against column `1` of that un-negated matrix over
`closure bivariateTriangle` yields `𝒞₄ (45045 π / 128) (225 π² - 1217 π + 1625) > 0` (violating
`(0, 5)` biorthogonality), whereas `jacobiPineiroEx2PolyA11` satisfies exact orthogonality. -/
theorem jacobiPineiroEx2_A11_const_sign_erratum :
    let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
    let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let printedCol1 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![C (jacobiPineiroEx2ConstC4 *
            (135135 * Real.pi / 32 * (225 * Real.pi ^ 2 - 1217 * Real.pi + 1625))) +
          C (jacobiPineiroEx2ConstC4 *
            (6081075 / 32 * (-13 + 5 * Real.pi) * Real.pi * (-3 + Real.pi))) * x +
          C (jacobiPineiroEx2ConstC4 *
            (6081075 * Real.pi / (32 * jacobiPineiroEx2ConstC3))) * y,
        jacobiPineiroEx2PolyA11 1 1]
    let μ := jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
      jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1
    let pairInt (col : Fin 2 → MvPolynomial (Fin 2) ℝ) : ℝ :=
      ∑ b : Fin 2, ∑ a : Fin 2,
        ((∫ pt in closure bivariateTriangle,
            MvPolynomial.eval ![pt.1, pt.2] (jacobiPineiroEx2PolyB00 0 b) *
              MvPolynomial.eval ![pt.1, pt.2] (col a)
            ∂(μ b a).toJordanDecomposition.posPart) -
          (∫ pt in closure bivariateTriangle,
            MvPolynomial.eval ![pt.1, pt.2] (jacobiPineiroEx2PolyB00 0 b) *
              MvPolynomial.eval ![pt.1, pt.2] (col a)
            ∂(μ b a).toJordanDecomposition.negPart))
    let val := jacobiPineiroEx2ConstC4 *
      (45045 * Real.pi / 128 * (225 * Real.pi ^ 2 - 1217 * Real.pi + 1625))
    pairInt printedCol1 = val ∧ 0 < val ∧ pairInt printedCol1 ≠ 0 ∧
      pairInt (fun a ↦ jacobiPineiroEx2PolyA11 a 1) = 0 := by
  intro C x y printedCol1 μ pairInt val
  let K : ℝ := 2 * jacobiPineiroEx2ConstC4 *
    (135135 * Real.pi / 32 * (225 * Real.pi ^ 2 - 1217 * Real.pi + 1625))
  have hPplus : printedCol1 0 = jacobiPineiroEx2PolyA11 0 1 + C K := by
    have h01 := congr_fun₂ jacobiPineiroEx2PolyA11_eq 0 1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h01
    dsimp only [printedCol1, Matrix.cons_val, C, x, y, K]
    rw [h01, show (2 : ℝ) * jacobiPineiroEx2ConstC4 *
          (135135 * Real.pi / 32 * (225 * Real.pi ^ 2 - 1217 * Real.pi + 1625)) =
        jacobiPineiroEx2ConstC4 *
          (135135 * Real.pi / 32 * (225 * Real.pi ^ 2 - 1217 * Real.pi + 1625)) -
        (-jacobiPineiroEx2ConstC4 *
          (135135 * Real.pi / 32 * (225 * Real.pi ^ 2 - 1217 * Real.pi + 1625))) by ring,
      map_sub]; ring
  have horth : pairInt (fun a ↦ jacobiPineiroEx2PolyA11 a 1) = 0 := by
    have h05 := congr_fun₂ jacobiPineiroEx2_biorthogonality_closure 0 5
    rw [Matrix.of_apply] at h05; dsimp only [pairInt, μ]
    have hB (b : Fin 2) : jacobiPineiroEx2PolyB00 0 b = jacobiPineiroEx2PolyB6 0 b := by
      simpa [Matrix.of_apply] using (congr_fun₂ jacobiPineiroEx2PolyB6_block0_eq_B00 0 b).symm
    have hA (a : Fin 2) : jacobiPineiroEx2PolyA11 a 1 = jacobiPineiroEx2PolyA6 a 5 := by
      rw [jacobiPineiroEx2PolyA11_apply]; rfl
    simp_rw [hB, hA]; simpa using h05
  have heval : pairInt printedCol1 = val := by
    have hintA := integrableOn_closure_mvPolynomial_jacobiPineiroMeasure
      jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1 (jacobiPineiroEx2PolyA11 0 1) 0 0
    have hintK := integrableOn_closure_mvPolynomial_jacobiPineiroMeasure
      jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1 (MvPolynomial.C K) 0 0
    have hKint (k : ℝ) : (∫ pt in closure bivariateTriangle,
        MvPolynomial.eval ![pt.1, pt.2] (MvPolynomial.C k)
        ∂jacobiPineiroMeasure 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 0) = k / 24 := by
      have hm00 := congr_fun₂ jacobiPineiro_matrixCase_momentBlock_zero_zero 0 0
      simp only [Matrix.of_apply, Matrix.cons_val_zero] at hm00
      have hbridge := integral_closure_bivariateTriangle_jacobiPineiroSignedMeasureMatrix
        jacobiPineiro_matrixCase_example_admissible.1
        jacobiPineiro_matrixCase_example_admissible.2.1
        jacobiPineiro_matrixCase_example_admissible.2.2.1 (fun _ ↦ k) 0 0
      rw [posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
        negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix, Measure.restrict_zero,
        integral_zero_measure, sub_zero, integral_const_mul] at hbridge
      have hm_def := jacobiPineiroMomentBlock_apply 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2]
        ![1, 1 / 2] 0 0 0 0
      simp only [pow_zero, one_mul] at hm_def
      simp only [MvPolynomial.eval_C]; rw [hbridge, ← hm_def, hm00]; ring
    have horth' := horth; dsimp only [pairInt, μ] at horth' ⊢
    simp only [Fin.sum_univ_two, jacobiPineiroEx2PolyB00_eq, Matrix.of_apply, Matrix.cons_val,
      map_zero, map_one, one_mul, zero_mul, integral_zero, sub_zero, add_zero,
      posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
      negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
      Measure.restrict_zero, integral_zero_measure] at horth' ⊢
    change (∫ pt in closure bivariateTriangle,
          MvPolynomial.eval ![pt.1, pt.2] (printedCol1 0)
          ∂jacobiPineiroMeasure 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 0) +
        (∫ pt in closure bivariateTriangle,
          MvPolynomial.eval ![pt.1, pt.2] (jacobiPineiroEx2PolyA11 1 1)
          ∂jacobiPineiroMeasure 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 1) = val
    rw [hPplus]; dsimp only [C]
    simp_rw [map_add]; rw [integral_add hintA hintK, hKint K]
    dsimp only [K, val]; linarith [horth']
  have hval_pos : 0 < val := by
    have hsq_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by decide)
    have hquad : 0 < 225 * Real.pi ^ 2 - 1217 * Real.pi + 1625 := by
      linarith [Real.pi_lt_d4, hsq_lo]
    have hC4 : 0 < jacobiPineiroEx2ConstC4 := jacobiPineiroEx2ConstC4_pos.2
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [val]; positivity
  exact ⟨heval, hval_pos, by rw [heval]; exact hval_pos.ne', horth⟩

end Papers.arxiv_2507_17694
