module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.AlgebraicEquations
public import Papers.arxiv_2503_02122.QRealSymmetries
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Quantized Vieta Relations, Galois Symmetries, and Worked Examples in Degree 4

Formalizes Section 5.1 (`lines 1389–1534`) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`)
under standard Lean axioms:

1. **Canonical real roots, irrationality, and Figure `\ref{galois4}`**: `deg4Roots` (`x₁ > x₂ >
   0 > x₃ > x₄`), classical Vieta relations (`deg4Roots_classical_vieta`), irrationality for
   `b > 2` (`deg4Roots_irrational`), and Möbius symmetries (`deg4Roots_symmetries`).
2. **Quantized roots and Vieta proposition**: `deg4QRoots`, `deg4QRoots_injective`,
   `deg4QSigma1`..`deg4QSigma4`, all 6 pairwise quantized relations (`deg4_pairwise_q_relations`),
   and the Quantized Vieta Proposition (`deg4_quantized_vieta`) in `LaurentSeries ℤ` and
   `LaurentSeries ℚ`.
3. **Klein-4 Galois group remark**: `kleinFourPGL = {1, pglJ, pglS, pglN}`,
   `isKleinFour_kleinFourPGL`, `deg4_gal_isKleinFour` (with Figure `\ref{galois4}` action
   compatibility), and the reducible witness `deg4_gal_seven_card_two` (`b = 7 = 3^2 - 2`).
4. **Worked examples**: matrix quantizations, quadratic factorizations, and explicit Vieta
   formulas for `b = n^2 - 2` (`n ≥ 3`) and `b = n^2 + 2` (`n ≥ 1`).

## Source correspondence

* Section 5.1 (`\label{eq4}`, Figure `\ref{galois4}`, Proposition lines 1416–1426, Remark lines
  1473–1476, Examples lines 1479–1534) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Polynomial
open scoped LaurentSeries MatrixGroups OnePoint Polynomial LaurentPolynomial IntermediateField

private lemma fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private lemma rat_quad_monic_one_root {c : ℤ} {u : ℚ} (hu : u ^ 2 + (c : ℚ) * u + 1 = 0) :
    u = 1 ∨ u = -1 := by
  have hdz : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hq : (u.num : ℚ) ^ 2 + (c : ℚ) * (u.num : ℚ) * (u.den : ℚ) + (u.den : ℚ) ^ 2 = 0 := by
    rw [← Rat.num_div_den u] at hu; field_simp at hu; linear_combination hu
  have hz : u.num ^ 2 + c * u.num * (u.den : ℤ) + (u.den : ℤ) ^ 2 = 0 := by exact_mod_cast hq
  have hd1 : u.num ∣ (u.den : ℤ) ^ 2 := ⟨-c * (u.den : ℤ) - u.num, by linear_combination hz⟩
  have hd2 : (u.den : ℤ) ∣ u.num ^ 2 := ⟨-c * u.num - (u.den : ℤ), by linear_combination hz⟩
  have hno : u.num.natAbs = 1 := Nat.eq_one_of_dvd_one ((u.reduced.pow_right 2).dvd_of_dvd_mul_left
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd1))
  have hdo : u.den = 1 := Nat.eq_one_of_dvd_one ((u.reduced.symm.pow_right 2).dvd_of_dvd_mul_left
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd2))
  rcases sq_eq_one_iff.mp (by rw [← Int.natAbs_sq u.num, hno]; norm_num : u.num ^ 2 = 1) with
    h1 | h1 <;> [left; right] <;> { rw [← Rat.num_div_den u, h1, hdo]; norm_num }

/-! ### 1. Canonical Roots, Irrationality, and Figure `\ref{galois4}` Symmetries -/

/-- The four real roots `(x₁, x₂, x₃, x₄)` of `x^4 - b x^2 + 1 = 0` (`b > 2`), indexed
`0 ↦ x₁ > 1`, `1 ↦ x₂ ∈ (0, 1)`, `2 ↦ x₃ ∈ (-1, 0)`, `3 ↦ x₄ < -1`. -/
noncomputable def deg4Roots (b : ℤ) (i : Fin 4) : ℝ :=
  let u₁ : ℝ := ((b : ℝ) + Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2
  let u₂ : ℝ := ((b : ℝ) - Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2
  match i with
  | 0 => Real.sqrt u₁ | 1 => Real.sqrt u₂ | 2 => -Real.sqrt u₂ | 3 => -Real.sqrt u₁

theorem deg4Roots_def (b : ℤ) :
    deg4Roots b = fun i ↦
      let u₁ : ℝ := ((b : ℝ) + Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2
      let u₂ : ℝ := ((b : ℝ) - Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2
      match i with
      | 0 => Real.sqrt u₁ | 1 => Real.sqrt u₂ | 2 => -Real.sqrt u₂ | 3 => -Real.sqrt u₁ := by rfl

@[simp, grind =] theorem deg4Roots_zero (b : ℤ) :
    deg4Roots b 0 = Real.sqrt (((b : ℝ) + Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2) := by rfl

@[simp, grind =] theorem deg4Roots_one (b : ℤ) :
    deg4Roots b 1 = Real.sqrt (((b : ℝ) - Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2) := by rfl

@[simp, grind =] theorem deg4Roots_two (b : ℤ) :
    deg4Roots b 2 = -Real.sqrt (((b : ℝ) - Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2) := by rfl

@[simp, grind =] theorem deg4Roots_three (b : ℤ) :
    deg4Roots b 3 = -Real.sqrt (((b : ℝ) + Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2) := by rfl

private lemma deg4_disc_pos {b : ℤ} (hb : 2 < b) : (0 : ℝ) < (b : ℝ) ^ 2 - 4 := by
  nlinarith [(by exact_mod_cast hb : (2 : ℝ) < b)]

private lemma deg4_u1_gt_one {b : ℤ} (hb : 2 < b) :
    1 < ((b : ℝ) + Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2 := by
  linarith [(by exact_mod_cast hb : (2 : ℝ) < b), Real.sqrt_pos.mpr (deg4_disc_pos hb)]

private lemma deg4_u2_eq_inv_u1 {b : ℤ} (hb : 2 < b) :
    (((b : ℝ) - Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2) =
      ((((b : ℝ) + Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2))⁻¹ :=
  eq_inv_of_mul_eq_one_right
    (by linear_combination -(1 / 4 : ℝ) * Real.sq_sqrt (deg4_disc_pos hb).le)

theorem deg4Roots_one_lt_zero {b : ℤ} (hb : 2 < b) : 1 < deg4Roots b 0 := by
  rw [deg4Roots_zero, Real.lt_sqrt (by norm_num), one_pow]; exact deg4_u1_gt_one hb

theorem deg4Roots_one_eq_inv {b : ℤ} (hb : 2 < b) : deg4Roots b 1 = (deg4Roots b 0)⁻¹ := by
  rw [deg4Roots_one, deg4_u2_eq_inv_u1 hb, Real.sqrt_inv, deg4Roots_zero]

theorem deg4Roots_two_eq_neg_inv {b : ℤ} (hb : 2 < b) : deg4Roots b 2 = -(deg4Roots b 0)⁻¹ := by
  rw [deg4Roots_two, ← deg4Roots_one, deg4Roots_one_eq_inv hb]

theorem deg4Roots_three_eq_neg (b : ℤ) : deg4Roots b 3 = -deg4Roots b 0 := by
  rw [deg4Roots_three, deg4Roots_zero]

theorem deg4Roots_ne_zero {b : ℤ} (hb : 2 < b) (i : Fin 4) : deg4Roots b i ≠ 0 := by
  have h0 : deg4Roots b 0 ≠ 0 := by linarith [deg4Roots_one_lt_zero hb]
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    simp only [deg4Roots_one_eq_inv hb, deg4Roots_two_eq_neg_inv hb, deg4Roots_three_eq_neg,
      inv_ne_zero, neg_ne_zero, ne_eq, h0, not_false_eq_true]

theorem deg4Roots_strictAnti {b : ℤ} (hb : 2 < b) : StrictAnti (deg4Roots b) := by
  have h1 := deg4Roots_one_lt_zero hb
  have h2l : (deg4Roots b 0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have h2p : 0 < (deg4Roots b 0)⁻¹ := inv_pos.mpr (by linarith)
  intro i j hij
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
    first | exact absurd hij (by decide) |
      { simp only [deg4Roots_one_eq_inv hb, deg4Roots_two_eq_neg_inv hb,
          deg4Roots_three_eq_neg]; linarith }

theorem deg4Roots_injective {b : ℤ} (hb : 2 < b) : Function.Injective (deg4Roots b) :=
  (deg4Roots_strictAnti hb).injective

private lemma deg4_x1_sq_add_inv_sq {b : ℤ} (hb : 2 < b) :
    deg4Roots b 0 ^ 2 + (deg4Roots b 0 ^ 2)⁻¹ = (b : ℝ) := by
  have hsq : deg4Roots b 0 ^ 2 = ((b : ℝ) + Real.sqrt ((b : ℝ) ^ 2 - 4)) / 2 := by
    rw [deg4Roots_zero, Real.sq_sqrt (le_trans zero_le_one (deg4_u1_gt_one hb).le)]
  rw [hsq, ← deg4_u2_eq_inv_u1 hb]; ring

/-- Factorization `(poly4 b).map (algebraMap ℚ ℝ) = ∏ i, (X - C (deg4Roots b i))` and classical
Vieta relations `σ₁ = 0, σ₂ = -b, σ₃ = 0, σ₄ = 1` for `b > 2`. -/
theorem deg4Roots_classical_vieta {b : ℤ} (hb : 2 < b) :
    deg4Roots b 0 + deg4Roots b 1 + deg4Roots b 2 + deg4Roots b 3 = 0 ∧
      (deg4Roots b 0 * deg4Roots b 1 + deg4Roots b 0 * deg4Roots b 2 +
        deg4Roots b 0 * deg4Roots b 3 + deg4Roots b 1 * deg4Roots b 2 +
        deg4Roots b 1 * deg4Roots b 3 + deg4Roots b 2 * deg4Roots b 3 = -(b : ℝ)) ∧
      (deg4Roots b 0 * deg4Roots b 1 * deg4Roots b 2 +
        deg4Roots b 0 * deg4Roots b 1 * deg4Roots b 3 +
        deg4Roots b 0 * deg4Roots b 2 * deg4Roots b 3 +
        deg4Roots b 1 * deg4Roots b 2 * deg4Roots b 3 = 0) ∧
      deg4Roots b 0 * deg4Roots b 1 * deg4Roots b 2 * deg4Roots b 3 = 1 ∧
      (poly4 b).map (algebraMap ℚ ℝ) =
        (X - C (deg4Roots b 0)) * (X - C (deg4Roots b 1)) *
          (X - C (deg4Roots b 2)) * (X - C (deg4Roots b 3)) := by
  have h1 := deg4Roots_one_eq_inv hb; have h2 := deg4Roots_two_eq_neg_inv hb
  have h3 := deg4Roots_three_eq_neg b
  have hsum : deg4Roots b 0 ^ 2 + (deg4Roots b 0)⁻¹ ^ 2 = (b : ℝ) := by
    rw [inv_pow]; exact deg4_x1_sq_add_inv_sq hb
  have hmul : deg4Roots b 0 ^ 2 * (deg4Roots b 0)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (deg4Roots_ne_zero hb 0), one_pow]
  refine ⟨by rw [h1, h2, h3]; ring, by rw [h1, h2, h3]; linear_combination -hsum,
    by rw [h1, h2, h3]; ring, by rw [h1, h2, h3]; linear_combination hmul, ?_⟩
  rw [poly4_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, eq_ratCast, Rat.cast_intCast,
    h1, h2, h3, map_neg]
  linear_combination X ^ 2 * (by rw [← map_pow, ← map_pow, ← map_add, hsum] :
      C (deg4Roots b 0) ^ 2 + C ((deg4Roots b 0)⁻¹) ^ 2 = C (b : ℝ)) -
    (by rw [← map_pow, ← map_pow, ← map_mul, hmul, map_one] :
      C (deg4Roots b 0) ^ 2 * C ((deg4Roots b 0)⁻¹) ^ 2 = (1 : ℝ[X]))

theorem deg4Roots_eval_zero {b : ℤ} (hb : 2 < b) (i : Fin 4) :
    ((poly4 b).map (algebraMap ℚ ℝ)).eval (deg4Roots b i) = 0 := by
  rw [(deg4Roots_classical_vieta hb).2.2.2.2]; rcases fin4_eq i with rfl | rfl | rfl | rfl <;> simp

theorem deg4Roots_eq_set {b : ℤ} (hb : 2 < b) {x : ℝ}
    (hx : ((poly4 b).map (algebraMap ℚ ℝ)).eval x = 0) : ∃ i : Fin 4, x = deg4Roots b i := by
  rw [(deg4Roots_classical_vieta hb).2.2.2.2] at hx
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hx
  rcases hx with ((rfl | rfl) | rfl) | rfl <;> exact ⟨_, rfl⟩

/-- For `b > 2`, every real root of `x^4 - b x^2 + 1 = 0` is irrational. -/
theorem deg4Roots_irrational {b : ℤ} (hb : 2 < b) (i : Fin 4) : Irrational (deg4Roots b i) := by
  rintro ⟨r, hr⟩
  have hreal := deg4Roots_eval_zero hb i; rw [← hr, poly4_eval_real] at hreal
  have hq0 : (r ^ 2) ^ 2 + ((-b : ℤ) : ℚ) * r ^ 2 + 1 = 0 := by
    have hq : r ^ 4 - (b : ℚ) * r ^ 2 + 1 = 0 := by exact_mod_cast hreal
    push_cast; linear_combination hq
  rcases rat_quad_monic_one_root hq0 with hr2 | hr2
  · rw [hr2] at hq0; push_cast at hq0
    have : b = 2 := by exact_mod_cast (by linarith : (b : ℚ) = 2)
    omega
  · linarith [sq_nonneg r]

private lemma pgl2zToPGL2_pglN_smul_real (x : ℝ) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglN • (x : OnePoint ℝ) =
      ((-x : ℝ) : OnePoint ℝ) := by
  rw [← ModularGroup.mk_reflNegGL, ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul,
    OnePoint.smul_some_eq_ite]; simp

private lemma pgl2zToPGL2_pglS_smul_real {x : ℝ} (hx : x ≠ 0) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglS • (x : OnePoint ℝ) =
      ((-x⁻¹ : ℝ) : OnePoint ℝ) := by
  rw [ModularGroup.pglS_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.GeneralLinearGroup.map_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    ModularGroup.coe_S, hx, div_eq_inv_mul]

private lemma pgl2zToPGL2_pglJ_smul_real {x : ℝ} (hx : x ≠ 0) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglJ • (x : OnePoint ℝ) =
      ((x⁻¹ : ℝ) : OnePoint ℝ) := by
  rw [ModularGroup.pglJ_def, map_mul, mul_smul, pgl2zToPGL2_pglS_smul_real hx,
    pgl2zToPGL2_pglN_smul_real, neg_neg]

/-- Exact Möbius actions of `J, N, S ∈ PGL(2, ℤ)` on the four real roots (`\ref{galois4}`). -/
theorem deg4Roots_symmetries {b : ℤ} (hb : 2 < b) :
    let act := ModularGroup.pgl2zToPGL2 ℝ
    (act ModularGroup.pglJ • (deg4Roots b 0 : OnePoint ℝ) = (deg4Roots b 1 : OnePoint ℝ) ∧
      act ModularGroup.pglJ • (deg4Roots b 1 : OnePoint ℝ) = (deg4Roots b 0 : OnePoint ℝ) ∧
      act ModularGroup.pglJ • (deg4Roots b 2 : OnePoint ℝ) = (deg4Roots b 3 : OnePoint ℝ) ∧
      act ModularGroup.pglJ • (deg4Roots b 3 : OnePoint ℝ) = (deg4Roots b 2 : OnePoint ℝ)) ∧
    (act ModularGroup.pglN • (deg4Roots b 0 : OnePoint ℝ) = (deg4Roots b 3 : OnePoint ℝ) ∧
      act ModularGroup.pglN • (deg4Roots b 3 : OnePoint ℝ) = (deg4Roots b 0 : OnePoint ℝ) ∧
      act ModularGroup.pglN • (deg4Roots b 1 : OnePoint ℝ) = (deg4Roots b 2 : OnePoint ℝ) ∧
      act ModularGroup.pglN • (deg4Roots b 2 : OnePoint ℝ) = (deg4Roots b 1 : OnePoint ℝ)) ∧
    (act ModularGroup.pglS • (deg4Roots b 0 : OnePoint ℝ) = (deg4Roots b 2 : OnePoint ℝ) ∧
      act ModularGroup.pglS • (deg4Roots b 2 : OnePoint ℝ) = (deg4Roots b 0 : OnePoint ℝ) ∧
      act ModularGroup.pglS • (deg4Roots b 1 : OnePoint ℝ) = (deg4Roots b 3 : OnePoint ℝ) ∧
      act ModularGroup.pglS • (deg4Roots b 3 : OnePoint ℝ) = (deg4Roots b 1 : OnePoint ℝ)) := by
  intro act
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (try rw [pgl2zToPGL2_pglJ_smul_real (deg4Roots_ne_zero hb _)]) <;>
    (try rw [pgl2zToPGL2_pglS_smul_real (deg4Roots_ne_zero hb _)]) <;>
    (try rw [pgl2zToPGL2_pglN_smul_real]) <;>
    simp only [deg4Roots_one_eq_inv hb, deg4Roots_two_eq_neg_inv hb, deg4Roots_three_eq_neg,
      inv_inv, inv_neg, neg_neg]

/-! ### 2. Quantized Roots, All 6 Pairwise Relations, and Quantized Vieta Proposition -/

/-- The quantized roots `Xᵢ = [xᵢ]_q ∈ ℤ[[q]][q⁻¹]` (`i : Fin 4` matching `1..4`). -/
noncomputable def deg4QRoots (b : ℤ) (i : Fin 4) : LaurentSeries ℤ := qReal (deg4Roots b i)

theorem deg4QRoots_def (b : ℤ) (i : Fin 4) : deg4QRoots b i = qReal (deg4Roots b i) := by rfl

/-- First elementary symmetric polynomial `Σ₁ = X₁ + X₂ + X₃ + X₄`. -/
noncomputable def deg4QSigma1 (b : ℤ) : LaurentSeries ℤ :=
  deg4QRoots b 0 + deg4QRoots b 1 + deg4QRoots b 2 + deg4QRoots b 3

/-- Second elementary symmetric polynomial `Σ₂ = ∑_{i < j} Xᵢ Xⱼ`. -/
noncomputable def deg4QSigma2 (b : ℤ) : LaurentSeries ℤ :=
  deg4QRoots b 0 * deg4QRoots b 1 + deg4QRoots b 0 * deg4QRoots b 2 +
    deg4QRoots b 0 * deg4QRoots b 3 + deg4QRoots b 1 * deg4QRoots b 2 +
    deg4QRoots b 1 * deg4QRoots b 3 + deg4QRoots b 2 * deg4QRoots b 3

/-- Third elementary symmetric polynomial `Σ₃ = ∑_{i < j < k} Xᵢ Xⱼ Xₖ`. -/
noncomputable def deg4QSigma3 (b : ℤ) : LaurentSeries ℤ :=
  deg4QRoots b 0 * deg4QRoots b 1 * deg4QRoots b 2 +
    deg4QRoots b 0 * deg4QRoots b 1 * deg4QRoots b 3 +
    deg4QRoots b 0 * deg4QRoots b 2 * deg4QRoots b 3 +
    deg4QRoots b 1 * deg4QRoots b 2 * deg4QRoots b 3

/-- Fourth elementary symmetric polynomial `Σ₄ = X₁ X₂ X₃ X₄`. -/
noncomputable def deg4QSigma4 (b : ℤ) : LaurentSeries ℤ :=
  deg4QRoots b 0 * deg4QRoots b 1 * deg4QRoots b 2 * deg4QRoots b 3

theorem deg4QSigma1_def (b : ℤ) :
    deg4QSigma1 b = deg4QRoots b 0 + deg4QRoots b 1 + deg4QRoots b 2 + deg4QRoots b 3 := by rfl

theorem deg4QSigma2_def (b : ℤ) : deg4QSigma2 b =
    deg4QRoots b 0 * deg4QRoots b 1 + deg4QRoots b 0 * deg4QRoots b 2 +
      deg4QRoots b 0 * deg4QRoots b 3 + deg4QRoots b 1 * deg4QRoots b 2 +
      deg4QRoots b 1 * deg4QRoots b 3 + deg4QRoots b 2 * deg4QRoots b 3 := by rfl

theorem deg4QSigma3_def (b : ℤ) : deg4QSigma3 b =
    deg4QRoots b 0 * deg4QRoots b 1 * deg4QRoots b 2 +
      deg4QRoots b 0 * deg4QRoots b 1 * deg4QRoots b 3 +
      deg4QRoots b 0 * deg4QRoots b 2 * deg4QRoots b 3 +
      deg4QRoots b 1 * deg4QRoots b 2 * deg4QRoots b 3 := by rfl

theorem deg4QSigma4_def (b : ℤ) : deg4QSigma4 b =
    deg4QRoots b 0 * deg4QRoots b 1 * deg4QRoots b 2 * deg4QRoots b 3 := by rfl

/-- For `b > 2`, the four quantized roots `deg4QRoots b i` are pairwise distinct. -/
theorem deg4QRoots_injective {b : ℤ} (hb : 2 < b) : Function.Injective (deg4QRoots b) := by
  have hx0 := deg4Roots_one_lt_zero hb
  have hx1p : 0 < deg4Roots b 1 := by rw [deg4Roots_one_eq_inv hb]; positivity
  have hx1l : deg4Roots b 1 < 1 := by rw [deg4Roots_one_eq_inv hb]; exact inv_lt_one_of_one_lt₀ hx0
  have hord0 : (deg4QRoots b 0).order = 0 :=
    (orderTop_qReal_of_one_le (deg4Roots_irrational hb 0) hx0.le).2.2.2.2.1
  have hord1 : 1 ≤ (deg4QRoots b 1).order := by
    rw [deg4QRoots_def,
      (orderTop_qReal_of_mem_Ioo (deg4Roots_irrational hb 1) hx1p hx1l).2.2.2.1]
    exact Int.le_floor.mpr (by exact_mod_cast (one_lt_one_div hx1p hx1l).le)
  have hord2 : (deg4QRoots b 2).order = -1 := by
    have hx2 : deg4Roots b 2 = -deg4Roots b 1 := by
      rw [deg4Roots_two_eq_neg_inv hb, deg4Roots_one_eq_inv hb]
    rw [deg4QRoots_def,
      (orderTop_qReal_of_neg (deg4Roots_irrational hb 2) (by linarith)).2.2.2.1]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hord3 : (deg4QRoots b 3).order ≤ -2 := by
    have hx3 : deg4Roots b 3 = -deg4Roots b 0 := deg4Roots_three_eq_neg b
    rw [deg4QRoots_def,
      (orderTop_qReal_of_neg (deg4Roots_irrational hb 3) (by linarith)).2.2.2.1]
    have := Int.floor_lt.mpr (by push_cast; linarith : deg4Roots b 3 < ((-1 : ℤ) : ℝ)); omega
  intro i j heq
  have ho : (deg4QRoots b i).order = (deg4QRoots b j).order := congrArg HahnSeries.order heq
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;> first | rfl | omega

private lemma single_q_mul_single_q_inv :
    (HahnSeries.single (1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) *
      HahnSeries.single (-1 : ℤ) (1 : ℤ) = 1 := by
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl

private lemma qReal_pgl_matrix_eq {M : PGL(2, ℤ)} {G : GL (Fin 2) LambdaRing}
    (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {a b c d : LambdaRing} (hMat : (G : Matrix (Fin 2) (Fin 2) LambdaRing) = !![a, b; c, d])
    {x y : ℝ} (hx : Irrational x) (hy : ModularGroup.pgl2zToPGL2 ℝ M • (x : OnePoint ℝ) = y) :
    (lambdaToLaurentZ c * qReal x + lambdaToLaurentZ d) * qReal y =
      lambdaToLaurentZ a * qReal x + lambdaToLaurentZ b := by
  have hmul := qReal_pgl_mul_eq hG hx hy
  rwa [show (G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0 = a by rw [hMat]; rfl,
    show (G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1 = b by rw [hMat]; rfl,
    show (G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0 = c by rw [hMat]; rfl,
    show (G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1 = d by rw [hMat]; rfl] at hmul

private lemma qReal_S_mul_eq {x y : ℝ} (hx : Irrational x)
    (hy : ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglS • (x : OnePoint ℝ) = (y : OnePoint ℝ)) :
    HahnSeries.single (1 : ℤ) (1 : ℤ) * qReal x * qReal y = -1 := by
  have hS : (matSq : Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![0, -((qUnit⁻¹ : LambdaRingˣ) : LambdaRing); 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matSq_apply]
  have hmul := qReal_pgl_matrix_eq (by rw [pgl2qHom_pglS, pglSq_def]) hS hx hy
  rw [map_one, map_zero, map_neg, val_qUnit_inv, lambdaToLaurentZ_laurentToLambda,
    LaurentPolynomial.toLaurentSeries_T, one_mul, add_zero, zero_mul, zero_add] at hmul
  rw [mul_assoc, hmul, mul_neg, single_q_mul_single_q_inv]

/-- All 6 pairwise quantized relations among `X₁, X₂, X₃, X₄` (`b > 2`, lines 1308–1311). -/
theorem deg4_pairwise_q_relations {b : ℤ} (hb : 2 < b) :
    ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * deg4QRoots b 0 * deg4QRoots b 3 =
        -deg4QRoots b 0 - deg4QRoots b 3 + 1 - HahnSeries.single (-1 : ℤ) (1 : ℤ)) ∧
      ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * deg4QRoots b 1 * deg4QRoots b 2 =
        -deg4QRoots b 1 - deg4QRoots b 2 + 1 - HahnSeries.single (-1 : ℤ) (1 : ℤ)) ∧
      (HahnSeries.single (1 : ℤ) (1 : ℤ) * deg4QRoots b 0 * deg4QRoots b 1 =
        (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * (deg4QRoots b 0 + deg4QRoots b 1) + 1) ∧
      (HahnSeries.single (1 : ℤ) (1 : ℤ) * deg4QRoots b 2 * deg4QRoots b 3 =
        (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * (deg4QRoots b 2 + deg4QRoots b 3) + 1) ∧
      (HahnSeries.single (1 : ℤ) (1 : ℤ) * deg4QRoots b 0 * deg4QRoots b 2 = -1) ∧
      (HahnSeries.single (1 : ℤ) (1 : ℤ) * deg4QRoots b 1 * deg4QRoots b 3 = -1) := by
  have hir0 := deg4Roots_irrational hb 0; have hir1 := deg4Roots_irrational hb 1
  have hir2 := deg4Roots_irrational hb 2; have hsym := deg4Roots_symmetries hb
  simp only [deg4QRoots_def]
  refine ⟨?_, ?_, ?_, ?_, qReal_S_mul_eq hir0 hsym.2.2.1, qReal_S_mul_eq hir1 hsym.2.2.2.2.1⟩
  · have hn := (qReal_neg hir0).2; rw [← deg4Roots_three_eq_neg b] at hn; linear_combination hn
  · have hn := (qReal_neg hir1).2
    rw [← show deg4Roots b 2 = -deg4Roots b 1 by
      rw [deg4Roots_two_eq_neg_inv hb, deg4Roots_one_eq_inv hb]] at hn; linear_combination hn
  · have hj := (qReal_inv hir0).2; rw [← deg4Roots_one_eq_inv hb] at hj; linear_combination hj
  · have hj := (qReal_inv hir2).2
    rw [show (deg4Roots b 2)⁻¹ = deg4Roots b 3 by
      rw [deg4Roots_two_eq_neg_inv hb, inv_neg, inv_inv, deg4Roots_three_eq_neg]] at hj
    linear_combination hj

/-- **Quantized Vieta Proposition** (`lines 1267–1277`): exact Vieta relations for `Σ₄, Σ₃, Σ₂`
in `LaurentSeries ℤ`, together with the cleared-denominator quartic in `(LaurentSeries ℤ)[X]` and
the exact divided quartic in `(LaurentSeries ℚ)[X]`. -/
theorem deg4_quantized_vieta {b : ℤ} (hb : 2 < b) :
    let q : LaurentSeries ℤ := HahnSeries.single (1 : ℤ) (1 : ℤ)
    let qInv : LaurentSeries ℤ := HahnSeries.single (-1 : ℤ) (1 : ℤ)
    let qInv2 : LaurentSeries ℤ := HahnSeries.single (-2 : ℤ) (1 : ℤ)
    let qRat : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
    let S₁ : LaurentSeries ℤ := deg4QSigma1 b
    (deg4QSigma4 b = qInv2 ∧
      deg4QSigma3 b = -qInv * S₁ ∧
      (q - 1) * deg4QSigma2 b = (q + qInv - 3) * S₁ + 2 * (1 - qInv)) ∧
    (∀ i : Fin 4,
      (C (q - 1) * X ^ 4 - C ((q - 1) * S₁) * X ^ 3 +
          C ((q + qInv - 3) * S₁ + 2 * (1 - qInv)) * X ^ 2 +
          C ((q - 1) * qInv * S₁) * X + C ((q - 1) * qInv2) :
            (LaurentSeries ℤ)[X]).eval (deg4QRoots b i) = 0) ∧
    (∀ i : Fin 4,
      (X ^ 4 - C (intLaurentToRat S₁) * X ^ 3 +
          C (((qRat + qRat⁻¹ - 3) / (qRat - 1)) * intLaurentToRat S₁ + 2 * qRat⁻¹) * X ^ 2 +
          C (qRat⁻¹ * intLaurentToRat S₁) * X + C (qRat⁻¹ ^ 2) :
            (LaurentSeries ℚ)[X]).eval (intLaurentToRat (deg4QRoots b i)) = 0) := by
  intro q qInv qInv2 qRat S₁
  obtain ⟨hn14, hn23, hj12, hj34, hs13, hs24⟩ := deg4_pairwise_q_relations hb
  have hqi : q * qInv = 1 := single_q_mul_single_q_inv
  have hqi2 : qInv * qInv = qInv2 := by rw [HahnSeries.single_mul_single, mul_one]; rfl
  have hX13 : deg4QRoots b 0 * deg4QRoots b 2 = -qInv := by
    linear_combination qInv * hs13 - (deg4QRoots b 0 * deg4QRoots b 2) * hqi
  have hX24 : deg4QRoots b 1 * deg4QRoots b 3 = -qInv := by
    linear_combination qInv * hs24 - (deg4QRoots b 1 * deg4QRoots b 3) * hqi
  have hS4 : deg4QSigma4 b = qInv2 := by
    rw [deg4QSigma4_def]
    linear_combination (deg4QRoots b 1 * deg4QRoots b 3) * hX13 - qInv * hX24 + hqi2
  have hS3 : deg4QSigma3 b = -qInv * S₁ := by
    rw [deg4QSigma3_def]; dsimp only [S₁]; rw [deg4QSigma1_def]
    linear_combination (deg4QRoots b 1 + deg4QRoots b 3) * hX13 +
      (deg4QRoots b 0 + deg4QRoots b 2) * hX24
  have hS2 : (q - 1) * deg4QSigma2 b = (q + qInv - 3) * S₁ + 2 * (1 - qInv) := by
    have hJ (x y : LaurentSeries ℤ) (h : q * x * y = (q - 1) * (x + y) + 1) :
        (q - 1) * (x * y) = (q - 2 + qInv) * (x + y) + (1 - qInv) := by
      linear_combination congrArg (fun z ↦ qInv * ((q - 1) * z)) h -
        ((q - 1) * (x * y) - (q - 2) * (x + y) - 1) * hqi
    rw [deg4QSigma2_def]; dsimp only [S₁]; rw [deg4QSigma1_def]
    linear_combination
      hJ _ _ hj12 + hJ _ _ hj34 + hn14 + hn23 + (q - 1) * (hX13 + hX24) - 2 * hqi
  have hroot_poly (i : Fin 4) :
      deg4QRoots b i ^ 4 - S₁ * deg4QRoots b i ^ 3 + deg4QSigma2 b * deg4QRoots b i ^ 2 -
        deg4QSigma3 b * deg4QRoots b i + deg4QSigma4 b = 0 := by
    dsimp only [S₁]; rw [deg4QSigma1_def, deg4QSigma2_def, deg4QSigma3_def, deg4QSigma4_def]
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;> ring
  refine ⟨⟨hS4, hS3, hS2⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination (q - 1) * hroot_poly i - deg4QRoots b i ^ 2 * hS2 +
      ((q - 1) * deg4QRoots b i) * hS3 - (q - 1) * hS4
  · have hq_eq : intLaurentToRat q = qRat := by simp [q, qRat]
    have hqi_eq : intLaurentToRat qInv = qRat⁻¹ := eq_inv_of_mul_eq_one_right <| by
      simpa [hq_eq] using congrArg intLaurentToRat hqi
    have hqi2_eq : intLaurentToRat qInv2 = qRat⁻¹ ^ 2 := by rw [← hqi2, map_mul, hqi_eq, sq]
    have hS2_q := congrArg intLaurentToRat hS2; have hS3_q := congrArg intLaurentToRat hS3
    have hS4_q := congrArg intLaurentToRat hS4
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat,
      hq_eq, hqi_eq, hqi2_eq] at hS2_q hS3_q hS4_q
    have hS2_div : intLaurentToRat (deg4QSigma2 b) =
        ((qRat + qRat⁻¹ - 3) / (qRat - 1)) * intLaurentToRat S₁ + 2 * qRat⁻¹ := by
      have hqRat_sub : qRat - 1 ≠ 0 := ne_of_apply_ne (·.coeff 0) (by simp [qRat])
      have hq0 : qRat ≠ 0 := ne_of_apply_ne (·.coeff 1) (by simp [qRat])
      apply mul_left_cancel₀ hqRat_sub; rw [hS2_q]; field_simp
    have hroot_q := congrArg intLaurentToRat (hroot_poly i)
    simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hroot_q
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination hroot_q - intLaurentToRat (deg4QRoots b i) ^ 2 * hS2_div +
      intLaurentToRat (deg4QRoots b i) * hS3_q - hS4_q

/-! ### 3. Klein-4 Galois Group Remark and Reducibility Witness (`b = 7`) -/

/-- The Klein four-subgroup `{1, J, S, N} ≤ PGL(2, ℤ)` generated by `pglJ` and `pglN`. -/
def kleinFourPGL : Subgroup PGL(2, ℤ) := Subgroup.closure {ModularGroup.pglJ, ModularGroup.pglN}

theorem kleinFourPGL_def :
    kleinFourPGL = Subgroup.closure {ModularGroup.pglJ, ModularGroup.pglN} := by rfl

private lemma pglJ_sq : ModularGroup.pglJ ^ 2 = 1 := by
  rw [ModularGroup.pglJ_def, ModularGroup.pglN_mul_pglS_sq]

private lemma pglN_mul_pglJ : ModularGroup.pglN * ModularGroup.pglJ = ModularGroup.pglS := by
  rw [ModularGroup.pglJ_def, ← mul_assoc, ← sq, ModularGroup.pglN_sq, one_mul]

theorem mem_kleinFourPGL_iff (g : PGL(2, ℤ)) :
    g ∈ kleinFourPGL ↔
      g = 1 ∨ g = ModularGroup.pglJ ∨ g = ModularGroup.pglS ∨ g = ModularGroup.pglN := by
  have hJinv : ModularGroup.pglJ⁻¹ = ModularGroup.pglJ :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, pglJ_sq])
  have hJS : ModularGroup.pglJ * ModularGroup.pglS = ModularGroup.pglN := by
    rw [ModularGroup.pglJ_def, mul_assoc, ← sq, ModularGroup.pglS_sq, mul_one]
  have hJN : ModularGroup.pglJ * ModularGroup.pglN = ModularGroup.pglS := by
    rw [← hJS, ← mul_assoc, ← sq, pglJ_sq, one_mul]
  have hSJ : ModularGroup.pglS * ModularGroup.pglJ = ModularGroup.pglN := by
    simpa only [mul_inv_rev, hJinv, ModularGroup.pglS_inv, ModularGroup.pglN_inv] using
      congrArg (·⁻¹) hJS
  have hSN : ModularGroup.pglS * ModularGroup.pglN = ModularGroup.pglJ := by
    simpa only [hJinv, mul_inv_rev, ModularGroup.pglS_inv, ModularGroup.pglN_inv] using
      (congrArg (·⁻¹) ModularGroup.pglJ_def).symm
  constructor
  · intro hg; rw [kleinFourPGL_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> simp
    | one => exact Or.inl rfl
    | mul x y _ _ ihx ihy =>
      rcases ihx with rfl | rfl | rfl | rfl <;> rcases ihy with rfl | rfl | rfl | rfl <;>
        simp [← sq, pglJ_sq, hJS, hJN, hSJ, ModularGroup.pglS_sq, hSN, pglN_mul_pglJ,
          ModularGroup.pglJ_def.symm, ModularGroup.pglN_sq]
    | inv x _ ih =>
      rcases ih with rfl | rfl | rfl | rfl <;>
        simp [hJinv, ModularGroup.pglS_inv, ModularGroup.pglN_inv]
  · rintro (rfl | rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
    · rw [← pglN_mul_pglJ]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
    · exact Subgroup.subset_closure (by simp)

private lemma pgl2_one_J_S_N_distinct :
    (1 : PGL(2, ℤ)) ≠ ModularGroup.pglJ ∧ (1 : PGL(2, ℤ)) ≠ ModularGroup.pglS ∧
      (1 : PGL(2, ℤ)) ≠ ModularGroup.pglN ∧ ModularGroup.pglJ ≠ ModularGroup.pglS ∧
      ModularGroup.pglJ ≠ ModularGroup.pglN ∧ ModularGroup.pglS ≠ ModularGroup.pglN := by
  let act (g : PGL(2, ℤ)) := ModularGroup.pgl2zToPGL2 ℚ g • ((2 : ℚ) : OnePoint ℚ)
  have hJ : act ModularGroup.pglJ = ((1 / 2 : ℚ) : OnePoint ℚ) := by
    dsimp [act]; rw [ModularGroup.pgl2zToPGL2_pglJ_smul_coe (by norm_num)]; norm_num
  have hN : act ModularGroup.pglN = ((-2 : ℚ) : OnePoint ℚ) := by simp [act]
  have hS : act ModularGroup.pglS = ((-1 / 2 : ℚ) : OnePoint ℚ) := by
    simp only [act, ← pglN_mul_pglJ, map_mul, mul_smul]
    rw [ModularGroup.pgl2zToPGL2_pglJ_smul_coe (by norm_num),
      ModularGroup.pgl2zToPGL2_pglN_smul_coe]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    have h := congrArg act heq <;> simp [act, hJ, hS, hN] at h <;> norm_num at h

theorem kleinFourPGL_eq_set : (kleinFourPGL : Set PGL(2, ℤ)) =
    {1, ModularGroup.pglJ, ModularGroup.pglS, ModularGroup.pglN} := by
  ext g; simp [mem_kleinFourPGL_iff]

theorem isKleinFour_kleinFourPGL : IsKleinFour kleinFourPGL := by
  have hd := pgl2_one_J_S_N_distinct
  have hcard : Nat.card kleinFourPGL = 4 := by
    rw [show Nat.card kleinFourPGL = Nat.card (kleinFourPGL : Set PGL(2, ℤ)) from rfl,
      Nat.card_coe_set_eq, kleinFourPGL_eq_set, Set.ncard_insert_of_notMem (by simp [hd]),
      Set.ncard_insert_of_notMem (by simp [hd]), Set.ncard_insert_of_notMem (by simp [hd]),
      Set.ncard_singleton]
  have hdvd : Monoid.exponent kleinFourPGL ∣ 2 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ by
      ext1; simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      rcases (mem_kleinFourPGL_iff x.1).mp x.2 with h | h | h | h <;>
        simp [h, pglJ_sq, ModularGroup.pglS_sq, ModularGroup.pglN_sq]
  let gN : kleinFourPGL :=
    ⟨ModularGroup.pglN, (mem_kleinFourPGL_iff _).mpr (.inr (.inr (.inr rfl)))⟩
  have hne1 : Monoid.exponent kleinFourPGL ≠ 1 := fun h1 ↦ hd.2.2.1 <|
    (congrArg Subtype.val (by simpa [h1] using Monoid.pow_exponent_eq_one gN : gN = 1)).symm
  exact ⟨hcard, ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hne1⟩

private lemma poly4_root_mem_four_set {b : ℤ} {L : Type*} [Field L] [Algebra ℚ L] {α : L}
    (hα : aeval α (poly4 b) = 0) {β : L} (hβ : aeval β (poly4 b) = 0) :
    β = α ∨ β = α⁻¹ ∨ β = -α⁻¹ ∨ β = -α := by
  have hα0 : α ≠ 0 := fun hz ↦ by rw [poly4_def] at hα; simp [hz] at hα
  have hα_eq : α ^ 4 - (b : L) * α ^ 2 + 1 = 0 := by simpa [poly4_def] using hα
  have hβ_eq : β ^ 4 - (b : L) * β ^ 2 + 1 = 0 := by simpa [poly4_def] using hβ
  have hsum : α ^ 2 + (α⁻¹) ^ 2 = (b : L) := by
    rw [inv_pow]; field_simp [pow_ne_zero 2 hα0]; linear_combination hα_eq
  have hfac : (β - α) * (β + α) * (β - α⁻¹) * (β + α⁻¹) = 0 := by
    linear_combination hβ_eq - β ^ 2 * hsum + (by rw [← mul_pow, mul_inv_cancel₀ hα0, one_pow] :
      α ^ 2 * (α⁻¹) ^ 2 = 1)
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hfac
  rcases hfac with ((rfl | rfl) | rfl) | rfl <;> simp

private lemma splittingField_finrank_eq {p q : ℚ[X]} (hqm : q.Monic) (hqi : Irreducible q)
    {α : p.SplittingField} (hα : aeval α q = 0)
    (hsub : ∀ β ∈ p.rootSet p.SplittingField, β ∈ (ℚ⟮α⟯ : Set p.SplittingField)) :
    Module.finrank ℚ p.SplittingField = q.natDegree := by
  have htop : (ℚ⟮α⟯ : IntermediateField ℚ p.SplittingField) = ⊤ := eq_top_iff.mpr fun x _ ↦
    (Algebra.adjoin_le_iff.mpr hsub) (by rw [SplittingField.adjoin_rootSet]; exact Algebra.mem_top)
  rw [← LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv, ← htop,
    IntermediateField.adjoin.finrank (.of_finite ℚ α),
    (minpoly.eq_of_irreducible_of_monic hqi hα hqm).symm]

/-- **Galois group remark (`lines 1323–1326`)**: for `b > 2` with `poly4 b` irreducible over `ℚ`,
the Galois group `(poly4 b).Gal` is a Klein four-group isomorphic to `{1, J, S, N} ≤ PGL(2, ℤ)`,
acting on the real roots `deg4Roots b` via Möbius transformations as in Figure `\ref{galois4}`. -/
theorem deg4_gal_isKleinFour {b : ℤ} (hb : 2 < b) (hirr : Irreducible (poly4 b)) :
    IsKleinFour (poly4 b).Gal ∧ Nonempty ((poly4 b).Gal ≃* kleinFourPGL) ∧
      ∃ (e : (poly4 b).Gal ≃* kleinFourPGL) (ι : (poly4 b).SplittingField →ₐ[ℚ] ℝ),
        ∀ (σ : (poly4 b).Gal) (r : (poly4 b).SplittingField) (i : Fin 4),
          ι r = deg4Roots b i →
          ((ι (σ r) : ℝ) : OnePoint ℝ) =
            ModularGroup.pgl2zToPGL2 ℝ (e σ).1 • (deg4Roots b i : OnePoint ℝ) := by
  classical
  let L := (poly4 b).SplittingField
  let ι : L →ₐ[ℚ] ℝ := IsSplittingField.lift L (poly4 b) <|
    (deg4Roots_classical_vieta hb).2.2.2.2 ▸
      (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  obtain ⟨α₀, hα₀_ev⟩ := (SplittingField.splits (poly4 b)).exists_eval_eq_zero
    (by rw [degree_map, Polynomial.degree_eq_natDegree (poly4_ne_zero b), poly4_natDegree]; decide)
  obtain ⟨i₀, hi₀⟩ := deg4Roots_eq_set hb (x := ι α₀) (by
    rw [← eval₂_eq_eval_map, ← aeval_def, aeval_algHom_apply, aeval_def, eval₂_eq_eval_map,
      hα₀_ev, map_zero])
  let α : L := match i₀ with | 0 => α₀ | 1 => α₀⁻¹ | 2 => -α₀⁻¹ | 3 => -α₀
  have hι_α : ι α = deg4Roots b 0 := by
    rcases fin4_eq i₀ with rfl | rfl | rfl | rfl <;>
      simp [α, hi₀, deg4Roots_one_eq_inv hb, deg4Roots_two_eq_neg_inv hb]
  have hα : aeval α (poly4 b) = 0 := ι.toRingHom.injective <| by
    change ι (aeval α (poly4 b)) = ι 0
    rw [← aeval_algHom_apply, aeval_def, eval₂_eq_eval_map, hι_α, deg4Roots_eval_zero hb 0,
      map_zero]
  let rL : Fin 4 → L := fun i ↦ match i with | 0 => α | 1 => α⁻¹ | 2 => -α⁻¹ | 3 => -α
  have hι_rL (i : Fin 4) : ι (rL i) = deg4Roots b i := by
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
      simp [rL, hι_α, deg4Roots_one_eq_inv hb, deg4Roots_two_eq_neg_inv hb]
  have hrL_inj : Function.Injective rL := fun i j hij ↦
    deg4Roots_injective hb (by rw [← hι_rL i, ← hι_rL j, hij])
  have hfin : Module.finrank ℚ L = 4 := by
    rw [splittingField_finrank_eq (poly4_monic b) hirr hα fun β hβ ↦ ?_, poly4_natDegree]
    have hm : α ∈ (ℚ⟮α⟯ : IntermediateField ℚ L) := IntermediateField.mem_adjoin_simple_self _ _
    rcases poly4_root_mem_four_set hα (aeval_eq_zero_of_mem_rootSet hβ) with
      rfl | rfl | rfl | rfl <;> first
      | exact hm | exact inv_mem hm | exact neg_mem (inv_mem hm) | exact neg_mem hm
  have hcard : Nat.card (poly4 b).Gal = 4 := by rw [Gal.card_of_separable hirr.separable, hfin]
  have hσ_mem (σ : (poly4 b).Gal) : σ α = rL 0 ∨ σ α = rL 1 ∨ σ α = rL 2 ∨ σ α = rL 3 :=
    poly4_root_mem_four_set hα (by
      change aeval (σ.toAlgHom α) (poly4 b) = 0; rw [aeval_algHom_apply, hα, map_zero])
  have gal_ext {σ₁ σ₂ : (poly4 b).Gal} (h : σ₁ α = σ₂ α) : σ₁ = σ₂ := by
    ext β hβ; rcases poly4_root_mem_four_set hα (aeval_eq_zero_of_mem_rootSet hβ) with
      rfl | rfl | rfl | rfl <;> simp [h]
  have hsq (σ : (poly4 b).Gal) : σ ^ 2 = 1 := gal_ext <| by
    have hone : (1 : (poly4 b).Gal) α = α := rfl
    rcases hσ_mem σ with h | h | h | h <;>
      { change σ (σ α) = (1 : (poly4 b).Gal) α; simp [rL, h, hone] }
  have hexp : Monoid.exponent (poly4 b).Gal = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hsq)).resolve_left fun h1 ↦ by
      have hc := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun (x y : (poly4 b).Gal) ↦
        (by simpa [h1] using Monoid.pow_exponent_eq_one x : x = 1).trans
          (by simpa [h1] using Monoid.pow_exponent_eq_one y : y = 1).symm⟩
      rw [← Nat.card_eq_fintype_card] at hc; omega
  have memK := mem_kleinFourPGL_iff
  let kJ : kleinFourPGL := ⟨ModularGroup.pglJ, (memK _).mpr (.inr (.inl rfl))⟩
  let kS : kleinFourPGL := ⟨ModularGroup.pglS, (memK _).mpr (.inr (.inr (.inl rfl)))⟩
  let kN : kleinFourPGL := ⟨ModularGroup.pglN, (memK _).mpr (.inr (.inr (.inr rfl)))⟩
  let f : (poly4 b).Gal → kleinFourPGL := fun σ ↦
    if σ α = rL 0 then 1 else if σ α = rL 1 then kJ else if σ α = rL 2 then kS else kN
  have hf_val (σ : (poly4 b).Gal) :
      (σ α = rL 0 ∧ f σ = 1) ∨ (σ α = rL 1 ∧ f σ = kJ) ∨
      (σ α = rL 2 ∧ f σ = kS) ∨ (σ α = rL 3 ∧ f σ = kN) := by
    rcases hσ_mem σ with h | h | h | h <;> { dsimp only [f]; rw [h]; simp [hrL_inj.eq_iff] }
  have hinj : Function.Injective f := fun σ₁ σ₂ heq ↦ gal_ext <| by
    have hd := pgl2_one_J_S_N_distinct
    rcases hf_val σ₁ with ⟨ha₁, hf₁⟩ | ⟨ha₁, hf₁⟩ | ⟨ha₁, hf₁⟩ | ⟨ha₁, hf₁⟩ <;>
      rcases hf_val σ₂ with ⟨ha₂, hf₂⟩ | ⟨ha₂, hf₂⟩ | ⟨ha₂, hf₂⟩ | ⟨ha₂, hf₂⟩ <;>
      first | exact ha₁.trans ha₂.symm | {
        have hv := congrArg Subtype.val (hf₁.symm.trans (heq.trans hf₂))
        simp only [kJ, kS, kN, OneMemClass.coe_one] at hv; simp [hv] at hd }
  let _instFinK4 : Fintype kleinFourPGL := @Fintype.ofFinite _
    (Nat.finite_of_card_ne_zero (by rw [isKleinFour_kleinFourPGL.card_four]; decide))
  let e : (poly4 b).Gal ≃* kleinFourPGL :=
    @IsKleinFour.mulEquiv _ _ _ _ ⟨hcard, hexp⟩ isKleinFour_kleinFourPGL
      (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
          isKleinFour_kleinFourPGL.card_four]⟩))
      (by change f 1 = 1; dsimp only [f]; rw [show (1 : (poly4 b).Gal) α = rL 0 from rfl]; simp)
  refine ⟨⟨hcard, hexp⟩, ⟨e⟩, e, ι, fun σ r i hir ↦ ?_⟩
  obtain rfl := ι.toRingHom.injective (hir.trans (hι_rL i).symm)
  rw [show (e σ).1 = (f σ).1 from rfl]
  rcases hf_val σ with ⟨hσα, hfeq⟩ | ⟨hσα, hfeq⟩ | ⟨hσα, hfeq⟩ | ⟨hσα, hfeq⟩ <;>
    (rw [hfeq]; try dsimp only [kJ, kS, kN]
     rcases fin4_eq i with rfl | rfl | rfl | rfl <;> dsimp only [rL] <;>
       (try rw [OneMemClass.coe_one, map_one, one_smul]) <;>
       (try rw [pgl2zToPGL2_pglJ_smul_real (deg4Roots_ne_zero hb _)]) <;>
       (try rw [pgl2zToPGL2_pglS_smul_real (deg4Roots_ne_zero hb _)]) <;>
       (try rw [pgl2zToPGL2_pglN_smul_real]) <;>
       simp only [map_inv₀, map_neg, hσα, hι_rL, deg4Roots_one_eq_inv hb,
         deg4Roots_two_eq_neg_inv hb, deg4Roots_three_eq_neg, inv_inv, inv_neg, neg_neg])

theorem deg4_gal_isKleinFour_of_not_sq {b : ℤ} (hb : 2 < b)
    (hnot : ∀ n : ℕ, b ≠ (n : ℤ) ^ 2 + 2 ∧ b ≠ (n : ℤ) ^ 2 - 2) :
    IsKleinFour (poly4 b).Gal ∧ Nonempty ((poly4 b).Gal ≃* kleinFourPGL) ∧
      ∃ (e : (poly4 b).Gal ≃* kleinFourPGL) (ι : (poly4 b).SplittingField →ₐ[ℚ] ℝ),
        ∀ (σ : (poly4 b).Gal) (r : (poly4 b).SplittingField) (i : Fin 4),
          ι r = deg4Roots b i →
          ((ι (σ r) : ℝ) : OnePoint ℝ) =
            ModularGroup.pgl2zToPGL2 ℝ (e σ).1 • (deg4Roots b i : OnePoint ℝ) :=
  deg4_gal_isKleinFour hb ((deg4_irreducible_iff b).mpr fun ⟨n, hn⟩ ↦
    hn.elim (hnot n).1 (hnot n).2)

private lemma quad_pm3_irr {s : ℤ} (hs : s = 3 ∨ s = -3) :
    Irreducible (X ^ 2 + C (s : ℚ) * X + 1 : ℚ[X]) := by
  let q : ℚ[X] := X ^ 2 + C (s : ℚ) * X + 1
  have hqm : q.Monic := by dsimp [q]; monicity!
  have hqd : q.natDegree = 2 := by dsimp [q]; compute_degree!
  rw [hqm.irreducible_iff_lt_natDegree_lt (fun h ↦ by rw [h, natDegree_one] at hqd; omega)]
  rintro u hum hud ⟨v, hv⟩
  have hu1 : u.natDegree = 1 :=
    Nat.le_antisymm (Finset.mem_Ioc.mp (hqd ▸ hud)).2 (Finset.mem_Ioc.mp (hqd ▸ hud)).1
  rw [hum.eq_X_add_C hu1] at hv
  have hq : (-(u.coeff 0)) ^ 2 + (s : ℚ) * (-(u.coeff 0)) + 1 = 0 := by
    simpa [q] using (by rw [hv, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul] :
      q.eval (-(u.coeff 0)) = 0)
  rcases rat_quad_monic_one_root hq with h1 | h1 <;> rw [h1] at hq <;> rcases hs with rfl | rfl <;>
    norm_num at hq

/-- Reducible boundary witness (`b = 7 = 3^2 - 2`): `poly4 7 = (x^2 - 3x + 1)(x^2 + 3x + 1)` is
reducible and has Galois group of cardinality `2` (NOT Klein-4). -/
theorem deg4_gal_seven_card_two :
    ¬ Irreducible (poly4 7) ∧ Nat.card (poly4 7).Gal = 2 ∧ ¬ IsKleinFour (poly4 7).Gal := by
  have hnot_irr : ¬ Irreducible (poly4 7) := by
    rw [deg4_irreducible_iff]; push Not; exact ⟨3, Or.inr (by norm_num)⟩
  let q₁ : ℚ[X] := X ^ 2 + C ((-3 : ℤ) : ℚ) * X + 1
  let q₂ : ℚ[X] := X ^ 2 + C ((3 : ℤ) : ℚ) * X + 1
  have hfac : poly4 7 = q₁ * q₂ := by
    rw [poly4_def]; simp only [q₁, q₂, Int.cast_ofNat, Int.cast_neg, map_neg, map_ofNat]; ring
  have hq1_m : q₁.Monic := by dsimp [q₁]; monicity!
  have hq1_d : q₁.natDegree = 2 := by dsimp [q₁]; compute_degree!
  have hq1_i : Irreducible q₁ := quad_pm3_irr (Or.inr rfl)
  have hcop : IsCoprime q₁ q₂ := ⟨C (1 / 6 : ℚ) * (3 + X), C (1 / 6 : ℚ) * (3 - X), by
    have h6 : C (1 / 6 : ℚ) * 6 = 1 := by rw [← map_ofNat C 6, ← map_mul]; norm_num
    simp only [q₁, q₂, Int.cast_ofNat, Int.cast_neg, map_neg, map_ofNat]; linear_combination h6⟩
  have hsep : (poly4 7).Separable :=
    hfac ▸ hq1_i.separable.mul (quad_pm3_irr (Or.inl rfl)).separable hcop
  let L := (poly4 7).SplittingField
  obtain ⟨α, hα_ev⟩ := ((SplittingField.splits (poly4 7)).of_dvd (map_ne_zero (poly4_ne_zero 7))
    ((map_dvd_map' _).mpr ⟨q₂, hfac⟩)).exists_eval_eq_zero
      (by rw [degree_map, Polynomial.degree_eq_natDegree hq1_m.ne_zero, hq1_d]; decide)
  have hα : aeval α q₁ = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hα_sq : α ^ 2 - 3 * α + 1 = 0 := by
    simp only [q₁, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, Int.cast_neg,
      Int.cast_ofNat, eq_ratCast, Rat.cast_neg, Rat.cast_ofNat] at hα; linear_combination hα
  have hfin : Module.finrank ℚ L = 2 := by
    rw [splittingField_finrank_eq hq1_m hq1_i hα fun β hβ ↦ ?_, hq1_d]
    have h7 : β ^ 4 - 7 * β ^ 2 + 1 = 0 := by
      simpa [poly4_def] using aeval_eq_zero_of_mem_rootSet hβ
    have hβ_fac : (β - α) * (β - (3 - α)) * (β + α) * (β - (α - 3)) = 0 := by
      linear_combination h7 - (2 * β ^ 2 + 2 - (α ^ 2 - 3 * α + 1)) * hα_sq
    have hm : α ∈ (ℚ⟮α⟯ : IntermediateField ℚ L) := IntermediateField.mem_adjoin_simple_self _ _
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hβ_fac
    rcases hβ_fac with ((rfl | rfl) | rfl) | rfl <;> first | exact hm |
      exact sub_mem (IntermediateField.algebraMap_mem _ 3) hm | exact neg_mem hm |
      exact sub_mem hm (IntermediateField.algebraMap_mem _ 3)
  exact ⟨hnot_irr, by rw [Gal.card_of_separable hsep, hfin],
    fun hK4 ↦ by have h4 := hK4.card_four; rw [Gal.card_of_separable hsep, hfin] at h4; omega⟩

/-! ### 4. Worked Examples: `b = n^2 - 2` (`n ≥ 3`) and `b = n^2 + 2` (`n ≥ 1`) -/

/-- Factorization `x^4 - (n^2 - 2)x^2 + 1 = (x^2 - nx + 1)(x^2 + nx + 1)` over `ℚ`. -/
theorem poly4_factor_sq_sub_two (n : ℤ) :
    poly4 (n ^ 2 - 2) = (X ^ 2 - C (n : ℚ) * X + 1) * (X ^ 2 + C (n : ℚ) * X + 1) := by
  rw [poly4_def]; simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, map_sub, map_pow,
    map_ofNat]; ring

/-- Factorization `x^4 - (n^2 + 2)x^2 + 1 = (x^2 - nx - 1)(x^2 + nx - 1)` over `ℚ`. -/
theorem poly4_factor_sq_add_two (n : ℤ) :
    poly4 (n ^ 2 + 2) = (X ^ 2 - C (n : ℚ) * X - 1) * (X ^ 2 + C (n : ℚ) * X - 1) := by
  rw [poly4_def]; simp only [Int.cast_add, Int.cast_pow, Int.cast_ofNat, map_add, map_pow,
    map_ofNat]; ring

/-- Matrix identity `R_q^k S_q = !![ [k]_q^♯, -q^{k-1}; 1, 0 ]` in `GL (Fin 2) LambdaRing`. -/
theorem matRq_zpow_mul_matSq (k : ℤ) :
    ((matRq ^ k * matSq : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![qIntZ qUnit k, -((qUnit ^ (k - 1) : LambdaRingˣ) : LambdaRing); 1, 0] := by
  have h01 : ((qUnit ^ k : LambdaRingˣ) : LambdaRing) *
      (-((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) =
      -((qUnit ^ (k - 1) : LambdaRingˣ) : LambdaRing) := by
    rw [mul_neg, ← zpow_neg_one qUnit, ← Units.val_mul, ← zpow_add, ← sub_eq_add_neg]
  ext i j; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matRq_zpow, matSq_apply, h01]

/-- Projective/scalar matrix identity
`q^{-k} (N_q R_q^k S_q) = !![ [-k]_q^♭, q⁻¹; 1, q⁻¹ - 1 ]` in `GL (Fin 2) LambdaRing`. -/
theorem matNq_mul_matRq_zpow_mul_matSq_scaled (k : ℤ) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit ^ (-k)) *
        (matNq * (matRq ^ k * matSq)) : GL (Fin 2) LambdaRing) :
          Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![qFlatInt qUnit (-k), ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing);
         1, ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) - 1] := by
  have hqk (m : ℤ) : ((qUnit ^ (-k) : LambdaRingˣ) : LambdaRing) *
      ((qUnit ^ m : LambdaRingˣ) : LambdaRing) =
        ((qUnit ^ (m - k) : LambdaRingˣ) : LambdaRing) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; omega
  ext i j
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matRq_zpow_mul_matSq]
  fin_cases i <;> fin_cases j <;>
    simp only [matNq_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [mul_add, mul_one, mul_sub, mul_one, ← zpow_neg_one qUnit, hqk (-1),
      show -1 - k = -k - 1 by omega, neg_one_mul, mul_neg, ← qIntZ_neg, qFlatInt_def,
      qIntZ_sub_one qUnit (-k)]; ring
  · rw [mul_zero, add_zero, neg_mul_neg, one_mul, hqk (k - 1),
      show k - 1 - k = (-1 : ℤ) by omega, zpow_neg_one]
  · rw [mul_one, ← val_qUnit, sub_one_mul_qIntZ_add_one, hqk k, sub_self, zpow_zero,
      Units.val_one]
  · rw [mul_zero, add_zero, ← val_qUnit, mul_neg, sub_mul, one_mul, ← Units.val_mul,
      ← zpow_one_add, show (1 : ℤ) + (k - 1) = k by omega, mul_neg, mul_sub, hqk k, hqk (k - 1),
      sub_self, zpow_zero, Units.val_one, show k - 1 - k = (-1 : ℤ) by omega, zpow_neg_one]
    ring

private lemma pgl2_T_pow_S_smul_real (k : ℤ) {x : ℝ} (hx : x ≠ 0) :
    ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ k * ModularGroup.pglS) • (x : OnePoint ℝ) =
      (((k : ℝ) - x⁻¹ : ℝ) : OnePoint ℝ) := by
  have hT : ((Matrix.SpecialLinearGroup.toGL (ModularGroup.T ^ k) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ModularGroup.coe_T_zpow]
  rw [map_mul, mul_smul, pgl2zToPGL2_pglS_smul_real hx, ModularGroup.pglT_def, ← map_zpow,
    ← QuotientGroup.mk_zpow, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.GeneralLinearGroup.map_apply, hT, eq_intCast, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, zero_mul,
    Int.cast_one, zero_add, one_ne_zero, ↓reduceIte, one_mul, div_one, add_comm, sub_eq_add_neg]

private lemma quad_vieta_distinct {a b' c d : LaurentSeries ℤ} (hab : a ≠ b')
    (ha : a ^ 2 + c * a + d = 0) (hb : b' ^ 2 + c * b' + d = 0) : a + b' = -c ∧ a * b' = d := by
  have hsum : a + b' = -c := by linear_combination (mul_eq_zero.mp (by linear_combination ha - hb :
    (a - b') * (a + b' + c) = 0)).resolve_left (sub_ne_zero.mpr hab)
  exact ⟨hsum, by linear_combination -ha + a * hsum⟩

/-- Root equations and modular fixed-point identifications for `b = n^2 - 2` (`n ≥ 3`). -/
theorem deg4_ex_sq_sub_two_roots {n : ℤ} (hn : 3 ≤ n) :
    let b := n ^ 2 - 2
    let x₁ := deg4Roots b 0; let x₂ := deg4Roots b 1
    let x₃ := deg4Roots b 2; let x₄ := deg4Roots b 3
    2 < b ∧
    (x₁ ^ 2 - (n : ℝ) * x₁ + 1 = 0 ∧ x₂ ^ 2 - (n : ℝ) * x₂ + 1 = 0 ∧
      x₃ ^ 2 + (n : ℝ) * x₃ + 1 = 0 ∧ x₄ ^ 2 + (n : ℝ) * x₄ + 1 = 0) ∧
    (ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ n * ModularGroup.pglS) •
        (x₁ : OnePoint ℝ) = (x₁ : OnePoint ℝ) ∧
      ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ n * ModularGroup.pglS) •
        (x₂ : OnePoint ℝ) = (x₂ : OnePoint ℝ) ∧
      ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ (-n) * ModularGroup.pglS) •
        (x₃ : OnePoint ℝ) = (x₃ : OnePoint ℝ) ∧
      ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ (-n) * ModularGroup.pglS) •
        (x₄ : OnePoint ℝ) = (x₄ : OnePoint ℝ)) := by
  intro b x₁ x₂ x₃ x₄
  have hb : 2 < b := by dsimp only [b]; nlinarith
  have hx_pos {x : ℝ} (hx0 : 0 < x) (hx : ((poly4 b).map (algebraMap ℚ ℝ)).eval x = 0) :
      x ^ 2 - (n : ℝ) * x + 1 = 0 := by
    rw [poly4_eval_real, show (b : ℝ) = (n : ℝ) ^ 2 - 2 by dsimp only [b]; push_cast; ring]
      at hx
    exact (mul_eq_zero.mp (by linear_combination hx :
      (x ^ 2 - (n : ℝ) * x + 1) * (x ^ 2 + (n : ℝ) * x + 1) = 0)).resolve_right
      (by nlinarith [(by exact_mod_cast hn : (3 : ℝ) ≤ n)])
  have h1q := hx_pos (by linarith [deg4Roots_one_lt_zero hb]) (deg4Roots_eval_zero hb 0)
  have h2q := hx_pos
    (by have := deg4Roots_one_lt_zero hb; rw [deg4Roots_one_eq_inv hb]; positivity)
    (deg4Roots_eval_zero hb 1)
  have h3q : x₃ ^ 2 + (n : ℝ) * x₃ + 1 = 0 := by
    rw [show x₃ = -x₂ by dsimp [x₃, x₂]; rw [deg4Roots_two_eq_neg_inv hb, deg4Roots_one_eq_inv hb]]
    linear_combination h2q
  have h4q : x₄ ^ 2 + (n : ℝ) * x₄ + 1 = 0 := by
    rw [show x₄ = -x₁ from deg4Roots_three_eq_neg b]; linear_combination h1q
  have hfix (k : ℤ) {x : ℝ} (hx0 : x ≠ 0) (hxq : x ^ 2 - (k : ℝ) * x + 1 = 0) :
      ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ k * ModularGroup.pglS) •
        (x : OnePoint ℝ) = (x : OnePoint ℝ) := by
    rw [pgl2_T_pow_S_smul_real k hx0, OnePoint.coe_eq_coe]; field_simp
    linear_combination -hxq
  exact ⟨hb, ⟨h1q, h2q, h3q, h4q⟩,
    hfix n (deg4Roots_ne_zero hb 0) h1q, hfix n (deg4Roots_ne_zero hb 1) h2q,
    hfix (-n) (deg4Roots_ne_zero hb 2) (by push_cast; linear_combination h3q),
    hfix (-n) (deg4Roots_ne_zero hb 3) (by push_cast; linear_combination h4q)⟩

/-- **Worked example `b = n^2 - 2` (`n ≥ 3`, lines 1330–1357)**: quantized quadratic equations,
pairwise sums/products, and all 4 explicit Vieta formulas in `LaurentSeries ℤ`. -/
theorem deg4_ex_sq_sub_two_vieta {n : ℤ} (hn : 3 ≤ n) :
    let b := n ^ 2 - 2
    let sharp : ℤ → LaurentSeries ℤ := fun k ↦ LaurentPolynomial.toLaurentSeries (qIntLaurent k)
    let qPow : ℤ → LaurentSeries ℤ := fun k ↦ HahnSeries.single k (1 : ℤ)
    let X₁ := deg4QRoots b 0; let X₂ := deg4QRoots b 1
    let X₃ := deg4QRoots b 2; let X₄ := deg4QRoots b 3
    (X₁ ^ 2 - sharp n * X₁ + qPow (n - 1) = 0 ∧
      X₂ ^ 2 - sharp n * X₂ + qPow (n - 1) = 0 ∧
      X₃ ^ 2 - sharp (-n) * X₃ + qPow (-n - 1) = 0 ∧
      X₄ ^ 2 - sharp (-n) * X₄ + qPow (-n - 1) = 0) ∧
    (X₁ + X₂ = sharp n ∧ X₁ * X₂ = qPow (n - 1) ∧
      X₃ + X₄ = sharp (-n) ∧ X₃ * X₄ = qPow (-n - 1)) ∧
    (deg4QSigma4 b = qPow (-2) ∧
      deg4QSigma3 b = qPow (n - 1) * sharp (-n) + qPow (-n - 1) * sharp n ∧
      deg4QSigma2 b = sharp n * sharp (-n) + qPow (-n - 1) + qPow (n - 1) ∧
      deg4QSigma1 b = sharp n + sharp (-n)) := by
  intro b sharp qPow X₁ X₂ X₃ X₄
  obtain ⟨hb, _, hfix1, hfix2, hfix3, hfix4⟩ := deg4_ex_sq_sub_two_roots hn
  have hq_fix (k : ℤ) (i : Fin 4)
      (hfix : ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ k * ModularGroup.pglS) •
        (deg4Roots b i : OnePoint ℝ) = (deg4Roots b i : OnePoint ℝ)) :
      deg4QRoots b i ^ 2 - sharp k * deg4QRoots b i + qPow (k - 1) = 0 := by
    have hmul := qReal_pgl_matrix_eq
      (by simp only [map_mul, map_zpow, pgl2qHom_pglT, pgl2qHom_pglS, pglRq_def, pglSq_def])
      (matRq_zpow_mul_matSq k) (deg4Roots_irrational hb i) hfix
    rw [← laurentToLambda_qIntLaurent, ← laurentToLambda_T, map_neg,
      lambdaToLaurentZ_laurentToLambda, lambdaToLaurentZ_laurentToLambda,
      LaurentPolynomial.toLaurentSeries_T, map_one, map_zero] at hmul
    rw [deg4QRoots_def]; linear_combination hmul
  have hq1 := hq_fix n 0 hfix1; have hq2 := hq_fix n 1 hfix2
  have hq3 := hq_fix (-n) 2 hfix3; have hq4 := hq_fix (-n) 3 hfix4
  obtain ⟨hs12, hm12⟩ := quad_vieta_distinct (c := -sharp n) (d := qPow (n - 1))
    ((deg4QRoots_injective hb).ne (by decide : (0 : Fin 4) ≠ 1))
    (by linear_combination hq1) (by linear_combination hq2)
  obtain ⟨hs34, hm34⟩ := quad_vieta_distinct (c := -sharp (-n)) (d := qPow (-n - 1))
    ((deg4QRoots_injective hb).ne (by decide : (2 : Fin 4) ≠ 3))
    (by linear_combination hq3) (by linear_combination hq4)
  rw [neg_neg] at hs12 hs34
  refine ⟨⟨hq1, hq2, hq3, hq4⟩, ⟨hs12, hm12, hs34, hm34⟩, ?_, ?_, ?_, ?_⟩
  · have hq2 : qPow (n - 1) * qPow (-n - 1) = qPow (-2) := by
      dsimp only [qPow]; rw [HahnSeries.single_mul_single, one_mul]; congr 2; ring
    rw [deg4QSigma4_def]; linear_combination (X₃ * X₄) * hm12 + qPow (n - 1) * hm34 + hq2
  · rw [deg4QSigma3_def]; linear_combination
      (X₃ + X₄) * hm12 + qPow (n - 1) * hs34 + (X₁ + X₂) * hm34 + qPow (-n - 1) * hs12
  · rw [deg4QSigma2_def]; linear_combination hm12 + hm34 + hs12 * sharp (-n) + (X₁ + X₂) * hs34
  · rw [deg4QSigma1_def]; linear_combination hs12 + hs34

/-- Root equations and modular fixed-point identifications for `b = n^2 + 2` (`n ≥ 1`). -/
theorem deg4_ex_sq_add_two_roots {n : ℤ} (hn : 1 ≤ n) :
    let b := n ^ 2 + 2
    let x₁ := deg4Roots b 0; let x₂ := deg4Roots b 1
    let x₃ := deg4Roots b 2; let x₄ := deg4Roots b 3
    let act := ModularGroup.pgl2zToPGL2 ℝ
    2 < b ∧
    (x₁ ^ 2 - (n : ℝ) * x₁ - 1 = 0 ∧ x₃ ^ 2 - (n : ℝ) * x₃ - 1 = 0 ∧
      x₂ ^ 2 + (n : ℝ) * x₂ - 1 = 0 ∧ x₄ ^ 2 + (n : ℝ) * x₄ - 1 = 0) ∧
    (act (ModularGroup.pglN * (ModularGroup.pglT ^ (-n) * ModularGroup.pglS)) •
        (x₁ : OnePoint ℝ) = (x₁ : OnePoint ℝ) ∧
      act (ModularGroup.pglN * (ModularGroup.pglT ^ (-n) * ModularGroup.pglS)) •
        (x₃ : OnePoint ℝ) = (x₃ : OnePoint ℝ) ∧
      act (ModularGroup.pglN * (ModularGroup.pglT ^ n * ModularGroup.pglS)) •
        (x₂ : OnePoint ℝ) = (x₂ : OnePoint ℝ) ∧
      act (ModularGroup.pglN * (ModularGroup.pglT ^ n * ModularGroup.pglS)) •
        (x₄ : OnePoint ℝ) = (x₄ : OnePoint ℝ)) := by
  intro b x₁ x₂ x₃ x₄ act
  have hb : 2 < b := by dsimp only [b]; nlinarith
  have h1q : x₁ ^ 2 - (n : ℝ) * x₁ - 1 = 0 := by
    have hx := deg4Roots_eval_zero hb 0
    rw [poly4_eval_real, show (b : ℝ) = (n : ℝ) ^ 2 + 2 by dsimp only [b]; push_cast; ring]
      at hx
    exact (mul_eq_zero.mp (by linear_combination hx :
      (x₁ ^ 2 - (n : ℝ) * x₁ - 1) * (x₁ ^ 2 + (n : ℝ) * x₁ - 1) = 0)).resolve_right
      (by nlinarith [deg4Roots_one_lt_zero hb, (by exact_mod_cast hn : (1 : ℝ) ≤ n)])
  have h3q : x₃ ^ 2 - (n : ℝ) * x₃ - 1 = 0 := by
    have hx1_ne : x₁ ≠ 0 := deg4Roots_ne_zero hb 0
    rw [show x₃ = -x₁⁻¹ from deg4Roots_two_eq_neg_inv hb]; field_simp; linear_combination -h1q
  have h2q : x₂ ^ 2 + (n : ℝ) * x₂ - 1 = 0 := by
    rw [show x₂ = -x₃ by
      dsimp only [x₂, x₃]; rw [deg4Roots_one_eq_inv hb, deg4Roots_two_eq_neg_inv hb, neg_neg]]
    linear_combination h3q
  have h4q : x₄ ^ 2 + (n : ℝ) * x₄ - 1 = 0 := by
    rw [show x₄ = -x₁ from deg4Roots_three_eq_neg b]; linear_combination h1q
  have hfix (k : ℤ) {x : ℝ} (hx0 : x ≠ 0) (hxq : x ^ 2 + (k : ℝ) * x - 1 = 0) :
      act (ModularGroup.pglN * (ModularGroup.pglT ^ k * ModularGroup.pglS)) •
        (x : OnePoint ℝ) = (x : OnePoint ℝ) := by
    rw [map_mul, mul_smul, pgl2_T_pow_S_smul_real k hx0, pgl2zToPGL2_pglN_smul_real,
      OnePoint.coe_eq_coe]; field_simp; linear_combination -hxq
  exact ⟨hb, ⟨h1q, h3q, h2q, h4q⟩,
    hfix (-n) (deg4Roots_ne_zero hb 0) (by push_cast; linear_combination h1q),
    hfix (-n) (deg4Roots_ne_zero hb 2) (by push_cast; linear_combination h3q),
    hfix n (deg4Roots_ne_zero hb 1) h2q, hfix n (deg4Roots_ne_zero hb 3) h4q⟩

/-- **Worked example `b = n^2 + 2` (`n ≥ 1`, lines 1359–1383)**: quantized quadratic equations,
pairwise sums/products, and all 4 explicit Vieta formulas in `LaurentSeries ℤ`. -/
theorem deg4_ex_sq_add_two_vieta {n : ℤ} (hn : 1 ≤ n) :
    let b := n ^ 2 + 2
    let flat : ℤ → LaurentSeries ℤ := fun k ↦ LaurentPolynomial.toLaurentSeries (qFlatLaurent k)
    let qInv : LaurentSeries ℤ := HahnSeries.single (-1 : ℤ) (1 : ℤ)
    let qInv2 : LaurentSeries ℤ := HahnSeries.single (-2 : ℤ) (1 : ℤ)
    let X₁ := deg4QRoots b 0; let X₂ := deg4QRoots b 1
    let X₃ := deg4QRoots b 2; let X₄ := deg4QRoots b 3
    (X₁ ^ 2 + (qInv - 1 - flat n) * X₁ - qInv = 0 ∧
      X₃ ^ 2 + (qInv - 1 - flat n) * X₃ - qInv = 0 ∧
      X₂ ^ 2 + (qInv - 1 - flat (-n)) * X₂ - qInv = 0 ∧
      X₄ ^ 2 + (qInv - 1 - flat (-n)) * X₄ - qInv = 0) ∧
    (X₁ + X₃ = flat n + 1 - qInv ∧ X₁ * X₃ = -qInv ∧
      X₂ + X₄ = flat (-n) + 1 - qInv ∧ X₂ * X₄ = -qInv) ∧
    (deg4QSigma4 b = qInv2 ∧
      deg4QSigma3 b = 2 * (qInv2 - qInv) - qInv * (flat n + flat (-n)) ∧
      deg4QSigma2 b =
        flat n * flat (-n) - (qInv - 1) * (flat n + flat (-n)) + 1 - 4 * qInv + qInv2 ∧
      deg4QSigma1 b = 2 * (1 - qInv) + flat n + flat (-n)) := by
  intro b flat qInv qInv2 X₁ X₂ X₃ X₄
  obtain ⟨hb, _, hfix1, hfix3, hfix2, hfix4⟩ := deg4_ex_sq_add_two_roots hn
  have hq_fix (k : ℤ) (i : Fin 4) (hfix : ModularGroup.pgl2zToPGL2 ℝ
        (ModularGroup.pglN * (ModularGroup.pglT ^ k * ModularGroup.pglS)) •
        (deg4Roots b i : OnePoint ℝ) = (deg4Roots b i : OnePoint ℝ)) :
      deg4QRoots b i ^ 2 + (qInv - 1 - flat (-k)) * deg4QRoots b i - qInv = 0 := by
    have hmul := qReal_pgl_matrix_eq
      (G := Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit ^ (-k)) *
        (matNq * (matRq ^ k * matSq)))
      (by simp only [map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_zpow, one_mul, map_zpow,
        pgl2qHom_pglN, pgl2qHom_pglT, pgl2qHom_pglS, pglNq_def, pglRq_def, pglSq_def])
      (matNq_mul_matRq_zpow_mul_matSq_scaled k) (deg4Roots_irrational hb i) hfix
    rw [← zpow_neg_one qUnit, ← laurentToLambda_qFlatLaurent, ← laurentToLambda_T] at hmul
    simp only [map_one, map_sub, lambdaToLaurentZ_laurentToLambda,
      LaurentPolynomial.toLaurentSeries_T] at hmul
    rw [deg4QRoots_def]; linear_combination hmul
  have hq1 : X₁ ^ 2 + (qInv - 1 - flat n) * X₁ - qInv = 0 := by
    simpa [neg_neg] using hq_fix (-n) 0 hfix1
  have hq3 : X₃ ^ 2 + (qInv - 1 - flat n) * X₃ - qInv = 0 := by
    simpa [neg_neg] using hq_fix (-n) 2 hfix3
  have hq2 := hq_fix n 1 hfix2; have hq4 := hq_fix n 3 hfix4
  obtain ⟨hs13, hm13⟩ := quad_vieta_distinct (c := qInv - 1 - flat n) (d := -qInv)
    ((deg4QRoots_injective hb).ne (by decide : (0 : Fin 4) ≠ 2))
    (by linear_combination hq1) (by linear_combination hq3)
  obtain ⟨hs24, hm24⟩ := quad_vieta_distinct (c := qInv - 1 - flat (-n)) (d := -qInv)
    ((deg4QRoots_injective hb).ne (by decide : (1 : Fin 4) ≠ 3))
    (by linear_combination hq2) (by linear_combination hq4)
  have hs13' : X₁ + X₃ = flat n + 1 - qInv := by linear_combination hs13
  have hs24' : X₂ + X₄ = flat (-n) + 1 - qInv := by linear_combination hs24
  have hqi2 : qInv * qInv = qInv2 := by rw [HahnSeries.single_mul_single, mul_one]; rfl
  refine ⟨⟨hq1, hq3, hq2, hq4⟩, ⟨hs13', hm13, hs24', hm24⟩, ?_, ?_, ?_, ?_⟩
  · rw [deg4QSigma4_def]; linear_combination (X₂ * X₄) * hm13 + (-qInv) * hm24 + hqi2
  · rw [deg4QSigma3_def]; linear_combination
      (X₂ + X₄) * hm13 - qInv * hs24' + (X₁ + X₃) * hm24 - qInv * hs13' + 2 * hqi2
  · rw [deg4QSigma2_def]
    linear_combination hm13 + hm24 + hs13' * (flat (-n) + 1 - qInv) + (X₁ + X₃) * hs24' + hqi2
  · rw [deg4QSigma1_def]; linear_combination hs13' + hs24'

end Papers.arxiv_2503_02122
