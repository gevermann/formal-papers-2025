module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Díaz Fuentes, J. Estrada Sarlabous, V.
   Hernández Mederos, "ConicCurv: A curvature estimation algorithm for planar polygons",
   arXiv:2503.20938v1, https://arxiv.org/abs/2503.20938. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20938.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rational Bézier Conics, Curvature Formula, and the ConicCurv Algorithm

Formalization of Section 3 (`sec:curvcomp`) of R. Díaz Fuentes, J. Estrada Sarlabous, and
V. Hernández Mederos, *ConicCurv: A curvature estimation algorithm for planar polygons*
(`arXiv:2503.20938v1`), under standard Lean axioms.

## Main declarations

* **Barycentric coordinates**: `baryU`, `baryV`, `baryW`, `bary_sum_eq_one`, `bary_reconstruct`,
  `bary_unique`, and $SA(2)$ invariance.
* **Rational quadratic Bézier conics**: `rationalBezierConic`, `bezierWeightSq`,
  `bezierImplicitLHS`, `bezierImplicitRHS`, `rationalBezierConic_baryEq`, `lemma3_1_implicit_conic`,
  `isOnConic_iff_bezierImplicitEq`, `hasDerivAt_rationalBezierConic_zero`,
  `planarSignedCurvature_rationalBezierConic_zero`, `lemma3_1_curvature_formula`,
  `conicCurvPointFormula`, and `conicCurvPointFormula_planarRot`.
* **ConicCurv algorithm (`alg:AlgCurvature`)**: `projLineMeet`, `conicCurvLeftGivenTangents`,
  `conicCurvRightGivenTangents`, `conicCurvGivenTangents`, `conicCurv`, `conicCurv_planarRot`,
  `inGeneralPosition_of_isOnConic`, and `conicCurv_eq_planarSignedCurvature_of_isOnConic`.
* **Section 3 (line 458) erratum & witnesses**: `conicCurvRightLiteral`, `conicCurvLiteral`,
  `conicCurvRightLiteral_eq_neg`, `conicCurv_unitCircle_witness`, and
  `conicCurvLiteral_unitCircle_counterexample`.

## Source correspondence & errata

* Section 3 (`sec:curvcomp`, lines 359–534): Eq. (3.1)–(3.6), `lem:invariant`, `alg:AlgCurvature`.
* Erratum (Algorithm 3, line 458): the printed right-conic numerator uses `A[P_{j-1} P_j Q_j]`
  instead of `A[P_{j-1} Q_j P_j]`, negating `\kappa_r(P_j)` (`conicCurvRightLiteral_eq_neg`); on
  the unit circle `conicCurvLiteral` gives `0` (`conicCurvLiteral_unitCircle_counterexample`), while
  repaired `conicCurv` gives `1` (`conicCurv_unitCircle_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2503_20938

open Matrix Filter Topology
open scoped Matrix Real InnerProductSpace EuclideanSpace

/-! ### Section 1: Barycentric Coordinates on $\triangle P_i Q P_k$ -/

section BarycentricCoordinates

/-- First barycentric coordinate `A[x P_k Q] / A[P_i P_k Q]`. -/
noncomputable def baryU (P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  signedAreaCW x P_k Q / signedAreaCW P_i P_k Q
/-- Definitional unfolding of `baryU`. -/
theorem baryU_def (P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    baryU P_i P_k Q x = signedAreaCW x P_k Q / signedAreaCW P_i P_k Q := rfl

/-- Second barycentric coordinate `A[x P_i P_k] / A[P_i P_k Q]`. -/
noncomputable def baryV (P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  signedAreaCW x P_i P_k / signedAreaCW P_i P_k Q
/-- Definitional unfolding of `baryV`. -/
theorem baryV_def (P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    baryV P_i P_k Q x = signedAreaCW x P_i P_k / signedAreaCW P_i P_k Q := rfl

/-- Third barycentric coordinate `A[x Q P_i] / A[P_i P_k Q]`. -/
noncomputable def baryW (P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  signedAreaCW x Q P_i / signedAreaCW P_i P_k Q
/-- Definitional unfolding of `baryW`. -/
theorem baryW_def (P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    baryW P_i P_k Q x = signedAreaCW x Q P_i / signedAreaCW P_i P_k Q := rfl

@[simp, grind =] theorem baryU_self_right (P_i P_k Q : EuclideanSpace ℝ (Fin 2)) :
    baryU P_i P_k Q P_k = 0 := by simp [baryU_def]
@[simp, grind =] theorem baryU_self_mid (P_i P_k Q : EuclideanSpace ℝ (Fin 2)) :
    baryU P_i P_k Q Q = 0 := by simp [baryU_def]
@[simp, grind =] theorem baryV_self_left (P_i P_k Q : EuclideanSpace ℝ (Fin 2)) :
    baryV P_i P_k Q P_i = 0 := by simp [baryV_def]
@[simp, grind =] theorem baryV_self_right (P_i P_k Q : EuclideanSpace ℝ (Fin 2)) :
    baryV P_i P_k Q P_k = 0 := by simp [baryV_def]
@[simp, grind =] theorem baryW_self_left (P_i P_k Q : EuclideanSpace ℝ (Fin 2)) :
    baryW P_i P_k Q P_i = 0 := by simp [baryW_def]
@[simp, grind =] theorem baryW_self_mid (P_i P_k Q : EuclideanSpace ℝ (Fin 2)) :
    baryW P_i P_k Q Q = 0 := by simp [baryW_def]

theorem baryU_self_left {P_i P_k Q : EuclideanSpace ℝ (Fin 2)} (h : signedAreaCW P_i P_k Q ≠ 0) :
    baryU P_i P_k Q P_i = 1 := by rw [baryU_def, div_self h]
theorem baryV_self_mid {P_i P_k Q : EuclideanSpace ℝ (Fin 2)} (h : signedAreaCW P_i P_k Q ≠ 0) :
    baryV P_i P_k Q Q = 1 := by
  rw [baryV_def, signedAreaCW_cycle P_k Q P_i, signedAreaCW_cycle, div_self h]
theorem baryW_self_right {P_i P_k Q : EuclideanSpace ℝ (Fin 2)} (h : signedAreaCW P_i P_k Q ≠ 0) :
    baryW P_i P_k Q P_k = 1 := by rw [baryW_def, signedAreaCW_cycle P_i P_k Q, div_self h]

/-- Partition of unity for barycentric coordinates relative to a nondegenerate triangle. -/
theorem bary_sum_eq_one {P_i P_k Q : EuclideanSpace ℝ (Fin 2)} (h : signedAreaCW P_i P_k Q ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryU P_i P_k Q x + baryV P_i P_k Q x + baryW P_i P_k Q x = 1 := by
  have hnum : signedAreaCW x P_k Q + signedAreaCW x P_i P_k + signedAreaCW x Q P_i =
      signedAreaCW P_i P_k Q := by simp only [signedAreaCW_def]; ring
  rw [baryU_def, baryV_def, baryW_def, ← add_div, ← add_div, hnum, div_self h]

/-- Affine reconstruction `baryU • P_i + baryV • Q + baryW • P_k = x`. -/
theorem bary_reconstruct {P_i P_k Q : EuclideanSpace ℝ (Fin 2)} (h : signedAreaCW P_i P_k Q ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryU P_i P_k Q x • P_i + baryV P_i P_k Q x • Q + baryW P_i P_k Q x • P_k = x := by
  ext j; simp only [baryU_def, baryV_def, baryW_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [h]
  fin_cases j <;> simp only [signedAreaCW_def, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> ring

private lemma signedAreaCW_affineCombo {P_i P_k Q A B x : EuclideanSpace ℝ (Fin 2)}
    {u v w : ℝ} (hsum : u + v + w = 1) (hx : u • P_i + v • Q + w • P_k = x) :
    signedAreaCW x A B =
      u * signedAreaCW P_i A B + v * signedAreaCW Q A B + w * signedAreaCW P_k A B := by
  rw [← hx, show w = 1 - u - v by linarith]
  simp only [signedAreaCW_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Uniqueness of barycentric coordinates relative to a nondegenerate triangle. -/
theorem bary_unique {P_i P_k Q x : EuclideanSpace ℝ (Fin 2)} (h : signedAreaCW P_i P_k Q ≠ 0)
    {u v w : ℝ} (hsum : u + v + w = 1) (hx : u • P_i + v • Q + w • P_k = x) :
    u = baryU P_i P_k Q x ∧ v = baryV P_i P_k Q x ∧ w = baryW P_i P_k Q x := by
  refine ⟨?_, ?_, ?_⟩
  · have ha := signedAreaCW_affineCombo (A := P_k) (B := Q) hsum hx
    simp only [signedAreaCW_self_outer, signedAreaCW_self_left, mul_zero, add_zero] at ha
    rw [baryU_def, ha, mul_div_cancel_right₀ _ h]
  · have hb := signedAreaCW_affineCombo (A := P_i) (B := P_k) hsum hx
    simp only [signedAreaCW_self_left, signedAreaCW_self_outer, mul_zero, zero_add, add_zero] at hb
    rw [baryV_def, hb, signedAreaCW_cycle P_k Q P_i, signedAreaCW_cycle, mul_div_cancel_right₀ _ h]
  · have hc := signedAreaCW_affineCombo (A := Q) (B := P_i) hsum hx
    simp only [signedAreaCW_self_outer, signedAreaCW_self_left, mul_zero, zero_add] at hc
    rw [baryW_def, hc, signedAreaCW_cycle P_i P_k Q, mul_div_cancel_right₀ _ h]

/-- Projective lift of `bary_reconstruct` into `Fin 3 → ℝ`. -/
theorem bary_reconstruct_affineToProj {P_i P_k Q : EuclideanSpace ℝ (Fin 2)}
    (h : signedAreaCW P_i P_k Q ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    baryU P_i P_k Q x • EuclideanGeometry.affineToProj P_i +
      baryV P_i P_k Q x • EuclideanGeometry.affineToProj Q +
      baryW P_i P_k Q x • EuclideanGeometry.affineToProj P_k =
      EuclideanGeometry.affineToProj x := by
  have hrec := bary_reconstruct h x; have hsum := bary_sum_eq_one h x
  ext j; fin_cases j
  · simpa [EuclideanGeometry.affineToProj_def] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hrec
  · simpa [EuclideanGeometry.affineToProj_def] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hrec
  · simpa [EuclideanGeometry.affineToProj_def] using hsum

/-- $SA(2)$ invariance of `baryU`. -/
theorem baryU_affine_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1)
    (v P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    baryU (WithLp.toLp 2 (M.mulVec P_i.ofLp) + v) (WithLp.toLp 2 (M.mulVec P_k.ofLp) + v)
        (WithLp.toLp 2 (M.mulVec Q.ofLp) + v) (WithLp.toLp 2 (M.mulVec x.ofLp) + v) =
      baryU P_i P_k Q x := by simp only [baryU_def, signedAreaCW_linearMap_of_det_eq_one hM]

/-- $SA(2)$ invariance of `baryV`. -/
theorem baryV_affine_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1)
    (v P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    baryV (WithLp.toLp 2 (M.mulVec P_i.ofLp) + v) (WithLp.toLp 2 (M.mulVec P_k.ofLp) + v)
        (WithLp.toLp 2 (M.mulVec Q.ofLp) + v) (WithLp.toLp 2 (M.mulVec x.ofLp) + v) =
      baryV P_i P_k Q x := by simp only [baryV_def, signedAreaCW_linearMap_of_det_eq_one hM]

/-- $SA(2)$ invariance of `baryW`. -/
theorem baryW_affine_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1)
    (v P_i P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    baryW (WithLp.toLp 2 (M.mulVec P_i.ofLp) + v) (WithLp.toLp 2 (M.mulVec P_k.ofLp) + v)
        (WithLp.toLp 2 (M.mulVec Q.ofLp) + v) (WithLp.toLp 2 (M.mulVec x.ofLp) + v) =
      baryW P_i P_k Q x := by simp only [baryW_def, signedAreaCW_linearMap_of_det_eq_one hM]

end BarycentricCoordinates

/-! ### Section 2: Rational Quadratic Bernstein–Bézier Conics and Lemma 3.1 -/

section RationalBezierConic

/-- Squared Bézier weight $\Omega^2 = A[P_j P_i P_k]^2 / (4 A[P_j P_k Q] A[P_j Q P_i])$. -/
noncomputable def bezierWeightSq (P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (signedAreaCW P_j P_i P_k) ^ 2 / (4 * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i)
/-- Definitional unfolding of `bezierWeightSq`. -/
theorem bezierWeightSq_def (P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) :
    bezierWeightSq P_i P_j P_k Q =
      (signedAreaCW P_j P_i P_k) ^ 2 / (4 * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i) :=
  rfl

/-- Barycentric expression `v_j^2 / (4 u_j w_j)` for `bezierWeightSq`. -/
theorem bezierWeightSq_eq_bary {P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)}
    (h : signedAreaCW P_i P_k Q ≠ 0) :
    bezierWeightSq P_i P_j P_k Q =
      baryV P_i P_k Q P_j ^ 2 / (4 * baryU P_i P_k Q P_j * baryW P_i P_k Q P_j) := by
  rw [bezierWeightSq_def, baryU_def, baryV_def, baryW_def]; field_simp [h]

/-- Left-hand side of the $SA(2)$-invariant implicit conic equation. -/
noncomputable def bezierImplicitLHS (P_i P_j P_k Q x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  signedAreaCW x P_i P_k ^ 2 * signedAreaCW P_j Q P_i * signedAreaCW P_j P_k Q
/-- Definitional unfolding of `bezierImplicitLHS`. -/
theorem bezierImplicitLHS_def (P_i P_j P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    bezierImplicitLHS P_i P_j P_k Q x =
      signedAreaCW x P_i P_k ^ 2 * signedAreaCW P_j Q P_i * signedAreaCW P_j P_k Q := rfl

/-- Right-hand side of the $SA(2)$-invariant implicit conic equation. -/
noncomputable def bezierImplicitRHS (P_i P_j P_k Q x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  signedAreaCW P_j P_i P_k ^ 2 * signedAreaCW x P_k Q * signedAreaCW x Q P_i
/-- Definitional unfolding of `bezierImplicitRHS`. -/
theorem bezierImplicitRHS_def (P_i P_j P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    bezierImplicitRHS P_i P_j P_k Q x =
      signedAreaCW P_j P_i P_k ^ 2 * signedAreaCW x P_k Q * signedAreaCW x Q P_i := rfl

/-- Rational quadratic Bernstein–Bézier conic with control points `(P_i, Q, P_k)` and weight
`Ω`. -/
noncomputable def rationalBezierConic (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ((1 - t) ^ 2 + 2 * Ω * (1 - t) * t + t ^ 2)⁻¹ •
    ((1 - t) ^ 2 • P_i + (2 * Ω * (1 - t) * t) • Q + t ^ 2 • P_k)
/-- Definitional unfolding of `rationalBezierConic`. -/
theorem rationalBezierConic_def (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω t : ℝ) :
    rationalBezierConic P_i Q P_k Ω t =
      ((1 - t) ^ 2 + 2 * Ω * (1 - t) * t + t ^ 2)⁻¹ •
        ((1 - t) ^ 2 • P_i + (2 * Ω * (1 - t) * t) • Q + t ^ 2 • P_k) := rfl

@[simp, grind =] theorem rationalBezierConic_zero (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω : ℝ) :
    rationalBezierConic P_i Q P_k Ω 0 = P_i := by simp [rationalBezierConic_def]
@[simp, grind =] theorem rationalBezierConic_one (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω : ℝ) :
    rationalBezierConic P_i Q P_k Ω 1 = P_k := by simp [rationalBezierConic_def]

/-- For `Ω ≥ 0` and `t ∈ [0, 1]`, the rational Bernstein–Bézier denominator is positive. -/
theorem rationalBezierConic_denom_pos {Ω t : ℝ} (hΩ : 0 ≤ Ω) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) ^ 2 + 2 * Ω * (1 - t) * t + t ^ 2 := by
  have h1 : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
  have h2 : 0 ≤ 2 * Ω * (1 - t) * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΩ) (sub_nonneg.mpr ht1)) ht0
  linarith

/-- Barycentric implicit equation `v^2 = 4 Ω^2 u w` satisfied along `rationalBezierConic`. -/
theorem rationalBezierConic_baryEq {P_i Q P_k : EuclideanSpace ℝ (Fin 2)} {Ω t : ℝ}
    (hArea : signedAreaCW P_i P_k Q ≠ 0)
    (hDen : (1 - t) ^ 2 + 2 * Ω * (1 - t) * t + t ^ 2 ≠ 0) :
    baryV P_i P_k Q (rationalBezierConic P_i Q P_k Ω t) ^ 2 =
      4 * Ω ^ 2 * baryU P_i P_k Q (rationalBezierConic P_i Q P_k Ω t) *
        baryW P_i P_k Q (rationalBezierConic P_i Q P_k Ω t) := by
  set D := (1 - t) ^ 2 + 2 * Ω * (1 - t) * t + t ^ 2
  set u := (1 - t) ^ 2 / D; set v := (2 * Ω * (1 - t) * t) / D; set w := t ^ 2 / D
  have hsum : u + v + w = 1 := by
    simp only [u, v, w]; rw [← add_div, ← add_div, div_eq_one_iff_eq hDen]
  have hx : u • P_i + v • Q + w • P_k = rationalBezierConic P_i Q P_k Ω t := by
    rw [rationalBezierConic_def]; simp only [u, v, w, D, div_eq_inv_mul, ← smul_smul, ← smul_add]
  obtain ⟨hu, hv, hw⟩ := bary_unique hArea hsum hx
  rw [← hu, ← hv, ← hw]; simp only [u, v, w]; field_simp [hDen]; ring

/-- The implicit equation `bezierImplicitLHS = bezierImplicitRHS` interpolates `P_i, P_j, P_k`.
-/
theorem bezierImplicit_interpolates (P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) :
    bezierImplicitLHS P_i P_j P_k Q P_i = bezierImplicitRHS P_i P_j P_k Q P_i ∧
      bezierImplicitLHS P_i P_j P_k Q P_j = bezierImplicitRHS P_i P_j P_k Q P_j ∧
      bezierImplicitLHS P_i P_j P_k Q P_k = bezierImplicitRHS P_i P_j P_k Q P_k := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [bezierImplicitLHS_def, bezierImplicitRHS_def,
    signedAreaCW_self_left, signedAreaCW_self_outer, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, mul_zero]; ring

/-- $SA(2)$ invariance of `bezierImplicitLHS = bezierImplicitRHS`. -/
theorem bezierImplicit_affine_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1)
    (v P_i P_j P_k Q x : EuclideanSpace ℝ (Fin 2)) :
    (bezierImplicitLHS (WithLp.toLp 2 (M.mulVec P_i.ofLp) + v)
        (WithLp.toLp 2 (M.mulVec P_j.ofLp) + v) (WithLp.toLp 2 (M.mulVec P_k.ofLp) + v)
        (WithLp.toLp 2 (M.mulVec Q.ofLp) + v) (WithLp.toLp 2 (M.mulVec x.ofLp) + v) =
      bezierImplicitRHS (WithLp.toLp 2 (M.mulVec P_i.ofLp) + v)
        (WithLp.toLp 2 (M.mulVec P_j.ofLp) + v) (WithLp.toLp 2 (M.mulVec P_k.ofLp) + v)
        (WithLp.toLp 2 (M.mulVec Q.ofLp) + v) (WithLp.toLp 2 (M.mulVec x.ofLp) + v)) ↔
      (bezierImplicitLHS P_i P_j P_k Q x = bezierImplicitRHS P_i P_j P_k Q x) := by
  simp only [bezierImplicitLHS_def, bezierImplicitRHS_def, signedAreaCW_linearMap_of_det_eq_one hM]

/-- **Implicit $SA(2)$-invariant conic equation**: `rationalBezierConic` satisfies
`bezierImplicitLHS = bezierImplicitRHS`, interpolates `P_i, P_j, P_k`, and is $SA(2)$-invariant.
-/
theorem lemma3_1_implicit_conic {P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)} {Ω t : ℝ}
    (hW : Ω ^ 2 = bezierWeightSq P_i P_j P_k Q) (hArea : signedAreaCW P_i P_k Q ≠ 0)
    (hji : signedAreaCW P_j Q P_i ≠ 0) (hjk : signedAreaCW P_j P_k Q ≠ 0)
    (hDen : (1 - t) ^ 2 + 2 * Ω * (1 - t) * t + t ^ 2 ≠ 0) :
    bezierImplicitLHS P_i P_j P_k Q (rationalBezierConic P_i Q P_k Ω t) =
        bezierImplicitRHS P_i P_j P_k Q (rationalBezierConic P_i Q P_k Ω t) ∧
      (bezierImplicitLHS P_i P_j P_k Q P_i = bezierImplicitRHS P_i P_j P_k Q P_i ∧
        bezierImplicitLHS P_i P_j P_k Q P_j = bezierImplicitRHS P_i P_j P_k Q P_j ∧
        bezierImplicitLHS P_i P_j P_k Q P_k = bezierImplicitRHS P_i P_j P_k Q P_k) ∧
      (∀ (M : Matrix (Fin 2) (Fin 2) ℝ), M.det = 1 → ∀ (v x : EuclideanSpace ℝ (Fin 2)),
        (bezierImplicitLHS (WithLp.toLp 2 (M.mulVec P_i.ofLp) + v)
            (WithLp.toLp 2 (M.mulVec P_j.ofLp) + v) (WithLp.toLp 2 (M.mulVec P_k.ofLp) + v)
            (WithLp.toLp 2 (M.mulVec Q.ofLp) + v) (WithLp.toLp 2 (M.mulVec x.ofLp) + v) =
          bezierImplicitRHS (WithLp.toLp 2 (M.mulVec P_i.ofLp) + v)
            (WithLp.toLp 2 (M.mulVec P_j.ofLp) + v) (WithLp.toLp 2 (M.mulVec P_k.ofLp) + v)
            (WithLp.toLp 2 (M.mulVec Q.ofLp) + v) (WithLp.toLp 2 (M.mulVec x.ofLp) + v)) ↔
          bezierImplicitLHS P_i P_j P_k Q x = bezierImplicitRHS P_i P_j P_k Q x) := by
  refine ⟨?_, bezierImplicit_interpolates P_i P_j P_k Q, fun M hM v x ↦
    bezierImplicit_affine_of_det_eq_one hM v P_i P_j P_k Q x⟩
  have hBary := rationalBezierConic_baryEq (P_i := P_i) (Q := Q) (P_k := P_k) hArea hDen
  rw [hW, bezierWeightSq_def] at hBary; simp only [baryU_def, baryV_def, baryW_def] at hBary
  rw [bezierImplicitLHS_def, bezierImplicitRHS_def]; field_simp [hArea, hjk, hji] at hBary
  linear_combination hBary

private lemma conic_bary_quadratic_coeff {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)}
    (hPi : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_i))
    (hPj : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_j))
    (hPk : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_k))
    (hTanI : dotProduct (M.mulVec (EuclideanGeometry.affineToProj P_i))
      (EuclideanGeometry.affineToProj Q) = 0)
    (hTanK : dotProduct (M.mulVec (EuclideanGeometry.affineToProj P_k))
      (EuclideanGeometry.affineToProj Q) = 0)
    (hArea : signedAreaCW P_i P_k Q ≠ 0) (hji : signedAreaCW P_j Q P_i ≠ 0)
    (hjk : signedAreaCW P_j P_k Q ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
      dotProduct (EuclideanGeometry.affineToProj x) (M.mulVec (EuclideanGeometry.affineToProj x)) =
      a * (baryV P_i P_k Q x ^ 2 -
        4 * bezierWeightSq P_i P_j P_k Q * baryU P_i P_k Q x * baryW P_i P_k Q x) := by
  let cols : Fin 3 → Fin 3 → ℝ :=
    ![EuclideanGeometry.affineToProj P_i, EuclideanGeometry.affineToProj Q,
      EuclideanGeometry.affineToProj P_k]
  let S : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of cols)ᵀ
  have hSdet : S.det ≠ 0 := by
    have hs := signedAreaCW_eq_neg_half_det_affineToProj P_i Q P_k
    rw [signedAreaCW_swap_right] at hs
    intro h0; rw [Matrix.det_transpose] at h0
    change Matrix.det ![EuclideanGeometry.affineToProj P_i,
      EuclideanGeometry.affineToProj Q, EuclideanGeometry.affineToProj P_k] = 0 at h0
    rw [h0] at hs; exact hArea (by linarith)
  let M' : Matrix (Fin 3) (Fin 3) ℝ := Sᵀ * M * S
  have hentry : ∀ i j : Fin 3, M' i j = dotProduct (cols i) (M.mulVec (cols j)) := fun i j ↦ by
    change ((Matrix.of cols * M) * (Matrix.of cols)ᵀ) i j = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]; ring
  have hM'sym : ∀ a b : Fin 3, M' a b = M' b a := fun a b ↦ congrFun (congrFun (by
    simp only [M', Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hMsym.eq,
      Matrix.mul_assoc] : M'.IsSymm) b) a
  have h00 : M' 0 0 = 0 := by rw [hentry]; exact EuclideanGeometry.isOnConic_iff.mp hPi
  have h22 : M' 2 2 = 0 := by rw [hentry]; exact EuclideanGeometry.isOnConic_iff.mp hPk
  have h10 : M' 1 0 = 0 := by rw [hentry, dotProduct_comm]; exact hTanI
  have h12 : M' 1 2 = 0 := by rw [hentry, dotProduct_comm]; exact hTanK
  have hM'det : M'.det ≠ 0 := by
    simp only [M', Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hSdet hMdet) hSdet
  have hM'11 : M' 1 1 ≠ 0 := fun h0 ↦ hM'det <| by
    rw [Matrix.det_fin_three, h00, h22, h10, hM'sym 0 1, h10, h12, hM'sym 2 1, h12, hM'sym 2 0, h0]
    ring
  have hevalX : ∀ x : EuclideanSpace ℝ (Fin 2), dotProduct (EuclideanGeometry.affineToProj x)
      (M.mulVec (EuclideanGeometry.affineToProj x)) = M' 1 1 * baryV P_i P_k Q x ^ 2 +
      2 * M' 0 2 * baryU P_i P_k Q x * baryW P_i P_k Q x := fun x ↦ by
    let bx : Fin 3 → ℝ := ![baryU P_i P_k Q x, baryV P_i P_k Q x, baryW P_i P_k Q x]
    have hs : S.mulVec bx = EuclideanGeometry.affineToProj x := by
      rw [← bary_reconstruct_affineToProj hArea x]
      ext i; fin_cases i <;>
        simp [S, cols, bx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    rw [← hs, show dotProduct (S.mulVec bx) (M.mulVec (S.mulVec bx)) =
        dotProduct bx (M'.mulVec bx) by
      simp only [M', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]]
    simp only [bx, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [h00, h22, h10, hM'sym 0 1, h10, h12, hM'sym 2 1, h12, hM'sym 2 0]; ring
  have hPj_eq := hevalX P_j; rw [EuclideanGeometry.isOnConic_iff.mp hPj] at hPj_eq
  have h02 : 2 * M' 0 2 = -(M' 1 1 * (4 * bezierWeightSq P_i P_j P_k Q)) := by
    rw [bezierWeightSq_eq_bary hArea]
    field_simp [show baryU P_i P_k Q P_j ≠ 0 from by rw [baryU_def]; exact div_ne_zero hjk hArea,
      show baryW P_i P_k Q P_j ≠ 0 from by rw [baryW_def]; exact div_ne_zero hji hArea]
    linear_combination -hPj_eq
  refine ⟨M' 1 1, hM'11, fun x ↦ ?_⟩; rw [hevalX x, h02]; ring

/-- Equivalence between conic incidence and `v^2 = 4 W u w`. -/
theorem isOnConic_iff_baryEq {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)}
    (hPi : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_i))
    (hPj : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_j))
    (hPk : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_k))
    (hTanI : dotProduct (M.mulVec (EuclideanGeometry.affineToProj P_i))
      (EuclideanGeometry.affineToProj Q) = 0)
    (hTanK : dotProduct (M.mulVec (EuclideanGeometry.affineToProj P_k))
      (EuclideanGeometry.affineToProj Q) = 0)
    (hArea : signedAreaCW P_i P_k Q ≠ 0) (hji : signedAreaCW P_j Q P_i ≠ 0)
    (hjk : signedAreaCW P_j P_k Q ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj x) ↔
      baryV P_i P_k Q x ^ 2 =
        4 * bezierWeightSq P_i P_j P_k Q * baryU P_i P_k Q x * baryW P_i P_k Q x := by
  obtain ⟨a, ha, hquad⟩ :=
    conic_bary_quadratic_coeff hMsym hMdet hPi hPj hPk hTanI hTanK hArea hji hjk
  rw [EuclideanGeometry.isOnConic_iff, hquad x, mul_eq_zero, or_iff_right ha, sub_eq_zero]

/-- **Uniqueness of the interpolating conic**: a nonsingular symmetric conic through `P_i, P_j,
P_k` tangent to `P_i Q` and `P_k Q` coincides with `bezierImplicitLHS = bezierImplicitRHS`. -/
theorem isOnConic_iff_bezierImplicitEq {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)}
    (hPi : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_i))
    (hPj : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_j))
    (hPk : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_k))
    (hTanI : dotProduct (M.mulVec (EuclideanGeometry.affineToProj P_i))
      (EuclideanGeometry.affineToProj Q) = 0)
    (hTanK : dotProduct (M.mulVec (EuclideanGeometry.affineToProj P_k))
      (EuclideanGeometry.affineToProj Q) = 0)
    (hArea : signedAreaCW P_i P_k Q ≠ 0) (hji : signedAreaCW P_j Q P_i ≠ 0)
    (hjk : signedAreaCW P_j P_k Q ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj x) ↔
      bezierImplicitLHS P_i P_j P_k Q x = bezierImplicitRHS P_i P_j P_k Q x := by
  rw [isOnConic_iff_baryEq hMsym hMdet hPi hPj hPk hTanI hTanK hArea hji hjk x,
    baryU_def, baryV_def, baryW_def, bezierWeightSq_def, bezierImplicitLHS_def,
    bezierImplicitRHS_def]
  constructor
  · intro h; field_simp [hArea, hjk, hji] at h; linear_combination h
  · intro h; field_simp [hArea, hjk, hji]; linear_combination h

private noncomputable def rbDenom (Ω t : ℝ) : ℝ := (1 - t) ^ 2 + 2 * Ω * (1 - t) * t + t ^ 2
private noncomputable def rbDenom' (Ω t : ℝ) : ℝ := -2 * (1 - t) + 2 * Ω * (1 - 2 * t) + 2 * t
private noncomputable def rbNum (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := (1 - t) ^ 2 • P_i + (2 * Ω * (1 - t) * t) • Q + t ^ 2 • P_k
private noncomputable def rbNum' (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := (-2 * (1 - t)) • P_i + (2 * Ω * (1 - 2 * t)) • Q + (2 * t) • P_k

private lemma hasDerivAt_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s • b + s ^ 2 • c) (b + (2 * t) • c) t := by
  convert ((hasDerivAt_const t a).fun_add ((hasDerivAt_id' t).smul_const b)).fun_add
    (((hasDerivAt_id' t).fun_pow 2).smul_const c) using 1; module

private lemma hasDerivAt_rbDenom (Ω t : ℝ) : HasDerivAt (rbDenom Ω) (rbDenom' Ω t) t := by
  rw [show rbDenom Ω = fun s : ℝ ↦ (1 : ℝ) + s • (2 * Ω - 2) + s ^ 2 • (2 - 2 * Ω) from
    funext fun s ↦ by simp only [rbDenom, smul_eq_mul]; ring]
  convert hasDerivAt_quad (1 : ℝ) (2 * Ω - 2) (2 - 2 * Ω) t using 1
  simp only [rbDenom', smul_eq_mul]; ring

private lemma hasDerivAt_rbNum (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω t : ℝ) :
    HasDerivAt (rbNum P_i Q P_k Ω) (rbNum' P_i Q P_k Ω t) t := by
  rw [show rbNum P_i Q P_k Ω =
      fun s ↦ P_i + s • ((-2 : ℝ) • P_i + (2 * Ω) • Q) + s ^ 2 • (P_i + (-2 * Ω) • Q + P_k) from
    funext fun s ↦ by simp only [rbNum]; module]
  convert hasDerivAt_quad P_i ((-2 : ℝ) • P_i + (2 * Ω) • Q) (P_i + (-2 * Ω) • Q + P_k) t using 1
  simp only [rbNum']; module

private lemma hasDerivAt_rationalBezierConic_of_ne (P_i Q P_k : EuclideanSpace ℝ (Fin 2))
    {Ω t : ℝ} (ht : rbDenom Ω t ≠ 0) :
    HasDerivAt (rationalBezierConic P_i Q P_k Ω) ((rbDenom Ω t)⁻¹ • rbNum' P_i Q P_k Ω t +
      (-(rbDenom' Ω t / rbDenom Ω t ^ 2)) • rbNum P_i Q P_k Ω t) t := by
  change HasDerivAt (fun s ↦ (rbDenom Ω s)⁻¹ • rbNum P_i Q P_k Ω s) _ t
  convert ((hasDerivAt_rbDenom Ω t).fun_inv ht).fun_smul (hasDerivAt_rbNum P_i Q P_k Ω t) using 1
  rw [neg_div]

/-- First derivative of `rationalBezierConic` at `t = 0`:
`d/dt|_{t=0} c(t) = 2 * Ω • (Q - P_i)`. -/
theorem hasDerivAt_rationalBezierConic_zero (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω : ℝ) :
    HasDerivAt (rationalBezierConic P_i Q P_k Ω) ((2 * Ω) • (Q - P_i)) 0 := by
  convert hasDerivAt_rationalBezierConic_of_ne P_i Q P_k (Ω := Ω) (t := 0)
    (by simp [rbDenom]) using 1
  simp only [rbDenom, rbDenom', rbNum, rbNum', sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, one_pow, zero_smul, one_smul, inv_one,
    div_one, mul_one]; module

private lemma deriv_deriv_rationalBezierConic_zero (P_i Q P_k : EuclideanSpace ℝ (Fin 2)) (Ω : ℝ) :
    deriv (deriv (rationalBezierConic P_i Q P_k Ω)) 0 =
      (2 : ℝ) • (P_k - P_i) + (4 * Ω - 8 * Ω ^ 2) • (Q - P_i) := by
  have hev : deriv (rationalBezierConic P_i Q P_k Ω) =ᶠ[𝓝 0] fun t ↦
      (rbDenom Ω t)⁻¹ • rbNum' P_i Q P_k Ω t +
        (-(rbDenom' Ω t / rbDenom Ω t ^ 2)) • rbNum P_i Q P_k Ω t :=
    ((hasDerivAt_rbDenom Ω 0).continuousAt.eventually_ne (by simp [rbDenom])).mono fun t ht ↦
      (hasDerivAt_rationalBezierConic_of_ne P_i Q P_k ht).deriv
  have hd0 : rbDenom Ω 0 = 1 := by simp [rbDenom]
  have hd'0 : rbDenom' Ω 0 = 2 * Ω - 2 := by simp [rbDenom']; ring
  have hd_der : HasDerivAt (rbDenom Ω) (2 * Ω - 2) 0 := by
    convert hasDerivAt_rbDenom Ω 0 using 1; rw [hd'0]
  have hd' : HasDerivAt (rbDenom' Ω) (4 - 4 * Ω) 0 := by
    rw [show rbDenom' Ω = fun t : ℝ ↦ (-2 + 2 * Ω) + t • (4 - 4 * Ω) + t ^ 2 • (0 : ℝ) from
      funext fun t ↦ by simp only [rbDenom', smul_eq_mul]; ring]
    simpa using hasDerivAt_quad (-2 + 2 * Ω) (4 - 4 * Ω) (0 : ℝ) 0
  have hN' : HasDerivAt (rbNum' P_i Q P_k Ω) ((2 : ℝ) • P_i + (-4 * Ω) • Q + (2 : ℝ) • P_k) 0 := by
    rw [show rbNum' P_i Q P_k Ω =
        fun t : ℝ ↦ ((-2 : ℝ) • P_i + (2 * Ω) • Q) + t • ((2 : ℝ) • P_i + (-4 * Ω) • Q +
          (2 : ℝ) • P_k) + t ^ 2 • (0 : EuclideanSpace ℝ (Fin 2)) from
      funext fun t ↦ by simp only [rbNum']; module]
    simpa using hasDerivAt_quad ((-2 : ℝ) • P_i + (2 * Ω) • Q)
      ((2 : ℝ) • P_i + (-4 * Ω) • Q + (2 : ℝ) • P_k) (0 : EuclideanSpace ℝ (Fin 2)) 0
  have hq : HasDerivAt (fun t ↦ -(rbDenom' Ω t / rbDenom Ω t ^ 2))
      (-(4 - 4 * Ω - 2 * (2 * Ω - 2) ^ 2)) 0 := by
    convert (hd'.fun_div (hd_der.fun_pow 2) (by rw [hd0, one_pow]; exact one_ne_zero)).fun_neg
      using 1; rw [hd0, hd'0]; ring
  rw [(((hd_der.fun_inv (by rw [hd0]; exact one_ne_zero)).fun_smul hN').fun_add
    (hq.fun_smul (hasDerivAt_rbNum P_i Q P_k Ω 0))).congr_of_eventuallyEq hev |>.deriv, hd0, hd'0]
  simp only [rbNum, rbNum', sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, one_pow, zero_smul, one_smul, inv_one, div_one, mul_one]; module

/-- Signed curvature of `rationalBezierConic P_i Q P_k Ω` at `t = 0` when `0 < Ω` and `Q ≠ P_i`.
-/
theorem planarSignedCurvature_rationalBezierConic_zero
    {P_i Q P_k : EuclideanSpace ℝ (Fin 2)} {Ω : ℝ} (hΩ : 0 < Ω) (hQP : Q ≠ P_i) :
    EuclideanGeometry.planarSignedCurvature (rationalBezierConic P_i Q P_k Ω) 0 =
      signedAreaCW P_i P_k Q / (Ω ^ 2 * ‖Q - P_i‖ ^ 3) := by
  have hd1 := (hasDerivAt_rationalBezierConic_zero P_i Q P_k Ω).deriv
  have hd2 := deriv_deriv_rationalBezierConic_zero P_i Q P_k Ω
  have hcross : EuclideanGeometry.planarCross (deriv (rationalBezierConic P_i Q P_k Ω) 0)
      (deriv (deriv (rationalBezierConic P_i Q P_k Ω)) 0) = 8 * Ω * signedAreaCW P_i P_k Q := by
    rw [hd1, hd2, EuclideanGeometry.planarCross_add_right,
      EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
      EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_self, mul_zero, mul_zero, add_zero,
      EuclideanGeometry.planarCross_antisymm (Q - P_i), signedAreaCW_eq_neg_half_planarCross]; ring
  have hnorm : ‖deriv (rationalBezierConic P_i Q P_k Ω) 0‖ = 2 * Ω * ‖Q - P_i‖ := by
    rw [hd1, norm_smul, Real.norm_of_nonneg (by linarith)]
  rw [EuclideanGeometry.planarSignedCurvature_def, hcross, hnorm]
  field_simp [hΩ.ne', norm_ne_zero_iff.mpr (sub_ne_zero.mpr hQP)]; ring

/-- Substituting `Ω^2 = bezierWeightSq` into `planarSignedCurvature_rationalBezierConic_zero` yields
the $SE(2)$-invariant point-area curvature formula. -/
theorem lemma3_1_curvature_formula {P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)} {Ω : ℝ}
    (hΩ : 0 < Ω) (hW : Ω ^ 2 = bezierWeightSq P_i P_j P_k Q) (hQP : Q ≠ P_i)
    (hArea : signedAreaCW P_j P_i P_k ≠ 0) :
    EuclideanGeometry.planarSignedCurvature (rationalBezierConic P_i Q P_k Ω) 0 =
      4 * signedAreaCW P_i P_k Q * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i /
        (signedAreaCW P_j P_i P_k ^ 2 * ‖Q - P_i‖ ^ 3) := by
  have hWpos : 0 < bezierWeightSq P_i P_j P_k Q := by rw [← hW]; positivity
  have hdenom : 4 * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i ≠ 0 := fun h0 ↦
    lt_irrefl (0 : ℝ) (by rw [bezierWeightSq_def, h0, div_zero] at hWpos; exact hWpos)
  rw [planarSignedCurvature_rationalBezierConic_zero hΩ hQP, hW, bezierWeightSq_def]
  field_simp [hArea, (fun h0 ↦ hdenom (by rw [h0, mul_zero, zero_mul]) :
    signedAreaCW P_j P_k Q ≠ 0), (fun h0 ↦ hdenom (by rw [h0, mul_zero]) :
    signedAreaCW P_j Q P_i ≠ 0), norm_ne_zero_iff.mpr (sub_ne_zero.mpr hQP)]

/-- Point-area curvature formula at `P_i` for the interpolating conic through `P_i, P_j, P_k`. -/
noncomputable def conicCurvPointFormula (P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * signedAreaCW P_i P_k Q * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i /
    (signedAreaCW P_j P_i P_k ^ 2 * ‖Q - P_i‖ ^ 3)
/-- Definitional unfolding of `conicCurvPointFormula`. -/
theorem conicCurvPointFormula_def (P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) :
    conicCurvPointFormula P_i P_j P_k Q =
      4 * signedAreaCW P_i P_k Q * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i /
        (signedAreaCW P_j P_i P_k ^ 2 * ‖Q - P_i‖ ^ 3) := rfl

private lemma norm_sub_planarRot (φ : ℝ) (a b v : EuclideanSpace ℝ (Fin 2)) :
    ‖(EuclideanGeometry.planarRot φ a + v) - (EuclideanGeometry.planarRot φ b + v)‖ = ‖a - b‖ := by
  rw [add_sub_add_right_eq_sub, ← map_sub, (EuclideanGeometry.planarRot φ).norm_map]

/-- $SE(2)$ invariance of `conicCurvPointFormula`. -/
@[simp] theorem conicCurvPointFormula_planarRot (φ : ℝ)
    (v P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) :
    conicCurvPointFormula (EuclideanGeometry.planarRot φ P_i + v)
      (EuclideanGeometry.planarRot φ P_j + v) (EuclideanGeometry.planarRot φ P_k + v)
      (EuclideanGeometry.planarRot φ Q + v) = conicCurvPointFormula P_i P_j P_k Q := by
  simp only [conicCurvPointFormula_def, signedAreaCW_planarRot, norm_sub_planarRot]

end RationalBezierConic

/-! ### Section 3: Algorithm 3 (`ConicCurv`), $SE(2)$ Invariance, Precision, and L458 Erratum -/

section ConicCurvAlgorithm

/-- Affine intersection point `dehomog (r₁ ⨯₃ r₂)` of two homogeneous lines. -/
noncomputable def projLineMeet (r₁ r₂ : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  dehomog (r₁ ⨯₃ r₂)
/-- Definitional unfolding of `projLineMeet`. -/
theorem projLineMeet_def (r₁ r₂ : Fin 3 → ℝ) : projLineMeet r₁ r₂ = dehomog (r₁ ⨯₃ r₂) := rfl
@[simp, grind =] theorem projLineMeet_self (r : Fin 3 → ℝ) : projLineMeet r r = 0 := by
  ext i; fin_cases i <;> simp [projLineMeet_def]

private lemma dehomog_smul {c : ℝ} (hc : c ≠ 0) (v : Fin 3 → ℝ) :
    dehomog (c • v) = dehomog v := by
  ext i; fin_cases i <;> simp [dehomog_def, mul_div_mul_left _ _ hc]

/-- Symmetry of `projLineMeet`. -/
theorem projLineMeet_comm (r₁ r₂ : Fin 3 → ℝ) : projLineMeet r₁ r₂ = projLineMeet r₂ r₁ := by
  have h : r₁ ⨯₃ r₂ = (-1 : ℝ) • (r₂ ⨯₃ r₁) := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  rw [projLineMeet_def, projLineMeet_def, h, dehomog_smul (by norm_num)]

/-- Scaling invariance in the first line argument of `projLineMeet`. -/
theorem projLineMeet_smul_left {c : ℝ} (hc : c ≠ 0) (r₁ r₂ : Fin 3 → ℝ) :
    projLineMeet (c • r₁) r₂ = projLineMeet r₁ r₂ := by
  simp only [projLineMeet_def, map_smul, LinearMap.smul_apply, dehomog_smul hc]

/-- Scaling invariance in the second line argument of `projLineMeet`. -/
theorem projLineMeet_smul_right {c : ℝ} (hc : c ≠ 0) (r₁ r₂ : Fin 3 → ℝ) :
    projLineMeet r₁ (c • r₂) = projLineMeet r₁ r₂ := by
  rw [projLineMeet_comm, projLineMeet_smul_left hc, projLineMeet_comm]

/-- Incidence of `projLineMeet r₁ r₂` on `r₁` when the meet is a finite affine point. -/
theorem projLineMeet_dotProduct_left {r₁ r₂ : Fin 3 → ℝ} (h : (r₁ ⨯₃ r₂) 2 ≠ 0) :
    dotProduct r₁ (EuclideanGeometry.affineToProj (projLineMeet r₁ r₂)) = 0 := by
  rw [projLineMeet_def, affineToProj_dehomog h, dotProduct_smul, smul_eq_mul, dot_self_cross,
    mul_zero]

/-- Incidence of `projLineMeet r₁ r₂` on `r₂` when the meet is a finite affine point. -/
theorem projLineMeet_dotProduct_right {r₁ r₂ : Fin 3 → ℝ} (h : (r₁ ⨯₃ r₂) 2 ≠ 0) :
    dotProduct r₂ (EuclideanGeometry.affineToProj (projLineMeet r₁ r₂)) = 0 := by
  rw [projLineMeet_def, affineToProj_dehomog h, dotProduct_smul, smul_eq_mul, dot_cross_self,
    mul_zero]

/-- Equivariance of `projLineMeet` under the dual $SE(2)$ line action. -/
theorem projLineMeet_planarRot (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : Fin 3 → ℝ}
    (h : (r₁ ⨯₃ r₂) 2 ≠ 0) :
    let G := affineHomogMatrix (planarRotMatrix φ) v
    ((G⁻¹ᵀ.mulVec r₁) ⨯₃ (G⁻¹ᵀ.mulVec r₂)) 2 ≠ 0 ∧
      projLineMeet (G⁻¹ᵀ.mulVec r₁) (G⁻¹ᵀ.mulVec r₂) =
        EuclideanGeometry.planarRot φ (projLineMeet r₁ r₂) + v := by
  intro G
  have hGdet : G.det = 1 := by simp [G]
  have hGinvdet : G⁻¹ᵀ.det = 1 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hGdet, inv_one]
  have hGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr (by rw [hGdet]; exact one_ne_zero))
  have hadj1 : (G⁻¹ᵀ).adjugate = Gᵀ := calc
    (G⁻¹ᵀ).adjugate = (G⁻¹ᵀ).adjugate * (G⁻¹ᵀ * Gᵀ) := by
      rw [← Matrix.transpose_mul, hGinv, Matrix.transpose_one, Matrix.mul_one]
    _ = ((G⁻¹ᵀ).adjugate * G⁻¹ᵀ) * Gᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = Gᵀ := by rw [Matrix.adjugate_mul, hGinvdet, one_smul, Matrix.one_mul]
  have hcross : (G⁻¹ᵀ.mulVec r₁) ⨯₃ (G⁻¹ᵀ.mulVec r₂) = G.mulVec (r₁ ⨯₃ r₂) := by
    rw [EuclideanGeometry.crossProduct_mulVec, hadj1, Matrix.transpose_transpose]
  have h2 : (G.mulVec (r₁ ⨯₃ r₂)) 2 = (r₁ ⨯₃ r₂) 2 := by
    simp [G, affineHomogMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨by rwa [hcross, h2], ?_⟩
  rw [projLineMeet_def, projLineMeet_def, hcross]; ext i; fin_cases i
  · have hm : (G.mulVec (r₁ ⨯₃ r₂)) 0 =
        Real.cos φ * (r₁ ⨯₃ r₂) 0 - Real.sin φ * (r₁ ⨯₃ r₂) 1 + v 0 * (r₁ ⨯₃ r₂) 2 := by
      simp [G, affineHomogMatrix_def, planarRotMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; ring
    simp only [dehomog_def, PiLp.add_apply, EuclideanGeometry.planarRot_apply_zero,
      WithLp.ofLp_toLp, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h2, hm]; field_simp [h]
  · have hm : (G.mulVec (r₁ ⨯₃ r₂)) 1 =
        Real.sin φ * (r₁ ⨯₃ r₂) 0 + Real.cos φ * (r₁ ⨯₃ r₂) 1 + v 1 * (r₁ ⨯₃ r₂) 2 := by
      simp [G, affineHomogMatrix_def, planarRotMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    simp only [dehomog_def, PiLp.add_apply, EuclideanGeometry.planarRot_apply_one,
      WithLp.ofLp_toLp, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h2, hm]; field_simp [h]

/-- Left interpolating conic curvature at `P_0` given tangent lines `r_m1, r_0`. -/
noncomputable def conicCurvLeftGivenTangents (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_m1 r_0 : Fin 3 → ℝ) : ℝ :=
  conicCurvPointFormula P_0 P_m1 P_p1 (projLineMeet r_m1 r_0)
/-- Definitional unfolding of `conicCurvLeftGivenTangents`. -/
theorem conicCurvLeftGivenTangents_def (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_m1 r_0 : Fin 3 → ℝ) : conicCurvLeftGivenTangents P_m1 P_0 P_p1 r_m1 r_0 =
      let Q_m1 := projLineMeet r_m1 r_0
      4 * signedAreaCW P_0 P_p1 Q_m1 * signedAreaCW P_m1 P_p1 Q_m1 * signedAreaCW P_m1 Q_m1 P_0 /
        (signedAreaCW P_m1 P_0 P_p1 ^ 2 * ‖Q_m1 - P_0‖ ^ 3) := rfl

/-- Repaired right interpolating conic curvature at `P_0` with `A[P_{j-1} Q_j P_j]`. -/
noncomputable def conicCurvRightGivenTangents (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_0 r_p1 : Fin 3 → ℝ) : ℝ :=
  conicCurvPointFormula P_0 P_m1 P_p1 (projLineMeet r_0 r_p1)
/-- Definitional unfolding of `conicCurvRightGivenTangents`. -/
theorem conicCurvRightGivenTangents_def (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_0 r_p1 : Fin 3 → ℝ) : conicCurvRightGivenTangents P_m1 P_0 P_p1 r_0 r_p1 =
      let Q_0 := projLineMeet r_0 r_p1
      4 * signedAreaCW P_0 P_p1 Q_0 * signedAreaCW P_m1 P_p1 Q_0 * signedAreaCW P_m1 Q_0 P_0 /
        (signedAreaCW P_m1 P_0 P_p1 ^ 2 * ‖Q_0 - P_0‖ ^ 3) := rfl

/-- Literal source right interpolating conic curvature with `A[P_{j-1} P_j Q_j]`. -/
noncomputable def conicCurvRightLiteral (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_0 r_p1 : Fin 3 → ℝ) : ℝ :=
  let Q_0 := projLineMeet r_0 r_p1
  4 * signedAreaCW P_0 P_p1 Q_0 * signedAreaCW P_m1 P_p1 Q_0 * signedAreaCW P_m1 P_0 Q_0 /
    (signedAreaCW P_m1 P_0 P_p1 ^ 2 * ‖Q_0 - P_0‖ ^ 3)
/-- Definitional unfolding of `conicCurvRightLiteral`. -/
theorem conicCurvRightLiteral_def (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_0 r_p1 : Fin 3 → ℝ) : conicCurvRightLiteral P_m1 P_0 P_p1 r_0 r_p1 =
      let Q_0 := projLineMeet r_0 r_p1
      4 * signedAreaCW P_0 P_p1 Q_0 * signedAreaCW P_m1 P_p1 Q_0 * signedAreaCW P_m1 P_0 Q_0 /
        (signedAreaCW P_m1 P_0 P_p1 ^ 2 * ‖Q_0 - P_0‖ ^ 3) := rfl

/-- Erratum witness: `conicCurvRightLiteral` equals `-conicCurvRightGivenTangents`. -/
theorem conicCurvRightLiteral_eq_neg (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_0 r_p1 : Fin 3 → ℝ) : conicCurvRightLiteral P_m1 P_0 P_p1 r_0 r_p1 =
      -conicCurvRightGivenTangents P_m1 P_0 P_p1 r_0 r_p1 := by
  simp only [conicCurvRightLiteral_def, conicCurvRightGivenTangents_def]
  rw [signedAreaCW_swap_right P_m1 (projLineMeet r_0 r_p1) P_0]; ring

/-- Repaired ConicCurv curvature average given three consecutive tangent lines. -/
noncomputable def conicCurvGivenTangents (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_m1 r_0 r_p1 : Fin 3 → ℝ) : ℝ :=
  (conicCurvLeftGivenTangents P_m1 P_0 P_p1 r_m1 r_0 +
    conicCurvRightGivenTangents P_m1 P_0 P_p1 r_0 r_p1) / 2
/-- Definitional unfolding of `conicCurvGivenTangents`. -/
theorem conicCurvGivenTangents_def (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_m1 r_0 r_p1 : Fin 3 → ℝ) : conicCurvGivenTangents P_m1 P_0 P_p1 r_m1 r_0 r_p1 =
      (conicCurvLeftGivenTangents P_m1 P_0 P_p1 r_m1 r_0 +
        conicCurvRightGivenTangents P_m1 P_0 P_p1 r_0 r_p1) / 2 := rfl

/-- Literal source ConicCurv curvature average using `conicCurvRightLiteral`. -/
noncomputable def conicCurvLiteralGivenTangents (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_m1 r_0 r_p1 : Fin 3 → ℝ) : ℝ :=
  (conicCurvLeftGivenTangents P_m1 P_0 P_p1 r_m1 r_0 +
    conicCurvRightLiteral P_m1 P_0 P_p1 r_0 r_p1) / 2
/-- Definitional unfolding of `conicCurvLiteralGivenTangents`. -/
theorem conicCurvLiteralGivenTangents_def (P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2))
    (r_m1 r_0 r_p1 : Fin 3 → ℝ) : conicCurvLiteralGivenTangents P_m1 P_0 P_p1 r_m1 r_0 r_p1 =
      (conicCurvLeftGivenTangents P_m1 P_0 P_p1 r_m1 r_0 +
        conicCurvRightLiteral P_m1 P_0 P_p1 r_0 r_p1) / 2 := rfl

/-- Full 7-point **ConicCurv** curvature estimator (repaired). -/
noncomputable def conicCurv (P_m3 P_m2 P_m1 P_0 P_p1 P_p2 P_p3 : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  conicCurvGivenTangents P_m1 P_0 P_p1 (abfhTangentLine P_m3 P_m2 P_m1 P_0 P_p1)
    (abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2) (abfhTangentLine P_m1 P_0 P_p1 P_p2 P_p3)
/-- Definitional unfolding of `conicCurv`. -/
theorem conicCurv_def (P_m3 P_m2 P_m1 P_0 P_p1 P_p2 P_p3 : EuclideanSpace ℝ (Fin 2)) :
    conicCurv P_m3 P_m2 P_m1 P_0 P_p1 P_p2 P_p3 =
      let r_m1 := abfhTangentLine P_m3 P_m2 P_m1 P_0 P_p1
      let r_0 := abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2
      let r_p1 := abfhTangentLine P_m1 P_0 P_p1 P_p2 P_p3
      conicCurvGivenTangents P_m1 P_0 P_p1 r_m1 r_0 r_p1 := rfl

/-- Literal 7-point ConicCurv curvature estimator using `conicCurvRightLiteral`. -/
noncomputable def conicCurvLiteral
    (P_m3 P_m2 P_m1 P_0 P_p1 P_p2 P_p3 : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  conicCurvLiteralGivenTangents P_m1 P_0 P_p1 (abfhTangentLine P_m3 P_m2 P_m1 P_0 P_p1)
    (abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2) (abfhTangentLine P_m1 P_0 P_p1 P_p2 P_p3)
/-- Definitional unfolding of `conicCurvLiteral`. -/
theorem conicCurvLiteral_def (P_m3 P_m2 P_m1 P_0 P_p1 P_p2 P_p3 : EuclideanSpace ℝ (Fin 2)) :
    conicCurvLiteral P_m3 P_m2 P_m1 P_0 P_p1 P_p2 P_p3 =
      let r_m1 := abfhTangentLine P_m3 P_m2 P_m1 P_0 P_p1
      let r_0 := abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2
      let r_p1 := abfhTangentLine P_m1 P_0 P_p1 P_p2 P_p3
      conicCurvLiteralGivenTangents P_m1 P_0 P_p1 r_m1 r_0 r_p1 := rfl

/-- $SE(2)$ invariance of `conicCurvLeftGivenTangents` when `(r_m1 ⨯₃ r_0) 2 ≠ 0`. -/
theorem conicCurvLeftGivenTangents_planarRot (φ : ℝ)
    (v P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2)) {r_m1 r_0 : Fin 3 → ℝ}
    (h : (r_m1 ⨯₃ r_0) 2 ≠ 0) :
    let G := affineHomogMatrix (planarRotMatrix φ) v
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ EuclideanGeometry.planarRot φ x + v
    conicCurvLeftGivenTangents (g P_m1) (g P_0) (g P_p1) (G⁻¹ᵀ.mulVec r_m1) (G⁻¹ᵀ.mulVec r_0) =
      conicCurvLeftGivenTangents P_m1 P_0 P_p1 r_m1 r_0 := by
  intro G g; dsimp only [conicCurvLeftGivenTangents, g]
  rw [(projLineMeet_planarRot φ v h).2]
  exact conicCurvPointFormula_planarRot φ v P_0 P_m1 P_p1 (projLineMeet r_m1 r_0)

/-- $SE(2)$ invariance of `conicCurvRightGivenTangents` when `(r_0 ⨯₃ r_p1) 2 ≠ 0`. -/
theorem conicCurvRightGivenTangents_planarRot (φ : ℝ)
    (v P_m1 P_0 P_p1 : EuclideanSpace ℝ (Fin 2)) {r_0 r_p1 : Fin 3 → ℝ}
    (h : (r_0 ⨯₃ r_p1) 2 ≠ 0) :
    let G := affineHomogMatrix (planarRotMatrix φ) v
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ EuclideanGeometry.planarRot φ x + v
    conicCurvRightGivenTangents (g P_m1) (g P_0) (g P_p1) (G⁻¹ᵀ.mulVec r_0) (G⁻¹ᵀ.mulVec r_p1) =
      conicCurvRightGivenTangents P_m1 P_0 P_p1 r_0 r_p1 := by
  intro G g; dsimp only [conicCurvRightGivenTangents, g]
  rw [(projLineMeet_planarRot φ v h).2]
  exact conicCurvPointFormula_planarRot φ v P_0 P_m1 P_p1 (projLineMeet r_0 r_p1)

/-- **$SE(2)$ invariance of `conicCurv`** under direct planar rigid motions when consecutive
ABFH tangent lines meet at finite affine points. -/
theorem conicCurv_planarRot (φ : ℝ)
    (v P_m3 P_m2 P_m1 P_0 P_p1 P_p2 P_p3 : EuclideanSpace ℝ (Fin 2))
    (hm1 : (abfhTangentLine P_m3 P_m2 P_m1 P_0 P_p1 ⨯₃
      abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2) 2 ≠ 0)
    (hp1 : (abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2 ⨯₃
      abfhTangentLine P_m1 P_0 P_p1 P_p2 P_p3) 2 ≠ 0) :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ EuclideanGeometry.planarRot φ x + v
    conicCurv (g P_m3) (g P_m2) (g P_m1) (g P_0) (g P_p1) (g P_p2) (g P_p3) =
      conicCurv P_m3 P_m2 P_m1 P_0 P_p1 P_p2 P_p3 := by
  intro g; simp only [conicCurv_def, conicCurvGivenTangents_def]
  rw [abfhTangentLine_planarRot_covariant φ v P_m3 P_m2 P_m1 P_0 P_p1,
    abfhTangentLine_planarRot_covariant φ v P_m2 P_m1 P_0 P_p1 P_p2,
    abfhTangentLine_planarRot_covariant φ v P_m1 P_0 P_p1 P_p2 P_p3,
    conicCurvLeftGivenTangents_planarRot φ v P_m1 P_0 P_p1 hm1,
    conicCurvRightGivenTangents_planarRot φ v P_m1 P_0 P_p1 hp1]

private lemma eq_zero_of_cross_eq_zero_of_coord {y u : Fin 3 → ℝ} {i₀ : Fin 3}
    (hcross : y ⨯₃ u = 0) (hy : y i₀ = 0) (hu : u i₀ ≠ 0) : y = 0 := by
  have hc0 := congrFun hcross 0; have hc1 := congrFun hcross 1; have hc2 := congrFun hcross 2
  simp only [cross_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hc0 hc1 hc2
  ext i; fin_cases i₀ <;> fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] at hy hu ⊢
  all_goals first
    | exact hy
    | exact mul_right_cancel₀ hu (by linear_combination -hc2 + u 1 * hy)
    | exact mul_right_cancel₀ hu (by linear_combination hc1 + u 2 * hy)
    | exact mul_right_cancel₀ hu (by linear_combination hc2 + u 0 * hy)
    | exact mul_right_cancel₀ hu (by linear_combination -hc0 + u 2 * hy)
    | exact mul_right_cancel₀ hu (by linear_combination -hc1 + u 0 * hy)
    | exact mul_right_cancel₀ hu (by linear_combination hc0 + u 1 * hy)

private lemma dotProduct_mulVec_ne_zero_of_isOnConic {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hA : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj A))
    (hB : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj B)) :
    dotProduct (M.mulVec (EuclideanGeometry.affineToProj A))
      (EuclideanGeometry.affineToProj B) ≠ 0 := by
  intro hdot
  let a := EuclideanGeometry.affineToProj A; let b := EuclideanGeometry.affineToProj B
  let u := a ⨯₃ b; let v := M.mulVec a; let w := M.mulVec b
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact projLine_ne_zero_of_ne hAB (funext hall)
  have hco : ∀ x : Fin 3 → ℝ, dotProduct x a = 0 → dotProduct x b = 0 → x ⨯₃ u = 0 :=
    fun x hxa hxb ↦ by
      rw [show x ⨯₃ (a ⨯₃ b) = dotProduct x b • a - dotProduct x a • b from by
        ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring]
      simp [hxb, hxa]
  have hsym : ∀ x y : Fin 3 → ℝ, dotProduct (M.mulVec x) y = dotProduct (M.mulVec y) x :=
    fun x y ↦ by rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMsym.eq]
  have hvu : v ⨯₃ u = 0 :=
    hco v (by rw [dotProduct_comm]; exact EuclideanGeometry.isOnConic_iff.mp hA) hdot
  have hwu : w ⨯₃ u = 0 := hco w (by rw [hsym b a]; exact hdot)
    (by rw [dotProduct_comm]; exact EuclideanGeometry.isOnConic_iff.mp hB)
  have hy0 : w i₀ • v - v i₀ • w = 0 := by
    refine eq_zero_of_cross_eq_zero_of_coord ?_ (by simp [mul_comm]) hi₀
    rw [map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hvu, hwu, smul_zero, smul_zero, sub_zero]
  have hinv : ∀ z : Fin 3 → ℝ, M.mulVec z = 0 → z = 0 := fun z hz ↦ by
    have h := congrArg M⁻¹.mulVec hz
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet), one_mulVec,
      mulVec_zero] at h
  have hlin : w i₀ • a - v i₀ • b = 0 :=
    hinv _ (by rw [mulVec_sub, mulVec_smul, mulVec_smul]; exact hy0)
  have hvw : w i₀ = v i₀ := sub_eq_zero.mp (by simpa [a, b] using congrFun hlin 2)
  have hvi : v i₀ = 0 := (smul_eq_zero.mp (by rw [smul_sub, ← hvw]; convert hlin using 1; rw [hvw])
    ).resolve_right (sub_ne_zero.mpr (EuclideanGeometry.affineToProj_injective.ne hAB))
  exact EuclideanGeometry.affineToProj_ne_zero A
    (hinv _ (eq_zero_of_cross_eq_zero_of_coord hvu hvi hi₀))

private lemma affineToProj_eq_of_collinear {A B C : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hcol : Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ t : ℝ, EuclideanGeometry.affineToProj C =
      (1 - t) • EuclideanGeometry.affineToProj A + t • EuclideanGeometry.affineToProj B := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert A {B, C})).mp hcol
  obtain ⟨rB, hrB⟩ := hv B (Set.mem_insert_of_mem A (Set.mem_insert B {C}))
  obtain ⟨rC, hrC⟩ := hv C (Set.mem_insert_of_mem A (Set.mem_insert_of_mem B rfl))
  have hrB_ne : rB ≠ 0 := fun h0 ↦ hAB (by simp [hrB, h0])
  have hC : C = (1 - rC / rB) • A + (rC / rB) • B := by
    have hv_eq : v = rB⁻¹ • (B - A) := by
      rw [hrB, vadd_eq_add, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hrB_ne, one_smul]
    rw [hrC, vadd_eq_add, hv_eq, smul_smul, smul_sub, ← div_eq_mul_inv]; module
  refine ⟨rC / rB, ?_⟩
  ext i; fin_cases i <;> simp [EuclideanGeometry.affineToProj_def, hC]

private lemma signedAreaCW_ne_zero_of_isOnConic_tangent {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {A B Q : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hQA : Q ≠ A)
    (hA : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj A))
    (hB : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj B))
    (hTan : dotProduct (M.mulVec (EuclideanGeometry.affineToProj A))
      (EuclideanGeometry.affineToProj Q) = 0) : signedAreaCW A B Q ≠ 0 := by
  intro harea
  obtain ⟨t, ht⟩ := affineToProj_eq_of_collinear hQA.symm (by
    rw [← signedAreaCW_eq_zero_iff_collinear, signedAreaCW_swap_right]; exact neg_eq_zero.mpr harea)
  exact dotProduct_mulVec_ne_zero_of_isOnConic hMsym hMdet hAB hA hB <| by
    rw [ht, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm _ (EuclideanGeometry.affineToProj A),
      EuclideanGeometry.isOnConic_iff.mp hA, hTan, mul_zero, mul_zero, add_zero]

/-- Any pairwise-distinct family of points on a nonsingular symmetric conic `M` is in general
position (no three points are collinear). -/
theorem inGeneralPosition_of_isOnConic {n : ℕ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : Function.Injective P)
    (hOn : ∀ k : Fin n, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k))) :
    InGeneralPosition P := by
  refine ⟨hP, fun i j k hij hjk hik hcol ↦ ?_⟩
  obtain ⟨t, ht⟩ := affineToProj_eq_of_collinear (hP.ne hij) hcol
  have ht0 : t ≠ 0 := fun h0 ↦ hik (hP (EuclideanGeometry.affineToProj_injective
    (by simpa [h0] using ht.symm)))
  have ht1 : t ≠ 1 := fun h1 ↦ hjk (hP (EuclideanGeometry.affineToProj_injective
    (by simpa [h1] using ht.symm)))
  have hk_on := EuclideanGeometry.isOnConic_iff.mp (hOn k)
  have hsym : dotProduct (EuclideanGeometry.affineToProj (P j))
      (M.mulVec (EuclideanGeometry.affineToProj (P i))) =
      dotProduct (EuclideanGeometry.affineToProj (P i))
        (M.mulVec (EuclideanGeometry.affineToProj (P j))) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMsym.eq]
  simp only [ht, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, EuclideanGeometry.isOnConic_iff.mp (hOn i),
    EuclideanGeometry.isOnConic_iff.mp (hOn j), hsym] at hk_on
  have hprod : 2 * (1 - t) * t * dotProduct (EuclideanGeometry.affineToProj (P i))
      (M.mulVec (EuclideanGeometry.affineToProj (P j))) = 0 := by linear_combination hk_on
  exact dotProduct_mulVec_ne_zero_of_isOnConic hMsym hMdet (hP.ne hij) (hOn i) (hOn j) (by
    rw [dotProduct_comm, hsym]
    exact (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ht1.symm)) ht0))

private lemma bary_coord_derivs (A B : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (hd : d ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiffAt ℝ 2 γ 0) :
    ∃ L : EuclideanSpace ℝ (Fin 2),
      (∀ᶠ t in 𝓝 0, HasDerivAt (fun t ↦ signedAreaCW (γ t) A B / d) ⟪L, deriv γ t⟫_ℝ t) ∧
      HasDerivAt (fun t ↦ ⟪L, deriv γ t⟫_ℝ) ⟪L, deriv (deriv γ) 0⟫_ℝ 0 := by
  let L : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(B 1 - A 1) / (2 * d), (A 0 - B 0) / (2 * d)]
  let c : ℝ := (A 1 * B 0 - A 0 * B 1) / (2 * d)
  have hlin : ∀ x : EuclideanSpace ℝ (Fin 2), signedAreaCW x A B / d = ⟪L, x⟫_ℝ + c := fun x ↦ by
    rw [signedAreaCW_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [L, c, dotProduct, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp [hd]; ring
  have hγdd0 : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  refine ⟨L, (hγ.eventually (by norm_num)).mono fun t ht ↦ ?_,
    by simpa using (hasDerivAt_const 0 L).inner ℝ hγdd0⟩
  simpa [hlin] using
    ((hasDerivAt_const t L).inner ℝ (ht.differentiableAt (by norm_num)).hasDerivAt).add_const c

private lemma planarSignedCurvature_of_baryEq {P_i P_k Q : EuclideanSpace ℝ (Fin 2)}
    (hArea : signedAreaCW P_i P_k Q ≠ 0) (hQP : Q ≠ P_i) {W : ℝ} (hW : W ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = P_i) (hγ' : deriv γ 0 ≠ 0)
    (hOn : ∀ᶠ t in 𝓝 0, baryV P_i P_k Q (γ t) ^ 2 =
      4 * W * baryU P_i P_k Q (γ t) * baryW P_i P_k Q (γ t)) :
    (0 < ⟪deriv γ 0, Q - P_i⟫_ℝ → EuclideanGeometry.planarSignedCurvature γ 0 =
        signedAreaCW P_i P_k Q / (W * ‖Q - P_i‖ ^ 3)) ∧
    (⟪deriv γ 0, Q - P_i⟫_ℝ < 0 → EuclideanGeometry.planarSignedCurvature γ 0 =
        -(signedAreaCW P_i P_k Q / (W * ‖Q - P_i‖ ^ 3))) := by
  obtain ⟨Lu, hd_u0, hd_u'0⟩ := bary_coord_derivs P_k Q (signedAreaCW P_i P_k Q) hArea hγ
  obtain ⟨Lv, hd_v0, hd_v'0⟩ := bary_coord_derivs P_i P_k (signedAreaCW P_i P_k Q) hArea hγ
  obtain ⟨Lw, hd_w0, hd_w'0⟩ := bary_coord_derivs Q P_i (signedAreaCW P_i P_k Q) hArea hγ
  let u := fun t ↦ baryU P_i P_k Q (γ t); let v := fun t ↦ baryV P_i P_k Q (γ t)
  let w := fun t ↦ baryW P_i P_k Q (γ t)
  let u' := fun t ↦ ⟪Lu, deriv γ t⟫_ℝ; let v' := fun t ↦ ⟪Lv, deriv γ t⟫_ℝ
  let w' := fun t ↦ ⟪Lw, deriv γ t⟫_ℝ
  have hd_u : ∀ᶠ t in 𝓝 0, HasDerivAt u (u' t) t := hd_u0
  have hd_v : ∀ᶠ t in 𝓝 0, HasDerivAt v (v' t) t := hd_v0
  have hd_w : ∀ᶠ t in 𝓝 0, HasDerivAt w (w' t) t := hd_w0
  let Φ := fun t ↦ v t ^ 2 - 4 * W * u t * w t
  let Φ' := fun t ↦ 2 * v t * v' t - 4 * W * (u' t * w t + u t * w' t)
  have hd_Φ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Φ (Φ' t) t :=
    (hd_u.and (hd_v.and hd_w)).mono fun t ⟨htu, htv, htw⟩ ↦ by
      convert (htv.pow 2).sub ((htu.const_mul (4 * W)).mul htw) using 1; simp only [Φ']; ring
  have hΦ'0 : Φ' =ᶠ[𝓝 0] 0 :=
    ((eventually_eventually_nhds.mpr (hOn.mono fun _ ht ↦ sub_eq_zero.mpr ht)).and hd_Φ).mono
      fun t ⟨ht0, htd⟩ ↦ htd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ht0)
  have hu0 : u 0 = 1 := by simp [u, hγ0, baryU_self_left hArea]
  have hv0 : v 0 = 0 := by simp [v, hγ0]
  have hw0 : w 0 = 0 := by simp [w, hγ0]
  have hw'0 : w' 0 = 0 := by
    have h0 := hΦ'0.self_of_nhds
    simp only [Φ', Pi.zero_apply, hu0, hv0, hw0, mul_zero, zero_mul, zero_sub, neg_eq_zero,
      mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h0; linarith [h0.resolve_left hW]
  have hd_Φ'0 : HasDerivAt Φ' (2 * (v' 0 * v' 0 + v 0 * ⟪Lv, deriv (deriv γ) 0⟫_ℝ) -
      4 * W * (⟪Lu, deriv (deriv γ) 0⟫_ℝ * w 0 + u' 0 * w' 0 +
        (u' 0 * w' 0 + u 0 * ⟪Lw, deriv (deriv γ) 0⟫_ℝ))) 0 := by
    convert ((hd_v.self_of_nhds.const_mul 2).mul hd_v'0).sub
      (((hd_u'0.mul hd_w.self_of_nhds).add (hd_u.self_of_nhds.mul hd_w'0)).const_mul (4 * W))
      using 1; ring
  have hw''0 : ⟪Lw, deriv (deriv γ) 0⟫_ℝ = v' 0 ^ 2 / (2 * W) := by
    have h0 := hd_Φ'0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hΦ'0)
    simp only [hu0, hv0, hw0, hw'0, mul_zero, zero_mul, add_zero, zero_add] at h0
    field_simp [hW]; linarith
  have hγ_recon : ∀ t : ℝ, γ t = P_i + v t • (Q - P_i) + w t • (P_k - P_i) := fun t ↦ by
    have hu_eq : u t = 1 - v t - w t := by linarith [bary_sum_eq_one hArea (γ t)]
    rw [← bary_reconstruct hArea (γ t)]; change u t • P_i + v t • Q + w t • P_k = _
    rw [hu_eq]; module
  have hγ'_ev : deriv γ =ᶠ[𝓝 0] fun t ↦ v' t • (Q - P_i) + w' t • (P_k - P_i) :=
    (hd_v.and hd_w).mono fun t ⟨htv, htw⟩ ↦ by
      have hd := ((htv.smul_const (Q - P_i)).const_add P_i).fun_add (htw.smul_const (P_k - P_i))
      rw [show (fun s ↦ P_i + v s • (Q - P_i) + w s • (P_k - P_i)) = γ from
        funext fun s ↦ (hγ_recon s).symm] at hd; exact hd.deriv
  have hd1 : deriv γ 0 = v' 0 • (Q - P_i) := by have h := hγ'_ev.self_of_nhds; simpa [hw'0] using h
  have hv'0 : v' 0 ≠ 0 := fun h0 ↦ hγ' (by rw [hd1, h0, zero_smul])
  have hd2 : deriv (deriv γ) 0 =
      ⟪Lv, deriv (deriv γ) 0⟫_ℝ • (Q - P_i) + ⟪Lw, deriv (deriv γ) 0⟫_ℝ • (P_k - P_i) :=
    (((hd_v'0.smul_const (Q - P_i)).fun_add
      (hd_w'0.smul_const (P_k - P_i))).congr_of_eventuallyEq hγ'_ev).deriv
  have hcurv : EuclideanGeometry.planarSignedCurvature γ 0 =
      (v' 0 ^ 3 / |v' 0| ^ 3) * (signedAreaCW P_i P_k Q / (W * ‖Q - P_i‖ ^ 3)) := by
    have hcross : EuclideanGeometry.planarCross (deriv γ 0) (deriv (deriv γ) 0) =
        v' 0 ^ 3 / W * signedAreaCW P_i P_k Q := by
      rw [hd1, hd2, EuclideanGeometry.planarCross_add_right,
        EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_left,
        EuclideanGeometry.planarCross_self, mul_zero, mul_zero, zero_add, hw''0,
        EuclideanGeometry.planarCross_antisymm (Q - P_i), signedAreaCW_eq_neg_half_planarCross]
      field_simp [hW]
    rw [EuclideanGeometry.planarSignedCurvature_def, hcross, hd1, norm_smul, Real.norm_eq_abs]
    field_simp [hW, norm_ne_zero_iff.mpr (sub_ne_zero.mpr hQP), abs_ne_zero.mpr hv'0]
  have hinner : ⟪deriv γ 0, Q - P_i⟫_ℝ = v' 0 * ‖Q - P_i‖ ^ 2 := by
    rw [hd1, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnq2 : 0 < ‖Q - P_i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hQP))
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hvpos : 0 < v' 0 := by nlinarith
    rw [hcurv, abs_of_pos hvpos, div_self (pow_ne_zero 3 hvpos.ne'), one_mul]
  · have hvneg : v' 0 < 0 := by nlinarith
    rw [hcurv, abs_of_neg hvneg, show (-v' 0) ^ 3 = -(v' 0 ^ 3) by ring, div_neg,
      div_self (pow_ne_zero 3 hvneg.ne), neg_one_mul]

private lemma conic_branch_curvature {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {P_i P_j P_k : EuclideanSpace ℝ (Fin 2)}
    (hij : P_i ≠ P_j) (hjk : P_j ≠ P_k) (hik : P_i ≠ P_k)
    (hPi : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_i))
    (hPj : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_j))
    (hPk : EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj P_k))
    (hTri : signedAreaCW P_i P_j P_k ≠ 0) {r_i r_k : Fin 3 → ℝ} {c_i c_k : ℝ}
    (hci : c_i ≠ 0) (hck : c_k ≠ 0)
    (hri : r_i = c_i • M.mulVec (EuclideanGeometry.affineToProj P_i))
    (hrk : r_k = c_k • M.mulVec (EuclideanGeometry.affineToProj P_k))
    (hmeet : (r_i ⨯₃ r_k) 2 ≠ 0) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = P_i) (hγ' : deriv γ 0 ≠ 0)
    (hγOn : ∀ᶠ t in 𝓝 0, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (γ t)))
    (hQ_ne : projLineMeet r_i r_k ≠ P_i) :
    let Q := projLineMeet r_i r_k
    (0 < ⟪deriv γ 0, Q - P_i⟫_ℝ →
      conicCurvPointFormula P_i P_j P_k Q = EuclideanGeometry.planarSignedCurvature γ 0) ∧
    (⟪deriv γ 0, Q - P_i⟫_ℝ < 0 →
      -conicCurvPointFormula P_i P_j P_k Q = EuclideanGeometry.planarSignedCurvature γ 0) := by
  intro Q
  have hTanI : dotProduct (M.mulVec (EuclideanGeometry.affineToProj P_i))
      (EuclideanGeometry.affineToProj Q) = 0 := by
    have h := projLineMeet_dotProduct_left hmeet
    change dotProduct r_i (EuclideanGeometry.affineToProj Q) = 0 at h
    rw [hri, smul_dotProduct, smul_eq_mul, mul_eq_zero] at h; exact h.resolve_left hci
  have hTanK : dotProduct (M.mulVec (EuclideanGeometry.affineToProj P_k))
      (EuclideanGeometry.affineToProj Q) = 0 := by
    have h := projLineMeet_dotProduct_right hmeet
    change dotProduct r_k (EuclideanGeometry.affineToProj Q) = 0 at h
    rw [hrk, smul_dotProduct, smul_eq_mul, mul_eq_zero] at h; exact h.resolve_left hck
  have hQ_neK : Q ≠ P_k := fun h0 ↦
    dotProduct_mulVec_ne_zero_of_isOnConic hMsym hMdet hik hPi hPk (h0 ▸ hTanI)
  have hAreaIKQ := signedAreaCW_ne_zero_of_isOnConic_tangent hMsym hMdet hik hQ_ne hPi hPk hTanI
  have hAreaJQI : signedAreaCW P_j Q P_i ≠ 0 := by
    rw [signedAreaCW_cycle]
    exact signedAreaCW_ne_zero_of_isOnConic_tangent hMsym hMdet hij hQ_ne hPi hPj hTanI
  have hAreaJKQ : signedAreaCW P_j P_k Q ≠ 0 := by
    rw [signedAreaCW_swap_left]
    exact neg_ne_zero.mpr (signedAreaCW_ne_zero_of_isOnConic_tangent hMsym hMdet hjk.symm
      hQ_neK hPk hPj hTanK)
  have hAreaJIK : signedAreaCW P_j P_i P_k ≠ 0 := by
    rw [signedAreaCW_swap_left]; exact neg_ne_zero.mpr hTri
  have hW : bezierWeightSq P_i P_j P_k Q ≠ 0 := by
    rw [bezierWeightSq_def]
    exact div_ne_zero (pow_ne_zero 2 hAreaJIK)
      (mul_ne_zero (mul_ne_zero (by norm_num) hAreaJKQ) hAreaJQI)
  obtain ⟨hpos, hneg⟩ := planarSignedCurvature_of_baryEq hAreaIKQ hQ_ne hW hγ hγ0 hγ'
    (hγOn.mono fun t ht ↦ (isOnConic_iff_baryEq hMsym hMdet hPi hPj hPk hTanI hTanK hAreaIKQ
      hAreaJQI hAreaJKQ (γ t)).mp ht)
  have heq : conicCurvPointFormula P_i P_j P_k Q =
      signedAreaCW P_i P_k Q / (bezierWeightSq P_i P_j P_k Q * ‖Q - P_i‖ ^ 3) := by
    rw [conicCurvPointFormula_def, bezierWeightSq_def]
    field_simp [hAreaJIK, hAreaJKQ, hAreaJQI, norm_ne_zero_iff.mpr (sub_ne_zero.mpr hQ_ne)]
  exact ⟨fun h ↦ by rw [heq, hpos h], fun h ↦ by rw [heq, hneg h]⟩

private lemma abfhTangentLine_fin7 {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {P : Fin 7 → EuclideanSpace ℝ (Fin 2)} (hP : Function.Injective P)
    (hOn : ∀ k : Fin 7, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k))) :
    (∃ c : ℝ, c ≠ 0 ∧ abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) =
      c • M.mulVec (EuclideanGeometry.affineToProj (P 2))) ∧
    (∃ c : ℝ, c ≠ 0 ∧ abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5) =
      c • M.mulVec (EuclideanGeometry.affineToProj (P 3))) ∧
    (∃ c : ℝ, c ≠ 0 ∧ abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6) =
      c • M.mulVec (EuclideanGeometry.affineToProj (P 4))) :=
  ⟨abfhTangentLine_eq_smul_mulVec_of_isOnConic (P := fun k : Fin 5 ↦ P ⟨k.1, by omega⟩)
      hMsym hMdet (hP.comp fun a b h ↦ Fin.ext (Fin.mk.inj h)) (fun k ↦ hOn _),
   abfhTangentLine_eq_smul_mulVec_of_isOnConic (P := fun k : Fin 5 ↦ P ⟨k.1 + 1, by omega⟩)
      hMsym hMdet (hP.comp fun a b h ↦ Fin.ext (Nat.add_right_cancel (Fin.mk.inj h)))
      (fun k ↦ hOn _),
   abfhTangentLine_eq_smul_mulVec_of_isOnConic (P := fun k : Fin 5 ↦ P ⟨k.1 + 2, by omega⟩)
      hMsym hMdet (hP.comp fun a b h ↦ Fin.ext (Nat.add_right_cancel (Fin.mk.inj h)))
      (fun k ↦ hOn _)⟩

/-- Exact conic precision for the left interpolating conic of `ConicCurv`. -/
theorem conicCurvLeft_eq_planarSignedCurvature_of_isOnConic
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P : Fin 7 → EuclideanSpace ℝ (Fin 2)} (hP : Function.Injective P)
    (hOn : ∀ k : Fin 7, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k)))
    (hTri : signedAreaCW (P 2) (P 3) (P 4) ≠ 0)
    (hr23 : (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) ⨯₃
      abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) 2 ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = P 3) (hγ' : deriv γ 0 ≠ 0)
    (hγOn : ∀ᶠ t in 𝓝 0, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (γ t)))
    (hOrient : ⟪deriv γ 0, projLineMeet (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
      (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) - P 3⟫_ℝ < 0) :
    conicCurvLeftGivenTangents (P 2) (P 3) (P 4)
        (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
        (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) =
      EuclideanGeometry.planarSignedCurvature γ 0 := by
  obtain ⟨⟨c2, hc2, hr2⟩, ⟨c3, hc3, hr3⟩, _⟩ := abfhTangentLine_fin7 hMsym hMdet hP hOn
  have hr32 : (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5) ⨯₃
      abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4)) 2 ≠ 0 := by
    rw [show abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5) ⨯₃
        abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) =
        -(abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) ⨯₃
        abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) from by
      ext i; fin_cases i <;> simp [cross_apply] <;> ring]; simp [hr23]
  have hmc := projLineMeet_comm (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
    (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
  have hQ_ne : projLineMeet (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
      (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4)) ≠ P 3 :=
    sub_ne_zero.mp (fun h ↦ lt_irrefl (0 : ℝ) (by simp [← hmc, h] at hOrient))
  have hbr := (conic_branch_curvature hMsym hMdet (hP.ne (by decide)) (hP.ne (by decide))
    (hP.ne (by decide)) (hOn 3) (hOn 4) (hOn 2) (by rw [signedAreaCW_cycle]; exact hTri)
    hc3 hc2 hr3 hr2 hr32 hγ hγ0 hγ' hγOn hQ_ne).2 (hmc.symm ▸ hOrient)
  rw [← hbr, conicCurvLeftGivenTangents_def, conicCurvPointFormula_def, hmc]
  set Q2 := projLineMeet (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
    (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
  simp only [signedAreaCW_def]; ring

/-- Exact conic precision for the right interpolating conic of `ConicCurv`. -/
theorem conicCurvRight_eq_planarSignedCurvature_of_isOnConic
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P : Fin 7 → EuclideanSpace ℝ (Fin 2)} (hP : Function.Injective P)
    (hOn : ∀ k : Fin 7, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k)))
    (hTri : signedAreaCW (P 2) (P 3) (P 4) ≠ 0)
    (hr34 : (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5) ⨯₃
      abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) 2 ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = P 3) (hγ' : deriv γ 0 ≠ 0)
    (hγOn : ∀ᶠ t in 𝓝 0, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (γ t)))
    (hOrient : 0 < ⟪deriv γ 0, projLineMeet (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
      (abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) - P 3⟫_ℝ) :
    conicCurvRightGivenTangents (P 2) (P 3) (P 4)
        (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
        (abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) =
      EuclideanGeometry.planarSignedCurvature γ 0 := by
  obtain ⟨_, ⟨c3, hc3, hr3⟩, ⟨c4, hc4, hr4⟩⟩ := abfhTangentLine_fin7 hMsym hMdet hP hOn
  have hQ_ne : projLineMeet (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
      (abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) ≠ P 3 :=
    sub_ne_zero.mp (fun h ↦ lt_irrefl (0 : ℝ) (by simp [h] at hOrient))
  have hbr := (conic_branch_curvature hMsym hMdet (hP.ne (by decide)) (hP.ne (by decide))
    (hP.ne (by decide)) (hOn 3) (hOn 2) (hOn 4)
    (by rw [signedAreaCW_swap_left]; exact neg_ne_zero.mpr hTri)
    hc3 hc4 hr3 hr4 hr34 hγ hγ0 hγ' hγOn hQ_ne).1 hOrient
  rw [← hbr, conicCurvRightGivenTangents_def, conicCurvPointFormula_def]

/-- **Exact conic curvature precision of `ConicCurv`**: for 7 pairwise distinct points on a
nonsingular symmetric conic `M` with noncollinear middle triple `(P 2, P 3, P 4)` and finite
ABFH tangent meets oriented consistently with a `C²` conic arc `γ` at `γ 0 = P 3`, `conicCurv`
reproduces `EuclideanGeometry.planarSignedCurvature γ 0` exactly. -/
theorem conicCurv_eq_planarSignedCurvature_of_isOnConic
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P : Fin 7 → EuclideanSpace ℝ (Fin 2)} (hP : Function.Injective P)
    (hOn : ∀ k : Fin 7, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k)))
    (hTri : signedAreaCW (P 2) (P 3) (P 4) ≠ 0)
    (hr23 : (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) ⨯₃
      abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) 2 ≠ 0)
    (hr34 : (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5) ⨯₃
      abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) 2 ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = P 3) (hγ' : deriv γ 0 ≠ 0)
    (hγOn : ∀ᶠ t in 𝓝 0, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (γ t)))
    (hOrientL : ⟪deriv γ 0, projLineMeet (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
      (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) - P 3⟫_ℝ < 0)
    (hOrientR : 0 < ⟪deriv γ 0, projLineMeet (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
      (abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) - P 3⟫_ℝ) :
    conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) =
      EuclideanGeometry.planarSignedCurvature γ 0 := by
  rw [conicCurv_def, conicCurvGivenTangents_def,
    conicCurvLeft_eq_planarSignedCurvature_of_isOnConic hMsym hMdet hP hOn hTri hr23 hγ hγ0 hγ'
      hγOn hOrientL,
    conicCurvRight_eq_planarSignedCurvature_of_isOnConic hMsym hMdet hP hOn hTri hr34 hγ hγ0 hγ'
      hγOn hOrientR]; ring

/-- Stereographic parametrization `t ↦ ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))` of the unit circle.
-/
noncomputable def unitCircleRatPt (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)]
/-- Definitional unfolding of `unitCircleRatPt`. -/
theorem unitCircleRatPt_def (t : ℝ) :
    unitCircleRatPt t = WithLp.toLp 2 ![(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)] := rfl

/-- Seven rational Pythagorean points on the unit circle centered at `(1, 0)`. -/
noncomputable def unitCircleSample : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ unitCircleRatPt ((![-(3 / 4), -(1 / 2), -(1 / 4), 0, 1 / 4, 1 / 2, 3 / 4] :
    Fin 7 → ℝ) k)
/-- Definitional unfolding of `unitCircleSample`. -/
theorem unitCircleSample_def (k : Fin 7) :
    unitCircleSample k = unitCircleRatPt ((![-(3 / 4), -(1 / 2), -(1 / 4), 0, 1 / 4, 1 / 2, 3 / 4] :
      Fin 7 → ℝ) k) := rfl

private noncomputable def unitCircleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]

private lemma unitCircle_mulVec_ratPt (t : ℝ) :
    unitCircleMatrix.mulVec (EuclideanGeometry.affineToProj (unitCircleRatPt t)) =
      ![(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2), -1] := by
  ext i; fin_cases i <;> simp [unitCircleMatrix, unitCircleRatPt_def,
    EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma unitCircleRatPt_injective : Function.Injective unitCircleRatPt := by
  intro a b hab
  have h0 : (1 - a ^ 2) / (1 + a ^ 2) = (1 - b ^ 2) / (1 + b ^ 2) := by
    simpa [unitCircleRatPt_def] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hab
  have h1 : (2 * a) / (1 + a ^ 2) = (2 * b) / (1 + b ^ 2) := by
    simpa [unitCircleRatPt_def] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hab
  have ha : 1 + a ^ 2 ≠ 0 := by positivity
  have hb : 1 + b ^ 2 ≠ 0 := by positivity
  have h2a : 2 / (1 + a ^ 2) = 2 / (1 + b ^ 2) := by
    rw [show 2 / (1 + a ^ 2) = 1 + (1 - a ^ 2) / (1 + a ^ 2) by field_simp [ha]; ring,
      show 2 / (1 + b ^ 2) = 1 + (1 - b ^ 2) / (1 + b ^ 2) by field_simp [hb]; ring, h0]
  rw [show a = ((2 * a) / (1 + a ^ 2)) / (2 / (1 + a ^ 2)) by field_simp [ha],
    show b = ((2 * b) / (1 + b ^ 2)) / (2 / (1 + b ^ 2)) by field_simp [hb], h1, h2a]

private lemma unitCircleSample_setup :
    let P := unitCircleSample
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
    InGeneralPosition P ∧ (∀ k : Fin 7, P k 0 ^ 2 + P k 1 ^ 2 = 1) ∧
      conicCurvLeftGivenTangents (P 2) (P 3) (P 4) (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
        (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) = 1 ∧
      conicCurvRightGivenTangents (P 2) (P 3) (P 4) (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
        (abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) = 1 ∧
      conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) =
        EuclideanGeometry.planarSignedCurvature γ 0 ∧
      EuclideanGeometry.planarSignedCurvature γ 0 = 1 := by
  intro P γ
  have hMsym : unitCircleMatrix.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hMdet : unitCircleMatrix.det ≠ 0 := by rw [unitCircleMatrix, Matrix.det_fin_three]; norm_num
  have hP : Function.Injective P := unitCircleRatPt_injective.comp fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  have hOn : ∀ k : Fin 7, EuclideanGeometry.IsOnConic unitCircleMatrix
      (EuclideanGeometry.affineToProj (P k)) := fun k ↦ by
    rw [EuclideanGeometry.isOnConic_iff]
    simp only [unitCircleMatrix, P, unitCircleSample_def, unitCircleRatPt_def,
      EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpos : 1 + ((![-(3 / 4), -(1 / 2), -(1 / 4), 0, 1 / 4, 1 / 2, 3 / 4] :
        Fin 7 → ℝ) k) ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hSq : ∀ k : Fin 7, P k 0 ^ 2 + P k 1 ^ 2 = 1 := fun k ↦ by
    have hk := EuclideanGeometry.isOnConic_iff.mp (hOn k)
    simp only [unitCircleMatrix, EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hk; linarith
  have hTri : signedAreaCW (P 2) (P 3) (P 4) ≠ 0 := by
    simp only [P, unitCircleSample_def, unitCircleRatPt_def, signedAreaCW_def]; norm_num
  obtain ⟨⟨c2, hc2, hr2⟩, ⟨c3, hc3, hr3⟩, ⟨c4, hc4, hr4⟩⟩ :=
    abfhTangentLine_fin7 hMsym hMdet hP hOn
  let v2 : Fin 3 → ℝ := ![15 / 17, -(8 / 17), -1]
  let v3 : Fin 3 → ℝ := ![1, 0, -1]
  let v4 : Fin 3 → ℝ := ![15 / 17, 8 / 17, -1]
  have hv2 : unitCircleMatrix.mulVec (EuclideanGeometry.affineToProj (P 2)) = v2 := by
    rw [show P 2 = unitCircleRatPt (-(1 / 4)) from rfl, unitCircle_mulVec_ratPt]
    ext i; fin_cases i <;> norm_num [v2]
  have hv3 : unitCircleMatrix.mulVec (EuclideanGeometry.affineToProj (P 3)) = v3 := by
    rw [show P 3 = unitCircleRatPt 0 from rfl, unitCircle_mulVec_ratPt]
    ext i; fin_cases i <;> norm_num [v3]
  have hv4 : unitCircleMatrix.mulVec (EuclideanGeometry.affineToProj (P 4)) = v4 := by
    rw [show P 4 = unitCircleRatPt (1 / 4) from rfl, unitCircle_mulVec_ratPt]
    ext i; fin_cases i <;> norm_num [v4]
  let r2 := abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4)
  let r3 := abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)
  let r4 := abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)
  have hr23_eq : r2 ⨯₃ r3 = (c2 * c3) • (v2 ⨯₃ v3) := by
    rw [show r2 = _ from hr2, show r3 = _ from hr3, hv2, hv3]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  have hr34_eq : r3 ⨯₃ r4 = (c3 * c4) • (v3 ⨯₃ v4) := by
    rw [show r3 = _ from hr3, show r4 = _ from hr4, hv3, hv4]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  have hr23 : (r2 ⨯₃ r3) 2 ≠ 0 := by
    rw [hr23_eq]; simp only [Pi.smul_apply, smul_eq_mul, cross_apply, v2, v3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero hc2 hc3) (by norm_num)
  have hr34 : (r3 ⨯₃ r4) 2 ≠ 0 := by
    rw [hr34_eq]; simp only [Pi.smul_apply, smul_eq_mul, cross_apply, v3, v4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero hc3 hc4) (by norm_num)
  have hQ2 : projLineMeet r2 r3 = WithLp.toLp 2 ![1, -(1 / 4)] := by
    rw [projLineMeet_def, hr23_eq, dehomog_smul (mul_ne_zero hc2 hc3)]
    ext i; fin_cases i <;> simp [cross_apply, v2, v3]; norm_num
  have hQ3 : projLineMeet r3 r4 = WithLp.toLp 2 ![1, 1 / 4] := by
    rw [projLineMeet_def, hr34_eq, dehomog_smul (mul_ne_zero hc3 hc4)]
    ext i; fin_cases i <;> simp [cross_apply, v3, v4]; norm_num
  have hγ_fun : γ = fun θ ↦ Real.cos θ • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      Real.sin θ • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext θ i; fin_cases i <;> simp [γ, EuclideanSpace.basisFun_apply]
  have hγ_cd : ContDiffAt ℝ 2 γ 0 := by
    rw [hγ_fun]; exact (Real.contDiff_cos.contDiffAt.smul contDiffAt_const).add
      (Real.contDiff_sin.contDiffAt.smul contDiffAt_const)
  have hγ0 : γ 0 = P 3 := by
    ext i; fin_cases i <;> simp [γ, P, unitCircleSample_def, unitCircleRatPt_def]
  have hγd : deriv γ 0 = WithLp.toLp 2 ![0, 1] := by
    have hd : HasDerivAt γ ((0 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (1 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 := by
      rw [hγ_fun]
      exact ((by simpa using Real.hasDerivAt_cos 0 : HasDerivAt Real.cos 0 0).smul_const _).fun_add
        ((by simpa using Real.hasDerivAt_sin 0 : HasDerivAt Real.sin 1 0).smul_const _)
    rw [hd.deriv]; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hγ' : deriv γ 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0; simp [hγd] at h1
  have hγOn : ∀ᶠ t in 𝓝 (0 : ℝ),
      EuclideanGeometry.IsOnConic unitCircleMatrix (EuclideanGeometry.affineToProj (γ t)) :=
    Filter.Eventually.of_forall fun θ ↦ by
      rw [EuclideanGeometry.isOnConic_iff]
      simp only [unitCircleMatrix, γ, EuclideanGeometry.affineToProj_def, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; linear_combination Real.cos_sq_add_sin_sq θ
  have hOrientL : ⟪deriv γ 0, projLineMeet r2 r3 - P 3⟫_ℝ < 0 := by
    rw [hQ2, hγd, ← hγ0, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [γ, dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]; norm_num
  have hOrientR : 0 < ⟪deriv γ 0, projLineMeet r3 r4 - P 3⟫_ℝ := by
    rw [hQ3, hγd, ← hγ0, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [γ, dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]; norm_num
  have hκγ : EuclideanGeometry.planarSignedCurvature γ 0 = 1 := by
    rw [show γ = fun s ↦ WithLp.toLp 2 ![1 * Real.cos s, 1 * Real.sin s] from funext fun s ↦ by
      ext i; fin_cases i <;> simp [γ]]
    simpa using EuclideanGeometry.planarSignedCurvature_circle (R := 1) zero_lt_one 0
  exact ⟨inGeneralPosition_of_isOnConic hMsym hMdet hP hOn, hSq,
    (conicCurvLeft_eq_planarSignedCurvature_of_isOnConic hMsym hMdet hP hOn hTri hr23
      hγ_cd hγ0 hγ' hγOn hOrientL).trans hκγ,
    (conicCurvRight_eq_planarSignedCurvature_of_isOnConic hMsym hMdet hP hOn hTri hr34
      hγ_cd hγ0 hγ' hγOn hOrientR).trans hκγ,
    conicCurv_eq_planarSignedCurvature_of_isOnConic hMsym hMdet hP hOn hTri hr23 hr34
      hγ_cd hγ0 hγ' hγOn hOrientL hOrientR, hκγ⟩

/-- **Concrete unit-circle precision witness for `conicCurv`**: seven rational Pythagorean points
on `x^2 + y^2 = 1` are in general position and satisfy `conicCurv P = 1 =
planarSignedCurvature (fun θ ↦ ![cos θ, sin θ]) 0`. -/
theorem conicCurv_unitCircle_witness :
    let P := unitCircleSample
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
    InGeneralPosition P ∧ (∀ k : Fin 7, P k 0 ^ 2 + P k 1 ^ 2 = 1) ∧
      conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) =
        EuclideanGeometry.planarSignedCurvature γ 0 ∧
      conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) = 1 := by
  obtain ⟨hGen, hSq, _, _, hC, hκ⟩ := unitCircleSample_setup; exact ⟨hGen, hSq, hC, hC.trans hκ⟩

/-- **Erratum counterexample**: on the same seven rational points in general position on
`x^2 + y^2 = 1`, the literal source formula `conicCurvLiteral` evaluates to `0` instead of the
exact unit-circle curvature `1`. -/
theorem conicCurvLiteral_unitCircle_counterexample :
    let P := unitCircleSample
    InGeneralPosition P ∧ (∀ k : Fin 7, P k 0 ^ 2 + P k 1 ^ 2 = 1) ∧
      conicCurvLiteral (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) = 0 ∧
      conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) = 1 := by
  obtain ⟨hGen, hSq, hL, hR, hC, hκ⟩ := unitCircleSample_setup
  refine ⟨hGen, hSq, ?_, hC.trans hκ⟩
  rw [conicCurvLiteral_def, conicCurvLiteralGivenTangents_def, conicCurvRightLiteral_eq_neg,
    hL, hR]; norm_num

end ConicCurvAlgorithm

end Papers.arxiv_2503_20938
