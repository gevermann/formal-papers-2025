module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold and Jaewoo Park,
   "Snell meets Fagnano. Path optimization through an imperfect mirror.", arXiv:2512.02236,
   https://arxiv.org/abs/2512.02236. Original paper copyright (c) 2025 Maxim Arnold and
   Jaewoo Park, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02236.TripolarBarycentric

import PaperLib.Geometry.Euclidean.AnnulusTrilateration
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Algebraic Bridge to Snell--Fagnano Ceva Weights and Tripolar Counterexamples

Algebraic identities connecting the repaired tripolar-to-barycentric conversion formulas
(`Papers.arxiv-2512.02236.TripolarBarycentric`) to the Snell--Fagnano Ceva weights
$u_A = T\tilde{S}_A + \tilde{T}S_A$ and $v_A = T\tilde{S}_A - \tilde{T}S_A$, together with explicit
planar Euclidean counterexamples witnessing the statement and proof discrepancies in the Appendix
tripolar conversion theorem.

## Main declarations

* **Snell--Fagnano Ceva weights and algebraic bridge**:
  - `EuclideanGeometry.snellUA`, `EuclideanGeometry.snellUB`, `EuclideanGeometry.snellUC`,
    `EuclideanGeometry.snellVA`, `EuclideanGeometry.snellVB`, `EuclideanGeometry.snellVC`:
    interior and exterior Snell--Fagnano Ceva weights $u_A, u_B, u_C$ and $v_A, v_B, v_C$.
  - `EuclideanGeometry.snellU_pair_prod_sum`, `EuclideanGeometry.snellU_sq_weighted_sum`,
    `EuclideanGeometry.tripolarCoordA_sMinusSq_eq_snellU`,
    `EuclideanGeometry.tripolarCoordB_sMinusSq_eq_snellU`,
    `EuclideanGeometry.tripolarCoordC_sMinusSq_eq_snellU`: weight-sum identities and exact
    identification of the $s_-^2$ barycentric coordinates with $(a^2 u_A : b^2 u_B : c^2 u_C)$.
  - `EuclideanGeometry.snellV_pair_prod_sum`, `EuclideanGeometry.snellV_sq_weighted_sum`,
    `EuclideanGeometry.tripolarCoordA_sPlusSq_eq_snellV`,
    `EuclideanGeometry.tripolarCoordB_sPlusSq_eq_snellV`,
    `EuclideanGeometry.tripolarCoordC_sPlusSq_eq_snellV`: companion identities at $s_+^2$.
* **Erratum witnesses for the tripolar theorem**:
  - `EuclideanGeometry.thmTripolar_paper_formula_counterexample`,
    `EuclideanGeometry.thmTripolar_abc_ge_counterexample`.

## Source correspondence

* `OBSOLETE.tex` (compiled Appendix, lines 922--1046):
  - Algebraic bridge from `\label{eqn: tripolar}` to `\label{lm:construction}` / `\label{th:main}`:
    `snellUA`, `snellUB`, `snellUC`, `snellU_pair_prod_sum`, `snellU_sq_weighted_sum`,
    `tripolarCoordA_sMinusSq_eq_snellU`, and companions.
  - `\label{thm: tripolar}` / `\label{eqn: tripolar}` discrepancy witnesses:
    `thmTripolar_paper_formula_counterexample`, `thmTripolar_abc_ge_counterexample`.

## Formalization Notes

* `\label{thm: tripolar}` / `\label{eqn: tripolar}`: reverses the sign and scaling of $F$,
  uses $16[\triangle]$ instead of $16[\triangle]^2$ in the denominator, mixes half-Conway
  $S_a, S_b, S_c$ with full $2 a^2 X^2$ terms, and asserts $(abc)^2 \ge 16[\triangle]
  [\tilde{\triangle}]$; witnessed by `thmTripolar_paper_formula_counterexample` and
  `thmTripolar_abc_ge_counterexample`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

section SnellAlgebraicBridge

/-- First Snell--Fagnano Ceva weight $u_A = T\,\tilde{S}_A + \tilde{T}\,S_A$. -/
def snellUA (a b c lamA lamB lamC T Tt : ℝ) : ℝ :=
  T * conwaySA (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySA a b c
/-- Definitional function-level unfolding of `EuclideanGeometry.snellUA`. -/
theorem snellUA_def :
    snellUA = fun a b c lamA lamB lamC T Tt ↦
      T * conwaySA (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySA a b c := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.snellUA`. -/
@[simp, grind =] theorem snellUA_apply (a b c lamA lamB lamC T Tt : ℝ) :
    snellUA a b c lamA lamB lamC T Tt =
      T * conwaySA (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySA a b c := by rfl

/-- Second Snell--Fagnano Ceva weight $u_B = T\,\tilde{S}_B + \tilde{T}\,S_B$. -/
def snellUB (a b c lamA lamB lamC T Tt : ℝ) : ℝ :=
  T * conwaySB (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySB a b c
/-- Definitional function-level unfolding of `EuclideanGeometry.snellUB`. -/
theorem snellUB_def :
    snellUB = fun a b c lamA lamB lamC T Tt ↦
      T * conwaySB (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySB a b c := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.snellUB`. -/
@[simp, grind =] theorem snellUB_apply (a b c lamA lamB lamC T Tt : ℝ) :
    snellUB a b c lamA lamB lamC T Tt =
      T * conwaySB (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySB a b c := by rfl

/-- Third Snell--Fagnano Ceva weight $u_C = T\,\tilde{S}_C + \tilde{T}\,S_C$. -/
def snellUC (a b c lamA lamB lamC T Tt : ℝ) : ℝ :=
  T * conwaySC (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySC a b c
/-- Definitional function-level unfolding of `EuclideanGeometry.snellUC`. -/
theorem snellUC_def :
    snellUC = fun a b c lamA lamB lamC T Tt ↦
      T * conwaySC (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySC a b c := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.snellUC`. -/
@[simp, grind =] theorem snellUC_apply (a b c lamA lamB lamC T Tt : ℝ) :
    snellUC a b c lamA lamB lamC T Tt =
      T * conwaySC (lamA * a) (lamB * b) (lamC * c) + Tt * conwaySC a b c := by rfl

/-- First exterior Snell--Fagnano weight $v_A = T\,\tilde{S}_A - \tilde{T}\,S_A$. -/
def snellVA (a b c lamA lamB lamC T Tt : ℝ) : ℝ :=
  T * conwaySA (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySA a b c
/-- Definitional function-level unfolding of `EuclideanGeometry.snellVA`. -/
theorem snellVA_def :
    snellVA = fun a b c lamA lamB lamC T Tt ↦
      T * conwaySA (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySA a b c := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.snellVA`. -/
@[simp, grind =] theorem snellVA_apply (a b c lamA lamB lamC T Tt : ℝ) :
    snellVA a b c lamA lamB lamC T Tt =
      T * conwaySA (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySA a b c := by rfl

/-- Second exterior Snell--Fagnano weight $v_B = T\,\tilde{S}_B - \tilde{T}\,S_B$. -/
def snellVB (a b c lamA lamB lamC T Tt : ℝ) : ℝ :=
  T * conwaySB (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySB a b c
/-- Definitional function-level unfolding of `EuclideanGeometry.snellVB`. -/
theorem snellVB_def :
    snellVB = fun a b c lamA lamB lamC T Tt ↦
      T * conwaySB (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySB a b c := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.snellVB`. -/
@[simp, grind =] theorem snellVB_apply (a b c lamA lamB lamC T Tt : ℝ) :
    snellVB a b c lamA lamB lamC T Tt =
      T * conwaySB (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySB a b c := by rfl

/-- Third exterior Snell--Fagnano weight $v_C = T\,\tilde{S}_C - \tilde{T}\,S_C$. -/
def snellVC (a b c lamA lamB lamC T Tt : ℝ) : ℝ :=
  T * conwaySC (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySC a b c
/-- Definitional function-level unfolding of `EuclideanGeometry.snellVC`. -/
theorem snellVC_def :
    snellVC = fun a b c lamA lamB lamC T Tt ↦
      T * conwaySC (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySC a b c := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.snellVC`. -/
@[simp, grind =] theorem snellVC_apply (a b c lamA lamB lamC T Tt : ℝ) :
    snellVC a b c lamA lamB lamC T Tt =
      T * conwaySC (lamA * a) (lamB * b) (lamC * c) - Tt * conwaySC a b c := by rfl

/-- Pairwise product sum of `(snellUA, snellUB, snellUC)`, equal to the total weight sum of the
Snell--Fagnano point $F$: $u_B u_C + u_C u_A + u_A u_B = 4 T \tilde{T} (M + 8 T \tilde{T})$. -/
theorem snellU_pair_prod_sum {a b c lamA lamB lamC T Tt : ℝ}
    (hT : 16 * T ^ 2 = heronPoly16 a b c)
    (hTt : 16 * Tt ^ 2 = heronPoly16 (lamA * a) (lamB * b) (lamC * c)) :
    snellUB a b c lamA lamB lamC T Tt * snellUC a b c lamA lamB lamC T Tt +
      snellUC a b c lamA lamB lamC T Tt * snellUA a b c lamA lamB lamC T Tt +
      snellUA a b c lamA lamB lamC T Tt * snellUB a b c lamA lamB lamC T Tt =
      4 * T * Tt * (tripolarM a b c lamA lamB lamC + 8 * T * Tt) := by
  simp only [snellUA_apply, snellUB_apply, snellUC_apply, tripolarM_apply,
    heronPoly16_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply] at hT hTt ⊢
  linear_combination -T ^ 2 * hTt - Tt ^ 2 * hT

/-- Weighted sum of `(a^2 * u_A, b^2 * u_B, c^2 * u_C)` for the isogonal conjugate $F^*$:
$a^2 u_A + b^2 u_B + c^2 u_C = 2 T (M + 8 T \tilde{T})$. -/
theorem snellU_sq_weighted_sum {a b c lamA lamB lamC T Tt : ℝ}
    (hT : 16 * T ^ 2 = heronPoly16 a b c) :
    a ^ 2 * snellUA a b c lamA lamB lamC T Tt +
      b ^ 2 * snellUB a b c lamA lamB lamC T Tt +
      c ^ 2 * snellUC a b c lamA lamB lamC T Tt =
      2 * T * (tripolarM a b c lamA lamB lamC + 8 * T * Tt) := by
  simp only [snellUA_apply, snellUB_apply, snellUC_apply, tripolarM_apply,
    heronPoly16_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply] at hT ⊢
  linear_combination -Tt * hT

private lemma snellU_bridge_polyA {a b c lamA lamB lamC T Tt : ℝ}
    (hT : 16 * T ^ 2 = heronPoly16 a b c) :
    2 * T * ((conwaySC a b c * lamB ^ 2 + conwaySB a b c * lamC ^ 2 - 2 * a ^ 2 * lamA ^ 2) *
        (a * b * c) ^ 2 +
      a ^ 2 * conwaySA a b c * (tripolarM a b c lamA lamB lamC + 8 * T * Tt)) =
    (a ^ 2 * snellUA a b c lamA lamB lamC T Tt) * (16 * T ^ 2) := by
  simp only [snellUA_apply, tripolarM_apply, heronPoly16_apply,
    conwaySA_apply, conwaySB_apply, conwaySC_apply] at hT ⊢
  linear_combination -T * a ^ 2 * ((lamB * b) ^ 2 + (lamC * c) ^ 2 - (lamA * a) ^ 2) * hT

private lemma snellU_bridge_polyB {a b c lamA lamB lamC T Tt : ℝ}
    (hT : 16 * T ^ 2 = heronPoly16 a b c) :
    2 * T * ((conwaySA a b c * lamC ^ 2 + conwaySC a b c * lamA ^ 2 - 2 * b ^ 2 * lamB ^ 2) *
        (a * b * c) ^ 2 +
      b ^ 2 * conwaySB a b c * (tripolarM a b c lamA lamB lamC + 8 * T * Tt)) =
    (b ^ 2 * snellUB a b c lamA lamB lamC T Tt) * (16 * T ^ 2) := by
  simp only [snellUB_apply, tripolarM_apply, heronPoly16_apply,
    conwaySA_apply, conwaySB_apply, conwaySC_apply] at hT ⊢
  linear_combination -T * b ^ 2 * ((lamC * c) ^ 2 + (lamA * a) ^ 2 - (lamB * b) ^ 2) * hT

private lemma snellU_bridge_polyC {a b c lamA lamB lamC T Tt : ℝ}
    (hT : 16 * T ^ 2 = heronPoly16 a b c) :
    2 * T * ((conwaySB a b c * lamA ^ 2 + conwaySA a b c * lamB ^ 2 - 2 * c ^ 2 * lamC ^ 2) *
        (a * b * c) ^ 2 +
      c ^ 2 * conwaySC a b c * (tripolarM a b c lamA lamB lamC + 8 * T * Tt)) =
    (c ^ 2 * snellUC a b c lamA lamB lamC T Tt) * (16 * T ^ 2) := by
  simp only [snellUC_apply, tripolarM_apply, heronPoly16_apply,
    conwaySA_apply, conwaySB_apply, conwaySC_apply] at hT ⊢
  linear_combination -T * c ^ 2 * ((lamA * a) ^ 2 + (lamB * b) ^ 2 - (lamC * c) ^ 2) * hT

private lemma tripolarCoord_sMinusSq_div_aux {a b c num1 num2 c0 D T : ℝ}
    (hT : T ≠ 0) (hD : D ≠ 0)
    (hpoly : 2 * T * (num1 * (a * b * c) ^ 2 + c0 * D) = num2 * (16 * T ^ 2)) :
    (num1 * ((a * b * c) ^ 2 / D) + c0) / (16 * T ^ 2) = num2 / (2 * T * D) := by
  have h16 : 16 * T ^ 2 ≠ 0 := by positivity
  have h2TD : 2 * T * D ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hT) hD
  rw [div_eq_div_iff h16 h2TD]
  have hclean : (num1 * ((a * b * c) ^ 2 / D) + c0) * (2 * T * D) =
      2 * T * (num1 * (a * b * c) ^ 2 + c0 * D) := by
    field_simp [hD]
  rw [hclean, hpoly]

/-- Exact bridge for the first normalized barycentric coordinate at $s_-^2$:
`tripolarCoordA` equals `(a^2 * u_A) / (a^2 * u_A + b^2 * u_B + c^2 * u_C)`. -/
theorem tripolarCoordA_sMinusSq_eq_snellU {a b c lamA lamB lamC T Tt : ℝ}
    (hT : T ≠ 0) (harea : 16 * T ^ 2 = heronPoly16 a b c)
    (hden : tripolarM a b c lamA lamB lamC + 8 * T * Tt ≠ 0) :
    tripolarCoordA a b c lamA lamB lamC T
        (tripolarScaleSqMinus a b c lamA lamB lamC T Tt) =
      (a ^ 2 * snellUA a b c lamA lamB lamC T Tt) /
        (a ^ 2 * snellUA a b c lamA lamB lamC T Tt +
          b ^ 2 * snellUB a b c lamA lamB lamC T Tt +
          c ^ 2 * snellUC a b c lamA lamB lamC T Tt) := by
  rw [snellU_sq_weighted_sum harea, tripolarCoordA_apply, tripolarScaleSqMinus_apply]
  exact tripolarCoord_sMinusSq_div_aux hT hden (snellU_bridge_polyA harea)

/-- Exact bridge for the second normalized barycentric coordinate at $s_-^2$:
`tripolarCoordB` equals `(b^2 * u_B) / (a^2 * u_A + b^2 * u_B + c^2 * u_C)`. -/
theorem tripolarCoordB_sMinusSq_eq_snellU {a b c lamA lamB lamC T Tt : ℝ}
    (hT : T ≠ 0) (harea : 16 * T ^ 2 = heronPoly16 a b c)
    (hden : tripolarM a b c lamA lamB lamC + 8 * T * Tt ≠ 0) :
    tripolarCoordB a b c lamA lamB lamC T
        (tripolarScaleSqMinus a b c lamA lamB lamC T Tt) =
      (b ^ 2 * snellUB a b c lamA lamB lamC T Tt) /
        (a ^ 2 * snellUA a b c lamA lamB lamC T Tt +
          b ^ 2 * snellUB a b c lamA lamB lamC T Tt +
          c ^ 2 * snellUC a b c lamA lamB lamC T Tt) := by
  rw [snellU_sq_weighted_sum harea, tripolarCoordB_apply, tripolarScaleSqMinus_apply]
  exact tripolarCoord_sMinusSq_div_aux hT hden (snellU_bridge_polyB harea)

/-- Exact bridge for the third normalized barycentric coordinate at $s_-^2$:
`tripolarCoordC` equals `(c^2 * u_C) / (a^2 * u_A + b^2 * u_B + c^2 * u_C)`. -/
theorem tripolarCoordC_sMinusSq_eq_snellU {a b c lamA lamB lamC T Tt : ℝ}
    (hT : T ≠ 0) (harea : 16 * T ^ 2 = heronPoly16 a b c)
    (hden : tripolarM a b c lamA lamB lamC + 8 * T * Tt ≠ 0) :
    tripolarCoordC a b c lamA lamB lamC T
        (tripolarScaleSqMinus a b c lamA lamB lamC T Tt) =
      (c ^ 2 * snellUC a b c lamA lamB lamC T Tt) /
        (a ^ 2 * snellUA a b c lamA lamB lamC T Tt +
          b ^ 2 * snellUB a b c lamA lamB lamC T Tt +
          c ^ 2 * snellUC a b c lamA lamB lamC T Tt) := by
  rw [snellU_sq_weighted_sum harea, tripolarCoordC_apply, tripolarScaleSqMinus_apply]
  exact tripolarCoord_sMinusSq_div_aux hT hden (snellU_bridge_polyC harea)

/-- Pairwise product sum of `(snellVA, snellVB, snellVC)`:
$v_B v_C + v_C v_A + v_A v_B = -4 T \tilde{T} (M - 8 T \tilde{T})$. -/
theorem snellV_pair_prod_sum {a b c lamA lamB lamC T Tt : ℝ}
    (hT : 16 * T ^ 2 = heronPoly16 a b c)
    (hTt : 16 * Tt ^ 2 = heronPoly16 (lamA * a) (lamB * b) (lamC * c)) :
    snellVB a b c lamA lamB lamC T Tt * snellVC a b c lamA lamB lamC T Tt +
      snellVC a b c lamA lamB lamC T Tt * snellVA a b c lamA lamB lamC T Tt +
      snellVA a b c lamA lamB lamC T Tt * snellVB a b c lamA lamB lamC T Tt =
      -(4 * T * Tt * (tripolarM a b c lamA lamB lamC - 8 * T * Tt)) := by
  have h := snellU_pair_prod_sum (Tt := -Tt) hT (by simpa only [neg_sq] using hTt)
  simp only [snellUA_apply, snellUB_apply, snellUC_apply,
    snellVA_apply, snellVB_apply, snellVC_apply] at h ⊢
  linarith

/-- Weighted sum of `(a^2 * v_A, b^2 * v_B, c^2 * v_C)`:
$a^2 v_A + b^2 v_B + c^2 v_C = 2 T (M - 8 T \tilde{T})$. -/
theorem snellV_sq_weighted_sum {a b c lamA lamB lamC T Tt : ℝ}
    (hT : 16 * T ^ 2 = heronPoly16 a b c) :
    a ^ 2 * snellVA a b c lamA lamB lamC T Tt +
      b ^ 2 * snellVB a b c lamA lamB lamC T Tt +
      c ^ 2 * snellVC a b c lamA lamB lamC T Tt =
      2 * T * (tripolarM a b c lamA lamB lamC - 8 * T * Tt) := by
  have h := snellU_sq_weighted_sum (lamA := lamA) (lamB := lamB) (lamC := lamC) (Tt := -Tt) hT
  simp only [snellUA_apply, snellUB_apply, snellUC_apply,
    snellVA_apply, snellVB_apply, snellVC_apply] at h ⊢
  linarith

/-- Exact bridge for the first normalized barycentric coordinate at $s_+^2$:
`tripolarCoordA` equals `(a^2 * v_A) / (a^2 * v_A + b^2 * v_B + c^2 * v_C)`. -/
theorem tripolarCoordA_sPlusSq_eq_snellV {a b c lamA lamB lamC T Tt : ℝ}
    (hT : T ≠ 0) (harea : 16 * T ^ 2 = heronPoly16 a b c)
    (hden : tripolarM a b c lamA lamB lamC - 8 * T * Tt ≠ 0) :
    tripolarCoordA a b c lamA lamB lamC T
        (tripolarScaleSqPlus a b c lamA lamB lamC T Tt) =
      (a ^ 2 * snellVA a b c lamA lamB lamC T Tt) /
        (a ^ 2 * snellVA a b c lamA lamB lamC T Tt +
          b ^ 2 * snellVB a b c lamA lamB lamC T Tt +
          c ^ 2 * snellVC a b c lamA lamB lamC T Tt) := by
  have hden' : tripolarM a b c lamA lamB lamC + 8 * T * (-Tt) ≠ 0 := by
    simpa only [mul_neg, ← sub_eq_add_neg] using hden
  have h := tripolarCoordA_sMinusSq_eq_snellU hT harea hden'
  simpa only [tripolarScaleSqMinus_apply, tripolarScaleSqPlus_apply, snellUA_apply, snellUB_apply,
    snellUC_apply, snellVA_apply, snellVB_apply, snellVC_apply, mul_neg, neg_mul,
    ← sub_eq_add_neg] using h

/-- Exact bridge for the second normalized barycentric coordinate at $s_+^2$:
`tripolarCoordB` equals `(b^2 * v_B) / (a^2 * v_A + b^2 * v_B + c^2 * v_C)`. -/
theorem tripolarCoordB_sPlusSq_eq_snellV {a b c lamA lamB lamC T Tt : ℝ}
    (hT : T ≠ 0) (harea : 16 * T ^ 2 = heronPoly16 a b c)
    (hden : tripolarM a b c lamA lamB lamC - 8 * T * Tt ≠ 0) :
    tripolarCoordB a b c lamA lamB lamC T
        (tripolarScaleSqPlus a b c lamA lamB lamC T Tt) =
      (b ^ 2 * snellVB a b c lamA lamB lamC T Tt) /
        (a ^ 2 * snellVA a b c lamA lamB lamC T Tt +
          b ^ 2 * snellVB a b c lamA lamB lamC T Tt +
          c ^ 2 * snellVC a b c lamA lamB lamC T Tt) := by
  have hden' : tripolarM a b c lamA lamB lamC + 8 * T * (-Tt) ≠ 0 := by
    simpa only [mul_neg, ← sub_eq_add_neg] using hden
  have h := tripolarCoordB_sMinusSq_eq_snellU hT harea hden'
  simpa only [tripolarScaleSqMinus_apply, tripolarScaleSqPlus_apply, snellUA_apply, snellUB_apply,
    snellUC_apply, snellVA_apply, snellVB_apply, snellVC_apply, mul_neg, neg_mul,
    ← sub_eq_add_neg] using h

/-- Exact bridge for the third normalized barycentric coordinate at $s_+^2$:
`tripolarCoordC` equals `(c^2 * v_C) / (a^2 * v_A + b^2 * v_B + c^2 * v_C)`. -/
theorem tripolarCoordC_sPlusSq_eq_snellV {a b c lamA lamB lamC T Tt : ℝ}
    (hT : T ≠ 0) (harea : 16 * T ^ 2 = heronPoly16 a b c)
    (hden : tripolarM a b c lamA lamB lamC - 8 * T * Tt ≠ 0) :
    tripolarCoordC a b c lamA lamB lamC T
        (tripolarScaleSqPlus a b c lamA lamB lamC T Tt) =
      (c ^ 2 * snellVC a b c lamA lamB lamC T Tt) /
        (a ^ 2 * snellVA a b c lamA lamB lamC T Tt +
          b ^ 2 * snellVB a b c lamA lamB lamC T Tt +
          c ^ 2 * snellVC a b c lamA lamB lamC T Tt) := by
  have hden' : tripolarM a b c lamA lamB lamC + 8 * T * (-Tt) ≠ 0 := by
    simpa only [mul_neg, ← sub_eq_add_neg] using hden
  have h := tripolarCoordC_sMinusSq_eq_snellU hT harea hden'
  simpa only [tripolarScaleSqMinus_apply, tripolarScaleSqPlus_apply, snellUA_apply, snellUB_apply,
    snellUC_apply, snellVA_apply, snellVB_apply, snellVC_apply, mul_neg, neg_mul,
    ← sub_eq_add_neg] using h

end SnellAlgebraicBridge

section ErratumFiveCounterexamples

private lemma planar_dist_sq_eval (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Counterexample witnessing the sign, scaling, and denominator discrepancies in the source
tripolar conversion theorem (`\label{thm: tripolar}` / `\label{eqn: tripolar}`):
on the non-degenerate triangle $A = (0, 4)$, $B = (-3, 0)$, $C = (3, 0)$ (sides $(6, 5, 5)$,
area $12$) with tripolar parameters $(X, Y, Z) = (4, 3, 3)$ ($\widetilde{\mathrm{area}} = 108$),
$P = (0, 0)$ realizes $(X : Y : Z)$ with $s = 1$, yet the literal source expression for $F$
equals $-5940 < 0$ (making both literal $s^2$ roots strictly negative), the literal
$16[\triangle]$ denominator fails normalized sum $1$ (both with half-Conway and full-Conway
numerators), and for the second intersection $P' = (0, -72/7)$ ($s_+ = 25/7$) the true
normalized barycentric weights are $(-18/7, 25/14, 25/14)$, matching `tripolarCoordA/B/C`. -/
theorem thmTripolar_paper_formula_counterexample :
    ∃ (A B C P P' : EuclideanSpace ℝ (Fin 2)) (X Y Z area areaTilde : ℝ)
      (hABC : AffineIndependent ℝ ![A, B, C]),
      A = !₂[0, 4] ∧ B = !₂[-3, 0] ∧ C = !₂[3, 0] ∧
      P = !₂[0, 0] ∧ P' = !₂[0, -72 / 7] ∧
      X = 4 ∧ Y = 3 ∧ Z = 3 ∧ area = 12 ∧ areaTilde = 108 ∧
      (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).volume = area ∧
      16 * areaTilde ^ 2 =
        heronPoly16 (X * dist B C) (Y * dist C A) (Z * dist A B) ∧
      dist P A = 1 * X ∧ dist P B = 1 * Y ∧ dist P C = 1 * Z ∧
      (X ^ 2 * halfConwaySA (X * dist B C) (Y * dist C A) (Z * dist A B) +
          Y ^ 2 * halfConwaySB (X * dist B C) (Y * dist C A) (Z * dist A B) +
          Z ^ 2 * halfConwaySC (X * dist B C) (Y * dist C A) (Z * dist A B)) -
        (dist B C ^ 2 * Y ^ 2 * Z ^ 2 + X ^ 2 * dist C A ^ 2 * Z ^ 2 +
          X ^ 2 * Y ^ 2 * dist A B ^ 2) = -5940 ∧
      ((dist B C * dist C A * dist A B) ^ 2 + 16 * area * areaTilde) /
        (2 * ((X ^ 2 * halfConwaySA (X * dist B C) (Y * dist C A) (Z * dist A B) +
            Y ^ 2 * halfConwaySB (X * dist B C) (Y * dist C A) (Z * dist A B) +
            Z ^ 2 * halfConwaySC (X * dist B C) (Y * dist C A) (Z * dist A B)) -
          (dist B C ^ 2 * Y ^ 2 * Z ^ 2 + X ^ 2 * dist C A ^ 2 * Z ^ 2 +
            X ^ 2 * Y ^ 2 * dist A B ^ 2))) < 0 ∧
      ((dist B C * dist C A * dist A B) ^ 2 - 16 * area * areaTilde) /
        (2 * ((X ^ 2 * halfConwaySA (X * dist B C) (Y * dist C A) (Z * dist A B) +
            Y ^ 2 * halfConwaySB (X * dist B C) (Y * dist C A) (Z * dist A B) +
            Z ^ 2 * halfConwaySC (X * dist B C) (Y * dist C A) (Z * dist A B)) -
          (dist B C ^ 2 * Y ^ 2 * Z ^ 2 + X ^ 2 * dist C A ^ 2 * Z ^ 2 +
            X ^ 2 * Y ^ 2 * dist A B ^ 2))) < 0 ∧
      (∀ sSq : ℝ,
        ((conwaySC (dist B C) (dist C A) (dist A B) * Y ^ 2 +
            conwaySB (dist B C) (dist C A) (dist A B) * Z ^ 2 -
            2 * dist B C ^ 2 * X ^ 2) * sSq +
          dist B C ^ 2 * conwaySA (dist B C) (dist C A) (dist A B)) / (16 * area) +
        ((conwaySA (dist B C) (dist C A) (dist A B) * Z ^ 2 +
            conwaySC (dist B C) (dist C A) (dist A B) * X ^ 2 -
            2 * dist C A ^ 2 * Y ^ 2) * sSq +
          dist C A ^ 2 * conwaySB (dist B C) (dist C A) (dist A B)) / (16 * area) +
        ((conwaySB (dist B C) (dist C A) (dist A B) * X ^ 2 +
            conwaySA (dist B C) (dist C A) (dist A B) * Y ^ 2 -
            2 * dist A B ^ 2 * Z ^ 2) * sSq +
          dist A B ^ 2 * conwaySC (dist B C) (dist C A) (dist A B)) / (16 * area) ≠ 1) ∧
      ((halfConwaySC (dist B C) (dist C A) (dist A B) * Y ^ 2 +
          halfConwaySB (dist B C) (dist C A) (dist A B) * Z ^ 2 -
          2 * dist B C ^ 2 * X ^ 2) * 1 +
        dist B C ^ 2 * halfConwaySA (dist B C) (dist C A) (dist A B)) / (16 * area) +
      ((halfConwaySA (dist B C) (dist C A) (dist A B) * Z ^ 2 +
          halfConwaySC (dist B C) (dist C A) (dist A B) * X ^ 2 -
          2 * dist C A ^ 2 * Y ^ 2) * 1 +
        dist C A ^ 2 * halfConwaySB (dist B C) (dist C A) (dist A B)) / (16 * area) +
      ((halfConwaySB (dist B C) (dist C A) (dist A B) * X ^ 2 +
          halfConwaySA (dist B C) (dist C A) (dist A B) * Y ^ 2 -
          2 * dist A B ^ 2 * Z ^ 2) * 1 +
        dist A B ^ 2 * halfConwaySC (dist B C) (dist C A) (dist A B)) / (16 * area) ≠ 1 ∧
      dist P' A = (25 / 7) * X ∧ dist P' B = (25 / 7) * Y ∧ dist P' C = (25 / 7) * Z ∧
      baryPoint A B C (-18 / 7) (25 / 14) (25 / 14) = P' ∧
      tripolarCoordA (dist B C) (dist C A) (dist A B) X Y Z area ((25 / 7) ^ 2) = -18 / 7 ∧
      tripolarCoordB (dist B C) (dist C A) (dist A B) X Y Z area ((25 / 7) ^ 2) = 25 / 14 ∧
      tripolarCoordC (dist B C) (dist C A) (dist A B) X Y Z area ((25 / 7) ^ 2) = 25 / 14 := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[-3, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let P : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let P' : EuclideanSpace ℝ (Fin 2) := !₂[0, -72 / 7]
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]
    norm_num [A, B, C]
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![A, B, C], hABC⟩
  have ha : dist B C = 6 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [B, C]
  have hb : dist C A = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [C, A]
  have hc : dist A B = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [A, B]
  have hvol : T.volume = 12 := by
    have hh := heronPoly16_eq_sixteen_mul_volume_sq T
    change heronPoly16 (dist B C) (dist C A) (dist A B) = 16 * T.volume ^ 2 at hh
    rw [ha, hb, hc, heronPoly16_apply] at hh
    have hpos : 0 < T.volume := T.volume_pos
    nlinarith
  have hPA : dist P A = 1 * 4 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P, A]
  have hPB : dist P B = 1 * 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P, B]
  have hPC : dist P C = 1 * 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P, C]
  have hP'A : dist P' A = (25 / 7) * 4 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P', A]
  have hP'B : dist P' B = (25 / 7) * 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P', B]
  have hP'C : dist P' C = (25 / 7) * 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P', C]
  have hP'_bary : baryPoint A B C (-18 / 7) (25 / 14) (25 / 14) = P' := by
    rw [baryPoint_eq_linear_combination A B C (by norm_num)]
    ext i; fin_cases i <;> norm_num [A, B, C, P']
  refine ⟨A, B, C, P, P', 4, 3, 3, 12, 108, hABC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, hvol, ?_, hPA, hPB, hPC, ?_, ?_, ?_, ?_, ?_, hP'A, hP'B, hP'C, hP'_bary,
    ?_, ?_, ?_⟩
  · rw [ha, hb, hc, heronPoly16_apply]; norm_num
  · simp only [halfConwaySA_apply, halfConwaySB_apply, halfConwaySC_apply,
      conwaySA_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc]
    norm_num
  · simp only [halfConwaySA_apply, halfConwaySB_apply, halfConwaySC_apply,
      conwaySA_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc]
    norm_num
  · simp only [halfConwaySA_apply, halfConwaySB_apply, halfConwaySC_apply,
      conwaySA_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc]
    norm_num
  · intro sSq
    simp only [conwaySA_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc]
    ring_nf
    norm_num
  · simp only [halfConwaySA_apply, halfConwaySB_apply, halfConwaySC_apply,
      conwaySA_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc]
    norm_num
  · simp only [tripolarCoordA_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc]
    norm_num
  · simp only [tripolarCoordB_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc]
    norm_num
  · simp only [tripolarCoordC_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc]
    norm_num

/-- Counterexample refuting the inequality $(a b c)^2 \ge 16[\triangle][\tilde{\triangle}]$
claimed in the proof of `\label{thm: tripolar}` (`OBSOLETE.tex`, line 1044):
on the non-degenerate triangle $A = (0, 4)$, $B = (-3, 0)$, $C = (3, 0)$ (sides $(6, 5, 5)$,
area $12$) with homogeneous tripolar weights $(X, Y, Z) = (8, 6, 6)$ realized at $P = (0, 0)$
with $s = 1/2$, we have $\widetilde{\mathrm{area}} = 432$ and
$(a b c)^2 = 22500 < 82944 = 16[\triangle][\tilde{\triangle}]$. -/
theorem thmTripolar_abc_ge_counterexample :
    ∃ (A B C P : EuclideanSpace ℝ (Fin 2)) (X Y Z area areaTilde : ℝ)
      (hABC : AffineIndependent ℝ ![A, B, C]),
      A = !₂[0, 4] ∧ B = !₂[-3, 0] ∧ C = !₂[3, 0] ∧ P = !₂[0, 0] ∧
      X = 8 ∧ Y = 6 ∧ Z = 6 ∧ area = 12 ∧ areaTilde = 432 ∧
      (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).volume = area ∧
      16 * areaTilde ^ 2 =
        heronPoly16 (X * dist B C) (Y * dist C A) (Z * dist A B) ∧
      dist P A = (1 / 2) * X ∧ dist P B = (1 / 2) * Y ∧ dist P C = (1 / 2) * Z ∧
      (dist B C * dist C A * dist A B) ^ 2 < 16 * area * areaTilde := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[-3, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let P : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]
    norm_num [A, B, C]
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![A, B, C], hABC⟩
  have ha : dist B C = 6 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [B, C]
  have hb : dist C A = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [C, A]
  have hc : dist A B = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [A, B]
  have hvol : T.volume = 12 := by
    have hh := heronPoly16_eq_sixteen_mul_volume_sq T
    change heronPoly16 (dist B C) (dist C A) (dist A B) = 16 * T.volume ^ 2 at hh
    rw [ha, hb, hc, heronPoly16_apply] at hh
    have hpos : 0 < T.volume := T.volume_pos
    nlinarith
  have hPA : dist P A = (1 / 2) * 8 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P, A]
  have hPB : dist P B = (1 / 2) * 6 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P, B]
  have hPC : dist P C = (1 / 2) * 6 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), planar_dist_sq_eval]; norm_num [P, C]
  refine ⟨A, B, C, P, 8, 6, 6, 12, 432, hABC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hvol, ?_, hPA, hPB, hPC, ?_⟩
  · rw [ha, hb, hc, heronPoly16_apply]; norm_num
  · rw [ha, hb, hc]; norm_num

end ErratumFiveCounterexamples

end Papers.arxiv_2512_02236
