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

public import PaperLib.Geometry.Euclidean.Barycentric
public import PaperLib.Geometry.Euclidean.BarycentricLine
public import Mathlib.Geometry.Euclidean.Volume.Def

import PaperLib.Geometry.Euclidean.AnnulusTrilateration
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Tripolar-to-Barycentric Conversion and Apollonian Intersections

Formalization of the Appendix on tripolar-to-barycentric coordinate conversion from
Maxim Arnold and Jaewoo Park, "Snell meets Fagnano. Path optimization through an imperfect
mirror." (`arXiv:2512.02236`, compiled Appendix of `OBSOLETE.tex`),
including the repaired Apollonian equation, Pedoe's inequality, and both tripolar-to-barycentric
roots together with the converse characterization. (The algebraic bridge to Snell--Fagnano Ceva
weights and the `\label{thm: tripolar}` counterexamples reside in `TripolarBridge`.)

## Main declarations

* **Half-Conway symbols and Apollonian circle locus**:
  - `EuclideanGeometry.halfConwaySA`, `EuclideanGeometry.halfConwaySB`,
    `EuclideanGeometry.halfConwaySC`: half-Conway symbols $S_a = (b^2 + c^2 - a^2) / 2$ etc.
  - `EuclideanGeometry.dist_baryPoint_A_sq`, `EuclideanGeometry.dist_baryPoint_B_sq`,
    `EuclideanGeometry.dist_baryPoint_C_sq`: vertex squared-distance formulas in normalized
    barycentric coordinates.
  - `EuclideanGeometry.dist_baryPoint_div_eq_iff`,
    `EuclideanGeometry.dist_baryPoint_eq_div_mul_iff`: repaired Apollonian circle equation.
  - `EuclideanGeometry.propApollonian_missing_two_counterexample`: counterexample to the
    factor-$2$ omission in the source Apollonian equation.
* **Pedoe's inequality and tripolar-to-barycentric conversion**:
  - `EuclideanGeometry.tripolarM`, `EuclideanGeometry.tripolarF`,
    `EuclideanGeometry.tripolarCoordA`, `EuclideanGeometry.tripolarCoordB`,
    `EuclideanGeometry.tripolarCoordC`, `EuclideanGeometry.tripolarScaleSqMinus`,
    `EuclideanGeometry.tripolarScaleSqPlus`: Pedoe coupling $M$, discriminant $F$,
    repaired barycentric coordinates, and squared scale roots $s_-^2, s_+^2$.
  - `EuclideanGeometry.tripolarF_eq_schur`, `EuclideanGeometry.tripolarF_nonneg`,
    `EuclideanGeometry.tripolarF_pos_iff`, `EuclideanGeometry.tripolarM_sq_sub_eq`,
    `EuclideanGeometry.tripolarM_pos`, `EuclideanGeometry.pedoe_inequality`,
    `EuclideanGeometry.pedoe_inequality_strict`: Schur positivity, Pedoe's inequality, and
    strict inequality off $(X, Y, Z) = (\lambda, \lambda, \lambda)$.
  - `EuclideanGeometry.tripolarCoord_sum_eq_one`,
    `EuclideanGeometry.heronPoly16_eq_sixteen_mul_volume_sq`,
    `EuclideanGeometry.tripolar_solution_minus`, `EuclideanGeometry.tripolar_solution_plus`,
    `EuclideanGeometry.tripolar_converse_of_mem_affineSpan`,
    `EuclideanGeometry.tripolar_converse_planar`: repaired conversion theorem and converse.

## Source correspondence

* `OBSOLETE.tex` (compiled Appendix, lines 915--1046):
  - `\label{prop: apollonian}`, `\label{eq:apollonian}`: `dist_baryPoint_div_eq_iff`,
    `dist_baryPoint_eq_div_mul_iff`, `propApollonian_missing_two_counterexample`.
  - `\label{thm: tripolar}`, `\label{eqn: tripolar}`: `tripolarM`, `tripolarF`,
    `tripolarCoordA`, `tripolarCoordB`, `tripolarCoordC`, `tripolarScaleSqMinus`,
    `tripolarScaleSqPlus`, `pedoe_inequality`, `tripolar_solution_minus`,
    `tripolar_solution_plus`, `tripolar_converse_of_mem_affineSpan`,
    `tripolar_converse_planar`.

## Formalization Notes

* `\label{prop: apollonian}` / `\label{eq:apollonian}`: omits the factor $2$ on the cross
  terms $\rho_a \rho_c S_b$ and $\rho_a \rho_b S_c$ when using $S_b = (c^2 + a^2 - b^2)/2$;
  witnessed by `propApollonian_missing_two_counterexample`.
* `\label{thm: tripolar}` / `\label{eqn: tripolar}` statements and proof counterexamples are
  formalized in `TripolarBridge`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

section HalfConwayAndApollonian

/-- Half-Conway symbol $S_a = (b^2 + c^2 - a^2) / 2 = \mathrm{conwaySA}(a, b, c) / 2$. -/
noncomputable def halfConwaySA (a b c : ℝ) : ℝ := conwaySA a b c / 2
/-- Definitional function-level unfolding of `EuclideanGeometry.halfConwaySA`. -/
theorem halfConwaySA_def : halfConwaySA = fun a b c ↦ conwaySA a b c / 2 := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.halfConwaySA`. -/
@[simp, grind =] theorem halfConwaySA_apply (a b c : ℝ) :
    halfConwaySA a b c = conwaySA a b c / 2 := by rfl

/-- Half-Conway symbol $S_b = (c^2 + a^2 - b^2) / 2 = \mathrm{conwaySB}(a, b, c) / 2$. -/
noncomputable def halfConwaySB (a b c : ℝ) : ℝ := conwaySB a b c / 2
/-- Definitional function-level unfolding of `EuclideanGeometry.halfConwaySB`. -/
theorem halfConwaySB_def : halfConwaySB = fun a b c ↦ conwaySB a b c / 2 := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.halfConwaySB`. -/
@[simp, grind =] theorem halfConwaySB_apply (a b c : ℝ) :
    halfConwaySB a b c = conwaySB a b c / 2 := by rfl

/-- Half-Conway symbol $S_c = (a^2 + b^2 - c^2) / 2 = \mathrm{conwaySC}(a, b, c) / 2$. -/
noncomputable def halfConwaySC (a b c : ℝ) : ℝ := conwaySC a b c / 2
/-- Definitional function-level unfolding of `EuclideanGeometry.halfConwaySC`. -/
theorem halfConwaySC_def : halfConwaySC = fun a b c ↦ conwaySC a b c / 2 := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.halfConwaySC`. -/
@[simp, grind =] theorem halfConwaySC_apply (a b c : ℝ) :
    halfConwaySC a b c = conwaySC a b c / 2 := by rfl

section VertexDistances

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Squared distance from $\mathrm{bary}_{A,B,C}(\rho_a,\rho_b,\rho_c)$ ($\rho_a+\rho_b+\rho_c=1$)
to vertex $A$: $\rho_b^2 c^2 + \rho_c^2 b^2 + 2 \rho_b \rho_c S_a$. -/
theorem dist_baryPoint_A_sq (A B C : P) {ρa ρb ρc : ℝ} (hsum : ρa + ρb + ρc = 1) :
    dist (baryPoint A B C ρa ρb ρc) A ^ 2 =
      ρb ^ 2 * dist A B ^ 2 + ρc ^ 2 * dist C A ^ 2 +
        2 * ρb * ρc * halfConwaySA (dist B C) (dist C A) (dist A B) := by
  rw [show dist (baryPoint A B C ρa ρb ρc) A =
    dist (baryPoint A B C ρa ρb ρc) (baryPoint A B C 1 0 0) by simp]
  rw [dist_baryPoint_sq_of_sum_eq_one A B C hsum (by norm_num)]
  simp only [halfConwaySA_apply, conwaySA_apply]
  linear_combination -(dist C A ^ 2 * ρc + dist A B ^ 2 * ρb) * hsum

/-- Squared distance from $\mathrm{bary}_{A,B,C}(\rho_a,\rho_b,\rho_c)$ ($\rho_a+\rho_b+\rho_c=1$)
to vertex $B$: $\rho_a^2 c^2 + \rho_c^2 a^2 + 2 \rho_a \rho_c S_b$. -/
theorem dist_baryPoint_B_sq (A B C : P) {ρa ρb ρc : ℝ} (hsum : ρa + ρb + ρc = 1) :
    dist (baryPoint A B C ρa ρb ρc) B ^ 2 =
      ρa ^ 2 * dist A B ^ 2 + ρc ^ 2 * dist B C ^ 2 +
        2 * ρa * ρc * halfConwaySB (dist B C) (dist C A) (dist A B) := by
  rw [show dist (baryPoint A B C ρa ρb ρc) B =
    dist (baryPoint A B C ρa ρb ρc) (baryPoint A B C 0 1 0) by simp]
  rw [dist_baryPoint_sq_of_sum_eq_one A B C hsum (by norm_num)]
  simp only [halfConwaySB_apply, conwaySB_apply]
  linear_combination -(dist B C ^ 2 * ρc + dist A B ^ 2 * ρa) * hsum

/-- Squared distance from $\mathrm{bary}_{A,B,C}(\rho_a,\rho_b,\rho_c)$ ($\rho_a+\rho_b+\rho_c=1$)
to vertex $C$: $\rho_a^2 b^2 + \rho_b^2 a^2 + 2 \rho_a \rho_b S_c$. -/
theorem dist_baryPoint_C_sq (A B C : P) {ρa ρb ρc : ℝ} (hsum : ρa + ρb + ρc = 1) :
    dist (baryPoint A B C ρa ρb ρc) C ^ 2 =
      ρa ^ 2 * dist C A ^ 2 + ρb ^ 2 * dist B C ^ 2 +
        2 * ρa * ρb * halfConwaySC (dist B C) (dist C A) (dist A B) := by
  rw [show dist (baryPoint A B C ρa ρb ρc) C =
    dist (baryPoint A B C ρa ρb ρc) (baryPoint A B C 0 0 1) by simp]
  rw [dist_baryPoint_sq_of_sum_eq_one A B C hsum (by norm_num)]
  simp only [halfConwaySC_apply, conwaySC_apply]
  linear_combination -(dist B C ^ 2 * ρb + dist C A ^ 2 * ρa) * hsum

/-- Repaired Apollonian circle locus in normalized barycentric coordinates: for $Y, Z > 0$,
$\rho_a + \rho_b + \rho_c = 1$, and $P \ne C$, $d(P, B) / d(P, C) = Y / Z$ iff
$(\rho_a^2 c^2 + \rho_c^2 a^2 + 2 \rho_a \rho_c S_b) Z^2 =
(\rho_a^2 b^2 + \rho_b^2 a^2 + 2 \rho_a \rho_b S_c) Y^2$. -/
theorem dist_baryPoint_div_eq_iff (A B C : P) {ρa ρb ρc Y Z : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (hsum : ρa + ρb + ρc = 1)
    (hPC : baryPoint A B C ρa ρb ρc ≠ C) :
    dist (baryPoint A B C ρa ρb ρc) B / dist (baryPoint A B C ρa ρb ρc) C = Y / Z ↔
      (ρa ^ 2 * dist A B ^ 2 + ρc ^ 2 * dist B C ^ 2 +
        2 * ρa * ρc * halfConwaySB (dist B C) (dist C A) (dist A B)) * Z ^ 2 =
      (ρa ^ 2 * dist C A ^ 2 + ρb ^ 2 * dist B C ^ 2 +
        2 * ρa * ρb * halfConwaySC (dist B C) (dist C A) (dist A B)) * Y ^ 2 := by
  have hdC : 0 < dist (baryPoint A B C ρa ρb ρc) C := dist_pos.mpr hPC
  rw [div_eq_div_iff hdC.ne' hZ.ne',
    ← sq_eq_sq₀ (mul_nonneg dist_nonneg hZ.le) (mul_nonneg hY.le dist_nonneg),
    mul_pow, mul_pow, dist_baryPoint_B_sq A B C hsum, dist_baryPoint_C_sq A B C hsum,
    mul_comm (Y ^ 2)]

/-- Cleared-denominator Apollonian circle locus in normalized barycentric coordinates, without
requiring $P \ne C$: for $Y \ge 0$, $Z > 0$, and $\rho_a + \rho_b + \rho_c = 1$,
$d(B, P) = (Y / Z) \cdot d(C, P)$ iff
$(\rho_a^2 c^2 + \rho_c^2 a^2 + 2 \rho_a \rho_c S_b) Z^2 =
(\rho_a^2 b^2 + \rho_b^2 a^2 + 2 \rho_a \rho_b S_c) Y^2$. -/
theorem dist_baryPoint_eq_div_mul_iff (A B C : P) {ρa ρb ρc Y Z : ℝ}
    (hY : 0 ≤ Y) (hZ : 0 < Z) (hsum : ρa + ρb + ρc = 1) :
    dist B (baryPoint A B C ρa ρb ρc) = (Y / Z) * dist C (baryPoint A B C ρa ρb ρc) ↔
      (ρa ^ 2 * dist A B ^ 2 + ρc ^ 2 * dist B C ^ 2 +
        2 * ρa * ρc * halfConwaySB (dist B C) (dist C A) (dist A B)) * Z ^ 2 =
      (ρa ^ 2 * dist C A ^ 2 + ρb ^ 2 * dist B C ^ 2 +
        2 * ρa * ρb * halfConwaySC (dist B C) (dist C A) (dist A B)) * Y ^ 2 := by
  rw [dist_comm B, dist_comm C, div_mul_eq_mul_div, eq_div_iff hZ.ne',
    ← sq_eq_sq₀ (mul_nonneg dist_nonneg hZ.le) (mul_nonneg hY dist_nonneg),
    mul_pow, mul_pow, dist_baryPoint_B_sq A B C hsum, dist_baryPoint_C_sq A B C hsum,
    mul_comm (Y ^ 2)]

end VertexDistances

private lemma planar_dist_sq_eval (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Counterexample witnessing the missing factor $2$ on the cross terms in the source
Apollonian locus equation: on the non-degenerate triangle $A = (0, 4)$, $B = (-3, 0)$,
$C = (3, 0)$ with $P = (1, 1)$ ($\rho_a = 1/4, \rho_b = 5/24, \rho_c = 13/24$) and
$Y = \sqrt{17}$, $Z = \sqrt{5}$, $d(B, P) / d(C, P) = Y / Z$ holds while the equation without
factor $2$ evaluates to $1165 / 16 \ne 1105 / 16$. -/
theorem propApollonian_missing_two_counterexample :
    ∃ (A B C P : EuclideanSpace ℝ (Fin 2)) (ρa ρb ρc Y Z : ℝ),
      A = !₂[0, 4] ∧ B = !₂[-3, 0] ∧ C = !₂[3, 0] ∧ P = !₂[1, 1] ∧
      ρa = 1 / 4 ∧ ρb = 5 / 24 ∧ ρc = 13 / 24 ∧ Y = Real.sqrt 17 ∧ Z = Real.sqrt 5 ∧
      AffineIndependent ℝ ![A, B, C] ∧ 0 < Y ∧ 0 < Z ∧ ρa + ρb + ρc = 1 ∧
      baryPoint A B C ρa ρb ρc = P ∧ P ≠ C ∧ dist B P / dist C P = Y / Z ∧
      (ρa ^ 2 * dist A B ^ 2 + ρc ^ 2 * dist B C ^ 2 +
        ρa * ρc * halfConwaySB (dist B C) (dist C A) (dist A B)) * Z ^ 2 ≠
      (ρa ^ 2 * dist C A ^ 2 + ρb ^ 2 * dist B C ^ 2 +
        ρa * ρb * halfConwaySC (dist B C) (dist C A) (dist A B)) * Y ^ 2 := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[-3, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let P : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let ρa : ℝ := 1 / 4
  let ρb : ℝ := 5 / 24
  let ρc : ℝ := 13 / 24
  let Y : ℝ := Real.sqrt 17
  let Z : ℝ := Real.sqrt 5
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]
    norm_num [A, B, C]
  have hsum : ρa + ρb + ρc = 1 := by norm_num [ρa, ρb, ρc]
  have hP : baryPoint A B C ρa ρb ρc = P := by
    rw [baryPoint_eq_linear_combination A B C (by norm_num [hsum])]
    ext i; fin_cases i <;> norm_num [A, B, C, P, ρa, ρb, ρc]
  have hPC : P ≠ C := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [P, C] at this
  have hBP : dist B P = Y := by
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), planar_dist_sq_eval,
      Real.sq_sqrt (by norm_num)]
    norm_num [B, P]
  have hCP : dist C P = Z := by
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), planar_dist_sq_eval,
      Real.sq_sqrt (by norm_num)]
    norm_num [C, P]
  have ha : dist B C ^ 2 = 36 := by rw [planar_dist_sq_eval]; norm_num [B, C]
  have hb : dist C A ^ 2 = 25 := by rw [planar_dist_sq_eval]; norm_num [C, A]
  have hc : dist A B ^ 2 = 25 := by rw [planar_dist_sq_eval]; norm_num [A, B]
  refine ⟨A, B, C, P, ρa, ρb, ρc, Y, Z, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hABC, Real.sqrt_pos.mpr (by norm_num), Real.sqrt_pos.mpr (by norm_num), hsum, hP, hPC,
    by rw [hBP, hCP], ?_⟩
  simp only [halfConwaySB_apply, halfConwaySC_apply, conwaySB_apply, conwaySC_apply, ha, hb, hc,
    Y, Z, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num [ρa, ρb, ρc]

end HalfConwayAndApollonian

section PedoeAndTripolar

/-- Pedoe coupling $M(a, b, c; X, Y, Z) =
\frac{1}{2}\bigl(a^2 X^2 S_A + b^2 Y^2 S_B + c^2 Z^2 S_C\bigr)$ using full Conway symbols
$S_A = b^2 + c^2 - a^2$ etc. -/
noncomputable def tripolarM (a b c X Y Z : ℝ) : ℝ :=
  (a ^ 2 * X ^ 2 * conwaySA a b c + b ^ 2 * Y ^ 2 * conwaySB a b c +
    c ^ 2 * Z ^ 2 * conwaySC a b c) / 2
/-- Definitional function-level unfolding of `EuclideanGeometry.tripolarM`. -/
theorem tripolarM_def :
    tripolarM = fun a b c X Y Z ↦
      (a ^ 2 * X ^ 2 * conwaySA a b c + b ^ 2 * Y ^ 2 * conwaySB a b c +
        c ^ 2 * Z ^ 2 * conwaySC a b c) / 2 := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.tripolarM`. -/
@[simp, grind =] theorem tripolarM_apply (a b c X Y Z : ℝ) :
    tripolarM a b c X Y Z =
      (a ^ 2 * X ^ 2 * conwaySA a b c + b ^ 2 * Y ^ 2 * conwaySB a b c +
        c ^ 2 * Z ^ 2 * conwaySC a b c) / 2 := by rfl

/-- Repaired tripolar discriminant $F(a, b, c; X, Y, Z) =
(a^2 Y^2 Z^2 + X^2 b^2 Z^2 + X^2 Y^2 c^2) -
(X^2 S_{\tilde{A}} + Y^2 S_{\tilde{B}} + Z^2 S_{\tilde{C}})$ with full Conway symbols on
$(Xa, Yb, Zc)$. -/
noncomputable def tripolarF (a b c X Y Z : ℝ) : ℝ :=
  a ^ 2 * Y ^ 2 * Z ^ 2 + X ^ 2 * b ^ 2 * Z ^ 2 + X ^ 2 * Y ^ 2 * c ^ 2 -
    (X ^ 2 * conwaySA (X * a) (Y * b) (Z * c) +
      Y ^ 2 * conwaySB (X * a) (Y * b) (Z * c) +
      Z ^ 2 * conwaySC (X * a) (Y * b) (Z * c))
/-- Definitional function-level unfolding of `EuclideanGeometry.tripolarF`. -/
theorem tripolarF_def :
    tripolarF = fun a b c X Y Z ↦
      a ^ 2 * Y ^ 2 * Z ^ 2 + X ^ 2 * b ^ 2 * Z ^ 2 + X ^ 2 * Y ^ 2 * c ^ 2 -
        (X ^ 2 * conwaySA (X * a) (Y * b) (Z * c) +
          Y ^ 2 * conwaySB (X * a) (Y * b) (Z * c) +
          Z ^ 2 * conwaySC (X * a) (Y * b) (Z * c)) := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.tripolarF`. -/
@[simp, grind =] theorem tripolarF_apply (a b c X Y Z : ℝ) :
    tripolarF a b c X Y Z =
      a ^ 2 * Y ^ 2 * Z ^ 2 + X ^ 2 * b ^ 2 * Z ^ 2 + X ^ 2 * Y ^ 2 * c ^ 2 -
        (X ^ 2 * conwaySA (X * a) (Y * b) (Z * c) +
          Y ^ 2 * conwaySB (X * a) (Y * b) (Z * c) +
          Z ^ 2 * conwaySC (X * a) (Y * b) (Z * c)) := by rfl

/-- Weighted Schur representation of `tripolarF`:
$F = a^2 (X^2 - Y^2)(X^2 - Z^2) + b^2 (Y^2 - Z^2)(Y^2 - X^2) + c^2 (Z^2 - X^2)(Z^2 - Y^2)$. -/
theorem tripolarF_eq_schur (a b c X Y Z : ℝ) :
    tripolarF a b c X Y Z =
      a ^ 2 * (X ^ 2 - Y ^ 2) * (X ^ 2 - Z ^ 2) +
        b ^ 2 * (Y ^ 2 - Z ^ 2) * (Y ^ 2 - X ^ 2) +
        c ^ 2 * (Z ^ 2 - X ^ 2) * (Z ^ 2 - Y ^ 2) := by
  simp only [tripolarF_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]
  ring

private lemma heronPoly16_nonneg_of_triangle_ineq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbca : b ≤ c + a) (hcab : c ≤ a + b) :
    0 ≤ heronPoly16 a b c := by
  rw [heronPoly16_eq_factored]
  have h1 : 0 ≤ a + b + c := by linarith
  have h2 : 0 ≤ -a + b + c := by linarith
  have h3 : 0 ≤ a - b + c := by linarith
  have h4 : 0 ≤ a + b - c := by linarith
  positivity

private lemma heronPoly16_pos_of_strict_triangle_ineq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (habc : a < b + c) (hbca : b < c + a) (hcab : c < a + b) :
    0 < heronPoly16 a b c := by
  rw [heronPoly16_eq_factored]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < -a + b + c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < a + b - c := by linarith
  positivity

private lemma tripolarF_mul_sq_ident (a b c X Y Z : ℝ) :
    4 * a ^ 2 * tripolarF a b c X Y Z =
      (2 * a ^ 2 * (X ^ 2 - Y ^ 2) + conwaySB a b c * (Y ^ 2 - Z ^ 2)) ^ 2 +
        heronPoly16 a b c * (Y ^ 2 - Z ^ 2) ^ 2 := by
  rw [tripolarF_eq_schur, conwaySB_apply, heronPoly16_apply]
  ring

private lemma tripolarF_pos_of_heron_pos {a b c X Y Z : ℝ} (ha : 0 < a)
    (hh : 0 < heronPoly16 a b c) (hne : ¬(X ^ 2 = Y ^ 2 ∧ Y ^ 2 = Z ^ 2)) :
    0 < tripolarF a b c X Y Z := by
  have hid := tripolarF_mul_sq_ident a b c X Y Z
  have h4a : 0 < 4 * a ^ 2 := by positivity
  by_cases hYZ : Y ^ 2 = Z ^ 2
  · have hXZ : X ^ 2 - Z ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hne ⟨by rw [h, hYZ], hYZ⟩
    have hpos : 0 < (2 * a ^ 2 * (X ^ 2 - Y ^ 2) + conwaySB a b c * (Y ^ 2 - Z ^ 2)) ^ 2 +
        heronPoly16 a b c * (Y ^ 2 - Z ^ 2) ^ 2 := by
      rw [hYZ, sub_self, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero (by positivity) hXZ)
    nlinarith
  · have hYZ' : Y ^ 2 - Z ^ 2 ≠ 0 := sub_ne_zero.mpr hYZ
    have hpos : 0 < (2 * a ^ 2 * (X ^ 2 - Y ^ 2) + conwaySB a b c * (Y ^ 2 - Z ^ 2)) ^ 2 +
        heronPoly16 a b c * (Y ^ 2 - Z ^ 2) ^ 2 := by
      have h1 : 0 ≤ (2 * a ^ 2 * (X ^ 2 - Y ^ 2) + conwaySB a b c * (Y ^ 2 - Z ^ 2)) ^ 2 :=
        sq_nonneg _
      have h2 : 0 < heronPoly16 a b c * (Y ^ 2 - Z ^ 2) ^ 2 :=
        mul_pos hh (sq_pos_of_ne_zero hYZ')
      linarith
    nlinarith

/-- Weighted Schur positivity: whenever $a, b, c > 0$ satisfy the weak triangle inequalities,
`0 ≤ tripolarF a b c X Y Z` for all $X, Y, Z \in \mathbb{R}$. -/
theorem tripolarF_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbca : b ≤ c + a) (hcab : c ≤ a + b) (X Y Z : ℝ) :
    0 ≤ tripolarF a b c X Y Z := by
  have hh := heronPoly16_nonneg_of_triangle_ineq ha hb hc habc hbca hcab
  have h4a : 0 < 4 * a ^ 2 := by positivity
  have hid := tripolarF_mul_sq_ident a b c X Y Z
  have hrhs : 0 ≤ (2 * a ^ 2 * (X ^ 2 - Y ^ 2) + conwaySB a b c * (Y ^ 2 - Z ^ 2)) ^ 2 +
      heronPoly16 a b c * (Y ^ 2 - Z ^ 2) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hh (sq_nonneg _))
  nlinarith

/-- Squared characterization of strict positivity of `tripolarF`: for a non-degenerate triangle
with side lengths $a, b, c > 0$, $F(a, b, c; X, Y, Z) > 0 \iff \neg(X^2 = Y^2 \land Y^2 = Z^2)$. -/
theorem tripolarF_pos_iff_sq {a b c X Y Z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a < b + c) (hbca : b < c + a) (hcab : c < a + b) :
    0 < tripolarF a b c X Y Z ↔ ¬(X ^ 2 = Y ^ 2 ∧ Y ^ 2 = Z ^ 2) := by
  have hh := heronPoly16_pos_of_strict_triangle_ineq ha hb hc habc hbca hcab
  constructor
  · rintro hpos ⟨hXY, hYZ⟩
    have hz : tripolarF a b c X Y Z = 0 := by
      rw [tripolarF_eq_schur, hXY, hYZ]; ring
    linarith
  · exact fun hne ↦ tripolarF_pos_of_heron_pos ha hh hne

/-- Strict positivity of `tripolarF`: for a non-degenerate triangle with side lengths $a, b, c > 0$
and $X, Y, Z \ge 0$, $F(a, b, c; X, Y, Z) > 0 \iff \neg(X = Y \land Y = Z)$. -/
theorem tripolarF_pos_iff {a b c X Y Z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a < b + c) (hbca : b < c + a) (hcab : c < a + b)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    0 < tripolarF a b c X Y Z ↔ ¬(X = Y ∧ Y = Z) := by
  rw [tripolarF_pos_iff_sq ha hb hc habc hbca hcab,
    sq_eq_sq₀ hX hY, sq_eq_sq₀ hY hZ]

/-- Discriminant identity linking `tripolarM`, Heron's polynomials, and `tripolarF`:
$M(a, b, c; X, Y, Z)^2 - \frac{1}{4} H_{16}(a, b, c) H_{16}(Xa, Yb, Zc) =
(a b c)^2 F(a, b, c; X, Y, Z)$. -/
theorem tripolarM_sq_sub_eq (a b c X Y Z : ℝ) :
    tripolarM a b c X Y Z ^ 2 -
        heronPoly16 a b c * heronPoly16 (X * a) (Y * b) (Z * c) / 4 =
      (a * b * c) ^ 2 * tripolarF a b c X Y Z := by
  simp only [tripolarM_apply, tripolarF_apply, heronPoly16_apply,
    conwaySA_apply, conwaySB_apply, conwaySC_apply]
  ring

private lemma two_mul_tripolarM_pos_of_conwaySA_neg {a b c X Y Z : ℝ}
    (hb : 0 < b) (hc : 0 < c) (habc : a < b + c) (h0a : 0 ≤ a)
    (hY : 0 < Y) (hZ : 0 < Z) (h0Xa : 0 ≤ X * a) (hXa : X * a ≤ Y * b + Z * c)
    (hSA : conwaySA a b c < 0) :
    0 < 2 * tripolarM a b c X Y Z := by
  have hsq : (X * a) ^ 2 ≤ (Y * b + Z * c) ^ 2 := pow_le_pow_left₀ h0Xa hXa 2
  have hmul : (Y * b + Z * c) ^ 2 * conwaySA a b c ≤ a ^ 2 * X ^ 2 * conwaySA a b c := by
    nlinarith
  have hid :
      (Y * b + Z * c) ^ 2 * conwaySA a b c + b ^ 2 * Y ^ 2 * conwaySB a b c +
        c ^ 2 * Z ^ 2 * conwaySC a b c =
      2 * b * c * (b * c * (Y - Z) ^ 2 + ((b + c) ^ 2 - a ^ 2) * (Y * Z)) := by
    simp only [conwaySA_apply, conwaySB_apply, conwaySC_apply]
    ring
  have hgap : 0 < (b + c) ^ 2 - a ^ 2 := by nlinarith
  have hpos : 0 < 2 * b * c * (b * c * (Y - Z) ^ 2 + ((b + c) ^ 2 - a ^ 2) * (Y * Z)) := by
    positivity
  rw [tripolarM_apply]
  linarith

/-- Strict positivity of the Pedoe coupling `tripolarM` when $a, b, c > 0$ satisfy the strict
triangle inequalities and $X, Y, Z > 0$ satisfy the weak triangle inequalities for
$(Xa, Yb, Zc)$. -/
theorem tripolarM_pos {a b c X Y Z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a < b + c) (hbca : b < c + a) (hcab : c < a + b)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hXa : X * a ≤ Y * b + Z * c) (hYb : Y * b ≤ Z * c + X * a) (hZc : Z * c ≤ X * a + Y * b) :
    0 < tripolarM a b c X Y Z := by
  suffices h2 : 0 < 2 * tripolarM a b c X Y Z by linarith
  by_cases hSA : conwaySA a b c < 0
  · exact two_mul_tripolarM_pos_of_conwaySA_neg hb hc habc ha.le hY hZ
      (mul_pos hX ha).le hXa hSA
  · by_cases hSB : conwaySB a b c < 0
    · have hperm : tripolarM b a c Y X Z = tripolarM a b c X Y Z := by
        simp only [tripolarM_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]; ring
      have hSA' : conwaySA b a c < 0 := by
        simpa only [conwaySA_apply, conwaySB_apply, add_comm] using hSB
      rw [← hperm]
      exact two_mul_tripolarM_pos_of_conwaySA_neg ha hc (by linarith : b < a + c) hb.le hX hZ
        (mul_pos hY hb).le (by linarith) hSA'
    · by_cases hSC : conwaySC a b c < 0
      · have hperm : tripolarM c a b Z X Y = tripolarM a b c X Y Z := by
          simp only [tripolarM_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]; ring
        have hSA' : conwaySA c a b < 0 := by
          simpa only [conwaySA_apply, conwaySC_apply, add_comm] using hSC
        rw [← hperm]
        exact two_mul_tripolarM_pos_of_conwaySA_neg ha hb hcab hc.le hX hY
          (mul_pos hZ hc).le hZc hSA'
      · push Not at hSA hSB hSC
        have hsum : 0 < conwaySA a b c + conwaySB a b c := by
          simp only [conwaySA_apply, conwaySB_apply]
          nlinarith
        have ht1 : 0 ≤ a ^ 2 * X ^ 2 * conwaySA a b c := by positivity
        have ht2 : 0 ≤ b ^ 2 * Y ^ 2 * conwaySB a b c := by positivity
        have ht3 : 0 ≤ c ^ 2 * Z ^ 2 * conwaySC a b c := by positivity
        have hpos12 : 0 < a ^ 2 * X ^ 2 * conwaySA a b c + b ^ 2 * Y ^ 2 * conwaySB a b c := by
          rcases lt_or_eq_of_le hSA with hSA_pos | hSA0
          · have : 0 < a ^ 2 * X ^ 2 * conwaySA a b c := by positivity
            linarith
          · have hSB_pos : 0 < conwaySB a b c := by linarith
            have : 0 < b ^ 2 * Y ^ 2 * conwaySB a b c := by positivity
            linarith
        rw [tripolarM_apply]
        linarith

private lemma heronPoly16_nonneg_imp_triangle_ineq {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hh : 0 ≤ heronPoly16 u v w) :
    u ≤ v + w ∧ v ≤ w + u ∧ w ≤ u + v := by
  rw [heronPoly16_eq_factored] at hh
  have h1 : 0 < u + v + w := by linarith
  have hprod : 0 ≤ (-u + v + w) * (u - v + w) * (u + v - w) := by
    nlinarith
  have h2 : u ≤ v + w := by
    by_contra! hlt
    have ha : -u + v + w < 0 := by linarith
    have hb : 0 < u - v + w := by linarith
    have hc : 0 < u + v - w := by linarith
    nlinarith [mul_neg_of_neg_of_pos ha hb]
  have h3 : v ≤ w + u := by
    by_contra! hlt
    have ha : 0 < -u + v + w := by linarith
    have hb : u - v + w < 0 := by linarith
    have hc : 0 < u + v - w := by linarith
    nlinarith [mul_neg_of_pos_of_neg ha hb]
  have h4 : w ≤ u + v := by
    by_contra! hlt
    have ha : 0 < -u + v + w := by linarith
    have hb : 0 < u - v + w := by linarith
    have hc : u + v - w < 0 := by linarith
    nlinarith [mul_pos ha hb]
  exact ⟨h2, h3, h4⟩

/-- **Pedoe's inequality**: for a non-degenerate triangle with sides $a, b, c > 0$ and
$16\,\mathrm{area}^2 = H_{16}(a, b, c)$, and $X, Y, Z > 0$ with $16 \widetilde{\mathrm{area}}^2 =
H_{16}(Xa, Yb, Zc)$, we have $8\,\mathrm{area}\,\widetilde{\mathrm{area}} \le M(a,b,c;X,Y,Z)$. -/
theorem pedoe_inequality {a b c X Y Z area areaTilde : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a < b + c) (hbca : b < c + a) (hcab : c < a + b)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (harea : 16 * area ^ 2 = heronPoly16 a b c)
    (hareaT : 16 * areaTilde ^ 2 = heronPoly16 (X * a) (Y * b) (Z * c)) :
    8 * area * areaTilde ≤ tripolarM a b c X Y Z := by
  have hhT : 0 ≤ heronPoly16 (X * a) (Y * b) (Z * c) := by rw [← hareaT]; positivity
  obtain ⟨hXa, hYb, hZc⟩ := heronPoly16_nonneg_imp_triangle_ineq
    (mul_pos hX ha) (mul_pos hY hb) (mul_pos hZ hc) hhT
  have hMpos := tripolarM_pos ha hb hc habc hbca hcab hX hY hZ hXa hYb hZc
  have hFnn := tripolarF_nonneg ha hb hc habc.le hbca.le hcab.le X Y Z
  have hsq : (8 * area * areaTilde) ^ 2 ≤ tripolarM a b c X Y Z ^ 2 := by
    have hid := tripolarM_sq_sub_eq a b c X Y Z
    rw [← harea, ← hareaT] at hid
    have hmul : 0 ≤ (a * b * c) ^ 2 * tripolarF a b c X Y Z := mul_nonneg (sq_nonneg _) hFnn
    linarith
  nlinarith [hMpos]

/-- Strict **Pedoe inequality** whenever $\neg(X = Y \land Y = Z)$:
$8\,\mathrm{area}\,\widetilde{\mathrm{area}} < M(a, b, c; X, Y, Z)$. -/
theorem pedoe_inequality_strict {a b c X Y Z area areaTilde : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a < b + c) (hbca : b < c + a) (hcab : c < a + b)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (harea : 16 * area ^ 2 = heronPoly16 a b c)
    (hareaT : 16 * areaTilde ^ 2 = heronPoly16 (X * a) (Y * b) (Z * c))
    (hne : ¬(X = Y ∧ Y = Z)) :
    8 * area * areaTilde < tripolarM a b c X Y Z := by
  have hhT : 0 ≤ heronPoly16 (X * a) (Y * b) (Z * c) := by rw [← hareaT]; positivity
  obtain ⟨hXa, hYb, hZc⟩ := heronPoly16_nonneg_imp_triangle_ineq
    (mul_pos hX ha) (mul_pos hY hb) (mul_pos hZ hc) hhT
  have hMpos := tripolarM_pos ha hb hc habc hbca hcab hX hY hZ hXa hYb hZc
  have hFpos := (tripolarF_pos_iff ha hb hc habc hbca hcab hX.le hY.le hZ.le).mpr hne
  have hsq : (8 * area * areaTilde) ^ 2 < tripolarM a b c X Y Z ^ 2 := by
    have hid := tripolarM_sq_sub_eq a b c X Y Z
    rw [← harea, ← hareaT] at hid
    have hmul : 0 < (a * b * c) ^ 2 * tripolarF a b c X Y Z := by positivity
    linarith
  nlinarith [hMpos]

/-- Repaired first normalized barycentric coordinate from tripolar data:
$\rho_a(s^2) = \frac{(S_C Y^2 + S_B Z^2 - 2 a^2 X^2) s^2 + a^2 S_A}{16\,\mathrm{area}^2}$. -/
noncomputable def tripolarCoordA (a b c X Y Z area sSq : ℝ) : ℝ :=
  ((conwaySC a b c * Y ^ 2 + conwaySB a b c * Z ^ 2 - 2 * a ^ 2 * X ^ 2) * sSq +
    a ^ 2 * conwaySA a b c) / (16 * area ^ 2)
/-- Definitional function-level unfolding of `EuclideanGeometry.tripolarCoordA`. -/
theorem tripolarCoordA_def :
    tripolarCoordA = fun a b c X Y Z area sSq ↦
      ((conwaySC a b c * Y ^ 2 + conwaySB a b c * Z ^ 2 - 2 * a ^ 2 * X ^ 2) * sSq +
        a ^ 2 * conwaySA a b c) / (16 * area ^ 2) := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.tripolarCoordA`. -/
@[simp, grind =] theorem tripolarCoordA_apply (a b c X Y Z area sSq : ℝ) :
    tripolarCoordA a b c X Y Z area sSq =
      ((conwaySC a b c * Y ^ 2 + conwaySB a b c * Z ^ 2 - 2 * a ^ 2 * X ^ 2) * sSq +
        a ^ 2 * conwaySA a b c) / (16 * area ^ 2) := by rfl

/-- Repaired second normalized barycentric coordinate from tripolar data:
$\rho_b(s^2) = \frac{(S_A Z^2 + S_C X^2 - 2 b^2 Y^2) s^2 + b^2 S_B}{16\,\mathrm{area}^2}$. -/
noncomputable def tripolarCoordB (a b c X Y Z area sSq : ℝ) : ℝ :=
  ((conwaySA a b c * Z ^ 2 + conwaySC a b c * X ^ 2 - 2 * b ^ 2 * Y ^ 2) * sSq +
    b ^ 2 * conwaySB a b c) / (16 * area ^ 2)
/-- Definitional function-level unfolding of `EuclideanGeometry.tripolarCoordB`. -/
theorem tripolarCoordB_def :
    tripolarCoordB = fun a b c X Y Z area sSq ↦
      ((conwaySA a b c * Z ^ 2 + conwaySC a b c * X ^ 2 - 2 * b ^ 2 * Y ^ 2) * sSq +
        b ^ 2 * conwaySB a b c) / (16 * area ^ 2) := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.tripolarCoordB`. -/
@[simp, grind =] theorem tripolarCoordB_apply (a b c X Y Z area sSq : ℝ) :
    tripolarCoordB a b c X Y Z area sSq =
      ((conwaySA a b c * Z ^ 2 + conwaySC a b c * X ^ 2 - 2 * b ^ 2 * Y ^ 2) * sSq +
        b ^ 2 * conwaySB a b c) / (16 * area ^ 2) := by rfl

/-- Repaired third normalized barycentric coordinate from tripolar data:
$\rho_c(s^2) = \frac{(S_B X^2 + S_A Y^2 - 2 c^2 Z^2) s^2 + c^2 S_C}{16\,\mathrm{area}^2}$. -/
noncomputable def tripolarCoordC (a b c X Y Z area sSq : ℝ) : ℝ :=
  ((conwaySB a b c * X ^ 2 + conwaySA a b c * Y ^ 2 - 2 * c ^ 2 * Z ^ 2) * sSq +
    c ^ 2 * conwaySC a b c) / (16 * area ^ 2)
/-- Definitional function-level unfolding of `EuclideanGeometry.tripolarCoordC`. -/
theorem tripolarCoordC_def :
    tripolarCoordC = fun a b c X Y Z area sSq ↦
      ((conwaySB a b c * X ^ 2 + conwaySA a b c * Y ^ 2 - 2 * c ^ 2 * Z ^ 2) * sSq +
        c ^ 2 * conwaySC a b c) / (16 * area ^ 2) := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.tripolarCoordC`. -/
@[simp, grind =] theorem tripolarCoordC_apply (a b c X Y Z area sSq : ℝ) :
    tripolarCoordC a b c X Y Z area sSq =
      ((conwaySB a b c * X ^ 2 + conwaySA a b c * Y ^ 2 - 2 * c ^ 2 * Z ^ 2) * sSq +
        c ^ 2 * conwaySC a b c) / (16 * area ^ 2) := by rfl

/-- Smaller squared tripolar scale root $s_-^2 = (a b c)^2 / (M + 8\,\mathrm{area}\,
\widetilde{\mathrm{area}})$. -/
noncomputable def tripolarScaleSqMinus (a b c X Y Z area areaTilde : ℝ) : ℝ :=
  (a * b * c) ^ 2 / (tripolarM a b c X Y Z + 8 * area * areaTilde)
/-- Definitional function-level unfolding of `EuclideanGeometry.tripolarScaleSqMinus`. -/
theorem tripolarScaleSqMinus_def :
    tripolarScaleSqMinus = fun a b c X Y Z area areaTilde ↦
      (a * b * c) ^ 2 / (tripolarM a b c X Y Z + 8 * area * areaTilde) := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.tripolarScaleSqMinus`. -/
@[simp, grind =] theorem tripolarScaleSqMinus_apply (a b c X Y Z area areaTilde : ℝ) :
    tripolarScaleSqMinus a b c X Y Z area areaTilde =
      (a * b * c) ^ 2 / (tripolarM a b c X Y Z + 8 * area * areaTilde) := by rfl

/-- Larger squared tripolar scale root $s_+^2 = (a b c)^2 / (M - 8\,\mathrm{area}\,
\widetilde{\mathrm{area}})$. -/
noncomputable def tripolarScaleSqPlus (a b c X Y Z area areaTilde : ℝ) : ℝ :=
  (a * b * c) ^ 2 / (tripolarM a b c X Y Z - 8 * area * areaTilde)
/-- Definitional function-level unfolding of `EuclideanGeometry.tripolarScaleSqPlus`. -/
theorem tripolarScaleSqPlus_def :
    tripolarScaleSqPlus = fun a b c X Y Z area areaTilde ↦
      (a * b * c) ^ 2 / (tripolarM a b c X Y Z - 8 * area * areaTilde) := by rfl
/-- Pointwise evaluation formula for `EuclideanGeometry.tripolarScaleSqPlus`. -/
@[simp, grind =] theorem tripolarScaleSqPlus_apply (a b c X Y Z area areaTilde : ℝ) :
    tripolarScaleSqPlus a b c X Y Z area areaTilde =
      (a * b * c) ^ 2 / (tripolarM a b c X Y Z - 8 * area * areaTilde) := by rfl

/-- Normalization of `tripolarCoordA`, `tripolarCoordB`, `tripolarCoordC`: they sum to $1$ for
every $s^2 \in \mathbb{R}$ whenever $16\,\mathrm{area}^2 = H_{16}(a, b, c) \ne 0$. -/
theorem tripolarCoord_sum_eq_one {a b c X Y Z area : ℝ} (sSq : ℝ)
    (harea : area ≠ 0) (hheron : 16 * area ^ 2 = heronPoly16 a b c) :
    tripolarCoordA a b c X Y Z area sSq + tripolarCoordB a b c X Y Z area sSq +
      tripolarCoordC a b c X Y Z area sSq = 1 := by
  have hden : 16 * area ^ 2 ≠ 0 := by positivity
  simp only [tripolarCoordA_apply, tripolarCoordB_apply, tripolarCoordC_apply]
  rw [← add_div, ← add_div, div_eq_one_iff_eq hden, hheron]
  simp only [heronPoly16_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]
  ring

private lemma tripolarCoord_distA_poly (a b c X Y Z sSq : ℝ) :
    ((conwaySA a b c * Z ^ 2 + conwaySC a b c * X ^ 2 - 2 * b ^ 2 * Y ^ 2) * sSq +
        b ^ 2 * conwaySB a b c) ^ 2 * c ^ 2 +
      ((conwaySB a b c * X ^ 2 + conwaySA a b c * Y ^ 2 - 2 * c ^ 2 * Z ^ 2) * sSq +
        c ^ 2 * conwaySC a b c) ^ 2 * b ^ 2 +
      ((conwaySA a b c * Z ^ 2 + conwaySC a b c * X ^ 2 - 2 * b ^ 2 * Y ^ 2) * sSq +
        b ^ 2 * conwaySB a b c) *
      ((conwaySB a b c * X ^ 2 + conwaySA a b c * Y ^ 2 - 2 * c ^ 2 * Z ^ 2) * sSq +
        c ^ 2 * conwaySC a b c) * conwaySA a b c -
      heronPoly16 a b c ^ 2 * X ^ 2 * sSq =
    heronPoly16 a b c *
      (tripolarF a b c X Y Z * sSq ^ 2 - 2 * tripolarM a b c X Y Z * sSq + (a * b * c) ^ 2) := by
  simp only [tripolarF_apply, tripolarM_apply, heronPoly16_apply,
    conwaySA_apply, conwaySB_apply, conwaySC_apply]
  ring

private lemma tripolarCoord_distB_poly (a b c X Y Z sSq : ℝ) :
    ((conwaySC a b c * Y ^ 2 + conwaySB a b c * Z ^ 2 - 2 * a ^ 2 * X ^ 2) * sSq +
        a ^ 2 * conwaySA a b c) ^ 2 * c ^ 2 +
      ((conwaySB a b c * X ^ 2 + conwaySA a b c * Y ^ 2 - 2 * c ^ 2 * Z ^ 2) * sSq +
        c ^ 2 * conwaySC a b c) ^ 2 * a ^ 2 +
      ((conwaySC a b c * Y ^ 2 + conwaySB a b c * Z ^ 2 - 2 * a ^ 2 * X ^ 2) * sSq +
        a ^ 2 * conwaySA a b c) *
      ((conwaySB a b c * X ^ 2 + conwaySA a b c * Y ^ 2 - 2 * c ^ 2 * Z ^ 2) * sSq +
        c ^ 2 * conwaySC a b c) * conwaySB a b c -
      heronPoly16 a b c ^ 2 * Y ^ 2 * sSq =
    heronPoly16 a b c *
      (tripolarF a b c X Y Z * sSq ^ 2 - 2 * tripolarM a b c X Y Z * sSq + (a * b * c) ^ 2) := by
  simp only [tripolarF_apply, tripolarM_apply, heronPoly16_apply,
    conwaySA_apply, conwaySB_apply, conwaySC_apply]
  ring

private lemma tripolarCoord_distC_poly (a b c X Y Z sSq : ℝ) :
    ((conwaySC a b c * Y ^ 2 + conwaySB a b c * Z ^ 2 - 2 * a ^ 2 * X ^ 2) * sSq +
        a ^ 2 * conwaySA a b c) ^ 2 * b ^ 2 +
      ((conwaySA a b c * Z ^ 2 + conwaySC a b c * X ^ 2 - 2 * b ^ 2 * Y ^ 2) * sSq +
        b ^ 2 * conwaySB a b c) ^ 2 * a ^ 2 +
      ((conwaySC a b c * Y ^ 2 + conwaySB a b c * Z ^ 2 - 2 * a ^ 2 * X ^ 2) * sSq +
        a ^ 2 * conwaySA a b c) *
      ((conwaySA a b c * Z ^ 2 + conwaySC a b c * X ^ 2 - 2 * b ^ 2 * Y ^ 2) * sSq +
        b ^ 2 * conwaySB a b c) * conwaySC a b c -
      heronPoly16 a b c ^ 2 * Z ^ 2 * sSq =
    heronPoly16 a b c *
      (tripolarF a b c X Y Z * sSq ^ 2 - 2 * tripolarM a b c X Y Z * sSq + (a * b * c) ^ 2) := by
  simp only [tripolarF_apply, tripolarM_apply, heronPoly16_apply,
    conwaySA_apply, conwaySB_apply, conwaySC_apply]
  ring

private lemma tripolarCoord_weighted_sq_sum (a b c X Y Z area sSq : ℝ)
    (harea : area ≠ 0) :
    tripolarCoordA a b c X Y Z area sSq * X ^ 2 +
      tripolarCoordB a b c X Y Z area sSq * Y ^ 2 +
      tripolarCoordC a b c X Y Z area sSq * Z ^ 2 =
      2 * (tripolarM a b c X Y Z - tripolarF a b c X Y Z * sSq) / (16 * area ^ 2) := by
  have hden : 16 * area ^ 2 ≠ 0 := by positivity
  simp only [tripolarCoordA_apply, tripolarCoordB_apply, tripolarCoordC_apply]
  have hid :
      ((conwaySC a b c * Y ^ 2 + conwaySB a b c * Z ^ 2 - 2 * a ^ 2 * X ^ 2) * sSq +
          a ^ 2 * conwaySA a b c) * X ^ 2 +
        ((conwaySA a b c * Z ^ 2 + conwaySC a b c * X ^ 2 - 2 * b ^ 2 * Y ^ 2) * sSq +
          b ^ 2 * conwaySB a b c) * Y ^ 2 +
        ((conwaySB a b c * X ^ 2 + conwaySA a b c * Y ^ 2 - 2 * c ^ 2 * Z ^ 2) * sSq +
          c ^ 2 * conwaySC a b c) * Z ^ 2 =
      2 * (tripolarM a b c X Y Z - tripolarF a b c X Y Z * sSq) := by
    simp only [tripolarM_apply, tripolarF_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]
    ring
  field_simp [hden]
  linarith

section TriangleHeronAndCircumcenter

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Heron's identity connecting `heronPoly16` of the side lengths of an `Affine.Triangle` to
$16 \cdot T.\mathrm{volume}^2$. -/
theorem heronPoly16_eq_sixteen_mul_volume_sq (T : Affine.Triangle ℝ P) :
    heronPoly16 (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) = 16 * T.volume ^ 2 := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  have hvol := T.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hlaw := EuclideanGeometry.law_cos B A C
  have hsc := Real.sin_sq_add_cos_sq (∠ B A C)
  have hcos : 2 * dist C A * dist A B * Real.cos (∠ B A C) =
      dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2 := by
    have hlaw' : dist B C ^ 2 = dist A B ^ 2 + dist C A ^ 2 -
        2 * dist A B * dist C A * Real.cos (∠ B A C) := by
      simpa only [A, B, C, dist_comm B A, dist_comm C A, ← pow_two] using hlaw
    linarith
  have hvol' : 4 * T.volume = 2 * dist C A * dist A B * Real.sin (∠ B A C) := by
    rw [hvol, dist_comm B A, dist_comm A C]
    ring
  rw [heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply]
  change 4 * dist C A ^ 2 * dist A B ^ 2 - (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) ^ 2 =
    16 * T.volume ^ 2
  calc 4 * dist C A ^ 2 * dist A B ^ 2 - (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) ^ 2
      = 4 * dist C A ^ 2 * dist A B ^ 2 -
          (2 * dist C A * dist A B * Real.cos (∠ B A C)) ^ 2 := by rw [hcos]
    _ = 4 * dist C A ^ 2 * dist A B ^ 2 * (1 - Real.cos (∠ B A C) ^ 2) := by ring
    _ = 4 * dist C A ^ 2 * dist A B ^ 2 * Real.sin (∠ B A C) ^ 2 := by
        rw [show 1 - Real.cos (∠ B A C) ^ 2 = Real.sin (∠ B A C) ^ 2 by linarith]
    _ = (2 * dist C A * dist A B * Real.sin (∠ B A C)) ^ 2 := by ring
    _ = (4 * T.volume) ^ 2 := by rw [← hvol']
    _ = 16 * T.volume ^ 2 := by ring

private lemma strict_triangle_ineq_of_triangle (T : Affine.Triangle ℝ P) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < c + a ∧ c < a + b := by
  have ha : 0 < dist (T.points 1) (T.points 2) :=
    dist_pos.mpr (T.independent.injective.ne (by decide))
  have hb : 0 < dist (T.points 2) (T.points 0) :=
    dist_pos.mpr (T.independent.injective.ne (by decide))
  have hc : 0 < dist (T.points 0) (T.points 1) :=
    dist_pos.mpr (T.independent.injective.ne (by decide))
  have hhh : 0 < heronPoly16 (dist (T.points 1) (T.points 2))
      (dist (T.points 2) (T.points 0)) (dist (T.points 0) (T.points 1)) := by
    rw [heronPoly16_eq_sixteen_mul_volume_sq]
    have hv := T.volume_pos
    positivity
  rw [heronPoly16_eq_factored] at hhh
  have hab : dist (T.points 1) (T.points 2) ≤
      dist (T.points 2) (T.points 0) + dist (T.points 0) (T.points 1) := by
    linarith [dist_triangle (T.points 1) (T.points 0) (T.points 2),
      dist_comm (T.points 1) (T.points 0), dist_comm (T.points 0) (T.points 2)]
  have hbc : dist (T.points 2) (T.points 0) ≤
      dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) := by
    linarith [dist_triangle (T.points 2) (T.points 1) (T.points 0),
      dist_comm (T.points 2) (T.points 1), dist_comm (T.points 1) (T.points 0)]
  have hca : dist (T.points 0) (T.points 1) ≤
      dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) := by
    linarith [dist_triangle (T.points 0) (T.points 2) (T.points 1),
      dist_comm (T.points 0) (T.points 2), dist_comm (T.points 2) (T.points 1)]
  have hpos_sum : 0 < dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
      dist (T.points 0) (T.points 1) := by linarith
  have hne1 : -dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) +
      dist (T.points 0) (T.points 1) ≠ 0 := fun h ↦ by rw [h] at hhh; norm_num at hhh
  have hne2 : dist (T.points 1) (T.points 2) - dist (T.points 2) (T.points 0) +
      dist (T.points 0) (T.points 1) ≠ 0 := fun h ↦ by rw [h] at hhh; norm_num at hhh
  have hne3 : dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) -
      dist (T.points 0) (T.points 1) ≠ 0 := fun h ↦ by rw [h] at hhh; norm_num at hhh
  exact ⟨ha, hb, hc, lt_of_le_of_ne hab (fun h ↦ hne1 (by linarith)),
    lt_of_le_of_ne hbc (fun h ↦ hne2 (by linarith)),
    lt_of_le_of_ne hca (fun h ↦ hne3 (by linarith))⟩

private lemma circumradius_sq_sub_dist_circumcenter_sq (T : Affine.Triangle ℝ P)
    {ρa ρb ρc : ℝ} (hsum : ρa + ρb + ρc = 1) :
    T.circumradius ^ 2 -
        dist (baryPoint (T.points 0) (T.points 1) (T.points 2) ρa ρb ρc) T.circumcenter ^ 2 =
      ρa * dist (baryPoint (T.points 0) (T.points 1) (T.points 2) ρa ρb ρc) (T.points 0) ^ 2 +
        ρb * dist (baryPoint (T.points 0) (T.points 1) (T.points 2) ρa ρb ρc) (T.points 1) ^ 2 +
        ρc * dist (baryPoint (T.points 0) (T.points 1) (T.points 2) ρa ρb ρc) (T.points 2) ^ 2 := by
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set Q := baryPoint A B C ρa ρb ρc
  set O := T.circumcenter
  have hR0 : ‖A -ᵥ O‖ ^ 2 = T.circumradius ^ 2 := by
    rw [← dist_eq_norm_vsub V, T.dist_circumcenter_eq_circumradius 0]
  have hR1 : ‖B -ᵥ O‖ ^ 2 = T.circumradius ^ 2 := by
    rw [← dist_eq_norm_vsub V, T.dist_circumcenter_eq_circumradius 1]
  have hR2 : ‖C -ᵥ O‖ ^ 2 = T.circumradius ^ 2 := by
    rw [← dist_eq_norm_vsub V, T.dist_circumcenter_eq_circumradius 2]
  have hQO : Q -ᵥ O = ρa • (A -ᵥ O) + ρb • (B -ᵥ O) + ρc • (C -ᵥ O) := by
    rw [baryPoint_vsub_right A B C O (hsum ▸ one_ne_zero), hsum, inv_one, one_mul, one_mul, one_mul]
  have hinner : ρa * ⟪Q -ᵥ O, A -ᵥ O⟫ + ρb * ⟪Q -ᵥ O, B -ᵥ O⟫ + ρc * ⟪Q -ᵥ O, C -ᵥ O⟫ =
      ‖Q -ᵥ O‖ ^ 2 := by
    calc ρa * ⟪Q -ᵥ O, A -ᵥ O⟫ + ρb * ⟪Q -ᵥ O, B -ᵥ O⟫ + ρc * ⟪Q -ᵥ O, C -ᵥ O⟫
        = ⟪Q -ᵥ O, ρa • (A -ᵥ O) + ρb • (B -ᵥ O) + ρc • (C -ᵥ O)⟫ := by
          simp only [inner_add_right, real_inner_smul_right]
      _ = ⟪Q -ᵥ O, Q -ᵥ O⟫ := by rw [← hQO]
      _ = ‖Q -ᵥ O‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hd (X : P) (hX : ‖X -ᵥ O‖ ^ 2 = T.circumradius ^ 2) :
      dist Q X ^ 2 = ‖Q -ᵥ O‖ ^ 2 - 2 * ⟪Q -ᵥ O, X -ᵥ O⟫ + T.circumradius ^ 2 := by
    rw [dist_eq_norm_vsub V, show Q -ᵥ X = (Q -ᵥ O) - (X -ᵥ O) from
      (vsub_sub_vsub_cancel_right Q X O).symm, norm_sub_sq_real, hX]
  rw [hd A hR0, hd B hR1, hd C hR2, dist_eq_norm_vsub V Q O]
  linear_combination 2 * hinner - (‖Q -ᵥ O‖ ^ 2 + T.circumradius ^ 2) * hsum

private lemma tripolar_dist_sq_from_poly {num H sSq xSq : ℝ} (hH : H ≠ 0)
    (h : num * H ^ 2 - H ^ 2 * (sSq * xSq) = 0) : num = sSq * xSq := by
  have hmul : (num - sSq * xSq) * H ^ 2 = 0 := by linarith
  linarith [(mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hH)]

private lemma tripolar_baryPoint_dist_eq_of_quad (T : Affine.Triangle ℝ P)
    {X Y Z sSq : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hsSq : 0 ≤ sSq)
    (hquad : tripolarF (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) X Y Z * sSq ^ 2 -
      2 * tripolarM (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) X Y Z * sSq +
      (dist (T.points 1) (T.points 2) * dist (T.points 2) (T.points 0) *
        dist (T.points 0) (T.points 1)) ^ 2 = 0) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    let area := T.volume
    let Q := baryPoint (T.points 0) (T.points 1) (T.points 2)
      (tripolarCoordA a b c X Y Z area sSq) (tripolarCoordB a b c X Y Z area sSq)
      (tripolarCoordC a b c X Y Z area sSq)
    dist Q (T.points 0) = Real.sqrt sSq * X ∧
    dist Q (T.points 1) = Real.sqrt sSq * Y ∧
    dist Q (T.points 2) = Real.sqrt sSq * Z := by
  intro a b c area Q
  have harea_pos : 0 < area := T.volume_pos
  have hden : 16 * area ^ 2 ≠ 0 := by positivity
  have hheron : 16 * area ^ 2 = heronPoly16 a b c :=
    (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  have hH_ne : heronPoly16 a b c ≠ 0 := by rw [← hheron]; positivity
  have hsum : tripolarCoordA a b c X Y Z area sSq + tripolarCoordB a b c X Y Z area sSq +
      tripolarCoordC a b c X Y Z area sSq = 1 :=
    tripolarCoord_sum_eq_one sSq harea_pos.ne' hheron
  have hsqrt : Real.sqrt sSq ^ 2 = sSq := Real.sq_sqrt hsSq
  have hr : heronPoly16 a b c * (tripolarF a b c X Y Z * sSq ^ 2 -
      2 * tripolarM a b c X Y Z * sSq + (a * b * c) ^ 2) = 0 := by
    rw [hquad, mul_zero]
  rw [← hheron] at hr
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hX), mul_pow, hsqrt,
      dist_baryPoint_A_sq (T.points 0) (T.points 1) (T.points 2) hsum]
    refine tripolar_dist_sq_from_poly hH_ne ?_
    simp only [tripolarCoordB_apply, tripolarCoordC_apply, halfConwaySA_apply, ← hheron]
    have hid := tripolarCoord_distA_poly a b c X Y Z sSq
    rw [← hheron] at hid
    change _ = 0
    field_simp [hden]
    linarith [hid, hr]
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hY), mul_pow, hsqrt,
      dist_baryPoint_B_sq (T.points 0) (T.points 1) (T.points 2) hsum]
    refine tripolar_dist_sq_from_poly hH_ne ?_
    simp only [tripolarCoordA_apply, tripolarCoordC_apply, halfConwaySB_apply, ← hheron]
    have hid := tripolarCoord_distB_poly a b c X Y Z sSq
    rw [← hheron] at hid
    change _ = 0
    field_simp [hden]
    linarith [hid, hr]
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hZ), mul_pow, hsqrt,
      dist_baryPoint_C_sq (T.points 0) (T.points 1) (T.points 2) hsum]
    refine tripolar_dist_sq_from_poly hH_ne ?_
    simp only [tripolarCoordA_apply, tripolarCoordB_apply, halfConwaySC_apply, ← hheron]
    have hid := tripolarCoord_distC_poly a b c X Y Z sSq
    rw [← hheron] at hid
    change _ = 0
    field_simp [hden]
    linarith [hid, hr]

/-- Repaired tripolar-to-barycentric existence theorem (interior-to-circumsphere root $s_-^2$):
for any triangle $T$ with side lengths $(a, b, c)$, area $\mathrm{area} = T.\mathrm{volume}$,
and $X, Y, Z > 0$ with $16 \widetilde{\mathrm{area}}^2 = H_{16}(Xa, Yb, Zc)$
($\widetilde{\mathrm{area}} \ge 0$), we have $0 < s_-^2$, the barycentric point $P_-$ with
weights $(\rho_a(s_-^2), \rho_b(s_-^2), \rho_c(s_-^2))$ realizes distances
$(s_- X, s_- Y, s_- Z)$ from $(A, B, C)$, and $P_-$ lies inside $T.\mathrm{circumsphere}$
(strictly inside when $\widetilde{\mathrm{area}} > 0$). -/
theorem tripolar_solution_minus (T : Affine.Triangle ℝ P)
    {X Y Z areaTilde : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hareaT0 : 0 ≤ areaTilde)
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (X * dist (T.points 1) (T.points 2))
        (Y * dist (T.points 2) (T.points 0)) (Z * dist (T.points 0) (T.points 1))) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    let area := T.volume
    let sSq := tripolarScaleSqMinus a b c X Y Z area areaTilde
    let P_minus := baryPoint (T.points 0) (T.points 1) (T.points 2)
      (tripolarCoordA a b c X Y Z area sSq) (tripolarCoordB a b c X Y Z area sSq)
      (tripolarCoordC a b c X Y Z area sSq)
    0 < sSq ∧
    dist P_minus (T.points 0) = Real.sqrt sSq * X ∧
    dist P_minus (T.points 1) = Real.sqrt sSq * Y ∧
    dist P_minus (T.points 2) = Real.sqrt sSq * Z ∧
    dist P_minus T.circumcenter ≤ T.circumradius ∧
    (0 < areaTilde → dist P_minus T.circumcenter < T.circumradius) := by
  intro a b c area sSq P_minus
  obtain ⟨ha, hb, hc, habc, hbca, hcab⟩ := strict_triangle_ineq_of_triangle T
  have harea_pos : 0 < area := T.volume_pos
  have hheron : 16 * area ^ 2 = heronPoly16 a b c :=
    (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  have hhT : 0 ≤ heronPoly16 (X * a) (Y * b) (Z * c) := by rw [← hareaT]; positivity
  obtain ⟨hXa, hYb, hZc⟩ := heronPoly16_nonneg_imp_triangle_ineq
    (mul_pos hX ha) (mul_pos hY hb) (mul_pos hZ hc) hhT
  have hMpos := tripolarM_pos ha hb hc habc hbca hcab hX hY hZ hXa hYb hZc
  have hden : 0 < tripolarM a b c X Y Z + 8 * area * areaTilde := by positivity
  have hsSq_pos : 0 < sSq := by
    dsimp only [sSq]; rw [tripolarScaleSqMinus_apply]; positivity
  have hdisc : (tripolarM a b c X Y Z + 8 * area * areaTilde) *
      (tripolarM a b c X Y Z - 8 * area * areaTilde) =
      (a * b * c) ^ 2 * tripolarF a b c X Y Z := by
    have hid := tripolarM_sq_sub_eq a b c X Y Z
    rw [← hheron, ← hareaT] at hid
    linarith
  have hF_sSq : tripolarF a b c X Y Z * sSq = tripolarM a b c X Y Z - 8 * area * areaTilde := by
    dsimp only [sSq]; rw [tripolarScaleSqMinus_apply]
    have habc_ne : (a * b * c) ^ 2 ≠ 0 := by positivity
    field_simp [hden.ne']
    linarith [hdisc]
  have hquad : tripolarF a b c X Y Z * sSq ^ 2 - 2 * tripolarM a b c X Y Z * sSq +
      (a * b * c) ^ 2 = 0 := by
    have h1 : sSq * (tripolarM a b c X Y Z + 8 * area * areaTilde) = (a * b * c) ^ 2 := by
      dsimp only [sSq]; rw [tripolarScaleSqMinus_apply, div_mul_cancel₀ _ hden.ne']
    calc tripolarF a b c X Y Z * sSq ^ 2 - 2 * tripolarM a b c X Y Z * sSq + (a * b * c) ^ 2
        = (tripolarF a b c X Y Z * sSq) * sSq - 2 * tripolarM a b c X Y Z * sSq +
            sSq * (tripolarM a b c X Y Z + 8 * area * areaTilde) := by rw [h1]; ring
      _ = (tripolarM a b c X Y Z - 8 * area * areaTilde) * sSq -
            2 * tripolarM a b c X Y Z * sSq +
            sSq * (tripolarM a b c X Y Z + 8 * area * areaTilde) := by rw [hF_sSq]
      _ = 0 := by ring
  obtain ⟨hdA, hdB, hdC⟩ := tripolar_baryPoint_dist_eq_of_quad T hX.le hY.le hZ.le hsSq_pos.le
    hquad
  have hsum : tripolarCoordA a b c X Y Z area sSq + tripolarCoordB a b c X Y Z area sSq +
      tripolarCoordC a b c X Y Z area sSq = 1 :=
    tripolarCoord_sum_eq_one sSq harea_pos.ne' hheron
  have hcirc_sq : T.circumradius ^ 2 - dist P_minus T.circumcenter ^ 2 =
      sSq * areaTilde / area := by
    rw [circumradius_sq_sub_dist_circumcenter_sq T hsum, hdA, hdB, hdC]
    have hsq_sum :
        tripolarCoordA a b c X Y Z area sSq * (Real.sqrt sSq * X) ^ 2 +
          tripolarCoordB a b c X Y Z area sSq * (Real.sqrt sSq * Y) ^ 2 +
          tripolarCoordC a b c X Y Z area sSq * (Real.sqrt sSq * Z) ^ 2 =
        sSq * (tripolarCoordA a b c X Y Z area sSq * X ^ 2 +
          tripolarCoordB a b c X Y Z area sSq * Y ^ 2 +
          tripolarCoordC a b c X Y Z area sSq * Z ^ 2) := by
      simp_rw [mul_pow, Real.sq_sqrt hsSq_pos.le]; ring
    rw [hsq_sum, tripolarCoord_weighted_sq_sum a b c X Y Z area sSq harea_pos.ne',
      hF_sSq]
    field_simp [harea_pos.ne']
    ring
  have hRnn : 0 ≤ T.circumradius := by
    rw [← T.dist_circumcenter_eq_circumradius 0]; exact dist_nonneg
  have hle : dist P_minus T.circumcenter ≤ T.circumradius := by
    have hnn : 0 ≤ sSq * areaTilde / area := by positivity
    exact (sq_le_sq₀ dist_nonneg hRnn).mp (by linarith)
  refine ⟨hsSq_pos, hdA, hdB, hdC, hle, fun hareaT_pos ↦ ?_⟩
  have hpos : 0 < sSq * areaTilde / area := by positivity
  exact (sq_lt_sq₀ dist_nonneg hRnn).mp (by linarith)

/-- Repaired tripolar-to-barycentric existence theorem (exterior-to-circumsphere root $s_+^2$):
for any triangle $T$ with side lengths $(a, b, c)$, area $\mathrm{area} = T.\mathrm{volume}$,
and $X, Y, Z > 0$ with $\neg(X = Y \land Y = Z)$ and
$16 \widetilde{\mathrm{area}}^2 = H_{16}(Xa, Yb, Zc)$ ($\widetilde{\mathrm{area}} \ge 0$),
we have $0 < s_+^2 = (M + 8\,\mathrm{area}\,\widetilde{\mathrm{area}}) / F$, the barycentric
point $P_+$ with weights $(\rho_a(s_+^2), \rho_b(s_+^2), \rho_c(s_+^2))$ realizes distances
$(s_+ X, s_+ Y, s_+ Z)$ from $(A, B, C)$, and $P_+$ lies outside $T.\mathrm{circumsphere}$
(strictly outside when $\widetilde{\mathrm{area}} > 0$). -/
theorem tripolar_solution_plus (T : Affine.Triangle ℝ P)
    {X Y Z areaTilde : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hareaT0 : 0 ≤ areaTilde)
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (X * dist (T.points 1) (T.points 2))
        (Y * dist (T.points 2) (T.points 0)) (Z * dist (T.points 0) (T.points 1)))
    (hne : ¬(X = Y ∧ Y = Z)) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    let area := T.volume
    let sSq := tripolarScaleSqPlus a b c X Y Z area areaTilde
    let P_plus := baryPoint (T.points 0) (T.points 1) (T.points 2)
      (tripolarCoordA a b c X Y Z area sSq) (tripolarCoordB a b c X Y Z area sSq)
      (tripolarCoordC a b c X Y Z area sSq)
    0 < sSq ∧
    sSq = (tripolarM a b c X Y Z + 8 * area * areaTilde) / tripolarF a b c X Y Z ∧
    dist P_plus (T.points 0) = Real.sqrt sSq * X ∧
    dist P_plus (T.points 1) = Real.sqrt sSq * Y ∧
    dist P_plus (T.points 2) = Real.sqrt sSq * Z ∧
    T.circumradius ≤ dist P_plus T.circumcenter ∧
    (0 < areaTilde → T.circumradius < dist P_plus T.circumcenter) := by
  intro a b c area sSq P_plus
  obtain ⟨ha, hb, hc, habc, hbca, hcab⟩ := strict_triangle_ineq_of_triangle T
  have harea_pos : 0 < area := T.volume_pos
  have hheron : 16 * area ^ 2 = heronPoly16 a b c :=
    (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  have hpedoe := pedoe_inequality_strict ha hb hc habc hbca hcab hX hY hZ hheron hareaT hne
  have hFpos := (tripolarF_pos_iff ha hb hc habc hbca hcab hX.le hY.le hZ.le).mpr hne
  have hden : 0 < tripolarM a b c X Y Z - 8 * area * areaTilde := sub_pos.mpr hpedoe
  have hsSq_pos : 0 < sSq := by
    dsimp only [sSq]; rw [tripolarScaleSqPlus_apply]; positivity
  have hdisc : (tripolarM a b c X Y Z + 8 * area * areaTilde) *
      (tripolarM a b c X Y Z - 8 * area * areaTilde) =
      (a * b * c) ^ 2 * tripolarF a b c X Y Z := by
    have hid := tripolarM_sq_sub_eq a b c X Y Z
    rw [← hheron, ← hareaT] at hid
    linarith
  have hsSq_alt : sSq = (tripolarM a b c X Y Z + 8 * area * areaTilde) /
      tripolarF a b c X Y Z := by
    dsimp only [sSq]; rw [tripolarScaleSqPlus_apply, div_eq_div_iff hden.ne' hFpos.ne']
    linarith [hdisc]
  have hF_sSq : tripolarF a b c X Y Z * sSq = tripolarM a b c X Y Z + 8 * area * areaTilde := by
    rw [hsSq_alt, mul_div_cancel₀ _ hFpos.ne']
  have hquad : tripolarF a b c X Y Z * sSq ^ 2 - 2 * tripolarM a b c X Y Z * sSq +
      (a * b * c) ^ 2 = 0 := by
    have h1 : sSq * (tripolarM a b c X Y Z - 8 * area * areaTilde) = (a * b * c) ^ 2 := by
      dsimp only [sSq]; rw [tripolarScaleSqPlus_apply, div_mul_cancel₀ _ hden.ne']
    calc tripolarF a b c X Y Z * sSq ^ 2 - 2 * tripolarM a b c X Y Z * sSq + (a * b * c) ^ 2
        = (tripolarF a b c X Y Z * sSq) * sSq - 2 * tripolarM a b c X Y Z * sSq +
            sSq * (tripolarM a b c X Y Z - 8 * area * areaTilde) := by rw [h1]; ring
      _ = (tripolarM a b c X Y Z + 8 * area * areaTilde) * sSq -
            2 * tripolarM a b c X Y Z * sSq +
            sSq * (tripolarM a b c X Y Z - 8 * area * areaTilde) := by rw [hF_sSq]
      _ = 0 := by ring
  obtain ⟨hdA, hdB, hdC⟩ := tripolar_baryPoint_dist_eq_of_quad T hX.le hY.le hZ.le hsSq_pos.le
    hquad
  have hsum : tripolarCoordA a b c X Y Z area sSq + tripolarCoordB a b c X Y Z area sSq +
      tripolarCoordC a b c X Y Z area sSq = 1 :=
    tripolarCoord_sum_eq_one sSq harea_pos.ne' hheron
  have hcirc_sq : T.circumradius ^ 2 - dist P_plus T.circumcenter ^ 2 =
      -(sSq * areaTilde / area) := by
    rw [circumradius_sq_sub_dist_circumcenter_sq T hsum, hdA, hdB, hdC]
    have hsq_sum :
        tripolarCoordA a b c X Y Z area sSq * (Real.sqrt sSq * X) ^ 2 +
          tripolarCoordB a b c X Y Z area sSq * (Real.sqrt sSq * Y) ^ 2 +
          tripolarCoordC a b c X Y Z area sSq * (Real.sqrt sSq * Z) ^ 2 =
        sSq * (tripolarCoordA a b c X Y Z area sSq * X ^ 2 +
          tripolarCoordB a b c X Y Z area sSq * Y ^ 2 +
          tripolarCoordC a b c X Y Z area sSq * Z ^ 2) := by
      simp_rw [mul_pow, Real.sq_sqrt hsSq_pos.le]; ring
    rw [hsq_sum, tripolarCoord_weighted_sq_sum a b c X Y Z area sSq harea_pos.ne',
      hF_sSq]
    field_simp [harea_pos.ne']
    ring
  have hRnn : 0 ≤ T.circumradius := by
    rw [← T.dist_circumcenter_eq_circumradius 0]; exact dist_nonneg
  have hle : T.circumradius ≤ dist P_plus T.circumcenter := by
    have hnn : 0 ≤ sSq * areaTilde / area := by positivity
    exact (sq_le_sq₀ hRnn dist_nonneg).mp (by linarith)
  refine ⟨hsSq_pos, hsSq_alt, hdA, hdB, hdC, hle, fun hareaT_pos ↦ ?_⟩
  have hpos : 0 < sSq * areaTilde / area := by positivity
  exact (sq_lt_sq₀ hRnn dist_nonneg).mp (by linarith)

private lemma triangle_baryPoint_orthBaryCoord_eq (T : Affine.Triangle ℝ P)
    {pt : P} (hpt : pt ∈ affineSpan ℝ (Set.range T.points)) :
    baryPoint (T.points 0) (T.points 1) (T.points 2)
      (orthBaryCoord (triangle_affineIndependent T) 0 pt)
      (orthBaryCoord (triangle_affineIndependent T) 1 pt)
      (orthBaryCoord (triangle_affineIndependent T) 2 pt) = pt := by
  have hr : ![T.points 0, T.points 1, T.points 2] = T.points := by
    ext i; fin_cases i <;> rfl
  have hspan : pt ∈ affineSpan ℝ (Set.range ![T.points 0, T.points 1, T.points 2]) := by
    rwa [hr]
  rw [baryPoint_orthBaryCoord (triangle_affineIndependent T) pt,
    triangleOrthProj_of_mem_affineSpan (T.points 0) (T.points 1) (T.points 2) hspan]

private lemma orthBaryCoord_eq_tripolarCoord_of_mem_affineSpan (T : Affine.Triangle ℝ P)
    {pt : P} (hpt : pt ∈ affineSpan ℝ (Set.range T.points))
    {X Y Z s : ℝ} (hA : dist pt (T.points 0) = s * X)
    (hB : dist pt (T.points 1) = s * Y) (hC : dist pt (T.points 2) = s * Z) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    let h := triangle_affineIndependent T
    orthBaryCoord h 0 pt = tripolarCoordA a b c X Y Z T.volume (s ^ 2) ∧
    orthBaryCoord h 1 pt = tripolarCoordB a b c X Y Z T.volume (s ^ 2) ∧
    orthBaryCoord h 2 pt = tripolarCoordC a b c X Y Z T.volume (s ^ 2) := by
  intro a b c h
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set ρa := orthBaryCoord h 0 pt
  set ρb := orthBaryCoord h 1 pt
  set ρc := orthBaryCoord h 2 pt
  have hsum : ρa + ρb + ρc = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord h pt
  have hpt_eq : baryPoint A B C ρa ρb ρc = pt :=
    triangle_baryPoint_orthBaryCoord_eq T hpt
  have hvsubA : pt -ᵥ A = ρb • (B -ᵥ A) + ρc • (C -ᵥ A) := by
    rw [← hpt_eq, baryPoint_vsub_right A B C A (hsum ▸ one_ne_zero), hsum, inv_one,
      one_mul, one_mul, one_mul, vsub_self, smul_zero, zero_add]
  have h2SA : 2 * ⟪B -ᵥ A, C -ᵥ A⟫ = conwaySA a b c := by
    rw [← innerFactorA_apply, two_mul_innerFactorA, conwaySA_apply]; ring
  have h2AB : 2 * ⟪pt -ᵥ A, B -ᵥ A⟫ = c ^ 2 + s ^ 2 * X ^ 2 - s ^ 2 * Y ^ 2 := by
    have hlaw : dist pt B ^ 2 = dist pt A ^ 2 + dist B A ^ 2 - 2 * ⟪pt -ᵥ A, B -ᵥ A⟫ := by
      rw [dist_eq_norm_vsub V pt B, dist_eq_norm_vsub V pt A, dist_eq_norm_vsub V B A,
        show pt -ᵥ B = (pt -ᵥ A) - (B -ᵥ A) from (vsub_sub_vsub_cancel_right pt B A).symm,
        norm_sub_sq_real]
      ring
    rw [hA, hB, dist_comm B A] at hlaw
    linarith
  have h2AC : 2 * ⟪pt -ᵥ A, C -ᵥ A⟫ = b ^ 2 + s ^ 2 * X ^ 2 - s ^ 2 * Z ^ 2 := by
    have hlaw : dist pt C ^ 2 = dist pt A ^ 2 + dist C A ^ 2 - 2 * ⟪pt -ᵥ A, C -ᵥ A⟫ := by
      rw [dist_eq_norm_vsub V pt C, dist_eq_norm_vsub V pt A, dist_eq_norm_vsub V C A,
        show pt -ᵥ C = (pt -ᵥ A) - (C -ᵥ A) from (vsub_sub_vsub_cancel_right pt C A).symm,
        norm_sub_sq_real]
      ring
    rw [hA, hC] at hlaw
    linarith
  have heqB : 2 * c ^ 2 * ρb + conwaySA a b c * ρc =
      c ^ 2 + s ^ 2 * X ^ 2 - s ^ 2 * Y ^ 2 := by
    have h1 : 2 * ⟪pt -ᵥ A, B -ᵥ A⟫ =
        2 * ρb * ‖B -ᵥ A‖ ^ 2 + ρc * (2 * ⟪B -ᵥ A, C -ᵥ A⟫) := by
      rw [hvsubA, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm (C -ᵥ A) (B -ᵥ A)]
      ring
    rw [← dist_eq_norm_vsub V B A, dist_comm B A, h2SA, h2AB] at h1
    linarith
  have heqC : conwaySA a b c * ρb + 2 * b ^ 2 * ρc =
      b ^ 2 + s ^ 2 * X ^ 2 - s ^ 2 * Z ^ 2 := by
    have h1 : 2 * ⟪pt -ᵥ A, C -ᵥ A⟫ =
        ρb * (2 * ⟪B -ᵥ A, C -ᵥ A⟫) + 2 * ρc * ‖C -ᵥ A‖ ^ 2 := by
      rw [hvsubA, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
    rw [← dist_eq_norm_vsub V C A, h2SA, h2AC] at h1
    linarith
  have harea_pos : 0 < T.volume := T.volume_pos
  have hden : 16 * T.volume ^ 2 ≠ 0 := by positivity
  have hheron : 16 * T.volume ^ 2 = heronPoly16 a b c :=
    (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  have h4bc : 4 * b ^ 2 * c ^ 2 - conwaySA a b c ^ 2 = 16 * T.volume ^ 2 := by
    rw [hheron, heronPoly16_eq_four_mul_sq_sub_conwaySA_sq]
  have hρb : ρb = tripolarCoordB a b c X Y Z T.volume (s ^ 2) := by
    rw [tripolarCoordB_apply, eq_div_iff hden]
    have hcomb : (4 * b ^ 2 * c ^ 2 - conwaySA a b c ^ 2) * ρb =
        2 * b ^ 2 * (c ^ 2 + s ^ 2 * X ^ 2 - s ^ 2 * Y ^ 2) -
          conwaySA a b c * (b ^ 2 + s ^ 2 * X ^ 2 - s ^ 2 * Z ^ 2) := by
      linear_combination 2 * b ^ 2 * heqB - conwaySA a b c * heqC
    rw [h4bc] at hcomb
    rw [mul_comm ρb, hcomb]
    simp only [conwaySA_apply, conwaySB_apply, conwaySC_apply]
    ring
  have hρc : ρc = tripolarCoordC a b c X Y Z T.volume (s ^ 2) := by
    rw [tripolarCoordC_apply, eq_div_iff hden]
    have hcomb : (4 * b ^ 2 * c ^ 2 - conwaySA a b c ^ 2) * ρc =
        2 * c ^ 2 * (b ^ 2 + s ^ 2 * X ^ 2 - s ^ 2 * Z ^ 2) -
          conwaySA a b c * (c ^ 2 + s ^ 2 * X ^ 2 - s ^ 2 * Y ^ 2) := by
      linear_combination 2 * c ^ 2 * heqC - conwaySA a b c * heqB
    rw [h4bc] at hcomb
    rw [mul_comm ρc, hcomb]
    simp only [conwaySA_apply, conwaySB_apply, conwaySC_apply]
    ring
  have hsum_tri : tripolarCoordA a b c X Y Z T.volume (s ^ 2) +
      tripolarCoordB a b c X Y Z T.volume (s ^ 2) +
      tripolarCoordC a b c X Y Z T.volume (s ^ 2) = 1 :=
    tripolarCoord_sum_eq_one (s ^ 2) harea_pos.ne' hheron
  have hρa : ρa = tripolarCoordA a b c X Y Z T.volume (s ^ 2) := by linarith
  exact ⟨hρa, hρb, hρc⟩

/-- Converse of the tripolar-to-barycentric theorem for any point `pt` in the affine span of
$T$: if $d(\mathrm{pt}, A) = s X$, $d(\mathrm{pt}, B) = s Y$, $d(\mathrm{pt}, C) = s Z$ with
$X, Y, Z > 0$, then $s > 0$, $H_{16}(Xa, Yb, Zc) \ge 0$, $s^2 \in \{s_-^2, s_+^2\}$ (with
$s_+^2$ possible only when $\neg(X = Y \land Y = Z)$), and the normalized barycentric
coordinates `orthBaryCoord` of `pt` equal `(tripolarCoordA, tripolarCoordB, tripolarCoordC)`
at `s ^ 2`. -/
theorem tripolar_converse_of_mem_affineSpan (T : Affine.Triangle ℝ P)
    {pt : P} (hpt : pt ∈ affineSpan ℝ (Set.range T.points))
    {X Y Z s : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hA : dist pt (T.points 0) = s * X)
    (hB : dist pt (T.points 1) = s * Y)
    (hC : dist pt (T.points 2) = s * Z) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    let areaTilde := Real.sqrt (heronPoly16 (X * a) (Y * b) (Z * c)) / 4
    let h := triangle_affineIndependent T
    0 < s ∧
    0 ≤ heronPoly16 (X * a) (Y * b) (Z * c) ∧
    (s ^ 2 = tripolarScaleSqMinus a b c X Y Z T.volume areaTilde ∨
      (¬(X = Y ∧ Y = Z) ∧ s ^ 2 = tripolarScaleSqPlus a b c X Y Z T.volume areaTilde)) ∧
    orthBaryCoord h 0 pt = tripolarCoordA a b c X Y Z T.volume (s ^ 2) ∧
    orthBaryCoord h 1 pt = tripolarCoordB a b c X Y Z T.volume (s ^ 2) ∧
    orthBaryCoord h 2 pt = tripolarCoordC a b c X Y Z T.volume (s ^ 2) := by
  intro a b c areaTilde h
  obtain ⟨ha, hb, hc, habc, hbca, hcab⟩ := strict_triangle_ineq_of_triangle T
  have hs : 0 < s := by
    have htri : dist (T.points 0) (T.points 1) ≤ dist pt (T.points 0) + dist pt (T.points 1) := by
      linarith [dist_triangle (T.points 0) pt (T.points 1), dist_comm (T.points 0) pt]
    have hmul : 0 < s * (X + Y) := by linarith
    exact (mul_pos_iff_of_pos_right (by linarith)).mp hmul
  obtain ⟨hρa, hρb, hρc⟩ := orthBaryCoord_eq_tripolarCoord_of_mem_affineSpan T hpt hA hB hC
  have hsum : orthBaryCoord h 0 pt + orthBaryCoord h 1 pt + orthBaryCoord h 2 pt = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord h pt
  have hpt_eq : baryPoint (T.points 0) (T.points 1) (T.points 2)
      (orthBaryCoord h 0 pt) (orthBaryCoord h 1 pt) (orthBaryCoord h 2 pt) = pt :=
    triangle_baryPoint_orthBaryCoord_eq T hpt
  have harea_pos : 0 < T.volume := T.volume_pos
  have hheron : 16 * T.volume ^ 2 = heronPoly16 a b c :=
    (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  have hH_pos : 0 < heronPoly16 a b c := by rw [← hheron]; positivity
  have hdA_sq : dist pt (T.points 0) ^ 2 = (s * X) ^ 2 := by rw [hA]
  rw [← hpt_eq, dist_baryPoint_A_sq (T.points 0) (T.points 1) (T.points 2) hsum,
    hρb, hρc] at hdA_sq
  have hpoly0 : heronPoly16 a b c *
      (tripolarF a b c X Y Z * (s ^ 2) ^ 2 - 2 * tripolarM a b c X Y Z * (s ^ 2) +
        (a * b * c) ^ 2) = 0 := by
    have hden : 16 * T.volume ^ 2 ≠ 0 := by positivity
    have hid := tripolarCoord_distA_poly a b c X Y Z (s ^ 2)
    rw [← hid]
    simp only [tripolarCoordB_apply, tripolarCoordC_apply,
      halfConwaySA_apply, ← hheron] at hdA_sq ⊢
    change _ - _ = 0
    field_simp [hden] at hdA_sq ⊢
    linarith
  have hquad : tripolarF a b c X Y Z * (s ^ 2) ^ 2 - 2 * tripolarM a b c X Y Z * (s ^ 2) +
      (a * b * c) ^ 2 = 0 := (mul_eq_zero.mp hpoly0).resolve_left hH_pos.ne'
  have hsq_M : (tripolarF a b c X Y Z * s ^ 2 - tripolarM a b c X Y Z) ^ 2 =
      tripolarM a b c X Y Z ^ 2 - (a * b * c) ^ 2 * tripolarF a b c X Y Z := by
    linear_combination tripolarF a b c X Y Z * hquad
  have hhT_nn : 0 ≤ heronPoly16 (X * a) (Y * b) (Z * c) := by
    have hsq_eq : (tripolarF a b c X Y Z * s ^ 2 - tripolarM a b c X Y Z) ^ 2 =
        heronPoly16 a b c * heronPoly16 (X * a) (Y * b) (Z * c) / 4 := by
      have hid := tripolarM_sq_sub_eq a b c X Y Z
      linarith [hsq_M, hid]
    have hprod_nn : 0 ≤ heronPoly16 a b c * heronPoly16 (X * a) (Y * b) (Z * c) := by
      linarith [sq_nonneg (tripolarF a b c X Y Z * s ^ 2 - tripolarM a b c X Y Z)]
    exact nonneg_of_mul_nonneg_right hprod_nn hH_pos
  have hareaT0 : 0 ≤ areaTilde := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hareaT : 16 * areaTilde ^ 2 = heronPoly16 (X * a) (Y * b) (Z * c) := by
    dsimp only [areaTilde]; rw [div_pow, Real.sq_sqrt hhT_nn]; ring
  obtain ⟨hXa, hYb, hZc⟩ := heronPoly16_nonneg_imp_triangle_ineq
    (mul_pos hX ha) (mul_pos hY hb) (mul_pos hZ hc) hhT_nn
  have hMpos := tripolarM_pos ha hb hc habc hbca hcab hX hY hZ hXa hYb hZc
  refine ⟨hs, hhT_nn, ?_, hρa, hρb, hρc⟩
  by_cases heq : X = Y ∧ Y = Z
  · left
    have hF0 : tripolarF a b c X Y Z = 0 := by
      rw [tripolarF_eq_schur, heq.1, heq.2]; ring
    have hs2 : 2 * tripolarM a b c X Y Z * s ^ 2 = (a * b * c) ^ 2 := by
      rw [hF0, zero_mul, zero_sub] at hquad; linarith
    have hMT : tripolarM a b c X Y Z = 8 * T.volume * areaTilde := by
      have hid := tripolarM_sq_sub_eq a b c X Y Z
      rw [hF0, mul_zero, ← hheron, ← hareaT] at hid
      have hsq : tripolarM a b c X Y Z ^ 2 = (8 * T.volume * areaTilde) ^ 2 := by linarith
      exact (sq_eq_sq₀ hMpos.le (mul_nonneg (by positivity) hareaT0)).mp hsq
    dsimp only [areaTilde] at hMT ⊢
    rw [tripolarScaleSqMinus_apply, ← hMT,
      show tripolarM a b c X Y Z + tripolarM a b c X Y Z = 2 * tripolarM a b c X Y Z by ring,
      ← hs2, mul_div_cancel_left₀ _ (by linarith)]
  · have hFpos := (tripolarF_pos_iff ha hb hc habc hbca hcab hX.le hY.le hZ.le).mpr heq
    have hpedoe := pedoe_inequality_strict ha hb hc habc hbca hcab hX hY hZ hheron hareaT heq
    have hdisc : (tripolarM a b c X Y Z + 8 * T.volume * areaTilde) *
        (tripolarM a b c X Y Z - 8 * T.volume * areaTilde) =
        (a * b * c) ^ 2 * tripolarF a b c X Y Z := by
      have hid := tripolarM_sq_sub_eq a b c X Y Z
      rw [← hheron, ← hareaT] at hid
      linarith
    have hsq_root : (tripolarF a b c X Y Z * s ^ 2 - tripolarM a b c X Y Z) ^ 2 =
        (8 * T.volume * areaTilde) ^ 2 := by
      have hid := tripolarM_sq_sub_eq a b c X Y Z
      rw [← hheron, ← hareaT] at hid
      linarith [hsq_M, hid]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_root with hplus | hminus
    · right
      refine ⟨heq, ?_⟩
      rw [tripolarScaleSqPlus_apply, eq_div_iff (sub_pos.mpr hpedoe).ne']
      have hFs : tripolarF a b c X Y Z * s ^ 2 = tripolarM a b c X Y Z + 8 * T.volume * areaTilde :=
        by linarith
      have hmul := congrArg (· * (tripolarM a b c X Y Z - 8 * T.volume * areaTilde)) hFs
      rw [hdisc] at hmul
      exact mul_left_cancel₀ hFpos.ne' (by linear_combination hmul)
    · left
      rw [tripolarScaleSqMinus_apply, eq_div_iff (by positivity)]
      have hFs : tripolarF a b c X Y Z * s ^ 2 = tripolarM a b c X Y Z - 8 * T.volume * areaTilde :=
        by linarith
      have hmul := congrArg (· * (tripolarM a b c X Y Z + 8 * T.volume * areaTilde)) hFs
      rw [mul_comm (tripolarM a b c X Y Z - 8 * T.volume * areaTilde), hdisc] at hmul
      exact mul_left_cancel₀ hFpos.ne' (by linear_combination hmul)

end TriangleHeronAndCircumcenter

/-- Planar specialization of `tripolar_converse_of_mem_affineSpan` on
`EuclideanSpace ℝ (Fin 2)`, where every point automatically lies in the affine span of $T$. -/
theorem tripolar_converse_planar (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (pt : EuclideanSpace ℝ (Fin 2))
    {X Y Z s : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hA : dist pt (T.points 0) = s * X)
    (hB : dist pt (T.points 1) = s * Y)
    (hC : dist pt (T.points 2) = s * Z) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    let areaTilde := Real.sqrt (heronPoly16 (X * a) (Y * b) (Z * c)) / 4
    let h := triangle_affineIndependent T
    0 < s ∧
    0 ≤ heronPoly16 (X * a) (Y * b) (Z * c) ∧
    (s ^ 2 = tripolarScaleSqMinus a b c X Y Z T.volume areaTilde ∨
      (¬(X = Y ∧ Y = Z) ∧ s ^ 2 = tripolarScaleSqPlus a b c X Y Z T.volume areaTilde)) ∧
    orthBaryCoord h 0 pt = tripolarCoordA a b c X Y Z T.volume (s ^ 2) ∧
    orthBaryCoord h 1 pt = tripolarCoordB a b c X Y Z T.volume (s ^ 2) ∧
    orthBaryCoord h 2 pt = tripolarCoordC a b c X Y Z T.volume (s ^ 2) := by
  have htop : affineSpan ℝ (Set.range T.points) = ⊤ :=
    (T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  exact tripolar_converse_of_mem_affineSpan T (htop ▸ AffineSubspace.mem_top ℝ _ pt)
    hX hY hZ hA hB hC

end PedoeAndTripolar

end Papers.arxiv_2512_02236
