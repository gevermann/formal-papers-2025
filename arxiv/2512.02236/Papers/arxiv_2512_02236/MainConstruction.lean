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

public import Papers.arxiv_2512_02236.PedalSnellCharacterizations
public import Papers.arxiv_2512_02236.IsogonalTrilinear
public import Papers.arxiv_2512_02236.TripolarBridge

import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Main Geometric Construction of the Snell--Fagnano Point

Formalization of the geometric construction of the Snell--Fagnano point $F_\lambda$ and its
interiority characterizations (Section 3, lines 551--755 of
`OBSOLETE.tex`) from Maxim Arnold and Jaewoo Park,
*Snell meets Fagnano. Path optimization through an imperfect mirror.* (`arXiv:2512.02236`).

## Main declarations

* `externalSimilarApexA`, `externalSimilarApexB`, `externalSimilarApexC`, `snellUA_eq_mul_sin`,
  `orthBaryCoord_externalSimilarApexA`, `externalSimilarApexA_dist`, `angle_externalSimilarApexA`,
  `angle_ABA₁_eq_angle_C₁BC`: externally erected similar triangles $\triangle B A_1 C$,
  $\triangle B_1 A C$, $\triangle B A C_1$.
* `mainConstructionPoint`, `ceva_ratio_similar_triangles`,
  `existsUnique_mem_cevian_lines_construction`: Ceva ratio (`\eqref{eq:mainCeva}`) and cevian
  concurrence (Lemma `\label{lm:construction}`).
* `mainConstruction_isSnellFagnanoPoint`, `mainConstruction_pedal_minimizes_of_mem_interior`,
  `isogonalConjugate_mainConstruction_hasTripolarCoords`: Snell--Fagnano sine ratios, pedal
  minimization, and tripolar identification (Theorem `\label{th:main}`).
* `mainConstruction_mem_interior_iff`, `mainConstruction_mem_interior_of_angle_sum_lt_pi`,
  `mainConstruction_mem_closedInterior_of_angle_sum_le_pi`,
  `mainConstruction_mem_interior_iff_isogonalConjugate_bary_pos`,
  `mainConstruction_mem_interior_iff_convex_quads`, `mainConstruction_scalene_witness`:
  interiority equivalences (Corollary `\label{cor:main}`) and scalene witness. Source
  discrepancies: None.
-/

@[expose] public section

open scoped Affine EuclideanGeometry EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2512_02236

open EuclideanGeometry Matrix

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Barycentric apex $A_1$ erected externally on side $BC$ so $\triangle B A_1 C$ has scaled
sides $(\lambda_A a, \lambda_B b, \lambda_C c)$ and area $\widetilde{\mathrm{area}}$. -/
noncomputable def externalSimilarApexA (A B C : P) (lamA lamB lamC area areaTilde : ℝ) : P :=
  baryPoint A B C (-(2 * dist B C ^ 2 * areaTilde))
    (snellUC (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
    (snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
/-- Definitional function-level unfolding of `externalSimilarApexA`. -/
theorem externalSimilarApexA_def : (externalSimilarApexA : P → P → P → ℝ → ℝ → ℝ → ℝ → ℝ → P) =
    fun A B C lA lB lC a at_ ↦ baryPoint A B C (-(2 * dist B C ^ 2 * at_))
      (snellUC (dist B C) (dist C A) (dist A B) lA lB lC a at_)
      (snellUB (dist B C) (dist C A) (dist A B) lA lB lC a at_) := rfl
/-- Pointwise evaluation formula for `externalSimilarApexA`. -/
@[simp, grind =]
theorem externalSimilarApexA_apply (A B C : P) (lamA lamB lamC area areaTilde : ℝ) :
    externalSimilarApexA A B C lamA lamB lamC area areaTilde = baryPoint A B C
      (-(2 * dist B C ^ 2 * areaTilde))
      (snellUC (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
      (snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde) := rfl
/-- Barycentric apex $B_1$ erected externally on side $CA$ so $\triangle B_1 A C$ has scaled
sides $(\lambda_A a, \lambda_B b, \lambda_C c)$ and area $\widetilde{\mathrm{area}}$. -/
noncomputable def externalSimilarApexB (A B C : P) (lamA lamB lamC area areaTilde : ℝ) : P :=
  baryPoint A B C (snellUC (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
    (-(2 * dist C A ^ 2 * areaTilde))
    (snellUA (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
/-- Definitional function-level unfolding of `externalSimilarApexB`. -/
theorem externalSimilarApexB_def : (externalSimilarApexB : P → P → P → ℝ → ℝ → ℝ → ℝ → ℝ → P) =
    fun A B C lA lB lC a at_ ↦ baryPoint A B C
      (snellUC (dist B C) (dist C A) (dist A B) lA lB lC a at_) (-(2 * dist C A ^ 2 * at_))
      (snellUA (dist B C) (dist C A) (dist A B) lA lB lC a at_) := rfl
/-- Pointwise evaluation formula for `externalSimilarApexB`. -/
@[simp, grind =]
theorem externalSimilarApexB_apply (A B C : P) (lamA lamB lamC area areaTilde : ℝ) :
    externalSimilarApexB A B C lamA lamB lamC area areaTilde = baryPoint A B C
      (snellUC (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
      (-(2 * dist C A ^ 2 * areaTilde))
      (snellUA (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde) := rfl
/-- Barycentric apex $C_1$ erected externally on side $AB$ so $\triangle B A C_1$ has scaled
sides $(\lambda_A a, \lambda_B b, \lambda_C c)$ and area $\widetilde{\mathrm{area}}$. -/
noncomputable def externalSimilarApexC (A B C : P) (lamA lamB lamC area areaTilde : ℝ) : P :=
  baryPoint A B C (snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
    (snellUA (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
    (-(2 * dist A B ^ 2 * areaTilde))
/-- Definitional function-level unfolding of `externalSimilarApexC`. -/
theorem externalSimilarApexC_def : (externalSimilarApexC : P → P → P → ℝ → ℝ → ℝ → ℝ → ℝ → P) =
    fun A B C lA lB lC a at_ ↦ baryPoint A B C
      (snellUB (dist B C) (dist C A) (dist A B) lA lB lC a at_)
      (snellUA (dist B C) (dist C A) (dist A B) lA lB lC a at_)
      (-(2 * dist A B ^ 2 * at_)) := rfl
/-- Pointwise evaluation formula for `externalSimilarApexC`. -/
@[simp, grind =]
theorem externalSimilarApexC_apply (A B C : P) (lamA lamB lamC area areaTilde : ℝ) :
    externalSimilarApexC A B C lamA lamB lamC area areaTilde = baryPoint A B C
      (snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
      (snellUA (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde)
      (-(2 * dist A B ^ 2 * areaTilde)) := rfl

private def rotCycle3 : Fin 3 ≃ Fin 3 :=
  ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
private lemma affineIndependent_cyclic {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    AffineIndependent ℝ ![B, C, A] := by
  convert (affineIndependent_equiv rotCycle3).mpr h using 1; ext i; fin_cases i <;> rfl
private def triangleCyclic (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P :=
  ⟨![T.points 1, T.points 2, T.points 0], affineIndependent_cyclic (triangle_affineIndependent T)⟩
private lemma triangleCyclic_volume (T : Affine.Triangle ℝ P) :
    (triangleCyclic T).volume = T.volume := by
  have h1 := heronPoly16_eq_sixteen_mul_volume_sq (triangleCyclic T)
  have h2 := heronPoly16_eq_sixteen_mul_volume_sq T
  change heronPoly16 (dist (T.points 2) (T.points 0)) (dist (T.points 0) (T.points 1))
    (dist (T.points 1) (T.points 2)) = 16 * (triangleCyclic T).volume ^ 2 at h1
  have hsym : heronPoly16 (dist (T.points 2) (T.points 0)) (dist (T.points 0) (T.points 1))
      (dist (T.points 1) (T.points 2)) = 16 * T.volume ^ 2 := by
    rw [← h2]; simp only [heronPoly16_apply]; ring
  have := (triangleCyclic T).volume_pos.le; have := T.volume_pos.le; nlinarith
private lemma triangle_side_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < dist B C ∧ 0 < dist C A ∧ 0 < dist A B :=
  ⟨dist_pos.mpr (h.injective.ne (by decide : (1 : Fin 3) ≠ 2)),
    dist_pos.mpr (h.injective.ne (by decide : (2 : Fin 3) ≠ 0)),
    dist_pos.mpr (h.injective.ne (by decide : (0 : Fin 3) ≠ 1))⟩
private lemma baryPoint_cyclic (A B C : P) {x y z : ℝ} (hsum : x + y + z ≠ 0) :
    baryPoint B C A x y z = baryPoint A B C z x y := by
  rw [← @vsub_eq_zero_iff_eq V P, ← vsub_sub_vsub_cancel_right _ _ A,
    baryPoint_vsub_right B C A A hsum,
    baryPoint_vsub_right A B C A (fun h ↦ hsum (by linear_combination h)),
    show z + x + y = x + y + z by ring, vsub_self, smul_zero, add_zero, zero_add]
  module
private lemma baryPoint_swap_outer (A B C : P) {x y z : ℝ} (hsum : x + y + z ≠ 0) :
    baryPoint C B A x y z = baryPoint A B C z y x := by
  rw [← @vsub_eq_zero_iff_eq V P, ← vsub_sub_vsub_cancel_right _ _ A,
    baryPoint_vsub_right C B A A hsum,
    baryPoint_vsub_right A B C A (fun h ↦ hsum (by linear_combination h)),
    show z + y + x = x + y + z by ring, vsub_self, smul_zero, add_zero, zero_add]
  module
private lemma snellU_cyclic (a b c lamA lamB lamC area areaTilde : ℝ) :
    snellUA b c a lamB lamC lamA area areaTilde = snellUB a b c lamA lamB lamC area areaTilde ∧
    snellUB b c a lamB lamC lamA area areaTilde = snellUC a b c lamA lamB lamC area areaTilde ∧
    snellUC b c a lamB lamC lamA area areaTilde = snellUA a b c lamA lamB lamC area areaTilde := by
  simp only [snellUA_apply, snellUB_apply, snellUC_apply,
    conwaySA_apply, conwaySB_apply, conwaySC_apply]; exact ⟨trivial, trivial, trivial⟩

private lemma externalSimilarApexA_weight_sum (a b c lamA lamB lamC area areaTilde : ℝ) :
    -(2 * a ^ 2 * areaTilde) + snellUC a b c lamA lamB lamC area areaTilde +
      snellUB a b c lamA lamB lamC area areaTilde = 2 * lamA ^ 2 * a ^ 2 * area := by
  simp only [snellUB_apply, snellUC_apply, conwaySB_apply, conwaySC_apply]; ring

private lemma externalSimilarApexA_cyclic_B (A B C : P) {lamA lamB lamC area areaTilde : ℝ}
    (hb : dist C A ≠ 0) (hlamB : lamB ≠ 0) (harea : area ≠ 0) :
    externalSimilarApexA B C A lamB lamC lamA area areaTilde =
      externalSimilarApexB A B C lamA lamB lamC area areaTilde := by
  obtain ⟨_, huB, huC⟩ :=
    snellU_cyclic (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
  rw [externalSimilarApexA_apply, externalSimilarApexB_apply,
    baryPoint_cyclic A B C (by rw [externalSimilarApexA_weight_sum]; positivity), huB, huC]

private lemma externalSimilarApexA_cyclic_C (A B C : P) {lamA lamB lamC area areaTilde : ℝ}
    (hc : dist A B ≠ 0) (hlamC : lamC ≠ 0) (harea : area ≠ 0) :
    externalSimilarApexA C A B lamC lamA lamB area areaTilde =
      externalSimilarApexC A B C lamA lamB lamC area areaTilde := by
  obtain ⟨hu1, _, hu3⟩ :=
    snellU_cyclic (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
  obtain ⟨_, huB, huC⟩ :=
    snellU_cyclic (dist C A) (dist A B) (dist B C) lamB lamC lamA area areaTilde
  have hs : -(2 * dist A B ^ 2 * areaTilde) +
      snellUC (dist A B) (dist B C) (dist C A) lamC lamA lamB area areaTilde +
      snellUB (dist A B) (dist B C) (dist C A) lamC lamA lamB area areaTilde ≠ 0 := by
    rw [externalSimilarApexA_weight_sum]; positivity
  rw [externalSimilarApexA_apply, externalSimilarApexC_apply, baryPoint_cyclic B C A hs,
    baryPoint_cyclic A B C (fun h ↦ hs (by linarith)), huB, huC, hu1, hu3]

private lemma conwaySA_eq_two_mul_cos (A B C : P) :
    conwaySA (dist B C) (dist C A) (dist A B) = 2 * dist C A * dist A B * Real.cos (∠ B A C) := by
  rw [conwaySA_apply]; simp only [sq]; rw [EuclideanGeometry.law_cos B A C, dist_comm B A]; ring

private lemma two_mul_volume_eq_mul_sin (T : Affine.Triangle ℝ P) :
    2 * T.volume = dist (T.points 2) (T.points 0) * dist (T.points 0) (T.points 1) *
      Real.sin (∠ (T.points 1) (T.points 0) (T.points 2)) := by
  rw [T.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide),
    dist_comm (T.points 1) (T.points 0), dist_comm (T.points 0) (T.points 2)]; ring

/-- Trigonometric angle-sum factorization for `snellUA`:
$u_A = \lambda_B \lambda_C b^2 c^2 \sin(\alpha + \tilde{\alpha})$. -/
theorem snellUA_eq_mul_sin (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ}
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    snellUA (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume =
      lamB * lamC * dist (T.points 2) (T.points 0) ^ 2 * dist (T.points 0) (T.points 1) ^ 2 *
        Real.sin (∠ (T.points 1) (T.points 0) (T.points 2) +
          ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2)) := by
  have hcos := conwaySA_eq_two_mul_cos (T.points 0) (T.points 1) (T.points 2)
  have hcost := conwaySA_eq_two_mul_cos (Ttilde.points 0) (Ttilde.points 1) (Ttilde.points 2)
  rw [ha, hb, hc] at hcost
  have hsin := two_mul_volume_eq_mul_sin T; have hsint := two_mul_volume_eq_mul_sin Ttilde
  rw [hb, hc] at hsint; rw [snellUA_apply, hcos, hcost, Real.sin_add]; linear_combination
    (lamB * lamC * dist (T.points 2) (T.points 0) * dist (T.points 0) (T.points 1) *
      Real.cos (∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2))) * hsin +
    (dist (T.points 2) (T.points 0) * dist (T.points 0) (T.points 1) *
      Real.cos (∠ (T.points 1) (T.points 0) (T.points 2))) * hsint

/-- Trigonometric angle-sum factorization for `snellUB`:
$u_B = \lambda_C \lambda_A c^2 a^2 \sin(\beta + \tilde{\beta})$. -/
theorem snellUB_eq_mul_sin (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ}
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    snellUB (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume =
      lamC * lamA * dist (T.points 0) (T.points 1) ^ 2 * dist (T.points 1) (T.points 2) ^ 2 *
        Real.sin (∠ (T.points 2) (T.points 1) (T.points 0) +
          ∠ (Ttilde.points 2) (Ttilde.points 1) (Ttilde.points 0)) := by
  have h := snellUA_eq_mul_sin (triangleCyclic T) (triangleCyclic Ttilde) hb hc ha
  rw [triangleCyclic_volume, triangleCyclic_volume] at h
  simpa only [(snellU_cyclic _ _ _ _ _ _ _ _).1, triangleCyclic,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons] using h

/-- Trigonometric angle-sum factorization for `snellUC`:
$u_C = \lambda_A \lambda_B a^2 b^2 \sin(\gamma + \tilde{\gamma})$. -/
theorem snellUC_eq_mul_sin (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ}
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    snellUC (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume =
      lamA * lamB * dist (T.points 1) (T.points 2) ^ 2 * dist (T.points 2) (T.points 0) ^ 2 *
        Real.sin (∠ (T.points 0) (T.points 2) (T.points 1) +
          ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1)) := by
  have h := snellUB_eq_mul_sin (triangleCyclic T) (triangleCyclic Ttilde) hb hc ha
  rw [triangleCyclic_volume, triangleCyclic_volume] at h
  simpa only [(snellU_cyclic _ _ _ _ _ _ _ _).2.1, triangleCyclic,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons] using h

/-- Normalized barycentric coordinates of `externalSimilarApexA` relative to `(A, B, C)`. -/
theorem orthBaryCoord_externalSimilarApexA {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {lamA lamB lamC area areaTilde : ℝ} (hlamA : lamA ≠ 0) (harea : area ≠ 0) :
    let a := dist B C; let b := dist C A; let c := dist A B
    let A₁ := externalSimilarApexA A B C lamA lamB lamC area areaTilde
    orthBaryCoord h 0 A₁ = -(areaTilde / (lamA ^ 2 * area)) ∧
    orthBaryCoord h 1 A₁ =
      snellUC a b c lamA lamB lamC area areaTilde / (2 * lamA ^ 2 * a ^ 2 * area) ∧
    orthBaryCoord h 2 A₁ =
      snellUB a b c lamA lamB lamC area areaTilde / (2 * lamA ^ 2 * a ^ 2 * area) := by
  intro a b c A₁; have ha : a ≠ 0 := (triangle_side_pos h).1.ne'
  have hsum := externalSimilarApexA_weight_sum a b c lamA lamB lamC area areaTilde
  have hw := orthBaryCoord_baryPoint h (by rw [hsum]; positivity); dsimp only [A₁]
  refine ⟨?_, ?_, ?_⟩
  · rw [externalSimilarApexA_apply, hw 0, baryWeights_zero, hsum]; field_simp [hlamA, ha, harea]
  · rw [externalSimilarApexA_apply, hw 1, baryWeights_one, hsum, div_eq_inv_mul]
  · rw [externalSimilarApexA_apply, hw 2, baryWeights_two, hsum, div_eq_inv_mul]

/-- Normalized barycentric coordinates of `externalSimilarApexB` relative to `(A, B, C)`. -/
theorem orthBaryCoord_externalSimilarApexB {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {lamA lamB lamC area areaTilde : ℝ} (hlamB : lamB ≠ 0) (harea : area ≠ 0) :
    let a := dist B C; let b := dist C A; let c := dist A B
    let B₁ := externalSimilarApexB A B C lamA lamB lamC area areaTilde
    orthBaryCoord h 0 B₁ =
      snellUC a b c lamA lamB lamC area areaTilde / (2 * lamB ^ 2 * b ^ 2 * area) ∧
    orthBaryCoord h 1 B₁ = -(areaTilde / (lamB ^ 2 * area)) ∧
    orthBaryCoord h 2 B₁ =
      snellUA a b c lamA lamB lamC area areaTilde / (2 * lamB ^ 2 * b ^ 2 * area) := by
  intro a b c B₁; have hb : b ≠ 0 := (triangle_side_pos h).2.1.ne'
  have hsum : snellUC a b c lamA lamB lamC area areaTilde + -(2 * b ^ 2 * areaTilde) +
      snellUA a b c lamA lamB lamC area areaTilde = 2 * lamB ^ 2 * b ^ 2 * area := by
    simp only [snellUA_apply, snellUC_apply, conwaySA_apply, conwaySC_apply]; ring
  have hw := orthBaryCoord_baryPoint h (by rw [hsum]; positivity); dsimp only [B₁]
  exact ⟨(by rw [externalSimilarApexB_apply, hw 0, baryWeights_zero, hsum, div_eq_inv_mul]),
    (by rw [externalSimilarApexB_apply, hw 1, baryWeights_one, hsum]
        field_simp [hlamB, hb, harea]),
    (by rw [externalSimilarApexB_apply, hw 2, baryWeights_two, hsum, div_eq_inv_mul])⟩

/-- Normalized barycentric coordinates of `externalSimilarApexC` relative to `(A, B, C)`. -/
theorem orthBaryCoord_externalSimilarApexC {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {lamA lamB lamC area areaTilde : ℝ} (hlamC : lamC ≠ 0) (harea : area ≠ 0) :
    let a := dist B C; let b := dist C A; let c := dist A B
    let C₁ := externalSimilarApexC A B C lamA lamB lamC area areaTilde
    orthBaryCoord h 0 C₁ =
      snellUB a b c lamA lamB lamC area areaTilde / (2 * lamC ^ 2 * c ^ 2 * area) ∧
    orthBaryCoord h 1 C₁ =
      snellUA a b c lamA lamB lamC area areaTilde / (2 * lamC ^ 2 * c ^ 2 * area) ∧
    orthBaryCoord h 2 C₁ = -(areaTilde / (lamC ^ 2 * area)) := by
  intro a b c C₁; have hc : c ≠ 0 := (triangle_side_pos h).2.2.ne'
  have hsum : snellUB a b c lamA lamB lamC area areaTilde +
      snellUA a b c lamA lamB lamC area areaTilde + -(2 * c ^ 2 * areaTilde) =
      2 * lamC ^ 2 * c ^ 2 * area := by
    simp only [snellUA_apply, snellUB_apply, conwaySA_apply, conwaySB_apply]; ring
  have hw := orthBaryCoord_baryPoint h (by rw [hsum]; positivity); dsimp only [C₁]
  exact ⟨(by rw [externalSimilarApexC_apply, hw 0, baryWeights_zero, hsum, div_eq_inv_mul]),
    (by rw [externalSimilarApexC_apply, hw 1, baryWeights_one, hsum, div_eq_inv_mul]),
    (by rw [externalSimilarApexC_apply, hw 2, baryWeights_two, hsum]
        field_simp [hlamC, hc, harea])⟩

/-- The externally erected apex $A_1$ lies strictly on the opposite side of $BC$ from $A$. -/
theorem orthBaryCoord_zero_externalSimilarApexA_neg
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : lamA ≠ 0) (harea : 0 < area) (hareaT : 0 < areaTilde) :
    orthBaryCoord h 0 (externalSimilarApexA A B C lamA lamB lamC area areaTilde) < 0 := by
  rw [(orthBaryCoord_externalSimilarApexA h hlamA harea.ne').1]
  exact neg_lt_zero.mpr (by positivity)

/-- The externally erected apex $B_1$ lies strictly on the opposite side of $CA$ from $B$. -/
theorem orthBaryCoord_one_externalSimilarApexB_neg
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {lamA lamB lamC area areaTilde : ℝ}
    (hlamB : lamB ≠ 0) (harea : 0 < area) (hareaT : 0 < areaTilde) :
    orthBaryCoord h 1 (externalSimilarApexB A B C lamA lamB lamC area areaTilde) < 0 := by
  rw [(orthBaryCoord_externalSimilarApexB h hlamB harea.ne').2.1]
  exact neg_lt_zero.mpr (by positivity)

/-- The externally erected apex $C_1$ lies strictly on the opposite side of $AB$ from $C$. -/
theorem orthBaryCoord_two_externalSimilarApexC_neg
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {lamA lamB lamC area areaTilde : ℝ}
    (hlamC : lamC ≠ 0) (harea : 0 < area) (hareaT : 0 < areaTilde) :
    orthBaryCoord h 2 (externalSimilarApexC A B C lamA lamB lamC area areaTilde) < 0 := by
  rw [(orthBaryCoord_externalSimilarApexC h hlamC harea.ne').2.2]
  exact neg_lt_zero.mpr (by positivity)

private lemma externalSimilarApexA_bary_norm (A B C : P) (lamA lamB lamC area areaTilde : ℝ)
    (hlamA : 0 < lamA) (ha : 0 < dist B C) (harea : 0 < area) :
    let a := dist B C; let b := dist C A; let c := dist A B
    let D := 2 * lamA ^ 2 * a ^ 2 * area
    (-(2 * a ^ 2 * areaTilde)) / D +
      snellUC a b c lamA lamB lamC area areaTilde / D +
      snellUB a b c lamA lamB lamC area areaTilde / D = 1 ∧
    externalSimilarApexA A B C lamA lamB lamC area areaTilde =
      baryPoint A B C ((-(2 * a ^ 2 * areaTilde)) / D)
        (snellUC a b c lamA lamB lamC area areaTilde / D)
        (snellUB a b c lamA lamB lamC area areaTilde / D) := by
  intro a b c D; have hD : D ≠ 0 := by positivity
  refine ⟨by rw [← add_div, ← add_div, div_eq_one_iff_eq hD]
             exact externalSimilarApexA_weight_sum ..,
    by dsimp only [a, b, c]; rw [externalSimilarApexA_apply,
         ← baryPoint_smul A B C (inv_ne_zero hD)]; simp only [div_eq_inv_mul]⟩

private lemma externalSimilarApexA_dist_poly_C {a b c lamA lamB lamC area areaTilde : ℝ}
    (hlamA : lamA ≠ 0) (harea : 16 * area ^ 2 = heronPoly16 a b c)
    (hareaT : 16 * areaTilde ^ 2 = heronPoly16 (lamA * a) (lamB * b) (lamC * c)) :
    (-(2 * a ^ 2 * areaTilde)) ^ 2 * b ^ 2 +
        snellUC a b c lamA lamB lamC area areaTilde ^ 2 * a ^ 2 +
        2 * (-(2 * a ^ 2 * areaTilde)) * snellUC a b c lamA lamB lamC area areaTilde *
          halfConwaySC a b c = ((lamB / lamA) * b) ^ 2 * (2 * lamA ^ 2 * a ^ 2 * area) ^ 2 := by
  rw [show ((lamB / lamA) * b) ^ 2 * (2 * lamA ^ 2 * a ^ 2 * area) ^ 2 =
      4 * lamA ^ 2 * lamB ^ 2 * a ^ 4 * b ^ 2 * area ^ 2 by field_simp [hlamA]; ring]
  simp only [snellUC_apply, halfConwaySC_apply, conwaySC_apply, heronPoly16_apply] at harea hareaT ⊢
  linear_combination -a ^ 2 * areaTilde ^ 2 * harea + a ^ 2 * area ^ 2 * hareaT

/-- Side-length similarity ratios of $\triangle A_1 C B$:
$\mathrm{dist}(A_1, C) = (\lambda_B / \lambda_A)\,\mathrm{dist}(C, A)$ and
$\mathrm{dist}(A_1, B) = (\lambda_C / \lambda_A)\,\mathrm{dist}(A, B)$. -/
theorem externalSimilarApexA_dist (A B C : P) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hlamC : 0 ≤ lamC) (ha : 0 < dist B C)
    (harea_pos : 0 < area) (harea : 16 * area ^ 2 = heronPoly16 (dist B C) (dist C A) (dist A B))
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (lamA * dist B C) (lamB * dist C A) (lamC * dist A B)) :
    let A₁ := externalSimilarApexA A B C lamA lamB lamC area areaTilde
    dist A₁ C = (lamB / lamA) * dist C A ∧ dist A₁ B = (lamC / lamA) * dist A B := by
  intro A₁; set a := dist B C; set D := 2 * lamA ^ 2 * a ^ 2 * area
  obtain ⟨hsum, hA₁⟩ :=
    externalSimilarApexA_bary_norm A B C lamA lamB lamC area areaTilde hlamA ha harea_pos
  have ha' : dist B C ≠ 0 := ha.ne'; dsimp only [A₁]; refine ⟨?_, ?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (div_nonneg hlamB hlamA.le) dist_nonneg),
      hA₁, dist_baryPoint_C_sq A B C hsum]
    have hpoly := externalSimilarApexA_dist_poly_C hlamA.ne' harea hareaT
    dsimp only [a, D] at hpoly ⊢; field_simp [hlamA.ne', ha', harea_pos.ne'] at hpoly ⊢
    ring_nf at hpoly ⊢; nlinarith [sq_pos_of_pos ha]
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (div_nonneg hlamC hlamA.le) dist_nonneg),
      hA₁, dist_baryPoint_B_sq A B C hsum]
    have hpoly := externalSimilarApexA_dist_poly_C (b := dist A B) (c := dist C A)
      (lamB := lamC) (lamC := lamB) hlamA.ne' (by rw [harea]; simp only [heronPoly16_apply]; ring)
      (by rw [hareaT]; simp only [heronPoly16_apply]; ring)
    rw [show snellUC (dist B C) (dist A B) (dist C A) lamA lamC lamB area areaTilde =
        snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde by
        simp only [snellUC_apply, snellUB_apply, conwaySC_apply, conwaySB_apply]; ring,
      show halfConwaySC (dist B C) (dist A B) (dist C A) =
        halfConwaySB (dist B C) (dist C A) (dist A B) by
        simp only [halfConwaySC_apply, halfConwaySB_apply, conwaySC_apply, conwaySB_apply]
        ring] at hpoly
    dsimp only [a, D] at hpoly ⊢; field_simp [hlamA.ne', ha', harea_pos.ne'] at hpoly ⊢
    ring_nf at hpoly ⊢; nlinarith [sq_pos_of_pos ha]

/-- Side-length similarity ratios of $\triangle B_1 A C$:
$\mathrm{dist}(B_1, A) = (\lambda_C / \lambda_B)\,\mathrm{dist}(A, B)$ and
$\mathrm{dist}(B_1, C) = (\lambda_A / \lambda_B)\,\mathrm{dist}(B, C)$. -/
theorem externalSimilarApexB_dist (A B C : P) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 < lamB) (hlamC : 0 ≤ lamC) (hb : 0 < dist C A)
    (harea_pos : 0 < area) (harea : 16 * area ^ 2 = heronPoly16 (dist B C) (dist C A) (dist A B))
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (lamA * dist B C) (lamB * dist C A) (lamC * dist A B)) :
    let B₁ := externalSimilarApexB A B C lamA lamB lamC area areaTilde
    dist B₁ A = (lamC / lamB) * dist A B ∧ dist B₁ C = (lamA / lamB) * dist B C := by
  simpa only [externalSimilarApexA_cyclic_B A B C hb.ne' hlamB.ne' harea_pos.ne'] using
    externalSimilarApexA_dist B C A hlamB hlamC hlamA hb harea_pos
      (by rw [harea]; simp only [heronPoly16_apply]; ring)
      (by rw [hareaT]; simp only [heronPoly16_apply]; ring)

/-- Side-length similarity ratios of $\triangle C_1 B A$:
$\mathrm{dist}(C_1, B) = (\lambda_A / \lambda_C)\,\mathrm{dist}(B, C)$ and
$\mathrm{dist}(C_1, A) = (\lambda_B / \lambda_C)\,\mathrm{dist}(C, A)$. -/
theorem externalSimilarApexC_dist (A B C : P) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlamC : 0 < lamC) (hc : 0 < dist A B)
    (harea_pos : 0 < area) (harea : 16 * area ^ 2 = heronPoly16 (dist B C) (dist C A) (dist A B))
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (lamA * dist B C) (lamB * dist C A) (lamC * dist A B)) :
    let C₁ := externalSimilarApexC A B C lamA lamB lamC area areaTilde
    dist C₁ B = (lamA / lamC) * dist B C ∧ dist C₁ A = (lamB / lamC) * dist C A := by
  simpa only [externalSimilarApexA_cyclic_C A B C hc.ne' hlamC.ne' harea_pos.ne'] using
    externalSimilarApexA_dist C A B hlamC hlamA hlamB hc harea_pos
      (by rw [harea]; simp only [heronPoly16_apply]; ring)
      (by rw [hareaT]; simp only [heronPoly16_apply]; ring)

private lemma angle_eq_of_scaled_sides
    {p₁ p₂ p₃ q₁ q₂ q₃ : P} {r : ℝ} (hr : 0 < r) (h12 : p₁ ≠ p₂) (h32 : p₃ ≠ p₂)
    (hs12 : dist q₁ q₂ = r * dist p₁ p₂) (hs32 : dist q₃ q₂ = r * dist p₃ p₂)
    (hs13 : dist q₁ q₃ = r * dist p₁ p₃) : ∠ q₁ q₂ q₃ = ∠ p₁ p₂ p₃ := by
  have hcos1 := EuclideanGeometry.law_cos p₁ p₂ p₃; have hcos2 := EuclideanGeometry.law_cos q₁ q₂ q₃
  rw [hs12, hs32, hs13] at hcos2; simp only [← sq, mul_pow] at hcos1 hcos2
  have h4 : 2 * r ^ 2 * dist p₁ p₂ * dist p₃ p₂ *
      (Real.cos (∠ q₁ q₂ q₃) - Real.cos (∠ p₁ p₂ p₃)) = 0 := by
    linear_combination hcos2 - r ^ 2 * hcos1
  have hden : 2 * r ^ 2 * dist p₁ p₂ * dist p₃ p₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr.ne'))
      (dist_ne_zero.mpr h12)) (dist_ne_zero.mpr h32)
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    (sub_eq_zero.mp (mul_left_cancel₀ hden (h4.trans (mul_zero _).symm)))

/-- Angle congruence $\triangle A_1 C B \sim \tilde{\triangle}$. -/
theorem angle_externalSimilarApexA (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    let A₁ := externalSimilarApexA (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume Ttilde.volume
    ∠ A₁ (T.points 1) (T.points 2) = ∠ (Ttilde.points 0) (Ttilde.points 1) (Ttilde.points 2) ∧
    ∠ A₁ (T.points 2) (T.points 1) = ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1) ∧
    ∠ (T.points 1) A₁ (T.points 2) = ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2) := by
  intro A₁; obtain ⟨hdC, hdB⟩ := externalSimilarApexA_dist (T.points 0) (T.points 1) (T.points 2)
    hlamA hlamB.le hlamC.le (triangle_side_pos (triangle_affineIndependent T)).1
    T.volume_pos (heronPoly16_eq_sixteen_mul_volume_sq T).symm
    (by rw [← ha, ← hb, ← hc, heronPoly16_eq_sixteen_mul_volume_sq Ttilde])
  have hr := inv_pos.mpr hlamA
  have hti : ∀ {i j : Fin 3}, i ≠ j → Ttilde.points i ≠ Ttilde.points j :=
    fun hij ↦ Ttilde.independent.injective.ne hij
  have hs_BC : dist (T.points 1) (T.points 2) =
      lamA⁻¹ * dist (Ttilde.points 1) (Ttilde.points 2) := by
    rw [ha, inv_mul_cancel_left₀ hlamA.ne']
  have hs_A₁C : dist A₁ (T.points 2) = lamA⁻¹ * dist (Ttilde.points 0) (Ttilde.points 2) := by
    rw [hdC, dist_comm (Ttilde.points 0), hb, div_eq_inv_mul]; ring
  have hs_A₁B : dist A₁ (T.points 1) = lamA⁻¹ * dist (Ttilde.points 0) (Ttilde.points 1) := by
    rw [hdB, hc, div_eq_inv_mul]; ring
  exact ⟨angle_eq_of_scaled_sides hr (hti (i := 0) (j := 1) (by decide))
      (hti (i := 2) (j := 1) (by decide)) hs_A₁B
      (by rw [dist_comm (T.points 2), dist_comm (Ttilde.points 2)]; exact hs_BC) hs_A₁C,
    angle_eq_of_scaled_sides hr (hti (i := 0) (j := 2) (by decide))
      (hti (i := 1) (j := 2) (by decide)) hs_A₁C hs_BC hs_A₁B,
    angle_eq_of_scaled_sides hr (hti (i := 1) (j := 0) (by decide))
      (hti (i := 2) (j := 0) (by decide))
      (by rw [dist_comm _ A₁, dist_comm (Ttilde.points 1), hs_A₁B])
      (by rw [dist_comm _ A₁, dist_comm (Ttilde.points 2), hs_A₁C]) hs_BC⟩

private lemma cos_angle_ABA₁_eq (A B C : P) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hlamC : 0 < lamC) (ha : 0 < dist B C)
    (harea_pos : 0 < area) (harea : 16 * area ^ 2 = heronPoly16 (dist B C) (dist C A) (dist A B))
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (lamA * dist B C) (lamB * dist C A) (lamC * dist A B)) :
    let A₁ := externalSimilarApexA A B C lamA lamB lamC area areaTilde
    4 * lamA * lamC * dist B C ^ 2 * dist A B ^ 2 * Real.cos (∠ A B A₁) =
      conwaySB (dist B C) (dist C A) (dist A B) *
        conwaySB (lamA * dist B C) (lamB * dist C A) (lamC * dist A B) -
      16 * area * areaTilde := by
  intro A₁; set a := dist B C; set b := dist C A; set c := dist A B
  set D := 2 * lamA ^ 2 * a ^ 2 * area; have hD : D ≠ 0 := by positivity
  obtain ⟨hsum, hA₁⟩ :=
    externalSimilarApexA_bary_norm A B C lamA lamB lamC area areaTilde hlamA ha harea_pos
  have hdB : dist A₁ B = (lamC / lamA) * c :=
    (externalSimilarApexA_dist A B C hlamA hlamB hlamC.le ha harea_pos harea hareaT).2
  have hlaw := EuclideanGeometry.law_cos A B A₁; dsimp only [A₁] at hlaw ⊢
  rw [hdB, hA₁, dist_comm A, ← sq, dist_baryPoint_A_sq A B C hsum] at hlaw
  have hlaw' := congrArg (· * D ^ 2) hlaw; simp only [halfConwaySA_apply] at hlaw'
  have hd1 : ∀ x : ℝ, (x / D) ^ 2 * D ^ 2 = x ^ 2 := fun x ↦ by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
  have hd2 : ∀ x y : ℝ, 2 * (x / D) * (y / D) * (1 / 2 * (b ^ 2 + c ^ 2 - a ^ 2)) * D ^ 2 =
      x * y * (b ^ 2 + c ^ 2 - a ^ 2) := fun x y ↦ by
    have : 2 * (x / D) * (y / D) * (1 / 2 * (b ^ 2 + c ^ 2 - a ^ 2)) * D ^ 2 =
        ((x / D) * D) * ((y / D) * D) * (b ^ 2 + c ^ 2 - a ^ 2) := by ring
    rw [this, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
  have hmul : snellUC a b c lamA lamB lamC area areaTilde ^ 2 * c ^ 2 +
      snellUB a b c lamA lamB lamC area areaTilde ^ 2 * b ^ 2 +
      snellUB a b c lamA lamB lamC area areaTilde * snellUC a b c lamA lamB lamC area areaTilde *
        (b ^ 2 + c ^ 2 - a ^ 2) =
      (c * c + lamC / lamA * c * (lamC / lamA * c) - 2 * c * (lamC / lamA * c) *
        Real.cos (∠ A B (externalSimilarApexA A B C lamA lamB lamC area areaTilde))) * D ^ 2 := by
    rw [← hd1 (snellUC a b c lamA lamB lamC area areaTilde),
      ← hd1 (snellUB a b c lamA lamB lamC area areaTilde),
      ← hd2 (snellUB a b c lamA lamB lamC area areaTilde)
        (snellUC a b c lamA lamB lamC area areaTilde)]
    simp only [conwaySA_apply] at hlaw'; rw [hA₁]; dsimp only [a, b, c, D] at hlaw' ⊢
    linear_combination hlaw'
  have hpoly : 4 * lamA ^ 2 * (lamA ^ 2 + lamC ^ 2) * a ^ 4 * c ^ 2 * area ^ 2 -
      (snellUC a b c lamA lamB lamC area areaTilde ^ 2 * c ^ 2 +
        snellUB a b c lamA lamB lamC area areaTilde ^ 2 * b ^ 2 +
        snellUB a b c lamA lamB lamC area areaTilde *
          snellUC a b c lamA lamB lamC area areaTilde * conwaySA a b c) =
      2 * lamA ^ 2 * a ^ 2 * area ^ 2 *
        (conwaySB a b c * conwaySB (lamA * a) (lamB * b) (lamC * c) - 16 * area * areaTilde) := by
    simp only [snellUB_apply, snellUC_apply, heronPoly16_apply,
      conwaySA_apply, conwaySB_apply, conwaySC_apply] at harea hareaT ⊢
    dsimp only [a, b, c] at harea hareaT ⊢
    linear_combination
      (dist B C ^ 2 * areaTilde ^ 2 + 2 * lamA ^ 2 * dist B C ^ 2 * area * areaTilde) * harea -
      dist B C ^ 2 * area ^ 2 * hareaT
  apply mul_left_cancel₀ (show 2 * lamA ^ 2 * a ^ 2 * area ^ 2 ≠ 0 by dsimp only [a]; positivity)
  rw [← hpoly]
  have hmul' : snellUC (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde ^ 2 *
      dist A B ^ 2 +
      snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde ^ 2 * dist C A ^ 2 +
      snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde *
        snellUC (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde *
        (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) =
      4 * lamA ^ 2 * (lamA ^ 2 + lamC ^ 2) * dist B C ^ 4 * dist A B ^ 2 * area ^ 2 -
        2 * lamA ^ 2 * dist B C ^ 2 * area ^ 2 * (4 * lamA * lamC * dist B C ^ 2 * dist A B ^ 2 *
          Real.cos (∠ A B (externalSimilarApexA A B C lamA lamB lamC area areaTilde))) := by
    dsimp only [a, b, c, D] at hmul; rw [hmul]; field_simp [hlamA.ne']; ring
  dsimp only [a, b, c]; simp only [conwaySA_apply]; linear_combination hmul'

/-- Congruence of exterior vertex angles $\angle A B A_1 = \angle C_1 B C$. -/
theorem angle_ABA₁_eq_angle_C₁BC (A B C : P) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hlamC : 0 < lamC)
    (ha : 0 < dist B C) (hc : 0 < dist A B)
    (harea_pos : 0 < area) (harea : 16 * area ^ 2 = heronPoly16 (dist B C) (dist C A) (dist A B))
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (lamA * dist B C) (lamB * dist C A) (lamC * dist A B)) :
    ∠ A B (externalSimilarApexA A B C lamA lamB lamC area areaTilde) =
      ∠ (externalSimilarApexC A B C lamA lamB lamC area areaTilde) B C := by
  have h1 := cos_angle_ABA₁_eq A B C hlamA hlamB hlamC ha harea_pos harea hareaT
  have h2 := cos_angle_ABA₁_eq C B A (lamA := lamC) (lamB := lamB) (lamC := lamA)
    hlamC hlamB hlamA (by rwa [dist_comm]) harea_pos
    (by rw [dist_comm B A, dist_comm A C, dist_comm C B, harea]; simp [heronPoly16_apply]; ring)
    (by rw [dist_comm B A, dist_comm A C, dist_comm C B, hareaT]; simp [heronPoly16_apply]; ring)
  dsimp only at h1 h2
  set uA := snellUA (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
  set uB := snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
  have hC₁ : externalSimilarApexA C B A lamC lamB lamA area areaTilde =
      externalSimilarApexC A B C lamA lamB lamC area areaTilde := by
    rw [externalSimilarApexA_apply, externalSimilarApexC_apply,
      dist_comm B A, dist_comm A C, dist_comm C B]
    have h1' : snellUC (dist A B) (dist C A) (dist B C) lamC lamB lamA area areaTilde = uA := by
      simp only [uA, snellUC_apply, snellUA_apply, conwaySC_apply, conwaySA_apply]; ring
    have h2' : snellUB (dist A B) (dist C A) (dist B C) lamC lamB lamA area areaTilde = uB := by
      simp only [uB, snellUB_apply, conwaySB_apply]; ring
    have hs : uB + uA + -(2 * dist A B ^ 2 * areaTilde) ≠ 0 := by
      have : uB + uA + -(2 * dist A B ^ 2 * areaTilde) = 2 * lamC ^ 2 * dist A B ^ 2 * area := by
        simp only [uA, uB, snellUA_apply, snellUB_apply, conwaySA_apply, conwaySB_apply]; ring
      rw [this]; positivity
    rw [h1', h2',
      baryPoint_swap_outer A B C (x := -(2 * dist A B ^ 2 * areaTilde)) (y := uA) (z := uB)
        (fun h ↦ hs (by linear_combination h))]
  rw [hC₁, angle_comm C B (externalSimilarApexC A B C lamA lamB lamC area areaTilde),
    dist_comm B A, dist_comm A C, dist_comm C B,
    show conwaySB (dist A B) (dist C A) (dist B C) = conwaySB (dist B C) (dist C A) (dist A B) by
      simp only [conwaySB_apply]; ring,
    show conwaySB (lamC * dist A B) (lamB * dist C A) (lamA * dist B C) =
      conwaySB (lamA * dist B C) (lamB * dist C A) (lamC * dist A B) by
      simp only [conwaySB_apply]; ring, ← h1] at h2
  have hcos : Real.cos (∠ A B (externalSimilarApexA A B C lamA lamB lamC area areaTilde)) =
      Real.cos (∠ (externalSimilarApexC A B C lamA lamB lamC area areaTilde) B C) :=
    mul_left_cancel₀ (show 4 * lamA * lamC * dist B C ^ 2 * dist A B ^ 2 ≠ 0 by positivity)
      (by linarith)
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hcos

/-- Main construction point $F = \mathrm{bary}_{A,B,C}(u_B u_C : u_C u_A : u_A u_B)$, the unique
common intersection of the cevians $A A_1$, $B B_1$, and $C C_1$. -/
noncomputable def mainConstructionPoint (A B C : P) (lamA lamB lamC area areaTilde : ℝ) : P :=
  let a := dist B C; let b := dist C A; let c := dist A B
  let uA := snellUA a b c lamA lamB lamC area areaTilde
  let uB := snellUB a b c lamA lamB lamC area areaTilde
  let uC := snellUC a b c lamA lamB lamC area areaTilde
  baryPoint A B C (uB * uC) (uC * uA) (uA * uB)
/-- Definitional function-level unfolding of `mainConstructionPoint`. -/
theorem mainConstructionPoint_def : (mainConstructionPoint : P → P → P → ℝ → ℝ → ℝ → ℝ → ℝ → P) =
    fun A B C lA lB lC a at_ ↦
      let uA := snellUA (dist B C) (dist C A) (dist A B) lA lB lC a at_
      let uB := snellUB (dist B C) (dist C A) (dist A B) lA lB lC a at_
      let uC := snellUC (dist B C) (dist C A) (dist A B) lA lB lC a at_
      baryPoint A B C (uB * uC) (uC * uA) (uA * uB) := rfl
/-- Pointwise evaluation formula for `mainConstructionPoint`. -/
@[simp, grind =]
theorem mainConstructionPoint_apply (A B C : P) (lamA lamB lamC area areaTilde : ℝ) :
    mainConstructionPoint A B C lamA lamB lamC area areaTilde =
      let uA := snellUA (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
      let uB := snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
      let uC := snellUC (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
      baryPoint A B C (uB * uC) (uC * uA) (uA * uB) := rfl
private lemma heronPoly16_pos_first {u v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hh : 0 < heronPoly16 u v w) : u < v + w := by
  rw [heronPoly16_eq_factored] at hh; by_contra! h
  have h1 : 0 < u + v + w := by linarith
  have h2 : -u + v + w ≤ 0 := by linarith
  have h3 : 0 < u - v + w := by linarith
  have h4 : 0 < u + v - w := by linarith
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h2 h3.le, mul_pos h1 h4]
private lemma heronPoly16_pos_to_strict_ineqs {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hh : 0 < heronPoly16 u v w) : u < v + w ∧ v < w + u ∧ w < u + v :=
  ⟨heronPoly16_pos_first hv hw hh,
   heronPoly16_pos_first hw hu (by rw [heronPoly16_apply] at hh ⊢; linarith),
   heronPoly16_pos_first hu hv (by rw [heronPoly16_apply] at hh ⊢; linarith)⟩
/-- Strict positivity of the total weight sum $u_B u_C + u_C u_A + u_A u_B > 0$ of
`mainConstructionPoint`. -/
theorem snellU_pair_prod_sum_pos {a b c lamA lamB lamC area areaTilde : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (harea_pos : 0 < area) (hareaT_pos : 0 < areaTilde) (harea : 16 * area ^ 2 = heronPoly16 a b c)
    (hareaT : 16 * areaTilde ^ 2 = heronPoly16 (lamA * a) (lamB * b) (lamC * c)) :
    0 < snellUB a b c lamA lamB lamC area areaTilde * snellUC a b c lamA lamB lamC area areaTilde +
        snellUC a b c lamA lamB lamC area areaTilde * snellUA a b c lamA lamB lamC area areaTilde +
        snellUA a b c lamA lamB lamC area areaTilde *
          snellUB a b c lamA lamB lamC area areaTilde := by
  obtain ⟨habc, hbca, hcab⟩ :=
    heronPoly16_pos_to_strict_ineqs ha hb hc (by rw [← harea]; positivity)
  obtain ⟨hXa, hYb, hZc⟩ := heronPoly16_pos_to_strict_ineqs (mul_pos hlamA ha) (mul_pos hlamB hb)
    (mul_pos hlamC hc) (by rw [← hareaT]; positivity)
  have hM := tripolarM_pos ha hb hc habc hbca hcab hlamA hlamB hlamC hXa.le hYb.le hZc.le
  rw [snellU_pair_prod_sum harea hareaT]; positivity
/-- Normalized barycentric coordinates of `mainConstructionPoint` relative to `(A, B, C)`. -/
theorem orthBaryCoord_mainConstructionPoint
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (harea_pos : 0 < area) (hareaT_pos : 0 < areaTilde)
    (harea : 16 * area ^ 2 = heronPoly16 (dist B C) (dist C A) (dist A B))
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (lamA * dist B C) (lamB * dist C A) (lamC * dist A B)) :
    let a := dist B C; let b := dist C A; let c := dist A B
    let uA := snellUA a b c lamA lamB lamC area areaTilde
    let uB := snellUB a b c lamA lamB lamC area areaTilde
    let uC := snellUC a b c lamA lamB lamC area areaTilde
    let D := uB * uC + uC * uA + uA * uB
    let F := mainConstructionPoint A B C lamA lamB lamC area areaTilde
    orthBaryCoord h 0 F = (uB * uC) / D ∧ orthBaryCoord h 1 F = (uC * uA) / D ∧
    orthBaryCoord h 2 F = (uA * uB) / D := by
  intro a b c uA uB uC D F; obtain ⟨ha, hb, hc⟩ := triangle_side_pos h
  have hD := snellU_pair_prod_sum_pos ha hb hc hlamA hlamB hlamC harea_pos hareaT_pos harea hareaT
  have hw := orthBaryCoord_baryPoint h hD.ne'; dsimp only [F]
  refine ⟨by rw [mainConstructionPoint_apply, hw 0, baryWeights_zero, div_eq_inv_mul],
    by rw [mainConstructionPoint_apply, hw 1, baryWeights_one, div_eq_inv_mul],
    by rw [mainConstructionPoint_apply, hw 2, baryWeights_two, div_eq_inv_mul]⟩
private lemma line_baryPoint_eq_baryLine_of_cross {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {x₁ y₁ z₁ x₂ y₂ z₂ u v w : ℝ} (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0)
    (hne : baryPoint A B C x₁ y₁ z₁ ≠ baryPoint A B C x₂ y₂ z₂)
    (hcross : baryCross (x₁, y₁, z₁) (x₂, y₂, z₂) = (-u, -v, -w)) :
    line[ℝ, baryPoint A B C x₁ y₁ z₁, baryPoint A B C x₂ y₂ z₂] = baryLine h u v w := by
  have hl := baryLine_baryCross_eq_line h hs₁ hs₂ hne; rw [hcross] at hl
  have hscale := baryLine_smul h (by norm_num : (-1 : ℝ) ≠ 0) u v w
  simp only [neg_one_mul] at hscale; rw [← hscale, hl]

private lemma baryPoint_unit_ne_of_coord_neg {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (hs : u + v + w ≠ 0) (i : Fin 3) (hi : baryWeights u v w i = 1) (Q : P)
    (hneg : orthBaryCoord h i Q < 0) : baryPoint A B C u v w ≠ Q := fun heq ↦ by
  have h0 := orthBaryCoord_baryPoint h hs i; rw [heq, hi] at h0; linarith

private lemma line_vertex_externalApexes_eq
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (harea : 0 < area) (hareaT : 0 < areaTilde) :
    let a := dist B C; let b := dist C A; let c := dist A B
    let uA := snellUA a b c lamA lamB lamC area areaTilde
    let uB := snellUB a b c lamA lamB lamC area areaTilde
    let uC := snellUC a b c lamA lamB lamC area areaTilde
    line[ℝ, A, externalSimilarApexA A B C lamA lamB lamC area areaTilde] = baryLine h 0 uB (-uC) ∧
    line[ℝ, B, externalSimilarApexB A B C lamA lamB lamC area areaTilde] = baryLine h (-uA) 0 uC ∧
    line[ℝ, C, externalSimilarApexC A B C lamA lamB lamC area areaTilde] =
      baryLine h uA (-uB) 0 := by
  intro a b c uA uB uC; obtain ⟨ha, hb, hc⟩ := triangle_side_pos h
  have hA_ne := baryPoint_unit_ne_of_coord_neg h (u := 1) (v := 0) (w := 0) (by norm_num) 0
    (by simp [baryWeights_zero]) (externalSimilarApexA A B C lamA lamB lamC area areaTilde)
    (orthBaryCoord_zero_externalSimilarApexA_neg h hlamA.ne' harea hareaT)
  have hB_ne := baryPoint_unit_ne_of_coord_neg h (u := 0) (v := 1) (w := 0) (by norm_num) 1
    (by simp [baryWeights_one]) (externalSimilarApexB A B C lamA lamB lamC area areaTilde)
    (orthBaryCoord_one_externalSimilarApexB_neg h hlamB.ne' harea hareaT)
  have hC_ne := baryPoint_unit_ne_of_coord_neg h (u := 0) (v := 0) (w := 1) (by norm_num) 2
    (by simp [baryWeights_two]) (externalSimilarApexC A B C lamA lamB lamC area areaTilde)
    (orthBaryCoord_two_externalSimilarApexC_neg h hlamC.ne' harea hareaT)
  have hsA : -(2 * a ^ 2 * areaTilde) + uC + uB ≠ 0 := by
    dsimp only [a, uB, uC]; rw [externalSimilarApexA_weight_sum]; positivity
  have hsB : uC + -(2 * b ^ 2 * areaTilde) + uA ≠ 0 := by
    have : uC + -(2 * b ^ 2 * areaTilde) + uA = 2 * lamB ^ 2 * b ^ 2 * area := by
      simp only [uA, uC, snellUA_apply, snellUC_apply, conwaySA_apply, conwaySC_apply]; ring
    rw [this]; positivity
  have hsC : uB + uA + -(2 * c ^ 2 * areaTilde) ≠ 0 := by
    have : uB + uA + -(2 * c ^ 2 * areaTilde) = 2 * lamC ^ 2 * c ^ 2 * area := by
      simp only [uA, uB, snellUA_apply, snellUB_apply, conwaySA_apply, conwaySB_apply]; ring
    rw [this]; positivity
  refine ⟨?_, ?_, ?_⟩
  · simpa only [baryPoint_one_zero_zero, externalSimilarApexA_apply] using
      line_baryPoint_eq_baryLine_of_cross h
        (u := 0) (v := uB) (w := -uC) (by norm_num) hsA hA_ne (by simp [baryCross_def])
  · simpa only [baryPoint_zero_one_zero, externalSimilarApexB_apply] using
      line_baryPoint_eq_baryLine_of_cross h
        (u := -uA) (v := 0) (w := uC) (by norm_num) hsB hB_ne (by simp [baryCross_def])
  · simpa only [baryPoint_zero_zero_one, externalSimilarApexC_apply] using
      line_baryPoint_eq_baryLine_of_cross h
        (u := uA) (v := -uB) (w := 0) (by norm_num) hsC hC_ne (by simp [baryCross_def])

private lemma dist_ratio_baryEdge (A B C : P) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < dist B C) :
    dist C (baryPoint A B C 0 p q) / dist B (baryPoint A B C 0 p q) = p / q := by
  set s := q + p; have hs : s ≠ 0 := by positivity
  have hsum1 : s⁻¹ * 0 + s⁻¹ * p + s⁻¹ * q = 1 := by dsimp [s]; field_simp [hs]; ring
  have hbary : baryPoint A B C 0 p q = baryPoint A B C (s⁻¹ * 0) (s⁻¹ * p) (s⁻¹ * q) :=
    (baryPoint_smul A B C (inv_ne_zero hs) 0 p q).symm
  have hdC : dist C (baryPoint A B C 0 p q) = (p / s) * dist B C := by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (div_nonneg hp.le (by positivity)) ha.le), hbary]
    conv_lhs => arg 1; arg 1; rw [← baryPoint_zero_zero_one A B C]
    rw [dist_baryPoint_sq_of_sum_eq_one A B C
      (x₁ := 0) (y₁ := 0) (z₁ := 1) (x₂ := s⁻¹ * 0) (y₂ := s⁻¹ * p) (z₂ := s⁻¹ * q)
      (by norm_num) hsum1]; field_simp [hs]; ring
  have hdB : dist B (baryPoint A B C 0 p q) = (q / s) * dist B C := by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (div_nonneg hq.le (by positivity)) ha.le), hbary]
    conv_lhs => arg 1; arg 1; rw [← baryPoint_zero_one_zero A B C]
    rw [dist_baryPoint_sq_of_sum_eq_one A B C
      (x₁ := 0) (y₁ := 1) (z₁ := 0) (x₂ := s⁻¹ * 0) (y₂ := s⁻¹ * p) (z₂ := s⁻¹ * q)
      (by norm_num) hsum1]; field_simp [hs]; ring
  rw [hdC, hdB]; field_simp [hs, ha.ne', hq.ne']
/-- Ceva sideline ratio identity (`\eqref{eq:mainCeva}`) and Ceva product $= 1$ for
$A_0 = AA_1 \cap BC$, $B_0 = BB_1 \cap CA$, $C_0 = CC_1 \cap AB$. -/
theorem ceva_ratio_similar_triangles (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    let A := T.points 0; let B := T.points 1; let C := T.points 2
    let a := dist B C; let b := dist C A; let c := dist A B
    let uA := snellUA a b c lamA lamB lamC T.volume Ttilde.volume
    let uB := snellUB a b c lamA lamB lamC T.volume Ttilde.volume
    let uC := snellUC a b c lamA lamB lamC T.volume Ttilde.volume
    let A₁ := externalSimilarApexA A B C lamA lamB lamC T.volume Ttilde.volume
    let A₀ := baryPoint A B C 0 uC uB; let B₀ := baryPoint A B C uC 0 uA
    let C₀ := baryPoint A B C uB uA 0
    let β := ∠ C B A; let βt := ∠ (Ttilde.points 2) (Ttilde.points 1) (Ttilde.points 0)
    let γ := ∠ A C B; let γt := ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1)
    (0 < uB → 0 < uC → A₀ ∈ line[ℝ, B, C] ∧ A₀ ∈ line[ℝ, A, A₁] ∧ dist C A₀ / dist B A₀ =
        (lamB * b ^ 2 * Real.sin (γ + γt)) / (lamC * c ^ 2 * Real.sin (β + βt))) ∧
    (0 < uA → 0 < uB → 0 < uC →
      (dist C A₀ / dist B A₀) * (dist B C₀ / dist A C₀) * (dist A B₀ / dist C B₀) = 1) := by
  intro A B C a b c uA uB uC A₁ A₀ B₀ C₀ β βt γ γt
  have h := triangle_affineIndependent T; obtain ⟨ha_pos, hb_pos, hc_pos⟩ := triangle_side_pos h
  refine ⟨fun huB huC ↦ ?_, fun huA huB huC ↦ ?_⟩
  · have hBC_sum : 0 + uC + uB ≠ 0 := by linarith
    have hBC_line : baryLine h 1 0 0 = line[ℝ, B, C] := by
      have hl := baryLine_baryCross_eq_line h (x₁ := 0) (y₁ := 1) (z₁ := 0)
        (x₂ := 0) (y₂ := 0) (z₂ := 1) (by norm_num) (by norm_num)
        (by rw [baryPoint_zero_one_zero, baryPoint_zero_zero_one]
            exact h.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      rwa [baryPoint_zero_one_zero, baryPoint_zero_zero_one,
        show baryCross ((0 : ℝ), 1, 0) (0, 0, 1) = (1, 0, 0) by simp [baryCross_def]] at hl
    have hAA₁_line :=
      (line_vertex_externalApexes_eq h hlamA hlamB hlamC T.volume_pos Ttilde.volume_pos).1
    refine ⟨by rw [← hBC_line, baryPoint_mem_baryLine_iff h hBC_sum]; ring,
      by rw [hAA₁_line, baryPoint_mem_baryLine_iff h hBC_sum]; ring, ?_⟩
    rw [dist_ratio_baryEdge A B C huC huB ha_pos]; dsimp only [uB, uC]
    rw [snellUC_eq_mul_sin T Ttilde ha hb hc, snellUB_eq_mul_sin T Ttilde ha hb hc]
    have hsin_ne : Real.sin (β + βt) ≠ 0 := right_ne_zero_of_mul (by
      rw [← snellUB_eq_mul_sin T Ttilde ha hb hc]; exact huB.ne')
    dsimp only [a, b, c, A, B, C, β, βt, γ, γt]
    field_simp [hsin_ne, ha_pos.ne', hc_pos.ne', hlamA.ne', hlamC.ne']
  · have hB₀ : baryPoint B C A 0 uA uC = B₀ :=
      baryPoint_cyclic A B C (x := 0) (y := uA) (z := uC) (by linarith)
    have hC₀ : baryPoint C A B 0 uB uA = C₀ :=
      (baryPoint_cyclic B C A (x := 0) (y := uB) (z := uA) (by linarith)).trans
        (baryPoint_cyclic A B C (x := uA) (y := 0) (z := uB) (by linarith))
    have rB : dist A B₀ / dist C B₀ = uA / uC := by
      rw [← hB₀]; exact dist_ratio_baryEdge B C A huA huC hb_pos
    have rC : dist B C₀ / dist A C₀ = uB / uA := by
      rw [← hC₀]; exact dist_ratio_baryEdge C A B huB huA hc_pos
    rw [dist_ratio_baryEdge A B C huC huB ha_pos, rB, rC]; field_simp [huA.ne', huB.ne', huC.ne']
/-- Unique concurrence of the cevians $A A_1$, $B B_1$, and $C C_1$ at
$F = \mathrm{mainConstructionPoint}\,A\,B\,C\,\lambda_A\,\lambda_B\,\lambda_C\,\mathrm{area}\,
\widetilde{\mathrm{area}}$. -/
theorem existsUnique_mem_cevian_lines_construction
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {lamA lamB lamC area areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (harea_pos : 0 < area) (hareaT_pos : 0 < areaTilde)
    (harea : 16 * area ^ 2 = heronPoly16 (dist B C) (dist C A) (dist A B))
    (hareaT : 16 * areaTilde ^ 2 =
      heronPoly16 (lamA * dist B C) (lamB * dist C A) (lamC * dist A B)) : ∃! F : P,
      F ∈ line[ℝ, A, externalSimilarApexA A B C lamA lamB lamC area areaTilde] ∧
      F ∈ line[ℝ, B, externalSimilarApexB A B C lamA lamB lamC area areaTilde] ∧
      F ∈ line[ℝ, C, externalSimilarApexC A B C lamA lamB lamC area areaTilde] := by
  set uA := snellUA (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
  set uB := snellUB (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
  set uC := snellUC (dist B C) (dist C A) (dist A B) lamA lamB lamC area areaTilde
  set D := uB * uC + uC * uA + uA * uB
  obtain ⟨ha, hb, hc⟩ := triangle_side_pos h
  have hD := snellU_pair_prod_sum_pos ha hb hc hlamA hlamB hlamC harea_pos hareaT_pos harea hareaT
  obtain ⟨hL_A, hL_B, hL_C⟩ :=
    line_vertex_externalApexes_eq h hlamA hlamB hlamC harea_pos hareaT_pos
  refine ⟨mainConstructionPoint A B C lamA lamB lamC area areaTilde,
    ⟨by rw [hL_A, mainConstructionPoint_apply, baryPoint_mem_baryLine_iff h hD.ne']; ring,
     by rw [hL_B, mainConstructionPoint_apply, baryPoint_mem_baryLine_iff h hD.ne']; ring,
     by rw [hL_C, mainConstructionPoint_apply, baryPoint_mem_baryLine_iff h hD.ne']; ring⟩, ?_⟩
  rintro X ⟨hXA, hXB, hXC⟩
  rw [hL_A, mem_baryLine_iff] at hXA; rw [hL_B, mem_baryLine_iff] at hXB
  rw [hL_C, mem_baryLine_iff] at hXC
  rcases hXA with ⟨hX, eqA⟩; rcases hXB with ⟨_, eqB⟩; rcases hXC with ⟨_, eqC⟩
  set x := spanBaryCoord h 0 ⟨X, hX⟩; set y := spanBaryCoord h 1 ⟨X, hX⟩
  set z := spanBaryCoord h 2 ⟨X, hX⟩
  have hsum : x + y + z = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_spanBaryCoord h ⟨X, hX⟩
  have hy : uB * y = uA * x := by linarith
  have hz : uC * z = uA * x := by linarith
  have hyz : uC * z = uB * y := by linarith
  have hcx : D * x = uB * uC := by
    dsimp [D]; linear_combination (uB * uC) * hsum - uC * hy - uB * hz
  have hcy : D * y = uC * uA := by
    dsimp [D]; linear_combination (uC * uA) * hsum + uC * hy - uA * hyz
  have hcz : D * z = uA * uB := by
    dsimp [D]; linear_combination (uA * uB) * hsum + uB * hz + uA * hyz
  have hX_eq := baryPoint_spanBaryCoord h ⟨X, hX⟩; dsimp only at hX_eq
  rw [← hX_eq, mainConstructionPoint_apply, ← baryPoint_smul A B C hD.ne' _ _ _, hcx, hcy, hcz]
private lemma sin_angle_eq_of_mem_line {A B X Q : P} (hXA : X ≠ A) (hX : X ∈ line[ℝ, A, Q]) :
    Real.sin (∠ B A X) = Real.sin (∠ B A Q) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
  have hv : X -ᵥ A = t • (Q -ᵥ A) := by rw [← ht, AffineMap.lineMap_apply, vadd_vsub]
  have ht_ne : t ≠ 0 := fun h0 ↦ hXA (vsub_eq_zero_iff_eq.mp (by rw [hv, h0, zero_smul]))
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, hv]
  rcases ht_ne.lt_or_gt with hneg | hpos
  · rw [InnerProductGeometry.angle_smul_right_of_neg _ _ hneg,
      InnerProductGeometry.angle_neg_right, Real.sin_pi_sub]
  · rw [InnerProductGeometry.angle_smul_right_of_pos _ _ hpos]

private lemma sin_angle_ratio_mainConstruction_single
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC) (hareaT_pos : 0 < areaTilde)
    (hareaT : 16 * areaTilde ^ 2 = heronPoly16 (lamA * dist (T.points 1) (T.points 2))
        (lamB * dist (T.points 2) (T.points 0)) (lamC * dist (T.points 0) (T.points 1)))
    (hF_side : NotOnSidelines (T.points 0) (T.points 1) (T.points 2)
      (mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
        lamA lamB lamC T.volume areaTilde)) :
    let F := mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume areaTilde
    Real.sin (∠ F (T.points 0) (T.points 1)) / Real.sin (∠ F (T.points 2) (T.points 1)) =
      lamC / lamA := by
  intro F; set A := T.points 0; set B := T.points 1; set C := T.points 2
  set a := dist B C; set c := dist A B
  set A₁ := externalSimilarApexA A B C lamA lamB lamC T.volume areaTilde
  set C₁ := externalSimilarApexC A B C lamA lamB lamC T.volume areaTilde
  have h := triangle_affineIndependent T
  have harea := (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  obtain ⟨ha_pos, hb_pos, hc_pos⟩ := triangle_side_pos h
  have hBC : B ≠ C := h.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have ⟨hFA, _, hFC⟩ := ne_vertices_of_notOnSidelines hF_side
  have hA₁_ne_A : A₁ ≠ A := by
    rw [← baryPoint_one_zero_zero A B C]
    exact (baryPoint_unit_ne_of_coord_neg h (u := 1) (v := 0) (w := 0) (by norm_num) 0
      (by simp [baryWeights_zero]) A₁
      (orthBaryCoord_zero_externalSimilarApexA_neg h hlamA.ne' T.volume_pos hareaT_pos)).symm
  have hC₁_ne_C : C₁ ≠ C := by
    rw [← baryPoint_zero_zero_one A B C]
    exact (baryPoint_unit_ne_of_coord_neg h (u := 0) (v := 0) (w := 1) (by norm_num) 2
      (by simp [baryWeights_two]) C₁
      (orthBaryCoord_two_externalSimilarApexC_neg h hlamC.ne' T.volume_pos hareaT_pos)).symm
  obtain ⟨hL_A, _, hL_C⟩ :=
    line_vertex_externalApexes_eq h hlamA hlamB hlamC T.volume_pos hareaT_pos
  have hD := snellU_pair_prod_sum_pos ha_pos hb_pos hc_pos
    hlamA hlamB hlamC T.volume_pos hareaT_pos harea hareaT
  have hFA_line : F ∈ line[ℝ, A, A₁] := by
    change mainConstructionPoint (T.points 0) (T.points 1) (T.points 2) lamA lamB lamC T.volume
      areaTilde ∈ line[ℝ, T.points 0, externalSimilarApexA (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume areaTilde]
    rw [hL_A, mainConstructionPoint_apply, baryPoint_mem_baryLine_iff h hD.ne']; ring
  have hFC_line : F ∈ line[ℝ, C, C₁] := by
    change mainConstructionPoint (T.points 0) (T.points 1) (T.points 2) lamA lamB lamC T.volume
      areaTilde ∈ line[ℝ, T.points 2, externalSimilarApexC (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume areaTilde]
    rw [hL_C, mainConstructionPoint_apply, baryPoint_mem_baryLine_iff h hD.ne']; ring
  have hsin_FAB : Real.sin (∠ F A B) = Real.sin (∠ B A A₁) :=
    (angle_comm F A B) ▸ sin_angle_eq_of_mem_line hFA hFA_line
  have hsin_FCB : Real.sin (∠ F C B) = Real.sin (∠ C₁ C B) := by
    rw [angle_comm F C B, angle_comm C₁ C B]; exact sin_angle_eq_of_mem_line hFC hFC_line
  set r := (c * lamC) / (a * lamA)
  have hdA₁B : dist A₁ B = (lamC / lamA) * c :=
    (externalSimilarApexA_dist A B C hlamA hlamB.le hlamC.le ha_pos T.volume_pos harea hareaT).2
  have hdC₁B : dist C₁ B = (lamA / lamC) * a :=
    (externalSimilarApexC_dist A B C hlamA.le hlamB.le hlamC hc_pos T.volume_pos harea hareaT).1
  have hs1 : dist A B = r * dist C₁ B := by
    rw [hdC₁B]; dsimp only [r, a, c, A, B, C]; field_simp [ha_pos.ne', hlamA.ne', hlamC.ne']
  have hs2 : dist A₁ B = r * dist C B := by
    rw [hdA₁B, dist_comm C B]; dsimp only [r, a, c, A, B, C]
    field_simp [ha_pos.ne', hlamA.ne', hlamC.ne']
  have hs3 : dist A A₁ = r * dist C₁ C := dist_mul_of_eq_angle_of_dist_mul C₁ B C A B A₁ r
    (angle_ABA₁_eq_angle_C₁BC A B C hlamA hlamB.le hlamC ha_pos hc_pos T.volume_pos harea hareaT)
    hs1 hs2
  have hang_eq : ∠ A A₁ B = ∠ C₁ C B := angle_eq_of_scaled_sides (by positivity) hC₁_ne_C hBC hs3
    (by simpa only [dist_comm] using hs2) hs1
  have hlaw1 := EuclideanGeometry.law_sin B A A₁; have hlaw2 := EuclideanGeometry.law_sin B A₁ A
  rw [angle_comm A₁ B A] at hlaw1; rw [dist_comm A₁ A] at hlaw2
  have hs_FCB : Real.sin (∠ F C B) ≠ 0 := (sin_pos_of_not_collinear fun hcol ↦ by
    have hmem := hcol.mem_affineSpan_of_mem_of_ne (p₁ := C) (p₂ := B) (p₃ := F)
      (by simp) (by simp) (by simp) hBC.symm
    rw [Set.pair_comm] at hmem; exact hF_side.1 (by simpa only [F] using hmem)).ne'
  have hs_BA₁A : Real.sin (∠ B A₁ A) ≠ 0 := by
    rw [angle_comm B A₁ A, hang_eq, ← hsin_FCB]; exact hs_FCB
  have hdAA₁ : dist A A₁ ≠ 0 := dist_ne_zero.mpr hA₁_ne_A.symm
  have hsinB : Real.sin (∠ A B A₁) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, mul_eq_zero] at hlaw2; exact hlaw2.elim hs_BA₁A hdAA₁
  have hcancel : Real.sin (∠ B A A₁) * dist A B = dist A₁ B * Real.sin (∠ B A₁ A) :=
    mul_right_cancel₀ (mul_ne_zero hsinB hdAA₁) (by
      linear_combination (Real.sin (∠ A B A₁) * dist A B) * hlaw1 -
        (Real.sin (∠ A B A₁) * dist A₁ B) * hlaw2)
  rw [hdA₁B] at hcancel
  have hcancel2 : Real.sin (∠ B A A₁) = (lamC / lamA) * Real.sin (∠ B A₁ A) :=
    mul_right_cancel₀ hc_pos.ne' (by change Real.sin (∠ B A A₁) * c = _; linarith)
  rw [hsin_FAB, hsin_FCB, ← hang_eq, angle_comm A A₁ B,
    div_eq_div_iff hs_BA₁A hlamA.ne', hcancel2]; field_simp [hlamA.ne']

/-- **Main Construction Theorem**: the point $F$ constructed by intersecting $AA_1$, $BB_1$, and
$CC_1$ is a Snell--Fagnano point of $T$ with refraction coefficients
$(\lambda_B / \lambda_C, \lambda_C / \lambda_A, \lambda_A / \lambda_B)$ whenever $F$ lies off the
three sidelines of $T$. -/
theorem mainConstruction_isSnellFagnanoPoint
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC) (hareaT_pos : 0 < areaTilde)
    (hareaT : 16 * areaTilde ^ 2 = heronPoly16 (lamA * dist (T.points 1) (T.points 2))
        (lamB * dist (T.points 2) (T.points 0)) (lamC * dist (T.points 0) (T.points 1)))
    (hF_side : NotOnSidelines (T.points 0) (T.points 1) (T.points 2)
      (mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
        lamA lamB lamC T.volume areaTilde)) :
    IsSnellFagnanoPoint (T.points 0) (T.points 1) (T.points 2)
      (mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
        lamA lamB lamC T.volume areaTilde) (lamB / lamC) (lamC / lamA) (lamA / lamB) := by
  set T1 := triangleCyclic T; set T2 := triangleCyclic T1
  have hF_step : ∀ (T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lA lB lC : ℝ},
      0 < lA → 0 < lB → 0 < lC →
      16 * areaTilde ^ 2 = heronPoly16 (lA * dist (T'.points 1) (T'.points 2))
        (lB * dist (T'.points 2) (T'.points 0)) (lC * dist (T'.points 0) (T'.points 1)) →
      mainConstructionPoint ((triangleCyclic T').points 0) ((triangleCyclic T').points 1)
        ((triangleCyclic T').points 2) lB lC lA (triangleCyclic T').volume areaTilde =
      mainConstructionPoint (T'.points 0) (T'.points 1) (T'.points 2)
        lA lB lC T'.volume areaTilde := by
    intro T' lA lB lC hlA hlB hlC haT'
    obtain ⟨ha', hb', hc'⟩ := triangle_side_pos (triangle_affineIndependent T')
    have hD' := snellU_pair_prod_sum_pos ha' hb' hc' hlA hlB hlC
      T'.volume_pos hareaT_pos (heronPoly16_eq_sixteen_mul_volume_sq T').symm haT'
    obtain ⟨huA, huB, huC⟩ := snellU_cyclic (dist (T'.points 1) (T'.points 2))
      (dist (T'.points 2) (T'.points 0)) (dist (T'.points 0) (T'.points 1))
      lA lB lC T'.volume areaTilde
    rw [triangleCyclic_volume]; simp only [triangleCyclic, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, mainConstructionPoint_apply, huA, huB, huC]
    exact baryPoint_cyclic _ _ _ (by linarith)
  have hareaT1 : 16 * areaTilde ^ 2 = heronPoly16 (lamB * dist (T1.points 1) (T1.points 2))
      (lamC * dist (T1.points 2) (T1.points 0)) (lamA * dist (T1.points 0) (T1.points 1)) := by
    simp only [T1, triangleCyclic, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, hareaT, heronPoly16_apply]; ring
  have hF1 := hF_step T hlamA hlamB hlamC hareaT
  have hF2 := (hF_step T1 hlamB hlamC hlamA hareaT1).trans hF1
  have hr1 := sin_angle_ratio_mainConstruction_single T hlamA hlamB hlamC hareaT_pos hareaT hF_side
  have hr2 := sin_angle_ratio_mainConstruction_single T1 hlamB hlamC hlamA hareaT_pos hareaT1
    (by rw [hF1]; exact ⟨hF_side.2.1, hF_side.2.2, hF_side.1⟩)
  have hr3 := sin_angle_ratio_mainConstruction_single T2 hlamC hlamA hlamB hareaT_pos
    (by simp only [T2, T1, triangleCyclic, cons_val_zero, cons_val_one,
          cons_val_two, head_cons, tail_cons, hareaT, heronPoly16_apply]; ring)
    (by rw [hF2]; exact ⟨hF_side.2.2, hF_side.1, hF_side.2.1⟩)
  rw [hF1] at hr2; rw [hF2] at hr3; rw [isSnellFagnanoPoint_iff]; exact ⟨hr3, hr1, hr2⟩

/-- When the constructed point $F$ lies in `T.interior`, its pedal triangle minimizes
`weightedTrianglePerimeter lamA lamB lamC` globally over the sidelines of $T$. -/
theorem mainConstruction_pedal_minimizes_of_mem_interior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC) (hareaT_pos : 0 < areaTilde)
    (hareaT : 16 * areaTilde ^ 2 = heronPoly16 (lamA * dist (T.points 1) (T.points 2))
        (lamB * dist (T.points 2) (T.points 0)) (lamC * dist (T.points 0) (T.points 1)))
    (hF_int : mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume areaTilde ∈ T.interior) :
    let F := mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume areaTilde
    ∀ X ∈ line[ℝ, T.points 1, T.points 2], ∀ Y ∈ line[ℝ, T.points 2, T.points 0],
      ∀ Z ∈ line[ℝ, T.points 0, T.points 1], weightedTrianglePerimeter lamA lamB lamC
          (lineFoot (T.points 1) (T.points 2) F) (lineFoot (T.points 2) (T.points 0) F)
          (lineFoot (T.points 0) (T.points 1) F) ≤
          weightedTrianglePerimeter lamA lamB lamC X Y Z :=
  (snellFagnano_iff_pedal_minimizes_of_mem_interior hF_int hlamA hlamB hlamC).mp
    (mainConstruction_isSnellFagnanoPoint T hlamA hlamB hlamC hareaT_pos hareaT
      (notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hF_int).1)

/-- Exact barycentric and tripolar identification of the isogonal conjugate $F^*$ of
`mainConstructionPoint`: $F^* = \mathrm{bary}_{A,B,C}(a^2 u_A : b^2 u_B : c^2 u_C)$ realizes
tripolar coordinates $(\lambda_A : \lambda_B : \lambda_C)$. -/
theorem isogonalConjugate_mainConstruction_hasTripolarCoords
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC areaTilde : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC) (hareaT_pos : 0 < areaTilde)
    (hareaT : 16 * areaTilde ^ 2 = heronPoly16 (lamA * dist (T.points 1) (T.points 2))
        (lamB * dist (T.points 2) (T.points 0)) (lamC * dist (T.points 0) (T.points 1)))
    (hF_side : NotOnSidelines (T.points 0) (T.points 1) (T.points 2)
      (mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
        lamA lamB lamC T.volume areaTilde))
    (hF_circ : mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume areaTilde ∉ T.circumsphere) :
    let A := T.points 0; let B := T.points 1; let C := T.points 2
    let a := dist B C; let b := dist C A; let c := dist A B
    let F := mainConstructionPoint A B C lamA lamB lamC T.volume areaTilde
    let Fstar := isogonalConjugate (triangle_affineIndependent T) F
    HasTripolarCoords A B C Fstar lamA lamB lamC ∧ Fstar = baryPoint A B C
      (a ^ 2 * snellUA a b c lamA lamB lamC T.volume areaTilde)
      (b ^ 2 * snellUB a b c lamA lamB lamC T.volume areaTilde)
      (c ^ 2 * snellUC a b c lamA lamB lamC T.volume areaTilde) := by
  intro A B C a b c F Fstar
  have hsf := mainConstruction_isSnellFagnanoPoint T hlamA hlamB hlamC hareaT_pos hareaT hF_side
  rw [isSnellFagnanoPoint_iff] at hsf
  refine ⟨hasTripolarCoords_isogonalConjugate_of_sin_angle_div_eq T hlamA hlamB hlamC
    hF_side hF_circ hsf.1 hsf.2.1 hsf.2.2, ?_⟩
  have h := triangle_affineIndependent T; obtain ⟨ha, hb, hc⟩ := triangle_side_pos h
  have harea := (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  obtain ⟨hb0, hb1, hb2⟩ := orthBaryCoord_mainConstructionPoint h hlamA hlamB hlamC
    T.volume_pos hareaT_pos harea hareaT
  set uA := snellUA a b c lamA lamB lamC T.volume areaTilde
  set uB := snellUB a b c lamA lamB lamC T.volume areaTilde
  set uC := snellUC a b c lamA lamB lamC T.volume areaTilde; set D := uB * uC + uC * uA + uA * uB
  have hD := snellU_pair_prod_sum_pos ha hb hc
    hlamA hlamB hlamC T.volume_pos hareaT_pos harea hareaT
  obtain ⟨hx0, hy0, _⟩ := (notOnSidelines_iff_orthBaryCoord_ne_zero h F).mp hF_side
  rw [hb0] at hx0; rw [hb1] at hy0
  have huA : uA ≠ 0 := fun hz ↦ hy0 (by simp [hz]); have huB : uB ≠ 0 := fun hz ↦ hx0 (by simp [hz])
  have huC : uC ≠ 0 := fun hz ↦ hx0 (by simp [hz])
  rw [show Fstar = baryPoint A B C (a ^ 2 * orthBaryCoord h 1 F * orthBaryCoord h 2 F)
      (b ^ 2 * orthBaryCoord h 0 F * orthBaryCoord h 2 F)
      (c ^ 2 * orthBaryCoord h 0 F * orthBaryCoord h 1 F) by
      dsimp only [Fstar]; rw [isogonalConjugate_def, paramIsogonalPoint_def]; rfl,
    hb0, hb1, hb2, ← baryPoint_smul A B C (by positivity : D ^ 2 / (uA * uB * uC) ≠ 0) _ _ _]
  congr 1 <;> (field_simp [hD.ne', huA, huB, huC]; exact mul_div_cancel_left₀ _ hD.ne')

private lemma triangle_angle_Ioo (T : Affine.Triangle ℝ P) :
    0 < ∠ (T.points 1) (T.points 0) (T.points 2) ∧
      ∠ (T.points 1) (T.points 0) (T.points 2) < Real.pi := by
  have hnc : ¬Collinear ℝ ({T.points 1, T.points 0, T.points 2} : Set P) := by
    have hset : ({T.points 1, T.points 0, T.points 2} : Set P) = Set.range T.points := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false]; tauto
    rw [hset]; exact affineIndependent_iff_not_collinear.mp T.independent
  have hsin := sin_pos_of_not_collinear hnc
  exact ⟨lt_of_le_of_ne (angle_nonneg _ _ _) (fun h ↦ by simp [← h] at hsin),
    lt_of_le_of_ne (angle_le_pi _ _ _) (fun h ↦ by simp [h] at hsin)⟩

private lemma sin_pos_iff_lt_pi_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    0 < Real.sin θ ↔ θ < Real.pi := by
  refine ⟨fun hsin ↦ ?_, Real.sin_pos_of_pos_of_lt_pi h0⟩
  by_contra! hpi
  have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at hnn; linarith

private lemma sin_nonneg_iff_le_pi_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    0 ≤ Real.sin θ ↔ θ ≤ Real.pi := by
  refine ⟨fun hsin ↦ ?_, Real.sin_nonneg_of_nonneg_of_le_pi h0.le⟩
  by_contra! hpi
  have hpos := Real.sin_pos_of_pos_of_lt_pi (x := θ - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at hpos; linarith

/-- Sign criterion for `snellUA`: $u_A > 0 \iff \alpha + \tilde{\alpha} < \pi$. -/
theorem snellUA_pos_iff_angle_add_lt_pi
    (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ} (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    0 < snellUA (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume ↔
      ∠ (T.points 1) (T.points 0) (T.points 2) +
        ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2) < Real.pi := by
  obtain ⟨_, _, _⟩ := triangle_side_pos (triangle_affineIndependent T)
  obtain ⟨_, _⟩ := triangle_angle_Ioo T; obtain ⟨_, _⟩ := triangle_angle_Ioo Ttilde
  rw [snellUA_eq_mul_sin T Ttilde ha hb hc, mul_pos_iff_of_pos_left (by positivity)]
  exact sin_pos_iff_lt_pi_of_Ioo (by linarith) (by linarith)

/-- Weak sign criterion for `snellUA`: $u_A \ge 0 \iff \alpha + \tilde{\alpha} \le \pi$. -/
theorem snellUA_nonneg_iff_angle_add_le_pi
    (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ} (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    0 ≤ snellUA (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume ↔
      ∠ (T.points 1) (T.points 0) (T.points 2) +
        ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2) ≤ Real.pi := by
  obtain ⟨_, _, _⟩ := triangle_side_pos (triangle_affineIndependent T)
  obtain ⟨_, _⟩ := triangle_angle_Ioo T; obtain ⟨_, _⟩ := triangle_angle_Ioo Ttilde
  rw [snellUA_eq_mul_sin T Ttilde ha hb hc, mul_nonneg_iff_of_pos_left (by positivity)]
  exact sin_nonneg_iff_le_pi_of_Ioo (by linarith) (by linarith)

private lemma snellU_triple_iff_of_single (R : ℝ → ℝ → Prop)
    (hsingle : ∀ (T Ttilde : Affine.Triangle ℝ P) (lamA lamB lamC : ℝ),
      0 < lamB → 0 < lamC →
      dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2) →
      dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0) →
      dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1) →
      (R 0 (snellUA (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume) ↔
        R (∠ (T.points 1) (T.points 0) (T.points 2) +
          ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2)) Real.pi))
    (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    let a := dist (T.points 1) (T.points 2); let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    (R 0 (snellUA a b c lamA lamB lamC T.volume Ttilde.volume) ∧
      R 0 (snellUB a b c lamA lamB lamC T.volume Ttilde.volume) ∧
      R 0 (snellUC a b c lamA lamB lamC T.volume Ttilde.volume)) ↔
    (R (∠ (T.points 1) (T.points 0) (T.points 2) +
        ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2)) Real.pi ∧
      R (∠ (T.points 2) (T.points 1) (T.points 0) +
        ∠ (Ttilde.points 2) (Ttilde.points 1) (Ttilde.points 0)) Real.pi ∧
      R (∠ (T.points 0) (T.points 2) (T.points 1) +
        ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1)) Real.pi) := by
  have h1 := hsingle T Ttilde lamA lamB lamC hlamB hlamC ha hb hc
  have h2 := hsingle (triangleCyclic T) (triangleCyclic Ttilde) lamB lamC lamA hlamC hlamA hb hc ha
  have h3 := hsingle (triangleCyclic (triangleCyclic T)) (triangleCyclic (triangleCyclic Ttilde))
    lamC lamA lamB hlamA hlamB hc ha hb
  have hc1 := snellU_cyclic (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
    (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume
  have hc2 := snellU_cyclic (dist (T.points 2) (T.points 0)) (dist (T.points 0) (T.points 1))
    (dist (T.points 1) (T.points 2)) lamB lamC lamA T.volume Ttilde.volume
  rw [triangleCyclic_volume, triangleCyclic_volume] at h2
  repeat rw [triangleCyclic_volume] at h3
  simp only [triangleCyclic, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons] at h2 h3
  rw [hc1.1] at h2; rw [hc2.1, hc1.2.1] at h3; tauto

private lemma snellU_pos_triple_iff (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    let a := dist (T.points 1) (T.points 2); let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    (0 < snellUA a b c lamA lamB lamC T.volume Ttilde.volume ∧
      0 < snellUB a b c lamA lamB lamC T.volume Ttilde.volume ∧
      0 < snellUC a b c lamA lamB lamC T.volume Ttilde.volume) ↔
    (∠ (T.points 1) (T.points 0) (T.points 2) +
        ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2) < Real.pi ∧
      ∠ (T.points 2) (T.points 1) (T.points 0) +
        ∠ (Ttilde.points 2) (Ttilde.points 1) (Ttilde.points 0) < Real.pi ∧
      ∠ (T.points 0) (T.points 2) (T.points 1) +
        ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1) < Real.pi) :=
  snellU_triple_iff_of_single (· < ·) (fun T' Tt' _ _ _ ↦ snellUA_pos_iff_angle_add_lt_pi T' Tt')
    T Ttilde hlamA hlamB hlamC ha hb hc

private lemma scaled_triangle_heronPoly16 (T Ttilde : Affine.Triangle ℝ P) {lamA lamB lamC : ℝ}
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    16 * Ttilde.volume ^ 2 = heronPoly16 (lamA * dist (T.points 1) (T.points 2))
      (lamB * dist (T.points 2) (T.points 0)) (lamC * dist (T.points 0) (T.points 1)) := by
  rw [← ha, ← hb, ← hc, heronPoly16_eq_sixteen_mul_volume_sq Ttilde]

/-- **Exact Interiority Equivalence**: the constructed point $F$ lies in the open interior
`T.interior` if and only if $\alpha + \tilde{\alpha} < \pi$, $\beta + \tilde{\beta} < \pi$, and
$\gamma + \tilde{\gamma} < \pi$. -/
theorem mainConstruction_mem_interior_iff
    (T Ttilde : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume Ttilde.volume ∈ T.interior ↔
      ∠ (T.points 1) (T.points 0) (T.points 2) +
        ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2) < Real.pi ∧
      ∠ (T.points 2) (T.points 1) (T.points 0) +
        ∠ (Ttilde.points 2) (Ttilde.points 1) (Ttilde.points 0) < Real.pi ∧
      ∠ (T.points 0) (T.points 2) (T.points 1) +
        ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1) < Real.pi := by
  have htriple := snellU_pos_triple_iff T Ttilde hlamA hlamB hlamC ha hb hc; dsimp only at htriple
  rw [← htriple, mem_interior_iff_orthBaryCoord_pos]
  have h := triangle_affineIndependent T; obtain ⟨ha_pos, hb_pos, hc_pos⟩ := triangle_side_pos h
  have harea := (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  have hareaT := scaled_triangle_heronPoly16 T Ttilde ha hb hc
  obtain ⟨hb0, hb1, hb2⟩ := orthBaryCoord_mainConstructionPoint h hlamA hlamB hlamC
    T.volume_pos Ttilde.volume_pos harea hareaT
  set uA := snellUA (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
    (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume
  set uB := snellUB (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
    (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume
  set uC := snellUC (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
    (dist (T.points 0) (T.points 1)) lamA lamB lamC T.volume Ttilde.volume
  have hD := snellU_pair_prod_sum_pos ha_pos hb_pos hc_pos
    hlamA hlamB hlamC T.volume_pos Ttilde.volume_pos harea hareaT
  rw [hb0, hb1, hb2, div_pos_iff_of_pos_right hD, div_pos_iff_of_pos_right hD,
    div_pos_iff_of_pos_right hD]
  refine ⟨fun ⟨hBC, hCA, hAB⟩ ↦ ?_,
    fun ⟨huA, huB, huC⟩ ↦ ⟨mul_pos huB huC, mul_pos huC huA, mul_pos huA huB⟩⟩
  rcases lt_trichotomy uA 0 with huA_neg | huA0 | huA_pos
  · have huC_neg : uC < 0 := by nlinarith
    have huB_neg : uB < 0 := by nlinarith
    obtain ⟨hα, hβ, hγ⟩ := (snellU_triple_iff_of_single (fun x y ↦ ¬ x ≤ y)
      (fun T' Tt' _ _ _ h1 h2 h3 h4 h5 ↦
        not_congr (snellUA_nonneg_iff_angle_add_le_pi T' Tt' h1 h2 h3 h4 h5))
      T Ttilde hlamA hlamB hlamC ha hb hc).mp
      ⟨not_le.mpr huA_neg, not_le.mpr huB_neg, not_le.mpr huC_neg⟩
    push Not at hα hβ hγ
    have hsumT := angle_add_angle_add_angle_eq_pi (T.points 1)
      (h.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    have hsumTt := angle_add_angle_add_angle_eq_pi (Ttilde.points 1)
      ((triangle_affineIndependent Ttilde).injective.ne (by decide : (0 : Fin 3) ≠ 2))
    dsimp at hsumT hsumTt
    rw [angle_comm (T.points 2) (T.points 0) (T.points 1),
      angle_comm (T.points 0) (T.points 1) (T.points 2),
      angle_comm (T.points 1) (T.points 2) (T.points 0)] at hsumT
    rw [angle_comm (Ttilde.points 2) (Ttilde.points 0) (Ttilde.points 1),
      angle_comm (Ttilde.points 0) (Ttilde.points 1) (Ttilde.points 2),
      angle_comm (Ttilde.points 1) (Ttilde.points 2) (Ttilde.points 0)] at hsumTt
    linarith [Real.pi_pos]
  · rw [huA0, zero_mul] at hAB; exact absurd hAB (lt_irrefl 0)
  · exact ⟨huA_pos, (mul_pos_iff_of_pos_left huA_pos).mp hAB,
      (mul_pos_iff_of_pos_right huA_pos).mp hCA⟩
/-- Open-interior sufficient condition: if $\alpha + \tilde{\alpha} < \pi$,
$\beta + \tilde{\beta} < \pi$, and $\gamma + \tilde{\gamma} < \pi$, then the constructed point
$F$ belongs to `T.interior`. -/
theorem mainConstruction_mem_interior_of_angle_sum_lt_pi
    (T Ttilde : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1))
    (hα : ∠ (T.points 1) (T.points 0) (T.points 2) +
      ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2) < Real.pi)
    (hβ : ∠ (T.points 2) (T.points 1) (T.points 0) +
      ∠ (Ttilde.points 2) (Ttilde.points 1) (Ttilde.points 0) < Real.pi)
    (hγ : ∠ (T.points 0) (T.points 2) (T.points 1) +
      ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1) < Real.pi) :
    mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume Ttilde.volume ∈ T.interior :=
  (mainConstruction_mem_interior_iff T Ttilde hlamA hlamB hlamC ha hb hc).mpr ⟨hα, hβ, hγ⟩
/-- Closed-interior sufficient condition: under the weak angle-sum bounds
$\alpha + \tilde{\alpha} \le \pi$, $\beta + \tilde{\beta} \le \pi$, and
$\gamma + \tilde{\gamma} \le \pi$, the constructed point $F$ belongs to `T.closedInterior`. -/
theorem mainConstruction_mem_closedInterior_of_angle_sum_le_pi
    (T Ttilde : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1))
    (hα : ∠ (T.points 1) (T.points 0) (T.points 2) +
      ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2) ≤ Real.pi)
    (hβ : ∠ (T.points 2) (T.points 1) (T.points 0) +
      ∠ (Ttilde.points 2) (Ttilde.points 1) (Ttilde.points 0) ≤ Real.pi)
    (hγ : ∠ (T.points 0) (T.points 2) (T.points 1) +
      ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1) ≤ Real.pi) :
    mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume Ttilde.volume ∈ T.closedInterior := by
  rw [mem_closedInterior_iff_orthBaryCoord_nonneg]
  have h := triangle_affineIndependent T; obtain ⟨ha_pos, hb_pos, hc_pos⟩ := triangle_side_pos h
  have harea := (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  have hareaT := scaled_triangle_heronPoly16 T Ttilde ha hb hc
  obtain ⟨hb0, hb1, hb2⟩ := orthBaryCoord_mainConstructionPoint h hlamA hlamB hlamC
    T.volume_pos Ttilde.volume_pos harea hareaT
  have hD := snellU_pair_prod_sum_pos ha_pos hb_pos hc_pos
    hlamA hlamB hlamC T.volume_pos Ttilde.volume_pos harea hareaT
  obtain ⟨huA, huB, huC⟩ := (snellU_triple_iff_of_single (· ≤ ·)
    (fun T' Tt' _ _ _ ↦ snellUA_nonneg_iff_angle_add_le_pi T' Tt')
    T Ttilde hlamA hlamB hlamC ha hb hc).mpr ⟨hα, hβ, hγ⟩
  rw [hb0, hb1, hb2]; exact ⟨div_nonneg (mul_nonneg huB huC) hD.le,
    div_nonneg (mul_nonneg huC huA) hD.le, div_nonneg (mul_nonneg huA huB) hD.le⟩
/-- Equivalence between `F ∈ T.interior` and strict positivity of the homogeneous barycentric
coordinates $(a^2 u_A, b^2 u_B, c^2 u_C)$ of its isogonal conjugate $F^*$. -/
theorem mainConstruction_mem_interior_iff_isogonalConjugate_bary_pos
    (T Ttilde : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    let a := dist (T.points 1) (T.points 2); let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
      lamA lamB lamC T.volume Ttilde.volume ∈ T.interior ↔
      0 < a ^ 2 * snellUA a b c lamA lamB lamC T.volume Ttilde.volume ∧
      0 < b ^ 2 * snellUB a b c lamA lamB lamC T.volume Ttilde.volume ∧
      0 < c ^ 2 * snellUC a b c lamA lamB lamC T.volume Ttilde.volume := by
  intro a b c; obtain ⟨ha_pos, hb_pos, hc_pos⟩ := triangle_side_pos (triangle_affineIndependent T)
  have htriple := snellU_pos_triple_iff T Ttilde hlamA hlamB hlamC ha hb hc; dsimp only at htriple
  rw [mainConstruction_mem_interior_iff T Ttilde hlamA hlamB hlamC ha hb hc, ← htriple,
    mul_pos_iff_of_pos_left (sq_pos_of_pos ha_pos),
    mul_pos_iff_of_pos_left (sq_pos_of_pos hb_pos),
    mul_pos_iff_of_pos_left (sq_pos_of_pos hc_pos)]
private lemma orthBaryCoord_lineMap_fin2 {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X Y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 3) :
    orthBaryCoord h i (AffineMap.lineMap X Y t) =
      (1 - t) * orthBaryCoord h i X + t * orthBaryCoord h i Y := by
  have hsX : orthBaryCoord h 0 X + orthBaryCoord h 1 X + orthBaryCoord h 2 X = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord h X
  have hsY : orthBaryCoord h 0 Y + orthBaryCoord h 1 Y + orthBaryCoord h 2 Y = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord h Y
  have hs : ((1 - t) * orthBaryCoord h 0 X + t * orthBaryCoord h 0 Y) +
      ((1 - t) * orthBaryCoord h 1 X + t * orthBaryCoord h 1 Y) +
      ((1 - t) * orthBaryCoord h 2 X + t * orthBaryCoord h 2 Y) = 1 := by
    linear_combination (1 - t) * hsX + t * hsY
  have hunit : ∀ Z, orthBaryCoord h 0 Z + orthBaryCoord h 1 Z + orthBaryCoord h 2 Z = 1 →
      Z = orthBaryCoord h 0 Z • A + orthBaryCoord h 1 Z • B + orthBaryCoord h 2 Z • C :=
    fun Z hZ ↦ by
      conv_lhs => rw [← baryPoint_orthBaryCoord_eq h Z]
      rw [baryPoint_eq_linear_combination A B C (by rw [hZ]; norm_num), hZ, inv_one]
      simp only [one_mul]
  have hlm : AffineMap.lineMap X Y t = baryPoint A B C
      ((1 - t) * orthBaryCoord h 0 X + t * orthBaryCoord h 0 Y)
      ((1 - t) * orthBaryCoord h 1 X + t * orthBaryCoord h 1 Y)
      ((1 - t) * orthBaryCoord h 2 X + t * orthBaryCoord h 2 Y) := by
    rw [AffineMap.lineMap_apply]; conv_lhs => rw [hunit X hsX, hunit Y hsY]
    rw [baryPoint_eq_linear_combination A B C (by rw [hs]; norm_num), hs, inv_one]
    simp only [one_mul, vsub_eq_sub, vadd_eq_add]; module
  rw [hlm, orthBaryCoord_baryPoint h (by rw [hs]; norm_num) i]
  fin_cases i <;> simp [baryWeights_zero, baryWeights_one, baryWeights_two, hs]

private lemma strictConvexQuad_ABA₁C_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (lamA lamB lamC area areaTilde : ℝ)
    (hlamA : 0 < lamA) (harea : 0 < area) (hareaT : 0 < areaTilde) :
    let a := dist B C; let b := dist C A; let c := dist A B
    let A₁ := externalSimilarApexA A B C lamA lamB lamC area areaTilde
    (∃ Q : EuclideanSpace ℝ (Fin 2), Sbtw ℝ A Q A₁ ∧ Sbtw ℝ B Q C) ↔
      0 < snellUB a b c lamA lamB lamC area areaTilde ∧
      0 < snellUC a b c lamA lamB lamC area areaTilde := by
  intro a b c A₁; set uB := snellUB a b c lamA lamB lamC area areaTilde
  set uC := snellUC a b c lamA lamB lamC area areaTilde; set D_A := 2 * lamA ^ 2 * a ^ 2 * area
  have ha : 0 < a := (triangle_side_pos h).1; have hD_A : 0 < D_A := by positivity
  obtain ⟨hb0, hb1, hb2⟩ := orthBaryCoord_externalSimilarApexA h
    (lamB := lamB) (lamC := lamC) (areaTilde := areaTilde) hlamA.ne' harea.ne'
  change orthBaryCoord h 0 A₁ = -(areaTilde / (lamA ^ 2 * area)) at hb0
  change orthBaryCoord h 1 A₁ = uC / D_A at hb1; change orthBaryCoord h 2 A₁ = uB / D_A at hb2
  have hA := orthBaryCoord_baryPoint h (u := 1) (v := 0) (w := 0) (by norm_num)
  have hB := orthBaryCoord_baryPoint h (u := 0) (v := 1) (w := 0) (by norm_num)
  have hC := orthBaryCoord_baryPoint h (u := 0) (v := 0) (w := 1) (by norm_num)
  simp only [baryPoint_one_zero_zero, baryPoint_zero_one_zero, baryPoint_zero_zero_one] at hA hB hC
  have hBC_ne : B ≠ C := by simpa using h.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hAA₁_ne : A ≠ A₁ := fun heq ↦ by
    have := orthBaryCoord_zero_externalSimilarApexA_neg h (lamB := lamB) (lamC := lamC)
      hlamA.ne' harea hareaT
    change orthBaryCoord h 0 A₁ < 0 at this; rw [← heq, hA 0, baryWeights_zero] at this
    norm_num at this
  refine ⟨fun ⟨Q, hQ1, hQ2⟩ ↦ ?_, fun ⟨huB, huC⟩ ↦ ?_⟩
  · rcases (sbtw_iff_mem_image_Ioo_and_ne.mp hQ1).1 with ⟨s, ⟨hs0, _⟩, rfl⟩
    rcases (sbtw_iff_mem_image_Ioo_and_ne.mp hQ2).1 with ⟨t, ⟨_, _⟩, hQt⟩
    have hc1 := congrArg (orthBaryCoord h 1) hQt; have hc2 := congrArg (orthBaryCoord h 2) hQt
    simp only [orthBaryCoord_lineMap_fin2, hA 1, hA 2, hB 1, hB 2, hC 1, hC 2, hb1, hb2,
      baryWeights_one, baryWeights_two] at hc1 hc2; norm_num at hc1 hc2
    exact ⟨(div_pos_iff_of_pos_right hD_A).mp ((mul_pos_iff_of_pos_left hs0).mp (by linarith)),
      (div_pos_iff_of_pos_right hD_A).mp ((mul_pos_iff_of_pos_left hs0).mp (by linarith))⟩
  · have hsum_u : uB + uC = D_A + 2 * a ^ 2 * areaTilde := by
      have := externalSimilarApexA_weight_sum a b c lamA lamB lamC area areaTilde
      dsimp [D_A]; linarith
    set s := D_A / (D_A + 2 * a ^ 2 * areaTilde); set t := uB / (uB + uC)
    have hden1 : D_A + 2 * a ^ 2 * areaTilde ≠ 0 := by positivity
    have hQ_eq : AffineMap.lineMap A A₁ s = AffineMap.lineMap B C t := by
      rw [← baryPoint_orthBaryCoord_eq h (AffineMap.lineMap A A₁ s),
        ← baryPoint_orthBaryCoord_eq h (AffineMap.lineMap B C t)]
      congr 1 <;> simp only [orthBaryCoord_lineMap_fin2, hA 0, hA 1, hA 2, hb0, hb1, hb2,
        hB 0, hB 1, hB 2, hC 0, hC 1, hC 2, baryWeights_zero, baryWeights_one, baryWeights_two] <;>
        norm_num
      · dsimp [s, D_A]; field_simp [hden1, hlamA.ne', ha.ne', harea.ne']; ring
      · dsimp [s, t]; rw [hsum_u]; field_simp [hden1, hD_A.ne']; linear_combination hsum_u
      · dsimp [s, t]; rw [hsum_u]; field_simp [hden1, hD_A.ne']
    refine ⟨AffineMap.lineMap A A₁ s, sbtw_iff_mem_image_Ioo_and_ne.mpr
      ⟨⟨s, ⟨by positivity, (div_lt_one (by positivity)).mpr
        (by linarith [show 0 < 2 * a ^ 2 * areaTilde by positivity])⟩, rfl⟩, hAA₁_ne⟩, ?_⟩
    rw [hQ_eq]; exact sbtw_iff_mem_image_Ioo_and_ne.mpr
      ⟨⟨t, ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, rfl⟩, hBC_ne⟩

/-- **Convex-Quadrilateral Characterization**: the constructed point $F$ belongs to `T.interior`
if and only if all three exterior quadrilaterals $ABA_1C$, $BCB_1A$, and $CAC_1B$ are strictly
convex (each pair of diagonals intersects at an interior point of both diagonals). -/
theorem mainConstruction_mem_interior_iff_convex_quads
    (T Ttilde : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (ha : dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2))
    (hb : dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0))
    (hc : dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1)) :
    let A := T.points 0; let B := T.points 1; let C := T.points 2
    let A₁ := externalSimilarApexA A B C lamA lamB lamC T.volume Ttilde.volume
    let B₁ := externalSimilarApexB A B C lamA lamB lamC T.volume Ttilde.volume
    let C₁ := externalSimilarApexC A B C lamA lamB lamC T.volume Ttilde.volume
    mainConstructionPoint A B C lamA lamB lamC T.volume Ttilde.volume ∈ T.interior ↔
      (∃ P : EuclideanSpace ℝ (Fin 2), Sbtw ℝ A P A₁ ∧ Sbtw ℝ B P C) ∧
      (∃ Q : EuclideanSpace ℝ (Fin 2), Sbtw ℝ B Q B₁ ∧ Sbtw ℝ C Q A) ∧
      (∃ R : EuclideanSpace ℝ (Fin 2), Sbtw ℝ C R C₁ ∧ Sbtw ℝ A R B) := by
  intro A B C A₁ B₁ C₁; have h := triangle_affineIndependent T
  obtain ⟨_, hb_pos, hc_pos⟩ := triangle_side_pos h
  have h1 := strictConvexQuad_ABA₁C_iff h lamA lamB lamC T.volume Ttilde.volume
    hlamA T.volume_pos Ttilde.volume_pos
  have h2 := strictConvexQuad_ABA₁C_iff (affineIndependent_cyclic h)
    lamB lamC lamA T.volume Ttilde.volume hlamB T.volume_pos Ttilde.volume_pos
  have h3 := strictConvexQuad_ABA₁C_iff (affineIndependent_cyclic (affineIndependent_cyclic h))
    lamC lamA lamB T.volume Ttilde.volume hlamC T.volume_pos Ttilde.volume_pos
  dsimp only [A₁, B₁, C₁] at h1 h2 h3 ⊢
  obtain ⟨huA, huB, huC⟩ :=
    snellU_cyclic (dist B C) (dist C A) (dist A B) lamA lamB lamC T.volume Ttilde.volume
  obtain ⟨_, huB2, huC2⟩ :=
    snellU_cyclic (dist C A) (dist A B) (dist B C) lamB lamC lamA T.volume Ttilde.volume
  rw [externalSimilarApexA_cyclic_B A B C hb_pos.ne' hlamB.ne' T.volume_pos.ne', huB, huC] at h2
  rw [externalSimilarApexA_cyclic_C A B C hc_pos.ne' hlamC.ne' T.volume_pos.ne',
    huB2, huC2, huC, huA] at h3; dsimp only [A, B, C]
  have htriple := snellU_pos_triple_iff T Ttilde hlamA hlamB hlamC ha hb hc; dsimp only at htriple
  rw [mainConstruction_mem_interior_iff T Ttilde hlamA hlamB hlamC ha hb hc, ← htriple, h1, h2, h3]
  tauto

private lemma dist_fin2_eq (x₁ y₁ x₂ y₂ d : ℝ) (hd : 0 ≤ d)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] = d := by
  rw [← sq_eq_sq₀ dist_nonneg hd, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]; simpa using h

/-- Concrete witness on the acute scalene triangle $A = (5, 12)$, $B = (0, 0)$, $C = (14, 0)$
(sides $(14, 15, 13)$, area $84$) with weights $(15/14, 13/15, 14/13)$ and cyclic target triangle:
angle sums are $< \pi$, $F \in T.\mathrm{interior}$ is a Snell--Fagnano point minimizing weighted
pedal perimeter, and $F^*$ has tripolar coordinates $(15/14 : 13/15 : 14/13)$. -/
theorem mainConstruction_scalene_witness :
    ∃ (T Ttilde : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lamA lamB lamC : ℝ),
      0 < lamA ∧ 0 < lamB ∧ 0 < lamC ∧ lamA ≠ lamB ∧ lamB ≠ lamC ∧ lamC ≠ lamA ∧
      dist (T.points 1) (T.points 2) ≠ dist (T.points 2) (T.points 0) ∧
      dist (T.points 2) (T.points 0) ≠ dist (T.points 0) (T.points 1) ∧
      dist (T.points 0) (T.points 1) ≠ dist (T.points 1) (T.points 2) ∧
      dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2) ∧
      dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0) ∧
      dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1) ∧
      ∠ (T.points 1) (T.points 0) (T.points 2) +
        ∠ (Ttilde.points 1) (Ttilde.points 0) (Ttilde.points 2) < Real.pi ∧
      ∠ (T.points 2) (T.points 1) (T.points 0) +
        ∠ (Ttilde.points 2) (Ttilde.points 1) (Ttilde.points 0) < Real.pi ∧
      ∠ (T.points 0) (T.points 2) (T.points 1) +
        ∠ (Ttilde.points 0) (Ttilde.points 2) (Ttilde.points 1) < Real.pi ∧
      let F := mainConstructionPoint (T.points 0) (T.points 1) (T.points 2)
        lamA lamB lamC T.volume Ttilde.volume
      F ∈ T.interior ∧ IsSnellFagnanoPoint (T.points 0) (T.points 1) (T.points 2) F
        (lamB / lamC) (lamC / lamA) (lamA / lamB) ∧
      HasTripolarCoords (T.points 0) (T.points 1) (T.points 2)
        (isogonalConjugate (triangle_affineIndependent T) F) lamA lamB lamC ∧
      ∀ X ∈ line[ℝ, T.points 1, T.points 2], ∀ Y ∈ line[ℝ, T.points 2, T.points 0],
        ∀ Z ∈ line[ℝ, T.points 0, T.points 1], weightedTrianglePerimeter lamA lamB lamC
          (lineFoot (T.points 1) (T.points 2) F) (lineFoot (T.points 2) (T.points 0) F)
          (lineFoot (T.points 0) (T.points 1) F) ≤
          weightedTrianglePerimeter lamA lamB lamC X Y Z := by
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![!₂[5, 12], !₂[0, 0], !₂[14, 0]], by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]; norm_num⟩
  have hd : dist (T.points 1) (T.points 2) = 14 ∧ dist (T.points 2) (T.points 0) = 15 ∧
      dist (T.points 0) (T.points 1) = 13 :=
    ⟨dist_fin2_eq _ _ _ _ 14 (by norm_num) (by norm_num),
      dist_fin2_eq _ _ _ _ 15 (by norm_num) (by norm_num),
      dist_fin2_eq _ _ _ _ 13 (by norm_num) (by norm_num)⟩
  have hvol : T.volume = 84 := by
    have hh := heronPoly16_eq_sixteen_mul_volume_sq T
    rw [hd.1, hd.2.1, hd.2.2, heronPoly16_apply] at hh; have := T.volume_pos; nlinarith
  have hs_t : dist ((triangleCyclic T).points 1) ((triangleCyclic T).points 2) =
      15 / 14 * dist (T.points 1) (T.points 2) ∧
      dist ((triangleCyclic T).points 2) ((triangleCyclic T).points 0) =
      13 / 15 * dist (T.points 2) (T.points 0) ∧
      dist ((triangleCyclic T).points 0) ((triangleCyclic T).points 1) =
      14 / 13 * dist (T.points 0) (T.points 1) :=
    ⟨by change dist (T.points 2) (T.points 0) = _; rw [hd.2.1, hd.1]; norm_num,
      by change dist (T.points 0) (T.points 1) = _; rw [hd.2.2, hd.2.1]; norm_num,
      by change dist (T.points 1) (T.points 2) = _; rw [hd.1, hd.2.2]; norm_num⟩
  obtain ⟨hα, hβ, hγ⟩ := (snellU_pos_triple_iff T (triangleCyclic T)
    (by norm_num) (by norm_num) (by norm_num) hs_t.1 hs_t.2.1 hs_t.2.2).mp (by
      simp only [snellUA_apply, snellUB_apply, snellUC_apply, conwaySA_apply, conwaySB_apply,
        conwaySC_apply, triangleCyclic_volume, hd.1, hd.2.1, hd.2.2, hvol]; norm_num)
  have hF_int := mainConstruction_mem_interior_of_angle_sum_lt_pi T (triangleCyclic T)
    (by norm_num) (by norm_num) (by norm_num) hs_t.1 hs_t.2.1 hs_t.2.2 hα hβ hγ
  obtain ⟨hF_side, hF_circ⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hF_int
  have hareaT := scaled_triangle_heronPoly16 T (triangleCyclic T) hs_t.1 hs_t.2.1 hs_t.2.2
  exact ⟨T, triangleCyclic T, 15 / 14, 13 / 15, 14 / 13, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by rw [hd.1, hd.2.1]; norm_num,
    by rw [hd.2.1, hd.2.2]; norm_num, by rw [hd.2.2, hd.1]; norm_num, hs_t.1, hs_t.2.1,
    hs_t.2.2, hα, hβ, hγ, hF_int,
    mainConstruction_isSnellFagnanoPoint T (by norm_num) (by norm_num) (by norm_num)
      (triangleCyclic T).volume_pos hareaT hF_side,
    (isogonalConjugate_mainConstruction_hasTripolarCoords T (by norm_num) (by norm_num)
      (by norm_num) (triangleCyclic T).volume_pos hareaT hF_side hF_circ).1,
    mainConstruction_pedal_minimizes_of_mem_interior T (by norm_num) (by norm_num) (by norm_num)
      (triangleCyclic T).volume_pos hareaT hF_int⟩

end Papers.arxiv_2512_02236
