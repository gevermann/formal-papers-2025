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

public import Papers.arxiv_2503_20938.TangentOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parabolic Rescaling of `ConicCurv`, Reflection-Reversal Symmetry, and Smoothness

Formalization of the parabolically rescaled `ConicCurv` functional `rescaledConicCurv`, its exact
scale invariance, reflection-reversal symmetry, limiting parabola geometry, and `C^∞` smoothness on
its open nondegenerate domain for Section 4 (`sec:apporder`) of R. Díaz Fuentes, J. Estrada
Sarlabous, and V. Hernández Mederos, *ConicCurv: A curvature estimation algorithm for planar
polygons* (`arXiv:2503.20938v1`), under standard Lean axioms.

## Main declarations

* **Parabolic scaling of areas, meets, and `ConicCurv`**: `signedAreaCW_parabolicScale`,
  `projLineMeet_parabolicScale`, `rescaledNormSq`, `rescaledConicCurvPoint`, `rescaledConicCurv`,
  and `conicCurv_parabolicScale_eq_rescaledConicCurv`.
* **Reflection-reversal symmetry**: `reflectX`, `reverseReflect`, `abfhTangentLine_rev`, and
  `rescaledConicCurv_reverseReflect`.
* **Parabola locus and smooth domain**: `parabolaSample`, `rescaledConicCurvDomain`,
  `isOpen_rescaledConicCurvDomain`, `contDiffAt_rescaledConicCurv`,
  `contDiffOn_rescaledConicCurv`, `parabolaSample_mem_rescaledConicCurvDomain`, and
  `rescaledConicCurv_parabolaSample`.

## Source correspondence

* Section 4 (`sec:apporder`, lines 553–655): parabolic rescaling reduction of the 7-point
  `ConicCurv` estimator (`konda`) around the osculating parabola in Frenet coordinates.

## Formalization Notes

None in this module (used by `ApproximationOrder` and `ApproximationCounterexamples`).
-/

public section

namespace Papers.arxiv_2503_20938

open Matrix Filter Topology
open scoped Matrix Real ContDiff InnerProductSpace EuclideanSpace

/-! ### Section 1: Parabolic Rescaling of `ConicCurv` -/

section RescaledFunctional

/-- Parabolic scaling multiplies `signedAreaCW` by `h ^ 3`. -/
theorem signedAreaCW_parabolicScale (h : ℝ) (A B C : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW (parabolicScale h A) (parabolicScale h B) (parabolicScale h C) =
      h ^ 3 * signedAreaCW A B C := by
  simp only [signedAreaCW_def, parabolicScale_apply_zero, parabolicScale_apply_one]; ring

/-- Parabolic scaling of homogeneous lines `(h * r 0, r 1, h ^ 2 * r 2)` scales the third
cross-product coordinate by `h` and maps `projLineMeet` by `parabolicScale h` when `h ≠ 0`. -/
theorem projLineMeet_parabolicScale {h : ℝ} (hh : h ≠ 0) (r₁ r₂ : Fin 3 → ℝ) :
    ((![h * r₁ 0, r₁ 1, h ^ 2 * r₁ 2] : Fin 3 → ℝ) ⨯₃ ![h * r₂ 0, r₂ 1, h ^ 2 * r₂ 2]) 2 =
        h * (r₁ ⨯₃ r₂) 2 ∧
      projLineMeet ![h * r₁ 0, r₁ 1, h ^ 2 * r₁ 2] ![h * r₂ 0, r₂ 1, h ^ 2 * r₂ 2] =
        parabolicScale h (projLineMeet r₁ r₂) := by
  have hc0 : ((![h * r₁ 0, r₁ 1, h ^ 2 * r₁ 2] : Fin 3 → ℝ) ⨯₃
      ![h * r₂ 0, r₂ 1, h ^ 2 * r₂ 2]) 0 = h ^ 2 * (r₁ ⨯₃ r₂) 0 := by simp [cross_apply]; ring
  have hc1 : ((![h * r₁ 0, r₁ 1, h ^ 2 * r₁ 2] : Fin 3 → ℝ) ⨯₃
      ![h * r₂ 0, r₂ 1, h ^ 2 * r₂ 2]) 1 = h ^ 3 * (r₁ ⨯₃ r₂) 1 := by simp [cross_apply]; ring
  have hc2 : ((![h * r₁ 0, r₁ 1, h ^ 2 * r₁ 2] : Fin 3 → ℝ) ⨯₃
      ![h * r₂ 0, r₂ 1, h ^ 2 * r₂ 2]) 2 = h * (r₁ ⨯₃ r₂) 2 := by simp [cross_apply]; ring
  refine ⟨hc2, ?_⟩
  ext i; fin_cases i
  · simp only [projLineMeet_def, dehomog_def, parabolicScale_apply_zero, WithLp.ofLp_toLp,
      Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hc0, hc2]
    rw [show h ^ 2 * (r₁ ⨯₃ r₂) 0 = (h * (r₁ ⨯₃ r₂) 0) * h by ring,
      show h * (r₁ ⨯₃ r₂) 2 = (r₁ ⨯₃ r₂) 2 * h by ring, mul_div_mul_right _ _ hh]; ring
  · simp only [projLineMeet_def, dehomog_def, parabolicScale_apply_one, WithLp.ofLp_toLp,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hc1, hc2]
    rw [show h ^ 3 * (r₁ ⨯₃ r₂) 1 = (h ^ 2 * (r₁ ⨯₃ r₂) 1) * h by ring,
      show h * (r₁ ⨯₃ r₂) 2 = (r₁ ⨯₃ r₂) 2 * h by ring, mul_div_mul_right _ _ hh]; ring

/-- Anisotropic squared norm `v 0 ^ 2 + η * v 1 ^ 2` arising after factoring `h` out of
`‖parabolicScale h v‖` with `η = h ^ 2`. -/
noncomputable def rescaledNormSq (η : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v 0 ^ 2 + η * v 1 ^ 2
/-- Definitional unfolding of `rescaledNormSq`. -/
theorem rescaledNormSq_def (η : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rescaledNormSq η v = v 0 ^ 2 + η * v 1 ^ 2 := by rfl

/-- For `0 ≤ h`, `‖parabolicScale h v‖ = h * √(rescaledNormSq (h ^ 2) v)`. -/
theorem norm_parabolicScale_eq {h : ℝ} (hh : 0 ≤ h) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖parabolicScale h v‖ = h * Real.sqrt (rescaledNormSq (h ^ 2) v) := by
  have hsq : ‖parabolicScale h v‖ ^ 2 = h ^ 2 * rescaledNormSq (h ^ 2) v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, parabolicScale_apply_zero,
      parabolicScale_apply_one, rescaledNormSq_def]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]

/-- Parabolically rescaled single-conic curvature formula at `P_i` with scale parameter `η`. -/
noncomputable def rescaledConicCurvPoint (η : ℝ)
    (P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * signedAreaCW P_i P_k Q * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i /
    (signedAreaCW P_j P_i P_k ^ 2 * Real.sqrt (rescaledNormSq η (Q - P_i)) ^ 3)
/-- Definitional unfolding of `rescaledConicCurvPoint`. -/
theorem rescaledConicCurvPoint_def (η : ℝ) (P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) :
    rescaledConicCurvPoint η P_i P_j P_k Q =
      4 * signedAreaCW P_i P_k Q * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i /
        (signedAreaCW P_j P_i P_k ^ 2 * Real.sqrt (rescaledNormSq η (Q - P_i)) ^ 3) := by rfl

/-- Exact parabolic scale invariance of `conicCurvPointFormula` for `0 < h`. -/
theorem conicCurvPointFormula_parabolicScale {h : ℝ} (hh : 0 < h)
    (P_i P_j P_k Q : EuclideanSpace ℝ (Fin 2)) :
    conicCurvPointFormula (parabolicScale h P_i) (parabolicScale h P_j)
        (parabolicScale h P_k) (parabolicScale h Q) =
      rescaledConicCurvPoint (h ^ 2) P_i P_j P_k Q := by
  have hsub : parabolicScale h Q - parabolicScale h P_i = parabolicScale h (Q - P_i) := by
    ext j; fin_cases j <;> simp [parabolicScale_def] <;> ring
  rw [conicCurvPointFormula_def, rescaledConicCurvPoint_def, hsub,
    norm_parabolicScale_eq hh.le (Q - P_i)]
  simp only [signedAreaCW_parabolicScale]
  set N := 4 * signedAreaCW P_i P_k Q * signedAreaCW P_j P_k Q * signedAreaCW P_j Q P_i
  set D := signedAreaCW P_j P_i P_k ^ 2 * Real.sqrt (rescaledNormSq (h ^ 2) (Q - P_i)) ^ 3
  rw [show 4 * (h ^ 3 * signedAreaCW P_i P_k Q) * (h ^ 3 * signedAreaCW P_j P_k Q) *
        (h ^ 3 * signedAreaCW P_j Q P_i) = N * h ^ 9 by dsimp only [N]; ring,
    show (h ^ 3 * signedAreaCW P_j P_i P_k) ^ 2 *
        (h * Real.sqrt (rescaledNormSq (h ^ 2) (Q - P_i))) ^ 3 = D * h ^ 9 by dsimp only [D]; ring,
    mul_div_mul_right N D (pow_ne_zero 9 hh.ne')]

/-- Parabolically rescaled 7-point `ConicCurv` functional `𝒦(η, Z)`. -/
noncomputable def rescaledConicCurv (η : ℝ) (Z : Fin 7 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let r₂ := abfhTangentLine (Z 0) (Z 1) (Z 2) (Z 3) (Z 4)
  let r₃ := abfhTangentLine (Z 1) (Z 2) (Z 3) (Z 4) (Z 5)
  let r₄ := abfhTangentLine (Z 2) (Z 3) (Z 4) (Z 5) (Z 6)
  (rescaledConicCurvPoint η (Z 3) (Z 2) (Z 4) (projLineMeet r₂ r₃) +
    rescaledConicCurvPoint η (Z 3) (Z 2) (Z 4) (projLineMeet r₃ r₄)) / 2
/-- Definitional unfolding of `rescaledConicCurv`. -/
theorem rescaledConicCurv_def (η : ℝ) (Z : Fin 7 → EuclideanSpace ℝ (Fin 2)) :
    rescaledConicCurv η Z =
      let r₂ := abfhTangentLine (Z 0) (Z 1) (Z 2) (Z 3) (Z 4)
      let r₃ := abfhTangentLine (Z 1) (Z 2) (Z 3) (Z 4) (Z 5)
      let r₄ := abfhTangentLine (Z 2) (Z 3) (Z 4) (Z 5) (Z 6)
      (rescaledConicCurvPoint η (Z 3) (Z 2) (Z 4) (projLineMeet r₂ r₃) +
        rescaledConicCurvPoint η (Z 3) (Z 2) (Z 4) (projLineMeet r₃ r₄)) / 2 := by rfl

/-- **Exact parabolic scaling identity for `ConicCurv`**: for any `h > 0` and any 7 points `Z`,
`conicCurv` evaluated on `parabolicScale h ∘ Z` equals `rescaledConicCurv (h ^ 2) Z`. -/
theorem conicCurv_parabolicScale_eq_rescaledConicCurv {h : ℝ} (hh : 0 < h)
    (Z : Fin 7 → EuclideanSpace ℝ (Fin 2)) :
    conicCurv (parabolicScale h (Z 0)) (parabolicScale h (Z 1)) (parabolicScale h (Z 2))
        (parabolicScale h (Z 3)) (parabolicScale h (Z 4)) (parabolicScale h (Z 5))
        (parabolicScale h (Z 6)) =
      rescaledConicCurv (h ^ 2) Z := by
  have hh10 : h ^ 10 ≠ 0 := pow_ne_zero 10 hh.ne'
  rw [conicCurv_def, conicCurvGivenTangents_def, conicCurvLeftGivenTangents_def,
    conicCurvRightGivenTangents_def, rescaledConicCurv_def]
  dsimp only
  rw [← conicCurvPointFormula_def, ← conicCurvPointFormula_def,
    abfhTangentLine_parabolicScale h (Z 0) (Z 1) (Z 2) (Z 3) (Z 4),
    abfhTangentLine_parabolicScale h (Z 1) (Z 2) (Z 3) (Z 4) (Z 5),
    abfhTangentLine_parabolicScale h (Z 2) (Z 3) (Z 4) (Z 5) (Z 6),
    projLineMeet_smul_left hh10, projLineMeet_smul_right hh10,
    projLineMeet_smul_left hh10, projLineMeet_smul_right hh10,
    (projLineMeet_parabolicScale hh.ne' _ _).2, (projLineMeet_parabolicScale hh.ne' _ _).2,
    conicCurvPointFormula_parabolicScale hh, conicCurvPointFormula_parabolicScale hh]

end RescaledFunctional

/-! ### Section 2: Reflection-Reversal Symmetry -/

section ReflectionReversal

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflectX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-p 0, p 1]
/-- Definitional unfolding of `reflectX`. -/
theorem reflectX_def (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX p = WithLp.toLp 2 ![-p 0, p 1] := by rfl
/-- First coordinate of `reflectX`. -/
@[simp] theorem reflectX_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX p 0 = -p 0 := by rfl
/-- Second coordinate of `reflectX`. -/
@[simp] theorem reflectX_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX p 1 = p 1 := by rfl
/-- `reflectX` is an involution. -/
@[simp] theorem reflectX_reflectX (p : EuclideanSpace ℝ (Fin 2)) : reflectX (reflectX p) = p := by
  ext i; fin_cases i <;> simp

/-- Combined index reversal and horizontal reflection `k ↦ reflectX (Z (Fin.rev k))` on 7-tuples. -/
noncomputable def reverseReflect (Z : Fin 7 → EuclideanSpace ℝ (Fin 2)) :
    Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ reflectX (Z (Fin.rev k))
/-- Definitional unfolding of `reverseReflect`. -/
theorem reverseReflect_def (Z : Fin 7 → EuclideanSpace ℝ (Fin 2)) (k : Fin 7) :
    reverseReflect Z k = reflectX (Z (Fin.rev k)) := by rfl
/-- `reverseReflect` is an involution. -/
@[simp] theorem reverseReflect_reverseReflect (Z : Fin 7 → EuclideanSpace ℝ (Fin 2)) :
    reverseReflect (reverseReflect Z) = Z := by
  ext k i; simp [reverseReflect_def]

/-- Continuous linear involution `(η, Z) ↦ (η, reverseReflect Z)` on `ℝ × (Fin 7 → ℝ²)`. -/
noncomputable def reverseReflectCLM :
    (ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2))) →L[ℝ] (ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (p.1, reverseReflect p.2)
      map_add' := fun p q ↦ by
        ext i j; · rfl
        · fin_cases j <;> simp [reverseReflect_def]; ring
      map_smul' := fun c p ↦ by
        ext i j; · rfl
        · fin_cases j <;> simp [reverseReflect_def] }
/-- Evaluation of `reverseReflectCLM`. -/
@[simp] theorem reverseReflectCLM_apply (η : ℝ) (Z : Fin 7 → EuclideanSpace ℝ (Fin 2)) :
    reverseReflectCLM (η, Z) = (η, reverseReflect Z) := by rfl

/-- Reversing the 5 input points of `abfhTangentLine` leaves the homogeneous tangent line
identically unchanged. -/
theorem abfhTangentLine_rev (P₀ P₁ P₂ P₃ P₄ : EuclideanSpace ℝ (Fin 2)) :
    abfhTangentLine P₄ P₃ P₂ P₁ P₀ = abfhTangentLine P₀ P₁ P₂ P₃ P₄ := by
  rw [abfhTangentLine_eq_homog, abfhTangentLine_eq_homog, abfhHomogTangentLine_def,
    abfhHomogTangentLine_def]
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

private lemma abfhTangentLine_reflectX (P₀ P₁ P₂ P₃ P₄ : EuclideanSpace ℝ (Fin 2)) :
    let r := abfhTangentLine P₀ P₁ P₂ P₃ P₄
    abfhTangentLine (reflectX P₀) (reflectX P₁) (reflectX P₂) (reflectX P₃) (reflectX P₄) =
      ![-r 0, r 1, r 2] := by
  intro r; let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]
  have hmap : ∀ Z : EuclideanSpace ℝ (Fin 2), WithLp.toLp 2 (A.mulVec Z.ofLp) + 0 = reflectX Z :=
    fun Z ↦ by ext i; fin_cases i <;> simp [A, reflectX_def, dotProduct, Fin.sum_univ_two]
  have hcov := abfhTangentLine_affine_covariant A 0 P₀ P₁ P₂ P₃ P₄
  simp only [hmap] at hcov; rw [hcov]
  have hAdet : A.det = -1 := by
    rw [Matrix.det_fin_two]; simp [A]
  rw [hAdet]; ext i; fin_cases i <;> simp [affineHomogMatrix_def, A, Matrix.adjugate_fin_three,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, r] <;> ring

private lemma projLineMeet_reflectX (r₁ r₂ : Fin 3 → ℝ) :
    projLineMeet ![-r₁ 0, r₁ 1, r₁ 2] ![-r₂ 0, r₂ 1, r₂ 2] = reflectX (projLineMeet r₁ r₂) := by
  have hc0 : ((![-r₁ 0, r₁ 1, r₁ 2] : Fin 3 → ℝ) ⨯₃ ![-r₂ 0, r₂ 1, r₂ 2]) 0 = (r₁ ⨯₃ r₂) 0 := by
    simp [cross_apply]
  have hc1 : ((![-r₁ 0, r₁ 1, r₁ 2] : Fin 3 → ℝ) ⨯₃ ![-r₂ 0, r₂ 1, r₂ 2]) 1 = -(r₁ ⨯₃ r₂) 1 := by
    simp [cross_apply]; ring
  have hc2 : ((![-r₁ 0, r₁ 1, r₁ 2] : Fin 3 → ℝ) ⨯₃ ![-r₂ 0, r₂ 1, r₂ 2]) 2 = -(r₁ ⨯₃ r₂) 2 := by
    simp [cross_apply]; ring
  ext i; fin_cases i
  · simp only [projLineMeet_def, dehomog_def, reflectX_apply_zero, WithLp.ofLp_toLp, Fin.zero_eta,
      Fin.isValue, Matrix.cons_val_zero, hc0, hc2, div_neg]
  · simp only [projLineMeet_def, dehomog_def, reflectX_apply_one, WithLp.ofLp_toLp, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hc1, hc2, neg_div_neg_eq]

private lemma signedAreaCW_reflectX (A B C : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW (reflectX A) (reflectX B) (reflectX C) = -signedAreaCW A B C := by
  simp only [signedAreaCW_def, reflectX_apply_zero, reflectX_apply_one]; ring

private lemma rescaledConicCurvPoint_reflectX_swap (η : ℝ)
    (P_0 P_m1 P_p1 Q : EuclideanSpace ℝ (Fin 2)) :
    rescaledConicCurvPoint η (reflectX P_0) (reflectX P_p1) (reflectX P_m1) (reflectX Q) =
      rescaledConicCurvPoint η P_0 P_m1 P_p1 Q := by
  have hnorm : rescaledNormSq η (reflectX Q - reflectX P_0) = rescaledNormSq η (Q - P_0) := by
    simp only [rescaledNormSq_def, PiLp.sub_apply, reflectX_apply_zero, reflectX_apply_one]; ring
  have hA1 : signedAreaCW P_0 P_m1 Q = signedAreaCW P_m1 Q P_0 := by
    simp only [signedAreaCW_def]; ring
  have hA2 : signedAreaCW P_p1 P_m1 Q = -signedAreaCW P_m1 P_p1 Q := by
    simp only [signedAreaCW_def]; ring
  have hA3 : signedAreaCW P_p1 Q P_0 = signedAreaCW P_0 P_p1 Q := by
    simp only [signedAreaCW_def]; ring
  have hA4 : signedAreaCW P_p1 P_0 P_m1 = -signedAreaCW P_m1 P_0 P_p1 := by
    simp only [signedAreaCW_def]; ring
  rw [rescaledConicCurvPoint_def, rescaledConicCurvPoint_def, hnorm]
  simp only [signedAreaCW_reflectX, hA1, hA2, hA3, hA4]; ring

/-- **Exact reflection-reversal invariance of `rescaledConicCurv`**: simultaneously reversing the
7-point order and reflecting the first coordinate leaves `rescaledConicCurv` invariant. -/
theorem rescaledConicCurv_reverseReflect (η : ℝ) (Z : Fin 7 → EuclideanSpace ℝ (Fin 2)) :
    rescaledConicCurv η (reverseReflect Z) = rescaledConicCurv η Z := by
  have hZ0 : reverseReflect Z 0 = reflectX (Z 6) := rfl
  have hZ1 : reverseReflect Z 1 = reflectX (Z 5) := rfl
  have hZ2 : reverseReflect Z 2 = reflectX (Z 4) := rfl
  have hZ3 : reverseReflect Z 3 = reflectX (Z 3) := rfl
  have hZ4 : reverseReflect Z 4 = reflectX (Z 2) := rfl
  have hZ5 : reverseReflect Z 5 = reflectX (Z 1) := rfl
  have hZ6 : reverseReflect Z 6 = reflectX (Z 0) := rfl
  rw [rescaledConicCurv_def, rescaledConicCurv_def, hZ0, hZ1, hZ2, hZ3, hZ4, hZ5, hZ6]
  dsimp only
  rw [abfhTangentLine_reflectX, abfhTangentLine_reflectX, abfhTangentLine_reflectX,
    abfhTangentLine_rev (Z 2) (Z 3) (Z 4) (Z 5) (Z 6),
    abfhTangentLine_rev (Z 1) (Z 2) (Z 3) (Z 4) (Z 5),
    abfhTangentLine_rev (Z 0) (Z 1) (Z 2) (Z 3) (Z 4),
    projLineMeet_reflectX, projLineMeet_reflectX,
    projLineMeet_comm (abfhTangentLine (Z 2) (Z 3) (Z 4) (Z 5) (Z 6))
      (abfhTangentLine (Z 1) (Z 2) (Z 3) (Z 4) (Z 5)),
    projLineMeet_comm (abfhTangentLine (Z 1) (Z 2) (Z 3) (Z 4) (Z 5))
      (abfhTangentLine (Z 0) (Z 1) (Z 2) (Z 3) (Z 4)),
    rescaledConicCurvPoint_reflectX_swap, rescaledConicCurvPoint_reflectX_swap, add_comm]

end ReflectionReversal

/-! ### Section 3: Open Admissible Domain, Smoothness, and Parabola Locus -/

section SmoothnessAndParabola

/-- Open domain of `(η, Z) ∈ ℝ × (Fin 7 → ℝ²)` where both consecutive ABFH meets are finite, the
middle triangle `(Z 2, Z 3, Z 4)` is noncollinear, and both rescaled squared distances are strictly
positive. -/
def rescaledConicCurvDomain : Set (ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2))) :=
  {p | let r₂ := abfhTangentLine (p.2 0) (p.2 1) (p.2 2) (p.2 3) (p.2 4)
       let r₃ := abfhTangentLine (p.2 1) (p.2 2) (p.2 3) (p.2 4) (p.2 5)
       let r₄ := abfhTangentLine (p.2 2) (p.2 3) (p.2 4) (p.2 5) (p.2 6)
       (r₂ ⨯₃ r₃) 2 ≠ 0 ∧ (r₃ ⨯₃ r₄) 2 ≠ 0 ∧
         signedAreaCW (p.2 2) (p.2 3) (p.2 4) ≠ 0 ∧
         0 < rescaledNormSq p.1 (projLineMeet r₂ r₃ - p.2 3) ∧
         0 < rescaledNormSq p.1 (projLineMeet r₃ r₄ - p.2 3)}

private lemma contDiff_coord2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 2)} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (j : Fin 2) :
    ContDiff ℝ n (fun x ↦ f x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hf

private lemma contDiff_cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → Fin 3 → ℝ} {n : WithTop ℕ∞}
    (hu : ∀ i, ContDiff ℝ n (fun x ↦ u x i)) (hv : ∀ i, ContDiff ℝ n (fun x ↦ v x i)) :
    ∀ i, ContDiff ℝ n (fun x ↦ (u x ⨯₃ v x) i) := fun i ↦ by
  fin_cases i <;> simp only [cross_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
  · exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
  · exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))

private lemma contDiff_abfhTangentLine_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₀ P₁ P₂ P₃ P₄ : E → EuclideanSpace ℝ (Fin 2)} {n : WithTop ℕ∞}
    (h0 : ContDiff ℝ n P₀) (h1 : ContDiff ℝ n P₁) (h2 : ContDiff ℝ n P₂)
    (h3 : ContDiff ℝ n P₃) (h4 : ContDiff ℝ n P₄) :
    ∀ i, ContDiff ℝ n (fun x ↦ abfhTangentLine (P₀ x) (P₁ x) (P₂ x) (P₃ x) (P₄ x) i) := by
  have hp : ∀ {P : E → EuclideanSpace ℝ (Fin 2)}, ContDiff ℝ n P →
      ∀ i, ContDiff ℝ n (fun x ↦ EuclideanGeometry.affineToProj (P x) i) := fun hP i ↦ by
    fin_cases i
    · simpa [EuclideanGeometry.affineToProj_def] using contDiff_coord2 hP 0
    · simpa [EuclideanGeometry.affineToProj_def] using contDiff_coord2 hP 1
    · simpa [EuclideanGeometry.affineToProj_def] using contDiff_const
  have l01 := contDiff_cross3 (hp h0) (hp h1); have l23 := contDiff_cross3 (hp h2) (hp h3)
  have l12 := contDiff_cross3 (hp h1) (hp h2); have l34 := contDiff_cross3 (hp h3) (hp h4)
  have l04 := contDiff_cross3 (hp h0) (hp h4)
  have qa := contDiff_cross3 l01 l23; have qb := contDiff_cross3 l12 l34
  have qab := contDiff_cross3 qa qb; have qc := contDiff_cross3 l04 qab
  have qr := contDiff_cross3 qc (hp h2)
  intro i; simpa only [abfhTangentLine_eq_homog, abfhHomogTangentLine_def] using qr i

private lemma contDiffAt_projLineMeet_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ r₂ : E → Fin 3 → ℝ} {n : WithTop ℕ∞} {x₀ : E}
    (hr₁ : ∀ i, ContDiff ℝ n (fun x ↦ r₁ x i)) (hr₂ : ∀ i, ContDiff ℝ n (fun x ↦ r₂ x i))
    (hne : (r₁ x₀ ⨯₃ r₂ x₀) 2 ≠ 0) (j : Fin 2) :
    ContDiffAt ℝ n (fun x ↦ projLineMeet (r₁ x) (r₂ x) j) x₀ := by
  have hc := contDiff_cross3 hr₁ hr₂
  fin_cases j <;>
    simp only [projLineMeet_def, dehomog_def, WithLp.ofLp_toLp, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (hc 0).contDiffAt.div (hc 2).contDiffAt hne
  · exact (hc 1).contDiffAt.div (hc 2).contDiffAt hne

private lemma contDiffAt_signedAreaCW_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C : E → EuclideanSpace ℝ (Fin 2)} {n : WithTop ℕ∞} {x₀ : E}
    (hA : ∀ j, ContDiffAt ℝ n (fun x ↦ A x j) x₀) (hB : ∀ j, ContDiffAt ℝ n (fun x ↦ B x j) x₀)
    (hC : ∀ j, ContDiffAt ℝ n (fun x ↦ C x j) x₀) :
    ContDiffAt ℝ n (fun x ↦ signedAreaCW (A x) (B x) (C x)) x₀ := by
  simp only [signedAreaCW_def]
  exact ((((hA 1).sub (hB 1)).mul ((hA 0).sub (hC 0))).sub
    (((hA 0).sub (hB 0)).mul ((hA 1).sub (hC 1)))).div_const 2

/-- `rescaledConicCurv` is `C^n` smooth at every point of `rescaledConicCurvDomain`. -/
theorem contDiffAt_rescaledConicCurv {n : WithTop ℕ∞}
    {p : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2))} (hp : p ∈ rescaledConicCurvDomain) :
    ContDiffAt ℝ n (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦
      rescaledConicCurv q.1 q.2) p := by
  obtain ⟨hm23, hm34, hArea, hN2, hN3⟩ := hp
  have hZk : ∀ k : Fin 7, ContDiff ℝ n
      (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦ q.2 k) :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 7 ↦ EuclideanSpace ℝ (Fin 2)) k).contDiff.comp contDiff_snd
  have hr2 := contDiff_abfhTangentLine_coord (hZk 0) (hZk 1) (hZk 2) (hZk 3) (hZk 4)
  have hr3 := contDiff_abfhTangentLine_coord (hZk 1) (hZk 2) (hZk 3) (hZk 4) (hZk 5)
  have hr4 := contDiff_abfhTangentLine_coord (hZk 2) (hZk 3) (hZk 4) (hZk 5) (hZk 6)
  have hQ2 := contDiffAt_projLineMeet_coord hr2 hr3 hm23
  have hQ3 := contDiffAt_projLineMeet_coord hr3 hr4 hm34
  have hZcd : ∀ k j, ContDiffAt ℝ n (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦ q.2 k j) p :=
    fun k j ↦ (contDiff_coord2 (hZk k) j).contDiffAt
  have hbranch : ∀ {Q : (ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)},
      (∀ j, ContDiffAt ℝ n (fun q ↦ Q q j) p) → 0 < rescaledNormSq p.1 (Q p - p.2 3) →
      ContDiffAt ℝ n (fun q ↦ rescaledConicCurvPoint q.1 (q.2 3) (q.2 2) (q.2 4) (Q q)) p :=
    fun {Q} hQ hNpos ↦ by
      have hnsq : ContDiffAt ℝ n (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦
          rescaledNormSq q.1 (Q q - q.2 3)) p := by
        simp only [rescaledNormSq_def, PiLp.sub_apply]
        exact (((hQ 0).sub (hZcd 3 0)).pow 2).add
          (contDiff_fst.contDiffAt.mul (((hQ 1).sub (hZcd 3 1)).pow 2))
      have hsq3 := ((Real.contDiffAt_sqrt hNpos.ne').comp p hnsq).pow 3
      have hden_cd := ((contDiffAt_signedAreaCW_coords (hZcd 2) (hZcd 3) (hZcd 4)).pow 2).mul hsq3
      have hden_ne : signedAreaCW (p.2 2) (p.2 3) (p.2 4) ^ 2 *
          Real.sqrt (rescaledNormSq p.1 (Q p - p.2 3)) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hArea) (pow_ne_zero 3 (Real.sqrt_pos.mpr hNpos).ne')
      have hnum_cd := (((contDiffAt_const (c := (4 : ℝ))).mul
        (contDiffAt_signedAreaCW_coords (hZcd 3) (hZcd 4) hQ)).mul
        (contDiffAt_signedAreaCW_coords (hZcd 2) (hZcd 4) hQ)).mul
        (contDiffAt_signedAreaCW_coords (hZcd 2) hQ (hZcd 3))
      simp only [rescaledConicCurvPoint_def]
      exact hnum_cd.div hden_cd hden_ne
  simp only [rescaledConicCurv_def]
  exact ((hbranch hQ2 hN2).add (hbranch hQ3 hN3)).div_const 2

/-- `rescaledConicCurv` is `C^n` smooth on `rescaledConicCurvDomain`. -/
theorem contDiffOn_rescaledConicCurv (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦
      rescaledConicCurv q.1 q.2) rescaledConicCurvDomain :=
  fun _ hp ↦ (contDiffAt_rescaledConicCurv hp).contDiffWithinAt

/-- `rescaledConicCurvDomain` is an open subset of `ℝ × (Fin 7 → ℝ²)`. -/
theorem isOpen_rescaledConicCurvDomain : IsOpen rescaledConicCurvDomain := by
  rw [Metric.isOpen_iff]; intro p ⟨hm23, hm34, hArea, hN2, hN3⟩
  have hZk : ∀ k : Fin 7, ContDiff ℝ (0 : WithTop ℕ∞)
      (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦ q.2 k) :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 7 ↦ EuclideanSpace ℝ (Fin 2)) k).contDiff.comp contDiff_snd
  have hr2 := contDiff_abfhTangentLine_coord (hZk 0) (hZk 1) (hZk 2) (hZk 3) (hZk 4)
  have hr3 := contDiff_abfhTangentLine_coord (hZk 1) (hZk 2) (hZk 3) (hZk 4) (hZk 5)
  have hr4 := contDiff_abfhTangentLine_coord (hZk 2) (hZk 3) (hZk 4) (hZk 5) (hZk 6)
  have hc23 : ContinuousAt (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦
      (abfhTangentLine (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4) ⨯₃
        abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5)) 2) p :=
    (contDiff_cross3 hr2 hr3 2).continuous.continuousAt
  have hc34 : ContinuousAt (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦
      (abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5) ⨯₃
        abfhTangentLine (q.2 2) (q.2 3) (q.2 4) (q.2 5) (q.2 6)) 2) p :=
    (contDiff_cross3 hr3 hr4 2).continuous.continuousAt
  have hcA : ContinuousAt (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦
      signedAreaCW (q.2 2) (q.2 3) (q.2 4)) p :=
    (contDiffAt_signedAreaCW_coords
      (fun j ↦ (contDiff_coord2 (hZk 2) j).contDiffAt)
      (fun j ↦ (contDiff_coord2 (hZk 3) j).contDiffAt)
      (fun j ↦ (contDiff_coord2 (hZk 4) j).contDiffAt)).continuousAt
  have hQ2 := contDiffAt_projLineMeet_coord hr2 hr3 hm23
  have hQ3 := contDiffAt_projLineMeet_coord hr3 hr4 hm34
  have hcN2 : ContinuousAt (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦
      rescaledNormSq q.1 (projLineMeet
        (abfhTangentLine (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4))
        (abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5)) - q.2 3)) p := by
    simp only [rescaledNormSq_def, PiLp.sub_apply]
    exact (((hQ2 0).continuousAt.sub (contDiff_coord2 (hZk 3) 0).continuous.continuousAt).pow 2).add
      (continuous_fst.continuousAt.mul
        (((hQ2 1).continuousAt.sub (contDiff_coord2 (hZk 3) 1).continuous.continuousAt).pow 2))
  have hcN3 : ContinuousAt (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦
      rescaledNormSq q.1 (projLineMeet
        (abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5))
        (abfhTangentLine (q.2 2) (q.2 3) (q.2 4) (q.2 5) (q.2 6)) - q.2 3)) p := by
    simp only [rescaledNormSq_def, PiLp.sub_apply]
    exact (((hQ3 0).continuousAt.sub (contDiff_coord2 (hZk 3) 0).continuous.continuousAt).pow 2).add
      (continuous_fst.continuousAt.mul
        (((hQ3 1).continuousAt.sub (contDiff_coord2 (hZk 3) 1).continuous.continuousAt).pow 2))
  exact Metric.eventually_nhds_iff_ball.mp (by
    filter_upwards [hc23.eventually_ne hm23, hc34.eventually_ne hm34, hcA.eventually_ne hArea,
      hcN2.eventually (Ioi_mem_nhds hN2), hcN3.eventually (Ioi_mem_nhds hN3)] with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩)

/-- Seven-point sample `(τ k, (α / 2) * τ k ^ 2)` on the parabola `y = (α / 2) * x ^ 2`. -/
noncomputable def parabolaSample (α : ℝ) (τ : Fin 7 → ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ WithLp.toLp 2 ![τ k, (α / 2) * τ k ^ 2]
/-- Definitional unfolding of `parabolaSample`. -/
theorem parabolaSample_def (α : ℝ) (τ : Fin 7 → ℝ) (k : Fin 7) :
    parabolaSample α τ k = WithLp.toLp 2 ![τ k, (α / 2) * τ k ^ 2] := by rfl

/-- When `τ` satisfies `τ (Fin.rev k) = -τ k`, `parabolaSample α τ` is fixed by `reverseReflect`. -/
theorem reverseReflect_parabolaSample (α : ℝ) {τ : Fin 7 → ℝ}
    (hτ : ∀ k : Fin 7, τ (Fin.rev k) = -τ k) :
    reverseReflect (parabolaSample α τ) = parabolaSample α τ := by
  ext k i; fin_cases i <;> simp [reverseReflect_def, parabolaSample_def, hτ k]

private lemma prod_ten_ne_zero_of_strictMono {t : Fin 5 → ℝ} (ht : StrictMono t) :
    (t 1 - t 0) * (t 2 - t 0) * (t 3 - t 0) * (t 4 - t 0) * (t 2 - t 1) *
      (t 3 - t 1) * (t 4 - t 1) * (t 3 - t 2) * (t 4 - t 2) * (t 4 - t 3) ≠ 0 := by
  have hp : ∀ i j : Fin 5, i < j → t j - t i ≠ 0 := fun i j hij ↦ sub_ne_zero.mpr (ht hij).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (hp 0 1 (by decide)) (hp 0 2 (by decide))) (hp 0 3 (by decide)))
    (hp 0 4 (by decide))) (hp 1 2 (by decide))) (hp 1 3 (by decide))) (hp 1 4 (by decide)))
    (hp 2 3 (by decide))) (hp 2 4 (by decide))) (hp 3 4 (by decide))

/-- Exact ABFH tangent meets and domain membership for `parabolaSample α τ` at `η = 0` whenever
`α ≠ 0`, `StrictMono τ`, and `τ 3 = 0`. -/
theorem parabolaSample_mem_rescaledConicCurvDomain {α : ℝ} (hα : α ≠ 0) {τ : Fin 7 → ℝ}
    (hτ : StrictMono τ) (hτ3 : τ 3 = 0) :
    let Z := parabolaSample α τ
    let r₂ := abfhTangentLine (Z 0) (Z 1) (Z 2) (Z 3) (Z 4)
    let r₃ := abfhTangentLine (Z 1) (Z 2) (Z 3) (Z 4) (Z 5)
    let r₄ := abfhTangentLine (Z 2) (Z 3) (Z 4) (Z 5) (Z 6)
    projLineMeet r₂ r₃ = WithLp.toLp 2 ![τ 2 / 2, 0] ∧
      projLineMeet r₃ r₄ = WithLp.toLp 2 ![τ 4 / 2, 0] ∧
      (0, Z) ∈ rescaledConicCurvDomain := by
  intro Z r₂ r₃ r₄
  have ha : α / 2 ≠ 0 := div_ne_zero hα two_ne_zero
  let tL : Fin 5 → ℝ := fun k ↦ τ ⟨k.1, by omega⟩
  let tM : Fin 5 → ℝ := fun k ↦ τ ⟨k.1 + 1, by omega⟩
  let tR : Fin 5 → ℝ := fun k ↦ τ ⟨k.1 + 2, by omega⟩
  have htL : StrictMono tL := fun i j hij ↦ hτ (by exact hij)
  have htM : StrictMono tM := fun i j hij ↦ hτ (by change i.1 + 1 < j.1 + 1; omega)
  have htR : StrictMono tR := fun i j hij ↦ hτ (by change i.1 + 2 < j.1 + 2; omega)
  have htL2 : tL 2 = τ 2 := rfl
  have htM2 : tM 2 = 0 := hτ3
  have htR2 : tR 2 = τ 4 := rfl
  have hr2_eq := abfhTangentLine_parabola (α / 2) tL
  have hr3_eq := abfhTangentLine_parabola (α / 2) tM
  have hr4_eq := abfhTangentLine_parabola (α / 2) tR
  change r₂ = _ at hr2_eq; change r₃ = _ at hr3_eq; change r₄ = _ at hr4_eq
  set cL := (α / 2) ^ 3 * ((tL 1 - tL 0) * (tL 2 - tL 0) * (tL 3 - tL 0) * (tL 4 - tL 0) *
      (tL 2 - tL 1) * (tL 3 - tL 1) * (tL 4 - tL 1) * (tL 3 - tL 2) * (tL 4 - tL 2) *
      (tL 4 - tL 3))
  set cM := (α / 2) ^ 3 * ((tM 1 - tM 0) * (tM 2 - tM 0) * (tM 3 - tM 0) * (tM 4 - tM 0) *
      (tM 2 - tM 1) * (tM 3 - tM 1) * (tM 4 - tM 1) * (tM 3 - tM 2) * (tM 4 - tM 2) *
      (tM 4 - tM 3))
  set cR := (α / 2) ^ 3 * ((tR 1 - tR 0) * (tR 2 - tR 0) * (tR 3 - tR 0) * (tR 4 - tR 0) *
      (tR 2 - tR 1) * (tR 3 - tR 1) * (tR 4 - tR 1) * (tR 3 - tR 2) * (tR 4 - tR 2) *
      (tR 4 - tR 3))
  have hcL : cL ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha) (prod_ten_ne_zero_of_strictMono htL)
  have hcM : cM ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha) (prod_ten_ne_zero_of_strictMono htM)
  have hcR : cR ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha) (prod_ten_ne_zero_of_strictMono htR)
  have hτ2_ne : τ 2 ≠ 0 := (hτ3 ▸ hτ (by decide : (2 : Fin 7) < 3)).ne
  have hτ4_ne : τ 4 ≠ 0 := (hτ3 ▸ hτ (by decide : (3 : Fin 7) < 4)).ne'
  have hm23 : (r₂ ⨯₃ r₃) 2 ≠ 0 := by
    rw [hr2_eq, hr3_eq, htL2, htM2]
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine mul_ne_zero hcM (mul_ne_zero hcL ?_)
    rw [show 2 * (α / 2) * τ 2 * -1 - -1 * (2 * (α / 2) * 0) = -(α * τ 2) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hα hτ2_ne)
  have hm34 : (r₃ ⨯₃ r₄) 2 ≠ 0 := by
    rw [hr3_eq, hr4_eq, htM2, htR2]
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine mul_ne_zero hcR (mul_ne_zero hcM ?_)
    rw [show 2 * (α / 2) * 0 * -1 - -1 * (2 * (α / 2) * τ 4) = α * τ 4 by ring]
    exact mul_ne_zero hα hτ4_ne
  have hQ2 : projLineMeet r₂ r₃ = WithLp.toLp 2 ![τ 2 / 2, 0] := by
    rw [hr2_eq, hr3_eq, htL2, htM2, projLineMeet_smul_left hcL, projLineMeet_smul_right hcM]
    ext i; fin_cases i <;> simp only [projLineMeet_def, dehomog_def, WithLp.ofLp_toLp,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    · field_simp [hα, hτ2_ne]; ring
    · simp
  have hQ3 : projLineMeet r₃ r₄ = WithLp.toLp 2 ![τ 4 / 2, 0] := by
    rw [hr3_eq, hr4_eq, htM2, htR2, projLineMeet_smul_left hcM, projLineMeet_smul_right hcR]
    ext i; fin_cases i <;> simp only [projLineMeet_def, dehomog_def, WithLp.ofLp_toLp,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    · field_simp [hα, hτ4_ne]; ring
    · simp
  have hArea : signedAreaCW (Z 2) (Z 3) (Z 4) ≠ 0 := by
    simp only [Z, parabolaSample_def, signedAreaCW_def, hτ3, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : ((α / 2 * τ 2 ^ 2 - α / 2 * 0 ^ 2) * (τ 2 - τ 4) -
        (τ 2 - 0) * (α / 2 * τ 2 ^ 2 - α / 2 * τ 4 ^ 2)) / 2 =
        (α / 4) * τ 2 * τ 4 * (τ 4 - τ 2) := by ring
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hα (by norm_num))
      hτ2_ne) hτ4_ne) (sub_ne_zero.mpr (hτ (by decide : (2 : Fin 7) < 4)).ne')
  refine ⟨hQ2, hQ3, hm23, hm34, hArea, ?_, ?_⟩
  · rw [hQ2]; simp only [rescaledNormSq_def, Z, parabolaSample_def, hτ3, PiLp.sub_apply,
      Matrix.cons_val_zero, sub_zero, zero_mul, add_zero]
    exact sq_pos_of_ne_zero (div_ne_zero hτ2_ne two_ne_zero)
  · rw [hQ3]; simp only [rescaledNormSq_def, Z, parabolaSample_def, hτ3, PiLp.sub_apply,
      Matrix.cons_val_zero, sub_zero, zero_mul, add_zero]
    exact sq_pos_of_ne_zero (div_ne_zero hτ4_ne two_ne_zero)

/-- At `η = 0`, `rescaledConicCurv` evaluated on `parabolaSample α τ` equals `α` identically for
every `α ≠ 0` and strictly monotone 7-point stencil `τ` with `τ 3 = 0`. -/
theorem rescaledConicCurv_parabolaSample {α : ℝ} (hα : α ≠ 0) {τ : Fin 7 → ℝ}
    (hτ : StrictMono τ) (hτ3 : τ 3 = 0) :
    rescaledConicCurv 0 (parabolaSample α τ) = α := by
  obtain ⟨hQ2, hQ3, _⟩ := parabolaSample_mem_rescaledConicCurvDomain hα hτ hτ3
  have hτ2_lt : τ 2 < 0 := hτ3 ▸ hτ (by decide : (2 : Fin 7) < 3)
  have hτ4_gt : 0 < τ 4 := hτ3 ▸ hτ (by decide : (3 : Fin 7) < 4)
  have hτ24 : τ 4 - τ 2 ≠ 0 := sub_ne_zero.mpr (hτ (by decide : (2 : Fin 7) < 4)).ne'
  have hAreaEq : signedAreaCW (parabolaSample α τ 2) (parabolaSample α τ 3)
      (parabolaSample α τ 4) = (α / 4) * τ 2 * τ 4 * (τ 4 - τ 2) := by
    simp only [parabolaSample_def, signedAreaCW_def, hτ3, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [rescaledConicCurv_def]; dsimp only; rw [hQ2, hQ3]
  have hsq2 : Real.sqrt (rescaledNormSq 0
      (WithLp.toLp 2 ![τ 2 / 2, 0] - parabolaSample α τ 3)) = -(τ 2 / 2) := by
    simp only [rescaledNormSq_def, parabolaSample_def, hτ3, PiLp.sub_apply, Matrix.cons_val_zero,
      sub_zero, zero_mul, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_neg (div_neg_of_neg_of_pos hτ2_lt two_pos)]
  have hsq4 : Real.sqrt (rescaledNormSq 0
      (WithLp.toLp 2 ![τ 4 / 2, 0] - parabolaSample α τ 3)) = τ 4 / 2 := by
    simp only [rescaledNormSq_def, parabolaSample_def, hτ3, PiLp.sub_apply, Matrix.cons_val_zero,
      sub_zero, zero_mul, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_pos (div_pos hτ4_gt two_pos)]
  have hL : rescaledConicCurvPoint 0 (parabolaSample α τ 3) (parabolaSample α τ 2)
      (parabolaSample α τ 4) (WithLp.toLp 2 ![τ 2 / 2, 0]) = α := by
    rw [rescaledConicCurvPoint_def, hsq2, hAreaEq]
    simp only [parabolaSample_def, signedAreaCW_def, hτ3, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hα, hτ2_lt.ne, hτ4_gt.ne', hτ24]; ring
  have hR : rescaledConicCurvPoint 0 (parabolaSample α τ 3) (parabolaSample α τ 2)
      (parabolaSample α τ 4) (WithLp.toLp 2 ![τ 4 / 2, 0]) = α := by
    rw [rescaledConicCurvPoint_def, hsq4, hAreaEq]
    simp only [parabolaSample_def, signedAreaCW_def, hτ3, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hα, hτ2_lt.ne, hτ4_gt.ne', hτ24]; ring
  rw [hL, hR]; ring

end SmoothnessAndParabola

end Papers.arxiv_2503_20938
