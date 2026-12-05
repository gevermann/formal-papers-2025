module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Díaz-Elbal, Andrei
   Martínez-Finkelshtein, Darío Ramos-López, "Sampling patterns for Zernike-like bases in
   non-standard geometries", arXiv:2504.04442, https://arxiv.org/abs/2504.04442v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04442.ZernikeSingleIndex
public import Papers.arxiv_2504_04442.DomainMaps
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Transformed Zernike-Like Orthonormal Bases on Planar Geometries

Constructs Zernike-like orthogonal and orthonormal function systems on planar domains obtained via
diffeomorphic transplantation from the unit disk, and establishes their `L²` orthonormality,
polar-coordinate representations, and polynomial or non-polynomial character across regular polygons
(and the unit-side inscribed regular hexagon), axis-aligned ellipses, and circular annuli.

## Main declarations

* **General diffeomorphic transplant**: `transplantedZernike`, `weightedTransplantedZernike`,
  `integral_transplantedZernike_mul`, `integral_weightedTransplantedZernike_mul`.
* **Polygonal & hexagonal Zernike bases**: `polyZernikeK`, `polyZernikeH`, `hexZernikeK`,
  `hexZernikeH`, `polyZernikeK_polarCoord`, `polyZernikeH_polarCoord`, `hexZernikeK_polarCoord`,
  `hexZernikeH_polarCoord`, `polyZernikeH_eq_div_mul_polyZernikeK`,
  `hexZernikeH_eq_div_mul_hexZernikeK`, `integral_polyZernikeH_mul`, `integral_hexZernikeH_mul`,
  `integral_polyZernikeK_mul`, `integral_hexZernikeK_mul`,
  `not_exists_mvPolynomial_eqOn_hexZernikeH_zero`,
  `not_exists_mvPolynomial_eqOn_hexZernikeK_two`.
* **Elliptical Zernike basis**: `ellipseZernikeE`, `ellipseZernikeMvPoly`,
  `eval_ellipseZernikeMvPoly`, `totalDegree_ellipseZernikeMvPoly_le`,
  `mem_restrictTotalDegree_ellipseZernikeMvPoly`, `integral_ellipseZernikeE_mul`,
  `linearIndependent_ellipseZernikeE`, `ellipseZernikeMvPolyBasis`.
* **Annular Zernike bases**: `annulusWeight`, `annulusZernikeO`, `annulusZernikeC`,
  `annulusZernikeO_polarCoord`, `annulusZernikeC_polarCoord`,
  `annulusZernikeO_polarCoord_eq_zernikePolarSingle`,
  `annulusZernikeC_polarCoord_eq_zernikePolarSingle`, `integral_annulusZernikeO_mul`,
  `integral_annulusZernikeC_mul`, `not_exists_mvPolynomial_eqOn_annulusZernikeC_two`,
  `not_exists_mvPolynomial_eqOn_annulusZernikeO_zero`.

## Source correspondence

* `template.tex` (Section 3):
  - General diffeomorphic change-of-variables transplant: `transplantedZernike`,
    `weightedTransplantedZernike`, `integral_transplantedZernike_mul`,
    `integral_weightedTransplantedZernike_mul`.
  - Polygonal and hexagonal orthogonal families `{K_j}` and `{H_j}`: `polyZernikeK`,
    `polyZernikeH`, `hexZernikeK`, `hexZernikeH`, `polyZernikeK_polarCoord`,
    `polyZernikeH_polarCoord`, `hexZernikeK_polarCoord`, `hexZernikeH_polarCoord`,
    `integral_polyZernikeH_mul`, `integral_hexZernikeH_mul`, `integral_polyZernikeK_mul`,
    `integral_hexZernikeK_mul`, `not_exists_mvPolynomial_eqOn_hexZernikeH_zero`,
    `not_exists_mvPolynomial_eqOn_hexZernikeK_two`.
  - Elliptical orthonormal polynomial basis `{E_j}`: `ellipseZernikeE`, `ellipseZernikeMvPoly`,
    `eval_ellipseZernikeMvPoly`, `totalDegree_ellipseZernikeMvPoly_le`,
    `integral_ellipseZernikeE_mul`, `linearIndependent_ellipseZernikeE`,
    `ellipseZernikeMvPolyBasis`.
  - Annular orthogonal families `{O_j}` and `{C_j}`: `annulusWeight`, `annulusZernikeO`,
    `annulusZernikeC`, `annulusZernikeO_polarCoord`, `annulusZernikeC_polarCoord`,
    `integral_annulusZernikeO_mul`, `integral_annulusZernikeC_mul`,
    `not_exists_mvPolynomial_eqOn_annulusZernikeC_two`,
    `not_exists_mvPolynomial_eqOn_annulusZernikeO_zero`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped Real

namespace Papers.arxiv_2504_04442

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_e2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_polar_e2 {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : E2)‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [norm_sq_e2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma pi_div_bounds {p : ℕ} (hp : 3 ≤ p) :
    0 < Real.pi / p ∧ Real.pi / p < Real.pi / 2 :=
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p)
  ⟨div_pos Real.pi_pos hp_pos,
    (div_lt_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma zernikeDiskSingle_polarCoord (j : ℕ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    zernikeDiskSingle j !₂[r * Real.cos θ, r * Real.sin θ] = zernikePolarSingle j r θ := by
  rcases hθ.2.eq_or_lt with rfl | hlt
  · rw [zernikeDiskSingle_def, zernikePolarSingle_def, Polynomial.zernikeDisk_def,
      norm_polar_e2 hr.le Real.pi]
    have harg : Complex.arg
        ⟨(!₂[r * Real.cos Real.pi, r * Real.sin Real.pi] : E2) 0,
         (!₂[r * Real.cos Real.pi, r * Real.sin Real.pi] : E2) 1⟩ = Real.pi := by
      simp [Complex.arg_eq_pi_iff, hr]
    rw [harg]
  · exact Polynomial.zernikeDisk_polarCoord hr ⟨hθ.1, hlt⟩

private lemma volume_symmDiff_sdiff_self {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : Set α) {S : Set α} (hS : μ S = 0) : μ (symmDiff (A \ S) A) = 0 := by
  rw [symmDiff_def, Set.sdiff_eq_empty.mpr Set.sdiff_subset, Set.empty_union]
  exact measure_mono_null (fun x hx ↦ by by_contra h; exact hx.2 ⟨hx.1, h⟩) hS

private lemma volume_symmDiff_closedBall_ball :
    volume (symmDiff (Metric.closedBall (0 : E2) 1) (Metric.ball 0 1)) = 0 := by
  rw [symmDiff_def, Metric.closedBall_sdiff_ball,
    Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, Set.union_empty]
  exact Measure.addHaar_sphere volume 0 1

private lemma image_eq_of_bijOn {α β : Type*} {φ : α → β} {φInv : β → α}
    {U₀ : Set α} {V₀ : Set β} (hbij : Set.BijOn φ U₀ V₀) (hinv : ∀ u, φInv (φ u) = u) :
    φInv '' V₀ = U₀ := by
  ext u
  exact ⟨fun ⟨x, hx, hxu⟩ ↦ by obtain ⟨v, hv, rfl⟩ := hbij.surjOn hx; rwa [← hxu, hinv],
    fun hu ↦ ⟨φ u, hbij.mapsTo hu, hinv u⟩⟩

private noncomputable def verticalSlicePoly (x₀ : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 2 ↦ if i = 0 then Polynomial.C x₀ else Polynomial.X) P

private lemma eval_verticalSlicePoly (x₀ y : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    (verticalSlicePoly x₀ P).eval y =
      MvPolynomial.eval (fun i : Fin 2 ↦ (!₂[x₀, y] : E2) i) P := by
  rw [verticalSlicePoly, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  have hring : (Polynomial.evalRingHom y).comp Polynomial.C = RingHom.id ℝ := by ext r; simp
  rw [hring]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma not_exists_mvPolynomial_eqOn_of_slice {D : Set E2} {f : E2 → ℝ}
    (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (r2 c : ℝ) (hc : c ≠ 0)
    (F : Polynomial ℝ → Polynomial ℝ)
    (hmem : ∀ y ∈ Set.Ioo 0 δ, (!₂[x₀, y] : E2) ∈ D)
    (hid : ∀ (R : Polynomial ℝ) (y : ℝ), y ∈ Set.Ioo 0 δ →
      R.eval y = f !₂[x₀, y] → (F R).eval y ^ 2 * (y ^ 2 + r2) = c) :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
      Set.EqOn (fun x : E2 ↦ MvPolynomial.eval (fun i ↦ x i) P) f D := by
  rintro ⟨P, hP⟩
  let R : Polynomial ℝ := verticalSlicePoly x₀ P
  have hpoly : (F R ^ 2 * (Polynomial.X ^ 2 + Polynomial.C r2) - Polynomial.C c :
      Polynomial ℝ) = 0 := by
    by_contra hne
    have hsub : Set.Ioo 0 δ ⊆
        {y : ℝ | y ∈ (F R ^ 2 * (Polynomial.X ^ 2 + Polynomial.C r2) - Polynomial.C c).roots} := by
      intro y hy
      dsimp only [Set.mem_ofPred_eq]
      rw [Polynomial.mem_roots hne]
      have hRy : R.eval y = f !₂[x₀, y] := by
        rw [eval_verticalSlicePoly]
        exact hP (hmem y hy)
      simpa [sub_eq_zero] using hid R y hy hRy
    exact (Set.Ioo_infinite hδ).not_finite ((Multiset.finite_toSet _).subset hsub)
  have hfac : F R ^ 2 * (Polynomial.X ^ 2 + Polynomial.C r2) = Polynomial.C c :=
    sub_eq_zero.mp hpoly
  have hF : F R ≠ 0 := by
    rintro h0
    have hev := congrArg (Polynomial.eval 0) hfac
    simp [h0] at hev
    exact hc hev.symm
  have hXdeg : (Polynomial.X ^ 2 + Polynomial.C r2 : Polynomial ℝ).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hX : Polynomial.X ^ 2 + Polynomial.C r2 ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hXdeg; omega
  have hdeg := congrArg Polynomial.natDegree hfac
  rw [Polynomial.natDegree_mul (pow_ne_zero 2 hF) hX, Polynomial.natDegree_pow, hXdeg,
    Polynomial.natDegree_C] at hdeg
  omega

/-! ### Section 1: General Diffeomorphic Transplant -/

section GeneralTransplant

/-- Transplanted Zernike mode `P_j(x) = Z_j(φ⁻¹(x))` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def transplantedZernike
    (φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikeDiskSingle j (φInv x)

/-- Unapplied definitional identity for `transplantedZernike`. -/
theorem transplantedZernike_def
    (φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    transplantedZernike φInv j = fun x ↦ zernikeDiskSingle j (φInv x) := rfl

/-- Pointwise evaluation formula for `transplantedZernike`. -/
@[simp, grind =]
theorem transplantedZernike_apply
    (φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    transplantedZernike φInv j x = zernikeDiskSingle j (φInv x) := rfl

/-- Weighted transplanted Zernike mode `Q_j(x) = q(x) Z_j(φ⁻¹(x))`. -/
@[expose] noncomputable def weightedTransplantedZernike
    (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q x * transplantedZernike φInv j x

/-- Unapplied definitional identity for `weightedTransplantedZernike`. -/
theorem weightedTransplantedZernike_def
    (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    weightedTransplantedZernike q φInv j = fun x ↦ q x * transplantedZernike φInv j x := rfl

/-- Pointwise evaluation formula for `weightedTransplantedZernike`. -/
@[simp, grind =]
theorem weightedTransplantedZernike_apply
    (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    weightedTransplantedZernike q φInv j x = q x * zernikeDiskSingle j (φInv x) := rfl

/-- Product form relating `weightedTransplantedZernike` and `transplantedZernike`. -/
theorem weightedTransplantedZernike_eq_mul
    (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    weightedTransplantedZernike q φInv j x = q x * transplantedZernike φInv j x := rfl

/-- Weighted `L²` orthonormality of transplanted Zernike modes with Jacobian determinant weight
`|det Dφ⁻¹(x)|`. -/
theorem integral_transplantedZernike_mul
    {V U : Set (EuclideanSpace ℝ (Fin 2))}
    {φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hV : MeasurableSet V) (hφ' : ∀ x ∈ V, HasFDerivWithinAt φInv (f' x) V x)
    (hinj : Set.InjOn φInv V) (himg : volume (symmDiff (φInv '' V) U) = 0)
    (hU : volume (symmDiff U (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 0) (j k : ℕ) :
    (1 / Real.pi) * ∫ x in V,
        transplantedZernike φInv j x * transplantedZernike φInv k x * |(f' x).det| =
      if j = k then 1 else 0 := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume hV hφ' hinj (fun u : E2 ↦ zernikeDiskSingle j u * zernikeDiskSingle k u)
  have hintegrand :
      (fun x : E2 ↦ |(f' x).det| • (zernikeDiskSingle j (φInv x) * zernikeDiskSingle k (φInv x))) =
        fun x ↦ transplantedZernike φInv j x * transplantedZernike φInv k x * |(f' x).det| := by
    ext x; simp only [smul_eq_mul, transplantedZernike_apply]; ring
  rw [hintegrand] at hcov
  have hae : (φInv '' V : Set E2) =ᵐ[volume] Metric.ball 0 1 :=
    (MeasureTheory.measure_symmDiff_eq_zero_iff.mp himg).trans
      (MeasureTheory.measure_symmDiff_eq_zero_iff.mp hU)
  rw [← hcov, MeasureTheory.setIntegral_congr_set hae]
  exact integral_zernikeDiskSingle_mul j k

/-- Area-measure `L²` orthonormality of weighted transplanted Zernike modes `q(x) Z_j(φ⁻¹(x))`
when `q(x)^2 = |det Dφ⁻¹(x)|` on `V`. -/
theorem integral_weightedTransplantedZernike_mul
    {V U : Set (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hV : MeasurableSet V) (hφ' : ∀ x ∈ V, HasFDerivWithinAt φInv (f' x) V x)
    (hinj : Set.InjOn φInv V) (himg : volume (symmDiff (φInv '' V) U) = 0)
    (hU : volume (symmDiff U (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 0)
    (hq : ∀ x ∈ V, q x ^ 2 = |(f' x).det|) (j k : ℕ) :
    (1 / Real.pi) * ∫ x in V,
        weightedTransplantedZernike q φInv j x * weightedTransplantedZernike q φInv k x =
      if j = k then 1 else 0 := by
  have hcon : Set.EqOn
      (fun x : E2 ↦ weightedTransplantedZernike q φInv j x * weightedTransplantedZernike q φInv k x)
      (fun x : E2 ↦ transplantedZernike φInv j x * transplantedZernike φInv k x * |(f' x).det|)
      V := fun x hx ↦ by
    dsimp only
    simp only [weightedTransplantedZernike_apply, transplantedZernike_apply]
    calc (q x * zernikeDiskSingle j (φInv x)) * (q x * zernikeDiskSingle k (φInv x))
        = zernikeDiskSingle j (φInv x) * zernikeDiskSingle k (φInv x) * (q x ^ 2) := by ring
      _ = _ := by rw [hq x hx]
  rw [MeasureTheory.setIntegral_congr_fun hV hcon]
  exact integral_transplantedZernike_mul hV hφ' hinj himg hU j k

end GeneralTransplant

/-! ### Section 2: Polygonal and Hexagonal Zernike Bases -/

section PolygonAndHexagon

/-- Polygonal Zernike basis function `K_j(x) = Z_j(φ_poly⁻¹(x))` with unit weight `q = 1`. -/
@[expose] noncomputable def polyZernikeK (α : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikeDiskSingle j (polyMapInv α x)

/-- Unapplied definitional identity for `polyZernikeK`. -/
theorem polyZernikeK_def (α : ℝ) (j : ℕ) :
    polyZernikeK α j = fun x ↦ zernikeDiskSingle j (polyMapInv α x) := rfl

/-- Pointwise evaluation formula for `polyZernikeK`. -/
@[simp, grind =]
theorem polyZernikeK_apply (α : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    polyZernikeK α j x = zernikeDiskSingle j (polyMapInv α x) := rfl

/-- Polygonal Zernike basis function `H_j(x) = (1 / R_α(θ)) Z_j(φ_poly⁻¹(x))` orthonormal
with respect to planar area measure. -/
@[expose] noncomputable def polyZernikeH (α : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / polyRadial α (polarAngle x)) * zernikeDiskSingle j (polyMapInv α x)

/-- Unapplied definitional identity for `polyZernikeH`. -/
theorem polyZernikeH_def (α : ℝ) (j : ℕ) :
    polyZernikeH α j =
      fun x ↦ (1 / polyRadial α (polarAngle x)) * zernikeDiskSingle j (polyMapInv α x) := rfl

/-- Pointwise evaluation formula for `polyZernikeH`. -/
@[simp, grind =]
theorem polyZernikeH_apply (α : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    polyZernikeH α j x =
      (1 / polyRadial α (polarAngle x)) * zernikeDiskSingle j (polyMapInv α x) := rfl

/-- Hexagonal Zernike basis function `K_j` specialized to `α = π / 6`. -/
@[expose] noncomputable def hexZernikeK (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  polyZernikeK (Real.pi / 6) j x

/-- Unapplied definitional identity for `hexZernikeK`. -/
theorem hexZernikeK_def (j : ℕ) : hexZernikeK j = polyZernikeK (Real.pi / 6) j := rfl

/-- Pointwise evaluation formula for `hexZernikeK`. -/
@[simp, grind =]
theorem hexZernikeK_apply (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hexZernikeK j x = zernikeDiskSingle j (polyMapInv (Real.pi / 6) x) := rfl

/-- Specialization identity relating `hexZernikeK` and `polyZernikeK`. -/
theorem hexZernikeK_eq_polyZernikeK (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hexZernikeK j x = polyZernikeK (Real.pi / 6) j x := rfl

/-- Hexagonal Zernike basis function `H_j` specialized to `α = π / 6`. -/
@[expose] noncomputable def hexZernikeH (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  polyZernikeH (Real.pi / 6) j x

/-- Unapplied definitional identity for `hexZernikeH`. -/
theorem hexZernikeH_def (j : ℕ) : hexZernikeH j = polyZernikeH (Real.pi / 6) j := rfl

/-- Pointwise evaluation formula for `hexZernikeH`. -/
@[simp, grind =]
theorem hexZernikeH_apply (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hexZernikeH j x =
      (1 / polyRadial (Real.pi / 6) (polarAngle x)) *
        zernikeDiskSingle j (polyMapInv (Real.pi / 6) x) := rfl

/-- Specialization identity relating `hexZernikeH` and `polyZernikeH`. -/
theorem hexZernikeH_eq_polyZernikeH (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hexZernikeH j x = polyZernikeH (Real.pi / 6) j x := rfl

/-- Pointwise proportionality between `polyZernikeH` and `polyZernikeK`. -/
theorem polyZernikeH_eq_div_mul_polyZernikeK (α : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    polyZernikeH α j x = (1 / polyRadial α (polarAngle x)) * polyZernikeK α j x := rfl

/-- Pointwise proportionality between `hexZernikeH` and `hexZernikeK`. -/
theorem hexZernikeH_eq_div_mul_hexZernikeK (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hexZernikeH j x = (1 / polyRadial (Real.pi / 6) (polarAngle x)) * hexZernikeK j x := rfl

/-- Polar-coordinate representation `K_j(ρ cos θ, ρ sin θ) = Z_j(ρ / R_α(θ), θ)`. -/
theorem polyZernikeK_polarCoord {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (j : ℕ) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    polyZernikeK α j !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      zernikePolarSingle j (ρ / polyRadial α θ) θ := by
  have hr : 0 < polyRadial α θ := polyRadial_pos hα0 hα2 θ
  have hmap : polyMapInv α !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      !₂[(ρ / polyRadial α θ) * Real.cos θ, (ρ / polyRadial α θ) * Real.sin θ] := by
    rw [polyMapInv_def, polarAngle_polarCoord hρ hθ]
    ext i; fin_cases i <;> simp <;> ring
  rw [polyZernikeK_apply, hmap]
  exact zernikeDiskSingle_polarCoord j (div_pos hρ hr) hθ

/-- Polar-coordinate representation
`H_j(ρ cos θ, ρ sin θ) = (1 / R_α(θ)) Z_j(ρ / R_α(θ), θ)`. -/
theorem polyZernikeH_polarCoord {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (j : ℕ) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    polyZernikeH α j !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      (1 / polyRadial α θ) * zernikePolarSingle j (ρ / polyRadial α θ) θ := by
  rw [polyZernikeH_eq_div_mul_polyZernikeK, polarAngle_polarCoord hρ hθ,
    polyZernikeK_polarCoord hα0 hα2 j hρ hθ]

/-- Polar-coordinate formula for the hexagonal Zernike function `hexZernikeK`. -/
theorem hexZernikeK_polarCoord (j : ℕ) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    hexZernikeK j !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      zernikePolarSingle j (ρ / polyRadial (Real.pi / 6) θ) θ :=
  polyZernikeK_polarCoord (by positivity) (by linarith [Real.pi_pos]) j hρ hθ

/-- Polar-coordinate formula for the hexagonal Zernike function `hexZernikeH`. -/
theorem hexZernikeH_polarCoord (j : ℕ) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    hexZernikeH j !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      (1 / polyRadial (Real.pi / 6) θ) * zernikePolarSingle j (ρ / polyRadial (Real.pi / 6) θ) θ :=
  polyZernikeH_polarCoord (by positivity) (by linarith [Real.pi_pos]) j hρ hθ

private noncomputable def polygonVertexRayVec (p : ℕ) (m : Fin p) : E2 :=
  !₂[Real.cos ((2 * (m : ℝ) + 1) * (Real.pi / p)),
     Real.sin ((2 * (m : ℝ) + 1) * (Real.pi / p))]

private noncomputable def polygonVertexRaySubspace (p : ℕ) (m : Fin p) : Submodule ℝ E2 :=
  Submodule.span ℝ {polygonVertexRayVec p m}

private noncomputable def polygonSingularSet (p : ℕ) : Set E2 :=
  ({0} : Set E2) ∪ ⋃ m : Fin p, (polygonVertexRaySubspace p m : Set E2)

private lemma measurableSet_polygonSingularSet (p : ℕ) : MeasurableSet (polygonSingularSet p) :=
  MeasurableSet.union (measurableSet_singleton 0) (MeasurableSet.iUnion fun m ↦
    (Submodule.isClosed_of_finiteDimensional (polygonVertexRaySubspace p m)).measurableSet)

private lemma volume_polygonSingularSet (p : ℕ) : volume (polygonSingularSet p) = 0 := by
  refine measure_union_null (measure_singleton 0) (measure_iUnion_null fun m ↦
    Measure.addHaar_submodule volume (polygonVertexRaySubspace p m) fun htop ↦ ?_)
  set θ : ℝ := (2 * (m : ℝ) + 1) * (Real.pi / p)
  set w : E2 := !₂[-Real.sin θ, Real.cos θ]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ (Submodule.mem_top : w ∈ ⊤))
  have hc0 : c * Real.cos θ = -Real.sin θ := by
    simpa [polygonVertexRayVec, θ, w] using congrArg (fun y : E2 ↦ y 0) hc
  have hc1 : c * Real.sin θ = Real.cos θ := by
    simpa [polygonVertexRayVec, θ, w] using congrArg (fun y : E2 ↦ y 1) hc
  have hcz : c = 0 := by
    calc c = c * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = (c * Real.cos θ) * Real.cos θ + (c * Real.sin θ) * Real.sin θ := by ring
      _ = (-Real.sin θ) * Real.cos θ + Real.cos θ * Real.sin θ := by rw [hc0, hc1]
      _ = 0 := by ring
  have hw0 : w = 0 := by rw [← hc, hcz, zero_smul]
  have hw1 : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [norm_sq_e2]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, one_pow]
    exact Real.sin_sq_add_cos_sq θ
  rw [hw0, norm_zero] at hw1; norm_num at hw1

private lemma smul_mem_polygonSingularSet {p : ℕ} (c : ℝ) {u : E2}
    (hu : u ∈ polygonSingularSet p) : c • u ∈ polygonSingularSet p := by
  rcases hu with rfl | hu
  · simp [polygonSingularSet]
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_union_right _
      (Set.mem_iUnion.mpr ⟨m, (polygonVertexRaySubspace p m).smul_mem c hm⟩)

private lemma mem_polygonSingularSet_polyMapInv {p : ℕ} (hp : 3 ≤ p) (x : E2) :
    polyMapInv (Real.pi / p) x ∈ polygonSingularSet p ↔ x ∈ polygonSingularSet p := by
  obtain ⟨hα0, hα2⟩ := pi_div_bounds hp
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hsmul : x = polyRadial (Real.pi / p) (polarAngle (polyMapInv (Real.pi / p) x)) •
        polyMapInv (Real.pi / p) x := (polyMap_polyMapInv hα0 hα2 x).symm
    rw [hsmul]
    exact smul_mem_polygonSingularSet _ hx
  · rw [polyMapInv_def]
    exact smul_mem_polygonSingularSet _ hx

private lemma not_mem_polygonSingularSet_props {p : ℕ} (hp : 3 ≤ p) {x : E2}
    (hx : x ∉ polygonSingularSet p) :
    x ≠ 0 ∧ ∀ k : ℤ, polarAngle x ≠ (2 * k + 1 : ℝ) * (Real.pi / p) := by
  refine ⟨fun h0 ↦ hx (Set.mem_union_left _ (Set.mem_singleton_iff.mpr h0)), fun k hk ↦ ?_⟩
  have hpZ : (0 : ℤ) < p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  set r : ℤ := k % (p : ℤ)
  set q : ℤ := k / (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg k hpZ.ne'
  have hrp : r < p := Int.emod_lt_of_pos k hpZ
  let m : Fin p := ⟨r.toNat, by omega⟩
  have hm_eq : (m : ℝ) = (r : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hr0 : (r.toNat : ℤ) = r)
  have hk_eq : (k : ℝ) = (q : ℝ) * (p : ℝ) + (m : ℝ) := by
    rw [hm_eq]; exact_mod_cast (Int.ediv_mul_add_emod k (p : ℤ)).symm
  have hpα : (p : ℝ) * (Real.pi / p) = Real.pi := mul_div_cancel₀ Real.pi hp_pos.ne'
  have hang : (2 * (k : ℝ) + 1) * (Real.pi / p) =
      (2 * (m : ℝ) + 1) * (Real.pi / p) + (q : ℝ) * (2 * Real.pi) := by
    rw [hk_eq]; linear_combination 2 * (q : ℝ) * hpα
  have hx_eq : x = ‖x‖ • polygonVertexRayVec p m := by
    ext i; fin_cases i <;> dsimp [polygonVertexRayVec]
    · rw [← Real.cos_add_int_mul_two_pi _ q, ← hang, ← hk, norm_mul_cos_polarAngle]
    · rw [← Real.sin_add_int_mul_two_pi _ q, ← hang, ← hk, norm_mul_sin_polarAngle]
  exact hx (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨m, by
    rw [hx_eq]
    exact (polygonVertexRaySubspace p m).smul_mem ‖x‖
      (Submodule.subset_span (Set.mem_singleton _))⟩))

/-- Weighted `L²` orthonormality of polygonal Zernike modes `polyZernikeK (π / p)` on
`regularPolygonDomain p` for `3 ≤ p`. -/
theorem integral_polyZernikeK_mul {p : ℕ} (hp : 3 ≤ p) (j k : ℕ) :
    (1 / Real.pi) * ∫ x in regularPolygonDomain p,
        polyZernikeK (Real.pi / p) j x * polyZernikeK (Real.pi / p) k x *
          (1 / polyRadial (Real.pi / p) (polarAngle x)) ^ 2 =
      if j = k then 1 else 0 := by
  obtain ⟨hα0, hα2⟩ := pi_div_bounds hp
  set α : ℝ := Real.pi / p
  set V : Set E2 := regularPolygonDomain p \ polygonSingularSet p
  have hPolyMeas : MeasurableSet (regularPolygonDomain p) := by
    rw [regularPolygonDomain_def]
    exact (Polygon.regular p 0 1 (Real.pi / p)).isCompact_hull.isClosed.measurableSet
  have hVMeas : MeasurableSet V := hPolyMeas.diff (measurableSet_polygonSingularSet p)
  have hV_ae : regularPolygonDomain p =ᵐ[volume] V :=
    (MeasureTheory.measure_symmDiff_eq_zero_iff.mp
      (volume_symmDiff_sdiff_self (regularPolygonDomain p) (volume_polygonSingularSet p))).symm
  have hφ' : ∀ x ∈ V, HasFDerivWithinAt (polyMapInv α) (fderiv ℝ (polyMapInv α) x) V x :=
    fun x hx ↦ by
      obtain ⟨hx0, hodd⟩ := not_mem_polygonSingularSet_props hp hx.2
      exact (differentiableAt_polyMapInv_polygon hp hx0 hodd).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (polyMapInv α) V := fun x _ y _ hxy ↦ by
    simpa [polyMap_polyMapInv hα0 hα2] using congrArg (polyMap α) hxy
  have himg_eq : polyMapInv α '' V = Metric.closedBall 0 1 \ polygonSingularSet p := by
    have hbij := bijOn_polyMap_regularPolygon hp
    refine image_eq_of_bijOn ⟨fun u hu ↦ ⟨hbij.mapsTo hu.1, ?_⟩, hbij.injOn.mono Set.sdiff_subset,
      fun x hx ↦ ?_⟩ (polyMapInv_polyMap hα0 hα2)
    · rw [← mem_polygonSingularSet_polyMapInv hp, polyMapInv_polyMap hα0 hα2]
      exact hu.2
    · obtain ⟨u, hu, rfl⟩ := hbij.surjOn hx.1
      have hu2 : u ∉ polygonSingularSet p := by
        have h := (mem_polygonSingularSet_polyMapInv hp (polyMap α u)).not.mpr hx.2
        rwa [polyMapInv_polyMap hα0 hα2] at h
      exact ⟨u, ⟨hu, hu2⟩, rfl⟩
  have himg : volume (symmDiff (polyMapInv α '' V) (Metric.closedBall 0 1)) = 0 := by
    rw [himg_eq]; exact volume_symmDiff_sdiff_self _ (volume_polygonSingularSet p)
  have hdet : Set.EqOn
      (fun x : E2 ↦ polyZernikeK α j x * polyZernikeK α k x *
        (1 / polyRadial α (polarAngle x)) ^ 2)
      (fun x : E2 ↦ transplantedZernike (polyMapInv α) j x *
        transplantedZernike (polyMapInv α) k x *
        |(fderiv ℝ (polyMapInv α) x : E2 →ₗ[ℝ] E2).det|) V := fun x hx ↦ by
    obtain ⟨hx0, hodd⟩ := not_mem_polygonSingularSet_props hp hx.2
    dsimp only
    rw [det_fderiv_polyMapInv_polygon hp hx0 hodd, abs_of_nonneg (sq_nonneg _)]
    rfl
  rw [MeasureTheory.setIntegral_congr_set hV_ae, MeasureTheory.setIntegral_congr_fun hVMeas hdet]
  exact integral_transplantedZernike_mul hVMeas hφ' hinj himg volume_symmDiff_closedBall_ball j k

/-- Area-measure `L²` orthonormality of polygonal Zernike modes `polyZernikeH (π / p)` on
`regularPolygonDomain p` for `3 ≤ p`. -/
theorem integral_polyZernikeH_mul {p : ℕ} (hp : 3 ≤ p) (j k : ℕ) :
    (1 / Real.pi) * ∫ x in regularPolygonDomain p,
        polyZernikeH (Real.pi / p) j x * polyZernikeH (Real.pi / p) k x =
      if j = k then 1 else 0 := by
  have hfun : (fun x : E2 ↦ polyZernikeH (Real.pi / p) j x * polyZernikeH (Real.pi / p) k x) =
      fun x ↦ polyZernikeK (Real.pi / p) j x * polyZernikeK (Real.pi / p) k x *
        (1 / polyRadial (Real.pi / p) (polarAngle x)) ^ 2 := by
    ext x; simp only [polyZernikeH_apply, polyZernikeK_apply]; ring
  rw [hfun]; exact integral_polyZernikeK_mul hp j k

/-- Area-measure `L²` orthonormality of hexagonal Zernike modes `hexZernikeH` on
`unitHexagonDomain`. -/
theorem integral_hexZernikeH_mul (j k : ℕ) :
    (1 / Real.pi) * ∫ x in unitHexagonDomain, hexZernikeH j x * hexZernikeH k x =
      if j = k then 1 else 0 :=
  integral_polyZernikeH_mul (by decide : 3 ≤ 6) j k

/-- Weighted `L²` orthonormality of hexagonal Zernike modes `hexZernikeK` on
`unitHexagonDomain`. -/
theorem integral_hexZernikeK_mul (j k : ℕ) :
    (1 / Real.pi) * ∫ x in unitHexagonDomain,
        hexZernikeK j x * hexZernikeK k x * (1 / polyRadial (Real.pi / 6) (polarAngle x)) ^ 2 =
      if j = k then 1 else 0 :=
  integral_polyZernikeK_mul (by decide : 3 ≤ 6) j k

private lemma hex_slice_mem_and_polyRadial {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    let z : E2 := !₂[1 / 4, y]
    z ∈ unitHexagonDomain ∧
      polyRadial (Real.pi / 6) (polarAngle z) = 4 * Real.cos (Real.pi / 6) * ‖z‖ ∧
      ‖z‖ ^ 2 = y ^ 2 + 1 / 16 := by
  intro z
  have hnorm_sq : ‖z‖ ^ 2 = y ^ 2 + 1 / 16 := by
    rw [norm_sq_e2]; simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hy0 : 0 < y := hy.1
  have hy8 : y < 1 / 8 := hy.2
  have hnorm_gt : 1 / 4 < ‖z‖ := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 4 by norm_num), ← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hnorm_lt : ‖z‖ < 1 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hsqrt3 : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have h13 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hmem : z ∈ unitHexagonDomain := by
    rw [unitHexagonDomain_def, mem_regularPolygonDomain_iff (by decide : 3 ≤ 6)]
    exact hnorm_lt.le.trans (hsqrt3.trans (polyRadial_hex_bounds _).1)
  have hpa_ioc : polarAngle z ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  have hcos_pos : 0 < Real.cos (polarAngle z) := by
    have hmul : ‖z‖ * Real.cos (polarAngle z) = 1 / 4 := by
      simpa [z] using norm_mul_cos_polarAngle z
    nlinarith [show (0 : ℝ) < ‖z‖ by linarith]
  have hpa_abs : |polarAngle z| < Real.pi / 2 := by
    by_contra hle; push Not at hle
    have hcos_nonpos : Real.cos (polarAngle z) ≤ 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hle
        (by linarith [abs_le.mpr ⟨hpa_ioc.1.le, hpa_ioc.2⟩, Real.pi_pos])
    linarith
  have hpa_icc : polarAngle z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := abs_le.mp hpa_abs.le
  have hsin_eq : Real.sin (polarAngle z) = y / ‖z‖ := by
    have hmul : ‖z‖ * Real.sin (polarAngle z) = y := by simpa [z] using norm_mul_sin_polarAngle z
    field_simp [show ‖z‖ ≠ 0 by linarith]; linarith
  have hpa_lo : -Real.pi / 6 < polarAngle z :=
    Real.strictMonoOn_sin.lt_iff_lt
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hpa_icc |>.mp <| by
        rw [show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six,
          hsin_eq, lt_div_iff₀ (by linarith)]
        nlinarith
  have hpa_hi : polarAngle z < Real.pi / 6 :=
    Real.strictMonoOn_sin.lt_iff_lt
      hpa_icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ |>.mp <| by
        rw [hsin_eq, Real.sin_pi_div_six, div_lt_div_iff₀ (by linarith) two_pos]
        linarith
  have hsec : sectorAngle (Real.pi / 6) (polarAngle z) = polarAngle z := by
    simpa using sectorAngle_eq_sub_of_mem_Ico (α := Real.pi / 6) (θ := polarAngle z) (k := 0)
      (by positivity) (by linarith) (by simpa using hpa_hi)
  have hrad : polyRadial (Real.pi / 6) (polarAngle z) = 4 * Real.cos (Real.pi / 6) * ‖z‖ := by
    rw [polyRadial_def, hsec]
    have hmul : ‖z‖ * Real.cos (polarAngle z) = 1 / 4 := by
      simpa [z] using norm_mul_cos_polarAngle z
    field_simp [hcos_pos.ne']; linarith
  exact ⟨hmem, hrad, hnorm_sq⟩

/-- No bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` agrees with `hexZernikeH 0` on
`unitHexagonDomain`. -/
theorem not_exists_mvPolynomial_eqOn_hexZernikeH_zero :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
      Set.EqOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun i ↦ x i) P)
        (hexZernikeH 0) unitHexagonDomain := by
  refine not_exists_mvPolynomial_eqOn_of_slice (1 / 4) (by norm_num : (0 : ℝ) < 1 / 8)
    (1 / 16) 1 one_ne_zero (fun R ↦ Polynomial.C (Real.sqrt 12) * R)
    (fun y hy ↦ (hex_slice_mem_and_polyRadial hy).1) fun R y hy hRy ↦ ?_
  obtain ⟨_, hrad, hnorm_sq⟩ := hex_slice_mem_and_polyRadial hy
  set z : E2 := !₂[1 / 4, y]
  have hHz : hexZernikeH 0 z = 1 / (4 * Real.cos (Real.pi / 6) * ‖z‖) := by
    rw [hexZernikeH_apply, zernikeDiskSingle_zero, mul_one, hrad]
  have hcos_sq : (4 * Real.cos (Real.pi / 6)) ^ 2 = 12 := by
    rw [Real.cos_pi_div_six]
    calc (4 * (Real.sqrt 3 / 2)) ^ 2 = 4 * Real.sqrt 3 ^ 2 := by ring
      _ = 12 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hne : 4 * Real.cos (Real.pi / 6) * ‖z‖ ≠ 0 :=
    (hrad ▸ polyRadial_pos (by positivity) (by linarith [Real.pi_pos]) _).ne'
  have hznorm : ‖z‖ ≠ 0 := right_ne_zero_of_mul hne
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [hRy, hHz, mul_pow, Real.sq_sqrt (by norm_num), ← hnorm_sq]
  field_simp; rw [← hcos_sq]; ring

/-- No bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` agrees with `hexZernikeK 2` on
`unitHexagonDomain`. -/
theorem not_exists_mvPolynomial_eqOn_hexZernikeK_two :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
      Set.EqOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun i ↦ x i) P)
        (hexZernikeK 2) unitHexagonDomain := by
  refine not_exists_mvPolynomial_eqOn_of_slice (1 / 4) (by norm_num : (0 : ℝ) < 1 / 8)
    (1 / 16) 1 one_ne_zero (fun R ↦ Polynomial.C (Real.sqrt 48) * R)
    (fun y hy ↦ (hex_slice_mem_and_polyRadial hy).1) fun R y hy hRy ↦ ?_
  obtain ⟨_, hrad, hnorm_sq⟩ := hex_slice_mem_and_polyRadial hy
  set z : E2 := !₂[1 / 4, y]
  have hKz : hexZernikeK 2 z = 1 / (8 * Real.cos (Real.pi / 6) * ‖z‖) := by
    rw [hexZernikeK_apply, zernikeDiskSingle_two, polyMapInv_def]
    simp only [PiLp.smul_apply, smul_eq_mul, z, Matrix.cons_val_zero, hrad]; ring
  have hcos_sq : (8 * Real.cos (Real.pi / 6)) ^ 2 = 48 := by
    rw [Real.cos_pi_div_six]
    calc (8 * (Real.sqrt 3 / 2)) ^ 2 = 16 * Real.sqrt 3 ^ 2 := by ring
      _ = 48 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hne : 8 * Real.cos (Real.pi / 6) * ‖z‖ ≠ 0 := by
    have hpos : 0 < 4 * Real.cos (Real.pi / 6) * ‖z‖ :=
      hrad ▸ polyRadial_pos (by positivity) (by linarith [Real.pi_pos]) (polarAngle z)
    linarith
  have hznorm : ‖z‖ ≠ 0 := right_ne_zero_of_mul hne
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [hRy, hKz, mul_pow, Real.sq_sqrt (by norm_num), ← hnorm_sq]
  field_simp; rw [← hcos_sq]; ring

end PolygonAndHexagon

/-! ### Section 3: Elliptical Zernike Basis -/

section Ellipse

/-- Elliptical Zernike basis function `E_j(x, y) = (1 / √(AB)) Z_j(x / A, y / B)`. -/
@[expose] noncomputable def ellipseZernikeE
    (A B : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / Real.sqrt (A * B)) * zernikeDiskSingle j (ellipseMapInv A B x)

/-- Unapplied definitional identity for `ellipseZernikeE`. -/
theorem ellipseZernikeE_def (A B : ℝ) (j : ℕ) :
    ellipseZernikeE A B j =
      fun x ↦ (1 / Real.sqrt (A * B)) * zernikeDiskSingle j (ellipseMapInv A B x) := rfl

/-- Pointwise evaluation formula for `ellipseZernikeE`. -/
@[simp, grind =]
theorem ellipseZernikeE_apply (A B : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseZernikeE A B j x =
      (1 / Real.sqrt (A * B)) * zernikeDiskSingle j (ellipseMapInv A B x) := rfl

/-- Explicit bivariate polynomial `E_j(X_0, X_1) ∈ ℝ[X_0, X_1]` representing `ellipseZernikeE A B j`
on `ℝ²`. -/
@[expose] noncomputable def ellipseZernikeMvPoly (A B : ℝ) (j : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / Real.sqrt (A * B)) *
    MvPolynomial.aeval
      (fun i : Fin 2 ↦ MvPolynomial.C (if i = 0 then 1 / A else 1 / B) * MvPolynomial.X i)
      (zernikeMvPoly j)

/-- Definitional formula for `ellipseZernikeMvPoly`. -/
theorem ellipseZernikeMvPoly_def (A B : ℝ) (j : ℕ) :
    ellipseZernikeMvPoly A B j =
      MvPolynomial.C (1 / Real.sqrt (A * B)) *
        MvPolynomial.aeval
          (fun i : Fin 2 ↦ MvPolynomial.C (if i = 0 then 1 / A else 1 / B) * MvPolynomial.X i)
          (zernikeMvPoly j) := rfl

/-- Pointwise agreement between `ellipseZernikeMvPoly A B j` and `ellipseZernikeE A B j` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem eval_ellipseZernikeMvPoly (A B : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (fun i ↦ x i) (ellipseZernikeMvPoly A B j) = ellipseZernikeE A B j x := by
  have hev : ∀ (g : Fin 2 → MvPolynomial (Fin 2) ℝ) (p : MvPolynomial (Fin 2) ℝ),
      MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.aeval g p) =
        MvPolynomial.eval (fun i ↦ MvPolynomial.eval (fun k ↦ x k) (g i)) p := fun g p ↦ by
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    simp [MvPolynomial.monomial_eq, MvPolynomial.algHom_C]
  rw [ellipseZernikeMvPoly_def, map_mul, MvPolynomial.eval_C, hev,
    ellipseZernikeE_apply, ← eval_zernikeMvPoly]
  congr 1
  refine congrArg (fun f ↦ MvPolynomial.eval f (zernikeMvPoly j)) ?_
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

/-- Total degree bound `(ellipseZernikeMvPoly A B j).totalDegree ≤ (zernikeDoubleIndex j).1`. -/
theorem totalDegree_ellipseZernikeMvPoly_le (A B : ℝ) (j : ℕ) :
    (ellipseZernikeMvPoly A B j).totalDegree ≤ (zernikeDoubleIndex j).1 := by
  set g : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    fun i ↦ MvPolynomial.C (if i = 0 then 1 / A else 1 / B) * MvPolynomial.X i
  have hg : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦ (MvPolynomial.totalDegree_mul _ _).trans <| by
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have haeval : (MvPolynomial.aeval g (zernikeMvPoly j)).totalDegree ≤
      (zernikeMvPoly j).totalDegree := by
    conv_lhs => rw [(zernikeMvPoly j).as_sum]
    rw [map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C, map_finsuppProd]
    simp only [map_pow, MvPolynomial.aeval_X]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, ((g i) ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i * (g i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow (g i) (m i)
      _ ≤ ∑ i ∈ m.support, m i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg i)
      _ = m.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
      _ ≤ (zernikeMvPoly j).totalDegree := MvPolynomial.le_totalDegree hm
  rw [ellipseZernikeMvPoly_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact haeval.trans (totalDegree_zernikeMvPoly_le j)

/-- Membership of `ellipseZernikeMvPoly A B j` in `MvPolynomial.restrictTotalDegree (Fin 2) ℝ n`
for `j < zernikeCount n`. -/
theorem mem_restrictTotalDegree_ellipseZernikeMvPoly (A B : ℝ) {n j : ℕ}
    (hj : j < zernikeCount n) :
    ellipseZernikeMvPoly A B j ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ n :=
  (MvPolynomial.mem_restrictTotalDegree (Fin 2) n (ellipseZernikeMvPoly A B j)).mpr
    ((totalDegree_ellipseZernikeMvPoly_le A B j).trans ((zernikeDoubleIndex_fst_le_iff n j).mpr hj))

/-- Area-measure `L²` orthonormality of elliptical Zernike polynomials on `ellipseDomain A B`
for `0 < A` and `0 < B`. -/
theorem integral_ellipseZernikeE_mul {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (j k : ℕ) :
    (1 / Real.pi) * ∫ x in ellipseDomain A B,
        ellipseZernikeE A B j x * ellipseZernikeE A B k x =
      if j = k then 1 else 0 := by
  have hV : MeasurableSet (ellipseDomain A B) := by
    rw [ellipseDomain_def]
    exact (isClosed_Iic.preimage
      (by fun_prop : Continuous fun x : E2 ↦ (x 0 / A) ^ 2 + (x 1 / B) ^ 2)).measurableSet
  have hφ' : ∀ x ∈ ellipseDomain A B,
      HasFDerivWithinAt (ellipseMapInv A B) (fderiv ℝ (ellipseMapInv A B) x)
        (ellipseDomain A B) x :=
    fun x _ ↦ (differentiableAt_ellipseMapInv A B x).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (ellipseMapInv A B) (ellipseDomain A B) := fun x _ y _ hxy ↦ by
    simpa [ellipseMap_ellipseMapInv hA hB] using congrArg (ellipseMap A B) hxy
  have himg : volume (symmDiff (ellipseMapInv A B '' ellipseDomain A B) (Metric.closedBall 0 1)) =
      0 := by
    rw [image_eq_of_bijOn (bijOn_ellipseMap_ellipseDomain hA hB) (ellipseMapInv_ellipseMap hA hB),
      symmDiff_self]
    simp
  have hq : ∀ x ∈ ellipseDomain A B,
      (1 / Real.sqrt (A * B)) ^ 2 = |(fderiv ℝ (ellipseMapInv A B) x : E2 →ₗ[ℝ] E2).det| :=
    fun x _ ↦ by
      have hAB : 0 < A * B := mul_pos hA hB
      rw [det_fderiv_ellipseMapInv hA hB x, abs_of_pos (one_div_pos.mpr hAB), one_div_pow,
        Real.sq_sqrt hAB.le]
  have hfun : (fun x : E2 ↦ ellipseZernikeE A B j x * ellipseZernikeE A B k x) =
      fun x ↦ weightedTransplantedZernike (fun _ ↦ 1 / Real.sqrt (A * B))
        (ellipseMapInv A B) j x *
        weightedTransplantedZernike (fun _ ↦ 1 / Real.sqrt (A * B))
        (ellipseMapInv A B) k x := by
    ext x; simp only [ellipseZernikeE_apply, weightedTransplantedZernike_apply]
  rw [hfun]
  exact integral_weightedTransplantedZernike_mul hV hφ' hinj himg
    volume_symmDiff_closedBall_ball hq j k

/-- Linear independence over `ℝ` of the elliptical Zernike polynomials `ellipseZernikeE A B`
for `0 < A` and `0 < B`. -/
theorem linearIndependent_ellipseZernikeE {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    LinearIndependent ℝ (ellipseZernikeE A B) := by
  rw [linearIndependent_iff']
  intro s c hsum k hk
  have hcomp : IsCompact (ellipseDomain A B) := by
    rw [← (bijOn_ellipseMap_ellipseDomain hA hB).image_eq]
    exact (isCompact_closedBall 0 1).image (continuous_ellipseMap A B)
  have hint : ∀ j ∈ s, IntegrableOn
      (fun x : E2 ↦ c j * (ellipseZernikeE A B j x * ellipseZernikeE A B k x))
      (ellipseDomain A B) volume := fun j _ ↦ by
    have hcont : Continuous (fun x : E2 ↦ ellipseZernikeE A B j x * ellipseZernikeE A B k x) := by
      simp only [ellipseZernikeE_def]
      exact (continuous_const.mul
        ((continuous_zernikeDiskSingle j).comp (continuous_ellipseMapInv A B))).mul
        (continuous_const.mul
          ((continuous_zernikeDiskSingle k).comp (continuous_ellipseMapInv A B)))
    exact (hcont.continuousOn.integrableOn_compact hcomp).const_mul (c j)
  have hzero : (1 / Real.pi) * ∫ x in ellipseDomain A B,
      ∑ j ∈ s, c j * (ellipseZernikeE A B j x * ellipseZernikeE A B k x) = 0 := by
    have hfun : (fun x : E2 ↦ ∑ j ∈ s, c j * (ellipseZernikeE A B j x * ellipseZernikeE A B k x)) =
        0 := by
      ext x
      have hx := congrArg (fun f : E2 → ℝ ↦ f x) hsum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      calc ∑ j ∈ s, c j * (ellipseZernikeE A B j x * ellipseZernikeE A B k x)
          = (∑ j ∈ s, c j * ellipseZernikeE A B j x) * ellipseZernikeE A B k x := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hx, zero_mul]
    rw [hfun]; simp
  rw [integral_finsetSum s hint, Finset.mul_sum] at hzero
  have hdiag : ∑ j ∈ s, (1 / Real.pi) * ∫ x in ellipseDomain A B,
      c j * (ellipseZernikeE A B j x * ellipseZernikeE A B k x) =
      ∑ j ∈ s, c j * (if j = k then 1 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, mul_left_comm, integral_ellipseZernikeE_mul hA hB]
  rw [hdiag, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
    (fun hnk ↦ absurd hk hnk)] at hzero
  simpa using hzero

/-- Basis of `MvPolynomial.restrictTotalDegree (Fin 2) ℝ n` formed by the first
`N = (n + 1)(n + 2) / 2` elliptical Zernike polynomials for `0 < A` and `0 < B`. -/
noncomputable def ellipseZernikeMvPolyBasis
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (n : ℕ) :
    Module.Basis (Fin (zernikeCount n)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun k : Fin (zernikeCount n) ↦
      (⟨ellipseZernikeMvPoly A B k.1, mem_restrictTotalDegree_ellipseZernikeMvPoly A B k.2⟩ :
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ n))
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hsum k
      have hpoly : ∑ j : Fin (zernikeCount n), c j • ellipseZernikeMvPoly A B j.1 = 0 := by
        simpa using congrArg Subtype.val hsum
      have hell : ∑ j : Fin (zernikeCount n), c j • ellipseZernikeE A B j.1 = 0 := by
        ext x
        have hx := congrArg (MvPolynomial.eval (fun i ↦ x i)) hpoly
        simpa [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          eval_ellipseZernikeMvPoly] using hx
      have hli := (linearIndependent_ellipseZernikeE hA hB).comp
        (Fin.val : Fin (zernikeCount n) → ℕ) Fin.val_injective
      exact (Fintype.linearIndependent_iff.mp hli) c hell k)
    (by rw [Fintype.card_fin, finrank_restrictTotalDegree_fin_two n])

/-- Evaluation of `ellipseZernikeMvPolyBasis` at `k : Fin (zernikeCount n)`. -/
@[simp, grind =]
theorem ellipseZernikeMvPolyBasis_apply
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (n : ℕ) (k : Fin (zernikeCount n)) :
    ellipseZernikeMvPolyBasis hA hB n k =
      ⟨ellipseZernikeMvPoly A B k.1, mem_restrictTotalDegree_ellipseZernikeMvPoly A B k.2⟩ := by
  rw [ellipseZernikeMvPolyBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Coercion of `ellipseZernikeMvPolyBasis hA hB n k` to `MvPolynomial (Fin 2) ℝ` equals
`ellipseZernikeMvPoly A B k.1`. -/
theorem coe_ellipseZernikeMvPolyBasis
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (n : ℕ) (k : Fin (zernikeCount n)) :
    ((ellipseZernikeMvPolyBasis hA hB n k : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) :
        MvPolynomial (Fin 2) ℝ) =
      ellipseZernikeMvPoly A B k.1 := by
  simp

end Ellipse

/-! ### Section 4: Annular Zernike Bases -/

section Annulus

/-- Area-orthonormalizing annular weight
`√((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2))`. -/
@[expose] noncomputable def annulusWeight (a A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2))

/-- Unapplied definitional identity for `annulusWeight`. -/
theorem annulusWeight_def (a A : ℝ) :
    annulusWeight a A =
      fun x ↦ Real.sqrt ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2)) := rfl

/-- Pointwise evaluation formula for `annulusWeight`. -/
@[simp, grind =]
theorem annulusWeight_apply (a A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    annulusWeight a A x = Real.sqrt ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2)) := rfl

/-- Area-orthonormal annular Zernike basis function
`O_j(x) = annulusWeight a A x * Z_j(φ_ann⁻¹(x))`. -/
@[expose] noncomputable def annulusZernikeO
    (a A : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  annulusWeight a A x * zernikeDiskSingle j (annulusMapInv a A x)

/-- Unapplied definitional identity for `annulusZernikeO`. -/
theorem annulusZernikeO_def (a A : ℝ) (j : ℕ) :
    annulusZernikeO a A j =
      fun x ↦ annulusWeight a A x * zernikeDiskSingle j (annulusMapInv a A x) := rfl

/-- Pointwise evaluation formula for `annulusZernikeO`. -/
@[simp, grind =]
theorem annulusZernikeO_apply (a A : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    annulusZernikeO a A j x =
      Real.sqrt ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2)) *
        zernikeDiskSingle j (annulusMapInv a A x) := rfl

/-- Product form relating `annulusZernikeO` and `annulusWeight`. -/
theorem annulusZernikeO_eq_weight_mul (a A : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    annulusZernikeO a A j x = annulusWeight a A x * zernikeDiskSingle j (annulusMapInv a A x) := rfl

/-- Jacobian-weighted annular Zernike basis function `C_j(x) = Z_j(φ_ann⁻¹(x))`. -/
@[expose] noncomputable def annulusZernikeC
    (a A : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikeDiskSingle j (annulusMapInv a A x)

/-- Unapplied definitional identity for `annulusZernikeC`. -/
theorem annulusZernikeC_def (a A : ℝ) (j : ℕ) :
    annulusZernikeC a A j = fun x ↦ zernikeDiskSingle j (annulusMapInv a A x) := rfl

/-- Pointwise evaluation formula for `annulusZernikeC`. -/
@[simp, grind =]
theorem annulusZernikeC_apply (a A : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    annulusZernikeC a A j x = zernikeDiskSingle j (annulusMapInv a A x) := rfl

private lemma annulusMapInv_polarCoord_ratio {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    {ρ : ℝ} (hρ : a ≤ ρ) (θ : ℝ) :
    annulusMapInv a A !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      !₂[((ρ - (a / A) * A) / (A * (1 - a / A))) * Real.cos θ,
         ((ρ - (a / A) * A) / (A * (1 - a / A))) * Real.sin θ] := by
  have hA_pos : 0 < A := ha.trans_lt haA
  have hAa : A - a ≠ 0 := sub_ne_zero.mpr haA.ne'
  rcases hρ.eq_or_lt with rfl | hlt
  · rw [show (a - (a / A) * A) / (A * (1 - a / A)) = 0 by field_simp [hA_pos.ne']; ring]
    simp only [zero_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_mul]
      rw [show (!₂[(0 : ℝ), (0 : ℝ)] : E2) = 0 by ext i; fin_cases i <;> simp, annulusMapInv_zero]
    · set x : E2 := !₂[a * Real.cos θ, a * Real.sin θ]
      have hnorm : ‖x‖ = a := norm_polar_e2 ha_pos.le θ
      have hx0 : x ≠ 0 := fun h ↦ ha_pos.ne' (by simpa [h] using hnorm.symm)
      rw [annulusMapInv_of_ne_zero a A hx0, hnorm, sub_self, zero_div, zero_smul]
      ext i; fin_cases i <;> simp
  · have hρ_pos : 0 < ρ := ha.trans_lt hlt
    set x : E2 := !₂[ρ * Real.cos θ, ρ * Real.sin θ]
    have hnorm : ‖x‖ = ρ := norm_polar_e2 hρ_pos.le θ
    have hx0 : x ≠ 0 := fun h ↦ hρ_pos.ne' (by simpa [h] using hnorm.symm)
    rw [annulusMapInv_of_ne_zero a A hx0, hnorm]
    ext i; fin_cases i <;> dsimp [x] <;> field_simp [hA_pos.ne', hAa, hρ_pos.ne']

/-- Polar-coordinate formula for `annulusZernikeC`. -/
theorem annulusZernikeC_polarCoord {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    (j : ℕ) {ρ : ℝ} (hρ : a ≤ ρ) (θ : ℝ) :
    annulusZernikeC a A j !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      zernikeDiskSingle j
        !₂[((ρ - (a / A) * A) / (A * (1 - a / A))) * Real.cos θ,
           ((ρ - (a / A) * A) / (A * (1 - a / A))) * Real.sin θ] := by
  rw [annulusZernikeC_apply, annulusMapInv_polarCoord_ratio ha haA hρ θ]

/-- Polar-coordinate formula for `annulusZernikeO`. -/
theorem annulusZernikeO_polarCoord {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    (j : ℕ) {ρ : ℝ} (hρ : a ≤ ρ) (θ : ℝ) :
    annulusZernikeO a A j !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      Real.sqrt ((ρ - (a / A) * A) / (ρ * A ^ 2 * (1 - a / A) ^ 2)) *
        zernikeDiskSingle j
          !₂[((ρ - (a / A) * A) / (A * (1 - a / A))) * Real.cos θ,
             ((ρ - (a / A) * A) / (A * (1 - a / A))) * Real.sin θ] := by
  rw [annulusZernikeO_apply, norm_polar_e2 (ha.trans hρ) θ,
    annulusMapInv_polarCoord_ratio ha haA hρ θ]

/-- Polar-mode evaluation of `annulusZernikeC` on the open annulus `a < ρ` and
`θ ∈ (-π, π]`. -/
theorem annulusZernikeC_polarCoord_eq_zernikePolarSingle
    {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) (j : ℕ)
    {ρ θ : ℝ} (hρ : a < ρ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    annulusZernikeC a A j !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      zernikePolarSingle j ((ρ - (a / A) * A) / (A * (1 - a / A))) θ := by
  have hA_pos : 0 < A := ha.trans_lt haA
  have hr_pos : 0 < (ρ - (a / A) * A) / (A * (1 - a / A)) := by
    have hnum : 0 < ρ - (a / A) * A := by rw [div_mul_cancel₀ _ hA_pos.ne']; linarith
    have hden : 0 < A * (1 - a / A) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hA_pos.ne']; linarith
    exact div_pos hnum hden
  rw [annulusZernikeC_polarCoord ha haA j hρ.le θ]
  exact zernikeDiskSingle_polarCoord j hr_pos hθ

/-- Polar-mode evaluation of `annulusZernikeO` on the open annulus `a < ρ` and
`θ ∈ (-π, π]`. -/
theorem annulusZernikeO_polarCoord_eq_zernikePolarSingle
    {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) (j : ℕ)
    {ρ θ : ℝ} (hρ : a < ρ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    annulusZernikeO a A j !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      Real.sqrt ((ρ - (a / A) * A) / (ρ * A ^ 2 * (1 - a / A) ^ 2)) *
        zernikePolarSingle j ((ρ - (a / A) * A) / (A * (1 - a / A))) θ := by
  rw [annulusZernikeO_eq_weight_mul, annulusWeight_apply, norm_polar_e2 (ha.trans hρ.le) θ,
    ← annulusZernikeC_apply, annulusZernikeC_polarCoord_eq_zernikePolarSingle ha haA j hρ hθ]

/-- Jacobian-weighted `L²` orthonormality of annular Zernike modes `annulusZernikeC` on
`annulusDomain a A` for `0 ≤ a < A`. -/
theorem integral_annulusZernikeC_mul {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) (j k : ℕ) :
    (1 / Real.pi) * ∫ x in annulusDomain a A,
        annulusZernikeC a A j x * annulusZernikeC a A k x *
          ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2)) =
      if j = k then 1 else 0 := by
  set V : Set E2 := {x : E2 | a < ‖x‖ ∧ ‖x‖ < A}
  have hV : MeasurableSet V :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hV_ae : annulusDomain a A =ᵐ[volume] V := by
    rw [← MeasureTheory.measure_symmDiff_eq_zero_iff, symmDiff_def]
    have hVsub : V \ annulusDomain a A = ∅ :=
      Set.sdiff_eq_empty.mpr fun x hx ↦ by
        dsimp only [V, Set.mem_ofPred_eq] at hx
        exact ⟨hx.1.le, hx.2.le⟩
    rw [hVsub, Set.union_empty]
    have hsub : annulusDomain a A \ V ⊆ Metric.sphere (0 : E2) a ∪ Metric.sphere 0 A := by
      intro x ⟨hxA, hxV⟩
      rw [mem_annulusDomain_iff] at hxA
      by_cases hax : a < ‖x‖
      · exact Or.inr (by simp [le_antisymm hxA.2 (not_lt.mp fun hlt ↦ hxV ⟨hax, hlt⟩)])
      · exact Or.inl (by simp [le_antisymm (not_lt.mp hax) hxA.1])
    exact measure_mono_null hsub
      (measure_union_null (Measure.addHaar_sphere volume 0 a) (Measure.addHaar_sphere volume 0 A))
  have hφ' : ∀ x ∈ V, HasFDerivWithinAt (annulusMapInv a A) (fderiv ℝ (annulusMapInv a A) x) V x :=
    fun x hx ↦ (differentiableAt_annulusMapInv ha haA hx.1).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (annulusMapInv a A) V := fun x hx y hy hxy ↦ by
    simpa [annulusMap_annulusMapInv ha haA hx.1, annulusMap_annulusMapInv ha haA hy.1] using
      congrArg (annulusMap a A) hxy
  have himg : volume (symmDiff (annulusMapInv a A '' V) (Metric.ball (0 : E2) 1 \ {0})) = 0 := by
    rw [image_eq_of_bijOn (bijOn_annulusMap_openAnnulus ha haA) (annulusMapInv_annulusMap ha haA),
      symmDiff_self]
    simp
  have hdet : Set.EqOn
      (fun x : E2 ↦ annulusZernikeC a A j x * annulusZernikeC a A k x *
        ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2)))
      (fun x : E2 ↦ transplantedZernike (annulusMapInv a A) j x *
        transplantedZernike (annulusMapInv a A) k x *
        |(fderiv ℝ (annulusMapInv a A) x : E2 →ₗ[ℝ] E2).det|) V := fun x hx ↦ by
    dsimp only
    have hnonneg : 0 ≤ (fderiv ℝ (annulusMapInv a A) x : E2 →ₗ[ℝ] E2).det := by
      rw [det_fderiv_annulusMapInv ha haA hx.1]
      exact div_nonneg (sub_nonneg.mpr hx.1.le) (mul_nonneg (norm_nonneg x) (sq_nonneg (A - a)))
    rw [abs_of_nonneg hnonneg, det_fderiv_annulusMapInv_ratio ha haA hx.1]
    rfl
  rw [MeasureTheory.setIntegral_congr_set hV_ae, MeasureTheory.setIntegral_congr_fun hV hdet]
  exact integral_transplantedZernike_mul hV hφ' hinj himg
    (volume_symmDiff_sdiff_self (Metric.ball (0 : E2) 1) (measure_singleton 0)) j k

/-- Area-measure `L²` orthonormality of annular Zernike modes `annulusZernikeO` on
`annulusDomain a A` for `0 ≤ a < A`. -/
theorem integral_annulusZernikeO_mul {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) (j k : ℕ) :
    (1 / Real.pi) * ∫ x in annulusDomain a A,
        annulusZernikeO a A j x * annulusZernikeO a A k x =
      if j = k then 1 else 0 := by
  have hA_pos : 0 < A := ha.trans_lt haA
  have hcon : Set.EqOn
      (fun x : E2 ↦ annulusZernikeO a A j x * annulusZernikeO a A k x)
      (fun x : E2 ↦ annulusZernikeC a A j x * annulusZernikeC a A k x *
        ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2))) (annulusDomain a A) :=
    fun x hx ↦ by
      dsimp only
      have hnonneg : 0 ≤ (‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2) := by
        have hnum : 0 ≤ ‖x‖ - (a / A) * A := by
          rw [div_mul_cancel₀ _ hA_pos.ne']; exact sub_nonneg.mpr hx.1
        exact div_nonneg hnum (mul_nonneg (mul_nonneg (norm_nonneg x) (sq_nonneg A)) (sq_nonneg _))
      simp only [annulusZernikeO_apply, annulusZernikeC_apply]
      calc (Real.sqrt ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2)) *
              zernikeDiskSingle j (annulusMapInv a A x)) *
            (Real.sqrt ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2)) *
              zernikeDiskSingle k (annulusMapInv a A x))
          = zernikeDiskSingle j (annulusMapInv a A x) * zernikeDiskSingle k (annulusMapInv a A x) *
              (Real.sqrt ((‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2))) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hnonneg]
  have hmeas : MeasurableSet (annulusDomain a A) := by
    rw [annulusDomain_def]
    exact ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  rw [MeasureTheory.setIntegral_congr_fun hmeas hcon]
  exact integral_annulusZernikeC_mul ha haA j k

private lemma annulus_slice_mem {a A : ℝ} (ha : 0 < a) (haA : a < A) :
    let x₀ : ℝ := (a + A) / 2
    let δ : ℝ := Real.sqrt (A ^ 2 - x₀ ^ 2)
    0 < δ ∧ ∀ y ∈ Set.Ioo 0 δ,
      (!₂[x₀, y] : E2) ∈ annulusDomain a A ∧ a < ‖(!₂[x₀, y] : E2)‖ ∧
        ‖(!₂[x₀, y] : E2)‖ ^ 2 = y ^ 2 + x₀ ^ 2 := by
  intro x₀ δ
  have hdiff_pos : 0 < A ^ 2 - x₀ ^ 2 := by dsimp [x₀]; nlinarith
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdiff_pos
  refine ⟨hδ_pos, fun y hy ↦ ?_⟩
  set z : E2 := !₂[x₀, y]
  have hnorm_sq : ‖z‖ ^ 2 = y ^ 2 + x₀ ^ 2 := by
    rw [norm_sq_e2]; simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hy_lt_sq : y ^ 2 < A ^ 2 - x₀ ^ 2 := by
    have h1 : y ^ 2 < δ ^ 2 := (sq_lt_sq₀ hy.1.le hδ_pos.le).mpr hy.2
    rwa [Real.sq_sqrt hdiff_pos.le] at h1
  have hx₀_gt : a < x₀ := by dsimp [x₀]; linarith
  have hnorm_gt : a < ‖z‖ := by
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith [hy.1])
  have hnorm_lt : ‖z‖ < A := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (ha.trans haA).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  exact ⟨⟨hnorm_gt.le, hnorm_lt.le⟩, hnorm_gt, hnorm_sq⟩

/-- For `0 < a < A`, no bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` agrees with
`annulusZernikeC a A 2` on `annulusDomain a A`. -/
theorem not_exists_mvPolynomial_eqOn_annulusZernikeC_two {a A : ℝ} (ha : 0 < a) (haA : a < A) :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
      Set.EqOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun i ↦ x i) P)
        (annulusZernikeC a A 2) (annulusDomain a A) := by
  set x₀ : ℝ := (a + A) / 2
  obtain ⟨hδ_pos, hslice⟩ := annulus_slice_mem ha haA
  set c : ℝ := 2 * x₀ / (A - a)
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith
  have hAa_pos : 0 < A - a := sub_pos.mpr haA
  have hca_ne : (c * a) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_pos (div_pos (mul_pos two_pos hx₀_pos) hAa_pos) ha).ne'
  refine not_exists_mvPolynomial_eqOn_of_slice x₀ hδ_pos (x₀ ^ 2) ((c * a) ^ 2) hca_ne
    (fun R ↦ Polynomial.C c - R) (fun y hy ↦ (hslice y hy).1) fun R y hy hRy ↦ ?_
  obtain ⟨_, haz, hnorm_sq⟩ := hslice y hy
  set z : E2 := !₂[x₀, y]
  have hz_pos : 0 < ‖z‖ := ha.trans haz
  have hCz : annulusZernikeC a A 2 z = c - (c * a) / ‖z‖ := by
    rw [annulusZernikeC_apply, zernikeDiskSingle_two,
      annulusMapInv_of_ne_zero a A (norm_ne_zero_iff.mp hz_pos.ne')]
    simp only [PiLp.smul_apply, smul_eq_mul, show z 0 = x₀ from rfl, c]
    field_simp [hAa_pos.ne', hz_pos.ne']
  simp only [Polynomial.eval_sub, Polynomial.eval_C]
  rw [hRy, hCz]
  field_simp [hz_pos.ne']; rw [← hnorm_sq]; ring

/-- For `0 < a < A`, no bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` agrees with
`annulusZernikeO a A 0` on `annulusDomain a A`. -/
theorem not_exists_mvPolynomial_eqOn_annulusZernikeO_zero {a A : ℝ} (ha : 0 < a) (haA : a < A) :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
      Set.EqOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun i ↦ x i) P)
        (annulusZernikeO a A 0) (annulusDomain a A) := by
  set x₀ : ℝ := (a + A) / 2
  obtain ⟨hδ_pos, hslice⟩ := annulus_slice_mem ha haA
  have hA_pos : 0 < A := ha.trans haA
  have hAa_pos : 0 < A - a := sub_pos.mpr haA
  refine not_exists_mvPolynomial_eqOn_of_slice x₀ hδ_pos (x₀ ^ 2) (a ^ 2) (pow_ne_zero 2 ha.ne')
    (fun R ↦ Polynomial.C ((A - a) ^ 2) * R ^ 2 - 1)
    (fun y hy ↦ (hslice y hy).1) fun R y hy hRy ↦ ?_
  obtain ⟨_, haz, hnorm_sq⟩ := hslice y hy
  set z : E2 := !₂[x₀, y]
  have hz_pos : 0 < ‖z‖ := ha.trans haz
  have hrat : (‖z‖ - (a / A) * A) / (‖z‖ * A ^ 2 * (1 - a / A) ^ 2) =
      (‖z‖ - a) / (‖z‖ * (A - a) ^ 2) := by field_simp [hA_pos.ne']
  have hnonneg : 0 ≤ (‖z‖ - a) / (‖z‖ * (A - a) ^ 2) :=
    div_nonneg (sub_nonneg.mpr haz.le) (mul_nonneg hz_pos.le (sq_nonneg _))
  have hOz_sq : (R.eval y) ^ 2 = (‖z‖ - a) / (‖z‖ * (A - a) ^ 2) := by
    rw [hRy, annulusZernikeO_apply, zernikeDiskSingle_zero, mul_one, hrat, Real.sq_sqrt hnonneg]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_one]
  rw [hOz_sq]
  field_simp [hz_pos.ne', hAa_pos.ne']; rw [← hnorm_sq]; ring

end Annulus

end Papers.arxiv_2504_04442
