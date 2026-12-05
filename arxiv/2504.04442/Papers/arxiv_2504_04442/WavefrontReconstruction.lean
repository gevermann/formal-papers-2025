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

public import Papers.arxiv_2504_04442.DiskSampling
public import Papers.arxiv_2504_04442.TransformedBases
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multi-Facet Hexagonal Wavefront Reconstruction and RRMSE Analysis

Formalizes the truncated Kolmogorov atmospheric turbulence wavefront model, multi-facet hexagonal
apertures with translated local Zernike-like basis functions, zonal critical-sampling
interpolation on disjoint hexagonal facets (including `K = 36` segmented apertures with Optimal
Concentric Sampling and Carnicer–Godés nodes), and the Relative Root Mean Square Error (RRMSE).

## Main declarations

* **Kolmogorov wavefront (`\eqref{eq:kolmo}`)**: `kolmogorovWavefront`,
  `kolmogorovWavefrontPolar`, `kolmogorovWavefront_polarCoord`, `continuous_kolmogorovWavefront`,
  `kolmogorovWavefrontMvPoly`, `kolmogorovWavefrontMvPoly_mem_restrictTotalDegree`,
  `kolmogorovWavefront_eq_eval_mvPoly`, `exists_mvPolynomial_kolmogorovWavefront`.
* **Multi-facet hexagonal aperture**: `shiftedHexagon`, `mem_shiftedHexagon_iff`,
  `center_mem_shiftedHexagon`, `disjoint_shiftedHexagon_of_two_lt_dist`, `multiHexAperture`,
  `shiftedFacetBasis`, `shiftedHexZernikeK`, `shiftedHexZernikeH`,
  `integral_shiftedHexZernikeH_mul`, `integral_shiftedHexZernikeK_mul`,
  `integral_multiHexAperture_shiftedHexZernikeH_mul`.
* **Zonal critical-sampling interpolation**: `facetHexNodes`, `facetHexNodes_mem_shiftedHexagon`,
  `zonalWavefrontApprox`, `zonalWavefrontApprox_facetHexNodes`,
  `existsUnique_zonalWavefrontApprox_hexK`, `existsUnique_zonalWavefrontApprox_hexH`, and OCS /
  Carnicer–Godés / `K = 36` specializations (`*_ocs`, `*_carnicer`, `*_ocs_36`).
* **Relative Root Mean Square Error (eq. (16))**: `relativeRMSE`, `relativeRMSE_nonneg`,
  `relativeRMSE_self`, `relativeRMSE_eq_norm_div_norm`, `relativeRMSE_eq_zero_iff`,
  `relativeRMSE_smul`, `relativeRMSE_sub_abs_le`, `relativeRMSE_triangle_le`.

## Source correspondence

* `template.tex` (`arXiv:2504.04442v1`, Section 6): eq.
  `\eqref{eq:kolmo}`, shifted basis functions `Q_j^{(k)}(x, y) := Q_j(x - x_k, y - y_k) χ_k(x, y)`
  over multi-hexagon apertures (`K = 36`), zonal critical-sampling interpolation, and eq. `(16)`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Metric Set
open scoped Matrix Real

namespace Papers.arxiv_2504_04442

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_polar_e2 {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : E2)‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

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

private lemma measurableSet_unitHexagonDomain : MeasurableSet unitHexagonDomain := by
  rw [unitHexagonDomain_def, regularPolygonDomain_def]
  exact (Polygon.regular 6 0 1 (Real.pi / 6)).isCompact_hull.isClosed.measurableSet

/-! ### 1. Kolmogorov Atmospheric Turbulence Wavefront Model -/

section KolmogorovWavefront

/-- Truncated 14-mode Kolmogorov wavefront `f(x) = ∑_{j=0}^{13} a_j Z_j(x)` on `ℝ²`. -/
noncomputable def kolmogorovWavefront (a : Fin 14 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 14, a j * zernikeDiskSingle j.1 x
/-- Definitional formula for `kolmogorovWavefront`. -/
theorem kolmogorovWavefront_def (a : Fin 14 → ℝ) :
    kolmogorovWavefront a = fun x ↦ ∑ j : Fin 14, a j * zernikeDiskSingle j.1 x := by rfl
/-- Pointwise evaluation formula for `kolmogorovWavefront`. -/
@[simp, grind =]
theorem kolmogorovWavefront_apply (a : Fin 14 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovWavefront a x = ∑ j : Fin 14, a j * zernikeDiskSingle j.1 x := by rfl
/-- Polar form `f(ρ, θ) = ∑_{j=0}^{13} a_j Z_j(ρ, θ)` of the 14-mode Kolmogorov wavefront. -/
noncomputable def kolmogorovWavefrontPolar (a : Fin 14 → ℝ) (ρ θ : ℝ) : ℝ :=
  ∑ j : Fin 14, a j * zernikePolarSingle j.1 ρ θ
/-- Definitional formula for `kolmogorovWavefrontPolar`. -/
theorem kolmogorovWavefrontPolar_def (a : Fin 14 → ℝ) :
    kolmogorovWavefrontPolar a = fun ρ θ ↦ ∑ j : Fin 14, a j * zernikePolarSingle j.1 ρ θ := by rfl
/-- Pointwise evaluation formula for `kolmogorovWavefrontPolar`. -/
@[simp, grind =]
theorem kolmogorovWavefrontPolar_apply (a : Fin 14 → ℝ) (ρ θ : ℝ) :
    kolmogorovWavefrontPolar a ρ θ = ∑ j : Fin 14, a j * zernikePolarSingle j.1 ρ θ := by rfl
/-- Polar-Cartesian identity for `kolmogorovWavefront` when `0 < ρ` and `θ ∈ (-π, π]`. -/
theorem kolmogorovWavefront_polarCoord (a : Fin 14 → ℝ) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    kolmogorovWavefront a !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      kolmogorovWavefrontPolar a ρ θ := by
  simp only [kolmogorovWavefront_apply, kolmogorovWavefrontPolar_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [zernikeDiskSingle_polarCoord j.1 hρ hθ]
/-- Global continuity of `kolmogorovWavefront a` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem continuous_kolmogorovWavefront (a : Fin 14 → ℝ) : Continuous (kolmogorovWavefront a) := by
  rw [kolmogorovWavefront_def]; fun_prop
/-- Bivariate polynomial `∑_{j=0}^{13} a_j Z_j(X_0, X_1)` representing `kolmogorovWavefront a`. -/
noncomputable def kolmogorovWavefrontMvPoly (a : Fin 14 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j : Fin 14, MvPolynomial.C (a j) * zernikeMvPoly j.1
/-- Definitional formula for `kolmogorovWavefrontMvPoly`. -/
theorem kolmogorovWavefrontMvPoly_def (a : Fin 14 → ℝ) :
    kolmogorovWavefrontMvPoly a = ∑ j : Fin 14, MvPolynomial.C (a j) * zernikeMvPoly j.1 := by rfl
/-- Every 14-mode Kolmogorov wavefront polynomial has total degree at most `4`. -/
theorem kolmogorovWavefrontMvPoly_mem_restrictTotalDegree (a : Fin 14 → ℝ) :
    kolmogorovWavefrontMvPoly a ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 4 := by
  rw [kolmogorovWavefrontMvPoly_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hj_lt : j.1 < zernikeCount 4 := by rw [zernikeCount_def]; omega
  exact (totalDegree_zernikeMvPoly_le j.1).trans ((zernikeDoubleIndex_fst_le_iff 4 j.1).mpr hj_lt)
/-- Pointwise evaluation identity between `kolmogorovWavefront a` and
`kolmogorovWavefrontMvPoly a`. -/
theorem kolmogorovWavefront_eq_eval_mvPoly (a : Fin 14 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovWavefront a x = MvPolynomial.eval (fun i ↦ x i) (kolmogorovWavefrontMvPoly a) := by
  simp [kolmogorovWavefront_apply, kolmogorovWavefrontMvPoly_def, eval_zernikeMvPoly]
/-- Every 14-mode Kolmogorov wavefront is represented on `ℝ²` by a polynomial of degree `≤ 4`. -/
theorem exists_mvPolynomial_kolmogorovWavefront (a : Fin 14 → ℝ) :
    ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 4,
      ∀ x : EuclideanSpace ℝ (Fin 2), kolmogorovWavefront a x = MvPolynomial.eval (fun i ↦ x i) P :=
  ⟨kolmogorovWavefrontMvPoly a, kolmogorovWavefrontMvPoly_mem_restrictTotalDegree a,
    kolmogorovWavefront_eq_eval_mvPoly a⟩

end KolmogorovWavefront

/-! ### 2. Multi-Facet Hexagonal Aperture and Shifted Local Bases -/

section MultiHexagonAperture

/-- Regular unit-side hexagon translated to center `c : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shiftedHexagon (c : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun y ↦ c + y) '' unitHexagonDomain
/-- Definitional formula for `shiftedHexagon`. -/
theorem shiftedHexagon_def (c : EuclideanSpace ℝ (Fin 2)) :
    shiftedHexagon c = (fun y ↦ c + y) '' unitHexagonDomain := by rfl
/-- Characterization of membership in `shiftedHexagon c`. -/
@[simp, grind =]
theorem mem_shiftedHexagon_iff (c x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ shiftedHexagon c ↔ x - c ∈ unitHexagonDomain := by
  rw [shiftedHexagon_def]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨x - c, hx, add_sub_cancel c x⟩⟩

private lemma measurableSet_shiftedHexagon (c : E2) : MeasurableSet (shiftedHexagon c) := by
  have heq : shiftedHexagon c = (Homeomorph.addLeft c) '' unitHexagonDomain := by
    rw [shiftedHexagon_def]; rfl
  rw [heq]
  exact (Homeomorph.addLeft c).measurableEmbedding.measurableSet_image.mpr
    measurableSet_unitHexagonDomain

/-- Every shifted hexagon contains its center `c`. -/
theorem center_mem_shiftedHexagon (c : EuclideanSpace ℝ (Fin 2)) : c ∈ shiftedHexagon c := by
  rw [mem_shiftedHexagon_iff, sub_self, unitHexagonDomain_def]
  exact zero_mem_regularPolygonDomain (by decide)
/-- Two shifted unit-circumradius hexagons whose centers are at distance `> 2` are disjoint. -/
theorem disjoint_shiftedHexagon_of_two_lt_dist {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hdist : 2 < ‖c₁ - c₂‖) : Disjoint (shiftedHexagon c₁) (shiftedHexagon c₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_shiftedHexagon_iff, unitHexagonDomain_def,
    mem_regularPolygonDomain_iff (by decide)] at hx₁ hx₂
  have h1 : ‖x - c₁‖ ≤ 1 := hx₁.trans (polyRadial_hex_bounds _).2
  have h2 : ‖x - c₂‖ ≤ 1 := hx₂.trans (polyRadial_hex_bounds _).2
  have htri : ‖c₁ - c₂‖ ≤ ‖x - c₂‖ + ‖x - c₁‖ := by
    simpa [sub_sub_sub_cancel_left] using norm_sub_le (x - c₂) (x - c₁)
  linarith

/-- Multi-facet hexagonal aperture `⋃_{k=0}^{K-1} H_k` formed by `K` shifted regular hexagons. -/
noncomputable def multiHexAperture {K : ℕ}
    (centers : Fin K → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ k : Fin K, shiftedHexagon (centers k)
/-- Definitional formula for `multiHexAperture`. -/
theorem multiHexAperture_def {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2)) :
    multiHexAperture centers = ⋃ k : Fin K, shiftedHexagon (centers k) := by rfl
/-- Characterization of membership in `multiHexAperture centers`. -/
@[simp, grind =]
theorem mem_multiHexAperture_iff {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ multiHexAperture centers ↔ ∃ k : Fin K, x - centers k ∈ unitHexagonDomain := by
  simp [multiHexAperture_def]
/-- Each hexagonal sub-aperture `shiftedHexagon (centers k)` lies in `multiHexAperture centers`. -/
theorem shiftedHexagon_subset_multiHexAperture {K : ℕ}
    (centers : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    shiftedHexagon (centers k) ⊆ multiHexAperture centers :=
  Set.subset_iUnion (fun k' ↦ shiftedHexagon (centers k')) k

/-- Shifted local basis function `Q_j^{(c)}(x) = Q_j(x - c) χ_{H_c}(x)`. -/
noncomputable def shiftedFacetBasis (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Set.indicator (shiftedHexagon c) (fun y ↦ Q j (y - c)) x
/-- Definitional formula for `shiftedFacetBasis`. -/
theorem shiftedFacetBasis_def (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    shiftedFacetBasis Q c j = Set.indicator (shiftedHexagon c) (fun y ↦ Q j (y - c)) := by rfl
/-- Pointwise evaluation formula for `shiftedFacetBasis`. -/
@[simp, grind =]
theorem shiftedFacetBasis_apply (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedFacetBasis Q c j x = Set.indicator (shiftedHexagon c) (fun y ↦ Q j (y - c)) x := by rfl
/-- Inside `shiftedHexagon c`, `shiftedFacetBasis Q c j x` evaluates to `Q j (x - c)`. -/
theorem shiftedFacetBasis_of_mem (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    {c x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ shiftedHexagon c) (j : ℕ) :
    shiftedFacetBasis Q c j x = Q j (x - c) := Set.indicator_of_mem hx _
/-- Outside `shiftedHexagon c`, `shiftedFacetBasis Q c j x` vanishes. -/
theorem shiftedFacetBasis_of_notMem (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    {c x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ shiftedHexagon c) (j : ℕ) :
    shiftedFacetBasis Q c j x = 0 := Set.indicator_of_notMem hx _
/-- Pointwise product of shifted basis functions supported on disjoint facets vanishes. -/
theorem shiftedFacetBasis_mul_of_disjoint (Q₁ Q₂ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hdisj : Disjoint (shiftedHexagon c₁) (shiftedHexagon c₂))
    (j m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedFacetBasis Q₁ c₁ j x * shiftedFacetBasis Q₂ c₂ m x = 0 := by
  by_cases hx : x ∈ shiftedHexagon c₁
  · rw [shiftedFacetBasis_of_notMem Q₂ (Set.disjoint_left.mp hdisj hx), mul_zero]
  · rw [shiftedFacetBasis_of_notMem Q₁ hx, zero_mul]

/-- Shifted hexagonal Zernike mode `K_j^{(c)}(x) = K_j(x - c) χ_{H_c}(x)`. -/
noncomputable def shiftedHexZernikeK (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := shiftedFacetBasis hexZernikeK c j x
/-- Definitional formula for `shiftedHexZernikeK`. -/
theorem shiftedHexZernikeK_def (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    shiftedHexZernikeK c j = shiftedFacetBasis hexZernikeK c j := by rfl
/-- Pointwise evaluation formula for `shiftedHexZernikeK`. -/
@[simp, grind =]
theorem shiftedHexZernikeK_apply (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedHexZernikeK c j x =
      Set.indicator (shiftedHexagon c) (fun y ↦ hexZernikeK j (y - c)) x := by rfl

/-- Shifted hexagonal Zernike mode `H_j^{(c)}(x) = H_j(x - c) χ_{H_c}(x)`. -/
noncomputable def shiftedHexZernikeH (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := shiftedFacetBasis hexZernikeH c j x
/-- Definitional formula for `shiftedHexZernikeH`. -/
theorem shiftedHexZernikeH_def (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    shiftedHexZernikeH c j = shiftedFacetBasis hexZernikeH c j := by rfl
/-- Pointwise evaluation formula for `shiftedHexZernikeH`. -/
@[simp, grind =]
theorem shiftedHexZernikeH_apply (c : EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedHexZernikeH c j x =
      Set.indicator (shiftedHexagon c) (fun y ↦ hexZernikeH j (y - c)) x := by rfl

private lemma setIntegral_shiftedHexagon (c : E2) (f : E2 → ℝ) :
    ∫ x in shiftedHexagon c, f x = ∫ y in unitHexagonDomain, f (c + y) := by
  have hemp : MeasurePreserving (fun y : E2 ↦ c + y) volume volume :=
    measurePreserving_add_left volume c
  have hemb : MeasurableEmbedding (fun y : E2 ↦ c + y) :=
    (Homeomorph.addLeft c).measurableEmbedding
  have hpre : (fun y : E2 ↦ c + y) ⁻¹' shiftedHexagon c = unitHexagonDomain := by
    rw [shiftedHexagon_def]; exact Set.preimage_image_eq _ (add_right_injective c)
  rw [← hemp.setIntegral_preimage_emb hemb f (shiftedHexagon c), hpre]

/-- Single-facet area-measure `L²` orthonormality of `shiftedHexZernikeH c`. -/
theorem integral_shiftedHexZernikeH_mul (c : EuclideanSpace ℝ (Fin 2)) (j m : ℕ) :
    (1 / Real.pi) * ∫ x in shiftedHexagon c,
        shiftedHexZernikeH c j x * shiftedHexZernikeH c m x =
      if j = m then 1 else 0 := by
  rw [setIntegral_shiftedHexagon, MeasureTheory.setIntegral_congr_fun
    (g := fun y : E2 ↦ hexZernikeH j y * hexZernikeH m y) measurableSet_unitHexagonDomain
    (fun y hy ↦ by
      have hmem : c + y ∈ shiftedHexagon c := by simpa using hy
      simp only [shiftedHexZernikeH_apply, Set.indicator_of_mem hmem, add_sub_cancel_left])]
  exact integral_hexZernikeH_mul j m

/-- Single-facet weighted `L²` orthonormality of `shiftedHexZernikeK c`. -/
theorem integral_shiftedHexZernikeK_mul (c : EuclideanSpace ℝ (Fin 2)) (j m : ℕ) :
    (1 / Real.pi) * ∫ x in shiftedHexagon c,
        shiftedHexZernikeK c j x * shiftedHexZernikeK c m x *
          (1 / polyRadial (Real.pi / 6) (polarAngle (x - c))) ^ 2 =
      if j = m then 1 else 0 := by
  rw [setIntegral_shiftedHexagon, MeasureTheory.setIntegral_congr_fun
    (g := fun y : E2 ↦ hexZernikeK j y * hexZernikeK m y *
      (1 / polyRadial (Real.pi / 6) (polarAngle y)) ^ 2) measurableSet_unitHexagonDomain
    (fun y hy ↦ by
      have hmem : c + y ∈ shiftedHexagon c := by simpa using hy
      simp only [shiftedHexZernikeK_apply, Set.indicator_of_mem hmem, add_sub_cancel_left])]
  exact integral_hexZernikeK_mul j m

/-- Global multi-facet `L²` orthonormality of `{H_j^{(k)}}` on `multiHexAperture centers` whenever
distinct hexagonal sub-apertures have null intersection. -/
theorem integral_multiHexAperture_shiftedHexZernikeH_mul {K : ℕ}
    (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (hdisj : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      volume (shiftedHexagon (centers k₁) ∩ shiftedHexagon (centers k₂)) = 0)
    (k₁ k₂ : Fin K) (j m : ℕ) :
    (1 / Real.pi) * ∫ x in multiHexAperture centers,
        shiftedHexZernikeH (centers k₁) j x * shiftedHexZernikeH (centers k₂) m x =
      if k₁ = k₂ ∧ j = m then 1 else 0 := by
  have hind₁ : (fun x : E2 ↦
      shiftedHexZernikeH (centers k₁) j x * shiftedHexZernikeH (centers k₂) m x) =
      (shiftedHexagon (centers k₁)).indicator
        (fun x ↦ hexZernikeH j (x - centers k₁) * shiftedHexZernikeH (centers k₂) m x) := by
    ext x; by_cases hx : x ∈ shiftedHexagon (centers k₁) <;> simp [shiftedHexZernikeH_apply, hx]
  have hrestrict : ∫ x in multiHexAperture centers,
      shiftedHexZernikeH (centers k₁) j x * shiftedHexZernikeH (centers k₂) m x =
      ∫ x in shiftedHexagon (centers k₁),
        shiftedHexZernikeH (centers k₁) j x * shiftedHexZernikeH (centers k₂) m x := by
    rw [hind₁, MeasureTheory.setIntegral_indicator (measurableSet_shiftedHexagon (centers k₁)),
      Set.inter_eq_right.mpr (shiftedHexagon_subset_multiHexAperture centers k₁)]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_shiftedHexagon (centers k₁))
      fun x hx ↦ by simp [shiftedHexZernikeH_apply, hx]
  rw [hrestrict]
  rcases eq_or_ne k₁ k₂ with rfl | hne
  · simp only [true_and]; exact integral_shiftedHexZernikeH_mul (centers k₁) j m
  · have hind₂ : (fun x : E2 ↦
        shiftedHexZernikeH (centers k₁) j x * shiftedHexZernikeH (centers k₂) m x) =
        (shiftedHexagon (centers k₂)).indicator
          (fun x ↦ shiftedHexZernikeH (centers k₁) j x * hexZernikeH m (x - centers k₂)) := by
      ext x; by_cases hx : x ∈ shiftedHexagon (centers k₂) <;> simp [shiftedHexZernikeH_apply, hx]
    rw [hind₂, MeasureTheory.setIntegral_indicator (measurableSet_shiftedHexagon (centers k₂)),
      MeasureTheory.setIntegral_measure_zero _ (hdisj k₁ k₂ hne), mul_zero]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne).symm

end MultiHexagonAperture

/-! ### 3. Zonal Critical-Sampling Wavefront Interpolation -/

section ZonalInterpolation

/-- Replicated hexagonal sampling node `c + φ_hex(s_m)` on the facet centered at `c`. -/
noncomputable def facetHexNodes (c : EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2))
    (m : Fin (zernikeCount n)) : EuclideanSpace ℝ (Fin 2) :=
  c + polyMap (Real.pi / 6) (s m)
/-- Definitional formula for `facetHexNodes`. -/
theorem facetHexNodes_def (c : EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    facetHexNodes c s = fun m ↦ c + polyMap (Real.pi / 6) (s m) := by rfl
/-- Pointwise evaluation formula for `facetHexNodes`. -/
@[simp, grind =]
theorem facetHexNodes_apply (c : EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (m : Fin (zernikeCount n)) :
    facetHexNodes c s m = c + polyMap (Real.pi / 6) (s m) := by rfl
/-- If `‖s m‖ ≤ 1`, then `facetHexNodes c s m ∈ shiftedHexagon c`. -/
theorem facetHexNodes_mem_shiftedHexagon (c : EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)} {m : Fin (zernikeCount n)}
    (hs : ‖s m‖ ≤ 1) : facetHexNodes c s m ∈ shiftedHexagon c := by
  rw [facetHexNodes_apply, mem_shiftedHexagon_iff, add_sub_cancel_left]
  exact bijOn_polyMap_unitHexagon.mapsTo (mem_closedBall_zero_iff.mpr hs)

/-- Zonal multi-facet wavefront reconstruction
`f^{approx}(x) = ∑_{k=0}^{K-1} ∑_{j=0}^{N-1} c_{k,j} Q_j^{(k)}(x)`. -/
noncomputable def zonalWavefrontApprox {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℕ)
    (coeff : Fin K → Fin (zernikeCount n) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin (zernikeCount n), coeff k j * shiftedFacetBasis Q (centers k) j.1 x
/-- Definitional formula for `zonalWavefrontApprox`. -/
theorem zonalWavefrontApprox_def {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℕ)
    (coeff : Fin K → Fin (zernikeCount n) → ℝ) :
    zonalWavefrontApprox centers Q n coeff =
      fun x ↦ ∑ k : Fin K, ∑ j : Fin (zernikeCount n),
        coeff k j * shiftedFacetBasis Q (centers k) j.1 x := by rfl
/-- Pointwise evaluation formula for `zonalWavefrontApprox`. -/
@[simp, grind =]
theorem zonalWavefrontApprox_apply {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℕ)
    (coeff : Fin K → Fin (zernikeCount n) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    zonalWavefrontApprox centers Q n coeff x =
      ∑ k : Fin K, ∑ j : Fin (zernikeCount n),
        coeff k j * shiftedFacetBasis Q (centers k) j.1 x := by rfl

/-- On pairwise disjoint facets, `zonalWavefrontApprox` at a node in facet `k` decouples to the
single-facet expansion over `k`. -/
theorem zonalWavefrontApprox_facetHexNodes {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℕ)
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)} (hs : ∀ m, ‖s m‖ ≤ 1)
    (coeff : Fin K → Fin (zernikeCount n) → ℝ) (k : Fin K) (m : Fin (zernikeCount n)) :
    zonalWavefrontApprox centers Q n coeff (facetHexNodes (centers k) s m) =
      ∑ j : Fin (zernikeCount n), coeff k j * Q j.1 (polyMap (Real.pi / 6) (s m)) := by
  have hmem : facetHexNodes (centers k) s m ∈ shiftedHexagon (centers k) :=
    facetHexNodes_mem_shiftedHexagon (centers k) (hs m)
  rw [zonalWavefrontApprox_apply, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [shiftedFacetBasis_of_mem Q hmem, facetHexNodes_apply, add_sub_cancel_left]
  · intro k' _ hk'
    have hnot : facetHexNodes (centers k) s m ∉ shiftedHexagon (centers k') :=
      Set.disjoint_left.mp (hdisj hk'.symm) hmem
    rw [facetHexNodes_apply] at hnot; simp [hnot]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private theorem existsUnique_zonalWavefrontApprox_of_diag {K : ℕ} (centers : Fin K → E2)
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (Q : ℕ → E2 → ℝ) (n : ℕ) {s : Fin (zernikeCount n) → E2}
    (hs : ∀ m, ‖s m‖ ≤ 1) (hunit : IsUnit (zernikeCollocationMatrix n s))
    (w : Fin (zernikeCount n) → ℝ) (hw : ∀ m, w m ≠ 0)
    (hQ : ∀ (j m : Fin (zernikeCount n)),
      Q j.1 (polyMap (Real.pi / 6) (s m)) = w m * zernikeCollocationMatrix n s j m)
    (f : E2 → ℝ) :
    ∃! coeff : Fin K → Fin (zernikeCount n) → ℝ,
      ∀ (k : Fin K) (m : Fin (zernikeCount n)),
        zonalWavefrontApprox centers Q n coeff (facetHexNodes (centers k) s m) =
          f (facetHexNodes (centers k) s m) := by
  have hunitT : IsUnit (zernikeCollocationMatrix n s)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hunit
  obtain ⟨u, hu⟩ := hunitT
  have hcol : ∀ (c : Fin (zernikeCount n) → ℝ) (m : Fin (zernikeCount n)),
      (∑ j : Fin (zernikeCount n), c j * Q j.1 (polyMap (Real.pi / 6) (s m))) =
        w m * ((zernikeCollocationMatrix n s)ᵀ.mulVec c) m := by
    intro c m; simp_rw [hQ _ m, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun k ↦ (↑u⁻¹ : Matrix _ _ ℝ).mulVec
      (fun m ↦ f (facetHexNodes (centers k) s m) / w m),
    fun k m ↦ ?_, fun coeff hcoeff ↦ ?_⟩
  · rw [zonalWavefrontApprox_facetHexNodes centers hdisj Q n hs, hcol, ← hu,
      Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, mul_div_cancel₀ _ (hw m)]
  · ext k j
    have hvec : (zernikeCollocationMatrix n s)ᵀ.mulVec (coeff k) =
        fun m ↦ f (facetHexNodes (centers k) s m) / w m := by
      ext m; have hm := hcoeff k m
      rw [zonalWavefrontApprox_facetHexNodes centers hdisj Q n hs, hcol, mul_comm] at hm
      exact (eq_div_iff (hw m)).mpr hm
    simpa [← hu, Matrix.mulVec_mulVec] using
      congrArg (fun v ↦ ((↑u⁻¹ : Matrix _ _ ℝ).mulVec v) j) hvec

/-- Existence and uniqueness of critical-sampling zonal interpolants for `{K_j^{(k)}}`. -/
theorem existsUnique_zonalWavefrontApprox_hexK {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (n : ℕ) {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hs : ∀ m, ‖s m‖ ≤ 1) (hunit : IsUnit (zernikeCollocationMatrix n s))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃! coeff : Fin K → Fin (zernikeCount n) → ℝ, ∀ (k : Fin K) (m : Fin (zernikeCount n)),
      zonalWavefrontApprox centers hexZernikeK n coeff (facetHexNodes (centers k) s m) =
        f (facetHexNodes (centers k) s m) :=
  existsUnique_zonalWavefrontApprox_of_diag centers hdisj hexZernikeK n hs hunit
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun j m ↦ by simp [hexZernikeK_apply,
      polyMapInv_polyMap (by positivity : (0 : ℝ) < Real.pi / 6) (by linarith [Real.pi_pos])]) f
/-- Existence and uniqueness of critical-sampling zonal interpolants for `{H_j^{(k)}}`. -/
theorem existsUnique_zonalWavefrontApprox_hexH {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (n : ℕ) {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hs : ∀ m, ‖s m‖ ≤ 1) (hunit : IsUnit (zernikeCollocationMatrix n s))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃! coeff : Fin K → Fin (zernikeCount n) → ℝ, ∀ (k : Fin K) (m : Fin (zernikeCount n)),
      zonalWavefrontApprox centers hexZernikeH n coeff (facetHexNodes (centers k) s m) =
        f (facetHexNodes (centers k) s m) :=
  existsUnique_zonalWavefrontApprox_of_diag centers hdisj hexZernikeH n hs hunit
    (fun m ↦ 1 / polyRadial (Real.pi / 6) (polarAngle (polyMap (Real.pi / 6) (s m))))
    (fun _ ↦ one_div_ne_zero (polyRadial_pos (by positivity) (by linarith [Real.pi_pos]) _).ne')
    (fun j m ↦ by simp [hexZernikeH_apply,
      polyMapInv_polyMap (by positivity : (0 : ℝ) < Real.pi / 6) (by linarith [Real.pi_pos])]) f
/-- Zonal critical-sampling interpolation with `{K_j^{(k)}}` and replicated OCS nodes. -/
theorem existsUnique_zonalWavefrontApprox_hexK_ocs
    {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (n : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃! coeff : Fin K → Fin (zernikeCount n) → ℝ, ∀ (k : Fin K) (m : Fin (zernikeCount n)),
      zonalWavefrontApprox centers hexZernikeK n coeff (facetHexNodes (centers k) (ocsNodes n) m) =
        f (facetHexNodes (centers k) (ocsNodes n) m) :=
  existsUnique_zonalWavefrontApprox_hexK centers hdisj n
    (fun m ↦ (norm_ocsNodes_lt_one n m).le) (isUnit_zernikeCollocationMatrix_ocsNodes n) f
/-- Zonal critical-sampling interpolation with `{H_j^{(k)}}` and replicated OCS nodes. -/
theorem existsUnique_zonalWavefrontApprox_hexH_ocs
    {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (n : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃! coeff : Fin K → Fin (zernikeCount n) → ℝ, ∀ (k : Fin K) (m : Fin (zernikeCount n)),
      zonalWavefrontApprox centers hexZernikeH n coeff (facetHexNodes (centers k) (ocsNodes n) m) =
        f (facetHexNodes (centers k) (ocsNodes n) m) :=
  existsUnique_zonalWavefrontApprox_hexH centers hdisj n
    (fun m ↦ (norm_ocsNodes_lt_one n m).le) (isUnit_zernikeCollocationMatrix_ocsNodes n) f
/-- Zonal critical-sampling interpolation with `{K_j^{(k)}}` and Carnicer–Godés nodes (`0 < a`). -/
theorem existsUnique_zonalWavefrontApprox_hexK_carnicer
    {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (n : ℕ) {a : ℝ} (ha : 0 < a) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃! coeff : Fin K → Fin (zernikeCount n) → ℝ, ∀ (k : Fin K) (m : Fin (zernikeCount n)),
      zonalWavefrontApprox centers hexZernikeK n coeff
        (facetHexNodes (centers k) (carnicerNodes n a) m) =
        f (facetHexNodes (centers k) (carnicerNodes n a) m) :=
  existsUnique_zonalWavefrontApprox_hexK centers hdisj n
    (norm_carnicerNodes_le_one n ha) (isUnit_zernikeCollocationMatrix_carnicerNodes n ha) f
/-- Zonal critical-sampling interpolation with `{H_j^{(k)}}` and Carnicer–Godés nodes (`0 < a`). -/
theorem existsUnique_zonalWavefrontApprox_hexH_carnicer
    {K : ℕ} (centers : Fin K → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (n : ℕ) {a : ℝ} (ha : 0 < a) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃! coeff : Fin K → Fin (zernikeCount n) → ℝ, ∀ (k : Fin K) (m : Fin (zernikeCount n)),
      zonalWavefrontApprox centers hexZernikeH n coeff
        (facetHexNodes (centers k) (carnicerNodes n a) m) =
        f (facetHexNodes (centers k) (carnicerNodes n a) m) :=
  existsUnique_zonalWavefrontApprox_hexH centers hdisj n
    (norm_carnicerNodes_le_one n ha) (isUnit_zernikeCollocationMatrix_carnicerNodes n ha) f
/-- Zonal critical-sampling interpolation with `{K_j^{(k)}}` and OCS nodes on `K = 36` facets. -/
theorem existsUnique_zonalWavefrontApprox_hexK_ocs_36 (centers : Fin 36 → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (n : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃! coeff : Fin 36 → Fin (zernikeCount n) → ℝ, ∀ (k : Fin 36) (m : Fin (zernikeCount n)),
      zonalWavefrontApprox centers hexZernikeK n coeff (facetHexNodes (centers k) (ocsNodes n) m) =
        f (facetHexNodes (centers k) (ocsNodes n) m) :=
  existsUnique_zonalWavefrontApprox_hexK_ocs centers hdisj n f
/-- Zonal critical-sampling interpolation with `{H_j^{(k)}}` and OCS nodes on `K = 36` facets. -/
theorem existsUnique_zonalWavefrontApprox_hexH_ocs_36 (centers : Fin 36 → EuclideanSpace ℝ (Fin 2))
    (hdisj : Pairwise (Function.onFun Disjoint fun k ↦ shiftedHexagon (centers k)))
    (n : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∃! coeff : Fin 36 → Fin (zernikeCount n) → ℝ, ∀ (k : Fin 36) (m : Fin (zernikeCount n)),
      zonalWavefrontApprox centers hexZernikeH n coeff (facetHexNodes (centers k) (ocsNodes n) m) =
        f (facetHexNodes (centers k) (ocsNodes n) m) :=
  existsUnique_zonalWavefrontApprox_hexH_ocs centers hdisj n f
end ZonalInterpolation
/-! ### 4. Relative Root Mean Square Error (RRMSE) -/
section RelativeRMSE

/-- Relative root mean square error (RRMSE) of `fApprox` against `f` on `grid`:
`RRMSE = (∑_{j=0}^{M-1} |fApprox(x_j) - f(x_j)|^2 / ∑_{j=0}^{M-1} |f(x_j)|^2)^{1/2}`. -/
noncomputable def relativeRMSE {M : ℕ} (fApprox f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grid : Fin M → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((∑ j : Fin M, (fApprox (grid j) - f (grid j)) ^ 2) /
    (∑ j : Fin M, (f (grid j)) ^ 2))
/-- Definitional formula for `relativeRMSE`. -/
theorem relativeRMSE_def {M : ℕ} (fApprox f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grid : Fin M → EuclideanSpace ℝ (Fin 2)) :
    relativeRMSE fApprox f grid =
      Real.sqrt ((∑ j : Fin M, (fApprox (grid j) - f (grid j)) ^ 2) /
        (∑ j : Fin M, (f (grid j)) ^ 2)) := by rfl
/-- Non-negativity of `relativeRMSE`. -/
theorem relativeRMSE_nonneg {M : ℕ} (fApprox f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grid : Fin M → EuclideanSpace ℝ (Fin 2)) : 0 ≤ relativeRMSE fApprox f grid :=
  Real.sqrt_nonneg _
/-- Exact interpolation (`fApprox = f`) yields zero RRMSE. -/
@[simp]
theorem relativeRMSE_self {M : ℕ} (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grid : Fin M → EuclideanSpace ℝ (Fin 2)) : relativeRMSE f f grid = 0 := by
  simp [relativeRMSE_def]

private lemma norm_toLp_two_eq_sqrt_sum {M : ℕ} (g : Fin M → ℝ) :
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin M))‖ = Real.sqrt (∑ j : Fin M, (g j) ^ 2) := by
  have hsq : ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin M))‖ ^ 2 = ∑ j : Fin M, (g j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Euclidean `ℓ²` norm ratio characterization of `relativeRMSE`. -/
theorem relativeRMSE_eq_norm_div_norm {M : ℕ} (fApprox f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grid : Fin M → EuclideanSpace ℝ (Fin 2)) :
    relativeRMSE fApprox f grid =
      ‖(WithLp.toLp 2 (fun j ↦ fApprox (grid j) - f (grid j)) : EuclideanSpace ℝ (Fin M))‖ /
        ‖(WithLp.toLp 2 (fun j ↦ f (grid j)) : EuclideanSpace ℝ (Fin M))‖ := by
  rw [relativeRMSE_def, norm_toLp_two_eq_sqrt_sum, norm_toLp_two_eq_sqrt_sum,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
/-- Characterization of zero RRMSE when `f` does not vanish identically on `grid`. -/
theorem relativeRMSE_eq_zero_iff {M : ℕ} (fApprox f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grid : Fin M → EuclideanSpace ℝ (Fin 2)) (hf : ∃ j : Fin M, f (grid j) ≠ 0) :
    relativeRMSE fApprox f grid = 0 ↔ ∀ j : Fin M, fApprox (grid j) = f (grid j) := by
  obtain ⟨j₀, hj₀⟩ := hf
  have hden_pos : 0 < ∑ j : Fin M, (f (grid j)) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have hnum_nn : 0 ≤ ∑ j : Fin M, (fApprox (grid j) - f (grid j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [relativeRMSE_def, Real.sqrt_eq_zero (div_nonneg hnum_nn hden_pos.le), div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · intro j
      have hj_sq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hnum
        j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj_sq)
    · exact absurd hden hden_pos.ne'
  · intro hall; left; simp [hall]
/-- Nonzero scalar invariance of `relativeRMSE`. -/
theorem relativeRMSE_smul {M : ℕ} {c : ℝ} (hc : c ≠ 0)
    (fApprox f : EuclideanSpace ℝ (Fin 2) → ℝ) (grid : Fin M → EuclideanSpace ℝ (Fin 2)) :
    relativeRMSE (fun x ↦ c * fApprox x) (fun x ↦ c * f x) grid = relativeRMSE fApprox f grid := by
  have hnum : (∑ j : Fin M, (c * fApprox (grid j) - c * f (grid j)) ^ 2) =
      c ^ 2 * ∑ j : Fin M, (fApprox (grid j) - f (grid j)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hden : (∑ j : Fin M, (c * f (grid j)) ^ 2) = c ^ 2 * ∑ j : Fin M, (f (grid j)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [relativeRMSE_def, relativeRMSE_def, hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
/-- Fixed-reference perturbation bound for `relativeRMSE` with respect to a reference `f`. -/
theorem relativeRMSE_sub_abs_le {M : ℕ} (f₁ f₂ f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grid : Fin M → EuclideanSpace ℝ (Fin 2)) :
    |relativeRMSE f₁ f grid - relativeRMSE f₂ f grid| ≤
      ‖(WithLp.toLp 2 (fun j ↦ f₁ (grid j) - f₂ (grid j)) : EuclideanSpace ℝ (Fin M))‖ /
        ‖(WithLp.toLp 2 (fun j ↦ f (grid j)) : EuclideanSpace ℝ (Fin M))‖ := by
  rw [relativeRMSE_eq_norm_div_norm, relativeRMSE_eq_norm_div_norm, ← sub_div,
    abs_div, abs_of_nonneg (norm_nonneg _),
    ← show (WithLp.toLp 2 (fun j ↦ f₁ (grid j) - f (grid j)) : EuclideanSpace ℝ (Fin M)) -
        WithLp.toLp 2 (fun j ↦ f₂ (grid j) - f (grid j)) =
      WithLp.toLp 2 (fun j ↦ f₁ (grid j) - f₂ (grid j)) from by
        ext j; simp [sub_sub_sub_cancel_right]]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (norm_nonneg _)
/-- Multiplicative triangle inequality for `relativeRMSE` when `f₂` does not vanish on `grid`. -/
theorem relativeRMSE_triangle_le {M : ℕ} {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grid : Fin M → EuclideanSpace ℝ (Fin 2)} (hf₂ : ∃ j : Fin M, f₂ (grid j) ≠ 0) :
    relativeRMSE f₁ f₃ grid ≤
      (1 + relativeRMSE f₂ f₃ grid) * relativeRMSE f₁ f₂ grid + relativeRMSE f₂ f₃ grid := by
  let v₁ : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ f₁ (grid j))
  let v₂ : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ f₂ (grid j))
  let v₃ : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ f₃ (grid j))
  rw [relativeRMSE_eq_norm_div_norm, relativeRMSE_eq_norm_div_norm, relativeRMSE_eq_norm_div_norm,
    show (WithLp.toLp 2 (fun j ↦ f₁ (grid j) - f₃ (grid j)) : EuclideanSpace ℝ (Fin M)) = v₁ - v₃
      from by ext j; rfl,
    show (WithLp.toLp 2 (fun j ↦ f₁ (grid j) - f₂ (grid j)) : EuclideanSpace ℝ (Fin M)) = v₁ - v₂
      from by ext j; rfl,
    show (WithLp.toLp 2 (fun j ↦ f₂ (grid j) - f₃ (grid j)) : EuclideanSpace ℝ (Fin M)) = v₂ - v₃
      from by ext j; rfl]
  change ‖v₁ - v₃‖ / ‖v₃‖ ≤ (1 + ‖v₂ - v₃‖ / ‖v₃‖) * (‖v₁ - v₂‖ / ‖v₂‖) + ‖v₂ - v₃‖ / ‖v₃‖
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr fun h0 ↦
    let ⟨j₀, hj₀⟩ := hf₂; hj₀ (congrArg (fun w : EuclideanSpace ℝ (Fin M) ↦ w j₀) h0)
  rcases eq_or_ne v₃ 0 with hv₃0 | hv₃_ne
  · simp only [hv₃0, norm_zero, div_zero, add_zero, one_mul]
    exact div_nonneg (norm_nonneg _) hv₂_pos.le
  · have hv₃_pos : 0 < ‖v₃‖ := norm_pos_iff.mpr hv₃_ne
    have h1 : ‖v₁ - v₃‖ / ‖v₃‖ ≤ (‖v₁ - v₂‖ + ‖v₂ - v₃‖) / ‖v₃‖ :=
      div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub v₁ v₂ v₃) hv₃_pos.le
    have h2 : (‖v₁ - v₂‖ + ‖v₂ - v₃‖) / ‖v₃‖ =
        (‖v₂‖ / ‖v₃‖) * (‖v₁ - v₂‖ / ‖v₂‖) + ‖v₂ - v₃‖ / ‖v₃‖ := by
      field_simp [hv₂_pos.ne', hv₃_pos.ne']
    have h3 : ‖v₂‖ / ‖v₃‖ ≤ 1 + ‖v₂ - v₃‖ / ‖v₃‖ := by
      rw [one_add_div hv₃_pos.ne', add_comm ‖v₃‖]
      exact div_le_div_of_nonneg_right
        (by simpa [sub_add_cancel] using norm_add_le (v₂ - v₃) v₃) hv₃_pos.le
    exact h1.trans (h2.le.trans (add_le_add
      (mul_le_mul_of_nonneg_right h3 (div_nonneg (norm_nonneg _) hv₂_pos.le)) le_rfl))

end RelativeRMSE

end Papers.arxiv_2504_04442
