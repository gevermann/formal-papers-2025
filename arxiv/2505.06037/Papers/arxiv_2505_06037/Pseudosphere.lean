module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Pedrini, Epifanio G. Virga, "Surface
   Nematic Uniformity", arXiv:2505.06037 (v1), https://arxiv.org/abs/2505.06037v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.IsometricEmbeddingWitnesses
public import Papers.arxiv_2505_06037.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beltrami's Pseudosphere, Coordinate Moving Frame, and Gliding Laws

This module formalizes the first part of Section 5 (`\label{sec:pseudosphere}`, lines 598–629) and
the metric norm identity from Appendix B (`\label{sec:ancillary}`, lines 938–946) of Pedrini and
Virga, *Surface Nematic Uniformity* (`arXiv:2505.06037v1`):

1. **Beltrami's pseudosphere parametrization and horoball bridge**: `pseudosphereOmega`,
   `pseudosphereR`, the coordinate-for-coordinate equivalence with
   `TauCeti.UpperHalfSpace.pseudosphereMap`, the rim circle at `v = 1`, partial derivatives `r_u`
   and `r_v`, norms `|r_u| = |r_v| = 1 / v`, and `IsIsothermalChart pseudosphereR u v` on `{v > 1}`.
2. **Coordinate moving frame and Cartanian gliding laws**: `psEu`, `psEv`, `psNormal`,
   `IsOrientedSurfaceFrame (psEu u) (psEv u v) (psNormal u v)`, the intrinsic chart surface-gradient
   operator `psGrad` with curve-consistency and ambient-extension equivalence, the gliding laws for
   `(e_u, e_v, ν)`, Weingarten symmetry, mean curvature, and constant negative Gaussian curvature
   `K = -1`.

## Main declarations

* `Papers.arxiv_2505_06037.pseudosphereOmega`, `Papers.arxiv_2505_06037.pseudosphereR`,
  `Papers.arxiv_2505_06037.pseudosphereR_rim`,
  `Papers.arxiv_2505_06037.pseudosphereR_eq_pseudosphereMap_ofLp`,
  `Papers.arxiv_2505_06037.toEuclidean3_pseudosphereR_eq_pseudosphereMap`.
* `Papers.arxiv_2505_06037.hasDerivAt_u_pseudosphereR`,
  `Papers.arxiv_2505_06037.deriv_u_pseudosphereR`,
  `Papers.arxiv_2505_06037.hasDerivAt_v_pseudosphereR`,
  `Papers.arxiv_2505_06037.deriv_v_pseudosphereR`,
  `Papers.arxiv_2505_06037.dotProduct_deriv_u_pseudosphereR`,
  `Papers.arxiv_2505_06037.dotProduct_deriv_v_pseudosphereR`,
  `Papers.arxiv_2505_06037.norm_toEuclidean3_deriv_u_pseudosphereR`,
  `Papers.arxiv_2505_06037.norm_toEuclidean3_deriv_v_pseudosphereR`,
  `Papers.arxiv_2505_06037.dotProduct_deriv_u_deriv_v_pseudosphereR`,
  `Papers.arxiv_2505_06037.isIsothermalChart_pseudosphereR`.
* `Papers.arxiv_2505_06037.psEu`, `Papers.arxiv_2505_06037.psEv`,
  `Papers.arxiv_2505_06037.psNormal`, `Papers.arxiv_2505_06037.psEv_rim`,
  `Papers.arxiv_2505_06037.psNormal_rim`,
  `Papers.arxiv_2505_06037.deriv_u_pseudosphereR_eq_smul_psEu`,
  `Papers.arxiv_2505_06037.deriv_v_pseudosphereR_eq_smul_psEv`,
  `Papers.arxiv_2505_06037.isOrientedSurfaceFrame_psFrame`.
* `Papers.arxiv_2505_06037.psGrad`, `Papers.arxiv_2505_06037.psGrad_mulVec_psNormal`,
  `Papers.arxiv_2505_06037.psGrad_mulVec_psEu`, `Papers.arxiv_2505_06037.psGrad_mulVec_psEv`,
  `Papers.arxiv_2505_06037.deriv_comp_pseudosphereR`,
  `Papers.arxiv_2505_06037.deriv_comp_eq_psGrad_mulVec`,
  `Papers.arxiv_2505_06037.dirVecSurfaceGrad_eq_psGrad`,
  `Papers.arxiv_2505_06037.psGrad_psEu`, `Papers.arxiv_2505_06037.psGrad_psEv`,
  `Papers.arxiv_2505_06037.psGrad_psNormal`,
  `Papers.arxiv_2505_06037.psSpinConnector`,
  `Papers.arxiv_2505_06037.psCurvConnectorU`,
  `Papers.arxiv_2505_06037.psCurvConnectorV`,
  `Papers.arxiv_2505_06037.transpose_psGrad_psNormal`,
  `Papers.arxiv_2505_06037.isWeingartenMatrix_psGrad_psNormal`,
  `Papers.arxiv_2505_06037.psConnectors_tangential_and_symm`,
  `Papers.arxiv_2505_06037.meanCurvatureFromConnectors_psFrame`,
  `Papers.arxiv_2505_06037.gaussianCurvatureFromConnectors_psFrame`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:pseudosphere}` (lines 598–629) and `\label{sec:ancillary}`
  (lines 938–946):
  - `\label{eq:pseudosphere:r}`: `pseudosphereR`, `pseudosphereOmega`, `pseudosphereR_rim`,
    `pseudosphereR_eq_pseudosphereMap_ofLp`, `toEuclidean3_pseudosphereR_eq_pseudosphereMap`.
  - `\label{eq:pseudosphere:frame_e}`: `psEu`, `psEv`, `psNormal`, `psEv_rim`, `psNormal_rim`,
    `deriv_u_pseudosphereR_eq_smul_psEu`, `deriv_v_pseudosphereR_eq_smul_psEv`,
    `isOrientedSurfaceFrame_psFrame`.
  - `\label{eq:pseudosphere:gliding_laws}`: `psGrad`, `psGrad_psEu`, `psGrad_psEv`,
    `psGrad_psNormal`, `psSpinConnector`, `psCurvConnectorU`, `psCurvConnectorV`,
    `transpose_psGrad_psNormal`, `isWeingartenMatrix_psGrad_psNormal`,
    `psConnectors_tangential_and_symm`, `meanCurvatureFromConnectors_psFrame`,
    `gaussianCurvatureFromConnectors_psFrame`.
  - `\label{eq:r_u=r_v}`: `norm_toEuclidean3_deriv_u_pseudosphereR`,
    `norm_toEuclidean3_deriv_v_pseudosphereR`, `dotProduct_deriv_u_deriv_v_pseudosphereR`,
    `isIsothermalChart_pseudosphereR`.

## Formalization notes

None.
-/

public section

open Matrix TangentialCalculus
open scoped Matrix

noncomputable section

namespace Papers.arxiv_2505_06037

/-! ### 1. Beltrami pseudosphere parametrization, horoball bridge, and partial derivatives -/

section ParametrizationAndDerivatives

/-- The coordinate domain `Ω = [0, 2π] × (1, +∞)` for Beltrami's pseudosphere. -/
def pseudosphereOmega : Set (ℝ × ℝ) :=
  Set.Icc 0 (2 * Real.pi) ×ˢ Set.Ioi 1

theorem pseudosphereOmega_def :
    pseudosphereOmega = Set.Icc 0 (2 * Real.pi) ×ˢ Set.Ioi 1 := by rfl

@[simp]
theorem mem_pseudosphereOmega_iff (p : ℝ × ℝ) :
    p ∈ pseudosphereOmega ↔ (0 ≤ p.1 ∧ p.1 ≤ 2 * Real.pi) ∧ 1 < p.2 := by rfl

/-- Beltrami's pseudosphere parametrization `r(u, v)` in `ℝ³` (Eq. 61):
`r(u, v) = (cos u / v, sin u / v, ln(v + √(v² - 1)) - √(v² - 1) / v)`. -/
def pseudosphereR (u v : ℝ) : Fin 3 → ℝ :=
  ![Real.cos u / v, Real.sin u / v,
    Real.log (v + Real.sqrt (v ^ 2 - 1)) - Real.sqrt (v ^ 2 - 1) / v]

theorem pseudosphereR_def (u v : ℝ) :
    pseudosphereR u v = ![Real.cos u / v, Real.sin u / v,
      Real.log (v + Real.sqrt (v ^ 2 - 1)) - Real.sqrt (v ^ 2 - 1) / v] := by rfl

@[simp]
theorem pseudosphereR_apply (u v : ℝ) (i : Fin 3) :
    pseudosphereR u v i = ![Real.cos u / v, Real.sin u / v,
      Real.log (v + Real.sqrt (v ^ 2 - 1)) - Real.sqrt (v ^ 2 - 1) / v] i := by rfl

/-- On the circular boundary rim `v = 1`, `pseudosphereR u 1 = (cos u, sin u, 0)`. -/
theorem pseudosphereR_rim (u : ℝ) :
    pseudosphereR u 1 = ![Real.cos u, Real.sin u, 0] := by
  ext i
  fin_cases i <;> simp [pseudosphereR_apply]

/-- Coordinate-for-coordinate bridge between `pseudosphereR` and
`TauCeti.UpperHalfSpace.pseudosphereMap` for every point `p` in the horoball `{y > 1} ⊂ ℍ²`. -/
theorem pseudosphereR_eq_pseudosphereMap_ofLp (p : TauCeti.UpperHalfSpace.horoballGtOne) :
    pseudosphereR ((p.1 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).fst 0)
        (TauCeti.UpperHalfSpace.height p.1) =
      (TauCeti.UpperHalfSpace.pseudosphereMap p).ofLp := by
  ext i
  simp [pseudosphereR_apply, TauCeti.UpperHalfSpace.pseudosphereMap_apply]

/-- Direct embedding bridge: for any `u : ℝ` and `1 < v`, `toEuclidean3 (pseudosphereR u v)`
agrees with `TauCeti.UpperHalfSpace.pseudosphereMap` at the corresponding horoball point. -/
theorem toEuclidean3_pseudosphereR_eq_pseudosphereMap (u v : ℝ) (hv : 1 < v) :
    let uVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ u)
    let base : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) :=
      TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (uVec, v)) (by change (0 : ℝ) < v; linarith)
    let p : TauCeti.UpperHalfSpace.horoballGtOne :=
      ⟨base, (TauCeti.UpperHalfSpace.mem_horoballGtOne base).mpr <| by
        rw [TauCeti.UpperHalfSpace.height_mk]
        exact hv⟩
    toEuclidean3 (pseudosphereR u v) = TauCeti.UpperHalfSpace.pseudosphereMap p := by
  intro uVec base p
  ext i
  simp [toEuclidean3_def, pseudosphereR_apply, TauCeti.UpperHalfSpace.pseudosphereMap_apply, p,
    base, uVec, TauCeti.UpperHalfSpace.coe_mk, TauCeti.UpperHalfSpace.height_mk]

private lemma hasDerivAt_pi3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun t ↦ ![f₀ t, f₁ t, f₂ t]) ![d₀, d₁, d₂] x := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

private lemma hasDerivAt_sqrt_sq_sub_one {v : ℝ} (hv : 1 < v) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1)) (v / Real.sqrt (v ^ 2 - 1)) v := by
  have hvsq : 0 < v ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr hvsq
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).sub_const (1 : ℝ)
  have hsr := hsq.sqrt hvsq.ne'
  convert hsr using 1
  field_simp [hs_pos.ne']

private lemma hasDerivAt_sqrt_sq_sub_one_div {v : ℝ} (hv : 1 < v) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1) / t)
      (1 / (v ^ 2 * Real.sqrt (v ^ 2 - 1))) v := by
  set s := Real.sqrt (v ^ 2 - 1)
  have hv_pos : 0 < v := by linarith
  have hvsq : 0 < v ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvsq
  have hs_sq : s ^ 2 = v ^ 2 - 1 := Real.sq_sqrt hvsq.le
  have h1 := (hasDerivAt_sqrt_sq_sub_one hv).fun_div (hasDerivAt_id' v) hv_pos.ne'
  convert h1 using 1
  field_simp [hs_pos.ne', hv_pos.ne']
  nlinarith [hs_sq]

private lemma hasDerivAt_tractricoid_z {v : ℝ} (hv : 1 < v) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log (t + Real.sqrt (t ^ 2 - 1)) - Real.sqrt (t ^ 2 - 1) / t)
      (Real.sqrt (v ^ 2 - 1) / v ^ 2) v := by
  set s := Real.sqrt (v ^ 2 - 1)
  have hv_pos : 0 < v := by linarith
  have hvsq : 0 < v ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvsq
  have hs_sq : s ^ 2 = v ^ 2 - 1 := Real.sq_sqrt hvsq.le
  have hlog_pos : 0 < v + s := by linarith
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t + Real.sqrt (t ^ 2 - 1))) (1 / s) v := by
    have h1 := ((hasDerivAt_id' v).fun_add (hasDerivAt_sqrt_sq_sub_one hv)).log
      (by simpa [s] using hlog_pos.ne')
    convert h1 using 1
    field_simp [hs_pos.ne', hlog_pos.ne']
    ring
  convert hlog.fun_sub (hasDerivAt_sqrt_sq_sub_one_div hv) using 1
  field_simp [hs_pos.ne', hv_pos.ne']
  nlinarith [hs_sq]

/-- Partial derivative `r_u(u, v) = (-sin u / v, cos u / v, 0)` along `pseudosphereR`. -/
theorem hasDerivAt_u_pseudosphereR (u v : ℝ) :
    HasDerivAt (fun s ↦ pseudosphereR s v) ![-Real.sin u / v, Real.cos u / v, 0] u := by
  simpa only [pseudosphereR_def] using hasDerivAt_pi3
    ((Real.hasDerivAt_cos u).div_const v)
    ((Real.hasDerivAt_sin u).div_const v)
    (hasDerivAt_const u _)

/-- Coordinate formula for `r_u = deriv (fun s ↦ pseudosphereR s v) u`. -/
theorem deriv_u_pseudosphereR (u v : ℝ) :
    deriv (fun s ↦ pseudosphereR s v) u = ![-Real.sin u / v, Real.cos u / v, 0] :=
  (hasDerivAt_u_pseudosphereR u v).deriv

/-- Partial derivative `r_v(u, v) = (-cos u / v², -sin u / v², √(v² - 1) / v²)` for `1 < v`. -/
theorem hasDerivAt_v_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    HasDerivAt (fun t ↦ pseudosphereR u t)
      ![-(Real.cos u / v ^ 2), -(Real.sin u / v ^ 2), Real.sqrt (v ^ 2 - 1) / v ^ 2] v := by
  have hv_pos : 0 < v := by linarith
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv_pos.ne'
  have h0 : HasDerivAt (fun t : ℝ ↦ Real.cos u / t) (-(Real.cos u / v ^ 2)) v := by
    have h1 := hinv.const_mul (Real.cos u)
    convert h1 using 1
    · funext t; exact (div_eq_mul_inv _ _).symm
    · ring
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin u / t) (-(Real.sin u / v ^ 2)) v := by
    have h1' := hinv.const_mul (Real.sin u)
    convert h1' using 1
    · funext t; exact (div_eq_mul_inv _ _).symm
    · ring
  simpa only [pseudosphereR_def] using hasDerivAt_pi3 h0 h1 (hasDerivAt_tractricoid_z hv)

/-- Coordinate formula for `r_v = deriv (fun t ↦ pseudosphereR u t) v` when `1 < v`. -/
theorem deriv_v_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    deriv (fun t ↦ pseudosphereR u t) v =
      ![-(Real.cos u / v ^ 2), -(Real.sin u / v ^ 2), Real.sqrt (v ^ 2 - 1) / v ^ 2] :=
  (hasDerivAt_v_pseudosphereR u hv).deriv

/-- Squared norm `r_u · r_u = 1 / v²`. -/
theorem dotProduct_deriv_u_pseudosphereR (u v : ℝ) :
    dotProduct (deriv (fun s ↦ pseudosphereR s v) u) (deriv (fun s ↦ pseudosphereR s v) u) =
      1 / v ^ 2 := by
  rw [deriv_u_pseudosphereR]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (1 / v ^ 2) * Real.sin_sq_add_cos_sq u

/-- Squared norm `r_v · r_v = 1 / v²` for `1 < v`. -/
theorem dotProduct_deriv_v_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    dotProduct (deriv (fun t ↦ pseudosphereR u t) v) (deriv (fun t ↦ pseudosphereR u t) v) =
      1 / v ^ 2 := by
  have hv_pos : 0 < v := by linarith
  have hs_sq : Real.sqrt (v ^ 2 - 1) ^ 2 = v ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  rw [deriv_v_pseudosphereR u hv]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hv_pos.ne']
  linear_combination Real.cos_sq_add_sin_sq u + hs_sq

/-- Norm `|r_u| = 1 / v` for `1 < v` (Eq. B3). -/
theorem norm_toEuclidean3_deriv_u_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    ‖toEuclidean3 (deriv (fun s ↦ pseudosphereR s v) u)‖ = 1 / v := by
  have hv_pos : 0 < v := by linarith
  rw [norm_toEuclidean3_eq_sqrt_dotProduct, dotProduct_deriv_u_pseudosphereR,
    show (1 : ℝ) / v ^ 2 = (1 / v) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Norm `|r_v| = 1 / v` for `1 < v` (Eq. B3). -/
theorem norm_toEuclidean3_deriv_v_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    ‖toEuclidean3 (deriv (fun t ↦ pseudosphereR u t) v)‖ = 1 / v := by
  have hv_pos : 0 < v := by linarith
  rw [norm_toEuclidean3_eq_sqrt_dotProduct, dotProduct_deriv_v_pseudosphereR u hv,
    show (1 : ℝ) / v ^ 2 = (1 / v) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Orthogonality `r_u · r_v = 0` for `1 < v`. -/
theorem dotProduct_deriv_u_deriv_v_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    dotProduct (deriv (fun s ↦ pseudosphereR s v) u) (deriv (fun t ↦ pseudosphereR u t) v) = 0 := by
  rw [deriv_u_pseudosphereR, deriv_v_pseudosphereR u hv]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The Beltrami parametrization `(u, v) ↦ pseudosphereR u v` is an isothermal coordinate chart
(Eq. 24) on `v > 1`. -/
theorem isIsothermalChart_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    IsIsothermalChart pseudosphereR u v where
  orth := dotProduct_deriv_u_deriv_v_pseudosphereR u hv
  equal_norm := by
    rw [dotProduct_deriv_u_pseudosphereR, dotProduct_deriv_v_pseudosphereR u hv]
  nondeg := fun h0 ↦ by
    have hdot := dotProduct_deriv_u_pseudosphereR u v
    rw [h0, dotProduct_zero] at hdot
    have hv_pos : 0 < v := by linarith
    have hpos : (0 : ℝ) < 1 / v ^ 2 := by positivity
    linarith

end ParametrizationAndDerivatives

/-! ### 2. Coordinate moving frame `(e_u, e_v, ν)` (Eqs. 62a–c) -/

section CoordinateFrame

/-- First coordinate tangent unit vector `e_u(u) = (-sin u, cos u, 0)` (Eq. 62a). -/
def psEu (u : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin u, Real.cos u, 0]

/-- Second coordinate tangent unit vector `e_v(u, v) = (-cos u / v, -sin u / v, √(v² - 1) / v)`
(Eq. 62b). -/
def psEv (u v : ℝ) : Fin 3 → ℝ :=
  ![-(Real.cos u / v), -(Real.sin u / v), Real.sqrt (v ^ 2 - 1) / v]

/-- Coordinate unit normal `ν(u, v) = (√(v² - 1) / v cos u, √(v² - 1) / v sin u, 1 / v)`
(Eq. 62c). -/
def psNormal (u v : ℝ) : Fin 3 → ℝ :=
  ![(Real.sqrt (v ^ 2 - 1) / v) * Real.cos u, (Real.sqrt (v ^ 2 - 1) / v) * Real.sin u, 1 / v]

theorem psEu_def (u : ℝ) : psEu u = ![-Real.sin u, Real.cos u, 0] := by rfl

theorem psEv_def (u v : ℝ) :
    psEv u v = ![-(Real.cos u / v), -(Real.sin u / v), Real.sqrt (v ^ 2 - 1) / v] := by rfl

theorem psNormal_def (u v : ℝ) :
    psNormal u v =
      ![(Real.sqrt (v ^ 2 - 1) / v) * Real.cos u,
        (Real.sqrt (v ^ 2 - 1) / v) * Real.sin u, 1 / v] := by rfl

@[simp]
theorem psEu_apply (u : ℝ) (i : Fin 3) :
    psEu u i = ![-Real.sin u, Real.cos u, 0] i := by rfl

@[simp]
theorem psEv_apply (u v : ℝ) (i : Fin 3) :
    psEv u v i = ![-(Real.cos u / v), -(Real.sin u / v), Real.sqrt (v ^ 2 - 1) / v] i := by rfl

@[simp]
theorem psNormal_apply (u v : ℝ) (i : Fin 3) :
    psNormal u v i =
      ![(Real.sqrt (v ^ 2 - 1) / v) * Real.cos u,
        (Real.sqrt (v ^ 2 - 1) / v) * Real.sin u, 1 / v] i := by rfl

/-- On the rim `v = 1`, `psEv u 1` points radially inward and `psNormal u 1 = e₃`. -/
theorem psEv_rim (u : ℝ) : psEv u 1 = ![-Real.cos u, -Real.sin u, 0] := by
  ext i
  fin_cases i <;> simp [psEv_apply]

theorem psNormal_rim (u : ℝ) : psNormal u 1 = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [psNormal_apply]

/-- Relation `r_u = (1 / v) • e_u`. -/
theorem deriv_u_pseudosphereR_eq_smul_psEu (u v : ℝ) :
    deriv (fun s ↦ pseudosphereR s v) u = (1 / v) • psEu u := by
  rw [deriv_u_pseudosphereR]
  ext i
  fin_cases i <;> simp [psEu_apply] <;> ring

/-- Relation `r_v = (1 / v) • e_v` for `1 < v`. -/
theorem deriv_v_pseudosphereR_eq_smul_psEv (u : ℝ) {v : ℝ} (hv : 1 < v) :
    deriv (fun t ↦ pseudosphereR u t) v = (1 / v) • psEv u v := by
  rw [deriv_v_pseudosphereR u hv]
  ext i
  fin_cases i <;> simp [psEv_apply] <;> ring

theorem isUnitNormal_psEu (u : ℝ) : IsUnitNormal (psEu u) := by
  rw [isUnitNormal_def]
  simp only [psEu_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination Real.sin_sq_add_cos_sq u

theorem isUnitNormal_psEv (u : ℝ) {v : ℝ} (hv : 1 < v) : IsUnitNormal (psEv u v) := by
  have hv_pos : 0 < v := by linarith
  have hs_sq : Real.sqrt (v ^ 2 - 1) ^ 2 = v ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  rw [isUnitNormal_def]
  simp only [psEv_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hv_pos.ne']
  linear_combination Real.cos_sq_add_sin_sq u + hs_sq

theorem isUnitNormal_psNormal (u : ℝ) {v : ℝ} (hv : 1 < v) : IsUnitNormal (psNormal u v) := by
  have hv_pos : 0 < v := by linarith
  have hs_sq : Real.sqrt (v ^ 2 - 1) ^ 2 = v ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  rw [isUnitNormal_def]
  simp only [psNormal_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hv_pos.ne']
  rw [Real.cos_sq_add_sin_sq, mul_one, hs_sq]
  ring

theorem dotProduct_psEu_psEv (u v : ℝ) : dotProduct (psEu u) (psEv u v) = 0 := by
  simp only [psEu_def, psEv_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem crossProduct_psEu_psEv (u : ℝ) {v : ℝ} (hv : 1 < v) :
    crossProduct (psEu u) (psEv u v) = psNormal u v := by
  have hv_pos : 0 < v := by linarith
  ext i
  fin_cases i <;> simp [psEu_def, psEv_def, crossProduct]
  · ring
  · ring
  · field_simp [hv_pos.ne']
    nlinarith [Real.sin_sq_add_cos_sq u]

/-- For every `(u, v)` with `1 < v`, `(psEu u, psEv u v, psNormal u v)` is an oriented surface
frame (Eqs. 62a–c). -/
theorem isOrientedSurfaceFrame_psFrame (u : ℝ) {v : ℝ} (hv : 1 < v) :
    IsOrientedSurfaceFrame (psEu u) (psEv u v) (psNormal u v) where
  unit_e₁ := isUnitNormal_psEu u
  unit_e₂ := isUnitNormal_psEv u hv
  unit_ν := isUnitNormal_psNormal u hv
  orth_e₁_e₂ := dotProduct_psEu_psEv u v
  cross_e₁_e₂ := crossProduct_psEu_psEv u hv

end CoordinateFrame

/-! ### 3. Intrinsic chart gradient `psGrad`, gliding laws, and Gaussian curvature `K = -1` -/

section GlidingLawsAndCurvature

/-- Intrinsic coordinate surface-gradient operator on the pseudosphere `(u, v)` chart:
`psGrad u v f = v • (∂_u f ⊗ e_u) + v • (∂_v f ⊗ e_v)`. -/
def psGrad (u v : ℝ) (f : ℝ → ℝ → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  v • Matrix.vecMulVec (deriv (fun s ↦ f s v) u) (psEu u) +
    v • Matrix.vecMulVec (deriv (fun t ↦ f u t) v) (psEv u v)

theorem psGrad_def (u v : ℝ) (f : ℝ → ℝ → Fin 3 → ℝ) :
    psGrad u v f = v • Matrix.vecMulVec (deriv (fun s ↦ f s v) u) (psEu u) +
      v • Matrix.vecMulVec (deriv (fun t ↦ f u t) v) (psEv u v) := by rfl

@[simp]
theorem psGrad_apply (u v : ℝ) (f : ℝ → ℝ → Fin 3 → ℝ) (i j : Fin 3) :
    psGrad u v f i j =
      v * (deriv (fun s ↦ f s v) u i * psEu u j) +
        v * (deriv (fun t ↦ f u t) v i * psEv u v j) := by rfl

/-- `psGrad u v f` annihilates the unit normal `psNormal u v`. -/
theorem psGrad_mulVec_psNormal (u : ℝ) {v : ℝ} (hv : 1 < v) (f : ℝ → ℝ → Fin 3 → ℝ) :
    psGrad u v f *ᵥ psNormal u v = 0 := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have h1 : dotProduct (psEu u) (psNormal u v) = 0 := by
    rw [dotProduct_comm]; exact hf.orth_ν_e₁
  have h2 : dotProduct (psEv u v) (psNormal u v) = 0 := by
    rw [dotProduct_comm]; exact hf.orth_ν_e₂
  rw [psGrad_def, add_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real]
  simp only [h1, h2, zero_smul, smul_zero, add_zero]

/-- `psGrad u v f` acts on `psEu u` as `v • ∂_u f`. -/
theorem psGrad_mulVec_psEu (u : ℝ) {v : ℝ} (hv : 1 < v) (f : ℝ → ℝ → Fin 3 → ℝ) :
    psGrad u v f *ᵥ psEu u = v • deriv (fun s ↦ f s v) u := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  rw [psGrad_def, add_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, hf.unit_e₁.dotProduct_self, hf.orth_e₂_e₁, one_smul, zero_smul,
    smul_zero, add_zero]

/-- `psGrad u v f` acts on `psEv u v` as `v • ∂_v f`. -/
theorem psGrad_mulVec_psEv (u : ℝ) {v : ℝ} (hv : 1 < v) (f : ℝ → ℝ → Fin 3 → ℝ) :
    psGrad u v f *ᵥ psEv u v = v • deriv (fun t ↦ f u t) v := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  rw [psGrad_def, add_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, hf.orth_e₁_e₂, hf.unit_e₂.dotProduct_self, zero_smul, smul_zero,
    one_smul, zero_add]

private lemma differentiableAt_pseudosphereR {u v : ℝ} (hv : 1 < v) :
    DifferentiableAt ℝ (Function.uncurry pseudosphereR) (u, v) := by
  have hv_pos : (fun p : ℝ × ℝ ↦ p.2) (u, v) ≠ 0 := by change v ≠ 0; linarith
  have hvsq : 0 < v ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr hvsq
  have hlog_pos : (fun p : ℝ × ℝ ↦ p.2 + Real.sqrt (p.2 ^ 2 - 1)) (u, v) ≠ 0 := by
    change v + Real.sqrt (v ^ 2 - 1) ≠ 0; linarith
  have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (u, v) := differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (u, v) := differentiableAt_snd
  have hsqrt : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 - 1)) (u, v) :=
    ((hsnd.pow 2).sub (differentiableAt_const 1)).sqrt hvsq.ne'
  rw [show Function.uncurry pseudosphereR = fun p : ℝ × ℝ ↦ ![Real.cos p.1 / p.2,
      Real.sin p.1 / p.2, Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 1)) -
        Real.sqrt (p.2 ^ 2 - 1) / p.2] from funext fun p ↦ pseudosphereR_def p.1 p.2]
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · convert (hfst.cos).fun_mul (hsnd.fun_inv hv_pos) using 1
    funext x; simp [div_eq_mul_inv]
  · convert (hfst.sin).fun_mul (hsnd.fun_inv hv_pos) using 1
    funext x; simp [div_eq_mul_inv]
  · convert
      ((hsnd.fun_add hsqrt).log hlog_pos).fun_sub (hsqrt.fun_mul (hsnd.fun_inv hv_pos)) using 1
    funext x; simp [div_eq_mul_inv]

private lemma hasDerivAt_comp_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {u v : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (u t, v t))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun τ ↦ g (u τ, v τ))
      (deriv u t • deriv (fun s ↦ g (s, v t)) (u t) +
        deriv v t • deriv (fun s ↦ g (u t, s)) (v t)) t := by
  have hpair : HasDerivAt (fun τ ↦ (u τ, v τ)) (deriv u t, deriv v t) t :=
    hu.hasDerivAt.prodMk hv.hasDerivAt
  have hcomp : HasDerivAt (fun τ ↦ g (u τ, v τ))
      (fderiv ℝ g (u t, v t) (deriv u t, deriv v t)) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hpair
  have hu_par : deriv (fun s ↦ g (s, v t)) (u t) = fderiv ℝ g (u t, v t) (1, 0) := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, v t)) ((1 : ℝ), (0 : ℝ)) (u t) :=
      (hasDerivAt_id' (u t)).prodMk (hasDerivAt_const (u t) (v t))
    exact (hg.hasFDerivAt.comp_hasDerivAt (u t) hp).deriv
  have hv_par : deriv (fun s ↦ g (u t, s)) (v t) = fderiv ℝ g (u t, v t) (0, 1) := by
    have hp : HasDerivAt (fun s : ℝ ↦ (u t, s)) ((0 : ℝ), (1 : ℝ)) (v t) :=
      (hasDerivAt_const (v t) (u t)).prodMk (hasDerivAt_id' (v t))
    exact (hg.hasFDerivAt.comp_hasDerivAt (v t) hp).deriv
  have hlin : fderiv ℝ g (u t, v t) (deriv u t, deriv v t) =
      deriv u t • fderiv ℝ g (u t, v t) (1, 0) +
        deriv v t • fderiv ℝ g (u t, v t) (0, 1) := by
    have hvec : (deriv u t, deriv v t) =
        deriv u t • ((1 : ℝ), (0 : ℝ)) + deriv v t • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hvec, map_add, map_smul, map_smul]
  rw [hlin, ← hu_par, ← hv_par] at hcomp
  exact hcomp

/-- Velocity vector of a curve `τ ↦ pseudosphereR (u τ) (v τ)` on the pseudosphere (Eq. B4):
`r'(t) = (u'(t) / v(t)) • e_u + (v'(t) / v(t)) • e_v`. -/
theorem deriv_comp_pseudosphereR {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) (hv1 : 1 < v t) :
    deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t =
      (deriv u t / v t) • psEu (u t) + (deriv v t / v t) • psEv (u t) (v t) := by
  have hcomp := hasDerivAt_comp_pair (differentiableAt_pseudosphereR hv1) hu hv
  change HasDerivAt (fun τ ↦ pseudosphereR (u τ) (v τ)) _ t at hcomp
  rw [hcomp.deriv]
  change deriv u t • deriv (fun s ↦ pseudosphereR s (v t)) (u t) +
      deriv v t • deriv (fun s ↦ pseudosphereR (u t) s) (v t) = _
  rw [deriv_u_pseudosphereR_eq_smul_psEu, deriv_v_pseudosphereR_eq_smul_psEv (u t) hv1,
    smul_smul, smul_smul]
  simp only [mul_one_div]

/-- Curve-consistency of `psGrad` (matching Eq. 2 & Appendix B): along any differentiable curve
`τ ↦ (u τ, v τ)` with `1 < v t`, `(f (u t) (v t))' = psGrad (u t) (v t) f *ᵥ (r (u t) (v t))'`. -/
theorem deriv_comp_eq_psGrad_mulVec {f : ℝ → ℝ → Fin 3 → ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (u t, v t))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) (hv1 : 1 < v t) :
    deriv (fun τ ↦ f (u τ) (v τ)) t =
      psGrad (u t) (v t) f *ᵥ deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t := by
  have hvp : v t ≠ 0 := by linarith
  have hcomp := (hasDerivAt_comp_pair hf hu hv).deriv
  change deriv (fun τ ↦ f (u τ) (v τ)) t = _ at hcomp
  rw [deriv_comp_pseudosphereR hu hv hv1, mulVec_add, mulVec_smul, mulVec_smul,
    psGrad_mulVec_psEu (u t) hv1, psGrad_mulVec_psEv (u t) hv1, smul_smul, smul_smul,
    div_mul_cancel₀ _ hvp, div_mul_cancel₀ _ hvp]
  exact hcomp

/-- Ambient-extension equivalence: if an ambient vector field `F : (Fin 3 → ℝ) → Fin 3 → ℝ`
is differentiable at `pseudosphereR u v` and agrees with `f` along the coordinate lines near
`(u, v)`, then `dirVecSurfaceGrad (psNormal u v) F (pseudosphereR u v) = psGrad u v f`. -/
theorem dirVecSurfaceGrad_eq_psGrad {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {f : ℝ → ℝ → Fin 3 → ℝ}
    {u v : ℝ} (hv : 1 < v) (hF : DifferentiableAt ℝ F (pseudosphereR u v))
    (hFu : (fun s ↦ F (pseudosphereR s v)) =ᶠ[nhds u] fun s ↦ f s v)
    (hFv : (fun t ↦ F (pseudosphereR u t)) =ᶠ[nhds v] fun t ↦ f u t) :
    dirVecSurfaceGrad (psNormal u v) F (pseudosphereR u v) = psGrad u v f := by
  have hv_ne : v ≠ 0 := by linarith
  have hfr := isOrientedSurfaceFrame_psFrame u hv
  set M := dirVecSurfaceGrad (psNormal u v) F (pseudosphereR u v)
  have hMu : M *ᵥ psEu u = v • deriv (fun s ↦ f s v) u := by
    have hcomp : HasDerivAt (fun s ↦ F (pseudosphereR s v))
        (fderiv ℝ F (pseudosphereR u v) (deriv (fun s ↦ pseudosphereR s v) u)) u :=
      hF.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_u_pseudosphereR u v).differentiableAt.hasDerivAt
    have hder : deriv (fun s ↦ f s v) u =
        (1 / v) • (ambientJacobian F (pseudosphereR u v) *ᵥ psEu u) := by
      rw [← hFu.deriv_eq, hcomp.deriv, fderiv_apply_eq_ambientJacobian_mulVec hF,
        deriv_u_pseudosphereR_eq_smul_psEu, mulVec_smul]
    have hM_eu : M *ᵥ psEu u = ambientJacobian F (pseudosphereR u v) *ᵥ psEu u := by
      rw [show M = ambientJacobian F (pseudosphereR u v) * tangentProj (psNormal u v) from rfl,
        ← mulVec_mulVec, tangentProj_mulVec_eq_self hfr.tang_e₁]
    rw [hM_eu, hder, smul_smul, mul_one_div, div_self hv_ne, one_smul]
  have hMv : M *ᵥ psEv u v = v • deriv (fun t ↦ f u t) v := by
    have hcomp : HasDerivAt (fun t ↦ F (pseudosphereR u t))
        (fderiv ℝ F (pseudosphereR u v) (deriv (fun t ↦ pseudosphereR u t) v)) v :=
      hF.hasFDerivAt.comp_hasDerivAt v
        (hasDerivAt_v_pseudosphereR u hv).differentiableAt.hasDerivAt
    have hder : deriv (fun t ↦ f u t) v =
        (1 / v) • (ambientJacobian F (pseudosphereR u v) *ᵥ psEv u v) := by
      rw [← hFv.deriv_eq, hcomp.deriv, fderiv_apply_eq_ambientJacobian_mulVec hF,
        deriv_v_pseudosphereR_eq_smul_psEv u hv, mulVec_smul]
    have hM_ev : M *ᵥ psEv u v = ambientJacobian F (pseudosphereR u v) *ᵥ psEv u v := by
      rw [show M = ambientJacobian F (pseudosphereR u v) * tangentProj (psNormal u v) from rfl,
        ← mulVec_mulVec, tangentProj_mulVec_eq_self hfr.tang_e₂]
    rw [hM_ev, hder, smul_smul, mul_one_div, div_self hv_ne, one_smul]
  have hMn : M *ᵥ psNormal u v = 0 := dirVecSurfaceGrad_mulVec_normal hfr.unit_ν F _
  have htriad := orthonormal_triad_sum_vecMulVec hfr.unit_ν hfr.unit_e₁ hfr.unit_e₂
    hfr.orth_e₁_e₂ hfr.tang_e₁ hfr.tang_e₂
  calc M = M * 1 := (Matrix.mul_one M).symm
    _ = M * (Matrix.vecMulVec (psEu u) (psEu u) + Matrix.vecMulVec (psEv u v) (psEv u v) +
          Matrix.vecMulVec (psNormal u v) (psNormal u v)) := by rw [htriad]
    _ = Matrix.vecMulVec (M *ᵥ psEu u) (psEu u) +
          Matrix.vecMulVec (M *ᵥ psEv u v) (psEv u v) +
          Matrix.vecMulVec (M *ᵥ psNormal u v) (psNormal u v) := by
        simp only [Matrix.mul_add, Matrix.mul_vecMulVec]
    _ = psGrad u v f := by
        rw [hMu, hMv, hMn, zero_vecMulVec, add_zero, smul_vecMulVec, smul_vecMulVec, psGrad_def]

private lemma deriv_u_psEu (u : ℝ) :
    deriv psEu u = ![-Real.cos u, -Real.sin u, 0] := by
  have hd : HasDerivAt (fun t ↦ ![-Real.sin t, Real.cos t, 0])
      ![-Real.cos u, -Real.sin u, 0] u := by
    refine hasDerivAt_pi3 ?_ (Real.hasDerivAt_cos u) (hasDerivAt_const u _)
    convert (Real.hasDerivAt_sin u).neg using 1
  rw [show psEu = fun t ↦ ![-Real.sin t, Real.cos t, 0] from funext psEu_def]
  exact hd.deriv

private lemma deriv_u_psEv (u v : ℝ) :
    deriv (fun s ↦ psEv s v) u = ![Real.sin u / v, -(Real.cos u / v), 0] := by
  have h0 : HasDerivAt (fun s ↦ -(Real.cos s / v)) (Real.sin u / v) u := by
    convert ((Real.hasDerivAt_cos u).div_const v).neg using 1
    ring
  have h1 : HasDerivAt (fun s ↦ -(Real.sin s / v)) (-(Real.cos u / v)) u := by
    convert ((Real.hasDerivAt_sin u).div_const v).neg using 1
  have hd : HasDerivAt (fun s ↦ ![-(Real.cos s / v), -(Real.sin s / v), Real.sqrt (v ^ 2 - 1) / v])
      ![Real.sin u / v, -(Real.cos u / v), 0] u :=
    hasDerivAt_pi3 h0 h1 (hasDerivAt_const u _)
  rw [show (fun s ↦ psEv s v) =
      fun s ↦ ![-(Real.cos s / v), -(Real.sin s / v), Real.sqrt (v ^ 2 - 1) / v] from
    funext fun s ↦ psEv_def s v]
  exact hd.deriv

private lemma deriv_v_psEv (u : ℝ) {v : ℝ} (hv : 1 < v) :
    deriv (fun t ↦ psEv u t) v =
      ![Real.cos u / v ^ 2, Real.sin u / v ^ 2, 1 / (v ^ 2 * Real.sqrt (v ^ 2 - 1))] := by
  have hv_pos : 0 < v := by linarith
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv_pos.ne'
  have h0 : HasDerivAt (fun t ↦ -(Real.cos u / t)) (Real.cos u / v ^ 2) v := by
    have h := (hinv.const_mul (Real.cos u)).neg
    convert h using 1
    · funext t; change -(Real.cos u / t) = -(Real.cos u * t⁻¹); rw [div_eq_mul_inv]
    · ring
  have h1 : HasDerivAt (fun t ↦ -(Real.sin u / t)) (Real.sin u / v ^ 2) v := by
    have h := (hinv.const_mul (Real.sin u)).neg
    convert h using 1
    · funext t; change -(Real.sin u / t) = -(Real.sin u * t⁻¹); rw [div_eq_mul_inv]
    · ring
  have hd := hasDerivAt_pi3 h0 h1 (hasDerivAt_sqrt_sq_sub_one_div hv)
  rw [show (fun t ↦ psEv u t) =
      fun t ↦ ![-(Real.cos u / t), -(Real.sin u / t), Real.sqrt (t ^ 2 - 1) / t] from
    funext fun t ↦ psEv_def u t]
  exact hd.deriv

private lemma deriv_u_psNormal (u v : ℝ) :
    deriv (fun s ↦ psNormal s v) u =
      ![-((Real.sqrt (v ^ 2 - 1) / v) * Real.sin u),
        (Real.sqrt (v ^ 2 - 1) / v) * Real.cos u, 0] := by
  have hd : HasDerivAt
      (fun s ↦ ![(Real.sqrt (v ^ 2 - 1) / v) * Real.cos s,
        (Real.sqrt (v ^ 2 - 1) / v) * Real.sin s, 1 / v])
      ![-((Real.sqrt (v ^ 2 - 1) / v) * Real.sin u),
        (Real.sqrt (v ^ 2 - 1) / v) * Real.cos u, 0] u :=
    hasDerivAt_pi3
      (by simpa [mul_neg] using (Real.hasDerivAt_cos u).const_mul (Real.sqrt (v ^ 2 - 1) / v))
      ((Real.hasDerivAt_sin u).const_mul (Real.sqrt (v ^ 2 - 1) / v))
      (hasDerivAt_const u _)
  rw [show (fun s ↦ psNormal s v) =
      fun s ↦ ![(Real.sqrt (v ^ 2 - 1) / v) * Real.cos s,
        (Real.sqrt (v ^ 2 - 1) / v) * Real.sin s, 1 / v] from
    funext fun s ↦ psNormal_def s v]
  exact hd.deriv

private lemma deriv_v_psNormal (u : ℝ) {v : ℝ} (hv : 1 < v) :
    deriv (fun t ↦ psNormal u t) v =
      ![Real.cos u / (v ^ 2 * Real.sqrt (v ^ 2 - 1)),
        Real.sin u / (v ^ 2 * Real.sqrt (v ^ 2 - 1)), -(1 / v ^ 2)] := by
  have hv_pos : 0 < v := by linarith
  have h2div := hasDerivAt_sqrt_sq_sub_one_div hv
  have h0 : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (t ^ 2 - 1) / t) * Real.cos u)
      (Real.cos u / (v ^ 2 * Real.sqrt (v ^ 2 - 1))) v := by
    convert h2div.mul_const (Real.cos u) using 1
    ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (t ^ 2 - 1) / t) * Real.sin u)
      (Real.sin u / (v ^ 2 * Real.sqrt (v ^ 2 - 1))) v := by
    convert h2div.mul_const (Real.sin u) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / v ^ 2)) v := by
    have h := hasDerivAt_inv hv_pos.ne'
    convert h using 1
    · funext t; rw [one_div]
    · ring
  have hd := hasDerivAt_pi3 h0 h1 h2
  rw [show (fun t ↦ psNormal u t) =
      fun t ↦ ![(Real.sqrt (t ^ 2 - 1) / t) * Real.cos u,
        (Real.sqrt (t ^ 2 - 1) / t) * Real.sin u, 1 / t] from
    funext fun t ↦ psNormal_def u t]
  exact hd.deriv

/-- First gliding law (Eq. 63a): `∇_s e_u = e_v ⊗ e_u - √(v² - 1) ν ⊗ e_u` for `1 < v`. -/
theorem psGrad_psEu (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psGrad u v (fun s _ ↦ psEu s) =
      Matrix.vecMulVec (psEv u v) (psEu u) -
        Real.sqrt (v ^ 2 - 1) • Matrix.vecMulVec (psNormal u v) (psEu u) := by
  have hv_pos : 0 < v := by linarith
  have hs_sq : Real.sqrt (v ^ 2 - 1) ^ 2 = v ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hvec : v • deriv psEu u = psEv u v - Real.sqrt (v ^ 2 - 1) • psNormal u v := by
    rw [deriv_u_psEu]
    ext i
    fin_cases i <;> simp [psEv_apply, psNormal_apply]
    · field_simp [hv_pos.ne']
      rw [hs_sq]; ring
    · field_simp [hv_pos.ne']
      rw [hs_sq]; ring
    · ring
  rw [psGrad_def]
  have hdv : deriv (fun _ : ℝ ↦ psEu u) v = 0 := deriv_const v (psEu u)
  rw [hdv, Matrix.zero_vecMulVec, smul_zero, add_zero, ← smul_vecMulVec, hvec, sub_vecMulVec,
    smul_vecMulVec]

/-- Second gliding law (Eq. 63b): `∇_s e_v = -e_u ⊗ e_u + (1 / √(v² - 1)) ν ⊗ e_v` for `1 < v`. -/
theorem psGrad_psEv (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psGrad u v psEv =
      -Matrix.vecMulVec (psEu u) (psEu u) +
        (1 / Real.sqrt (v ^ 2 - 1)) • Matrix.vecMulVec (psNormal u v) (psEv u v) := by
  have hv_pos : 0 < v := by linarith
  have hs_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hdu : v • deriv (fun s ↦ psEv s v) u = -psEu u := by
    rw [deriv_u_psEv]
    ext i
    fin_cases i <;> simp [psEu_apply] <;> field_simp [hv_pos.ne']
  have hdv : v • deriv (fun t ↦ psEv u t) v = (1 / Real.sqrt (v ^ 2 - 1)) • psNormal u v := by
    rw [deriv_v_psEv u hv]
    ext i
    fin_cases i <;> simp [psNormal_apply] <;> field_simp [hv_pos.ne', hs_pos.ne']
  rw [psGrad_def, ← smul_vecMulVec, ← smul_vecMulVec, hdu, hdv, neg_vecMulVec, smul_vecMulVec]

/-- Third gliding law (Eq. 63c):
`∇_s ν = √(v² - 1) e_u ⊗ e_u - (1 / √(v² - 1)) e_v ⊗ e_v` for `1 < v`. -/
theorem psGrad_psNormal (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psGrad u v psNormal =
      Real.sqrt (v ^ 2 - 1) • Matrix.vecMulVec (psEu u) (psEu u) -
        (1 / Real.sqrt (v ^ 2 - 1)) • Matrix.vecMulVec (psEv u v) (psEv u v) := by
  have hv_pos : 0 < v := by linarith
  have hs_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hdu : v • deriv (fun s ↦ psNormal s v) u = Real.sqrt (v ^ 2 - 1) • psEu u := by
    rw [deriv_u_psNormal]
    ext i
    fin_cases i <;> simp [psEu_apply] <;> field_simp [hv_pos.ne']
  have hdv : v • deriv (fun t ↦ psNormal u t) v = -(1 / Real.sqrt (v ^ 2 - 1)) • psEv u v := by
    rw [deriv_v_psNormal u hv]
    ext i
    fin_cases i <;> simp [psEv_apply] <;> field_simp [hv_pos.ne', hs_pos.ne']
  rw [psGrad_def, ← smul_vecMulVec, ← smul_vecMulVec, hdu, hdv, smul_vecMulVec, smul_vecMulVec,
    neg_smul, ← sub_eq_add_neg]

/-- Spin connector `c = e_u` of the pseudosphere coordinate moving frame `(e_u, e_v, ν)`. -/
def psSpinConnector (u : ℝ) : Fin 3 → ℝ := psEu u

/-- Curvature connector `d_u = -√(v² - 1) e_u` of the pseudosphere coordinate frame. -/
def psCurvConnectorU (u v : ℝ) : Fin 3 → ℝ := -Real.sqrt (v ^ 2 - 1) • psEu u

/-- Curvature connector `d_v = (1 / √(v² - 1)) e_v` of the pseudosphere coordinate frame. -/
def psCurvConnectorV (u v : ℝ) : Fin 3 → ℝ := (1 / Real.sqrt (v ^ 2 - 1)) • psEv u v

theorem psSpinConnector_def (u : ℝ) : psSpinConnector u = psEu u := by rfl

theorem psCurvConnectorU_def (u v : ℝ) :
    psCurvConnectorU u v = -Real.sqrt (v ^ 2 - 1) • psEu u := by rfl

theorem psCurvConnectorV_def (u v : ℝ) :
    psCurvConnectorV u v = (1 / Real.sqrt (v ^ 2 - 1)) • psEv u v := by rfl

/-- The coordinate curvature tensor `∇_s ν = psGrad u v psNormal` is symmetric for `1 < v`
(Eq. 63c). -/
theorem transpose_psGrad_psNormal (u : ℝ) {v : ℝ} (hv : 1 < v) :
    (psGrad u v psNormal)ᵀ = psGrad u v psNormal := by
  rw [psGrad_psNormal u hv, transpose_sub, transpose_smul, transpose_smul,
    Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec]

/-- For `1 < v`, `psGrad u v psNormal` is a Weingarten matrix with respect to `psNormal u v`. -/
theorem isWeingartenMatrix_psGrad_psNormal (u : ℝ) {v : ℝ} (hv : 1 < v) :
    IsWeingartenMatrix (psNormal u v) (psGrad u v psNormal) :=
  ⟨transpose_psGrad_psNormal u hv, psGrad_mulVec_psNormal u hv psNormal⟩

/-- Connector tangentiality and symmetry `d_u · e_v = d_v · e_u = 0` for the pseudosphere
coordinate frame (`1 < v`). -/
theorem psConnectors_tangential_and_symm (u : ℝ) {v : ℝ} (hv : 1 < v) :
    IsTangentialVec (psNormal u v) (psSpinConnector u) ∧
      IsTangentialVec (psNormal u v) (psCurvConnectorU u v) ∧
      IsTangentialVec (psNormal u v) (psCurvConnectorV u v) ∧
      dotProduct (psCurvConnectorU u v) (psEv u v) =
        dotProduct (psCurvConnectorV u v) (psEu u) := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  refine ⟨hf.tang_e₁, ?_, ?_, ?_⟩
  · rw [psCurvConnectorU_def]; exact hf.tang_e₁.smul _
  · rw [psCurvConnectorV_def]; exact hf.tang_e₂.smul _
  · simp only [psCurvConnectorU_def, psCurvConnectorV_def, smul_dotProduct, smul_eq_mul,
      hf.orth_e₁_e₂, hf.orth_e₂_e₁, mul_zero]

/-- Mean curvature `H = (1 / 2) * (√(v² - 1) - 1 / √(v² - 1))` of Beltrami's pseudosphere for
`1 < v`. -/
theorem meanCurvatureFromConnectors_psFrame (u : ℝ) {v : ℝ} (hv : 1 < v) :
    meanCurvatureFromConnectors (psEu u) (psEv u v)
        (psCurvConnectorU u v) (psCurvConnectorV u v) =
      (1 / 2 : ℝ) * (Real.sqrt (v ^ 2 - 1) - 1 / Real.sqrt (v ^ 2 - 1)) := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  rw [meanCurvatureFromConnectors_def, psCurvConnectorU_def, psCurvConnectorV_def,
    neg_smul, neg_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, mul_one, mul_one]
  ring

/-- Beltrami's pseudosphere has constant negative Gaussian curvature `K = -1` everywhere on `1 < v`
(Eq. 12b & Eq. 63c). -/
theorem gaussianCurvatureFromConnectors_psFrame (u : ℝ) {v : ℝ} (hv : 1 < v) :
    gaussianCurvatureFromConnectors (psNormal u v)
        (psCurvConnectorU u v) (psCurvConnectorV u v) = -1 := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have hs_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hdu : IsTangentialVec (psNormal u v) (psCurvConnectorU u v) := by
    rw [psCurvConnectorU_def]; exact hf.tang_e₁.smul _
  have hdv : IsTangentialVec (psNormal u v) (psCurvConnectorV u v) := by
    rw [psCurvConnectorV_def]; exact hf.tang_e₂.smul _
  rw [hf.gaussianCurvatureFromConnectors_eq hdu hdv, psCurvConnectorU_def, psCurvConnectorV_def]
  simp only [neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul,
    hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁,
    mul_one, mul_zero, neg_zero, sub_zero]
  field_simp [hs_pos.ne']

end GlidingLawsAndCurvature

/-! ### 4. Ambient cylindrical shell extension of the pseudosphere moving frame -/

section AmbientShellFrame

/-- Open cylindrical shell `{p ∈ ℝ³ | 0 < p₀² + p₁² < 1}` containing the Beltrami pseudosphere
for all `1 < v` (where `p₀² + p₁² = 1 / v²`). -/
def psShell : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | 0 < p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 < 1}

theorem mem_psShell_iff (p : Fin 3 → ℝ) :
    p ∈ psShell ↔ 0 < p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 < 1 := Iff.rfl

theorem isOpen_psShell : IsOpen psShell :=
  have hρ : Continuous (fun p : Fin 3 → ℝ ↦ p 0 ^ 2 + p 1 ^ 2) :=
    ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
  (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)

theorem pseudosphereR_mem_psShell (u : ℝ) {v : ℝ} (hv : 1 < v) :
    pseudosphereR u v ∈ psShell := by
  have hv_pos : 0 < v := by linarith
  have hsq : pseudosphereR u v 0 ^ 2 + pseudosphereR u v 1 ^ 2 = 1 / v ^ 2 := by
    simp only [pseudosphereR_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hv_pos.ne']
    exact Real.cos_sq_add_sin_sq u
  rw [mem_psShell_iff, hsq]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  nlinarith

/-- Ambient extension `e_u(p) = (-p₁ / r, p₀ / r, 0)` of `psEu` on `psShell`, where
`r = √(p₀² + p₁²)`. -/
def psAmbientEu (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)), p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2), 0]

/-- Ambient extension `e_v(p) = (-p₀, -p₁, √(1 - (p₀² + p₁²)))` of `psEv` on `psShell`. -/
def psAmbientEv (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-p 0, -p 1, Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))]

/-- Ambient extension `ν(p) = ((s / r) p₀, (s / r) p₁, r)` of `psNormal` on `psShell`, where
`r = √(p₀² + p₁²)` and `s = √(1 - (p₀² + p₁²))`. -/
def psAmbientNormal (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 0,
    (Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 1,
    Real.sqrt (p 0 ^ 2 + p 1 ^ 2)]

/-- Ambient extension `d₁(p) = -(s / r) • psAmbientEu p` of `psCurvConnectorU` on `psShell`. -/
def psAmbientCurvU (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) • psAmbientEu p

/-- Ambient extension `d₂(p) = (r / s) • psAmbientEv p` of `psCurvConnectorV` on `psShell`. -/
def psAmbientCurvV (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) / Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))) • psAmbientEv p

theorem psAmbientEu_def (p : Fin 3 → ℝ) :
    psAmbientEu p =
      ![-(p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)), p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2), 0] := by
  rfl

theorem psAmbientEv_def (p : Fin 3 → ℝ) :
    psAmbientEv p = ![-p 0, -p 1, Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))] := by rfl

theorem psAmbientNormal_def (p : Fin 3 → ℝ) :
    psAmbientNormal p =
      ![(Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 0,
        (Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 1,
        Real.sqrt (p 0 ^ 2 + p 1 ^ 2)] := by rfl

theorem psAmbientCurvU_def (p : Fin 3 → ℝ) :
    psAmbientCurvU p =
      -(Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) •
        psAmbientEu p := by rfl

theorem psAmbientCurvV_def (p : Fin 3 → ℝ) :
    psAmbientCurvV p =
      (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) / Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))) •
        psAmbientEv p := by rfl

private lemma sqrt_radSq_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    Real.sqrt (pseudosphereR u v 0 ^ 2 + pseudosphereR u v 1 ^ 2) = 1 / v := by
  have hv_pos : 0 < v := by linarith
  have hsq : pseudosphereR u v 0 ^ 2 + pseudosphereR u v 1 ^ 2 = (1 / v) ^ 2 := by
    simp only [pseudosphereR_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hv_pos.ne']
    exact Real.cos_sq_add_sin_sq u
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma sqrt_one_sub_radSq_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    Real.sqrt (1 - (pseudosphereR u v 0 ^ 2 + pseudosphereR u v 1 ^ 2)) =
      Real.sqrt (v ^ 2 - 1) / v := by
  have hv_pos : 0 < v := by linarith
  have hsq : 1 - (pseudosphereR u v 0 ^ 2 + pseudosphereR u v 1 ^ 2) = (v ^ 2 - 1) / v ^ 2 := by
    simp only [pseudosphereR_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hv_pos.ne']
    linear_combination -(Real.cos_sq_add_sin_sq u)
  rw [hsq, Real.sqrt_div (by nlinarith), Real.sqrt_sq hv_pos.le]

@[simp]
theorem psAmbientEu_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psAmbientEu (pseudosphereR u v) = psEu u := by
  have hv_pos : 0 < v := by linarith
  rw [psAmbientEu_def, sqrt_radSq_pseudosphereR u hv]
  ext i
  fin_cases i
  · simp [psEu_apply, pseudosphereR_apply]; field_simp [hv_pos.ne']
  · simp [psEu_apply, pseudosphereR_apply]; field_simp [hv_pos.ne']
  · simp [psEu_apply]

@[simp]
theorem psAmbientEv_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psAmbientEv (pseudosphereR u v) = psEv u v := by
  rw [psAmbientEv_def, sqrt_one_sub_radSq_pseudosphereR u hv]
  ext i
  fin_cases i <;> simp [psEv_apply, pseudosphereR_apply]

@[simp]
theorem psAmbientNormal_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psAmbientNormal (pseudosphereR u v) = psNormal u v := by
  have hv_pos : 0 < v := by linarith
  rw [psAmbientNormal_def, sqrt_radSq_pseudosphereR u hv, sqrt_one_sub_radSq_pseudosphereR u hv]
  ext i
  fin_cases i
  · simp [psNormal_apply, pseudosphereR_apply]; field_simp [hv_pos.ne']
  · simp [psNormal_apply, pseudosphereR_apply]; field_simp [hv_pos.ne']
  · simp [psNormal_apply]

@[simp]
theorem psAmbientCurvU_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psAmbientCurvU (pseudosphereR u v) = psCurvConnectorU u v := by
  have hv_pos : 0 < v := by linarith
  rw [psAmbientCurvU_def, psAmbientEu_pseudosphereR u hv, psCurvConnectorU_def,
    sqrt_radSq_pseudosphereR u hv, sqrt_one_sub_radSq_pseudosphereR u hv]
  congr 1
  field_simp [hv_pos.ne']

@[simp]
theorem psAmbientCurvV_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psAmbientCurvV (pseudosphereR u v) = psCurvConnectorV u v := by
  have hv_pos : 0 < v := by linarith
  have hs_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  rw [psAmbientCurvV_def, psAmbientEv_pseudosphereR u hv, psCurvConnectorV_def,
    sqrt_radSq_pseudosphereR u hv, sqrt_one_sub_radSq_pseudosphereR u hv]
  congr 1
  field_simp [hv_pos.ne', hs_pos.ne']

/-- Everywhere on the open cylindrical shell `psShell`,
`(psAmbientEu p, psAmbientEv p, psAmbientNormal p)` is an oriented surface frame. -/
theorem isOrientedSurfaceFrame_psAmbientFrame {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    IsOrientedSurfaceFrame (psAmbientEu p) (psAmbientEv p) (psAmbientNormal p) := by
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hr_sq : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
    Real.sq_sqrt hp.1.le
  have hs_sq : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ^ 2 = 1 - (p 0 ^ 2 + p 1 ^ 2) :=
    Real.sq_sqrt (sub_nonneg.mpr hp.2.le)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isUnitNormal_def]
    simp only [psAmbientEu_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hr_ne]
    linarith [hr_sq]
  · rw [isUnitNormal_def]
    simp only [psAmbientEv_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hs_sq]
  · rw [isUnitNormal_def]
    simp only [psAmbientNormal_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hr_ne]
    nlinarith [hr_sq, hs_sq]
  · simp only [psAmbientEu_def, psAmbientEv_def, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · ext i
    fin_cases i <;> simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, crossProduct]
    · ring
    · ring
    · field_simp [hr_ne]
      linarith [hr_sq]

/-- Smoothness (`C²`) of all three ambient pseudosphere frame fields on `psShell`. -/
theorem contDiffAt_psAmbientFrame {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    ContDiffAt ℝ 2 psAmbientEu p ∧
      ContDiffAt ℝ 2 psAmbientEv p ∧
      ContDiffAt ℝ 2 psAmbientNormal p := by
  have h0 : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ q 0) p :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ q 1) p :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).contDiffAt
  have hρsq : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2) p :=
    (h0.pow 2).add (h1.pow 2)
  have hr : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) p :=
    hρsq.sqrt hp.1.ne'
  have hs : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p :=
    (contDiffAt_const.sub hρsq).sqrt (sub_pos.mpr hp.2).ne'
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hinv_r : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) p :=
    hr.inv hr_ne
  refine ⟨contDiffAt_pi.mpr fun i ↦ ?_, contDiffAt_pi.mpr fun i ↦ ?_,
    contDiffAt_pi.mpr fun i ↦ ?_⟩
  · fin_cases i
    · simpa [psAmbientEu_def, div_eq_mul_inv] using (h1.mul hinv_r).neg
    · simpa [psAmbientEu_def, div_eq_mul_inv] using h0.mul hinv_r
    · simpa [psAmbientEu_def] using
        (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) p)
  · fin_cases i
    · simpa [psAmbientEv_def] using h0.neg
    · simpa [psAmbientEv_def] using h1.neg
    · simpa [psAmbientEv_def] using hs
  · fin_cases i
    · simpa [psAmbientNormal_def, div_eq_mul_inv] using (hs.mul hinv_r).mul h0
    · simpa [psAmbientNormal_def, div_eq_mul_inv] using (hs.mul hinv_r).mul h1
    · simpa [psAmbientNormal_def] using hr

private lemma hasFDerivAt_psRadSq (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2)
      ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
        (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)) p := by
  let L0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)
  let L1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)
  refine ((L0.hasFDerivAt.mul L0.hasFDerivAt).add
    (L1.hasFDerivAt.mul L1.hasFDerivAt)).congr_fderiv ?_ |>.congr_of_eventuallyEq <|
      Filter.EventuallyEq.of_eq (funext fun q ↦ by simp [L0, L1, sq])
  ext v
  simp [L0, L1]
  ring

private lemma ambientGrad_psRad {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) p ∧
      ambientGrad (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) p =
        ![p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2),
          p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2), 0] := by
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hd : HasFDerivAt (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2))
      ((1 / (2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) •
        ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
          (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3))) p :=
    (Real.hasDerivAt_sqrt hp.1.ne').comp_hasFDerivAt p (hasFDerivAt_psRadSq p)
  refine ⟨hd.differentiableAt, ?_⟩
  ext j
  rw [ambientGrad_apply, hd.fderiv]
  fin_cases j <;> simp <;> field_simp [hr_ne]

private lemma ambientGrad_psCoRad {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p ∧
      ambientGrad (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p =
        ![-(p 0 / Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))),
          -(p 1 / Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))), 0] := by
  have hs_ne : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hsub : HasFDerivAt (fun q : Fin 3 → ℝ ↦ 1 - (q 0 ^ 2 + q 1 ^ 2))
      (0 - ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
        (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3))) p :=
    (hasFDerivAt_const (1 : ℝ) p).sub (hasFDerivAt_psRadSq p)
  have hd : HasFDerivAt (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)))
      ((1 / (2 * Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)))) •
        (0 - ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
          (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3))))
      p :=
    (Real.hasDerivAt_sqrt (sub_pos.mpr hp.2).ne').comp_hasFDerivAt p hsub
  refine ⟨hd.differentiableAt, ?_⟩
  ext j
  rw [ambientGrad_apply, hd.fderiv]
  fin_cases j <;> simp <;> field_simp [hs_ne]

private lemma ambientGrad_inv_psRad {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) p ∧
      ambientGrad (fun q : Fin 3 → ℝ ↦ (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) p =
        ![-(p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 3),
          -(p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 3), 0] := by
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  obtain ⟨hr_diff, hr_grad⟩ := ambientGrad_psRad hp
  have hd : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹)
      ((-(Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2)⁻¹) •
        fderiv ℝ (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) p) p :=
    (hasDerivAt_inv hr_ne).comp_hasFDerivAt p hr_diff.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  ext j
  rw [ambientGrad_apply, hd.fderiv, smul_apply, ← ambientGrad_apply, hr_grad]
  fin_cases j <;> simp <;> field_simp [hr_ne]

private lemma ambientGrad_psCoRad_mul_inv_psRad {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦
        Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)) * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) p ∧
      ambientGrad (fun q : Fin 3 → ℝ ↦
          Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)) * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) p =
        ![-(p 0 / (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 3 *
              Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)))),
          -(p 1 / (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 3 *
              Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)))), 0] := by
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs_ne : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hr_sq : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
    Real.sq_sqrt hp.1.le
  have hs_sq : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ^ 2 = 1 - (p 0 ^ 2 + p 1 ^ 2) :=
    Real.sq_sqrt (sub_nonneg.mpr hp.2.le)
  obtain ⟨hs_diff, hs_grad⟩ := ambientGrad_psCoRad hp
  obtain ⟨hinv_diff, hinv_grad⟩ := ambientGrad_inv_psRad hp
  refine ⟨hs_diff.fun_mul hinv_diff, ?_⟩
  rw [ambientGrad_mul hs_diff hinv_diff, hs_grad, hinv_grad]
  ext j
  fin_cases j <;> simp
  · field_simp [hr_ne, hs_ne]
    rw [hr_sq, hs_sq]; ring
  · field_simp [hr_ne, hs_ne]
    rw [hr_sq, hs_sq]; ring

private lemma ambientGrad_coord {p : Fin 3 → ℝ} (i : Fin 3) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q i) p ∧
      ambientGrad (fun q : Fin 3 → ℝ ↦ q i) p = Pi.single i 1 := by
  have hproj : (fun q : Fin 3 → ℝ ↦ q i) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i := rfl
  refine ⟨?_, ?_⟩
  · rw [hproj]; exact ContinuousLinearMap.differentiableAt _
  · ext j
    rw [ambientGrad_apply, hproj, ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, eq_comm]

private lemma ambientGrad_coord0 (p : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0) p ∧
      ambientGrad (fun q : Fin 3 → ℝ ↦ q 0) p = ![1, 0, 0] := by
  obtain ⟨hd, hg⟩ := ambientGrad_coord (p := p) 0
  refine ⟨hd, ?_⟩
  rw [hg]; ext j; fin_cases j <;> simp

private lemma ambientGrad_coord1 (p : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 1) p ∧
      ambientGrad (fun q : Fin 3 → ℝ ↦ q 1) p = ![0, 1, 0] := by
  obtain ⟨hd, hg⟩ := ambientGrad_coord (p := p) 1
  refine ⟨hd, ?_⟩
  rw [hg]; ext j; fin_cases j <;> simp

private lemma matrix_eq_of_rows {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h0 : ∀ j, A 0 j = B 0 j) (h1 : ∀ j, A 1 j = B 1 j) (h2 : ∀ j, A 2 j = B 2 j) :
    A = B := by
  ext i j
  fin_cases i
  · exact h0 j
  · exact h1 j
  · exact h2 j

/-- Surface gradients and Cartanian gliding laws of
`(psAmbientEu, psAmbientEv, psAmbientNormal)` on the entire open cylindrical shell `psShell`
(ambient form of Eqs. 63a–c). -/
theorem hasGlidingLaws_psAmbientFrame {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    dirVecSurfaceGrad (psAmbientNormal p) psAmbientEu p =
        Matrix.vecMulVec (psAmbientEv p) (psAmbientEu p) +
          Matrix.vecMulVec (psAmbientNormal p) (psAmbientCurvU p) ∧
      dirVecSurfaceGrad (psAmbientNormal p) psAmbientEv p =
        -Matrix.vecMulVec (psAmbientEu p) (psAmbientEu p) +
          Matrix.vecMulVec (psAmbientNormal p) (psAmbientCurvV p) ∧
      weingartenMap psAmbientNormal p =
        -Matrix.vecMulVec (psAmbientEu p) (psAmbientCurvU p) -
          Matrix.vecMulVec (psAmbientEv p) (psAmbientCurvV p) ∧
      HasGlidingLaws psAmbientEu psAmbientEv psAmbientNormal (psAmbientEu p)
        (psAmbientCurvU p) (psAmbientCurvV p) p := by
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs_ne : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hr_sq : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
    Real.sq_sqrt hp.1.le
  have hs_sq : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ^ 2 = 1 - (p 0 ^ 2 + p 1 ^ 2) :=
    Real.sq_sqrt (sub_nonneg.mpr hp.2.le)
  have hr_4 : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 4 = (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr_sq]
  have hf := isOrientedSurfaceFrame_psAmbientFrame hp
  obtain ⟨h0_diff, h0_grad⟩ := ambientGrad_coord0 p
  obtain ⟨h1_diff, h1_grad⟩ := ambientGrad_coord1 p
  obtain ⟨hr_diff, hr_grad⟩ := ambientGrad_psRad hp
  obtain ⟨hs_diff, hs_grad⟩ := ambientGrad_psCoRad hp
  obtain ⟨hinv_diff, hinv_grad⟩ := ambientGrad_inv_psRad hp
  obtain ⟨hqs_diff, hqs_grad⟩ := ambientGrad_psCoRad_mul_inv_psRad hp
  have hgrad_eu : dirVecSurfaceGrad (psAmbientNormal p) psAmbientEu p =
      Matrix.vecMulVec (psAmbientEv p) (psAmbientEu p) +
        Matrix.vecMulVec (psAmbientNormal p) (psAmbientCurvU p) := by
    refine matrix_eq_of_rows (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) <;>
      rw [dirVecSurfaceGrad_apply]
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientEu q 0) =
          fun q ↦ -1 * (q 1 * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) := by
        funext q; simp [psAmbientEu_def, div_eq_mul_inv]
      rw [hc, scalarTangentialGrad_def, ambientGrad_smul (-1) (h1_diff.fun_mul hinv_diff),
        ambientGrad_mul h1_diff hinv_diff, h1_grad, hinv_grad]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvU_def,
          tangentProj_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · field_simp [hr_ne]; rw [hr_sq, hs_sq]; ring
      · field_simp [hr_ne]; rw [hr_sq, hs_sq]; ring
      · field_simp [hr_ne]; rw [hr_sq]; ring
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientEu q 1) =
          fun q ↦ q 0 * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹ := by
        funext q; simp [psAmbientEu_def, div_eq_mul_inv]
      rw [hc, scalarTangentialGrad_def, ambientGrad_mul h0_diff hinv_diff, h0_grad, hinv_grad]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvU_def,
          tangentProj_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · field_simp [hr_ne]; rw [hr_sq, hs_sq]; ring
      · field_simp [hr_ne]; rw [hr_sq, hs_sq]; ring
      · field_simp [hr_ne]; rw [hr_sq]; ring
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientEu q 2) = fun _ ↦ 0 := by
        funext q; simp [psAmbientEu_def]
      rw [hc, scalarTangentialGrad_const]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvU_def] <;>
        field_simp [hr_ne] <;> ring
  have hgrad_ev : dirVecSurfaceGrad (psAmbientNormal p) psAmbientEv p =
      -Matrix.vecMulVec (psAmbientEu p) (psAmbientEu p) +
        Matrix.vecMulVec (psAmbientNormal p) (psAmbientCurvV p) := by
    refine matrix_eq_of_rows (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) <;>
      rw [dirVecSurfaceGrad_apply]
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientEv q 0) = fun q ↦ (-1 : ℝ) * q 0 := by
        funext q; simp [psAmbientEv_def]
      rw [hc, scalarTangentialGrad_def, ambientGrad_smul (-1) h0_diff, h0_grad]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvV_def,
          tangentProj_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq]; ring
      · field_simp [hs_ne]
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientEv q 1) = fun q ↦ (-1 : ℝ) * q 1 := by
        funext q; simp [psAmbientEv_def]
      rw [hc, scalarTangentialGrad_def, ambientGrad_smul (-1) h1_diff, h1_grad]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvV_def,
          tangentProj_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq]; ring
      · field_simp [hs_ne]
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientEv q 2) =
          fun q ↦ Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)) := by
        funext q; simp [psAmbientEv_def]
      rw [hc, scalarTangentialGrad_def, hs_grad]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvV_def,
          tangentProj_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq]
  have hgrad_ν : weingartenMap psAmbientNormal p =
      -Matrix.vecMulVec (psAmbientEu p) (psAmbientCurvU p) -
        Matrix.vecMulVec (psAmbientEv p) (psAmbientCurvV p) := by
    rw [weingartenMap_def]
    refine matrix_eq_of_rows (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) <;>
      rw [dirVecSurfaceGrad_apply]
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientNormal q 0) =
          fun q ↦ (Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)) *
            (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) * q 0 := by
        funext q; simp [psAmbientNormal_def, div_eq_mul_inv]
      rw [hc, scalarTangentialGrad_def, ambientGrad_mul hqs_diff h0_diff, hqs_grad, h0_grad]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvU_def,
          psAmbientCurvV_def, tangentProj_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientNormal q 1) =
          fun q ↦ (Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)) *
            (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) * q 1 := by
        funext q; simp [psAmbientNormal_def, div_eq_mul_inv]
      rw [hc, scalarTangentialGrad_def, ambientGrad_mul hqs_diff h1_diff, hqs_grad, h1_grad]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvU_def,
          psAmbientCurvV_def, tangentProj_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
    · have hc : (fun q : Fin 3 → ℝ ↦ psAmbientNormal q 2) =
          fun q ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
        funext q; simp [psAmbientNormal_def]
      rw [hc, scalarTangentialGrad_def, hr_grad]
      fin_cases j <;>
        simp [psAmbientEu_def, psAmbientEv_def, psAmbientNormal_def, psAmbientCurvU_def,
          psAmbientCurvV_def, tangentProj_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq, hs_sq, hr_4]; ring
      · field_simp [hr_ne, hs_ne]; rw [hr_sq]; ring
  obtain ⟨heu_cd, hev_cd, hν_cd⟩ := contDiffAt_psAmbientFrame hp
  refine ⟨hgrad_eu, hgrad_ev, hgrad_ν,
    ⟨hf.tang_e₁, ?_, ?_, hgrad_eu, hgrad_ev, hgrad_ν,
      heu_cd.differentiableAt (by decide),
      hev_cd.differentiableAt (by decide),
      hν_cd.differentiableAt (by decide)⟩⟩
  · rw [psAmbientCurvU_def]; exact hf.tang_e₁.smul _
  · rw [psAmbientCurvV_def]; exact hf.tang_e₂.smul _

/-- The Weingarten map `weingartenMap psAmbientNormal p` is symmetric everywhere on `psShell`. -/
theorem transpose_weingartenMap_psAmbientNormal {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    (weingartenMap psAmbientNormal p)ᵀ = weingartenMap psAmbientNormal p := by
  rw [(hasGlidingLaws_psAmbientFrame hp).2.2.1, psAmbientCurvU_def, psAmbientCurvV_def,
    vecMulVec_smul, vecMulVec_smul]
  simp only [transpose_sub, transpose_neg, transpose_smul, Matrix.transpose_vecMulVec]

/-- Constant negative Gaussian curvature `K = -1` everywhere on `psShell`. -/
theorem gaussianCurvatureFromConnectors_psAmbientFrame {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    gaussianCurvatureFromConnectors (psAmbientNormal p)
      (psAmbientCurvU p) (psAmbientCurvV p) = -1 := by
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs_ne : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hf := isOrientedSurfaceFrame_psAmbientFrame hp
  have hdu : IsTangentialVec (psAmbientNormal p) (psAmbientCurvU p) := by
    rw [psAmbientCurvU_def]; exact hf.tang_e₁.smul _
  have hdv : IsTangentialVec (psAmbientNormal p) (psAmbientCurvV p) := by
    rw [psAmbientCurvV_def]; exact hf.tang_e₂.smul _
  rw [hf.gaussianCurvatureFromConnectors_eq hdu hdv, psAmbientCurvU_def, psAmbientCurvV_def]
  simp only [neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul, hf.unit_e₁.dotProduct_self,
    hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁, mul_one, mul_zero, neg_zero,
    sub_zero]
  field_simp [hr_ne, hs_ne]

/-- Implicit level-set function `Φ(p) = p₂ - (ln((1 + s) / r) - s)` on `psShell`, where
`r = √(p₀² + p₁²)` and `s = √(1 - r²)`. -/
def psImplicitPhi (p : Fin 3 → ℝ) : ℝ :=
  p 2 - (Real.log ((1 + Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) -
    Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)))

theorem psImplicitPhi_def (p : Fin 3 → ℝ) :
    psImplicitPhi p =
      p 2 - (Real.log ((1 + Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))) /
          Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) - Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2))) := by rfl

/-- Beltrami's pseudosphere parametrization lies on the zero level set `psImplicitPhi = 0` for all
`u : ℝ` and `1 < v`. -/
theorem psImplicitPhi_pseudosphereR (u : ℝ) {v : ℝ} (hv : 1 < v) :
    psImplicitPhi (pseudosphereR u v) = 0 := by
  have hlog : (1 + Real.sqrt (v ^ 2 - 1) / v) / (1 / v) = v + Real.sqrt (v ^ 2 - 1) := by
    field_simp [(by linarith : (0 : ℝ) < v).ne']
  rw [psImplicitPhi_def, sqrt_radSq_pseudosphereR u hv,
    sqrt_one_sub_radSq_pseudosphereR u hv, hlog]
  simp [pseudosphereR_apply]

/-- Explicit non-vacuous point on `psShell ∩ {psImplicitPhi = 0}` at `(u, v) = (0, 2)`. -/
theorem psImplicitPhi_witness :
    ![1 / 2, 0, Real.log (2 + Real.sqrt 3) - Real.sqrt 3 / 2] ∈ psShell ∧
      psImplicitPhi ![1 / 2, 0, Real.log (2 + Real.sqrt 3) - Real.sqrt 3 / 2] = 0 := by
  have hpt :
      ![(1 / 2 : ℝ), 0, Real.log (2 + Real.sqrt 3) - Real.sqrt 3 / 2] = pseudosphereR 0 2 := by
    ext i; fin_cases i
    · simp [pseudosphereR_apply]
    · simp [pseudosphereR_apply]
    · rw [show (3 : ℝ) = 2 ^ 2 - 1 by ring]; simp [pseudosphereR_apply]
  rw [hpt]
  exact ⟨pseudosphereR_mem_psShell 0 one_lt_two, psImplicitPhi_pseudosphereR 0 one_lt_two⟩

private lemma ambientGrad_log_comp {g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ Real.log (g q)) p ∧
      ambientGrad (fun q ↦ Real.log (g q)) p = (g p)⁻¹ • ambientGrad g p := by
  have hd := (Real.hasDerivAt_log hg0).comp_hasFDerivAt p hg.hasFDerivAt
  refine ⟨hd.differentiableAt, funext fun j ↦ ?_⟩
  rw [ambientGrad_apply, show (fun q ↦ Real.log (g q)) = Real.log ∘ g from rfl, hd.fderiv,
    smul_apply, ← ambientGrad_apply]
  rfl

/-- Everywhere on `psShell`, `psImplicitPhi` is differentiable with non-vanishing gradient whose
unit normalization equals `psAmbientNormal p`. -/
theorem psImplicitPhi_grad_normal {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    DifferentiableAt ℝ psImplicitPhi p ∧
      ambientGrad psImplicitPhi p ≠ 0 ∧
      implicitUnitNormal (ambientGrad psImplicitPhi p) = psAmbientNormal p := by
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs_ne : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have h1s_ne : 1 + Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ≠ 0 := by positivity
  have hr_sq : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt hp.1.le
  have hs_sq : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ^ 2 = 1 - (p 0 ^ 2 + p 1 ^ 2) :=
    Real.sq_sqrt (sub_nonneg.mpr hp.2.le)
  have hr_4 : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 4 = (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr_sq]
  let ψ : (Fin 3 → ℝ) → ℝ := fun q ↦ q 2 -
    (Real.log (1 + Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) -
      Real.log (Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) - Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)))
  have heq : psImplicitPhi =ᶠ[nhds p] ψ := by
    filter_upwards [isOpen_psShell.mem_nhds hp] with q hq
    rw [psImplicitPhi_def,
      Real.log_div (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
        (Real.sqrt_pos.mpr hq.1).ne']
  obtain ⟨h2_diff, h2_grad⟩ := ambientGrad_coord (p := p) 2
  obtain ⟨hr_diff, hr_grad⟩ := ambientGrad_psRad hp
  obtain ⟨hs_diff, hs_grad⟩ := ambientGrad_psCoRad hp
  have h1s_diff : DifferentiableAt ℝ (fun q ↦ 1 + Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p :=
    (differentiableAt_const (1 : ℝ)).add hs_diff
  have h1s_grad : ambientGrad (fun q ↦ 1 + Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p =
      ambientGrad (fun q ↦ Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p := by
    rw [ambientGrad_add (differentiableAt_const (1 : ℝ)) hs_diff, ambientGrad_const, zero_add]
  obtain ⟨hlog1s_diff, hlog1s_grad⟩ := ambientGrad_log_comp h1s_diff h1s_ne
  obtain ⟨hlogr_diff, hlogr_grad⟩ := ambientGrad_log_comp hr_diff hr_ne
  have htail_diff : DifferentiableAt ℝ (fun q ↦ Real.log (1 + Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) -
      Real.log (Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) - Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p :=
    (hlog1s_diff.fun_sub hlogr_diff).fun_sub hs_diff
  have hrs : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 =
      1 - Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ^ 2 := by linarith [hr_sq, hs_sq]
  have hgrad : ambientGrad psImplicitPhi p =
      ![(Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2) * p 0,
        (Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2) * p 1,
        1] := by
    have hgrad_eq : ambientGrad psImplicitPhi p = ambientGrad ψ p := funext fun j ↦ by
      rw [ambientGrad_apply, heq.fderiv_eq, ← ambientGrad_apply]
    rw [hgrad_eq, show ψ = fun q ↦ q 2 - (Real.log (1 + Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) -
        Real.log (Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) - Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) from rfl,
      ambientGrad_sub h2_diff htail_diff,
      ambientGrad_sub (hlog1s_diff.fun_sub hlogr_diff) hs_diff,
      ambientGrad_sub hlog1s_diff hlogr_diff,
      h2_grad, hlog1s_grad, h1s_grad, hlogr_grad, hr_grad, hs_grad]
    ext j; fin_cases j <;> simp
    · field_simp [hr_ne, hs_ne, h1s_ne]; rw [hrs]; ring
    · field_simp [hr_ne, hs_ne, h1s_ne]; rw [hrs]; ring
  have hne : ambientGrad psImplicitPhi p ≠ 0 := fun h0 ↦ by
    rw [hgrad] at h0; have h2 := congrFun h0 2; simp at h2
  have hnorm : Real.sqrt (dotProduct (ambientGrad psImplicitPhi p) (ambientGrad psImplicitPhi p)) =
      1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
    have hdot : dotProduct (ambientGrad psImplicitPhi p) (ambientGrad psImplicitPhi p) =
        1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
      rw [hgrad]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hr_ne]; rw [hr_sq, hs_sq, hr_4]; ring
    rw [hdot, show (1 : ℝ) / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 =
      (1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨heq.differentiableAt_iff.mpr (h2_diff.fun_sub htail_diff), hne, ?_⟩
  rw [implicitUnitNormal_def, hnorm, hgrad, psAmbientNormal_def]
  ext i; fin_cases i <;> simp
  · field_simp [hr_ne]
  · field_simp [hr_ne]

end AmbientShellFrame

end Papers.arxiv_2505_06037
