module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01037.ForwardModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Three-S-D-Pair Distance and Target Reconstruction Scheme

Formalization of the Section 4 sphere-radius and three-source-detector-pair tetrahedron
reconstruction (`\eqref{radii}`, `\eqref{def_radius}`, `\eqref{ex_form_recover}`) and local
Lipschitz stability with respect to both sphere radii and distance parameters from Chen, Eom,
Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0) in Lean with standard Lean axioms.
Asymptotic distance inversion formulas (`\eqref{lambda_expan1}`, `\eqref{lambda_expan2}`,
`\eqref{lambdaexpansion}`, `\eqref{defalphatilde}`), sharp inversions, and counterexamples live in
`DistanceInversion`, `LargeLifetimeInvAsymp`, and `LargeLifetimeInvCounterexamples`; Section 3/5
biological-tissue parameters, time-jitter model, relative error, and benchmark non-vacuity live in
`Benchmark`; end-to-end large-lifetime target reconstruction convergence lives in
`LargeLifetimeTargetAsymp`.

## Source correspondence & errata (`arXiv.tex`)

- Section 4 (`\eqref{radii}`, `\eqref{def_radius}`, `\eqref{ex_form_recover}`, lines 806–877):
  `sphereRadius`, `sphereRadius_exact`, `sphereRadius_pos`, `planarDir`, `shiftedPair`,
  `shiftedPair_mem_boundaryPlane`, `shiftedPair_midpoint`, `three_perpendiculars_proj_x`,
  `three_perpendiculars_proj_y`, `three_perpendiculars_height_sq`, `reconstructTarget`,
  `reconstructTarget_eq_target`, `reconstructTarget_orthogonal_axes`, `height_sq_lip_bound`,
  `reconstructTarget_lipschitz_explicit`, `reconstructTarget_lipschitz_local`,
  `sphereRadius_shiftedPair`, `abs_sphereRadius_sub_le`, and
  `reconstructTarget_dist_lipschitz_local`.
- Minor source typo: in Figure 4.1 caption (line 840), `A` is called the center of the initial S-D
  pair and `B, C` the second and third pairs, whereas equations (4.7)–(4.10) (lines 824–877) set
  `O(0,0,0)` as the initial midpoint, `A, B` as the shifted centers, and `C` as the target.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

/-! ### Section 4: Sphere radius and three-S-D-pair tetrahedron reconstruction -/

/-- Radius `r(λ) = √(v D λ² - ‖x_d - x_s‖² / 4)` of the target sphere centered at `(x_d + x_s)/2`
(`\eqref{def_radius}`). -/
def sphereRadius (v D lam : ℝ) (xd xs : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (v * D * lam ^ 2 - ‖xd - xs‖ ^ 2 / 4)

/-- Defining formula for `sphereRadius`. -/
theorem sphereRadius_def (v D lam : ℝ) (xd xs : EuclideanSpace ℝ (Fin 3)) :
    sphereRadius v D lam xd xs = Real.sqrt (v * D * lam ^ 2 - ‖xd - xs‖ ^ 2 / 4) := by rfl

/-- Evaluation lemma for `sphereRadius`. -/
@[simp, grind =]
theorem sphereRadius_apply (v D lam : ℝ) (xd xs : EuclideanSpace ℝ (Fin 3)) :
    sphereRadius v D lam xd xs = Real.sqrt (v * D * lam ^ 2 - ‖xd - xs‖ ^ 2 / 4) := by rfl

/-- Exact sphere-radius identity (`\eqref{radii}`): for `v, D > 0` and any target `x_c`,
`sphereRadius v D (distParam v D xd xs xc) xd xs = ‖x_c - (1 / 2) • (x_d + x_s)‖`. -/
theorem sphereRadius_exact {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    (xd xs xc : EuclideanSpace ℝ (Fin 3)) :
    sphereRadius v D (distParam v D xd xs xc) xd xs = ‖xc - (1 / 2 : ℝ) • (xd + xs)‖ := by
  rw [sphereRadius_def, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    ← norm_sub_midpoint_sq_eq hv hD xd xs xc, Real.sqrt_sq (norm_nonneg _)]

/-- Strict positivity of `sphereRadius` for boundary S-D pairs and interior targets. -/
theorem sphereRadius_pos {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) :
    0 < sphereRadius v D (distParam v D xd xs xc) xd xs := by
  rw [sphereRadius_exact hv hD]
  refine norm_pos_iff.mpr fun hzero ↦ ?_
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hzero
  rw [mem_boundaryPlane_iff] at hxd hxs
  rw [mem_upperHalfSpace_iff] at hxc
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul,
    hxd, hxs, add_zero, mul_zero, sub_zero] at h2
  linarith

/-- Unit horizontal direction vector `(cos θ, sin θ, 0)` on the measurement plane `∂Ω`. -/
def planarDir (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]

/-- Defining formula for `planarDir`. -/
theorem planarDir_def (θ : ℝ) :
    planarDir θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] := by rfl

/-- Coordinate evaluation of `planarDir`. -/
@[simp, grind =]
theorem planarDir_apply (θ : ℝ) (i : Fin 3) :
    planarDir θ i = ![Real.cos θ, Real.sin θ, 0] i := by rfl

/-- `planarDir θ` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_planarDir (θ : ℝ) : ‖planarDir θ‖ = 1 := by
  have hsq : ‖planarDir θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [planarDir_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (planarDir θ)]

/-- Translating an S-D pair `(x_d, x_s)` by `r` in planar direction `θ` on `∂Ω`. -/
def shiftedPair (xd xs : EuclideanSpace ℝ (Fin 3)) (r θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (xd + r • planarDir θ, xs + r • planarDir θ)

/-- Defining formula for `shiftedPair`. -/
theorem shiftedPair_def (xd xs : EuclideanSpace ℝ (Fin 3)) (r θ : ℝ) :
    shiftedPair xd xs r θ = (xd + r • planarDir θ, xs + r • planarDir θ) := by rfl

/-- Evaluation lemma for `shiftedPair`. -/
@[simp, grind =]
theorem shiftedPair_apply (xd xs : EuclideanSpace ℝ (Fin 3)) (r θ : ℝ) :
    shiftedPair xd xs r θ = (xd + r • planarDir θ, xs + r • planarDir θ) := by rfl

/-- Shifting a boundary S-D pair along `planarDir θ` keeps both endpoints on `boundaryPlane`. -/
theorem shiftedPair_mem_boundaryPlane {xd xs : EuclideanSpace ℝ (Fin 3)}
    (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane) (r θ : ℝ) :
    (shiftedPair xd xs r θ).1 ∈ boundaryPlane ∧ (shiftedPair xd xs r θ).2 ∈ boundaryPlane := by
  rw [mem_boundaryPlane_iff] at hxd hxs
  simp [shiftedPair_apply, mem_boundaryPlane_iff, hxd, hxs]

/-- Midpoint of `shiftedPair xd xs r θ`. -/
theorem shiftedPair_midpoint (xd xs : EuclideanSpace ℝ (Fin 3)) (r θ : ℝ) :
    (1 / 2 : ℝ) • ((shiftedPair xd xs r θ).1 + (shiftedPair xd xs r θ).2) =
      (1 / 2 : ℝ) • (xd + xs) + r • planarDir θ := by
  ext i; fin_cases i <;> simp [shiftedPair_apply] <;> ring

/-- Three-perpendiculars projection identity along the first direction `θ₁`:
`x = (2 r² - r₁²) / (2 r)` and `r² - x² = (r₁² / r²) (r² - r₁² / 4)`. -/
theorem three_perpendiculars_proj_x {r r₁ x : ℝ} (hr : r ≠ 0)
    (hdist : r₁ ^ 2 = 2 * r ^ 2 - 2 * r * x) :
    x = (2 * r ^ 2 - r₁ ^ 2) / (2 * r) ∧
      r ^ 2 - x ^ 2 = (r₁ ^ 2 / r ^ 2) * (r ^ 2 - r₁ ^ 2 / 4) := by
  have hx : x = (2 * r ^ 2 - r₁ ^ 2) / (2 * r) := by
    rw [eq_div_iff (by positivity : 2 * r ≠ 0)]; linarith
  refine ⟨hx, ?_⟩
  rw [hx]; field_simp [hr]; ring

/-- Three-perpendiculars projection identity along the second direction `θ₂`:
`y = (2 r² - r₂²) / (2 r)` and `r² - y² = (r₂² / r²) (r² - r₂² / 4)`. -/
theorem three_perpendiculars_proj_y {r r₂ y : ℝ} (hr : r ≠ 0)
    (hdist : r₂ ^ 2 = 2 * r ^ 2 - 2 * r * y) :
    y = (2 * r ^ 2 - r₂ ^ 2) / (2 * r) ∧
      r ^ 2 - y ^ 2 = (r₂ ^ 2 / r ^ 2) * (r ^ 2 - r₂ ^ 2 / 4) :=
  three_perpendiculars_proj_x hr hdist

/-- Three-perpendiculars height identity (`\eqref{ex_form_recover}`): when `r² = x² + y² + c₃²`,
`c₃² = r₁² + r₂² - (r₁⁴ + r₂⁴) / (4 r²) - r²`. -/
theorem three_perpendiculars_height_sq {r r₁ r₂ x y c₃ : ℝ} (hr : r ≠ 0)
    (hsphere : r ^ 2 = x ^ 2 + y ^ 2 + c₃ ^ 2)
    (hx : x = (2 * r ^ 2 - r₁ ^ 2) / (2 * r)) (hy : y = (2 * r ^ 2 - r₂ ^ 2) / (2 * r)) :
    c₃ ^ 2 = r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2 := by
  have hc3 : c₃ ^ 2 = r ^ 2 - x ^ 2 - y ^ 2 := by linarith
  rw [hc3, hx, hy]; field_simp [hr]; ring

/-- Explicit three-S-D-pair tetrahedron target reconstruction formula (`\eqref{ex_form_recover}`).
-/
def reconstructTarget (xd xs : EuclideanSpace ℝ (Fin 3)) (θ₁ θ₂ r r₁ r₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let m := (1 / 2 : ℝ) • (xd + xs)
  let x := (2 * r ^ 2 - r₁ ^ 2) / (2 * r)
  let y := (2 * r ^ 2 - r₂ ^ 2) / (2 * r)
  let c₁ := m 0 + x * Real.cos θ₁ + y * Real.cos θ₂
  let c₂ := m 1 + x * Real.sin θ₁ + y * Real.sin θ₂
  let c₃ := Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2)
  WithLp.toLp 2 ![c₁, c₂, c₃]

/-- Defining formula for `reconstructTarget`. -/
theorem reconstructTarget_def (xd xs : EuclideanSpace ℝ (Fin 3)) (θ₁ θ₂ r r₁ r₂ : ℝ) :
    reconstructTarget xd xs θ₁ θ₂ r r₁ r₂ =
      let m := (1 / 2 : ℝ) • (xd + xs)
      let x := (2 * r ^ 2 - r₁ ^ 2) / (2 * r)
      let y := (2 * r ^ 2 - r₂ ^ 2) / (2 * r)
      let c₁ := m 0 + x * Real.cos θ₁ + y * Real.cos θ₂
      let c₂ := m 1 + x * Real.sin θ₁ + y * Real.sin θ₂
      let c₃ := Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2)
      WithLp.toLp 2 ![c₁, c₂, c₃] := by rfl

/-- Coordinate evaluation of `reconstructTarget`. -/
@[simp, grind =]
theorem reconstructTarget_apply (xd xs : EuclideanSpace ℝ (Fin 3)) (θ₁ θ₂ r r₁ r₂ : ℝ)
    (i : Fin 3) :
    reconstructTarget xd xs θ₁ θ₂ r r₁ r₂ i =
      (![((1 / 2 : ℝ) • (xd + xs)) 0 +
          ((2 * r ^ 2 - r₁ ^ 2) / (2 * r)) * Real.cos θ₁ +
          ((2 * r ^ 2 - r₂ ^ 2) / (2 * r)) * Real.cos θ₂,
        ((1 / 2 : ℝ) • (xd + xs)) 1 +
          ((2 * r ^ 2 - r₁ ^ 2) / (2 * r)) * Real.sin θ₁ +
          ((2 * r ^ 2 - r₂ ^ 2) / (2 * r)) * Real.sin θ₂,
        Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2)] : Fin 3 → ℝ) i := by
  rfl

private lemma ortho_planar_identities {θ₁ θ₂ : ℝ} (hortho : Real.cos (θ₁ - θ₂) = 0) :
    Real.cos θ₁ ^ 2 + Real.cos θ₂ ^ 2 = 1 ∧
      Real.sin θ₁ ^ 2 + Real.sin θ₂ ^ 2 = 1 ∧
      Real.cos θ₁ * Real.sin θ₁ + Real.cos θ₂ * Real.sin θ₂ = 0 := by
  have hdot : Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ = 0 := by
    rw [← Real.cos_sub]; exact hortho
  have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have h2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  have hcos : Real.cos θ₁ ^ 2 + Real.cos θ₂ ^ 2 = 1 := by
    linear_combination (Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂) * hdot +
      (1 - Real.cos θ₂ ^ 2) * h1 + Real.sin θ₁ ^ 2 * h2
  have hsin : Real.sin θ₁ ^ 2 + Real.sin θ₂ ^ 2 = 1 := by linarith only [h1, h2, hcos]
  have hc_mul : Real.cos θ₁ * (Real.cos θ₁ * Real.sin θ₁ + Real.cos θ₂ * Real.sin θ₂) = 0 := by
    linear_combination Real.sin θ₂ * hdot - Real.sin θ₁ * hsin + Real.sin θ₁ * h1
  have hs_mul : Real.sin θ₁ * (Real.cos θ₁ * Real.sin θ₁ + Real.cos θ₂ * Real.sin θ₂) = 0 := by
    linear_combination Real.cos θ₂ * hdot - Real.cos θ₁ * hcos + Real.cos θ₁ * h1
  have hcross : Real.cos θ₁ * Real.sin θ₁ + Real.cos θ₂ * Real.sin θ₂ = 0 := by
    linear_combination Real.cos θ₁ * hc_mul + Real.sin θ₁ * hs_mul -
      (Real.cos θ₁ * Real.sin θ₁ + Real.cos θ₂ * Real.sin θ₂) * h1
  exact ⟨hcos, hsin, hcross⟩

/-- Exact three-dimensional target recovery theorem (`\eqref{ex_form_recover}`): for any interior
target `x_c ∈ upperHalfSpace`, boundary S-D pair `(x_d, x_s)` on `boundaryPlane`, and orthogonal
planar shift angles `θ₁, θ₂` (`cos(θ₁ - θ₂) = 0`), the tetrahedron reconstruction from the three
exact sphere radii `r, r₁, r₂` recovers `x_c` identically. -/
theorem reconstructTarget_eq_target {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) {θ₁ θ₂ : ℝ} (hortho : Real.cos (θ₁ - θ₂) = 0) :
    let r := sphereRadius v D (distParam v D xd xs xc) xd xs
    let p₁ := shiftedPair xd xs r θ₁
    let p₂ := shiftedPair xd xs r θ₂
    let r₁ := sphereRadius v D (distParam v D p₁.1 p₁.2 xc) p₁.1 p₁.2
    let r₂ := sphereRadius v D (distParam v D p₂.1 p₂.2 xc) p₂.1 p₂.2
    reconstructTarget xd xs θ₁ θ₂ r r₁ r₂ = xc := by
  intro r p₁ p₂ r₁ r₂
  set m : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (xd + xs)
  set C0 : ℝ := xc 0 - m 0
  set C1 : ℝ := xc 1 - m 1
  set C2 : ℝ := xc 2
  have hm2 : m 2 = 0 := by
    rw [mem_boundaryPlane_iff] at hxd hxs
    simp [m, hxd, hxs]
  have hC2 : 0 < C2 := (mem_upperHalfSpace_iff xc).mp hxc
  have hr_eq : r = ‖xc - m‖ := sphereRadius_exact hv hD xd xs xc
  have hr_pos : 0 < r := sphereRadius_pos hv hD hxd hxs hxc
  have hr_sq : r ^ 2 = C0 ^ 2 + C1 ^ 2 + C2 ^ 2 := by
    rw [hr_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, hm2, sub_zero, Real.norm_eq_abs, sq_abs]; rfl
  have hr₁_eq : r₁ = ‖xc - (m + r • planarDir θ₁)‖ := by
    dsimp [r₁, p₁]; rw [sphereRadius_exact hv hD, shiftedPair_midpoint]
  have hr₂_eq : r₂ = ‖xc - (m + r • planarDir θ₂)‖ := by
    dsimp [r₂, p₂]; rw [sphereRadius_exact hv hD, shiftedPair_midpoint]
  set x : ℝ := C0 * Real.cos θ₁ + C1 * Real.sin θ₁
  set y : ℝ := C0 * Real.cos θ₂ + C1 * Real.sin θ₂
  have hr₁_sq : r₁ ^ 2 = 2 * r ^ 2 - 2 * r * x := by
    rw [hr₁_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, planarDir_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero, add_zero, hm2, sub_zero, Real.norm_eq_abs, sq_abs]
    have htrig := Real.cos_sq_add_sin_sq θ₁
    have hrew : (xc 0 - (m 0 + r * Real.cos θ₁)) ^ 2 +
        (xc 1 - (m 1 + r * Real.sin θ₁)) ^ 2 + xc 2 ^ 2 =
        (C0 - r * Real.cos θ₁) ^ 2 + (C1 - r * Real.sin θ₁) ^ 2 + C2 ^ 2 := by
      dsimp [C0, C1, C2]; ring
    rw [hrew]; dsimp [x]; linear_combination -hr_sq + r ^ 2 * htrig
  have hr₂_sq : r₂ ^ 2 = 2 * r ^ 2 - 2 * r * y := by
    rw [hr₂_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, planarDir_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero, add_zero, hm2, sub_zero, Real.norm_eq_abs, sq_abs]
    have htrig := Real.cos_sq_add_sin_sq θ₂
    have hrew : (xc 0 - (m 0 + r * Real.cos θ₂)) ^ 2 +
        (xc 1 - (m 1 + r * Real.sin θ₂)) ^ 2 + xc 2 ^ 2 =
        (C0 - r * Real.cos θ₂) ^ 2 + (C1 - r * Real.sin θ₂) ^ 2 + C2 ^ 2 := by
      dsimp [C0, C1, C2]; ring
    rw [hrew]; dsimp [y]; linear_combination -hr_sq + r ^ 2 * htrig
  have hx_eq : (2 * r ^ 2 - r₁ ^ 2) / (2 * r) = x :=
    (three_perpendiculars_proj_x hr_pos.ne' hr₁_sq).1.symm
  have hy_eq : (2 * r ^ 2 - r₂ ^ 2) / (2 * r) = y :=
    (three_perpendiculars_proj_y hr_pos.ne' hr₂_sq).1.symm
  obtain ⟨hcos, hsin, hcross⟩ := ortho_planar_identities hortho
  have hc1_eq : m 0 + x * Real.cos θ₁ + y * Real.cos θ₂ = xc 0 := by
    have hxy : x * Real.cos θ₁ + y * Real.cos θ₂ = C0 := by
      dsimp [x, y]; linear_combination C0 * hcos + C1 * hcross
    dsimp [C0] at hxy; linarith
  have hc2_eq : m 1 + x * Real.sin θ₁ + y * Real.sin θ₂ = xc 1 := by
    have hxy : x * Real.sin θ₁ + y * Real.sin θ₂ = C1 := by
      dsimp [x, y]; linear_combination C0 * hcross + C1 * hsin
    dsimp [C1] at hxy; linarith
  have hxy_sq : x ^ 2 + y ^ 2 = C0 ^ 2 + C1 ^ 2 := by
    dsimp [x, y]
    linear_combination C0 ^ 2 * hcos + 2 * C0 * C1 * hcross + C1 ^ 2 * hsin
  have hheight := three_perpendiculars_height_sq (c₃ := C2) hr_pos.ne'
    (by linarith : r ^ 2 = x ^ 2 + y ^ 2 + C2 ^ 2) hx_eq.symm hy_eq.symm
  ext i; fin_cases i
  · simp only [reconstructTarget_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      hx_eq, hy_eq]
    exact hc1_eq
  · simp only [reconstructTarget_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, hx_eq, hy_eq]
    exact hc2_eq
  · simp only [reconstructTarget_apply, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ← hheight]
    exact Real.sqrt_sq hC2.le

/-- Specialization of `reconstructTarget` to the coordinate axes `θ₁ = 0`, `θ₂ = π / 2`
(Section 5, line 900). -/
theorem reconstructTarget_orthogonal_axes (xd xs : EuclideanSpace ℝ (Fin 3)) (r r₁ r₂ : ℝ) :
    reconstructTarget xd xs 0 (Real.pi / 2) r r₁ r₂ =
      WithLp.toLp 2
        ![((1 / 2 : ℝ) • (xd + xs)) 0 + (2 * r ^ 2 - r₁ ^ 2) / (2 * r),
          ((1 / 2 : ℝ) • (xd + xs)) 1 + (2 * r ^ 2 - r₂ ^ 2) / (2 * r),
          Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2)] := by
  ext i; fin_cases i <;> simp [reconstructTarget_apply]

private lemma norm_three_le_sum_abs (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1| + |w 2|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    have h01 : 0 ≤ |w 0| * |w 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h02 : 0 ≤ |w 0| * |w 2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h12 : 0 ≤ |w 1| * |w 2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hexp : (|w 0| + |w 1| + |w 2|) ^ 2 =
        |w 0| ^ 2 + |w 1| ^ 2 + |w 2| ^ 2 +
          2 * (|w 0| * |w 1| + |w 0| * |w 2| + |w 1| * |w 2|) := by
      ring
    linarith only [h01, h02, h12, hexp]
  nlinarith only [hsq, norm_nonneg w, abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]

private lemma abs_pow2_sub_le {rMax b b' : ℝ} (hb : 0 ≤ b) (hb_hi : b ≤ rMax) (hb' : 0 ≤ b')
    (hb'_hi : b' ≤ rMax) : |b' ^ 2 - b ^ 2| ≤ 2 * rMax * |b' - b| := by
  have hfac : b' ^ 2 - b ^ 2 = (b' + b) * (b' - b) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private lemma abs_pow4_sub_le {rMax b b' : ℝ} (hb : 0 ≤ b) (hb_hi : b ≤ rMax) (hb' : 0 ≤ b')
    (hb'_hi : b' ≤ rMax) : |b' ^ 4 - b ^ 4| ≤ 4 * rMax ^ 3 * |b' - b| := by
  have hfac : b' ^ 4 - b ^ 4 = (b' + b) * (b' ^ 2 + b ^ 2) * (b' - b) := by ring
  have hsum_nn : 0 ≤ b' + b := by linarith
  have hsq_nn : 0 ≤ b' ^ 2 + b ^ 2 := by positivity
  rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg hsum_nn hsq_nn)]
  have h1 : b' + b ≤ 2 * rMax := by linarith
  have h2 : b' ^ 2 + b ^ 2 ≤ 2 * rMax ^ 2 := by nlinarith
  have h3 : (b' + b) * (b' ^ 2 + b ^ 2) ≤ 4 * rMax ^ 3 := by nlinarith
  exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

private lemma proj_lip_bound {rMin rMax r r' a a' : ℝ} (hrMin : 0 < rMin) (hr_lo : rMin ≤ r)
    (hr_hi : r ≤ rMax) (hr'_lo : rMin ≤ r') (_hr'_hi : r' ≤ rMax) (ha : 0 ≤ a)
    (ha_hi : a ≤ rMax) (ha' : 0 ≤ a') (ha'_hi : a' ≤ rMax) :
    |(2 * r' ^ 2 - a' ^ 2) / (2 * r') - (2 * r ^ 2 - a ^ 2) / (2 * r)| ≤
      (1 + rMax ^ 2 / (2 * rMin ^ 2) + rMax ^ 2 / rMin ^ 2) * (|r' - r| + |a' - a|) := by
  have hr_pos : 0 < r := lt_of_lt_of_le hrMin hr_lo
  have hr'_pos : 0 < r' := lt_of_lt_of_le hrMin hr'_lo
  have hdiff : (2 * r' ^ 2 - a' ^ 2) / (2 * r') - (2 * r ^ 2 - a ^ 2) / (2 * r) =
      (r' - r) + (a ^ 2 * (r' - r) - r * (a' + a) * (a' - a)) / (2 * r * r') := by
    field_simp [hr_pos.ne', hr'_pos.ne']; ring
  have ha_sq : a ^ 2 ≤ rMax ^ 2 := pow_le_pow_left₀ ha ha_hi 2
  have hprod : r * (a' + a) ≤ 2 * rMax ^ 2 := by
    have hrMax_pos : 0 < rMax := lt_of_lt_of_le hr_pos hr_hi
    have hsum : a' + a ≤ 2 * rMax := by linarith only [ha_hi, ha'_hi]
    calc r * (a' + a) ≤ rMax * (2 * rMax) := by gcongr
      _ = 2 * rMax ^ 2 := by ring
  have hr_prod_nn : 0 ≤ r * (a' + a) := mul_nonneg hr_pos.le (by linarith only [ha, ha'])
  have hnum : |a ^ 2 * (r' - r) - r * (a' + a) * (a' - a)| ≤
      rMax ^ 2 * |r' - r| + 2 * rMax ^ 2 * |a' - a| := by
    calc |a ^ 2 * (r' - r) - r * (a' + a) * (a' - a)|
        ≤ |a ^ 2 * (r' - r)| + |r * (a' + a) * (a' - a)| := abs_sub _ _
      _ = a ^ 2 * |r' - r| + r * (a' + a) * |a' - a| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg a), abs_mul, abs_of_nonneg hr_prod_nn]
      _ ≤ rMax ^ 2 * |r' - r| + 2 * rMax ^ 2 * |a' - a| := by gcongr
  have hden : 2 * rMin ^ 2 ≤ 2 * r * r' := by
    calc 2 * rMin ^ 2 = 2 * (rMin * rMin) := by ring
      _ ≤ 2 * (r * r') := by gcongr
      _ = 2 * r * r' := by ring
  have hquot : |(a ^ 2 * (r' - r) - r * (a' + a) * (a' - a)) / (2 * r * r')| ≤
      (rMax ^ 2 / (2 * rMin ^ 2)) * |r' - r| + (rMax ^ 2 / rMin ^ 2) * |a' - a| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r * r'), div_le_iff₀ (by positivity)]
    calc |a ^ 2 * (r' - r) - r * (a' + a) * (a' - a)|
        ≤ rMax ^ 2 * |r' - r| + 2 * rMax ^ 2 * |a' - a| := hnum
      _ = ((rMax ^ 2 / (2 * rMin ^ 2)) * |r' - r| + (rMax ^ 2 / rMin ^ 2) * |a' - a|) *
            (2 * rMin ^ 2) := by field_simp [hrMin.ne']
      _ ≤ ((rMax ^ 2 / (2 * rMin ^ 2)) * |r' - r| + (rMax ^ 2 / rMin ^ 2) * |a' - a|) *
            (2 * r * r') := by
          exact mul_le_mul_of_nonneg_left hden (by positivity)
  have htri : |(2 * r' ^ 2 - a' ^ 2) / (2 * r') - (2 * r ^ 2 - a ^ 2) / (2 * r)| ≤
      |r' - r| + |(a ^ 2 * (r' - r) - r * (a' + a) * (a' - a)) / (2 * r * r')| := by
    rw [hdiff]; exact abs_add_le _ _
  have hcross1 : 0 ≤ (rMax ^ 2 / (2 * rMin ^ 2)) * |a' - a| := by positivity
  have hcross2 : 0 ≤ (rMax ^ 2 / rMin ^ 2) * |r' - r| := by positivity
  have hexp : (1 + rMax ^ 2 / (2 * rMin ^ 2) + rMax ^ 2 / rMin ^ 2) * (|r' - r| + |a' - a|) =
      |r' - r| + (rMax ^ 2 / (2 * rMin ^ 2)) * |r' - r| + (rMax ^ 2 / rMin ^ 2) * |a' - a| +
        |a' - a| + (rMax ^ 2 / (2 * rMin ^ 2)) * |a' - a| + (rMax ^ 2 / rMin ^ 2) * |r' - r| := by
    ring
  linarith only [htri, hquot, hexp, hcross1, hcross2, abs_nonneg (a' - a)]

/-- Explicit Lipschitz bound for the height-squared expression
`r₁² + r₂² - (r₁⁴ + r₂⁴) / (4 r²) - r²` on bounded sphere radii `r ∈ [rMin, rMax]`,
`r₁, r₂ ∈ [0, rMax]`. -/
theorem height_sq_lip_bound {rMin rMax r r₁ r₂ r' r₁' r₂' : ℝ}
    (hrMin : 0 < rMin) (hrMax : rMin ≤ rMax)
    (hr_lo : rMin ≤ r) (hr_hi : r ≤ rMax) (hr'_lo : rMin ≤ r') (hr'_hi : r' ≤ rMax)
    (hr1_nn : 0 ≤ r₁) (hr1_hi : r₁ ≤ rMax) (hr1'_nn : 0 ≤ r₁') (hr1'_hi : r₁' ≤ rMax)
    (hr2_nn : 0 ≤ r₂) (hr2_hi : r₂ ≤ rMax) (hr2'_nn : 0 ≤ r₂') (hr2'_hi : r₂' ≤ rMax) :
    |(r₁' ^ 2 + r₂' ^ 2 - (r₁' ^ 4 + r₂' ^ 4) / (4 * r' ^ 2) - r' ^ 2) -
        (r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2)| ≤
      (4 * rMax + rMax ^ 5 / rMin ^ 4) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by
  have hrMax_pos : 0 < rMax := lt_of_lt_of_le hrMin hrMax
  have hr_pos : 0 < r := lt_of_lt_of_le hrMin hr_lo
  have hr'_pos : 0 < r' := lt_of_lt_of_le hrMin hr'_lo
  set H : ℝ := r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2
  set H' : ℝ := r₁' ^ 2 + r₂' ^ 2 - (r₁' ^ 4 + r₂' ^ 4) / (4 * r' ^ 2) - r' ^ 2
  have hdiff : H' - H = (r₁' ^ 2 - r₁ ^ 2) + (r₂' ^ 2 - r₂ ^ 2) - (r' ^ 2 - r ^ 2) +
      ((r₁ ^ 4 + r₂ ^ 4) * (r' ^ 2 - r ^ 2) -
        r ^ 2 * ((r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4))) / (4 * r ^ 2 * r' ^ 2) := by
    dsimp [H, H']; field_simp [hr_pos.ne', hr'_pos.ne']; ring
  have hnum_q : |(r₁ ^ 4 + r₂ ^ 4) * (r' ^ 2 - r ^ 2) -
      r ^ 2 * ((r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4))| ≤
      4 * rMax ^ 5 * |r' - r| + 4 * rMax ^ 5 * |r₁' - r₁| + 4 * rMax ^ 5 * |r₂' - r₂| := by
    have h14 : r₁ ^ 4 ≤ rMax ^ 4 := pow_le_pow_left₀ hr1_nn hr1_hi 4
    have h24 : r₂ ^ 4 ≤ rMax ^ 4 := pow_le_pow_left₀ hr2_nn hr2_hi 4
    have hr2_le : r ^ 2 ≤ rMax ^ 2 := pow_le_pow_left₀ hr_pos.le hr_hi 2
    have hqr : (r₁ ^ 4 + r₂ ^ 4) * |r' ^ 2 - r ^ 2| ≤ 4 * rMax ^ 5 * |r' - r| := by
      have hsum_le : r₁ ^ 4 + r₂ ^ 4 ≤ 2 * rMax ^ 4 := by linarith only [h14, h24]
      have hp2 := abs_pow2_sub_le hr_pos.le hr_hi hr'_pos.le hr'_hi
      calc (r₁ ^ 4 + r₂ ^ 4) * |r' ^ 2 - r ^ 2|
          ≤ (2 * rMax ^ 4) * (2 * rMax * |r' - r|) :=
            mul_le_mul hsum_le hp2 (abs_nonneg _) (by positivity)
        _ = 4 * rMax ^ 5 * |r' - r| := by ring
    have hq1 : r ^ 2 * |r₁' ^ 4 - r₁ ^ 4| ≤ 4 * rMax ^ 5 * |r₁' - r₁| := by
      have hp4 := abs_pow4_sub_le hr1_nn hr1_hi hr1'_nn hr1'_hi
      calc r ^ 2 * |r₁' ^ 4 - r₁ ^ 4|
          ≤ rMax ^ 2 * (4 * rMax ^ 3 * |r₁' - r₁|) :=
            mul_le_mul hr2_le hp4 (abs_nonneg _) (by positivity)
        _ = 4 * rMax ^ 5 * |r₁' - r₁| := by ring
    have hq2 : r ^ 2 * |r₂' ^ 4 - r₂ ^ 4| ≤ 4 * rMax ^ 5 * |r₂' - r₂| := by
      have hp4 := abs_pow4_sub_le hr2_nn hr2_hi hr2'_nn hr2'_hi
      calc r ^ 2 * |r₂' ^ 4 - r₂ ^ 4|
          ≤ rMax ^ 2 * (4 * rMax ^ 3 * |r₂' - r₂|) :=
            mul_le_mul hr2_le hp4 (abs_nonneg _) (by positivity)
        _ = 4 * rMax ^ 5 * |r₂' - r₂| := by ring
    calc |(r₁ ^ 4 + r₂ ^ 4) * (r' ^ 2 - r ^ 2) -
            r ^ 2 * ((r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4))|
        ≤ |(r₁ ^ 4 + r₂ ^ 4) * (r' ^ 2 - r ^ 2)| +
            |r ^ 2 * ((r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4))| := abs_sub _ _
      _ = (r₁ ^ 4 + r₂ ^ 4) * |r' ^ 2 - r ^ 2| +
            r ^ 2 * |(r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4)| := by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (sq_nonneg r)]
      _ ≤ (r₁ ^ 4 + r₂ ^ 4) * |r' ^ 2 - r ^ 2| +
            r ^ 2 * (|r₁' ^ 4 - r₁ ^ 4| + |r₂' ^ 4 - r₂ ^ 4|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ 4 * rMax ^ 5 * |r' - r| + 4 * rMax ^ 5 * |r₁' - r₁| + 4 * rMax ^ 5 * |r₂' - r₂| := by
          linarith only [hqr, hq1, hq2]
  have hden_q : 4 * rMin ^ 4 ≤ 4 * r ^ 2 * r' ^ 2 := by
    have h1 : rMin ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hrMin.le hr_lo 2
    have h2 : rMin ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ hrMin.le hr'_lo 2
    calc 4 * rMin ^ 4 = 4 * (rMin ^ 2 * rMin ^ 2) := by ring
      _ ≤ 4 * (r ^ 2 * r' ^ 2) := by gcongr
      _ = 4 * r ^ 2 * r' ^ 2 := by ring
  have hquot_H : |((r₁ ^ 4 + r₂ ^ 4) * (r' ^ 2 - r ^ 2) -
      r ^ 2 * ((r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4))) / (4 * r ^ 2 * r' ^ 2)| ≤
      (rMax ^ 5 / rMin ^ 4) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * r ^ 2 * r' ^ 2),
      div_le_iff₀ (by positivity)]
    calc |(r₁ ^ 4 + r₂ ^ 4) * (r' ^ 2 - r ^ 2) -
            r ^ 2 * ((r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4))|
        ≤ 4 * rMax ^ 5 * |r' - r| + 4 * rMax ^ 5 * |r₁' - r₁| + 4 * rMax ^ 5 * |r₂' - r₂| :=
          hnum_q
      _ = (rMax ^ 5 / rMin ^ 4) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) * (4 * rMin ^ 4) := by
          field_simp [hrMin.ne']
      _ ≤ (rMax ^ 5 / rMin ^ 4) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) *
            (4 * r ^ 2 * r' ^ 2) :=
          mul_le_mul_of_nonneg_left hden_q (by positivity)
  have hr_p2 := abs_pow2_sub_le hr_pos.le hr_hi hr'_pos.le hr'_hi
  have hr1_p2 := abs_pow2_sub_le hr1_nn hr1_hi hr1'_nn hr1'_hi
  have hr2_p2 := abs_pow2_sub_le hr2_nn hr2_hi hr2'_nn hr2'_hi
  have htri0 : |r₁' ^ 2 - r₁ ^ 2 + (r₂' ^ 2 - r₂ ^ 2) - (r' ^ 2 - r ^ 2)| ≤
      |r₁' ^ 2 - r₁ ^ 2| + |r₂' ^ 2 - r₂ ^ 2| + |r' ^ 2 - r ^ 2| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have htri1 : |H' - H| ≤ |r₁' ^ 2 - r₁ ^ 2| + |r₂' ^ 2 - r₂ ^ 2| + |r' ^ 2 - r ^ 2| +
      |((r₁ ^ 4 + r₂ ^ 4) * (r' ^ 2 - r ^ 2) -
        r ^ 2 * ((r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4))) / (4 * r ^ 2 * r' ^ 2)| := by
    rw [hdiff]
    exact (abs_add_le _ _).trans (add_le_add htri0 le_rfl)
  have h2_le_4 : 2 * rMax * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) ≤
      4 * rMax * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by
    have hnn : 0 ≤ |r' - r| + |r₁' - r₁| + |r₂' - r₂| := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [hrMax_pos]) hnn
  calc |H' - H|
      ≤ |r₁' ^ 2 - r₁ ^ 2| + |r₂' ^ 2 - r₂ ^ 2| + |r' ^ 2 - r ^ 2| +
          |((r₁ ^ 4 + r₂ ^ 4) * (r' ^ 2 - r ^ 2) -
            r ^ 2 * ((r₁' ^ 4 - r₁ ^ 4) + (r₂' ^ 4 - r₂ ^ 4))) / (4 * r ^ 2 * r' ^ 2)| := htri1
    _ ≤ 2 * rMax * |r₁' - r₁| + 2 * rMax * |r₂' - r₂| + 2 * rMax * |r' - r| +
          (rMax ^ 5 / rMin ^ 4) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by gcongr
    _ = 2 * rMax * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) +
          (rMax ^ 5 / rMin ^ 4) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by ring
    _ ≤ 4 * rMax * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) +
          (rMax ^ 5 / rMin ^ 4) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) :=
        add_le_add h2_le_4 le_rfl
    _ = (4 * rMax + rMax ^ 5 / rMin ^ 4) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by ring

/-- Explicit local Lipschitz constant for `reconstructTarget` in the three sphere radii
`(r, r₁, r₂)` under `r, r' ∈ [rMin, rMax]`, `rᵢ, rᵢ' ∈ [0, rMax]`, and height lower bound `hMin²`.
-/
theorem reconstructTarget_lipschitz_explicit {rMin rMax hMin : ℝ}
    (hrMin : 0 < rMin) (hrMax : rMin ≤ rMax) (hhMin : 0 < hMin)
    {xd xs : EuclideanSpace ℝ (Fin 3)} {θ₁ θ₂ r r₁ r₂ r' r₁' r₂' : ℝ}
    (hr_lo : rMin ≤ r) (hr_hi : r ≤ rMax) (hr'_lo : rMin ≤ r') (hr'_hi : r' ≤ rMax)
    (hr1_nn : 0 ≤ r₁) (hr1_hi : r₁ ≤ rMax) (hr1'_nn : 0 ≤ r₁') (hr1'_hi : r₁' ≤ rMax)
    (hr2_nn : 0 ≤ r₂) (hr2_hi : r₂ ≤ rMax) (hr2'_nn : 0 ≤ r₂') (hr2'_hi : r₂' ≤ rMax)
    (hH : hMin ^ 2 ≤ r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2)
    (hH' : hMin ^ 2 ≤ r₁' ^ 2 + r₂' ^ 2 - (r₁' ^ 4 + r₂' ^ 4) / (4 * r' ^ 2) - r' ^ 2) :
    ‖reconstructTarget xd xs θ₁ θ₂ r' r₁' r₂' - reconstructTarget xd xs θ₁ θ₂ r r₁ r₂‖ ≤
      (4 * (1 + rMax ^ 2 / (2 * rMin ^ 2) + rMax ^ 2 / rMin ^ 2) +
          (4 * rMax + rMax ^ 5 / rMin ^ 4) / (2 * hMin)) *
        (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by
  let Lx : ℝ := 1 + rMax ^ 2 / (2 * rMin ^ 2) + rMax ^ 2 / rMin ^ 2
  let LH : ℝ := 4 * rMax + rMax ^ 5 / rMin ^ 4
  let L : ℝ := 4 * Lx + LH / (2 * hMin)
  have hrMax_pos : 0 < rMax := lt_of_lt_of_le hrMin hrMax
  have hLx : 0 < Lx := by positivity
  have hx_lip : |(2 * r' ^ 2 - r₁' ^ 2) / (2 * r') - (2 * r ^ 2 - r₁ ^ 2) / (2 * r)| ≤
      Lx * (|r' - r| + |r₁' - r₁|) :=
    proj_lip_bound hrMin hr_lo hr_hi hr'_lo hr'_hi hr1_nn hr1_hi hr1'_nn hr1'_hi
  have hy_lip : |(2 * r' ^ 2 - r₂' ^ 2) / (2 * r') - (2 * r ^ 2 - r₂ ^ 2) / (2 * r)| ≤
      Lx * (|r' - r| + |r₂' - r₂|) :=
    proj_lip_bound hrMin hr_lo hr_hi hr'_lo hr'_hi hr2_nn hr2_hi hr2'_nn hr2'_hi
  set H : ℝ := r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2
  set H' : ℝ := r₁' ^ 2 + r₂' ^ 2 - (r₁' ^ 4 + r₂' ^ 4) / (4 * r' ^ 2) - r' ^ 2
  have hH_lip : |H' - H| ≤ LH * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) :=
    height_sq_lip_bound hrMin hrMax hr_lo hr_hi hr'_lo hr'_hi hr1_nn hr1_hi hr1'_nn hr1'_hi
      hr2_nn hr2_hi hr2'_nn hr2'_hi
  have hc3_lip : |Real.sqrt H' - Real.sqrt H| ≤ (LH / (2 * hMin)) *
      (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by
    have hH_pos : 0 < H := lt_of_lt_of_le (sq_pos_of_pos hhMin) hH
    have hH'_pos : 0 < H' := lt_of_lt_of_le (sq_pos_of_pos hhMin) hH'
    have hsH : hMin ≤ Real.sqrt H := by
      rw [← Real.sqrt_sq hhMin.le]; exact Real.sqrt_le_sqrt hH
    have hsH' : hMin ≤ Real.sqrt H' := by
      rw [← Real.sqrt_sq hhMin.le]; exact Real.sqrt_le_sqrt hH'
    have hsum_pos : 0 < Real.sqrt H' + Real.sqrt H := by linarith only [hsH, hsH', hhMin]
    have hid : Real.sqrt H' - Real.sqrt H = (H' - H) / (Real.sqrt H' + Real.sqrt H) := by
      rw [eq_div_iff hsum_pos.ne', mul_comm, ← sq_sub_sq,
        Real.sq_sqrt hH'_pos.le, Real.sq_sqrt hH_pos.le]
    rw [hid, abs_div, abs_of_pos hsum_pos]
    calc |H' - H| / (Real.sqrt H' + Real.sqrt H)
        ≤ |H' - H| / (2 * hMin) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith only [hsH, hsH'])
      _ ≤ (LH * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|)) / (2 * hMin) :=
          div_le_div_of_nonneg_right hH_lip (by positivity)
      _ = (LH / (2 * hMin)) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by ring
  set w := reconstructTarget xd xs θ₁ θ₂ r' r₁' r₂' - reconstructTarget xd xs θ₁ θ₂ r r₁ r₂
  have hw0 : |w 0| ≤ Lx * (|r' - r| + |r₁' - r₁|) + Lx * (|r' - r| + |r₂' - r₂|) := by
    simp only [w, PiLp.sub_apply, reconstructTarget_apply, Matrix.cons_val_zero]
    set dx := (2 * r' ^ 2 - r₁' ^ 2) / (2 * r') - (2 * r ^ 2 - r₁ ^ 2) / (2 * r)
    set dy := (2 * r' ^ 2 - r₂' ^ 2) / (2 * r') - (2 * r ^ 2 - r₂ ^ 2) / (2 * r)
    have hrew : ((1 / 2 : ℝ) • (xd + xs)) 0 + (2 * r' ^ 2 - r₁' ^ 2) / (2 * r') * Real.cos θ₁ +
          (2 * r' ^ 2 - r₂' ^ 2) / (2 * r') * Real.cos θ₂ -
        (((1 / 2 : ℝ) • (xd + xs)) 0 + (2 * r ^ 2 - r₁ ^ 2) / (2 * r) * Real.cos θ₁ +
          (2 * r ^ 2 - r₂ ^ 2) / (2 * r) * Real.cos θ₂) =
        dx * Real.cos θ₁ + dy * Real.cos θ₂ := by dsimp [dx, dy]; ring
    rw [hrew]
    calc |dx * Real.cos θ₁ + dy * Real.cos θ₂|
        ≤ |dx * Real.cos θ₁| + |dy * Real.cos θ₂| := abs_add_le _ _
      _ = |dx| * |Real.cos θ₁| + |dy| * |Real.cos θ₂| := by rw [abs_mul, abs_mul]
      _ ≤ |dx| * 1 + |dy| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one θ₁
          · exact Real.abs_cos_le_one θ₂
      _ ≤ Lx * (|r' - r| + |r₁' - r₁|) + Lx * (|r' - r| + |r₂' - r₂|) := by
          rw [mul_one, mul_one]; exact add_le_add hx_lip hy_lip
  have hw1 : |w 1| ≤ Lx * (|r' - r| + |r₁' - r₁|) + Lx * (|r' - r| + |r₂' - r₂|) := by
    simp only [w, PiLp.sub_apply, reconstructTarget_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    set dx := (2 * r' ^ 2 - r₁' ^ 2) / (2 * r') - (2 * r ^ 2 - r₁ ^ 2) / (2 * r)
    set dy := (2 * r' ^ 2 - r₂' ^ 2) / (2 * r') - (2 * r ^ 2 - r₂ ^ 2) / (2 * r)
    have hrew : ((1 / 2 : ℝ) • (xd + xs)) 1 + (2 * r' ^ 2 - r₁' ^ 2) / (2 * r') * Real.sin θ₁ +
          (2 * r' ^ 2 - r₂' ^ 2) / (2 * r') * Real.sin θ₂ -
        (((1 / 2 : ℝ) • (xd + xs)) 1 + (2 * r ^ 2 - r₁ ^ 2) / (2 * r) * Real.sin θ₁ +
          (2 * r ^ 2 - r₂ ^ 2) / (2 * r) * Real.sin θ₂) =
        dx * Real.sin θ₁ + dy * Real.sin θ₂ := by dsimp [dx, dy]; ring
    rw [hrew]
    calc |dx * Real.sin θ₁ + dy * Real.sin θ₂|
        ≤ |dx * Real.sin θ₁| + |dy * Real.sin θ₂| := abs_add_le _ _
      _ = |dx| * |Real.sin θ₁| + |dy| * |Real.sin θ₂| := by rw [abs_mul, abs_mul]
      _ ≤ |dx| * 1 + |dy| * 1 := by
          gcongr
          · exact Real.abs_sin_le_one θ₁
          · exact Real.abs_sin_le_one θ₂
      _ ≤ Lx * (|r' - r| + |r₁' - r₁|) + Lx * (|r' - r| + |r₂' - r₂|) := by
          rw [mul_one, mul_one]; exact add_le_add hx_lip hy_lip
  have hw2 : |w 2| ≤ (LH / (2 * hMin)) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by
    simpa [w, PiLp.sub_apply, reconstructTarget_apply, H, H'] using hc3_lip
  have hxy_bound : Lx * (|r' - r| + |r₁' - r₁|) + Lx * (|r' - r| + |r₂' - r₂|) ≤
      2 * Lx * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by
    have h1 : 0 ≤ Lx * |r₁' - r₁| := mul_nonneg hLx.le (abs_nonneg _)
    have h2 : 0 ≤ Lx * |r₂' - r₂| := mul_nonneg hLx.le (abs_nonneg _)
    linarith only [h1, h2]
  calc ‖w‖ ≤ |w 0| + |w 1| + |w 2| := norm_three_le_sum_abs w
    _ ≤ 2 * Lx * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) +
          2 * Lx * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) +
          (LH / (2 * hMin)) * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) :=
        add_le_add (add_le_add (hw0.trans hxy_bound) (hw1.trans hxy_bound)) hw2
    _ = L * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by dsimp [L]; ring

/-- Local Lipschitz stability of `reconstructTarget` with respect to the three sphere radii
`(r, r₁, r₂)` near any non-degenerate configuration (`r ≥ r_min > 0`, `c₃² ≥ h_min² > 0`). -/
theorem reconstructTarget_lipschitz_local {rMin rMax hMin : ℝ}
    (hrMin : 0 < rMin) (hrMax : rMin ≤ rMax) (hhMin : 0 < hMin) :
    ∃ L > 0, ∀ (xd xs : EuclideanSpace ℝ (Fin 3)) (θ₁ θ₂ r r₁ r₂ r' r₁' r₂' : ℝ),
      rMin ≤ r → r ≤ rMax → rMin ≤ r' → r' ≤ rMax →
      0 ≤ r₁ → r₁ ≤ rMax → 0 ≤ r₁' → r₁' ≤ rMax →
      0 ≤ r₂ → r₂ ≤ rMax → 0 ≤ r₂' → r₂' ≤ rMax →
      hMin ^ 2 ≤ r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2 →
      hMin ^ 2 ≤ r₁' ^ 2 + r₂' ^ 2 - (r₁' ^ 4 + r₂' ^ 4) / (4 * r' ^ 2) - r' ^ 2 →
      ‖reconstructTarget xd xs θ₁ θ₂ r' r₁' r₂' - reconstructTarget xd xs θ₁ θ₂ r r₁ r₂‖ ≤
        L * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := by
  have hrMax_pos : 0 < rMax := lt_of_lt_of_le hrMin hrMax
  let L : ℝ := 4 * (1 + rMax ^ 2 / (2 * rMin ^ 2) + rMax ^ 2 / rMin ^ 2) +
    (4 * rMax + rMax ^ 5 / rMin ^ 4) / (2 * hMin)
  exact ⟨L, by positivity, fun _ _ _ _ _ _ _ _ _ _ hr_lo hr_hi hr'_lo hr'_hi
      hr1_nn hr1_hi hr1'_nn hr1'_hi hr2_nn hr2_hi hr2'_nn hr2'_hi hH hH' ↦
    reconstructTarget_lipschitz_explicit hrMin hrMax hhMin hr_lo hr_hi hr'_lo hr'_hi
      hr1_nn hr1_hi hr1'_nn hr1'_hi hr2_nn hr2_hi hr2'_nn hr2'_hi hH hH'⟩

/-- Shifting an S-D pair `(x_d, x_s)` by the same planar offset leaves `‖x_d - x_s‖` and
therefore `sphereRadius` invariant. -/
@[grind =]
theorem sphereRadius_shiftedPair (v D lam : ℝ) (xd xs : EuclideanSpace ℝ (Fin 3)) (r θ : ℝ) :
    sphereRadius v D lam (shiftedPair xd xs r θ).1 (shiftedPair xd xs r θ).2 =
      sphereRadius v D lam xd xs := by
  rw [sphereRadius_def, sphereRadius_def, shiftedPair_apply]
  have hsub : (xd + r • planarDir θ) - (xs + r • planarDir θ) = xd - xs := by abel
  rw [hsub]

/-- Local Lipschitz bound for `sphereRadius v D · xd xs` on the non-degenerate range
`sphereRadius ≥ rMin > 0` and `0 ≤ λ ≤ lamMax`. -/
theorem abs_sphereRadius_sub_le {v D rMin lamMax : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hrMin : 0 < rMin) (hlamMax : 0 ≤ lamMax) {xd xs : EuclideanSpace ℝ (Fin 3)}
    {lam lam' : ℝ} (hlam : 0 ≤ lam) (hlam_hi : lam ≤ lamMax) (hlam' : 0 ≤ lam')
    (hlam'_hi : lam' ≤ lamMax) (hr : rMin ≤ sphereRadius v D lam xd xs)
    (hr' : rMin ≤ sphereRadius v D lam' xd xs) :
    |sphereRadius v D lam' xd xs - sphereRadius v D lam xd xs| ≤
      (v * D * lamMax / rMin) * |lam' - lam| := by
  set r := sphereRadius v D lam xd xs
  set r' := sphereRadius v D lam' xd xs
  have hr_pos : 0 < r := lt_of_lt_of_le hrMin hr
  have hr'_pos : 0 < r' := lt_of_lt_of_le hrMin hr'
  have hsum_pos : 0 < r' + r := add_pos hr'_pos hr_pos
  have hrad : 0 ≤ v * D * lam ^ 2 - ‖xd - xs‖ ^ 2 / 4 := by
    by_contra hlt; push Not at hlt
    have hr0 : r = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
    linarith
  have hrad' : 0 ≤ v * D * lam' ^ 2 - ‖xd - xs‖ ^ 2 / 4 := by
    by_contra hlt; push Not at hlt
    have hr0 : r' = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
    linarith
  have hsq : r ^ 2 = v * D * lam ^ 2 - ‖xd - xs‖ ^ 2 / 4 := Real.sq_sqrt hrad
  have hsq' : r' ^ 2 = v * D * lam' ^ 2 - ‖xd - xs‖ ^ 2 / 4 := Real.sq_sqrt hrad'
  have hdiff : r' - r = v * D * (lam' + lam) * (lam' - lam) / (r' + r) := by
    rw [eq_div_iff hsum_pos.ne', mul_comm (r' - r), ← sq_sub_sq, hsq', hsq]; ring
  have hvd_nn : 0 ≤ v * D := by positivity
  have hlam_sum_nn : 0 ≤ lam' + lam := by linarith
  have hlam_sum_le : lam' + lam ≤ 2 * lamMax := by linarith
  have hden_ge : 2 * rMin ≤ r' + r := by linarith
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_nonneg hvd_nn, abs_of_nonneg hlam_sum_nn,
    abs_of_pos hsum_pos]
  calc v * D * (lam' + lam) * |lam' - lam| / (r' + r)
      ≤ (v * D * (2 * lamMax) * |lam' - lam|) / (2 * rMin) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_sum_le hvd_nn)
            (abs_nonneg _))
          (by positivity) hden_ge
    _ = (v * D * lamMax / rMin) * |lam' - lam| := by field_simp [hrMin.ne']

/-- Local Lipschitz stability of `reconstructTarget` with respect to the three distance
parameters `(λ, λ₁, λ₂)` when each sphere radius lies in `[rMin, rMax]`, `0 ≤ λ_i ≤ lamMax`,
and the height discriminant is bounded below by `hMin² > 0`. -/
theorem reconstructTarget_dist_lipschitz_local {v D rMin rMax hMin lamMax : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hrMin : 0 < rMin) (hrMax : rMin ≤ rMax) (hhMin : 0 < hMin)
    (hlamMax : 0 ≤ lamMax) :
    ∃ L > 0, ∀ (xd xs xd₁ xs₁ xd₂ xs₂ : EuclideanSpace ℝ (Fin 3))
      (θ₁ θ₂ lam lam₁ lam₂ lam' lam₁' lam₂' : ℝ),
      let r := sphereRadius v D lam xd xs
      let r₁ := sphereRadius v D lam₁ xd₁ xs₁
      let r₂ := sphereRadius v D lam₂ xd₂ xs₂
      let r' := sphereRadius v D lam' xd xs
      let r₁' := sphereRadius v D lam₁' xd₁ xs₁
      let r₂' := sphereRadius v D lam₂' xd₂ xs₂
      0 ≤ lam → lam ≤ lamMax → 0 ≤ lam' → lam' ≤ lamMax →
      0 ≤ lam₁ → lam₁ ≤ lamMax → 0 ≤ lam₁' → lam₁' ≤ lamMax →
      0 ≤ lam₂ → lam₂ ≤ lamMax → 0 ≤ lam₂' → lam₂' ≤ lamMax →
      rMin ≤ r → r ≤ rMax → rMin ≤ r' → r' ≤ rMax →
      rMin ≤ r₁ → r₁ ≤ rMax → rMin ≤ r₁' → r₁' ≤ rMax →
      rMin ≤ r₂ → r₂ ≤ rMax → rMin ≤ r₂' → r₂' ≤ rMax →
      hMin ^ 2 ≤ r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2 →
      hMin ^ 2 ≤ r₁' ^ 2 + r₂' ^ 2 - (r₁' ^ 4 + r₂' ^ 4) / (4 * r' ^ 2) - r' ^ 2 →
      ‖reconstructTarget xd xs θ₁ θ₂ r' r₁' r₂' - reconstructTarget xd xs θ₁ θ₂ r r₁ r₂‖ ≤
        L * (|lam' - lam| + |lam₁' - lam₁| + |lam₂' - lam₂|) := by
  obtain ⟨Lr, hLr, hrlip⟩ := reconstructTarget_lipschitz_local hrMin hrMax hhMin
  let Ls : ℝ := v * D * lamMax / rMin
  refine ⟨Lr * max Ls 1, by positivity, ?_⟩
  intro xd xs xd₁ xs₁ xd₂ xs₂ θ₁ θ₂ lam lam₁ lam₂ lam' lam₁' lam₂'
    r r₁ r₂ r' r₁' r₂' hlam hlam_hi hlam' hlam'_hi hlam1 hlam1_hi hlam1' hlam1'_hi
    hlam2 hlam2_hi hlam2' hlam2'_hi hr_lo hr_hi hr'_lo hr'_hi hr1_lo hr1_hi hr1'_lo hr1'_hi
    hr2_lo hr2_hi hr2'_lo hr2'_hi hH hH'
  have h1 := hrlip xd xs θ₁ θ₂ r r₁ r₂ r' r₁' r₂' hr_lo hr_hi hr'_lo hr'_hi
    (le_trans hrMin.le hr1_lo) hr1_hi (le_trans hrMin.le hr1'_lo) hr1'_hi
    (le_trans hrMin.le hr2_lo) hr2_hi (le_trans hrMin.le hr2'_lo) hr2'_hi hH hH'
  have hdr := abs_sphereRadius_sub_le hv hD hrMin hlamMax hlam hlam_hi hlam' hlam'_hi hr_lo hr'_lo
  have hdr1 := abs_sphereRadius_sub_le hv hD hrMin hlamMax hlam1 hlam1_hi hlam1' hlam1'_hi
    hr1_lo hr1'_lo
  have hdr2 := abs_sphereRadius_sub_le hv hD hrMin hlamMax hlam2 hlam2_hi hlam2' hlam2'_hi
    hr2_lo hr2'_lo
  have hLs : Ls ≤ max Ls 1 := le_max_left Ls 1
  have hdr' : |r' - r| ≤ max Ls 1 * |lam' - lam| :=
    hdr.trans (mul_le_mul_of_nonneg_right hLs (abs_nonneg _))
  have hdr1' : |r₁' - r₁| ≤ max Ls 1 * |lam₁' - lam₁| :=
    hdr1.trans (mul_le_mul_of_nonneg_right hLs (abs_nonneg _))
  have hdr2' : |r₂' - r₂| ≤ max Ls 1 * |lam₂' - lam₂| :=
    hdr2.trans (mul_le_mul_of_nonneg_right hLs (abs_nonneg _))
  calc ‖reconstructTarget xd xs θ₁ θ₂ r' r₁' r₂' - reconstructTarget xd xs θ₁ θ₂ r r₁ r₂‖
      ≤ Lr * (|r' - r| + |r₁' - r₁| + |r₂' - r₂|) := h1
    _ ≤ Lr * (max Ls 1 * |lam' - lam| + max Ls 1 * |lam₁' - lam₁| +
          max Ls 1 * |lam₂' - lam₂|) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hdr' hdr1') hdr2') hLr.le
    _ = (Lr * max Ls 1) * (|lam' - lam| + |lam₁' - lam₁| + |lam₂' - lam₂|) := by ring

end Papers.arxiv_2502_01037
