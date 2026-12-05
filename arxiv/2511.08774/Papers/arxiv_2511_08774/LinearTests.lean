module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.NumericalImplementation
public import Papers.arxiv_2511_08774.QuadratureError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Dimensional Linear Transport Tests and Convergence Specializations (Section 4.2)

Formalization in Lean with standard axioms of the two-dimensional linear transport test cases,
modeling and numerical parameter tables (`tab_param`, `tab_param_num`), exact flat-surface
solutions and specialization of the convergence theorem to `eq_error_constant_height` and
`eq_error_constant_height2`, surface perturbation profiles (`z₁`, `z₂`, `z₃`), and literal-text
errata (`erratum_eq_l2_relative_error`, `erratum_z2_not_strictly_decreasing`) from Section 4.2 of
R. Bailo, J. Binard, P. Degond, P. Noble, *A Particle method for stationary transport equations*.

## Main declarations

* **2D geometry, linear field & PDE**: `Papers.arxiv_2511_08774.coord2`,
  `Papers.arxiv_2511_08774.linearBottomVel`, `Papers.arxiv_2511_08774.bottomSurfaceHeight`,
  `Papers.arxiv_2511_08774.boundaryWeight`, `Papers.arxiv_2511_08774.IsLinearTransportSol`.
* **Parameters & error**: `Papers.arxiv_2511_08774.paramLx`,
  `Papers.arxiv_2511_08774.paramLy`, `Papers.arxiv_2511_08774.paramTheta`,
  `Papers.arxiv_2511_08774.paramU0`, `Papers.arxiv_2511_08774.hChar`,
  `Papers.arxiv_2511_08774.epsChar`, `Papers.arxiv_2511_08774.dsChar`,
  `Papers.arxiv_2511_08774.signedLinfRelError`, `Papers.arxiv_2511_08774.linfRelError`,
  `Papers.arxiv_2511_08774.erratum_eq_l2_relative_error`.
* **Flat-surface convergence**: `Papers.arxiv_2511_08774.flatSurface_const_sol`,
  `Papers.arxiv_2511_08774.flatSurface_linear_sol`,
  `Papers.arxiv_2511_08774.eq_error_constant_height`,
  `Papers.arxiv_2511_08774.eq_error_constant_height2`.
* **Surfaces (`z₁`, `z₂`, `z₃`)**: `Papers.arxiv_2511_08774.surfaceZ1`,
  `Papers.arxiv_2511_08774.surfaceZ2`, `Papers.arxiv_2511_08774.surfaceZ3`,
  `Papers.arxiv_2511_08774.erratum_z2_not_strictly_decreasing`,
  `Papers.arxiv_2511_08774.strictAntiOn_bottomSurface_z2`,
  `Papers.arxiv_2511_08774.pos_a_x_z2`.

## Source correspondence

Formalizes Section 4.2 (`\subsection{Numerical study of convergence}`), Tables `tab_param` and
`tab_param_num`, equations `(eq_syst_linear_h)`, `(eq_a_linear_inside)`, `(eq_a_linear_outside)`,
`(eq_l2_relative_error)`, `(eq_error_constant_height)`, `(eq_error_constant_height2)`, and
`(eq_function_z2)` of `arXiv:2511.08774v1`.

## Formalization Notes

1. `erratum_eq_l2_relative_error`: `(eq_l2_relative_error)` defines the $\ell^\infty$ relative error
   without absolute value in the numerator (`ũ - u` rather than `|ũ - u|`), yielding negative
   values whenever `ũ < u`; `linfRelError` gives the repaired $\ell^\infty$ relative error.
2. `erratum_z2_not_strictly_decreasing`: the text after `(eq_function_z2)` states that
   `x ↦ z₂(x, 0)` is strictly decreasing, whereas `z₂(x, 0) = 20 u₀ cos(8πx / Lx)` oscillates;
   the full bottom surface profile `x ↦ tan θ (Lx - x) + z₂(x, 0)` is strictly decreasing
   (`strictAntiOn_bottomSurface_z2`), so `a_x > 0` holds everywhere (`pos_a_x_z2`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

namespace Papers.arxiv_2511_08774

open TauCeti

/-! ### 1. Two-Dimensional Coordinates, Domain, and Linear Transport Field -/

section LinearTransportSetup

/-- Canonical 2D point constructor `(x, y) ↦ (x, y) ∈ CoordinateSpace 2`. -/
def coord2 (x y : ℝ) : CoordinateSpace 2 :=
  toCoord (by norm_num : 2 ≤ 2) x (WithLp.toLp 2 (fun _ : Fin 1 ↦ y))

lemma coord2_def (x y : ℝ) :
    coord2 x y = toCoord (by norm_num : 2 ≤ 2) x (WithLp.toLp 2 (fun _ : Fin 1 ↦ y)) := by
  unfold coord2; rfl
@[simp, grind =] lemma firstCoord_coord2 (x y : ℝ) : firstCoord (coord2 x y) = x := by
  rw [coord2_def, firstCoord_toCoord (by norm_num : 2 ≤ 2)]
@[simp, grind =] lemma secondCoord_coord2 (x y : ℝ) : secondCoord (coord2 x y) = y := by
  have h1 : (⟨1, by norm_num⟩ : Fin 2) = ⟨(0 : Fin 1).1 + 1, by norm_num⟩ := rfl
  rw [secondCoord_apply, h1, ← tailCoord_apply (by norm_num : 2 ≤ 2) _ 0, coord2_def,
    tailCoord_toCoord (by norm_num : 2 ≤ 2)]
lemma secondCoord_eq_tailCoord (p : CoordinateSpace 2) : secondCoord p = tailCoord p 0 := by
  have h1 : (⟨1, by norm_num⟩ : Fin 2) = ⟨(0 : Fin 1).1 + 1, by norm_num⟩ := rfl
  rw [secondCoord_apply, h1, tailCoord_apply (by norm_num : 2 ≤ 2)]
lemma coord2_firstCoord_secondCoord (p : CoordinateSpace 2) :
    coord2 (firstCoord p) (secondCoord p) = p := by
  have htail : WithLp.toLp 2 (fun _ : Fin 1 ↦ secondCoord p) = tailCoord p := by
    ext i; fin_cases i; exact secondCoord_eq_tailCoord p
  rw [coord2_def, htail, toCoord_firstCoord_tailCoord (by norm_num : 2 ≤ 2)]
lemma coord2_add (x₁ y₁ x₂ y₂ : ℝ) :
    coord2 x₁ y₁ + coord2 x₂ y₂ = coord2 (x₁ + x₂) (y₁ + y₂) := by
  apply (coordEquiv (by norm_num : 2 ≤ 2)).symm.injective
  simp only [coord2_def, toCoord_def, ← map_add, ContinuousLinearEquiv.symm_apply_apply,
    Prod.mk_add_mk, Prod.mk.injEq, true_and]
  ext i; simp
lemma coord2_smul (c x y : ℝ) : c • coord2 x y = coord2 (c * x) (c * y) := by
  apply (coordEquiv (by norm_num : 2 ≤ 2)).symm.injective
  simp only [coord2_def, toCoord_def, ← map_smul, ContinuousLinearEquiv.symm_apply_apply,
    Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, true_and]
  ext i; simp [smul_eq_mul]
lemma coord2_zero : coord2 0 0 = 0 := by
  have hz : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = (0 : CoordinateSpace 1) := by ext i; simp
  rw [coord2_def, hz, toCoord_def]
  exact map_zero (coordEquiv (by norm_num : 2 ≤ 2))
lemma norm_coord2_zero (x : ℝ) : ‖coord2 x 0‖ = |x| := by
  have h := norm_sub_toCoord_zero_tailCoord (by norm_num : 2 ≤ 2) (coord2 x 0)
  have htail : tailCoord (coord2 x 0) = (0 : CoordinateSpace 1) := by
    ext i; fin_cases i
    change tailCoord (coord2 x 0) 0 = 0
    rw [← secondCoord_eq_tailCoord, secondCoord_coord2]
  have h0 : toCoord (by norm_num : 2 ≤ 2) 0 (0 : CoordinateSpace 1) = 0 :=
    map_zero (coordEquiv (by norm_num : 2 ≤ 2))
  rw [htail, h0, sub_zero, firstCoord_coord2] at h
  exact h
@[fun_prop] lemma continuous_secondCoord : Continuous secondCoord := by
  have heq : secondCoord = (EuclideanSpace.proj (𝕜 := ℝ) ⟨1, by norm_num⟩ :
      CoordinateSpace 2 →L[ℝ] ℝ) := by ext p; exact secondCoord_apply p
  rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by norm_num⟩ : Fin 2)).continuous
lemma contDiff_secondCoord {n : ℕ∞ω} : ContDiff ℝ n secondCoord := by
  have heq : secondCoord = (EuclideanSpace.proj (𝕜 := ℝ) ⟨1, by norm_num⟩ :
      CoordinateSpace 2 →L[ℝ] ℝ) := by ext p; exact secondCoord_apply p
  rw [heq]; exact ContinuousLinearMap.contDiff _
lemma contDiff_coord2 {n : ℕ∞ω} : ContDiff ℝ n (fun p : ℝ × ℝ ↦ coord2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ coord2 p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • coord2 1 0 + p.2 • coord2 0 1 := by
    ext ⟨x, y⟩ i; rw [coord2_smul, coord2_smul, coord2_add]; simp
  rw [heq]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

lemma fderivDivergence_two_apply (v : CoordinateSpace 2 → CoordinateSpace 2)
    (p : CoordinateSpace 2) :
    MeasureTheory.fderivDivergence v p =
      fderiv ℝ (fun y ↦ firstCoord (v y)) p (coord2 1 0) +
        fderiv ℝ (fun y ↦ secondCoord (v y)) p (coord2 0 1) := by
  rw [MeasureTheory.fderivDivergence_apply, Fin.sum_univ_two]
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = coord2 1 0 := by
    ext i; fin_cases i
    · rw [← firstCoord_apply (by norm_num : 2 ≤ 2) (coord2 1 0), firstCoord_coord2]; simp
    · rw [← secondCoord_apply (coord2 1 0), secondCoord_coord2]; simp
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = coord2 0 1 := by
    ext i; fin_cases i
    · rw [← firstCoord_apply (by norm_num : 2 ≤ 2) (coord2 0 1), firstCoord_coord2]; simp
    · rw [← secondCoord_apply (coord2 0 1), secondCoord_coord2]; simp
  have hf : (fun y ↦ v y (0 : Fin 2)) = fun y ↦ firstCoord (v y) :=
    funext fun y ↦ (firstCoord_apply (by norm_num : 2 ≤ 2) (v y)).symm
  have hs : (fun y ↦ v y (1 : Fin 2)) = fun y ↦ secondCoord (v y) :=
    funext fun y ↦ (secondCoord_apply (v y)).symm
  rw [he0, he1, hf, hs]

/-- Piecewise linear transport velocity `(eq_a_linear_inside)` / `(eq_a_linear_outside)`:
${\bf a}(x, y) = (\tan \theta - \partial_x z(x, y), -\partial_y z(x, y))$ inside
$\Omega = [0, L_x] \times [0, L_y]$ and $(\tan \theta, 0)$ outside $\Omega$. -/
def linearBottomVel (θ Lx Ly : ℝ) (z : CoordinateSpace 2 → ℝ) (p : CoordinateSpace 2) :
    CoordinateSpace 2 := by
  classical
  exact if p ∈ omegaRect Lx Ly then
    coord2 (Real.tan θ - fderiv ℝ z p (coord2 1 0)) (-fderiv ℝ z p (coord2 0 1))
  else coord2 (Real.tan θ) 0

lemma linearBottomVel_eq_inside {θ Lx Ly : ℝ} {z : CoordinateSpace 2 → ℝ} {p : CoordinateSpace 2}
    (hp : p ∈ omegaRect Lx Ly) :
    linearBottomVel θ Lx Ly z p =
      coord2 (Real.tan θ - fderiv ℝ z p (coord2 1 0)) (-fderiv ℝ z p (coord2 0 1)) := by
  unfold linearBottomVel; split_ifs; rfl
lemma linearBottomVel_eq_outside {θ Lx Ly : ℝ} {z : CoordinateSpace 2 → ℝ}
    {p : CoordinateSpace 2} (hp : p ∉ omegaRect Lx Ly) :
    linearBottomVel θ Lx Ly z p = coord2 (Real.tan θ) 0 := by
  unfold linearBottomVel; split_ifs; rfl
@[simp] lemma linearBottomVel_zero_eq (θ Lx Ly : ℝ) (p : CoordinateSpace 2) :
    linearBottomVel θ Lx Ly (fun _ ↦ 0) p = coord2 (Real.tan θ) 0 := by
  unfold linearBottomVel; split_ifs <;> simp

/-- Bottom surface height `(x, y) ↦ tan θ (L_x - x) + z(x, y)` from Section 4.2. -/
def bottomSurfaceHeight (θ Lx : ℝ) (z : CoordinateSpace 2 → ℝ) (p : CoordinateSpace 2) : ℝ :=
  Real.tan θ * (Lx - firstCoord p) + z p

lemma bottomSurfaceHeight_def (θ Lx : ℝ) (z : CoordinateSpace 2 → ℝ) :
    bottomSurfaceHeight θ Lx z = fun p ↦ Real.tan θ * (Lx - firstCoord p) + z p := by
  unfold bottomSurfaceHeight; rfl
@[simp] lemma bottomSurfaceHeight_apply (θ Lx : ℝ) (z : CoordinateSpace 2 → ℝ)
    (p : CoordinateSpace 2) :
    bottomSurfaceHeight θ Lx z p = Real.tan θ * (Lx - firstCoord p) + z p := by
  unfold bottomSurfaceHeight; rfl

/-- Boundary particle weight $w_0 := \tan \theta\,\Delta s\,\varepsilon$ from `tab_param_num`. -/
def boundaryWeight (θ Δs ε : ℝ) : ℝ := Real.tan θ * Δs * ε

lemma boundaryWeight_def (θ Δs ε : ℝ) : boundaryWeight θ Δs ε = Real.tan θ * Δs * ε := by
  unfold boundaryWeight; rfl
@[simp] lemma boundaryWeight_apply (θ Δs ε : ℝ) :
    boundaryWeight θ Δs ε = Real.tan θ * Δs * ε := by
  unfold boundaryWeight; rfl

/-- Linear transport boundary-value system `(eq_syst_linear_h)`:
`div(a u)(x, y) = r(x, y)` on $\tilde{\Omega}$ and `u(0, y) = u₀(y)` for `y ∈ [0, L_y]`. -/
def IsLinearTransportSol (Lx Ly h : ℝ) (a : CoordinateSpace 2 → CoordinateSpace 2)
    (r : CoordinateSpace 2 → ℝ) (u₀ : ℝ → ℝ) (u : CoordinateSpace 2 → ℝ) : Prop :=
  (∀ p ∈ extendedOmegaRect Lx Ly h,
      MeasureTheory.fderivDivergence (fun q ↦ u q • a q) p = r p) ∧
    (∀ y ∈ Icc 0 Ly, u (coord2 0 y) = u₀ y)

lemma isLinearTransportSol_def (Lx Ly h : ℝ) (a : CoordinateSpace 2 → CoordinateSpace 2)
    (r : CoordinateSpace 2 → ℝ) (u₀ : ℝ → ℝ) (u : CoordinateSpace 2 → ℝ) :
    IsLinearTransportSol Lx Ly h a r u₀ u =
      ((∀ p ∈ extendedOmegaRect Lx Ly h,
          MeasureTheory.fderivDivergence (fun q ↦ u q • a q) p = r p) ∧
        (∀ y ∈ Icc 0 Ly, u (coord2 0 y) = u₀ y)) := by
  unfold IsLinearTransportSol; rfl
@[simp, grind =] lemma isLinearTransportSol_iff {Lx Ly h : ℝ}
    {a : CoordinateSpace 2 → CoordinateSpace 2} {r : CoordinateSpace 2 → ℝ}
    {u₀ : ℝ → ℝ} {u : CoordinateSpace 2 → ℝ} :
    IsLinearTransportSol Lx Ly h a r u₀ u ↔
      (∀ p ∈ extendedOmegaRect Lx Ly h,
          MeasureTheory.fderivDivergence (fun q ↦ u q • a q) p = r p) ∧
        (∀ y ∈ Icc 0 Ly, u (coord2 0 y) = u₀ y) := by
  unfold IsLinearTransportSol; exact Iff.rfl

end LinearTransportSetup

/-! ### 2. Numerical Parameters and `erratum_eq_l2_relative_error` -/

section NumericalParametersAndError

/-- Domain length $L_x = 1$ from Table `tab_param`. -/
def paramLx : ℝ := 1
/-- Domain width $L_y = 0.25$ from Table `tab_param`. -/
def paramLy : ℝ := 1 / 4
/-- Plane inclination $\theta = 39^\circ = 39\pi / 180$ from Table `tab_param`. -/
def paramTheta : ℝ := 39 * π / 180
/-- Inbound boundary water height $u_0 = 10^{-3}$ from Table `tab_param`. -/
def paramU0 : ℝ := 1 / 1000
/-- Characteristic kernel diameter $h_{\mathrm{char}} = 1/40$ from Section 4.2. -/
def hChar : ℝ := 1 / 40
/-- Characteristic transverse spacing $\varepsilon_{\mathrm{char}} = h_{\mathrm{char}}/10$. -/
def epsChar : ℝ := hChar / 10
/-- Characteristic longitudinal step $\Delta s_{\mathrm{char}} = 1/200$ from Section 4.2. -/
def dsChar : ℝ := 1 / 200
/-- Lower kernel diameter bound $h_{\min} = 2^{-4} h_{\mathrm{char}}$. -/
def hMin : ℝ := (2 : ℝ) ^ (-4 : ℤ) * hChar
/-- Upper kernel diameter bound $h_{\max} = 2^{4} h_{\mathrm{char}}$. -/
def hMax : ℝ := (2 : ℝ) ^ (4 : ℤ) * hChar
/-- Lower transverse step bound $\varepsilon_{\min} = 2^{-2} \varepsilon_{\mathrm{char}}$. -/
def epsMin : ℝ := (2 : ℝ) ^ (-2 : ℤ) * epsChar
/-- Upper transverse step bound $\varepsilon_{\max} = 2^{3} \varepsilon_{\mathrm{char}}$. -/
def epsMax : ℝ := (2 : ℝ) ^ (3 : ℤ) * epsChar
/-- Lower longitudinal step bound $\Delta s_{\min} = 2^{-5} \Delta s_{\mathrm{char}}$. -/
def dsMin : ℝ := (2 : ℝ) ^ (-5 : ℤ) * dsChar
/-- Upper longitudinal step bound $\Delta s_{\max} = 2^{5} \Delta s_{\mathrm{char}}$. -/
def dsMax : ℝ := (2 : ℝ) ^ (5 : ℤ) * dsChar

lemma paramTheta_pos : 0 < paramTheta := by rw [paramTheta]; positivity
lemma pi_div_six_lt_paramTheta : π / 6 < paramTheta := by rw [paramTheta]; linarith [Real.pi_pos]
lemma paramTheta_lt_pi_div_two : paramTheta < π / 2 := by rw [paramTheta]; linarith [Real.pi_pos]
lemma tan_paramTheta_pos : 0 < Real.tan paramTheta :=
  Real.tan_pos_of_pos_of_lt_pi_div_two paramTheta_pos paramTheta_lt_pi_div_two
lemma hChar_mem_Icc : hMin < hChar ∧ hChar < hMax := by rw [hMin, hMax, hChar]; norm_num
lemma epsChar_mem_Icc : epsMin < epsChar ∧ epsChar < epsMax := by
  rw [epsMin, epsMax, epsChar, hChar]; norm_num
lemma dsChar_mem_Icc : dsMin < dsChar ∧ dsChar < dsMax := by rw [dsMin, dsMax, dsChar]; norm_num
lemma boundaryWeight_param_pos : 0 < boundaryWeight paramTheta dsChar epsChar := by
  rw [boundaryWeight_def, dsChar, epsChar, hChar]
  exact mul_pos (mul_pos tan_paramTheta_pos (by norm_num)) (by norm_num)

/-- Literal numerator-unsigned discrete $\ell^\infty$ relative error `(eq_l2_relative_error)`. -/
def signedLinfRelError (Nx Ny : ℕ) (hNx : 0 < Nx) (hNy : 0 < Ny) (dx dy : ℝ)
    (uApprox uExact : CoordinateSpace 2 → ℝ) : ℝ :=
  let G := Finset.Icc 1 Nx ×ˢ Finset.Icc 1 Ny
  let hG : G.Nonempty := ⟨(1, 1), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hNx⟩, Finset.mem_Icc.mpr ⟨le_rfl, hNy⟩⟩⟩
  (G.sup' hG fun p ↦ uApprox (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy)) -
      uExact (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy))) /
    (G.sup' hG fun p ↦ uExact (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy)))

/-- Repaired discrete $\ell^\infty$ relative error with absolute value in numerator and
denominator. -/
def linfRelError (Nx Ny : ℕ) (hNx : 0 < Nx) (hNy : 0 < Ny) (dx dy : ℝ)
    (uApprox uExact : CoordinateSpace 2 → ℝ) : ℝ :=
  let G := Finset.Icc 1 Nx ×ˢ Finset.Icc 1 Ny
  let hG : G.Nonempty := ⟨(1, 1), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hNx⟩, Finset.mem_Icc.mpr ⟨le_rfl, hNy⟩⟩⟩
  (G.sup' hG fun p ↦ |uApprox (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy)) -
      uExact (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy))|) /
    (G.sup' hG fun p ↦ |uExact (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy))|)

lemma signedLinfRelError_def (Nx Ny : ℕ) (hNx : 0 < Nx) (hNy : 0 < Ny) (dx dy : ℝ)
    (uApprox uExact : CoordinateSpace 2 → ℝ) :
    signedLinfRelError Nx Ny hNx hNy dx dy uApprox uExact =
      (let G := Finset.Icc 1 Nx ×ˢ Finset.Icc 1 Ny
       let hG : G.Nonempty := ⟨(1, 1), Finset.mem_product.mpr
         ⟨Finset.mem_Icc.mpr ⟨le_rfl, hNx⟩, Finset.mem_Icc.mpr ⟨le_rfl, hNy⟩⟩⟩
       (G.sup' hG fun p ↦ uApprox (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy)) -
           uExact (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy))) /
         (G.sup' hG fun p ↦ uExact (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy)))) := by
  unfold signedLinfRelError; rfl

lemma linfRelError_def (Nx Ny : ℕ) (hNx : 0 < Nx) (hNy : 0 < Ny) (dx dy : ℝ)
    (uApprox uExact : CoordinateSpace 2 → ℝ) :
    linfRelError Nx Ny hNx hNy dx dy uApprox uExact =
      (let G := Finset.Icc 1 Nx ×ˢ Finset.Icc 1 Ny
       let hG : G.Nonempty := ⟨(1, 1), Finset.mem_product.mpr
         ⟨Finset.mem_Icc.mpr ⟨le_rfl, hNx⟩, Finset.mem_Icc.mpr ⟨le_rfl, hNy⟩⟩⟩
       (G.sup' hG fun p ↦ |uApprox (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy)) -
           uExact (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy))|) /
         (G.sup' hG fun p ↦ |uExact (coord2 ((p.1 : ℝ) * dx) ((p.2 : ℝ) * dy))|)) := by
  unfold linfRelError; rfl

private lemma finset_sup'_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (c : ℝ) :
    s.sup' hs (fun _ ↦ c) = c :=
  le_antisymm (Finset.sup'_le hs _ fun _ _ ↦ le_rfl) (Finset.le_sup' (fun _ ↦ c) hs.choose_spec)

/-- **Erratum counterexample for `(eq_l2_relative_error)`**: on a `2 × 2` grid with `u ≡ 1` and
underestimate `ũ ≡ 1/2`, the literal formula `signedLinfRelError` evaluates to `-1/2 < 0`,
whereas the repaired $\ell^\infty$ relative error `linfRelError` evaluates to `1/2 > 0`. -/
theorem erratum_eq_l2_relative_error :
    let hNx : (0 : ℕ) < 2 := by norm_num
    let hNy : (0 : ℕ) < 2 := by norm_num
    let uExact : CoordinateSpace 2 → ℝ := fun _ ↦ 1
    let uApprox : CoordinateSpace 2 → ℝ := fun _ ↦ 1 / 2
    signedLinfRelError 2 2 hNx hNy (1 / 2) (1 / 8) uApprox uExact < 0 ∧
      linfRelError 2 2 hNx hNy (1 / 2) (1 / 8) uApprox uExact = 1 / 2 := by
  intro hNx hNy uExact uApprox
  have h1 : signedLinfRelError 2 2 hNx hNy (1 / 2) (1 / 8) uApprox uExact = -(1 / 2) := by
    unfold signedLinfRelError; dsimp only [uApprox, uExact]
    refine (congr (congrArg (· / ·) (finset_sup'_const _ _ ((1 / 2 : ℝ) - 1)))
      (finset_sup'_const _ _ (1 : ℝ))).trans (by norm_num)
  have h2 : linfRelError 2 2 hNx hNy (1 / 2) (1 / 8) uApprox uExact = 1 / 2 := by
    unfold linfRelError; dsimp only [uApprox, uExact]
    refine (congr (congrArg (· / ·) (finset_sup'_const _ _ |(1 / 2 : ℝ) - 1|))
      (finset_sup'_const _ _ |(1 : ℝ)|)).trans (by norm_num)
  exact ⟨by linarith, h2⟩

end NumericalParametersAndError

/-! ### 3. Flat-Surface Exact Solutions and Convergence Specializations (`z = 0`) -/

section FlatSurfaceConvergence

private lemma fderivDivergence_const {d : ℕ} (v₀ : CoordinateSpace d) (x : CoordinateSpace d) :
    MeasureTheory.fderivDivergence (fun _ : CoordinateSpace d ↦ v₀) x = 0 := by
  rw [MeasureTheory.fderivDivergence_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [fderiv_const_apply]; rfl

/-- Exact constant solution on a flat surface (`z = 0`, `r = 0`, `u₀ = 1`): `u ≡ 1` solves
`(eq_syst_linear_h)`. -/
theorem flatSurface_const_sol (θ Lx Ly h : ℝ) :
    IsLinearTransportSol Lx Ly h (linearBottomVel θ Lx Ly (fun _ ↦ 0)) (fun _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [isLinearTransportSol_iff]
  refine ⟨fun p _ ↦ ?_, fun _ _ ↦ rfl⟩
  have hfn : (fun q : CoordinateSpace 2 ↦ (1 : ℝ) • linearBottomVel θ Lx Ly (fun _ ↦ 0) q) =
      fun _ ↦ coord2 (Real.tan θ) 0 := by ext q; simp [one_smul, linearBottomVel_zero_eq]
  rw [hfn, fderivDivergence_const]

/-- Exact linear solution on a flat surface (`z = 0`, constant `r`, constant `u₀`):
`u(x, y) = u₀ + r * x / tan θ` solves `(eq_syst_linear_h)` for `0 < θ < π / 2`. -/
theorem flatSurface_linear_sol {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2) (Lx Ly h r₀ u₀ : ℝ) :
    IsLinearTransportSol Lx Ly h (linearBottomVel θ Lx Ly (fun _ ↦ 0)) (fun _ ↦ r₀)
      (fun _ ↦ u₀) (fun p ↦ u₀ + r₀ * firstCoord p / Real.tan θ) := by
  have htan : Real.tan θ ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1).ne'
  let u : CoordinateSpace 2 → ℝ := fun p ↦ u₀ + r₀ * firstCoord p / Real.tan θ
  rw [isLinearTransportSol_iff]
  refine ⟨fun p _ ↦ ?_, fun y _ ↦ ?_⟩
  · have heq_a : linearBottomVel θ Lx Ly (fun _ ↦ 0) = fun _ ↦ coord2 (Real.tan θ) 0 :=
      funext fun q ↦ linearBottomVel_zero_eq θ Lx Ly q
    rw [heq_a]
    have hu_diff : DifferentiableAt ℝ u p :=
      (contDiff_const.add ((contDiff_const.mul
        (contDiff_firstCoord (by norm_num : 2 ≤ 2))).div_const
          (Real.tan θ))).differentiable one_ne_zero p
    change MeasureTheory.fderivDivergence
      (fun q ↦ u q • (fun _ : CoordinateSpace 2 ↦ coord2 (Real.tan θ) 0) q) p = r₀
    rw [fderivDivergence_smul_at hu_diff (differentiableAt_const _), fderivDivergence_const,
      mul_zero, add_zero]
    let π₀ : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by norm_num⟩ : Fin 2)
    have huL : u = fun q ↦ u₀ + (r₀ / Real.tan θ) * π₀ q := by
      ext q
      change u₀ + r₀ * firstCoord q / Real.tan θ = u₀ + (r₀ / Real.tan θ) * q ⟨0, by norm_num⟩
      rw [firstCoord_apply (by norm_num : 2 ≤ 2)]; ring
    have hd : HasFDerivAt u ((r₀ / Real.tan θ) • π₀) p := by
      rw [huL]; simpa using (π₀.hasFDerivAt.const_mul (r₀ / Real.tan θ)).const_add u₀
    rw [hd.fderiv, smul_apply, smul_eq_mul]
    change (r₀ / Real.tan θ) * firstCoord (coord2 (Real.tan θ) 0) = r₀
    rw [firstCoord_coord2, div_mul_cancel₀ _ htan]
  · rw [firstCoord_coord2]; ring

private lemma charDomain_const {d : ℕ} (hd : 2 ≤ d) (v₀ : CoordinateSpace d) :
    charDomain hd Set.univ (fun _ ↦ v₀) = Set.univ :=
  eq_univ_of_forall fun ⟨s, ξ⟩ ↦
    ⟨fun τ ↦ toCoord hd 0 ξ + τ • v₀, min (-1) (s - 1), max 1 (s + 1),
      ⟨by simp [min_lt_iff], by simp [lt_max_iff]⟩,
      ⟨by simp [min_lt_iff], by simp [lt_max_iff]⟩, by simp, fun τ _ ↦ ⟨trivial,
        by simpa using ((hasDerivAt_id' τ).smul_const v₀).const_add (toCoord hd 0 ξ)⟩⟩

private lemma charFlow_const {d : ℕ} (hd : 2 ≤ d) (v₀ : CoordinateSpace d)
    (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    charFlow hd Set.univ (fun _ ↦ v₀) (s, ξ) = toCoord hd 0 ξ + s • v₀ := by
  let φ : ℝ → CoordinateSpace d := fun τ ↦
    charFlow hd Set.univ (fun _ ↦ v₀) (τ, ξ) - (toCoord hd 0 ξ + τ • v₀)
  have hderiv : ∀ τ : ℝ, HasDerivAt φ 0 τ := fun τ ↦ by
    have hτ : (τ, ξ) ∈ charDomain hd Set.univ (fun _ ↦ v₀) := by
      rw [charDomain_const hd v₀]; trivial
    have h1 := hasDerivAt_charFlow isOpen_univ (contDiffOn_const : ContDiffOn ℝ 1 _ _) hτ
    have h2 : HasDerivAt (fun t ↦ toCoord hd 0 ξ + t • v₀) v₀ τ := by
      simpa using ((hasDerivAt_id' τ).smul_const v₀).const_add (toCoord hd 0 ξ)
    simpa [φ] using h1.fun_sub h2
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hderiv τ).differentiableAt)
    (fun τ ↦ (hderiv τ).deriv) s 0
  have h0 : φ 0 = 0 := by simp [φ, charFlow_zero]
  rw [h0] at hconst
  exact sub_eq_zero.mp hconst

private lemma charFlowJac_const {d : ℕ} (hd : 2 ≤ d) (v₀ : CoordinateSpace d)
    (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    charFlowJac hd Set.univ (fun _ ↦ v₀) (s, ξ) = firstCoord v₀ := by
  have hs : (s, ξ) ∈ charDomain hd Set.univ (fun _ ↦ v₀) := by rw [charDomain_const hd v₀]; trivial
  rw [det_fderiv_charFlow_eq_exp isOpen_univ contDiffOn_const hs]
  simp_rw [fderivDivergence_const v₀]; simp

private lemma eulerPos_const {d : ℕ} (hd : 2 ≤ d) (v₀ : CoordinateSpace d)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) (j : ℤ) :
    eulerPos hd (fun _ ↦ v₀) ε Δs k j =
      toCoord hd 0 (transverseNode d ε k) + gridTime Δs j • v₀ := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih => rw [eulerPos_add_one_of_nonneg hd _ ε Δs k (Int.natCast_nonneg n), ih,
      gridTime_add_one, add_smul, add_assoc]
  | pred n ih => rw [eulerPos_sub_one_of_nonpos hd _ ε Δs k
      (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)), ih, gridTime_sub_one, sub_smul,
      add_sub_assoc]

private lemma eulerWeight_const {d : ℕ} (hd : 2 ≤ d) (v₀ : CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) (j : ℤ) :
    eulerWeight hd (fun _ ↦ v₀) g S a₀ ε Δs k j = Δs * ε ^ (d - 1) * firstCoord v₀ := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih => rw [eulerWeight_add_one_of_nonneg hd _ g S a₀ ε Δs k (Int.natCast_nonneg n), ih,
      fderivDivergence_const, mul_zero, add_zero, mul_one]
  | pred n ih => rw [eulerWeight_sub_one_of_nonpos hd _ g S a₀ ε Δs k
      (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)), ih,
      fderivDivergence_const, mul_zero, sub_zero, mul_one]

private lemma eulerRho_const_one {d : ℕ} (hd : 2 ≤ d) (v₀ : CoordinateSpace d)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) (j : ℤ) :
    eulerRho hd (fun _ ↦ v₀) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ε Δs k j =
      Δs * ε ^ (d - 1) * firstCoord v₀ := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih => rw [eulerRho_add_one_of_nonneg hd _ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ε Δs k
      (Int.natCast_nonneg n), ih]; ring
  | pred n ih => rw [eulerRho_sub_one_of_nonpos hd _ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ε Δs k
      (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)), ih]; ring

lemma fullyDiscrApprox_const_one_eq_discrApprox {d : ℕ} (hd : 2 ≤ d) (v₀ : CoordinateSpace d)
    (ζ : ℝ → ℝ) (ℓ h ε Δs : ℝ) (x : CoordinateSpace d) :
    fullyDiscrApprox hd (fun _ ↦ v₀) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ζ ℓ h ε Δs x =
      discrApprox hd Set.univ (fun _ ↦ v₀) (fun _ ↦ 1) ζ ℓ h ε Δs x := by
  rw [fullyDiscrApprox_def, fullyDiscrApproxWith_def, discrApprox_def]
  refine tsum_congr fun j ↦ ?_
  split_ifs
  · refine tsum_congr fun k ↦ ?_
    rw [eulerPos_const, ← charFlow_const hd v₀ (gridTime Δs j) (transverseNode d ε k),
      ← partPos_def, scaledPartRho_eq_mul, scaledPartWeight_apply, partWeight_def,
      charFlowJac_const, partVal_def, mul_one, eulerRho_const_one]; ring
  · rfl

private lemma flat_velocity_hasIncomingBound {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    HasIncomingBound (by norm_num : 2 ≤ 2) (fun _ ↦ coord2 (Real.tan θ) 0)
      (Real.tan θ) (Real.tan θ) := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  rw [hasIncomingBound_iff]
  exact ⟨htan, fun _ ↦ ⟨by rw [firstCoord_coord2], by rw [norm_coord2_zero, abs_of_pos htan]⟩⟩

private lemma flat_halfSpaceStrip_subset_image {θ δ ℓ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (hℓ : δ / Real.tan θ < ℓ) :
    halfSpaceStrip 2 δ ⊆
      charFlow (by norm_num : 2 ≤ 2) Set.univ (fun _ ↦ coord2 (Real.tan θ) 0) ''
        omegaTube 2 ℓ := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  intro x hx
  rw [mem_halfSpaceStrip_iff] at hx
  refine ⟨(firstCoord x / Real.tan θ, tailCoord x), ?_, ?_⟩
  · rw [mem_omegaTube_iff]; dsimp only
    rw [div_lt_iff₀ htan] at hℓ; exact (lt_div_iff₀ htan).mpr (by linarith)
  · rw [charFlow_const]
    have hz : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = (0 : CoordinateSpace 1) := by ext i; simp
    have hvec : coord2 (Real.tan θ) 0 =
        toCoord (by norm_num : 2 ≤ 2) (Real.tan θ) (0 : CoordinateSpace 1) := by rw [coord2_def, hz]
    rw [hvec, toCoord_def, toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, smul_zero, zero_add, add_zero, div_mul_cancel₀ _ htan.ne', ← toCoord_def,
      toCoord_firstCoord_tailCoord]

/-- **Equation `(eq_error_constant_height)`** (Section 4.2): on a flat surface (`z = 0`, `r = 0`,
`u₀ = 1`) with `0 < θ < π / 2`, any compact `X ⊂ ℝ²_+`, `δ > 0`, `ℓ > δ / tan θ`, and `A > 0`,
there exists `C > 0` such that `|1 - ũ_h^{ε,Δs}(x)| ≤ C (ε / h)^2` for all `x ∈ X`, `0 < h ≤ δ`,
`0 < ε`, and `0 < Δs ≤ A ε`. -/
theorem eq_error_constant_height {θ Lx Ly δ ℓ A : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (hδ : 0 < δ) (hℓ : δ / Real.tan θ < ℓ) (hA : 0 < A)
    {X : Set (CoordinateSpace 2)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace 2) :
    ∃ C > 0, ∀ x ∈ X, ∀ {h ε Δs : ℝ},
      0 < h → h ≤ δ → 0 < ε → 0 < Δs → Δs ≤ A * ε →
      |1 - fullyDiscrApprox (by norm_num : 2 ≤ 2) (linearBottomVel θ Lx Ly (fun _ ↦ 0))
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) cubicSplineBase ℓ h ε Δs x| ≤ C * (ε / h) ^ 2 := by
  rw [show linearBottomVel θ Lx Ly (fun _ ↦ 0) = fun _ ↦ coord2 (Real.tan θ) 0 from
    funext fun q ↦ linearBottomVel_zero_eq θ Lx Ly q]
  have hΩ' : omegaTube 2 (ℓ + 1) ⊆
      charDomain (by norm_num : 2 ≤ 2) Set.univ (fun _ ↦ coord2 (Real.tan θ) 0) := by
    rw [charDomain_const]; exact subset_univ _
  obtain ⟨C, hC, hbd⟩ := exists_quadrature_err_on_compact isOpen_univ contDiffOn_const
    (flat_velocity_hasIncomingBound hθ0 hθ1) (lt_add_one ℓ) hδ hΩ'
    (flat_halfSpaceStrip_subset_image hθ0 hθ1 hℓ)
    isRadialKernel_cubicSplineBase contDiff_cubicSplineBase_norm
    (contDiffOn_const (c := (1 : ℝ))) hX hX_pos hA
  refine ⟨C, hC, fun x hx h ε Δs hh hhδ hε hΔs hΔA ↦ ?_⟩
  rw [fullyDiscrApprox_const_one_eq_discrApprox]
  have hconv : kernelConv 2 cubicSplineBase h (fun _ ↦ 1) x = 1 := by
    rw [kernelConv_apply, show (fun y : CoordinateSpace 2 ↦
        (1 : ℝ) * scaledKernel 2 cubicSplineBase h (x - y)) =
        fun y ↦ scaledKernel 2 cubicSplineBase h (x - y) from by ext y; ring,
      MeasureTheory.integral_sub_left_eq_self (scaledKernel 2 cubicSplineBase h) volume x,
      integral_scaledKernel_eq_one isRadialKernel_cubicSplineBase hh]
  simpa only [hconv] using hbd x hx hh hhδ hε hΔs hΔA

/-- **Equation `(eq_error_constant_height2)`** (Section 4.2): refined bound
`|1 - ũ_h^{ε,Δs}(x)| ≤ C ε^2 (1 + 1 / h + 1 / h^2)` on any compact `X ⊂ ℝ²_+`. -/
theorem eq_error_constant_height2 {θ Lx Ly δ ℓ A : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (hδ : 0 < δ) (hℓ : δ / Real.tan θ < ℓ) (hA : 0 < A)
    {X : Set (CoordinateSpace 2)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace 2) :
    ∃ C > 0, ∀ x ∈ X, ∀ {h ε Δs : ℝ},
      0 < h → h ≤ δ → 0 < ε → 0 < Δs → Δs ≤ A * ε →
      |1 - fullyDiscrApprox (by norm_num : 2 ≤ 2) (linearBottomVel θ Lx Ly (fun _ ↦ 0))
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) cubicSplineBase ℓ h ε Δs x| ≤
        C * ε ^ 2 * (1 + 1 / h + 1 / h ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := eq_error_constant_height (Lx := Lx) (Ly := Ly) hθ0 hθ1 hδ hℓ hA hX hX_pos
  refine ⟨C, hC, fun x hx h ε Δs hh hhδ hε hΔs hΔA ↦ (hbd x hx hh hhδ hε hΔs hΔA).trans ?_⟩
  have h2 : (ε / h) ^ 2 ≤ ε ^ 2 * (1 + 1 / h + 1 / h ^ 2) := by
    rw [show (ε / h) ^ 2 = ε ^ 2 * (1 / h ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
    have hnonneg : 0 ≤ 1 + 1 / h := by positivity
    linarith
  calc C * (ε / h) ^ 2 ≤ C * (ε ^ 2 * (1 + 1 / h + 1 / h ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hC.le
    _ = C * ε ^ 2 * (1 + 1 / h + 1 / h ^ 2) := by ring

end FlatSurfaceConvergence

/-! ### 4. Perturbed Surfaces `z₁`, `z₂`, `z₃` and `erratum_z2_not_strictly_decreasing` -/

section PerturbedSurfaces

/-- Transverse surface perturbation $z_1(x, y) = \frac{u_0}{2} \cos\left(\frac{2\pi}{L_y}
(y - L_y/2)\right)$ from Section 4.2. -/
def surfaceZ1 (Ly u₀ : ℝ) (p : CoordinateSpace 2) : ℝ :=
  (u₀ / 2) * Real.cos (2 * π / Ly * (secondCoord p - Ly / 2))

/-- Longitudinal surface perturbation `(eq_function_z2)`:
$z_2(x, y) = 20 u_0 \cos\left(\frac{8\pi}{L_x} x\right)$ from Section 4.2. -/
def surfaceZ2 (Lx u₀ : ℝ) (p : CoordinateSpace 2) : ℝ :=
  20 * u₀ * Real.cos (8 * π / Lx * firstCoord p)

/-- Higher-frequency transverse perturbation
$z_3(x, y) = 2 u_0 \cos\left(\frac{4\pi}{L_y} (y - L_y/2)\right)$ from Section 4.2. -/
def surfaceZ3 (Ly u₀ : ℝ) (p : CoordinateSpace 2) : ℝ :=
  2 * u₀ * Real.cos (4 * π / Ly * (secondCoord p - Ly / 2))

lemma surfaceZ1_def (Ly u₀ : ℝ) :
    surfaceZ1 Ly u₀ = fun p ↦ (u₀ / 2) * Real.cos (2 * π / Ly * (secondCoord p - Ly / 2)) := by
  unfold surfaceZ1; rfl
lemma surfaceZ2_def (Lx u₀ : ℝ) :
    surfaceZ2 Lx u₀ = fun p ↦ 20 * u₀ * Real.cos (8 * π / Lx * firstCoord p) := by
  unfold surfaceZ2; rfl
lemma surfaceZ3_def (Ly u₀ : ℝ) :
    surfaceZ3 Ly u₀ = fun p ↦ 2 * u₀ * Real.cos (4 * π / Ly * (secondCoord p - Ly / 2)) := by
  unfold surfaceZ3; rfl
@[simp] lemma surfaceZ1_apply (Ly u₀ : ℝ) (p : CoordinateSpace 2) :
    surfaceZ1 Ly u₀ p = (u₀ / 2) * Real.cos (2 * π / Ly * (secondCoord p - Ly / 2)) := by
  unfold surfaceZ1; rfl
@[simp] lemma surfaceZ2_apply (Lx u₀ : ℝ) (p : CoordinateSpace 2) :
    surfaceZ2 Lx u₀ p = 20 * u₀ * Real.cos (8 * π / Lx * firstCoord p) := by
  unfold surfaceZ2; rfl
@[simp] lemma surfaceZ3_apply (Ly u₀ : ℝ) (p : CoordinateSpace 2) :
    surfaceZ3 Ly u₀ p = 2 * u₀ * Real.cos (4 * π / Ly * (secondCoord p - Ly / 2)) := by
  unfold surfaceZ3; rfl
lemma contDiff_surfaceZ1 (Ly u₀ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (surfaceZ1 Ly u₀) := by
  rw [surfaceZ1_def]; exact contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_secondCoord.sub contDiff_const)))
lemma contDiff_surfaceZ2 (Lx u₀ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (surfaceZ2 Lx u₀) := by
  rw [surfaceZ2_def]; exact contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_firstCoord (by norm_num : 2 ≤ 2))))
lemma contDiff_surfaceZ3 (Ly u₀ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (surfaceZ3 Ly u₀) := by
  rw [surfaceZ3_def]; exact contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_secondCoord.sub contDiff_const)))

/-- **Erratum counterexample for the `z₂` monotonicity claim after `(eq_function_z2)`**:
`x ↦ z₂(x, 0)` is NOT strictly decreasing on `[0, L_x]` (`x₁ = 1/8 < 1/4 = x₂` gives
`z₂(1/8, 0) = -20 u₀ < 20 u₀ = z₂(1/4, 0)`). -/
theorem erratum_z2_not_strictly_decreasing :
    ¬ StrictAntiOn (fun x ↦ surfaceZ2 paramLx paramU0 (coord2 x 0)) (Icc 0 paramLx) := by
  intro hanti
  have hlt := hanti (by rw [paramLx]; norm_num : (1 / 8 : ℝ) ∈ Icc 0 paramLx)
    (by rw [paramLx]; norm_num : (1 / 4 : ℝ) ∈ Icc 0 paramLx) (by norm_num : (1 / 8 : ℝ) < 1 / 4)
  have hv1 : surfaceZ2 paramLx paramU0 (coord2 (1 / 8) 0) = -20 * paramU0 := by
    rw [surfaceZ2_apply, firstCoord_coord2, paramLx,
      show 8 * π / 1 * (1 / 8 : ℝ) = π by ring, Real.cos_pi]; ring
  have hv2 : surfaceZ2 paramLx paramU0 (coord2 (1 / 4) 0) = 20 * paramU0 := by
    rw [surfaceZ2_apply, firstCoord_coord2, paramLx,
      show 8 * π / 1 * (1 / 4 : ℝ) = 2 * π by ring, Real.cos_two_pi]; ring
  dsimp only at hlt; rw [hv1, hv2, paramU0] at hlt; linarith

private lemma hasDerivAt_surfaceZ2_slice (x y : ℝ) :
    HasDerivAt (fun t ↦ surfaceZ2 paramLx paramU0 (coord2 t y))
      (-(4 * π / 25) * Real.sin (8 * π * x)) x := by
  have hfn : (fun t ↦ surfaceZ2 paramLx paramU0 (coord2 t y)) =
      fun t ↦ (20 * paramU0) * Real.cos ((8 * π) * t) := by
    ext t; rw [surfaceZ2_apply, firstCoord_coord2, paramLx, div_one]
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ (8 * π) * t) (8 * π) x := by
    simpa using (hasDerivAt_id' x).const_mul (8 * π)
  refine (((Real.hasDerivAt_cos ((8 * π) * x)).comp x hlin).const_mul
    (20 * paramU0)).congr_deriv (by rw [paramU0]; ring)

private lemma deriv_z2_lt_tan_paramTheta (x : ℝ) :
    -(4 * π / 25) * Real.sin (8 * π * x) < Real.tan paramTheta := by
  have hpi6 : π / 6 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hth : paramTheta ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos, paramTheta_pos], paramTheta_lt_pi_div_two⟩
  have htan_gt := Real.strictMonoOn_tan hpi6 hth pi_div_six_lt_paramTheta
  have hsqrt3 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have htan_pi6 : (5 / 9 : ℝ) < Real.tan (π / 6) := by
    rw [Real.tan_pi_div_six]
    have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
    nlinarith [one_div_mul_cancel hsqrt_pos.ne', hsqrt3]
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hsin_ge : -1 ≤ Real.sin (8 * π * x) := Real.neg_one_le_sin _
  have hbd1 : -(4 * π / 25) * Real.sin (8 * π * x) ≤ 4 * π / 25 := by nlinarith [Real.pi_pos]
  linarith

/-- Sharp repair for the `z₂` monotonicity claim (`profil_surface.png`): the full bottom surface
profile `x ↦ tan θ (L_x - x) + z₂(x, 0)` is strictly decreasing on all of `ℝ`. -/
theorem strictAntiOn_bottomSurface_z2 :
    StrictAnti (fun x ↦ bottomSurfaceHeight paramTheta paramLx
      (surfaceZ2 paramLx paramU0) (coord2 x 0)) := by
  let f : ℝ → ℝ := fun x ↦
    bottomSurfaceHeight paramTheta paramLx (surfaceZ2 paramLx paramU0) (coord2 x 0)
  have hf_deriv : ∀ x : ℝ,
      HasDerivAt f (-Real.tan paramTheta - (4 * π / 25) * Real.sin (8 * π * x)) x := fun x ↦ by
    have hf_eq : f = fun t ↦ Real.tan paramTheta * (paramLx - t) +
        surfaceZ2 paramLx paramU0 (coord2 t 0) := by
      ext t; dsimp only [f]; rw [bottomSurfaceHeight_apply, firstCoord_coord2]
    rw [hf_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.tan paramTheta * (paramLx - t))
        (-Real.tan paramTheta) x :=
      (((hasDerivAt_id' x).const_sub paramLx).const_mul (Real.tan paramTheta)).congr_deriv (by ring)
    exact (hlin.add (hasDerivAt_surfaceZ2_slice x 0)).congr_deriv (by ring)
  refine strictAnti_of_deriv_neg fun x ↦ ?_
  rw [(hf_deriv x).deriv]; linarith [deriv_z2_lt_tan_paramTheta x]

/-- Sharp repair for the `z₂` non-vanishing velocity claim:
`0 < tan θ - ∂_x z₂(x, 0)` for all `x ∈ ℝ`, and in particular `0 < a_x(x, y)` everywhere. -/
theorem pos_a_x_z2 :
    (∀ x : ℝ, 0 < Real.tan paramTheta -
        deriv (fun t ↦ surfaceZ2 paramLx paramU0 (coord2 t 0)) x) ∧
      (∀ p : CoordinateSpace 2,
        0 < firstCoord (linearBottomVel paramTheta paramLx paramLy
          (surfaceZ2 paramLx paramU0) p)) := by
  refine ⟨fun x ↦ ?_, fun p ↦ ?_⟩
  · rw [(hasDerivAt_surfaceZ2_slice x 0).deriv]; linarith [deriv_z2_lt_tan_paramTheta x]
  · by_cases hp : p ∈ omegaRect paramLx paramLy
    · rw [linearBottomVel_eq_inside hp, firstCoord_coord2]
      have hdiff : DifferentiableAt ℝ (surfaceZ2 paramLx paramU0) p :=
        (contDiff_surfaceZ2 paramLx paramU0).differentiable one_ne_zero p
      have hline : (fun t : ℝ ↦ p + t • coord2 1 0) =
          fun t ↦ coord2 (firstCoord p + t) (secondCoord p) := funext fun t ↦ by
        conv_lhs => rw [← coord2_firstCoord_secondCoord p]
        rw [coord2_smul, coord2_add, mul_one, mul_zero, add_zero]
      have hlin : HasDerivAt (fun t : ℝ ↦ p + t • coord2 1 0) (coord2 1 0) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (coord2 1 0)).const_add p
      have hfd0 : HasFDerivAt (surfaceZ2 paramLx paramU0)
          (fderiv ℝ (surfaceZ2 paramLx paramU0) p) (p + (0 : ℝ) • coord2 1 0) := by
        simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
      have hfd := hfd0.comp_hasDerivAt 0 hlin
      have hcomp : (surfaceZ2 paramLx paramU0 ∘ fun t : ℝ ↦ p + t • coord2 1 0) =
          fun t ↦ surfaceZ2 paramLx paramU0 (coord2 (firstCoord p + t) (secondCoord p)) :=
        funext fun t ↦ congrArg (surfaceZ2 paramLx paramU0) (congrFun hline t)
      rw [hcomp] at hfd
      have hs := (hasDerivAt_surfaceZ2_slice (firstCoord p) (secondCoord p)).comp_of_eq 0
        ((hasDerivAt_id' (0 : ℝ)).const_add (firstCoord p)) (add_zero (firstCoord p)).symm
      rw [mul_one] at hs
      rw [hfd.unique hs]; linarith [deriv_z2_lt_tan_paramTheta (firstCoord p)]
    · rw [linearBottomVel_eq_outside hp, firstCoord_coord2]; exact tan_paramTheta_pos

end PerturbedSurfaces

end Papers.arxiv_2511_08774

end
