module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiSchlafli
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Oscillatory-Region Phase Function, Global Square Root, and Steepest-Descent Curve

Formalizes the complex phase function, amplitude factor, global holomorphic square-root coordinate
on the open upper half-plane, and steepest-descent parameterization for the oscillatory regime
`x = cos γ` (`0 < γ ≤ π / 2`) of Jacobi polynomials under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.04520».oscUpperHalf`: open upper half-plane `{z : ℂ | 0 < z.im}`, openness,
  convexity, and inclusion in `Polynomial.jacobiMidSlitDomain`.
* `Papers.«arxiv-2508.04520».oscSaddlePlus`, `Papers.«arxiv-2508.04520».oscPhase`,
  `Papers.«arxiv-2508.04520».oscAmplitude`: saddle point `e ^ (i γ)`, phase function, amplitude
  factor, holomorphy on `oscUpperHalf`, Schläfli integrand identity, saddle-point evaluations,
  critical-point property, second derivative, and zero-uniqueness.
* `Papers.«arxiv-2508.04520».oscW`: global holomorphic square root of
  `z ↦ oscPhase γ z - oscPhase γ (oscSaddlePlus γ)` on `oscUpperHalf`.
* `Papers.«arxiv-2508.04520».oscSteepestZ`, `Papers.«arxiv-2508.04520».oscBranchPlus`,
  `Papers.«arxiv-2508.04520».oscBranchMinus`: smooth steepest-descent curve `z(u)` in
  `oscUpperHalf` inverting `oscW γ` on `ℝ`, branch formulas in `r ∈ [0, 1]`, and uniform bounds
  `‖z‖ ≤ 1 + √2` and `sin² γ / 3 ≤ ‖z - cos γ‖`.

## Source correspondence

* `arXiv:2508.04520` (`Jacobi-polynomials-leading-term.tex`):
  `\label{Eq:fz2}`, `\label{Eq:gz2}`, `\label{Eq:fzpm}`, `\label{Eq:wz2}`, `\label{Eq:z}`,
  `\label{Eq:s-x}`, `\label{Eq:zs}`, `\label{Lem:zz-x}`, `\label{Eq:|z|le1}`, `\label{Eq:|z-x|}`,
  and `\label{APP:L5}`.
-/

public section

namespace Papers.arxiv_2508_04520

open Complex Filter Set Topology

/-! ### Section 1: Open Upper Half-Plane and Slit-Plane Memberships -/

/-- The open upper half-plane `{z : ℂ | 0 < z.im}` used in the oscillatory contour analysis. -/
def oscUpperHalf : Set ℂ := {z : ℂ | 0 < z.im}

theorem oscUpperHalf_def : oscUpperHalf = {z : ℂ | 0 < z.im} := by rfl

@[simp]
theorem mem_oscUpperHalf_iff {z : ℂ} : z ∈ oscUpperHalf ↔ 0 < z.im := Iff.rfl

/-- The upper half-plane `oscUpperHalf` is open in `ℂ`. -/
theorem isOpen_oscUpperHalf : IsOpen oscUpperHalf := isOpen_Ioi.preimage Complex.continuous_im

/-- The upper half-plane `oscUpperHalf` is convex over `ℝ`. -/
theorem convex_oscUpperHalf : Convex ℝ oscUpperHalf := by
  intro z hz w hw a b ha hb hab
  rw [mem_oscUpperHalf_iff] at hz hw ⊢
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · obtain rfl : b = 1 := by linarith
    simpa using hw
  · nlinarith [mul_pos hapos hz, mul_nonneg hb hw.le]

/-- Every point of `oscUpperHalf` lies in `Polynomial.jacobiMidSlitDomain`. -/
theorem oscUpperHalf_subset_jacobiMidSlitDomain :
    oscUpperHalf ⊆ Polynomial.jacobiMidSlitDomain := fun _ hz ↦
  Polynomial.mem_jacobiMidSlitDomain_iff.mpr (Or.inl hz.ne')

/-- For every `z ∈ oscUpperHalf` and `x : ℝ`, `z - x` lies in `Complex.slitPlane`. -/
theorem sub_ofReal_mem_slitPlane_of_mem_oscUpperHalf {z : ℂ} (hz : z ∈ oscUpperHalf) (x : ℝ) :
    z - (x : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))

/-- For every `z ∈ oscUpperHalf`, `1 - z` lies in `Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_mem_oscUpperHalf {z : ℂ} (hz : z ∈ oscUpperHalf) :
    1 - z ∈ Complex.slitPlane :=
  Polynomial.one_sub_mem_slitPlane_of_mem_jacobiMidSlitDomain
    (oscUpperHalf_subset_jacobiMidSlitDomain hz)

/-- For every `z ∈ oscUpperHalf`, `z + 1` lies in `Complex.slitPlane`. -/
theorem add_one_mem_slitPlane_of_mem_oscUpperHalf {z : ℂ} (hz : z ∈ oscUpperHalf) :
    z + 1 ∈ Complex.slitPlane := by
  simpa [add_comm] using Polynomial.one_add_mem_slitPlane_of_mem_jacobiMidSlitDomain
    (oscUpperHalf_subset_jacobiMidSlitDomain hz)

private theorem sub_ofReal_ne_zero {z : ℂ} (hz : z ∈ oscUpperHalf) (x : ℝ) : z - (x : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (sub_ofReal_mem_slitPlane_of_mem_oscUpperHalf hz x)

private theorem one_sub_ne_zero {z : ℂ} (hz : z ∈ oscUpperHalf) : 1 - z ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_oscUpperHalf hz)

private theorem add_one_ne_zero {z : ℂ} (hz : z ∈ oscUpperHalf) : z + 1 ≠ 0 :=
  Complex.slitPlane_ne_zero (add_one_mem_slitPlane_of_mem_oscUpperHalf hz)

private theorem one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ oscUpperHalf) : 1 - z ^ 2 ≠ 0 := by
  rw [show 1 - z ^ 2 = (1 - z) * (z + 1) by ring]
  exact mul_ne_zero (one_sub_ne_zero hz) (add_one_ne_zero hz)

private theorem exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-! ### Section 2: Saddle Point, Phase Function, and Amplitude Factor -/

/-- The upper-half-plane saddle point `z_+ = exp (i γ)` of the oscillatory phase function. -/
noncomputable def oscSaddlePlus (γ : ℝ) : ℂ := Complex.exp (Complex.I * γ)

theorem oscSaddlePlus_def (γ : ℝ) : oscSaddlePlus γ = Complex.exp (Complex.I * γ) := by rfl

@[simp]
theorem norm_oscSaddlePlus (γ : ℝ) : ‖oscSaddlePlus γ‖ = 1 := by
  rw [oscSaddlePlus, mul_comm]; exact Complex.norm_exp_ofReal_mul_I γ

theorem oscSaddlePlus_re (γ : ℝ) : (oscSaddlePlus γ).re = Real.cos γ := by
  rw [oscSaddlePlus, exp_I_mul_ofReal]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

theorem oscSaddlePlus_im (γ : ℝ) : (oscSaddlePlus γ).im = Real.sin γ := by
  rw [oscSaddlePlus, exp_I_mul_ofReal]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]

/-- For `0 < γ < π`, the saddle point `oscSaddlePlus γ` lies in `oscUpperHalf`. -/
theorem oscSaddlePlus_mem_oscUpperHalf {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    oscSaddlePlus γ ∈ oscUpperHalf := by
  rw [mem_oscUpperHalf_iff, oscSaddlePlus_im]; exact Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ

private theorem two_mul_oscSaddlePlus_mul_cos (γ : ℝ) :
    2 * oscSaddlePlus γ * (Real.cos γ : ℂ) = oscSaddlePlus γ ^ 2 + 1 := by
  rw [oscSaddlePlus, exp_I_mul_ofReal]
  have hsc : (Real.sin γ : ℂ) ^ 2 + (Real.cos γ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq γ
  linear_combination hsc - (Real.sin γ : ℂ) ^ 2 * Complex.I_sq

/-- The oscillatory-region phase function
`f(z) = log (z - cos γ) - log (1 - z) - log (z + 1)`. -/
noncomputable def oscPhase (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.log (z - Real.cos γ) - Complex.log (1 - z) - Complex.log (z + 1)

theorem oscPhase_def (γ : ℝ) (z : ℂ) :
    oscPhase γ z = Complex.log (z - Real.cos γ) - Complex.log (1 - z) - Complex.log (z + 1) := by
  rfl

/-- The oscillatory-region amplitude function
`g(z) = (1 - z) ^ α * (z + 1) ^ β / (z - cos γ)`. -/
noncomputable def oscAmplitude (α β γ : ℝ) (z : ℂ) : ℂ :=
  (1 - z) ^ (α : ℂ) * (z + 1) ^ (β : ℂ) / (z - Real.cos γ)

theorem oscAmplitude_def (α β γ : ℝ) (z : ℂ) :
    oscAmplitude α β γ z = (1 - z) ^ (α : ℂ) * (z + 1) ^ (β : ℂ) / (z - Real.cos γ) := by rfl

private theorem hasDerivAt_oscPhase (γ : ℝ) {z : ℂ} (hz : z ∈ oscUpperHalf) :
    HasDerivAt (oscPhase γ) ((z - Real.cos γ)⁻¹ + (1 - z)⁻¹ - (z + 1)⁻¹) z := by
  have h1 := ((hasDerivAt_id z).sub_const (Real.cos γ : ℂ)).clog
    (sub_ofReal_mem_slitPlane_of_mem_oscUpperHalf hz (Real.cos γ))
  have h2 := ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).clog
    (one_sub_mem_slitPlane_of_mem_oscUpperHalf hz)
  have h3 := ((hasDerivAt_id z).add_const (1 : ℂ)).clog
    (add_one_mem_slitPlane_of_mem_oscUpperHalf hz)
  exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by dsimp; ring)

private theorem differentiableAt_oscPhase (γ : ℝ) {z : ℂ} (hz : z ∈ oscUpperHalf) :
    DifferentiableAt ℂ (oscPhase γ) z := (hasDerivAt_oscPhase γ hz).differentiableAt

/-- The phase function `oscPhase γ` is holomorphic on `oscUpperHalf`. -/
theorem differentiableOn_oscPhase (γ : ℝ) : DifferentiableOn ℂ (oscPhase γ) oscUpperHalf :=
  fun _ hz ↦ (differentiableAt_oscPhase γ hz).differentiableWithinAt

/-- The amplitude function `oscAmplitude α β γ` is holomorphic on `oscUpperHalf`. -/
theorem differentiableOn_oscAmplitude (α β γ : ℝ) :
    DifferentiableOn ℂ (oscAmplitude α β γ) oscUpperHalf := fun _ hz ↦
  ((((differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_id).cpow_const
    (one_sub_mem_slitPlane_of_mem_oscUpperHalf hz)).fun_mul
    ((differentiableAt_id.fun_add (differentiableAt_const (1 : ℂ))).cpow_const
      (add_one_mem_slitPlane_of_mem_oscUpperHalf hz)) |>.div
    (differentiableAt_id.fun_sub (differentiableAt_const _))
    (sub_ofReal_ne_zero hz (Real.cos γ))).differentiableWithinAt

/-- On `oscUpperHalf`, `exp (-n * oscPhase γ z) * oscAmplitude α β γ z` equals the Schläfli
contour integrand `((1 - z) ^ (n + α) * (1 + z) ^ (n + β)) / (z - cos γ) ^ (n + 1)`. -/
theorem cexp_neg_nat_mul_oscPhase_mul_oscAmplitude (α β γ : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ oscUpperHalf) :
    Complex.exp (-(n : ℂ) * oscPhase γ z) * oscAmplitude α β γ z =
      ((1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)) / (z - Real.cos γ) ^ (n + 1) := by
  have hzc := sub_ofReal_ne_zero hz (Real.cos γ)
  have h1z := one_sub_ne_zero hz
  have hz1 := add_one_ne_zero hz
  have hexp : Complex.exp (-(n : ℂ) * oscPhase γ z) =
      (1 - z) ^ (n : ℂ) * (z + 1) ^ (n : ℂ) / (z - Real.cos γ) ^ n := by
    rw [show -(n : ℂ) * oscPhase γ z = Complex.log (1 - z) * (n : ℂ) +
      Complex.log (z + 1) * (n : ℂ) - (n : ℂ) * Complex.log (z - Real.cos γ) by
        simp only [oscPhase]; ring,
      Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hzc,
      ← Complex.cpow_def_of_ne_zero h1z, ← Complex.cpow_def_of_ne_zero hz1]
  rw [hexp, oscAmplitude, Complex.cpow_add _ _ h1z, add_comm (1 : ℂ) z,
    Complex.cpow_add _ _ hz1, pow_succ]
  have hpow := pow_ne_zero n hzc
  field_simp [hzc, hpow]

private theorem log_polar_eq {r θ : ℝ} (hr : 0 < r) (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    Complex.log ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (Real.log r : ℂ) + Complex.I * (θ : ℂ) := by
  rw [show (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
    Complex.exp ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr],
    Complex.log_exp] <;> simpa using (by assumption)

/-- Evaluation of `oscPhase γ` at `oscSaddlePlus γ`:
`oscPhase γ (oscSaddlePlus γ) = -log 2 + i * (π - γ)` for `0 < γ < π`. -/
theorem oscPhase_saddlePlus {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    oscPhase γ (oscSaddlePlus γ) = -(Real.log 2 : ℂ) + Complex.I * (Real.pi - γ) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hsin2 : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos2 : 0 < Real.cos (γ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hzp := exp_I_mul_ofReal γ
  have hs2 : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
    simpa [mul_div_cancel₀ γ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (γ / 2)
  have hc2 : Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ γ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (γ / 2)
  have h1c : 1 - Real.cos γ = 2 * Real.sin (γ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (γ / 2)]
  have h1 : oscSaddlePlus γ - (Real.cos γ : ℂ) =
      (Real.sin γ : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    rw [oscSaddlePlus, hzp, exp_I_mul_ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  have h2 : 1 - oscSaddlePlus γ = ((2 * Real.sin (γ / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ / 2 - Real.pi / 2 : ℝ) : ℂ)) := by
    rw [oscSaddlePlus, hzp, exp_I_mul_ofReal,
      show Real.cos (γ / 2 - Real.pi / 2) = Real.sin (γ / 2) by
        rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub],
      show Real.sin (γ / 2 - Real.pi / 2) = -Real.cos (γ / 2) by
        rw [← neg_sub (Real.pi / 2), Real.sin_neg, Real.sin_pi_div_two_sub]]
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] <;> linarith
  have h3 : oscSaddlePlus γ + 1 =
      ((2 * Real.cos (γ / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) := by
    rw [oscSaddlePlus, hzp, exp_I_mul_ofReal]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im] <;> linarith
  rw [oscPhase, h1, log_polar_eq hsin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    h2, log_polar_eq (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    h3, log_polar_eq (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hp : 2 * Real.sin γ = (2 * Real.sin (γ / 2)) * (2 * Real.cos (γ / 2)) := by rw [hs2]; ring
  have hlogs : (Real.log (Real.sin γ) : ℂ) - (Real.log (2 * Real.sin (γ / 2)) : ℂ) -
      (Real.log (2 * Real.cos (γ / 2)) : ℂ) = -(Real.log 2 : ℂ) := by
    exact_mod_cast (show Real.log (Real.sin γ) - Real.log (2 * Real.sin (γ / 2)) -
      Real.log (2 * Real.cos (γ / 2)) = -Real.log 2 by
      linarith [Real.log_mul (show 2 * Real.sin (γ / 2) ≠ 0 by positivity)
        (show 2 * Real.cos (γ / 2) ≠ 0 by positivity), hp ▸ Real.log_mul two_ne_zero hsin.ne'])
  push_cast; linear_combination hlogs

/-- Formula for the first derivative of `oscPhase γ` on `oscUpperHalf`. -/
theorem deriv_oscPhase {γ : ℝ} {z : ℂ} (hz : z ∈ oscUpperHalf) :
    deriv (oscPhase γ) z = (z - Real.cos γ)⁻¹ + (1 - z)⁻¹ - (z + 1)⁻¹ :=
  (hasDerivAt_oscPhase γ hz).deriv

private theorem deriv_oscPhase_factored {γ : ℝ} {z : ℂ} (hz : z ∈ oscUpperHalf) :
    deriv (oscPhase γ) z =
      (z - oscSaddlePlus γ) * ((z - (oscSaddlePlus γ)⁻¹) / ((z - Real.cos γ) * (1 - z ^ 2))) := by
  rw [deriv_oscPhase hz]
  have hzc := sub_ofReal_ne_zero hz (Real.cos γ)
  have h1z := one_sub_ne_zero hz
  have hz1 := add_one_ne_zero hz
  have h1z2 := one_sub_sq_ne_zero hz
  have hne : oscSaddlePlus γ ≠ 0 := Complex.exp_ne_zero _
  have hcos := two_mul_oscSaddlePlus_mul_cos γ
  field_simp [hzc, h1z, hz1, h1z2, hne]
  linear_combination -(z - z ^ 3) * hcos

/-- The saddle point `oscSaddlePlus γ` is a critical point of `oscPhase γ` for `0 < γ < π`. -/
theorem deriv_oscPhase_saddlePlus {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    deriv (oscPhase γ) (oscSaddlePlus γ) = 0 := by
  rw [deriv_oscPhase_factored (oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ), sub_self, zero_mul]

/-- Evaluation of the second derivative of `oscPhase γ` at `oscSaddlePlus γ`:
`iteratedDeriv 2 (oscPhase γ) (oscSaddlePlus γ) = exp (i * (π / 2 - γ)) / sin γ`. -/
theorem iteratedDeriv_two_oscPhase_saddlePlus {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    iteratedDeriv 2 (oscPhase γ) (oscSaddlePlus γ) =
      Complex.exp (Complex.I * (Real.pi / 2 - γ)) / (Real.sin γ : ℂ) := by
  set z₀ := oscSaddlePlus γ
  have hz₀ := oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ
  let g : ℂ → ℂ := fun w ↦ (w - z₀⁻¹) / ((w - Real.cos γ) * (1 - w ^ 2))
  have hg : DifferentiableAt ℂ g z₀ :=
    (differentiableAt_id.fun_sub (differentiableAt_const _)).div
      ((differentiableAt_id.fun_sub (differentiableAt_const _)).fun_mul
        ((differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_id.pow 2)))
      (mul_ne_zero (sub_ofReal_ne_zero hz₀ (Real.cos γ)) (one_sub_sq_ne_zero hz₀))
  have hev : deriv (oscPhase γ) =ᶠ[𝓝 z₀] fun w ↦ (w - z₀) * g w := by
    filter_upwards [isOpen_oscUpperHalf.mem_nhds hz₀] with w hw using deriv_oscPhase_factored hw
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    show deriv (fun w ↦ (w - z₀) * g w) z₀ = g z₀ by
      simpa using (((hasDerivAt_id z₀).sub_const z₀).fun_mul hg.hasDerivAt).deriv]
  dsimp only [g]
  have hsin_ne : (Real.sin γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ).ne'
  have hz₀_ne : z₀ ≠ 0 := Complex.exp_ne_zero _
  have hz₀_t : z₀ = (Real.cos γ : ℂ) + (Real.sin γ : ℂ) * Complex.I := exp_I_mul_ofReal γ
  have hinv_t : z₀⁻¹ = (Real.cos γ : ℂ) - (Real.sin γ : ℂ) * Complex.I := by
    apply inv_eq_of_mul_eq_one_right; rw [hz₀_t]
    have hsc : (Real.sin γ : ℂ) ^ 2 + (Real.cos γ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq γ
    linear_combination hsc - (Real.sin γ : ℂ) ^ 2 * Complex.I_sq
  have hexp_pi2 : Complex.exp (Complex.I * (Real.pi / 2 - γ)) = Complex.I * z₀⁻¹ := by
    rw [show Complex.I * ((Real.pi : ℂ) / 2 - γ) =
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) - Complex.I * γ by push_cast; ring,
      Complex.exp_sub, exp_I_mul_ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ← oscSaddlePlus, div_eq_mul_inv]; push_cast; ring
  have h1mz2 : 1 - z₀ ^ 2 = -2 * Complex.I * (Real.sin γ : ℂ) * z₀ := by
    calc 1 - z₀ ^ 2 = z₀ * (z₀⁻¹ - z₀) := by field_simp [hz₀_ne]
      _ = -2 * Complex.I * (Real.sin γ : ℂ) * z₀ := by rw [hinv_t, hz₀_t]; ring
  rw [show z₀ - z₀⁻¹ = 2 * (Real.sin γ : ℂ) * Complex.I by rw [hinv_t, hz₀_t]; ring,
    show z₀ - (Real.cos γ : ℂ) = (Real.sin γ : ℂ) * Complex.I by rw [hz₀_t]; ring,
    h1mz2, hexp_pi2]
  field_simp [hsin_ne, hz₀_ne, Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]

/-- Rational formula for `exp (oscPhase γ z - oscPhase γ (oscSaddlePlus γ))` on `oscUpperHalf`. -/
theorem cexp_oscPhase_sub_saddlePlus {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) {z : ℂ}
    (hz : z ∈ oscUpperHalf) :
    Complex.exp (oscPhase γ z - oscPhase γ (oscSaddlePlus γ)) =
      -2 * oscSaddlePlus γ * (z - Real.cos γ) / (1 - z ^ 2) := by
  have hexp_z : Complex.exp (oscPhase γ z) = (z - Real.cos γ) / (1 - z ^ 2) := by
    rw [oscPhase, Complex.exp_sub, Complex.exp_sub,
      Complex.exp_log (sub_ofReal_ne_zero hz (Real.cos γ)), Complex.exp_log (one_sub_ne_zero hz),
      Complex.exp_log (add_one_ne_zero hz), div_div, show (1 - z) * (z + 1) = 1 - z ^ 2 by ring]
  have hne : oscSaddlePlus γ ≠ 0 := Complex.exp_ne_zero _
  have hexp_s : Complex.exp (oscPhase γ (oscSaddlePlus γ)) = -1 / (2 * oscSaddlePlus γ) := by
    rw [oscPhase_saddlePlus hγ0 hγπ, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp,
      Real.exp_log two_pos,
      show Complex.I * ((Real.pi : ℂ) - γ) = (Real.pi : ℂ) * Complex.I - Complex.I * γ by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, ← oscSaddlePlus]
    field_simp [hne]; norm_num
  have h1z2 := one_sub_sq_ne_zero hz
  rw [Complex.exp_sub, hexp_z, hexp_s]; field_simp [hne, h1z2]

/-- On `oscUpperHalf`, `oscPhase γ z = oscPhase γ (oscSaddlePlus γ)` holds if and only if
`z = oscSaddlePlus γ`. -/
theorem oscPhase_eq_saddlePlus_iff {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) {z : ℂ}
    (hz : z ∈ oscUpperHalf) :
    oscPhase γ z = oscPhase γ (oscSaddlePlus γ) ↔ z = oscSaddlePlus γ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hexp1 : Complex.exp (oscPhase γ z - oscPhase γ (oscSaddlePlus γ)) = 1 := by
    rw [heq, sub_self, Complex.exp_zero]
  rw [cexp_oscPhase_sub_saddlePlus hγ0 hγπ hz] at hexp1
  have hsq : (z - oscSaddlePlus γ) ^ 2 = 0 := by
    linear_combination (div_eq_one_iff_eq (one_sub_sq_ne_zero hz)).mp hexp1 -
      two_mul_oscSaddlePlus_mul_cos γ
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)

/-! ### Section 3: Global Holomorphic Square Root `oscW` on `oscUpperHalf` -/

private noncomputable def oscPhaseQuot (γ : ℝ) : ℂ → ℂ :=
  dslope (dslope (fun w ↦ oscPhase γ w - oscPhase γ (oscSaddlePlus γ)) (oscSaddlePlus γ))
    (oscSaddlePlus γ)

private theorem sub_sq_mul_oscPhaseQuot (γ : ℝ) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (z : ℂ) :
    (z - oscSaddlePlus γ) ^ 2 * oscPhaseQuot γ z =
      oscPhase γ z - oscPhase γ (oscSaddlePlus γ) := by
  set F : ℂ → ℂ := fun w ↦ oscPhase γ w - oscPhase γ (oscSaddlePlus γ)
  have hd0 : dslope F (oscSaddlePlus γ) (oscSaddlePlus γ) = 0 := by
    rw [dslope_same, show deriv F (oscSaddlePlus γ) = deriv (oscPhase γ) (oscSaddlePlus γ) by
      simp [F, deriv_sub_const]]
    exact deriv_oscPhase_saddlePlus hγ0 hγπ
  have h2 := sub_smul_dslope (dslope F (oscSaddlePlus γ)) (oscSaddlePlus γ) z
  rw [hd0, sub_zero, smul_eq_mul] at h2
  calc (z - oscSaddlePlus γ) ^ 2 * oscPhaseQuot γ z
      = (z - oscSaddlePlus γ) * ((z - oscSaddlePlus γ) * oscPhaseQuot γ z) := by ring
    _ = (z - oscSaddlePlus γ) * dslope F (oscSaddlePlus γ) z := by rw [oscPhaseQuot, h2]
    _ = oscPhase γ z - oscPhase γ (oscSaddlePlus γ) := by
        simpa [F] using sub_smul_dslope F (oscSaddlePlus γ) z

private theorem differentiableOn_oscPhaseQuot {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    DifferentiableOn ℂ (oscPhaseQuot γ) oscUpperHalf := by
  have hz₀ := isOpen_oscUpperHalf.mem_nhds (oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ)
  rw [oscPhaseQuot, Complex.differentiableOn_dslope hz₀, Complex.differentiableOn_dslope hz₀]
  exact (differentiableOn_oscPhase γ).sub (differentiableOn_const _)

private theorem oscPhaseQuot_saddlePlus {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    oscPhaseQuot γ (oscSaddlePlus γ) =
      Complex.exp (Complex.I * (Real.pi / 2 - γ)) / (2 * (Real.sin γ : ℂ)) := by
  set z₀ := oscSaddlePlus γ
  have hz₀ := oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ
  have hQ := differentiableOn_oscPhaseQuot hγ0 hγπ
  let H : ℂ → ℂ := fun w ↦ 2 * oscPhaseQuot γ w + (w - z₀) * deriv (oscPhaseQuot γ) w
  have hH : DifferentiableAt ℂ H z₀ :=
    ((hQ.differentiableAt (isOpen_oscUpperHalf.mem_nhds hz₀)).const_mul 2).fun_add
      ((differentiableAt_id.fun_sub (differentiableAt_const z₀)).fun_mul
        ((hQ.analyticOnNhd isOpen_oscUpperHalf).deriv.differentiableOn.differentiableAt
          (isOpen_oscUpperHalf.mem_nhds hz₀)))
  have hderiv1 : deriv (oscPhase γ) =ᶠ[𝓝 z₀] fun w ↦ (w - z₀) * H w := by
    have heq_fn := funext fun u ↦ (sub_sq_mul_oscPhaseQuot γ hγ0 hγπ u).symm
    filter_upwards [isOpen_oscUpperHalf.mem_nhds hz₀] with w hw
    rw [show deriv (oscPhase γ) w = deriv (fun u ↦ oscPhase γ u - oscPhase γ z₀) w by
      simp [deriv_sub_const], heq_fn]
    have hdQ := (hQ.differentiableAt (isOpen_oscUpperHalf.mem_nhds hw)).hasDerivAt
    have hd_sq : HasDerivAt (fun u : ℂ ↦ (u - z₀) ^ 2) (2 * (w - z₀)) w := by
      simpa using ((hasDerivAt_id w).sub_const z₀).fun_pow 2
    exact (show 2 * (w - z₀) * oscPhaseQuot γ w + (w - z₀) ^ 2 * deriv (oscPhaseQuot γ) w =
      (w - z₀) * H w by dsimp [H]; ring) ▸ (hd_sq.fun_mul hdQ).deriv
  have hderiv2 : iteratedDeriv 2 (oscPhase γ) z₀ = 2 * oscPhaseQuot γ z₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1.deriv_eq]
    simpa [H] using (((hasDerivAt_id z₀).sub_const z₀).fun_mul hH.hasDerivAt).deriv
  rw [iteratedDeriv_two_oscPhase_saddlePlus hγ0 hγπ] at hderiv2
  linear_combination -hderiv2 / 2

private theorem oscPhaseQuot_ne_zero {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) {z : ℂ}
    (hz : z ∈ oscUpperHalf) : oscPhaseQuot γ z ≠ 0 := by
  by_cases hzs : z = oscSaddlePlus γ
  · subst hzs; rw [oscPhaseQuot_saddlePlus hγ0 hγπ]
    exact div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ).ne'))
  · intro hQ0
    have h0 := sub_sq_mul_oscPhaseQuot γ hγ0 hγπ z
    rw [hQ0, mul_zero] at h0
    exact hzs ((oscPhase_eq_saddlePlus_iff hγ0 hγπ hz).mp (sub_eq_zero.mp h0.symm))

private noncomputable def oscHolomorphicLog (γ : ℝ) (z : ℂ) : ℂ :=
  (-(Real.log (2 * Real.sin γ) : ℂ) + Complex.I * (Real.pi / 2 - γ)) +
    ∫ t in (0 : ℝ)..1,
      (z - oscSaddlePlus γ) *
        deriv (oscPhaseQuot γ) (oscSaddlePlus γ + (t : ℂ) * (z - oscSaddlePlus γ)) /
        oscPhaseQuot γ (oscSaddlePlus γ + (t : ℂ) * (z - oscSaddlePlus γ))

private theorem segment_mem_oscUpperHalf {z₀ z : ℂ} (hz₀ : z₀ ∈ oscUpperHalf)
    (hz : z ∈ oscUpperHalf) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    z₀ + (t : ℂ) * (z - z₀) ∈ oscUpperHalf := by
  have hconv := convex_oscUpperHalf hz₀ hz (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
  exact (show (1 - t) • z₀ + t • z = z₀ + (t : ℂ) * (z - z₀) by
    simp [Complex.real_smul]; ring) ▸ hconv

private theorem cexp_oscHolomorphicLog {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) {z : ℂ}
    (hz : z ∈ oscUpperHalf) :
    Complex.exp (oscHolomorphicLog γ z) = oscPhaseQuot γ z := by
  set z₀ := oscSaddlePlus γ
  set L₀ : ℂ := -(Real.log (2 * Real.sin γ) : ℂ) + Complex.I * (Real.pi / 2 - γ)
  have hz₀ := oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hL₀ : Complex.exp L₀ = oscPhaseQuot γ z₀ := by
    rw [oscPhaseQuot_saddlePlus hγ0 hγπ]; dsimp [L₀]
    rw [Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    push_cast; ring
  have hQ := differentiableOn_oscPhaseQuot hγ0 hγπ
  have hdQ := (hQ.analyticOnNhd isOpen_oscUpperHalf).deriv.continuousOn
  let seg : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * (z - z₀)
  have hseg_cont : Continuous seg :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let U : Set ℝ := {t : ℝ | seg t ∈ oscUpperHalf}
  have hU_open : IsOpen U := isOpen_oscUpperHalf.preimage hseg_cont
  have hU_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun _ ht ↦ segment_mem_oscUpperHalf hz₀ hz ht.1 ht.2
  let integrand : ℝ → ℂ := fun t ↦
    (z - z₀) * deriv (oscPhaseQuot γ) (seg t) / oscPhaseQuot γ (seg t)
  have hint : ContinuousOn integrand U :=
    ((continuousOn_const.mul (hdQ.comp hseg_cont.continuousOn fun _ ht ↦ ht)).div
      (hQ.continuousOn.comp hseg_cont.continuousOn fun _ ht ↦ ht)) fun _ ht ↦
        oscPhaseQuot_ne_zero hγ0 hγπ ht
  let γ_int : ℝ → ℂ := fun t ↦ L₀ + ∫ s in (0 : ℝ)..t, integrand s
  let psi : ℝ → ℂ := fun t ↦ Complex.exp (-γ_int t) * oscPhaseQuot γ (seg t)
  have hpsi_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt psi 0 t := fun t ht ↦ by
    have htU : t ∈ U := hU_sub ht
    have hsub : Set.uIcc 0 t ⊆ U :=
      (Set.uIcc_of_le ht.1).symm ▸ (Set.Icc_subset_Icc_right ht.2).trans hU_sub
    have hγd : HasDerivAt γ_int (integrand t) t := by
      simpa [γ_int] using (intervalIntegral.integral_hasDerivAt_right
        ((hint.mono hsub).intervalIntegrable) (hint.stronglyMeasurableAtFilter hU_open t htU)
        (hint.continuousAt (hU_open.mem_nhds htU))).const_add L₀
    have h1 := (hQ.differentiableAt (isOpen_oscUpperHalf.mem_nhds htU)).hasDerivAt
    have h2 : HasDerivAt seg (z - z₀) t := by
      simpa [seg] using ((Complex.ofRealCLM.hasDerivAt).mul_const (z - z₀)).const_add z₀
    have hQd := (h1.scomp t h2).congr_deriv (show (z - z₀) • deriv (oscPhaseQuot γ) (seg t) =
      deriv (oscPhaseQuot γ) (seg t) * (z - z₀) by simp [mul_comm])
    exact (show Complex.exp (-γ_int t) * -integrand t * oscPhaseQuot γ (seg t) +
      Complex.exp (-γ_int t) * (deriv (oscPhaseQuot γ) (seg t) * (z - z₀)) = 0 by
        simp only [integrand, mul_neg, neg_mul, neg_add_eq_zero]
        rw [mul_assoc (Complex.exp (-γ_int t)),
          div_mul_cancel₀ _ (oscPhaseQuot_ne_zero hγ0 hγπ htU)]; ring) ▸ (hγd.neg.cexp.fun_mul hQd)
  have hpsi_cont : ContinuousOn psi (Set.Icc 0 1) :=
    fun t ht ↦ (hpsi_deriv t ht).continuousAt.continuousWithinAt
  have hpsi_const : psi 1 - psi 0 = 0 := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hpsi_cont
      (fun t ht ↦ hpsi_deriv t ⟨ht.1.le, ht.2.le⟩) intervalIntegrable_const).symm
  have hpsi0 : psi 0 = 1 := by
    simpa [psi, γ_int, seg, Complex.exp_neg, hL₀] using
      inv_mul_cancel₀ (oscPhaseQuot_ne_zero hγ0 hγπ hz₀)
  have hpsi1 : Complex.exp (-oscHolomorphicLog γ z) * oscPhaseQuot γ z = 1 := by
    have hseg1 : seg 1 = z := by simp [seg]
    simpa [psi, γ_int, oscHolomorphicLog, L₀, z₀, integrand, seg, hseg1] using
      (sub_eq_zero.mp hpsi_const).trans hpsi0
  rw [Complex.exp_neg] at hpsi1
  exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).mp hpsi1

private theorem continuousOn_oscHolomorphicLog {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    ContinuousOn (oscHolomorphicLog γ) oscUpperHalf := by
  set z₀ := oscSaddlePlus γ
  have hz₀ := oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ
  have hQ := differentiableOn_oscPhaseQuot hγ0 hγπ
  have hdQ := (hQ.analyticOnNhd isOpen_oscUpperHalf).deriv.continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
  let seg : oscUpperHalf × ℝ → ℂ := fun p ↦ z₀ + ((proj p.2 : ℝ) : ℂ) * ((p.1 : ℂ) - z₀)
  have hseg_mem : ∀ p : oscUpperHalf × ℝ, seg p ∈ oscUpperHalf := fun p ↦
    segment_mem_oscUpperHalf hz₀ p.1.2 (proj p.2).2.1 (proj p.2).2.2
  have hseg_cont : Continuous seg :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_snd))).mul
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
  let F : oscUpperHalf → ℝ → ℂ := fun z t ↦
    ((z : ℂ) - z₀) * deriv (oscPhaseQuot γ) (seg (z, t)) / oscPhaseQuot γ (seg (z, t))
  have hF_cont : Continuous F.uncurry :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).mul
      (hdQ.comp_continuous hseg_cont hseg_mem)).div
      (hQ.continuousOn.comp_continuous hseg_cont hseg_mem) fun p ↦
        oscPhaseQuot_ne_zero hγ0 hγπ (hseg_mem p)
  set L₀ : ℂ := -(Real.log (2 * Real.sin γ) : ℂ) + Complex.I * (Real.pi / 2 - γ)
  refine ((continuous_const (y := L₀)).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hF_cont 0 1)).congr fun z ↦ ?_
  dsimp only [Set.domRestrict_apply, oscHolomorphicLog]
  apply congr_arg (L₀ + ·)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp [F, seg, proj, Set.projIcc_of_mem zero_le_one ht, z₀]

private theorem differentiableOn_oscHolomorphicLog {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    DifferentiableOn ℂ (oscHolomorphicLog γ) oscUpperHalf := by
  have hQ := differentiableOn_oscPhaseQuot hγ0 hγπ
  have hL := continuousOn_oscHolomorphicLog hγ0 hγπ
  intro w₀ hw₀
  set L := oscHolomorphicLog γ
  have hstrip : ∀ᶠ z in 𝓝 w₀, |(L z - L w₀).im| < Real.pi :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.comp
      ((hL.continuousAt (isOpen_oscUpperHalf.mem_nhds hw₀)).sub continuousAt_const))
      (Iio_mem_nhds (by simpa [L] using Real.pi_pos))
  have hev_eq : L =ᶠ[𝓝 w₀] fun z ↦ L w₀ + Complex.log (oscPhaseQuot γ z / oscPhaseQuot γ w₀) := by
    filter_upwards [hstrip, isOpen_oscUpperHalf.mem_nhds hw₀] with z hz_im hzU
    have h_abs := abs_lt.mp hz_im
    have hexp_sub : Complex.exp (L z - L w₀) = oscPhaseQuot γ z / oscPhaseQuot γ w₀ := by
      rw [Complex.exp_sub, cexp_oscHolomorphicLog hγ0 hγπ hzU, cexp_oscHolomorphicLog hγ0 hγπ hw₀]
    rw [← hexp_sub, Complex.log_exp h_abs.1 h_abs.2.le]; ring
  have hdiv_slit : oscPhaseQuot γ w₀ / oscPhaseQuot γ w₀ ∈ Complex.slitPlane := by
    rw [div_self (oscPhaseQuot_ne_zero hγ0 hγπ hw₀)]; exact Complex.one_mem_slitPlane
  exact ((((hQ.differentiableAt (isOpen_oscUpperHalf.mem_nhds hw₀)).div_const
    (oscPhaseQuot γ w₀)).clog hdiv_slit).const_add (L w₀) |>.congr_of_eventuallyEq
      hev_eq).differentiableWithinAt

/-- Global holomorphic square root `w(z) = (oscPhase γ z - oscPhase γ (oscSaddlePlus γ)) ^ (1/2)`
on `oscUpperHalf`, normalized so that
`deriv (oscW γ) (oscSaddlePlus γ) = -exp (i * (π / 4 - γ / 2)) / √(2 * sin γ)`. -/
noncomputable def oscW (γ : ℝ) (z : ℂ) : ℂ :=
  -(z - oscSaddlePlus γ) * Complex.exp (oscHolomorphicLog γ z / 2)

/-- For `0 < γ < π`, `oscW γ` is holomorphic on `oscUpperHalf`. -/
theorem differentiableOn_oscW {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    DifferentiableOn ℂ (oscW γ) oscUpperHalf := fun _ hz ↦
  ((((differentiableAt_id.fun_sub (differentiableAt_const _)).fun_neg).fun_mul
    ((((differentiableOn_oscHolomorphicLog hγ0 hγπ).differentiableAt
      (isOpen_oscUpperHalf.mem_nhds hz)).div_const 2).cexp))).differentiableWithinAt

/-- On `oscUpperHalf`, `(oscW γ z) ^ 2 = oscPhase γ z - oscPhase γ (oscSaddlePlus γ)`. -/
theorem oscW_sq {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) {z : ℂ} (hz : z ∈ oscUpperHalf) :
    (oscW γ z) ^ 2 = oscPhase γ z - oscPhase γ (oscSaddlePlus γ) := by
  calc (oscW γ z) ^ 2
      = (z - oscSaddlePlus γ) ^ 2 * Complex.exp (((2 : ℕ) : ℂ) * (oscHolomorphicLog γ z / 2)) := by
        rw [oscW, mul_pow, neg_sq, ← Complex.exp_nat_mul]
    _ = (z - oscSaddlePlus γ) ^ 2 * oscPhaseQuot γ z := by
        rw [Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, cexp_oscHolomorphicLog hγ0 hγπ hz]
    _ = oscPhase γ z - oscPhase γ (oscSaddlePlus γ) := sub_sq_mul_oscPhaseQuot γ hγ0 hγπ z

@[simp]
theorem oscW_saddlePlus (γ : ℝ) : oscW γ (oscSaddlePlus γ) = 0 := by simp [oscW]

/-- `oscW γ z = 0` holds if and only if `z = oscSaddlePlus γ`. -/
theorem oscW_eq_zero_iff (γ : ℝ) (z : ℂ) : oscW γ z = 0 ↔ z = oscSaddlePlus γ := by
  rw [oscW, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), neg_eq_zero, sub_eq_zero]

/-- Derivative of `oscW γ` at `oscSaddlePlus γ`:
`deriv (oscW γ) (oscSaddlePlus γ) = -exp (i * (π / 4 - γ / 2)) / √(2 * sin γ)`. -/
theorem deriv_oscW_saddlePlus {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    deriv (oscW γ) (oscSaddlePlus γ) =
      -Complex.exp (Complex.I * (Real.pi / 4 - γ / 2)) / (Real.sqrt (2 * Real.sin γ) : ℂ) := by
  set z₀ := oscSaddlePlus γ
  have hz₀ := oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ
  have hL := (differentiableOn_oscHolomorphicLog hγ0 hγπ).differentiableAt
    (isOpen_oscUpperHalf.mem_nhds hz₀)
  have hd : HasDerivAt (oscW γ) (-Complex.exp (oscHolomorphicLog γ z₀ / 2)) z₀ := by
    have h1 : HasDerivAt (fun z ↦ -(z - z₀)) (-1) z₀ := ((hasDerivAt_id z₀).sub_const z₀).fun_neg
    exact (h1.fun_mul ((hL.div_const 2).cexp.hasDerivAt)).congr_deriv (by simp)
  rw [hd.deriv]
  have hpos : 0 < 2 * Real.sin γ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ)
  have hsplit : oscHolomorphicLog γ z₀ / 2 =
      ((-(Real.log (2 * Real.sin γ) / 2) : ℝ) : ℂ) + Complex.I * (Real.pi / 4 - γ / 2) := by
    simp only [oscHolomorphicLog, z₀, sub_self, zero_mul, zero_div, intervalIntegral.integral_zero,
      add_zero]; push_cast; ring
  have hsqrt_eq : Real.exp (-(Real.log (2 * Real.sin γ) / 2)) =
      (Real.sqrt (2 * Real.sin γ))⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; ring_nf
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, hsqrt_eq]; push_cast; ring

private theorem polar_cpow_half {r θ : ℝ} (hr : 0 < r) (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (1 / 2 : ℂ)) =
      (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  have hne := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
    (Complex.exp_ne_zero (Complex.I * (θ : ℂ)))
  rw [Complex.cpow_def_of_ne_zero hne, log_polar_eq hr hθ1 hθ2,
    show ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) * (1 / 2 : ℂ) =
      ((Real.log r / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp,
    show Real.exp (Real.log r / 2) = Real.sqrt r by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf]

private theorem one_sub_exp_two_I_polar {γ : ℝ} :
    1 - Complex.exp (2 * Complex.I * γ) =
      ((2 * Real.sin γ : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ - Real.pi / 2 : ℝ) : ℂ)) := by
  rw [show 2 * Complex.I * (γ : ℂ) = Complex.I * ((2 * γ : ℝ) : ℂ) by push_cast; ring,
    exp_I_mul_ofReal, exp_I_mul_ofReal,
    show Real.cos (γ - Real.pi / 2) = Real.sin γ by
      rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub],
    show Real.sin (γ - Real.pi / 2) = -Real.cos γ by
      rw [← neg_sub (Real.pi / 2), Real.sin_neg, Real.sin_pi_div_two_sub]]
  have hc2 : 1 - Real.cos (2 * γ) = 2 * Real.sin γ ^ 2 := by
    linarith [Real.cos_two_mul γ, Real.sin_sq_add_cos_sq γ]
  have hs2 := Real.sin_two_mul γ
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] <;> linarith

/-- Equivalent principal-branch form of `deriv (oscW γ) (oscSaddlePlus γ)` for `0 < γ ≤ π / 2`:
`deriv (oscW γ) (oscSaddlePlus γ) = -i / (exp (2 * i * γ) - 1) ^ (1 / 2)`. -/
theorem deriv_oscW_saddlePlus_eq_neg_I_div {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    deriv (oscW γ) (oscSaddlePlus γ) =
      -Complex.I / (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  rw [deriv_oscW_saddlePlus hγ0 hlt]
  have hpos : 0 < 2 * Real.sin γ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)
  have hpolar : Complex.exp (2 * Complex.I * γ) - 1 =
      ((2 * Real.sin γ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 + γ : ℝ) : ℂ)) := by
    rw [show Complex.exp (2 * Complex.I * γ) - 1 = -(1 - Complex.exp (2 * Complex.I * γ)) by ring,
      one_sub_exp_two_I_polar,
      show Complex.I * ((Real.pi / 2 + γ : ℝ) : ℂ) =
        Complex.I * ((γ - Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hpolar, polar_cpow_half hpos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hsqrt_ne : (Real.sqrt (2 * Real.sin γ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hexp_ne := Complex.exp_ne_zero (Complex.I * (((Real.pi / 2 + γ) / 2 : ℝ) : ℂ))
  have hprod_I : Complex.exp (Complex.I * (Real.pi / 4 - γ / 2)) *
      Complex.exp (Complex.I * (((Real.pi / 2 + γ) / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add, show Complex.I * ((Real.pi : ℂ) / 4 - γ / 2) +
      Complex.I * (((Real.pi / 2 + γ) / 2 : ℝ) : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by
        push_cast; ring, exp_I_mul_ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  apply (div_eq_div_iff hsqrt_ne (mul_ne_zero hsqrt_ne hexp_ne)).mpr
  linear_combination -(Real.sqrt (2 * Real.sin γ) : ℂ) * hprod_I

/-! ### Section 4: Steepest-Descent Curve `oscSteepestZ` and Uniform Norm Bounds -/

/-- Smooth real-line parameterization `z(u)` of the steepest-descent contour through
`oscSaddlePlus γ` in `oscUpperHalf`, satisfying `oscW γ (oscSteepestZ γ u) = u`. -/
noncomputable def oscSteepestZ (γ u : ℝ) : ℂ :=
  Real.exp (-u ^ 2) * Complex.exp (Complex.I * γ) -
    (u : ℂ) * ((if u = 0 then (1 : ℝ) else (1 - Real.exp (-u ^ 2)) / u ^ 2) *
      (1 - Real.exp (-u ^ 2) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ)

theorem oscSteepestZ_def (γ u : ℝ) :
    oscSteepestZ γ u =
      Real.exp (-u ^ 2) * Complex.exp (Complex.I * γ) -
        (u : ℂ) * ((if u = 0 then (1 : ℝ) else (1 - Real.exp (-u ^ 2)) / u ^ 2) *
          (1 - Real.exp (-u ^ 2) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ) := by rfl

@[simp]
theorem oscSteepestZ_zero (γ : ℝ) : oscSteepestZ γ 0 = oscSaddlePlus γ := by
  simp [oscSteepestZ, oscSaddlePlus]

/-- Upper-sign `r`-parameterized branch `r * exp (i γ) + ((1 - r) * (1 - r * exp (2 i γ))) ^ (1/2)`
of the steepest-descent locus for `r ∈ [0, 1]`. -/
noncomputable def oscBranchPlus (γ r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * γ) +
    (((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ)

theorem oscBranchPlus_def (γ r : ℝ) :
    oscBranchPlus γ r = (r : ℂ) * Complex.exp (Complex.I * γ) +
      (((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ) := by rfl

/-- Lower-sign `r`-parameterized branch `r * exp (i γ) - ((1 - r) * (1 - r * exp (2 i γ))) ^ (1/2)`
of the steepest-descent locus for `r ∈ [0, 1]`. -/
noncomputable def oscBranchMinus (γ r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * γ) -
    (((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ)

theorem oscBranchMinus_def (γ r : ℝ) :
    oscBranchMinus γ r = (r : ℂ) * Complex.exp (Complex.I * γ) -
      (((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ) := by rfl

private theorem cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw; simp [Complex.zero_cpow]
  · rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℂ) * (Complex.log w * (1 / 2 : ℂ)) = Complex.log w by ring, Complex.exp_log hw]

private theorem cpow_half_ofReal_mul {a : ℝ} (ha : 0 ≤ a) (Z : ℂ) :
    ((a : ℂ) * Z) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) * Z ^ (1 / 2 : ℂ) := by
  rw [TauCeti.ofReal_mul_cpow ha Z (1 / 2 : ℂ),
    show (a : ℂ) ^ (1 / 2 : ℂ) = (a : ℂ) ^ ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow ha, ← Real.sqrt_eq_rpow]

private noncomputable def expQuotReal (u : ℝ) : ℝ :=
  if u = 0 then 1 else (1 - Real.exp (-u ^ 2)) / u ^ 2

private theorem expQuotReal_pos (u : ℝ) : 0 < expQuotReal u := by
  dsimp [expQuotReal]; split_ifs with hu
  · exact one_pos
  · exact div_pos (by linarith [Real.exp_lt_one_iff.mpr (show -u ^ 2 < 0 by
      nlinarith [sq_pos_of_ne_zero hu])]) (sq_pos_of_ne_zero hu)

private theorem sq_mul_expQuotReal (u : ℝ) : u ^ 2 * expQuotReal u = 1 - Real.exp (-u ^ 2) := by
  dsimp [expQuotReal]; split_ifs with hu
  · subst hu; simp
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 hu)

/-- For `0 ≤ u`, `oscSteepestZ γ u` coincides with `oscBranchMinus γ (exp (-u ^ 2))`. -/
theorem oscSteepestZ_eq_oscBranchMinus {γ u : ℝ} (hu : 0 ≤ u) :
    oscSteepestZ γ u = oscBranchMinus γ (Real.exp (-u ^ 2)) := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp [oscSteepestZ, oscBranchMinus]
  have h1mr : 0 ≤ 1 - Real.exp (-u ^ 2) :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).le
  rw [oscSteepestZ, oscBranchMinus, ← expQuotReal,
    cpow_half_ofReal_mul (expQuotReal_pos u).le, cpow_half_ofReal_mul h1mr, ← mul_assoc]
  congr 2
  have hsqrt : Real.sqrt (expQuotReal u) = Real.sqrt (1 - Real.exp (-u ^ 2)) / u := by
    rw [expQuotReal, ite_eq_right_iff.mpr fun h ↦ False.elim (hupos.ne' h), Real.sqrt_div h1mr,
      Real.sqrt_sq hupos.le]
  rw [hsqrt]; push_cast
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hupos.ne')

/-- For `u ≤ 0`, `oscSteepestZ γ u` coincides with `oscBranchPlus γ (exp (-u ^ 2))`. -/
theorem oscSteepestZ_eq_oscBranchPlus {γ u : ℝ} (hu : u ≤ 0) :
    oscSteepestZ γ u = oscBranchPlus γ (Real.exp (-u ^ 2)) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp [oscSteepestZ, oscBranchPlus]
  · have h1mr : 0 ≤ 1 - Real.exp (-u ^ 2) :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).le
    rw [oscSteepestZ, oscBranchPlus, sub_eq_add_neg, ← expQuotReal,
      cpow_half_ofReal_mul (expQuotReal_pos u).le, cpow_half_ofReal_mul h1mr, ← neg_mul,
      ← mul_assoc]
    congr 2
    have hsqrt : Real.sqrt (expQuotReal u) = Real.sqrt (1 - Real.exp (-u ^ 2)) / (-u) := by
      rw [expQuotReal, ite_eq_right_iff.mpr fun h ↦ False.elim (hlt.ne h), Real.sqrt_div h1mr,
        show u ^ 2 = (-u) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    have hune := Complex.ofReal_ne_zero.mpr hlt.ne
    rw [hsqrt]; push_cast; field_simp [hune]

/-- For `0 < γ < π` and all `u : ℝ`, `oscSteepestZ γ u` lies in `oscUpperHalf`. -/
theorem oscSteepestZ_mem_oscUpperHalf_of_lt_pi {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (u : ℝ) : oscSteepestZ γ u ∈ oscUpperHalf := by
  by_cases hu0 : u = 0
  · subst hu0; simpa using oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ
  set r : ℝ := Real.exp (-u ^ 2)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hu0])
  have hsin := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  set W : ℂ := ((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))
  have he : Complex.exp (2 * Complex.I * γ) =
      (Real.cos (2 * γ) : ℂ) + (Real.sin (2 * γ) : ℂ) * Complex.I := by
    rw [show 2 * Complex.I * (γ : ℂ) = Complex.I * ((2 * γ : ℝ) : ℂ) by push_cast; ring,
      exp_I_mul_ofReal]
  have hW_re : W.re = (1 - r) * ((1 - r) * Real.cos γ ^ 2 + (1 + r) * Real.sin γ ^ 2) := by
    dsimp [W]; rw [he, Real.cos_two_mul']
    simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    nlinarith [Real.sin_sq_add_cos_sq γ]
  have hW_im : W.im = -2 * r * (1 - r) * Real.sin γ * Real.cos γ := by
    dsimp [W]; rw [he, Real.sin_two_mul]
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]; ring
  have hW_pos : 0 < W.re := by
    rw [hW_re]
    nlinarith [mul_pos (show 0 < 1 + r by linarith) (sq_pos_of_pos hsin),
      mul_nonneg (show 0 ≤ 1 - r by linarith) (sq_nonneg (Real.cos γ))]
  set w : ℂ := W ^ (1 / 2 : ℂ)
  have hw_sq : w ^ 2 = W := cpow_half_sq W
  have hw_re : 0 < w.re := by
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hW_pos))
    have hw_ne : W ≠ 0 := fun h0 ↦ by simp [h0] at hW_pos
    rw [show w = Complex.exp (Complex.log W * (1 / 2 : ℂ)) from
      Complex.cpow_def_of_ne_zero hw_ne (1 / 2 : ℂ),
      show Complex.log W * (1 / 2 : ℂ) =
        ((Real.log ‖W‖ / 2 : ℝ) : ℂ) + Complex.I * ((Complex.arg W / 2 : ℝ) : ℂ) by
          rw [Complex.log]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, exp_I_mul_ofReal]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero]
    have hmem : W.arg / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩
    rw [zero_mul, sub_zero]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hmem)
  have ha_sq : w.re ^ 2 - w.im ^ 2 = W.re := by simpa [sq] using congr_arg Complex.re hw_sq
  have hab : 2 * w.re * w.im = W.im := by
    simpa [sq, two_mul, add_mul, mul_add, mul_comm] using congr_arg Complex.im hw_sq
  have ha_gt : (1 - r) * |Real.cos γ| < w.re := by
    have hsq_lt : ((1 - r) * |Real.cos γ|) ^ 2 < w.re ^ 2 := by
      rw [show w.re ^ 2 = W.re + w.im ^ 2 by linarith, hW_re, mul_pow, sq_abs]
      nlinarith [sq_nonneg w.im, mul_pos (show 0 < 1 - r by linarith)
        (mul_pos (show 0 < 1 + r by linarith) (sq_pos_of_pos hsin))]
    nlinarith [abs_nonneg (Real.cos γ), hw_re]
  have hb_lt : |w.im| < r * Real.sin γ := by
    have hmul : w.re * |w.im| = r * Real.sin γ * ((1 - r) * |Real.cos γ|) := by
      have h1 := congr_arg abs hab; rw [hW_im] at h1
      simp only [abs_mul, abs_neg, Nat.abs_ofNat, abs_of_pos hw_re, abs_of_pos hr0,
        abs_of_pos (show 0 < 1 - r by linarith), abs_of_pos hsin] at h1; linarith
    by_cases hc0 : Real.cos γ = 0
    · rw [hc0, abs_zero, mul_zero, mul_zero, mul_eq_zero, abs_eq_zero] at hmul
      rcases hmul with hre0 | him0
      · linarith
      · rw [him0, abs_zero]; exact mul_pos hr0 hsin
    · exact lt_of_mul_lt_mul_left (by rw [hmul]; nlinarith [mul_pos hr0 hsin]) hw_re.le
  have hs_im : ((r : ℂ) * Complex.exp (Complex.I * γ)).im = r * Real.sin γ := by
    rw [exp_I_mul_ofReal]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul,
      zero_add]
  rcases le_total 0 u with hu | hu
  · rw [oscSteepestZ_eq_oscBranchMinus hu, mem_oscUpperHalf_iff, oscBranchMinus]
    change 0 < ((r : ℂ) * Complex.exp (Complex.I * γ) - w).im
    rw [Complex.sub_im, hs_im]; linarith [(abs_lt.mp hb_lt).2]
  · rw [oscSteepestZ_eq_oscBranchPlus hu, mem_oscUpperHalf_iff, oscBranchPlus]
    change 0 < ((r : ℂ) * Complex.exp (Complex.I * γ) + w).im
    rw [Complex.add_im, hs_im]; linarith [(abs_lt.mp hb_lt).1]

/-- For `0 < γ ≤ π / 2` and all `u : ℝ`, `oscSteepestZ γ u` lies in `oscUpperHalf`. -/
theorem oscSteepestZ_mem_oscUpperHalf {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (u : ℝ) :
    oscSteepestZ γ u ∈ oscUpperHalf :=
  oscSteepestZ_mem_oscUpperHalf_of_lt_pi hγ0 (by linarith [Real.pi_pos]) u

private noncomputable def smoothRad (γ u : ℝ) : ℂ :=
  dslope (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 ((u : ℂ) ^ 2) *
    (1 - (Real.exp (-u ^ 2) : ℂ) * Complex.exp (2 * Complex.I * γ))

private theorem dslope_one_sub_exp_eq (u : ℝ) :
    dslope (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 ((u : ℂ) ^ 2) = (expQuotReal u : ℂ) := by
  let G : ℂ → ℂ := fun z ↦ 1 - Complex.exp (-z)
  change dslope G 0 ((u : ℂ) ^ 2) = (expQuotReal u : ℂ)
  dsimp [expQuotReal]; split_ifs with hu
  · subst hu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero,
      dslope_same, Complex.ofReal_one]
    exact (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub
      ((hasDerivAt_id (0 : ℂ)).neg.cexp)).congr_deriv (by simp)).deriv
  · rw [dslope_of_ne G (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu)), slope_def_field]
    simp [G, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private theorem smoothRad_mem_slitPlane {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (u : ℝ) :
    smoothRad γ u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre : (smoothRad γ u).re = expQuotReal u * (1 - Real.exp (-u ^ 2) * Real.cos (2 * γ)) := by
    rw [smoothRad, dslope_one_sub_exp_eq,
      show 2 * Complex.I * (γ : ℂ) = Complex.I * ((2 * γ : ℝ) : ℂ) by push_cast; ring,
      exp_I_mul_ofReal]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
  rw [hre]; refine mul_pos (expQuotReal_pos u) ?_
  by_cases hu : u = 0
  · subst hu
    rw [show (1 : ℝ) - Real.exp (-0 ^ 2) * Real.cos (2 * γ) = 2 * Real.sin γ ^ 2 by
      simp; linarith [Real.cos_two_mul γ, Real.sin_sq_add_cos_sq γ]]
    exact mul_pos two_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ))
  · linarith [Real.exp_lt_one_iff.mpr (show -u ^ 2 < 0 by nlinarith [sq_pos_of_ne_zero hu]),
      mul_le_of_le_one_right (Real.exp_pos (-u ^ 2)).le (Real.cos_le_one (2 * γ))]

private theorem contDiff_smoothRad (γ : ℝ) : ContDiff ℝ ⊤ (smoothRad γ) := by
  let G : ℂ → ℂ := fun z ↦ 1 - Complex.exp (-z)
  have hG : Differentiable ℂ G :=
    (differentiable_const (1 : ℂ)).fun_sub (differentiable_id.neg.cexp)
  have hdG : Differentiable ℂ (dslope G 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
    exact hG.differentiableOn
  exact (((hdG.contDiff (n := ⊤)).restrict_scalars ℝ).comp
    (Complex.ofRealCLM.contDiff.pow 2)).mul
    (contDiff_const.sub ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_id.pow 2).neg.exp)).mul contDiff_const))

private theorem oscSteepestZ_eq_smoothRad (γ u : ℝ) :
    oscSteepestZ γ u =
      (Real.exp (-u ^ 2) : ℂ) * Complex.exp (Complex.I * γ) -
        (u : ℂ) * (smoothRad γ u) ^ (1 / 2 : ℂ) := by
  rw [oscSteepestZ, smoothRad, dslope_one_sub_exp_eq, expQuotReal]

/-- For `0 < γ < π`, the steepest-descent curve `oscSteepestZ γ` is `C^∞` on `ℝ`. -/
theorem contDiff_oscSteepestZ {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    ContDiff ℝ ⊤ (oscSteepestZ γ) := by
  rw [funext (oscSteepestZ_eq_smoothRad γ)]
  have hcpow : ContDiff ℝ ⊤ (fun u : ℝ ↦ (smoothRad γ u) ^ (1 / 2 : ℂ)) := by
    rw [contDiff_iff_contDiffAt]; intro u
    have hf : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) (smoothRad γ u) :=
      ((analyticAt_id.cpow analyticAt_const
        (smoothRad_mem_slitPlane hγ0 hγπ u)).contDiffAt (n := ⊤)).restrict_scalars ℝ
    exact hf.comp u (contDiff_smoothRad γ).contDiffAt
  exact ((Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).neg.exp)).mul contDiff_const).sub
    (Complex.ofRealCLM.contDiff.mul hcpow)

/-- For `0 < γ < π`, `oscSteepestZ γ` is everywhere differentiable over `ℝ`. -/
theorem differentiable_oscSteepestZ {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    Differentiable ℝ (oscSteepestZ γ) :=
  (contDiff_oscSteepestZ hγ0 hγπ).differentiable (by simp)

/-- For `0 < γ < π` and all `a b : ℝ`, `oscSteepestZ γ` is piecewise `C¹` on `uIcc a b`. -/
theorem isPiecewiseC1On_oscSteepestZ {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (a b : ℝ) :
    TauCeti.IsPiecewiseC1On (oscSteepestZ γ) a b := by
  rw [TauCeti.isPiecewiseC1On_iff]
  have hc1 : ContDiff ℝ 1 (oscSteepestZ γ) := (contDiff_oscSteepestZ hγ0 hγπ).of_le le_top
  exact ⟨hc1.continuous.continuousOn, ∅, by simp, fun _ _ _ _ ↦ hc1.contDiffOn⟩

private theorem oscSteepestZ_sub_sq {γ u : ℝ} :
    (oscSteepestZ γ u - Real.exp (-u ^ 2) * Complex.exp (Complex.I * γ)) ^ 2 =
      ((1 - Real.exp (-u ^ 2) : ℝ) : ℂ) *
        (1 - Real.exp (-u ^ 2) * Complex.exp (2 * Complex.I * γ)) := by
  have hsub : oscSteepestZ γ u - Real.exp (-u ^ 2) * Complex.exp (Complex.I * γ) =
      -(u : ℂ) * ((expQuotReal u : ℂ) *
        (1 - Real.exp (-u ^ 2) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ) := by
    rw [oscSteepestZ, ← expQuotReal]; ring
  rw [hsub, mul_pow, neg_sq, cpow_half_sq, ← mul_assoc]
  congr 1; exact_mod_cast sq_mul_expQuotReal u

private theorem deriv_oscSteepestZ_zero {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    deriv (oscSteepestZ γ) 0 = -(1 - Complex.exp (2 * Complex.I * γ)) ^ (1 / 2 : ℂ) := by
  have hrad0 : smoothRad γ 0 = 1 - Complex.exp (2 * Complex.I * γ) := by
    rw [smoothRad, dslope_one_sub_exp_eq 0]; simp [expQuotReal]
  have hcpow : DifferentiableAt ℝ (fun u : ℝ ↦ (smoothRad γ u) ^ (1 / 2 : ℂ)) 0 := by
    have hf : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) (smoothRad γ 0) :=
      ((analyticAt_id.cpow analyticAt_const
        (smoothRad_mem_slitPlane hγ0 hγπ 0)).contDiffAt (n := ⊤)).restrict_scalars ℝ
    exact (hf.comp 0 (contDiff_smoothRad γ).contDiffAt).differentiableAt (by simp)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).neg).exp
  have hf1 : HasDerivAt (fun u : ℝ ↦ (Real.exp (-u ^ 2) : ℂ) * Complex.exp (Complex.I * γ))
      0 0 :=
    (((Complex.ofRealCLM.hasDerivAt (x := Real.exp (-0 ^ 2))).scomp (0 : ℝ) hexp).mul_const
      (Complex.exp (Complex.I * γ))).congr_deriv (by simp)
  have hf2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (smoothRad γ u) ^ (1 / 2 : ℂ))
      ((1 - Complex.exp (2 * Complex.I * γ)) ^ (1 / 2 : ℂ)) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).fun_mul hcpow.hasDerivAt).congr_deriv
      (by simp [hrad0])
  rw [funext (oscSteepestZ_eq_smoothRad γ)]
  simpa using (hf1.fun_sub hf2).deriv

private theorem quad_sub_sq_ident (γ r : ℝ) (z : ℂ) :
    (z - (r : ℂ) * Complex.exp (Complex.I * γ)) ^ 2 -
      ((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ)) =
      -(1 - z ^ 2 + 2 * (r : ℂ) * oscSaddlePlus γ * (z - Real.cos γ)) := by
  have hcos := two_mul_oscSaddlePlus_mul_cos γ
  have he2 : Complex.exp (2 * Complex.I * γ) = oscSaddlePlus γ ^ 2 := by
    rw [oscSaddlePlus, ← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [← oscSaddlePlus, he2, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination -(r : ℂ) * hcos

/-- Exact inversion identity `oscW γ (oscSteepestZ γ u) = u` for `0 < γ ≤ π / 2` and `u : ℝ`. -/
@[simp]
theorem oscW_oscSteepestZ {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (u : ℝ) :
    oscW γ (oscSteepestZ γ u) = (u : ℂ) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hexp_phase : ∀ t : ℝ,
      Complex.exp (oscPhase γ (oscSteepestZ γ t) - oscPhase γ (oscSaddlePlus γ) - (t : ℂ) ^ 2) =
        1 := fun t ↦ by
    have hzt := oscSteepestZ_mem_oscUpperHalf hγ0 hγπ t
    rw [Complex.exp_sub, cexp_oscPhase_sub_saddlePlus hγ0 hlt hzt]
    have h0 := quad_sub_sq_ident γ (Real.exp (-t ^ 2)) (oscSteepestZ γ t)
    rw [oscSteepestZ_sub_sq, sub_self] at h0
    have hquad : 1 - (oscSteepestZ γ t) ^ 2 =
        -2 * (Real.exp (-t ^ 2) : ℂ) * oscSaddlePlus γ * (oscSteepestZ γ t - Real.cos γ) := by
      linear_combination h0
    have hr_exp : (Real.exp (-t ^ 2) : ℂ) * Complex.exp ((t : ℂ) ^ 2) = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]; simp
    rw [div_eq_one_iff_eq (Complex.exp_ne_zero _), div_eq_iff (one_sub_sq_ne_zero hzt), hquad]
    linear_combination (-2 * oscSaddlePlus γ * (oscSteepestZ γ t - Real.cos γ)) * hr_exp.symm
  let D : ℝ → ℂ := fun t ↦
    oscPhase γ (oscSteepestZ γ t) - oscPhase γ (oscSaddlePlus γ) - (t : ℂ) ^ 2
  have hD_diff : Differentiable ℝ D := fun t ↦ by
    have hf := ((differentiableAt_oscPhase γ
      (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ t)).hasDerivAt.scomp t
        (differentiable_oscSteepestZ hγ0 hlt t).hasDerivAt).differentiableAt
    exact (hf.fun_sub (differentiableAt_const _)).fun_sub
      (Complex.ofRealCLM.differentiableAt.pow 2)
  have hD_deriv : ∀ t : ℝ, deriv D t = 0 := fun t ↦ by
    have heq := (hD_diff t).hasDerivAt.cexp.unique
      (by simpa [D, hexp_phase] using hasDerivAt_const t (1 : ℂ))
    rwa [hexp_phase t, one_mul] at heq
  have hD_zero : ∀ t : ℝ, D t = 0 := fun t ↦ by
    rw [is_const_of_deriv_eq_zero hD_diff hD_deriv t 0]; simp [D]
  let h : ℝ → ℂ := fun t ↦ oscW γ (oscSteepestZ γ t)
  have hh_sq : ∀ t : ℝ, (h t) ^ 2 = (t : ℂ) ^ 2 := fun t ↦ by
    dsimp [h]; rw [oscW_sq hγ0 hlt (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ t)]
    exact sub_eq_zero.mp (hD_zero t)
  have hh_diff : Differentiable ℝ h := fun t ↦
    (((differentiableOn_oscW hγ0 hlt).differentiableAt
      (isOpen_oscUpperHalf.mem_nhds
        (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ t))).hasDerivAt.scomp t
      (differentiable_oscSteepestZ hγ0 hlt t).hasDerivAt).differentiableAt
  have hh_deriv0 : deriv h 0 = 1 := by
    have hz0 := oscSaddlePlus_mem_oscUpperHalf hγ0 hlt
    have h1 : HasDerivAt (oscW γ) (deriv (oscW γ) (oscSaddlePlus γ)) (oscSteepestZ γ 0) := by
      rw [oscSteepestZ_zero]
      exact ((differentiableOn_oscW hγ0 hlt).differentiableAt
        (isOpen_oscUpperHalf.mem_nhds hz0)).hasDerivAt
    have hd_comp : HasDerivAt h
        (deriv (oscSteepestZ γ) 0 * deriv (oscW γ) (oscSaddlePlus γ)) 0 :=
      (h1.scomp (0 : ℝ) (differentiable_oscSteepestZ hγ0 hlt 0).hasDerivAt).congr_deriv (by simp)
    have hpos : 0 < 2 * Real.sin γ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)
    rw [hd_comp.deriv, deriv_oscW_saddlePlus hγ0 hlt, deriv_oscSteepestZ_zero hγ0 hlt,
      one_sub_exp_two_I_polar,
      polar_cpow_half hpos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have hsqrt_ne : (Real.sqrt (2 * Real.sin γ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hexp_prod : Complex.exp (Complex.I * (((γ - Real.pi / 2) / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (Real.pi / 4 - γ / 2)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (((γ - Real.pi / 2) / 2 : ℝ) : ℂ) +
        Complex.I * ((Real.pi : ℂ) / 4 - γ / 2) = 0 by push_cast; ring, Complex.exp_zero]
    rw [neg_mul_eq_neg_mul, mul_div_assoc', div_eq_one_iff_eq hsqrt_ne]
    linear_combination (Real.sqrt (2 * Real.sin γ) : ℂ) * hexp_prod
  have h0 : h 0 = 0 := by simp [h]
  by_cases hu0 : u = 0
  · subst hu0; exact h0
  let q : ℝ → ℂ := fun t ↦ if t = 0 then (1 : ℂ) else h t / (t : ℂ)
  have hq_cont : Continuous q := by
    rw [continuous_iff_continuousAt]; intro t
    by_cases ht : t = 0
    · subst ht
      have hslope : Tendsto (slope h 0) (𝓝[≠] 0) (𝓝 (q 0)) := by
        simp only [q, ↓reduceIte]; rw [← hh_deriv0]; exact (hh_diff 0).hasDerivAt.tendsto_slope
      rw [continuousAt_iff_punctured_nhds]
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
      simp [q, hs0, slope_def_module, Complex.real_smul, div_eq_inv_mul, h0]
    · have hev : q =ᶠ[𝓝 t] fun s : ℝ ↦ h s / (s : ℂ) := by
        filter_upwards [isOpen_ne.mem_nhds ht] with s hs; simp [q, hs]
      exact ContinuousAt.congr
        (hh_diff.continuous.continuousAt.div Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr ht)) hev.symm
  have hq_val : ∀ t : ℝ, q t = 1 ∨ q t = -1 := fun t ↦ by
    dsimp [q]; split_ifs with ht
    · left; rfl
    · have htC := Complex.ofReal_ne_zero.mpr ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hh_sq t) with hp | hm
      · left; rw [hp, div_self htC]
      · right; rw [hm, neg_div, div_self htC]
  have hq_one : q u = 1 := by
    rcases hq_val u with h1 | hm1
    · exact h1
    · exfalso
      have hivt : (0 : ℝ) ∈ (fun t : ℝ ↦ (q t).re) '' Set.uIcc 0 u := by
        refine intermediate_value_uIcc (Complex.continuous_re.comp hq_cont).continuousOn ?_
        change (0 : ℝ) ∈ Set.uIcc (q 0).re (q u).re
        rw [show (q 0).re = 1 by simp [q], show (q u).re = -1 by simp [hm1]]
        exact Set.mem_uIcc.mpr (Or.inr ⟨by norm_num, by norm_num⟩)
      rcases hivt with ⟨t, _, ht0⟩
      rcases hq_val t with hp | hm
      · simp [hp] at ht0
      · simp [hm] at ht0
  dsimp [q] at hq_one; split_ifs at hq_one
  exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hu0)).mp hq_one

/-- Inverse-function derivative relation along the steepest-descent curve:
`deriv (oscW γ) (oscSteepestZ γ u) * deriv (oscSteepestZ γ) u = 1`. -/
theorem deriv_oscW_mul_deriv_oscSteepestZ {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (u : ℝ) : deriv (oscW γ) (oscSteepestZ γ u) * deriv (oscSteepestZ γ) u = 1 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have h1 := ((differentiableOn_oscW hγ0 hlt).differentiableAt
    (isOpen_oscUpperHalf.mem_nhds (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ u))).hasDerivAt
  have hd_comp : HasDerivAt (fun t : ℝ ↦ oscW γ (oscSteepestZ γ t))
      (deriv (oscW γ) (oscSteepestZ γ u) * deriv (oscSteepestZ γ) u) u :=
    (h1.scomp u (differentiable_oscSteepestZ hγ0 hlt u).hasDerivAt).congr_deriv
      (by simp [mul_comm])
  have hd_id : HasDerivAt (fun t : ℝ ↦ oscW γ (oscSteepestZ γ t)) 1 u := by
    rw [funext (oscW_oscSteepestZ hγ0 hγπ)]
    exact (Complex.ofRealCLM.hasDerivAt (x := u)).congr_deriv (by simp)
  exact hd_comp.unique hd_id

/-- Uniqueness of the steepest-descent point in `oscUpperHalf`: for `z ∈ oscUpperHalf` and
`u : ℝ`, `oscW γ z = u` holds if and only if `z = oscSteepestZ γ u`. -/
theorem oscW_eq_ofReal_iff {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) {z : ℂ}
    (hz : z ∈ oscUpperHalf) (u : ℝ) :
    oscW γ z = (u : ℂ) ↔ z = oscSteepestZ γ u := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ oscW_oscSteepestZ hγ0 hγπ u⟩
  by_cases hu0 : u = 0
  · subst hu0; rw [Complex.ofReal_zero] at hw
    rw [(oscW_eq_zero_iff γ z).mp hw, oscSteepestZ_zero]
  have hexp := cexp_oscPhase_sub_saddlePlus hγ0 hlt hz
  rw [← oscW_sq hγ0 hlt hz, hw] at hexp
  set r : ℝ := Real.exp (-u ^ 2)
  have hrat : -2 * oscSaddlePlus γ * (z - Real.cos γ) =
      Complex.exp ((u : ℂ) ^ 2) * (1 - z ^ 2) := (div_eq_iff (one_sub_sq_ne_zero hz)).mp hexp.symm
  have hr_exp : (r : ℂ) * Complex.exp ((u : ℂ) ^ 2) = 1 := by
    dsimp [r]; rw [← Complex.ofReal_pow, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hsq_z : (z - (r : ℂ) * Complex.exp (Complex.I * γ)) ^ 2 =
      ((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ)) := by
    linear_combination quad_sub_sq_ident γ r z + (r : ℂ) * hrat + (1 - z ^ 2) * hr_exp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (hsq_z.trans (oscSteepestZ_sub_sq (γ := γ) (u := u)).symm) with hpos | hneg
  · exact sub_left_inj.mp hpos
  · exfalso
    have hq_even : expQuotReal (-u) = expQuotReal u := by simp [expQuotReal]
    have hneg_u : oscSteepestZ γ (-u) - (r : ℂ) * Complex.exp (Complex.I * γ) =
        -(oscSteepestZ γ u - (r : ℂ) * Complex.exp (Complex.I * γ)) := by
      have h1 : oscSteepestZ γ (-u) - (r : ℂ) * Complex.exp (Complex.I * γ) =
          (u : ℂ) * ((expQuotReal u : ℂ) *
            (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ) := by
        rw [oscSteepestZ, ← expQuotReal, hq_even]; simp only [neg_sq, Complex.ofReal_neg]; ring
      have h2 : oscSteepestZ γ u - (r : ℂ) * Complex.exp (Complex.I * γ) =
          -(u : ℂ) * ((expQuotReal u : ℂ) *
            (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))) ^ (1 / 2 : ℂ) := by
        rw [oscSteepestZ, ← expQuotReal]; ring
      rw [h1, h2]; ring
    have hz_eq_neg : z = oscSteepestZ γ (-u) := sub_left_inj.mp (hneg.trans hneg_u.symm)
    rw [hz_eq_neg, oscW_oscSteepestZ hγ0 hγπ (-u)] at hw
    exact hu0 (by linarith [Complex.ofReal_injective hw])

/-- As `u → +∞`, `oscSteepestZ γ u` converges to `-1`. -/
theorem tendsto_oscSteepestZ_atTop (γ : ℝ) : Tendsto (oscSteepestZ γ) atTop (𝓝 (-1 : ℂ)) := by
  have hr : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))
  have hcont : ContinuousAt (oscBranchMinus γ) 0 := by
    unfold oscBranchMinus
    refine (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).sub
      (ContinuousAt.cpow ?_ continuousAt_const (by simp [Complex.one_mem_slitPlane]))
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt.mul
      (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
  refine ((show oscBranchMinus γ 0 = -1 by simp [oscBranchMinus]) ▸
    hcont.tendsto.comp hr).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with u hu using
    (oscSteepestZ_eq_oscBranchMinus hu).symm

/-- As `u → -∞`, `oscSteepestZ γ u` converges to `1`. -/
theorem tendsto_oscSteepestZ_atBot (γ : ℝ) : Tendsto (oscSteepestZ γ) atBot (𝓝 (1 : ℂ)) := by
  have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_neg_atBot_atTop : Tendsto (fun u : ℝ ↦ -u) atBot atTop)).congr fun u ↦ neg_sq u
  have hr : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
  have hcont : ContinuousAt (oscBranchPlus γ) 0 := by
    unfold oscBranchPlus
    refine (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).add
      (ContinuousAt.cpow ?_ continuousAt_const (by simp [Complex.one_mem_slitPlane]))
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt.mul
      (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
  refine ((show oscBranchPlus γ 0 = 1 by simp [oscBranchPlus]) ▸
    hcont.tendsto.comp hr).congr' ?_
  filter_upwards [Filter.Iic_mem_atBot (0 : ℝ)] with u hu using
    (oscSteepestZ_eq_oscBranchPlus hu).symm

private theorem branch_norm_bounds (γ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {z : ℂ}
    (hsq : (z - (r : ℂ) * Complex.exp (Complex.I * γ)) ^ 2 =
      ((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))) :
    ‖z‖ ≤ 1 + Real.sqrt 2 ∧ Real.sin γ ^ 2 / 3 ≤ ‖z - Real.cos γ‖ := by
  set s : ℂ := (r : ℂ) * Complex.exp (Complex.I * γ)
  have he1 : ‖Complex.exp (Complex.I * γ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I γ
  have he2 : ‖Complex.exp (2 * Complex.I * γ)‖ = 1 := by
    rw [show 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (2 * γ)
  have hs_norm : ‖s‖ = r := by
    dsimp [s]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, he1, mul_one]
  have hdiff_le : ‖z - s‖ ≤ Real.sqrt 2 := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← norm_pow, hsq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    have htri : ‖1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ)‖ ≤ 2 := by
      calc ‖1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ)‖
          ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp (2 * Complex.I * γ)‖ := norm_sub_le _ _
        _ = 1 + r := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
              he2, mul_one]
        _ ≤ 2 := by linarith
    nlinarith [norm_nonneg (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))]
  have hz_le : ‖z‖ ≤ 1 + Real.sqrt 2 := by
    calc ‖z‖ = ‖s + (z - s)‖ := by ring_nf
      _ ≤ ‖s‖ + ‖z - s‖ := norm_add_le _ _
      _ ≤ 1 + Real.sqrt 2 := by linarith
  have hs_sub_cos : ‖s - Real.cos γ‖ ≤ 1 := by
    have hsq_le : ‖s - Real.cos γ‖ ^ 2 ≤ 1 := by
      have hs_eq : s - (Real.cos γ : ℂ) =
          (((r - 1) * Real.cos γ : ℝ) : ℂ) + ((r * Real.sin γ : ℝ) : ℂ) * Complex.I := by
        dsimp [s]; rw [exp_I_mul_ofReal]; push_cast; ring
      rw [hs_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq γ, sq_nonneg (Real.cos γ), sq_nonneg (Real.sin γ),
        show r ^ 2 ≤ 1 by nlinarith, show (r - 1) ^ 2 ≤ 1 by nlinarith]
    nlinarith [norm_nonneg (s - (Real.cos γ : ℂ))]
  have hquad_w : (z - Real.cos γ) ^ 2 - 2 * (s - Real.cos γ) * (z - Real.cos γ) =
      (Real.sin γ : ℂ) ^ 2 := by
    have h0 := quad_sub_sq_ident γ r z; rw [hsq, sub_self] at h0
    have hsc : (Real.sin γ : ℂ) ^ 2 + (Real.cos γ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq γ
    dsimp [s]; rw [← oscSaddlePlus]; linear_combination -h0 - hsc
  set d : ℝ := ‖z - Real.cos γ‖
  set m : ℝ := ‖s - Real.cos γ‖
  have hsin_le_quad : Real.sin γ ^ 2 ≤ d ^ 2 + 2 * m * d := by
    rw [← show ‖(Real.sin γ : ℂ) ^ 2‖ = Real.sin γ ^ 2 by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs], ← hquad_w]
    calc ‖(z - Real.cos γ) ^ 2 - 2 * (s - Real.cos γ) * (z - Real.cos γ)‖
        ≤ ‖(z - Real.cos γ) ^ 2‖ + ‖2 * (s - Real.cos γ) * (z - Real.cos γ)‖ := norm_sub_le _ _
      _ = d ^ 2 + 2 * m * d := by rw [norm_pow, norm_mul, norm_mul, norm_ofNat]
  have hd_ge : Real.sin γ ^ 2 / 3 ≤ d := by
    have hs2_le := Real.sin_sq_le_one γ
    have hs2_0 : 0 ≤ Real.sin γ ^ 2 := sq_nonneg _
    by_contra hlt; push Not at hlt
    nlinarith [norm_nonneg (z - (Real.cos γ : ℂ)), norm_nonneg (s - (Real.cos γ : ℂ)),
      mul_le_mul_of_nonneg_right hs_sub_cos hs2_0, mul_le_mul_of_nonneg_right hs2_le hs2_0]
  exact ⟨hz_le, hd_ge⟩

/-- Uniform modulus upper bound `‖oscBranchPlus γ r‖ ≤ 1 + √2` for `r ∈ [0, 1]`. -/
theorem norm_oscBranchPlus_le (γ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖oscBranchPlus γ r‖ ≤ 1 + Real.sqrt 2 :=
  (branch_norm_bounds γ hr0 hr1 (by rw [oscBranchPlus, add_sub_cancel_left, cpow_half_sq])).1

/-- Uniform lower bound `sin² γ / 3 ≤ ‖oscBranchPlus γ r - cos γ‖` for `r ∈ [0, 1]`. -/
theorem sin_sq_div_three_le_norm_oscBranchPlus_sub_cos (γ : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : Real.sin γ ^ 2 / 3 ≤ ‖oscBranchPlus γ r - Real.cos γ‖ :=
  (branch_norm_bounds γ hr0 hr1 (by rw [oscBranchPlus, add_sub_cancel_left, cpow_half_sq])).2

/-- Uniform modulus upper bound `‖oscBranchMinus γ r‖ ≤ 1 + √2` for `r ∈ [0, 1]`. -/
theorem norm_oscBranchMinus_le (γ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖oscBranchMinus γ r‖ ≤ 1 + Real.sqrt 2 :=
  (branch_norm_bounds γ hr0 hr1
    (by rw [oscBranchMinus, sub_sub_cancel_left, neg_sq, cpow_half_sq])).1

/-- Uniform lower bound `sin² γ / 3 ≤ ‖oscBranchMinus γ r - cos γ‖` for `r ∈ [0, 1]`. -/
theorem sin_sq_div_three_le_norm_oscBranchMinus_sub_cos (γ : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : Real.sin γ ^ 2 / 3 ≤ ‖oscBranchMinus γ r - Real.cos γ‖ :=
  (branch_norm_bounds γ hr0 hr1
    (by rw [oscBranchMinus, sub_sub_cancel_left, neg_sq, cpow_half_sq])).2

/-- Uniform modulus upper bound `‖oscSteepestZ γ u‖ ≤ 1 + √2` along the steepest-descent curve. -/
theorem norm_oscSteepestZ_le (γ u : ℝ) : ‖oscSteepestZ γ u‖ ≤ 1 + Real.sqrt 2 :=
  (branch_norm_bounds γ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
    oscSteepestZ_sub_sq).1

/-- Uniform lower bound `sin² γ / 3 ≤ ‖oscSteepestZ γ u - cos γ‖` along the steepest-descent
curve. -/
theorem sin_sq_div_three_le_norm_oscSteepestZ_sub_cos (γ u : ℝ) :
    Real.sin γ ^ 2 / 3 ≤ ‖oscSteepestZ γ u - Real.cos γ‖ :=
  (branch_norm_bounds γ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
    oscSteepestZ_sub_sq).2

end Papers.arxiv_2508_04520
