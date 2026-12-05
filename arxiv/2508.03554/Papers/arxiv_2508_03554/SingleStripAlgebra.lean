module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cieślak, Piotr Kokocki,
   Przemysław Kosewski, "Uniqueness problem for Prandtl spirals", arXiv:2508.03554,
   https://arxiv.org/abs/2508.03554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2508_03554.ConformalStrip

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Spiral Strip Algebra and CKO Potential-Velocity Formulas

Biholomorphism/conformality bridges for `stripToSpiralMap`, complex-hyperbolic spiral parameter
algebra, non-singular and trigonometric strip velocity/potential profiles
(`Prandtl_conformal_508.tex`, arXiv:2508.03554v1, Sec. 1–2, 4–6), and spiral-frame
Cieślak-Kokocki-Ożański (CKO) single-spiral potential and velocity formulas.
-/

@[expose] public section
open Filter Set Topology
open scoped ComplexConjugate
namespace Papers.arxiv_2508_03554
noncomputable section

/-- For `0 < a`, `stripToSpiralMap a` is biholomorphic from `singleStrip a` onto
`singleSpiralComplement a`. -/
theorem isBiholomorphicOn_stripToSpiralMap {a : ℝ} (ha : 0 < a) :
    Complex.IsBiholomorphicOn (stripToSpiralMap a) (singleStrip a) (singleSpiralComplement a) :=
  Complex.IsBiholomorphicOn.of_inv (differentiableOn_stripToSpiralMap a _)
    (differentiableOn_spiralToStripMap ha)
    (fun _ hz ↦ stripToSpiralMap_mem_singleSpiralComplement ha hz)
    (fun _ hz ↦ spiralToStripMap_mem_singleStrip ha hz)
    (fun _ hz ↦ spiralToStripMap_stripToSpiralMap ha hz)
    (fun _ hz ↦ stripToSpiralMap_spiralToStripMap a hz)
/-- For `0 < a` and phases `θ : Fin M → ℝ` in `[0, 2π)` with `θ 0 = 0`, `stripToSpiralMap a` is
biholomorphic from `multiStrip a θ` onto `multiSpiralComplement a θ`. -/
theorem isBiholomorphicOn_stripToSpiralMap_multiStrip {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi) :
    Complex.IsBiholomorphicOn (stripToSpiralMap a) (multiStrip a θ)
      (multiSpiralComplement a θ) :=
  Complex.IsBiholomorphicOn.of_inv (differentiableOn_stripToSpiralMap a _)
    ((differentiableOn_spiralToStripMap ha).mono fun _ hw ↦
      ⟨hw.1, fun hw0 ↦ hw.2 (mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, by rwa [hθ₀, spiralCurve_zero]⟩)⟩)
    (bijOn_stripToSpiralMap_multiStrip ha hM hθ₀ hθ_range).mapsTo
    (bijOn_spiralToStripMap_multiSpiralComplement ha hM hθ₀ hθ_range).mapsTo
    (fun _ hz ↦ spiralToStripMap_stripToSpiralMap ha (mem_multiStrip_iff.mp hz).1)
    (fun _ hw ↦ stripToSpiralMap_spiralToStripMap_of_ne_zero a hw.1)
/-- `stripToSpiralMap a` is conformal at every point `z : ℂ`. -/
theorem conformalAt_stripToSpiralMap (a : ℝ) (z : ℂ) : ConformalAt (stripToSpiralMap a) z :=
  (differentiable_stripToSpiralMap a z).conformalAt (deriv_stripToSpiralMap_ne_zero a z)

private lemma exp_sub_exp_neg_norm_sq (z : ℂ) : ‖Complex.exp z - Complex.exp (-z)‖ ^ 2 =
    Real.exp (2 * z.re) + Real.exp (-2 * z.re) - 2 * Real.cos (2 * z.im) := by
  have hre : (Complex.exp z - Complex.exp (-z)).re =
      (Real.exp z.re - Real.exp (-z.re)) * Real.cos z.im := by simp [Complex.exp_re]; ring
  have him : (Complex.exp z - Complex.exp (-z)).im =
      (Real.exp z.re + Real.exp (-z.re)) * Real.sin z.im := by simp [Complex.exp_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul',
    show Real.exp (2 * z.re) = Real.exp z.re ^ 2 by rw [sq, ← Real.exp_add, two_mul],
    show Real.exp (-2 * z.re) = Real.exp (-z.re) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
  have h0 : Real.exp z.re * Real.exp (-z.re) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (Real.exp z.re ^ 2 + Real.exp (-z.re) ^ 2) * (Real.cos_sq_add_sin_sq z.im) -
    2 * (Real.cos z.im ^ 2 - Real.sin z.im ^ 2) * h0
private lemma exp_sub_exp_neg_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    Complex.exp z - Complex.exp (-z) ≠ 0 := fun h ↦ by
  have hn := congrArg norm (sub_eq_zero.mp h); simp only [Complex.norm_exp, Complex.neg_re] at hn
  exact hz (by linarith [Real.exp_injective hn])
private lemma sinh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : Complex.sinh z ≠ 0 := fun h ↦
  exp_sub_exp_neg_ne_zero_of_re_ne_zero hz (by rw [← Complex.two_sinh, h, mul_zero])

/-- The complex spiral parameter `A = -2 a i / (a + i)` for spiral slope `a`. -/
def spiralParamA (a : ℝ) : ℂ := -2 * (a : ℂ) * Complex.I / ((a : ℂ) + Complex.I)
/-- Definitional unfolding lemma for `spiralParamA`. -/
theorem spiralParamA_def (a : ℝ) :
    spiralParamA a = -2 * (a : ℂ) * Complex.I / ((a : ℂ) + Complex.I) := rfl
/-- For any real `a`, `a + i ≠ 0`. -/
theorem spiralParamA_add_I_ne_zero (a : ℝ) : (a : ℂ) + Complex.I ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h; simp at this
/-- For any real `a`, `a - i ≠ 0`. -/
theorem spiralParamA_sub_I_ne_zero (a : ℝ) : (a : ℂ) - Complex.I ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h; simp at this
/-- For any real `a`, `1 - a * i ≠ 0`. -/
theorem one_sub_mul_I_ne_zero (a : ℝ) : (1 : ℂ) - (a : ℂ) * Complex.I ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this
/-- Identity `A * (a + i) = -2 a i`. -/
theorem spiralParamA_mul_add_I (a : ℝ) :
    spiralParamA a * ((a : ℂ) + Complex.I) = -2 * (a : ℂ) * Complex.I := by
  rw [spiralParamA_def, div_mul_cancel₀ _ (spiralParamA_add_I_ne_zero a)]
/-- Identity `i * A = 2 a / (a + i)`. -/
theorem I_mul_spiralParamA (a : ℝ) :
    Complex.I * spiralParamA a = (2 * (a : ℂ)) / ((a : ℂ) + Complex.I) := by
  rw [spiralParamA_def, ← mul_div_assoc]; congr 1; ring_nf; simp
/-- Identity `i * A * (1 - a * i) = -2 a i`. -/
theorem I_mul_spiralParamA_mul_one_sub (a : ℝ) :
    Complex.I * spiralParamA a * (1 - (a : ℂ) * Complex.I) = -2 * (a : ℂ) * Complex.I := by
  rw [show (1 : ℂ) - (a : ℂ) * Complex.I = -Complex.I * ((a : ℂ) + Complex.I) by
    ring_nf; simp; ring]
  calc _ = -(Complex.I * Complex.I) * (spiralParamA a * ((a : ℂ) + Complex.I)) := by ring
    _ = -2 * (a : ℂ) * Complex.I := by simp [spiralParamA_mul_add_I a]
private lemma spiralParamA_eq_div (a : ℝ) : spiralParamA a =
    (((-2 * a : ℝ) : ℂ) + ((-2 * a ^ 2 : ℝ) : ℂ) * Complex.I) / ((1 + a ^ 2 : ℝ) : ℂ) := by
  rw [spiralParamA_def, div_eq_div_iff (spiralParamA_add_I_ne_zero a)
    (Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 + a ^ 2).ne')]; push_cast; ring_nf; simp
/-- Real part of `spiralParamA a`: `-2 a / (1 + a^2)`. -/
@[simp] theorem spiralParamA_re (a : ℝ) : (spiralParamA a).re = -2 * a / (1 + a ^ 2) := by
  rw [spiralParamA_eq_div, Complex.div_ofReal_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring
/-- Imaginary part of `spiralParamA a`: `-2 a^2 / (1 + a^2)`. -/
@[simp] theorem spiralParamA_im (a : ℝ) : (spiralParamA a).im = -2 * a ^ 2 / (1 + a ^ 2) := by
  rw [spiralParamA_eq_div, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re]; ring
/-- Strict negativity of `(spiralParamA a).re` when `0 < a`. -/
theorem spiralParamA_re_neg {a : ℝ} (ha : 0 < a) : (spiralParamA a).re < 0 := by
  rw [spiralParamA_re]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
/-- Nonvanishing of `(spiralParamA a).re` when `a ≠ 0`. -/
theorem spiralParamA_re_ne_zero {a : ℝ} (ha : a ≠ 0) : (spiralParamA a).re ≠ 0 := by
  rw [spiralParamA_re]; exact div_ne_zero (mul_ne_zero (by norm_num) ha) (by positivity)
/-- Positive denominator `D_a = exp(2π Re A) + exp(-2π Re A) - 2 cos(2π Im A)`. -/
def spiralDenomD (a : ℝ) : ℝ := Real.exp (2 * Real.pi * (spiralParamA a).re) +
  Real.exp (-2 * Real.pi * (spiralParamA a).re) - 2 * Real.cos (2 * Real.pi * (spiralParamA a).im)
/-- Definitional unfolding lemma for `spiralDenomD`. -/
theorem spiralDenomD_def (a : ℝ) : spiralDenomD a = Real.exp (2 * Real.pi * (spiralParamA a).re) +
  Real.exp (-2 * Real.pi * (spiralParamA a).re) -
    2 * Real.cos (2 * Real.pi * (spiralParamA a).im) := rfl
/-- `D_a` equals the squared norm `‖exp(π A) - exp(-π A)‖^2`. -/
theorem spiralDenomD_eq_normSq (a : ℝ) : spiralDenomD a =
    ‖Complex.exp (Real.pi * spiralParamA a) - Complex.exp (-Real.pi * spiralParamA a)‖ ^ 2 := by
  rw [show (-Real.pi * spiralParamA a) = -(Real.pi * spiralParamA a) by ring,
    exp_sub_exp_neg_norm_sq, spiralDenomD_def, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring_nf
/-- `D_a = 4 ‖sinh(π A)‖^2`. -/
theorem spiralDenomD_eq_four_norm_sinh_sq (a : ℝ) :
    spiralDenomD a = 4 * ‖Complex.sinh (Real.pi * spiralParamA a)‖ ^ 2 := by
  rw [spiralDenomD_eq_normSq,
    show (-Real.pi * spiralParamA a) = -(Real.pi * spiralParamA a) by ring,
    ← Complex.two_sinh, norm_mul, Complex.norm_two]; ring
/-- Positivity of `spiralDenomD a` for all `a ≠ 0`. -/
theorem spiralDenomD_pos_of_ne_zero {a : ℝ} (ha : a ≠ 0) : 0 < spiralDenomD a := by
  rw [spiralDenomD_eq_normSq,
    show (-Real.pi * spiralParamA a) = -(Real.pi * spiralParamA a) by ring]
  exact sq_pos_of_pos (norm_pos_iff.mpr (exp_sub_exp_neg_ne_zero_of_re_ne_zero (by
    rw [Complex.re_ofReal_mul]; exact mul_ne_zero Real.pi_ne_zero (spiralParamA_re_ne_zero ha))))
/-- Positivity of `spiralDenomD a` for `0 < a`. -/
theorem spiralDenomD_pos {a : ℝ} (ha : 0 < a) : 0 < spiralDenomD a :=
  spiralDenomD_pos_of_ne_zero ha.ne'
/-- Nonvanishing of `sinh(π A)` for `a ≠ 0`. -/
theorem sinh_pi_paramA_ne_zero_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    Complex.sinh (Real.pi * spiralParamA a) ≠ 0 := sinh_ne_zero_of_re_ne_zero (by
  rw [Complex.re_ofReal_mul]; exact mul_ne_zero Real.pi_ne_zero (spiralParamA_re_ne_zero ha))
/-- Nonvanishing of `sinh(π A)` for `0 < a`. -/
theorem sinh_pi_paramA_ne_zero {a : ℝ} (ha : 0 < a) :
    Complex.sinh (Real.pi * spiralParamA a) ≠ 0 := sinh_pi_paramA_ne_zero_of_ne_zero ha.ne'
private lemma one_sub_exp_two_pi_paramA_ne_zero_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    1 - Complex.exp (2 * Real.pi * spiralParamA a) ≠ 0 := fun h ↦ by
  have hn := congrArg norm (sub_eq_zero.mp h).symm
  rw [Complex.norm_exp, norm_one, show (2 * (Real.pi : ℂ) * spiralParamA a).re =
    2 * Real.pi * (spiralParamA a).re by
      rw [show (2 : ℂ) * Real.pi * spiralParamA a = ((2 * Real.pi : ℝ) : ℂ) * spiralParamA a by
        push_cast; rfl, Complex.re_ofReal_mul]] at hn
  exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (spiralParamA_re_ne_zero ha)
    (Real.exp_injective (hn.trans Real.exp_zero.symm))
/-- Nonvanishing of `1 - exp(2π A)` for `0 < a`. -/
theorem one_sub_exp_two_pi_paramA_ne_zero {a : ℝ} (ha : 0 < a) :
    1 - Complex.exp (2 * Real.pi * spiralParamA a) ≠ 0 :=
  one_sub_exp_two_pi_paramA_ne_zero_of_ne_zero ha.ne'
/-- Auxiliary constant `C_a` appearing in the trigonometric strip formula. -/
def spiralConstC (a : ℝ) : ℝ :=
  (Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) - Real.exp (-4 * Real.pi * a / (1 + a ^ 2))) /
    Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2))
/-- Definitional unfolding lemma for `spiralConstC`. -/
theorem spiralConstC_def (a : ℝ) : spiralConstC a =
  (Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) - Real.exp (-4 * Real.pi * a / (1 + a ^ 2))) /
    Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) := rfl
private lemma exp_ofReal_mul_I_real (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Decomposition of `Complex.coth z` into real and imaginary parts over a real denominator. -/
theorem coth_eq_re_im (z : ℂ) : Complex.coth z =
    (((Real.exp (2 * z.re) - Real.exp (-2 * z.re) : ℝ) : ℂ) -
        ((2 * Real.sin (2 * z.im) : ℝ) : ℂ) * Complex.I) /
      ((Real.exp (2 * z.re) + Real.exp (-2 * z.re) - 2 * Real.cos (2 * z.im) : ℝ) : ℂ) := by
  rw [show Complex.coth z = (Complex.exp z + Complex.exp (-z)) /
    (Complex.exp z - Complex.exp (-z)) by
      rw [Complex.coth_def, ← Complex.two_cosh, ← Complex.two_sinh]; field_simp]
  set D : ℂ := Complex.exp z - Complex.exp (-z)
  by_cases hD : D = 0
  · rw [show Real.exp (2 * z.re) + Real.exp (-2 * z.re) - 2 * Real.cos (2 * z.im) = 0 by
      rw [← exp_sub_exp_neg_norm_sq]; simp [D, hD], hD]; simp
  · rw [← mul_div_mul_right (Complex.exp z + Complex.exp (-z)) D
      ((map_ne_zero (starRingEnd ℂ)).mpr hD), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      exp_sub_exp_neg_norm_sq]
    congr 1; simp only [D, map_sub, ← Complex.exp_conj, map_neg]
    calc _ = Complex.exp z * Complex.exp (starRingEnd ℂ z) -
            Complex.exp (-z) * Complex.exp (-(starRingEnd ℂ z)) +
            Complex.exp (-z) * Complex.exp (starRingEnd ℂ z) -
            Complex.exp z * Complex.exp (-(starRingEnd ℂ z)) := by ring
      _ = Complex.exp (z + starRingEnd ℂ z) - Complex.exp (-z - starRingEnd ℂ z) +
            Complex.exp (-z + starRingEnd ℂ z) - Complex.exp (z - starRingEnd ℂ z) := by
          simp only [← Complex.exp_add, sub_eq_add_neg]
      _ = _ := by
          rw [show z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) by apply Complex.ext <;> simp; ring,
            show -z - starRingEnd ℂ z = ((-2 * z.re : ℝ) : ℂ) by apply Complex.ext <;> simp; ring,
            show -z + starRingEnd ℂ z = ((-2 * z.im : ℝ) : ℂ) * Complex.I by
              apply Complex.ext <;> simp; ring,
            show z - starRingEnd ℂ z = ((2 * z.im : ℝ) : ℂ) * Complex.I by
              apply Complex.ext <;> simp; ring,
            ← Complex.ofReal_exp, ← Complex.ofReal_exp, exp_ofReal_mul_I_real,
            exp_ofReal_mul_I_real, show -2 * z.im = -(2 * z.im) by ring, Real.cos_neg,
            Real.sin_neg]; push_cast; ring

/-- Real/imaginary decomposition of `Complex.coth (π * spiralParamA a)` over `spiralDenomD a`. -/
theorem coth_pi_paramA (a : ℝ) : Complex.coth (Real.pi * spiralParamA a) =
    (((Real.exp (2 * Real.pi * (spiralParamA a).re) -
          Real.exp (-2 * Real.pi * (spiralParamA a).re) : ℝ) : ℂ) -
        ((2 * Real.sin (2 * Real.pi * (spiralParamA a).im) : ℝ) : ℂ) * Complex.I) /
      (spiralDenomD a : ℂ) := by
  have h := coth_eq_re_im (Real.pi * spiralParamA a)
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_assoc] at h
  rw [spiralDenomD_def]; exact h
private lemma two_pi_re_paramA (a : ℝ) :
    2 * Real.pi * (spiralParamA a).re = -4 * Real.pi * a / (1 + a ^ 2) := by
  rw [spiralParamA_re]; ring
private lemma two_pi_im_paramA (a : ℝ) :
    2 * Real.pi * (spiralParamA a).im = -(4 * Real.pi * a ^ 2 / (1 + a ^ 2)) := by
  rw [spiralParamA_im]; ring
private lemma spiralDenomD_eq_neg_cos_exp (a : ℝ) : spiralDenomD a =
    -(2 * Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) -
      Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) - Real.exp (4 * Real.pi * a / (1 + a ^ 2))) := by
  rw [spiralDenomD_def, two_pi_re_paramA, show -2 * Real.pi * (spiralParamA a).re =
    4 * Real.pi * a / (1 + a ^ 2) by rw [spiralParamA_re]; ring, two_pi_im_paramA, Real.cos_neg]
  ring
/-- The complex discrete pressure-matching condition for a single Prandtl spiral. -/
def singlePressureDiscCond (a μ g : ℝ) : Prop :=
  (a ^ 2 + 1 - 2 * μ : ℂ) + (2 * a * μ : ℝ) * Complex.I =
    -(2 * a ^ 2 * g : ℝ) * Complex.coth (Real.pi * spiralParamA a)
/-- Definitional unfolding of `singlePressureDiscCond`. -/
theorem singlePressureDiscCond_def (a μ g : ℝ) : singlePressureDiscCond a μ g ↔
    (a ^ 2 + 1 - 2 * μ : ℂ) + (2 * a * μ : ℝ) * Complex.I =
      -(2 * a ^ 2 * g : ℝ) * Complex.coth (Real.pi * spiralParamA a) := Iff.rfl
/-- The imaginary pressure-matching condition linking `a`, `μ`, and `g`. -/
def singleImagPressureCond (a μ g : ℝ) : Prop :=
  2 * a * g * Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) =
    μ * (2 * Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) -
      Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) - Real.exp (4 * Real.pi * a / (1 + a ^ 2)))
/-- Definitional unfolding of `singleImagPressureCond`. -/
theorem singleImagPressureCond_def (a μ g : ℝ) : singleImagPressureCond a μ g ↔
    2 * a * g * Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) =
      μ * (2 * Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) -
        Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) -
        Real.exp (4 * Real.pi * a / (1 + a ^ 2))) := Iff.rfl
/-- Taking the imaginary part of `singlePressureDiscCond` yields `singleImagPressureCond`. -/
theorem singlePressureDiscCond.im_eq {a μ g : ℝ} (ha : 0 < a)
    (h : singlePressureDiscCond a μ g) : singleImagPressureCond a μ g := by
  have him := congrArg Complex.im h
  rw [show (a ^ 2 + 1 - 2 * μ : ℂ) + (2 * a * μ : ℝ) * Complex.I =
      ((a ^ 2 + 1 - 2 * μ : ℝ) : ℂ) + ((2 * a * μ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
    coth_pi_paramA, two_pi_im_paramA, Real.sin_neg, ← Complex.ofReal_neg, ← mul_div_assoc,
    Complex.div_ofReal_im] at him
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at him
  have hm : 2 * a * μ * spiralDenomD a =
      -4 * a ^ 2 * g * Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) := by
    have him' : 2 * a * μ =
        (-4 * a ^ 2 * g * Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2))) / spiralDenomD a := by
      convert him using 1 <;> ring
    rw [him', div_mul_cancel₀ _ (spiralDenomD_pos ha).ne']
  rw [spiralDenomD_eq_neg_cos_exp] at hm
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha.ne') (by linarith)
/-- Non-singular first strip velocity coefficient `A₁`. -/
def singleCoeffA₁ (a g : ℝ) : ℝ := 2 * a * g *
  (Real.exp (2 * Real.pi * (spiralParamA a).re) - Real.cos (2 * Real.pi * (spiralParamA a).im)) /
    spiralDenomD a
/-- Definitional unfolding lemma for `singleCoeffA₁`. -/
theorem singleCoeffA₁_def (a g : ℝ) : singleCoeffA₁ a g = 2 * a * g *
  (Real.exp (2 * Real.pi * (spiralParamA a).re) - Real.cos (2 * Real.pi * (spiralParamA a).im)) /
    spiralDenomD a := rfl
/-- Non-singular second strip velocity coefficient `A₂`. -/
def singleCoeffA₂ (a g : ℝ) : ℝ :=
  2 * a * g * Real.sin (2 * Real.pi * (spiralParamA a).im) / spiralDenomD a
/-- Definitional unfolding lemma for `singleCoeffA₂`. -/
theorem singleCoeffA₂_def (a g : ℝ) : singleCoeffA₂ a g =
  2 * a * g * Real.sin (2 * Real.pi * (spiralParamA a).im) / spiralDenomD a := rfl
/-- Complex identity `-A₁ + i A₂ = 2 a g exp(2π A) / (1 - exp(2π A))` for `a ≠ 0`. -/
theorem singleCoeff_complex_eq_of_ne_zero {a : ℝ} (ha : a ≠ 0) (g : ℝ) :
    -(singleCoeffA₁ a g : ℂ) + (singleCoeffA₂ a g : ℂ) * Complex.I =
      (2 * a * g : ℝ) * Complex.exp (2 * Real.pi * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a)) := by
  have hD := (spiralDenomD_pos_of_ne_zero ha).ne'
  rw [singleCoeffA₁_def, singleCoeffA₂_def,
    eq_div_iff (one_sub_exp_two_pi_paramA_ne_zero_of_ne_zero ha)]
  have h2 : 2 * (Real.pi : ℂ) * spiralParamA a = ((2 * Real.pi : ℝ) : ℂ) * spiralParamA a := by
    push_cast; rfl
  have hexp : Real.exp (2 * Real.pi * (spiralParamA a).re) *
      Real.exp (-2 * Real.pi * (spiralParamA a).re) = 1 := by rw [← Real.exp_add]; simp
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    rw [Complex.exp_re, Complex.exp_im, h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
    field_simp [hD] <;> rw [spiralDenomD_def]
  · linear_combination (2 * a * Real.exp (2 * Real.pi * (spiralParamA a).re) * g) *
        (Real.cos_sq_add_sin_sq (2 * Real.pi * (spiralParamA a).im)) -
      (2 * a * g * Real.cos (2 * Real.pi * (spiralParamA a).im)) * hexp
  · linear_combination -(2 * a * g * Real.sin (2 * Real.pi * (spiralParamA a).im)) * hexp
/-- Complex identity `-A₁ + i A₂ = 2 a g exp(2π A) / (1 - exp(2π A))` for `0 < a`. -/
theorem singleCoeff_complex_eq {a g : ℝ} (ha : 0 < a) :
    -(singleCoeffA₁ a g : ℂ) + (singleCoeffA₂ a g : ℂ) * Complex.I =
      (2 * a * g : ℝ) * Complex.exp (2 * Real.pi * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a)) :=
  singleCoeff_complex_eq_of_ne_zero ha.ne' g
/-- Under `singleImagPressureCond`, the coefficient `A₂` unconditionally equals `μ`. -/
theorem singleCoeffA₂_eq_mu_of_imCond {a μ g : ℝ} (ha : 0 < a)
    (h : singleImagPressureCond a μ g) : singleCoeffA₂ a g = μ := by
  have hcond : 2 * a * g * -Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) =
      μ * spiralDenomD a := by rw [spiralDenomD_eq_neg_cos_exp]; linarith [h.symm]
  rw [singleCoeffA₂_def, two_pi_im_paramA, Real.sin_neg, hcond,
    mul_div_cancel_right₀ μ (spiralDenomD_pos ha).ne']
/-- Under `singleImagPressureCond` and `sin(4π a^2 / (1 + a^2)) ≠ 0`, `A₁ = μ * C_a`. -/
theorem singleCoeffA₁_eq_mu_mul_C_of_imCond {a μ g : ℝ} (ha : 0 < a)
    (hsin : Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0)
    (h : singleImagPressureCond a μ g) : singleCoeffA₁ a g = μ * spiralConstC a := by
  dsimp [singleImagPressureCond] at h
  have hcond : 2 * a * g * Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) =
      -μ * spiralDenomD a := by rw [spiralDenomD_eq_neg_cos_exp]; linarith [h]
  rw [singleCoeffA₁_def, spiralConstC_def, two_pi_re_paramA, two_pi_im_paramA, Real.cos_neg]
  apply mul_right_cancel₀ hsin
  calc _ = (2 * a * g * Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2))) *
          (Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) -
            Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2))) / spiralDenomD a := by ring
    _ = _ := by rw [hcond]; field_simp [(spiralDenomD_pos ha).ne', hsin]; ring

/-- Non-singular explicit strip velocity field `w̃(z)` defined for all `a, g : ℝ`. -/
def singleStripVelNonSing (a g : ℝ) (z : ℂ) : ℂ :=
  ⟨(singleCoeffA₁ a g * Real.sin (2 * a * z.re) + singleCoeffA₂ a g * Real.cos (2 * a * z.re)) *
      Real.exp (2 * a * z.im),
    (singleCoeffA₂ a g * Real.sin (2 * a * z.re) - singleCoeffA₁ a g * Real.cos (2 * a * z.re)) *
      Real.exp (2 * a * z.im)⟩
/-- Real part of `singleStripVelNonSing`. -/
@[simp] theorem singleStripVelNonSing_re (a g : ℝ) (z : ℂ) : (singleStripVelNonSing a g z).re =
    (singleCoeffA₁ a g * Real.sin (2 * a * z.re) + singleCoeffA₂ a g * Real.cos (2 * a * z.re)) *
      Real.exp (2 * a * z.im) := rfl
/-- Imaginary part of `singleStripVelNonSing`. -/
@[simp] theorem singleStripVelNonSing_im (a g : ℝ) (z : ℂ) : (singleStripVelNonSing a g z).im =
    (singleCoeffA₂ a g * Real.sin (2 * a * z.re) - singleCoeffA₁ a g * Real.cos (2 * a * z.re)) *
      Real.exp (2 * a * z.im) := rfl
/-- Trigonometric strip velocity field expressed using `spiralConstC`. -/
def singleStripVelC (a μ : ℝ) (z : ℂ) : ℂ :=
  ⟨μ * (spiralConstC a * Real.sin (2 * a * z.re) + Real.cos (2 * a * z.re)) *
      Real.exp (2 * a * z.im),
    μ * (Real.sin (2 * a * z.re) - spiralConstC a * Real.cos (2 * a * z.re)) *
      Real.exp (2 * a * z.im)⟩
/-- Real part of `singleStripVelC`. -/
@[simp] theorem singleStripVelC_re (a μ : ℝ) (z : ℂ) : (singleStripVelC a μ z).re =
    μ * (spiralConstC a * Real.sin (2 * a * z.re) + Real.cos (2 * a * z.re)) *
      Real.exp (2 * a * z.im) := rfl
/-- Imaginary part of `singleStripVelC`. -/
@[simp] theorem singleStripVelC_im (a μ : ℝ) (z : ℂ) : (singleStripVelC a μ z).im =
    μ * (Real.sin (2 * a * z.re) - spiralConstC a * Real.cos (2 * a * z.re)) *
      Real.exp (2 * a * z.im) := rfl
/-- Non-singular strip complex potential `Φ̃(z) = g exp(2π A)/(1 - exp(2π A)) * exp(-2 a i z)`. -/
def singleStripPotential (a g : ℝ) (z : ℂ) : ℂ :=
  (g : ℂ) * Complex.exp (2 * Real.pi * spiralParamA a) /
    (1 - Complex.exp (2 * Real.pi * spiralParamA a)) * Complex.exp (-2 * (a : ℂ) * Complex.I * z)
/-- Strip complex potential expressed via `μ` and `sin(4π a^2 / (1 + a^2))`. -/
def singleStripPotentialC (a μ : ℝ) (z : ℂ) : ℂ :=
  (μ : ℂ) / (2 * (a : ℂ)) * ((Complex.exp (-4 * Real.pi * a / (1 + a ^ 2)) -
      Complex.exp (-(4 * Real.pi * a ^ 2 / (1 + a ^ 2)) * Complex.I)) /
    (Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) : ℂ)) *
    Complex.exp (-2 * (a : ℂ) * Complex.I * z)
/-- Explicit auxiliary holomorphic reflection function `h^1(z)` on the strip. -/
def explicitAuxH (a μ : ℝ) (z : ℂ) : ℂ :=
  let K : ℝ := (2 * Real.cos (4 * a ^ 2 * Real.pi / (1 + a ^ 2)) -
    Real.exp (-4 * a * Real.pi / (1 + a ^ 2)) - Real.exp (4 * a * Real.pi / (1 + a ^ 2))) /
    Real.sin (4 * a ^ 2 * Real.pi / (1 + a ^ 2))
  ⟨μ * (K * Real.sin (2 * a * z.re) + 2 * Real.cos (2 * a * z.re)) * Real.exp (2 * a * z.im),
    μ * (K * Real.cos (2 * a * z.re) - 2 * Real.sin (2 * a * z.re)) * Real.exp (2 * a * z.im)⟩

private lemma conj_singleStripVelNonSing_eq (a g : ℝ) (z : ℂ) :
    starRingEnd ℂ (singleStripVelNonSing a g z) =
      ((singleCoeffA₂ a g : ℂ) + (singleCoeffA₁ a g : ℂ) * Complex.I) *
        Complex.exp (-2 * (a : ℂ) * Complex.I * z) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
    Real.cos_neg, Real.sin_neg] <;> ring
/-- Prefactor derivative identity relating `singleStripPotential` to `A₂ + i A₁`. -/
theorem singleCoeff_prefactor_mul_neg_two_a_I (a g : ℝ) :
    ((g : ℂ) * Complex.exp (2 * Real.pi * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a))) * (-2 * (a : ℂ) * Complex.I) =
      (singleCoeffA₂ a g : ℂ) + (singleCoeffA₁ a g : ℂ) * Complex.I := by
  by_cases ha : a = 0
  · subst ha; simp [singleCoeffA₁, singleCoeffA₂]
  · calc _ = (-Complex.I) * ((2 * a * g : ℝ) * Complex.exp (2 * Real.pi * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a))) := by push_cast; ring
      _ = (-Complex.I) * (-(singleCoeffA₁ a g : ℂ) + (singleCoeffA₂ a g : ℂ) * Complex.I) := by
          rw [← singleCoeff_complex_eq_of_ne_zero ha g]
      _ = _ := by ring_nf; simp
private lemma conj_singleStripVelNonSing_eq_mul_potential (a g : ℝ) (z : ℂ) :
    starRingEnd ℂ (singleStripVelNonSing a g z) =
      (-2 * (a : ℂ) * Complex.I) * singleStripPotential a g z := by
  rw [conj_singleStripVelNonSing_eq, ← singleCoeff_prefactor_mul_neg_two_a_I,
    singleStripPotential]; ring
/-- Complex derivative of `singleStripPotential a g` is `conj (singleStripVelNonSing a g z)`. -/
theorem hasDerivAt_singleStripPotential (a g : ℝ) (z : ℂ) :
    HasDerivAt (singleStripPotential a g) (starRingEnd ℂ (singleStripVelNonSing a g z)) z := by
  have hcexp : HasDerivAt (fun y : ℂ ↦ Complex.exp (-2 * (a : ℂ) * Complex.I * y))
      (Complex.exp (-2 * (a : ℂ) * Complex.I * z) * (-2 * (a : ℂ) * Complex.I)) z := by
    simpa using ((hasDerivAt_id z).const_mul (-2 * (a : ℂ) * Complex.I)).cexp
  exact (hcexp.const_mul ((g : ℂ) * Complex.exp (2 * Real.pi * spiralParamA a) /
    (1 - Complex.exp (2 * Real.pi * spiralParamA a)))).congr_deriv
    (by rw [conj_singleStripVelNonSing_eq, ← singleCoeff_prefactor_mul_neg_two_a_I]; ring)
/-- The conjugate velocity `starRingEnd ℂ ∘ singleStripVelNonSing a g` is entire on `ℂ`. -/
theorem differentiable_conj_singleStripVelNonSing (a g : ℝ) :
    Differentiable ℂ (starRingEnd ℂ ∘ singleStripVelNonSing a g) := by
  rw [show (starRingEnd ℂ ∘ singleStripVelNonSing a g) =
      fun z ↦ ((singleCoeffA₂ a g : ℂ) + (singleCoeffA₁ a g : ℂ) * Complex.I) *
        Complex.exp (-2 * (a : ℂ) * Complex.I * z) from
      funext (conj_singleStripVelNonSing_eq a g)]
  exact ((differentiable_id.const_mul (-2 * (a : ℂ) * Complex.I)).cexp).const_mul _

private lemma rect_re_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧
    ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
private lemma line_re_im (a c y : ℝ) :
    (-(a : ℂ) * (c : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I).re = -a * c / (1 + a ^ 2) ∧
      (-(a : ℂ) * (c : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I).im = y := by
  simpa only [show -(a : ℂ) * (c : ℂ) / (1 + (a : ℂ) ^ 2) = ((-a * c / (1 + a ^ 2) : ℝ) : ℂ) by
    push_cast; rfl] using rect_re_im (-a * c / (1 + a ^ 2)) y

/-- Boundary real-part conditions hold unconditionally for `singleStripVelNonSing`. -/
theorem singleStripVelNonSing_re_boundary {a μ g : ℝ} (ha : 0 < a)
    (h : singleImagPressureCond a μ g) (y : ℝ) :
    (singleStripVelNonSing a g (y * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (singleStripVelNonSing a g (-2 * Real.pi * a / (1 + a ^ 2) + y * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))) := by
  have hA2 := singleCoeffA₂_eq_mu_of_imCond ha h; refine ⟨by simp [hA2], ?_⟩
  have hcomb : singleCoeffA₁ a g * Real.sin (2 * Real.pi * (spiralParamA a).im) +
      singleCoeffA₂ a g * Real.cos (2 * Real.pi * (spiralParamA a).im) =
      singleCoeffA₂ a g * Real.exp (2 * Real.pi * (spiralParamA a).re) := by
    rw [singleCoeffA₁_def, singleCoeffA₂_def]; field_simp [(spiralDenomD_pos ha).ne']; ring
  rw [show (-2 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I) =
      -(a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I by
        push_cast; ring, singleStripVelNonSing_re, (line_re_im a (2 * Real.pi) y).1,
    (line_re_im a (2 * Real.pi) y).2,
    show 2 * a * (-a * (2 * Real.pi) / (1 + a ^ 2)) = 2 * Real.pi * (spiralParamA a).im by
      rw [spiralParamA_im]; ring, hcomb, hA2, mul_assoc, ← Real.exp_add, spiralParamA_re]
  congr 2; ring

/-- Tangential-jump identity relating `singleCoeffA₁` and `singleCoeffA₂` to `2 a g`. -/
theorem singleCoeff_jump_identity (a g : ℝ) :
    (singleCoeffA₂ a g * Real.sin (2 * Real.pi * (spiralParamA a).im) -
          singleCoeffA₁ a g * Real.cos (2 * Real.pi * (spiralParamA a).im)) *
        Real.exp (-2 * Real.pi * (spiralParamA a).re) + singleCoeffA₁ a g = 2 * a * g := by
  by_cases ha : a = 0
  · subst ha; simp [singleCoeffA₁, singleCoeffA₂]
  · have hD : spiralDenomD a ≠ 0 := (spiralDenomD_pos_of_ne_zero ha).ne'
    have hexp0 : Real.exp (2 * Real.pi * (spiralParamA a).re) *
        Real.exp (-2 * Real.pi * (spiralParamA a).re) = 1 := by rw [← Real.exp_add]; simp
    rw [singleCoeffA₁_def, singleCoeffA₂_def]; field_simp [hD]
    rw [spiralDenomD_def,
      show -(2 * Real.pi * (spiralParamA a).re) = -2 * Real.pi * (spiralParamA a).re by ring]
    linear_combination Real.exp (-2 * Real.pi * (spiralParamA a).re) * g *
      (Real.sin_sq_add_cos_sq (2 * Real.pi * (spiralParamA a).im)) -
      Real.cos (2 * Real.pi * (spiralParamA a).im) * g * hexp0
/-- The imaginary-part jump across the strip holds identically for all `a`, `g`, and `y`. -/
theorem singleStripVelNonSing_im_jump (a g y : ℝ) :
    (singleStripVelNonSing a g
        (-2 * Real.pi * a / (1 + a ^ 2) + (y + 2 * Real.pi / (1 + a ^ 2)) * Complex.I)).im -
      (singleStripVelNonSing a g (y * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y) := by
  rw [show (-2 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) +
      ((y : ℂ) + 2 * (Real.pi : ℂ) / (1 + (a : ℂ) ^ 2)) * Complex.I) =
      -(a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) / (1 + (a : ℂ) ^ 2) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (y : ℂ) * Complex.I = (0 : ℝ) + (y : ℂ) * Complex.I by simp,
    singleStripVelNonSing_im, singleStripVelNonSing_im,
    (line_re_im a (2 * Real.pi) _).1, (line_re_im a (2 * Real.pi) _).2,
    (rect_re_im 0 y).1, (rect_re_im 0 y).2, mul_zero, Real.sin_zero, Real.cos_zero,
    mul_zero, zero_sub, mul_one,
    show 2 * a * (-a * (2 * Real.pi) / (1 + a ^ 2)) = 2 * Real.pi * (spiralParamA a).im by
      rw [spiralParamA_im]; ring,
    show Real.exp (2 * a * (y + 2 * Real.pi / (1 + a ^ 2))) =
      Real.exp (2 * a * y) * Real.exp (-2 * Real.pi * (spiralParamA a).re) by
        rw [← Real.exp_add, spiralParamA_re]; congr 1; ring]
  linear_combination Real.exp (2 * a * y) * singleCoeff_jump_identity a g

private lemma norm_trig_comb (A₁ A₂ r φ : ℝ) :
    ‖(⟨Real.exp r * (A₁ * Real.sin φ + A₂ * Real.cos φ),
        Real.exp r * (A₂ * Real.sin φ - A₁ * Real.cos φ)⟩ : ℂ)‖ =
      Real.sqrt (A₁ ^ 2 + A₂ ^ 2) * Real.exp r := by
  have hsq : ‖(⟨Real.exp r * (A₁ * Real.sin φ + A₂ * Real.cos φ),
        Real.exp r * (A₂ * Real.sin φ - A₁ * Real.cos φ)⟩ : ℂ)‖ ^ 2 =
      (Real.sqrt (A₁ ^ 2 + A₂ ^ 2) * Real.exp r) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
    linear_combination (A₁ ^ 2 + A₂ ^ 2) * Real.exp r ^ 2 * (Real.sin_sq_add_cos_sq φ)
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp hsq
/-- Exact norm formula for `singleStripVelNonSing`. -/
theorem norm_singleStripVelNonSing (a g : ℝ) (z : ℂ) : ‖singleStripVelNonSing a g z‖ =
    Real.sqrt (singleCoeffA₁ a g ^ 2 + singleCoeffA₂ a g ^ 2) * Real.exp (2 * a * z.im) := by
  convert norm_trig_comb (singleCoeffA₁ a g) (singleCoeffA₂ a g) (2 * a * z.im) (2 * a * z.re)
    using 2; apply Complex.ext <;> simp <;> ring
/-- Uniform exponential decay bound `‖singleStripVelNonSing a g (x + y i)‖ ≤ C * exp(2 a y)`. -/
theorem singleStripVelNonSing_decay_uniform (a g : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y : ℝ, ‖singleStripVelNonSing a g (x + y * Complex.I)‖ ≤ C * Real.exp (2 * a * y) :=
  ⟨Real.sqrt (singleCoeffA₁ a g ^ 2 + singleCoeffA₂ a g ^ 2), Real.sqrt_nonneg _, fun x y ↦ by
    rw [norm_singleStripVelNonSing, (rect_re_im x y).2]⟩
/-- On `sin(4π a^2 / (1 + a^2)) ≠ 0`, `singleStripVelNonSing` equals `singleStripVelC`. -/
theorem singleStripVelNonSing_eq_singleStripVelC {a μ g : ℝ} (ha : 0 < a)
    (hsin : Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0)
    (h : singleImagPressureCond a μ g) (z : ℂ) :
    singleStripVelNonSing a g z = singleStripVelC a μ z := by
  have hA1 := singleCoeffA₁_eq_mu_mul_C_of_imCond ha hsin h
  have hA2 := singleCoeffA₂_eq_mu_of_imCond ha h
  apply Complex.ext <;> simp [hA1, hA2] <;> ring
/-- On `sin(4π a^2 / (1 + a^2)) ≠ 0`, `singleStripPotential` equals `singleStripPotentialC`. -/
theorem singleStripPotential_eq_singleStripPotentialC {a μ g : ℝ} (ha : 0 < a)
    (hsin : Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0)
    (h : singleImagPressureCond a μ g) (z : ℂ) :
    singleStripPotential a g z = singleStripPotentialC a μ z := by
  set θ : ℝ := 4 * Real.pi * a ^ 2 / (1 + a ^ 2); set β : ℝ := -4 * Real.pi * a / (1 + a ^ 2)
  have hpref : (g : ℂ) * Complex.exp (2 * Real.pi * spiralParamA a) /
      (1 - Complex.exp (2 * Real.pi * spiralParamA a)) =
      (-(singleCoeffA₁ a g : ℂ) + (singleCoeffA₂ a g : ℂ) * Complex.I) / (2 * (a : ℂ)) := by
    rw [singleCoeff_complex_eq ha]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  have hsin_c' : Complex.sin (θ : ℂ) ≠ 0 := by exact_mod_cast hsin
  have hC : -(singleCoeffA₁ a g : ℂ) + (singleCoeffA₂ a g : ℂ) * Complex.I =
      (μ : ℂ) * ((Complex.exp (β : ℂ) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) /
        (Real.sin θ : ℂ)) := by
    rw [exp_ofReal_mul_I_real, Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp,
      singleCoeffA₁_eq_mu_mul_C_of_imCond ha hsin h, singleCoeffA₂_eq_mu_of_imCond ha h,
      spiralConstC_def, show 4 * Real.pi * a ^ 2 / (1 + a ^ 2) = θ from rfl,
      show -4 * Real.pi * a / (1 + a ^ 2) = β from rfl]; push_cast; field_simp [hsin_c']; ring
  rw [singleStripPotential, singleStripPotentialC, hpref,
    show -4 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) = (β : ℂ) by dsimp [β]; push_cast; ring,
    show -(4 * (Real.pi : ℂ) * (a : ℂ) ^ 2 / (1 + (a : ℂ) ^ 2)) * Complex.I =
      ((-θ : ℝ) : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
    show (Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) : ℂ) = (Real.sin θ : ℂ) from rfl, hC]; ring

/-- Reflection identity
`(w̃_C(z))* + w̃_C(-z* - 2πa/(1+a^2) + 2πi/(1+a^2)) = explicitAuxH a μ z`. -/
theorem singleStripVelC_reflection_eq_explicitAuxH {a μ : ℝ}
    (hsin : Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0) (z : ℂ) :
    starRingEnd ℂ (singleStripVelC a μ z) + singleStripVelC a μ (-starRingEnd ℂ z -
        2 * Real.pi * a / (1 + a ^ 2) + (2 * Real.pi / (1 + a ^ 2)) * Complex.I) =
      explicitAuxH a μ z := by
  set θ : ℝ := 4 * Real.pi * a ^ 2 / (1 + a ^ 2); set β : ℝ := 4 * Real.pi * a / (1 + a ^ 2)
  have hsplit : -starRingEnd ℂ z - 2 * Real.pi * a / (1 + a ^ 2) +
      (2 * Real.pi / (1 + a ^ 2)) * Complex.I =
      ((-z.re - 2 * Real.pi * a / (1 + a ^ 2) : ℝ) : ℂ) +
        ((z.im + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [show (1 + (a : ℂ) ^ 2) = ((1 + a ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show (2 * (Real.pi : ℂ) * (a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) by push_cast; rfl,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    apply Complex.ext; · simp
    · simp; ring
  have hexp0 : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      singleStripVelC_re, singleStripVelC_im, hsplit, (rect_re_im _ _).1, (rect_re_im _ _).2,
      show 2 * a * (-z.re - 2 * Real.pi * a / (1 + a ^ 2)) = -(2 * a * z.re + θ) by
        dsimp [θ]; ring,
      show 2 * a * (z.im + 2 * Real.pi / (1 + a ^ 2)) = 2 * a * z.im + β by dsimp [β]; ring,
      Real.sin_neg, Real.cos_neg, Real.exp_add, spiralConstC_def, Real.sin_add, Real.cos_add] <;>
    dsimp [explicitAuxH] <;>
    rw [show 4 * a ^ 2 * Real.pi / (1 + a ^ 2) = θ by dsimp [θ]; ring,
      show 4 * a * Real.pi / (1 + a ^ 2) = β by dsimp [β]; ring,
      show -4 * a * Real.pi / (1 + a ^ 2) = -β by dsimp [β]; ring,
      show -4 * Real.pi * a / (1 + a ^ 2) = -β by dsimp [β]; ring,
      show 4 * Real.pi * a ^ 2 / (1 + a ^ 2) = θ from rfl] <;> field_simp [hsin]
  · linear_combination -μ * Real.exp β * Real.sin (2 * a * z.re) * (Real.sin_sq_add_cos_sq θ) +
      μ * (Real.sin θ * Real.cos (2 * a * z.re) + Real.cos θ * Real.sin (2 * a * z.re)) * hexp0
  · linear_combination -μ * Real.exp β * Real.cos (2 * a * z.re) * (Real.sin_sq_add_cos_sq θ) +
      μ * (Real.cos θ * Real.cos (2 * a * z.re) - Real.sin θ * Real.sin (2 * a * z.re)) * hexp0

/-- Boundary value of `explicitAuxH a μ` on `i ℝ` under `singleImagPressureCond`. -/
theorem explicitAuxH_boundary {a μ g : ℝ}
    (hsin : Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0)
    (h : singleImagPressureCond a μ g) (y : ℝ) : explicitAuxH a μ (y * Complex.I) =
      (2 * μ * Real.exp (2 * a * y) : ℝ) +
        (2 * a * g * Real.exp (2 * a * y) : ℝ) * Complex.I := by
  have him : (y * Complex.I).im = y := by simp
  have hre : (y * Complex.I).re = 0 := by simp
  have hsin' : Real.sin (4 * a ^ 2 * Real.pi / (1 + a ^ 2)) ≠ 0 := by
    rwa [show 4 * a ^ 2 * Real.pi / (1 + a ^ 2) = 4 * Real.pi * a ^ 2 / (1 + a ^ 2) by ring]
  have h' := h; dsimp [singleImagPressureCond] at h'
  rw [show 4 * Real.pi * a ^ 2 / (1 + a ^ 2) = 4 * a ^ 2 * Real.pi / (1 + a ^ 2) by ring,
    show -4 * Real.pi * a / (1 + a ^ 2) = -4 * a * Real.pi / (1 + a ^ 2) by ring,
    show 4 * Real.pi * a / (1 + a ^ 2) = 4 * a * Real.pi / (1 + a ^ 2) by ring] at h'
  have hcond : μ * ((2 * Real.cos (4 * a ^ 2 * Real.pi / (1 + a ^ 2)) -
      Real.exp (-4 * a * Real.pi / (1 + a ^ 2)) - Real.exp (4 * a * Real.pi / (1 + a ^ 2))) /
      Real.sin (4 * a ^ 2 * Real.pi / (1 + a ^ 2))) = 2 * a * g := by
    rw [mul_div_assoc', div_eq_iff hsin']; linarith [h']
  apply Complex.ext <;> simp only [explicitAuxH, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, hre, him, mul_zero, Real.sin_zero, Real.cos_zero]
  · ring
  · linear_combination Real.exp (2 * a * y) * hcond
/-- Strip inverse coordinate expression `f⁻¹(r e^{iθ})` for winding index `j`. -/
def singleStripInvParam (a r θ : ℝ) (j : ℤ) : ℂ :=
  ((Real.log r - a * θ + 2 * a * Real.pi * ((j : ℝ) - 1)) / (1 + a ^ 2) : ℝ) +
    (((θ + a * Real.log r - 2 * Real.pi * ((j : ℝ) - 1)) / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I
/-- `spiralToStripMap a z` equals `singleStripInvParam` at `‖z‖`, `arg z`, and winding index. -/
theorem spiralToStripMap_eq_singleStripInvParam (a : ℝ) (z : ℂ) : spiralToStripMap a z =
    singleStripInvParam a ‖z‖ (Complex.arg z) (singleWindingIndex a ‖z‖ (Complex.arg z)) := by
  rw [spiralToStripMap_def, singleStripInvParam]; congr 1; congr 1; ring
/-- Polar-form identity `spiralToStripMap a (r * exp(i θ)) = singleStripInvParam a r θ J`. -/
theorem spiralToStripMap_polar_eq_singleStripInvParam (a : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    spiralToStripMap a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      singleStripInvParam a r θ (singleWindingIndex a r θ) := by
  rw [spiralToStripMap_polar a hr θ, singleStripInvParam]; congr 1; congr 1; ring
/-- Algebraic transformation of `-2 a i f⁻¹(r e^{iθ})` in terms of `A = -2 a i / (a + i)`. -/
theorem singleStripInvParam_eq_inv_form (a r θ : ℝ) (j : ℤ) :
    -2 * (a : ℂ) * Complex.I * singleStripInvParam a r θ j = Complex.I * spiralParamA a *
        ((Real.log r : ℂ) + ((θ - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) -
      2 * Real.pi * spiralParamA a := by
  have h1 : (1 + (a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1 + a ^ 2).ne'
  apply mul_right_cancel₀ (spiralParamA_add_I_ne_zero a)
  calc -2 * (a : ℂ) * Complex.I * singleStripInvParam a r θ j * ((a : ℂ) + Complex.I)
      = Complex.I * (spiralParamA a * ((a : ℂ) + Complex.I)) *
          ((Real.log r : ℂ) + ((θ - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) -
        2 * (Real.pi : ℂ) * (spiralParamA a * ((a : ℂ) + Complex.I)) := by
        rw [spiralParamA_mul_add_I, singleStripInvParam]; push_cast; field_simp [h1]
        ring_nf; simp; ring
    _ = _ := by ring
/-- Pullback of `singleStripPotential` along `singleStripInvParam` equals the CKO factor. -/
theorem singleStripPotential_eq_ckoSingleFactor (a g r θ : ℝ) (j : ℤ) :
    singleStripPotential a g (singleStripInvParam a r θ j) =
      (g : ℂ) / (1 - Complex.exp (2 * Real.pi * spiralParamA a)) * Complex.exp
        (Complex.I * spiralParamA a *
          ((Real.log r : ℂ) + ((θ - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  rw [singleStripPotential, singleStripInvParam_eq_inv_form]
  set E : ℂ := Complex.I * spiralParamA a *
    ((Real.log r : ℂ) + ((θ - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I)
  calc _ = (g : ℂ) / (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
          (Complex.exp (2 * Real.pi * spiralParamA a) *
            Complex.exp (E - 2 * Real.pi * spiralParamA a)) := by ring
    _ = _ := by rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * spiralParamA a +
        (E - 2 * Real.pi * spiralParamA a) = E by ring]
/-- Algebraic identity expressing `exp(2π A) / (1 - exp(2π A))` in real/imaginary form. -/
theorem exp_two_pi_paramA_div_one_sub {a : ℝ} (ha : 0 < a) :
    Complex.exp (2 * Real.pi * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a)) =
      (Complex.exp (-4 * Real.pi * a / (1 + a ^ 2)) -
          Complex.exp (-(4 * Real.pi * a ^ 2 / (1 + a ^ 2)) * Complex.I)) /
        ((2 * Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) -
            Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) -
            Real.exp (4 * Real.pi * a / (1 + a ^ 2)) : ℝ) : ℂ) := by
  set θ : ℝ := 4 * Real.pi * a ^ 2 / (1 + a ^ 2); set β : ℝ := -4 * Real.pi * a / (1 + a ^ 2)
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hdiv : Complex.exp (2 * Real.pi * spiralParamA a) /
      (1 - Complex.exp (2 * Real.pi * spiralParamA a)) =
      (-(singleCoeffA₁ a 1 : ℂ) + (singleCoeffA₂ a 1 : ℂ) * Complex.I) / (2 * (a : ℂ)) := by
    rw [singleCoeff_complex_eq ha (g := 1)]; push_cast; field_simp [ha_c]
  have hDeq := spiralDenomD_eq_neg_cos_exp a
  have hden_ne : (2 * Real.cos θ - Real.exp β - Real.exp (-β)) ≠ 0 := fun hz ↦ by
    rw [show 4 * Real.pi * a / (1 + a ^ 2) = -β by dsimp [β]; ring, hz, neg_zero] at hDeq
    linarith [spiralDenomD_pos ha]
  rw [hdiv, singleCoeffA₁_def, singleCoeffA₂_def, two_pi_re_paramA, two_pi_im_paramA,
    Real.cos_neg, Real.sin_neg, hDeq,
    show -(4 * (Real.pi : ℂ) * (a : ℂ) ^ 2 / (1 + (a : ℂ) ^ 2)) * Complex.I =
      ((-θ : ℝ) : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
    exp_ofReal_mul_I_real, Real.cos_neg, Real.sin_neg,
    show -4 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) = (β : ℂ) by dsimp [β]; push_cast; ring,
    ← Complex.ofReal_exp, show (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) = θ from rfl,
    show (-4 * Real.pi * a / (1 + a ^ 2)) = β from rfl,
    show (4 * Real.pi * a / (1 + a ^ 2)) = -β by dsimp [β]; ring]
  field_simp [ha_c, Complex.ofReal_ne_zero.mpr hden_ne]; push_cast; ring
/-- Algebraic prefactor identity linking `singleStripPotentialC` and the CKO prefactor. -/
theorem singlePotentialC_prefactor_eq {a μ g : ℝ} (ha : 0 < a)
    (hsin : Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0)
    (h : singleImagPressureCond a μ g) :
    (μ : ℂ) / (2 * (a : ℂ)) * ((Complex.exp (-4 * Real.pi * a / (1 + a ^ 2)) -
          Complex.exp (-(4 * Real.pi * a ^ 2 / (1 + a ^ 2)) * Complex.I)) /
        (Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) : ℂ)) *
        Complex.exp (-2 * Real.pi * spiralParamA a) =
      (g : ℂ) / (1 - Complex.exp (2 * Real.pi * spiralParamA a)) := by
  have h0 := (singleStripPotential_eq_singleStripPotentialC ha hsin h 0).symm
  simp only [singleStripPotential, singleStripPotentialC, mul_zero, Complex.exp_zero, mul_one]
    at h0; rw [h0]
  calc _ = (g : ℂ) / (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
          (Complex.exp (2 * Real.pi * spiralParamA a) *
            Complex.exp (-2 * Real.pi * spiralParamA a)) := by ring
    _ = _ := by
        rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * spiralParamA a +
          -2 * (Real.pi : ℂ) * spiralParamA a = 0 by ring, Complex.exp_zero, mul_one]
/-- Pullback of `singleStripPotentialC` along `singleStripInvParam` equals the CKO factor. -/
theorem singleStripPotentialC_eq_ckoSingleFactor {a μ g : ℝ} (ha : 0 < a)
    (hsin : Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0)
    (h : singleImagPressureCond a μ g) (r θ : ℝ) (j : ℤ) :
    singleStripPotentialC a μ (singleStripInvParam a r θ j) =
      (g : ℂ) / (1 - Complex.exp (2 * Real.pi * spiralParamA a)) * Complex.exp
        (Complex.I * spiralParamA a *
          ((Real.log r : ℂ) + ((θ - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  rw [← singleStripPotential_eq_singleStripPotentialC ha hsin h,
    singleStripPotential_eq_ckoSingleFactor]
/-- Polar formula for the CKO single-spiral complex potential at radius `r` and angle `θ`. -/
def ckoSinglePotentialPolar (a g r θ : ℝ) : ℂ :=
  (g : ℂ) / (1 - Complex.exp (2 * Real.pi * spiralParamA a)) * Complex.exp
    (Complex.I * spiralParamA a * ((Real.log r : ℂ) +
      ((θ - 2 * Real.pi * (singleWindingIndex a r θ : ℝ) : ℝ) : ℂ) * Complex.I))
/-- Polar formula for the CKO single-spiral velocity profile at radius `r` and angle `θ`. -/
def ckoSingleVelocityPolar (a g r θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * ((2 * a * g : ℝ) / ((r : ℂ) * ((a : ℂ) - Complex.I))) *
    starRingEnd ℂ ((r : ℂ) ^ ((2 * (a : ℂ)) / ((a : ℂ) + Complex.I)) *
      Complex.exp (-spiralParamA a * (θ : ℂ)) *
      (Complex.exp (2 * Real.pi * (singleWindingIndex a r θ : ℂ) * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a))))
/-- Spiral-frame CKO single-spiral complex potential `Φ(z)` on `ℂ` (with `Φ(0) = 0`). -/
def ckoSinglePotential (a g : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ckoSinglePotentialPolar a g ‖z‖ (Complex.arg z)
/-- Value of `ckoSinglePotential` at the origin `0`. -/
@[simp] theorem ckoSinglePotential_zero (a g : ℝ) : ckoSinglePotential a g 0 = 0 := by
  simp [ckoSinglePotential]
/-- Spiral-frame CKO single-spiral velocity field `w(z)` on `ℂ`. -/
def ckoSingleVelocity (a g : ℝ) (z : ℂ) : ℂ := ckoSingleVelocityPolar a g ‖z‖ (Complex.arg z)
/-- Value of `ckoSingleVelocity` at the origin `0`. -/
@[simp] theorem ckoSingleVelocity_zero (a g : ℝ) : ckoSingleVelocity a g 0 = 0 := by
  simp [ckoSingleVelocity, ckoSingleVelocityPolar]
/-- Norm and `2π`-angle shift identity for `z = r * exp(i θ)` with `0 < r`. -/
theorem polar_norm_and_arg_shift {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖z‖ = r ∧ ∃ k : ℤ, Complex.arg z = θ + 2 * Real.pi * (k : ℝ) := by
  intro z
  have hnorm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rcases Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
      (calc (r : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)
          = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by rw [hnorm]
        _ = z := Complex.norm_mul_exp_arg_mul_I z)) with ⟨k, hk⟩
  refine ⟨hnorm, k, ?_⟩; have hk' := congrArg Complex.im hk
  rw [show (θ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) =
    ((θ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hk'
  simpa using hk'
/-- Polar-angle invariance of `ckoSinglePotential` for `0 < r` and `θ : ℝ`. -/
theorem ckoSinglePotential_polar (a g : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ckoSinglePotential a g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ckoSinglePotentialPolar a g r θ := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  rcases polar_norm_and_arg_shift hr θ with ⟨hnorm, k, harg⟩
  rw [ckoSinglePotential, ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne,
    ckoSinglePotentialPolar, ckoSinglePotentialPolar, hnorm, harg,
    singleWindingIndex_add_two_pi_mul_int]
  congr 3; congr 1; congr 1; congr 1; push_cast; ring
/-- Polar-angle invariance of `ckoSingleVelocity` for `0 < r` and `θ : ℝ`. -/
theorem ckoSingleVelocity_polar (a g : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ckoSingleVelocity a g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ckoSingleVelocityPolar a g r θ := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  rcases polar_norm_and_arg_shift hr θ with ⟨hnorm, k, harg⟩
  have hexp_arg : Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [harg, show ((θ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp_inner : Complex.exp (-spiralParamA a * (Complex.arg z : ℂ)) *
        (Complex.exp (2 * Real.pi * (singleWindingIndex a ‖z‖ (Complex.arg z) : ℂ) *
            spiralParamA a) / (1 - Complex.exp (2 * Real.pi * spiralParamA a))) =
      Complex.exp (-spiralParamA a * (θ : ℂ)) *
        (Complex.exp (2 * Real.pi * (singleWindingIndex a r θ : ℂ) * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a))) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← Complex.exp_add, ← Complex.exp_add, hnorm, harg,
      singleWindingIndex_add_two_pi_mul_int]; congr 2; push_cast; ring
  rw [ckoSingleVelocity, ckoSingleVelocityPolar, ckoSingleVelocityPolar,
    mul_assoc ((‖z‖ : ℂ) ^ _), hexp_inner, hnorm, hexp_arg, ← mul_assoc ((r : ℂ) ^ _)]
/-- Algebraic identity rewriting the `cpow`-exponential factor of CKO velocity for `0 < r`. -/
theorem cpow_mul_exp_spiralParamA_eq {a r : ℝ} (hr : 0 < r) (θₗ φ : ℝ) (j : ℤ) :
    (r : ℂ) ^ ((2 * (a : ℂ)) / ((a : ℂ) + Complex.I)) *
        Complex.exp (spiralParamA a * ((θₗ - φ : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * (j : ℂ) * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a))) =
      Complex.exp ((θₗ : ℂ) * spiralParamA a) / (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
        Complex.exp (Complex.I * spiralParamA a *
          ((Real.log r : ℂ) + ((φ - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le,
    ← I_mul_spiralParamA, ← mul_div_assoc, ← Complex.exp_add, ← Complex.exp_add,
    div_mul_eq_mul_div, ← Complex.exp_add]; congr 2; push_cast
  calc (Real.log r : ℂ) * (Complex.I * spiralParamA a) +
        spiralParamA a * ((θₗ : ℂ) - (φ : ℂ)) + 2 * Real.pi * (j : ℂ) * spiralParamA a
      = (θₗ : ℂ) * spiralParamA a + Complex.I * spiralParamA a * (Real.log r : ℂ) +
          (Complex.I * Complex.I) * spiralParamA a * ((φ : ℂ) - 2 * Real.pi * (j : ℂ)) := by
          simp; ring
    _ = _ := by ring
private lemma conj_ckoSingleVelocityPolar_eq (a g : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    starRingEnd ℂ (ckoSingleVelocityPolar a g r θ) = (-2 * (a : ℂ) * Complex.I) *
        (((1 - (a : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))⁻¹) *
        ckoSinglePotentialPolar a g r θ := by
  have hinner := cpow_mul_exp_spiralParamA_eq (a := a) hr 0 θ (singleWindingIndex a r θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_div, zero_sub,
    Complex.ofReal_neg, mul_neg] at hinner
  have hg_pot : (g : ℂ) * ((r : ℂ) ^ ((2 * (a : ℂ)) / ((a : ℂ) + Complex.I)) *
        Complex.exp (-spiralParamA a * (θ : ℂ)) *
        (Complex.exp (2 * Real.pi * (singleWindingIndex a r θ : ℂ) * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a)))) =
      ckoSinglePotentialPolar a g r θ := by
    rw [show -spiralParamA a * (θ : ℂ) = -(spiralParamA a * (θ : ℂ)) by ring, hinner,
      ckoSinglePotentialPolar, div_eq_mul_inv]; ring
  have hrewrite : ckoSingleVelocityPolar a g r θ =
      Complex.exp ((θ : ℂ) * Complex.I) * ((2 * (a : ℂ)) / ((r : ℂ) * ((a : ℂ) - Complex.I))) *
        starRingEnd ℂ (ckoSinglePotentialPolar a g r θ) := by
    rw [ckoSingleVelocityPolar]; conv_rhs => rw [← hg_pot, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [hrewrite, map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    ← Complex.exp_conj, show starRingEnd ℂ ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) by simp,
    Complex.exp_neg, map_div₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_ofReal, show starRingEnd ℂ ((a : ℂ) - Complex.I) =
      Complex.I * (1 - (a : ℂ) * Complex.I) by simp; ring_nf; simp,
    show (2 * (a : ℂ)) / ((r : ℂ) * (Complex.I * (1 - (a : ℂ) * Complex.I))) =
      (-2 * (a : ℂ) * Complex.I) / ((r : ℂ) * (1 - (a : ℂ) * Complex.I)) by
        rw [div_eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
            (mul_ne_zero Complex.I_ne_zero (one_sub_mul_I_ne_zero a)))
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (one_sub_mul_I_ne_zero a))]
        ring_nf; simp; ring,
    div_eq_mul_inv, mul_inv_rev, mul_inv_rev]; ring
private lemma conj_ckoSingleVelocity_of_ne_zero (a g : ℝ) {z : ℂ} (hz : z ≠ 0) :
    starRingEnd ℂ (ckoSingleVelocity a g z) = (-2 * (a : ℂ) * Complex.I) *
      (((1 - (a : ℂ) * Complex.I) * z)⁻¹) * ckoSinglePotential a g z := by
  rw [ckoSingleVelocity, ckoSinglePotential, ite_eq_right_iff.mpr fun h ↦ absurd h hz,
    conj_ckoSingleVelocityPolar_eq a g (norm_pos_iff.mpr hz) (Complex.arg z),
    Complex.norm_mul_exp_arg_mul_I]
private lemma ckoSinglePotential_eq_pullback_of_ne_zero (a g : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ckoSinglePotential a g z = singleStripPotential a g (spiralToStripMap a z) := by
  rw [ckoSinglePotential, ite_eq_right_iff.mpr fun h ↦ absurd h hz,
    spiralToStripMap_eq_singleStripInvParam, singleStripPotential_eq_ckoSingleFactor,
    ckoSinglePotentialPolar]
/-- Pullback identity on `singleSpiralComplement a`:
`ckoSinglePotential a g z = singleStripPotential a g (spiralToStripMap a z)`. -/
theorem ckoSinglePotential_eq_pullback (a g : ℝ) {z : ℂ} (hz : z ∈ singleSpiralComplement a) :
    ckoSinglePotential a g z = singleStripPotential a g (spiralToStripMap a z) :=
  ckoSinglePotential_eq_pullback_of_ne_zero a g hz.1
private lemma pos_of_mem_singleStrip {a : ℝ} {ζ : ℂ} (hζ : ζ ∈ singleStrip a) : 0 < a := by
  rw [mem_singleStrip_iff] at hζ; have hw : 0 < spiralStripWidth a := by linarith [hζ.1, hζ.2]
  by_contra hle; rw [spiralStripWidth_def] at hw
  linarith [div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, le_of_not_gt hle] :
    2 * Real.pi * a ≤ 0) (by positivity : (0 : ℝ) ≤ 1 + a ^ 2)]
/-- Strip pullback identity on `singleStrip a`:
`ckoSinglePotential a g (stripToSpiralMap a ζ) = singleStripPotential a g ζ`. -/
theorem ckoSinglePotential_stripToSpiralMap (a g : ℝ) {ζ : ℂ} (hζ : ζ ∈ singleStrip a) :
    ckoSinglePotential a g (stripToSpiralMap a ζ) = singleStripPotential a g ζ := by
  have ha : 0 < a := pos_of_mem_singleStrip hζ
  rw [ckoSinglePotential_eq_pullback a g (stripToSpiralMap_mem_singleSpiralComplement ha hζ),
    spiralToStripMap_stripToSpiralMap ha hζ]
private lemma ckoSingleVelocity_eq_div_conj_deriv_of_ne_zero (a g : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ckoSingleVelocity a g z = singleStripVelNonSing a g (spiralToStripMap a z) /
      starRingEnd ℂ (deriv (stripToSpiralMap a) (spiralToStripMap a z)) := by
  apply (starRingEnd ℂ).injective
  rw [conj_ckoSingleVelocity_of_ne_zero a g hz, ckoSinglePotential_eq_pullback_of_ne_zero a g hz,
    map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply,
    conj_singleStripVelNonSing_eq_mul_potential, deriv_stripToSpiralMap,
    stripToSpiralMap_spiralToStripMap_of_ne_zero a hz, div_eq_mul_inv]; ring
/-- Inverse strip-velocity transform on `singleSpiralComplement a`. -/
theorem ckoSingleVelocity_eq_div_conj_deriv (a g : ℝ) {z : ℂ}
    (hz : z ∈ singleSpiralComplement a) :
    ckoSingleVelocity a g z = singleStripVelNonSing a g (spiralToStripMap a z) /
      starRingEnd ℂ (deriv (stripToSpiralMap a) (spiralToStripMap a z)) :=
  ckoSingleVelocity_eq_div_conj_deriv_of_ne_zero a g hz.1
/-- Strip-velocity transform identity on `singleStrip a`:
`ckoSingleVelocity a g (stripToSpiralMap a ζ) * conj (deriv (stripToSpiralMap a) ζ) =
singleStripVelNonSing a g ζ`. -/
theorem ckoSingleVelocity_stripToSpiralMap_mul_conj_deriv (a g : ℝ) {ζ : ℂ}
    (hζ : ζ ∈ singleStrip a) : ckoSingleVelocity a g (stripToSpiralMap a ζ) *
      starRingEnd ℂ (deriv (stripToSpiralMap a) ζ) = singleStripVelNonSing a g ζ := by
  have ha : 0 < a := pos_of_mem_singleStrip hζ
  rw [ckoSingleVelocity_eq_div_conj_deriv a g
      (stripToSpiralMap_mem_singleSpiralComplement ha hζ),
    spiralToStripMap_stripToSpiralMap ha hζ,
    div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr (deriv_stripToSpiralMap_ne_zero a ζ))]
/-- Complex potential derivative relation `Φ'(z) = (w(z))*` on `singleSpiralComplement a`. -/
theorem hasDerivAt_ckoSinglePotential {a : ℝ} (ha : 0 < a) (g : ℝ) {z : ℂ}
    (hz : z ∈ singleSpiralComplement a) :
    HasDerivAt (ckoSinglePotential a g) (starRingEnd ℂ (ckoSingleVelocity a g z)) z := by
  have hev : ckoSinglePotential a g =ᶠ[𝓝 z] (singleStripPotential a g ∘ spiralToStripMap a) := by
    filter_upwards [(isOpen_singleSpiralComplement a).mem_nhds hz] with w hw
    exact ckoSinglePotential_eq_pullback a g hw
  refine (((hasDerivAt_singleStripPotential a g (spiralToStripMap a z)).comp z
      (hasDerivAt_spiralToStripMap ha hz)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [conj_ckoSingleVelocity_of_ne_zero a g hz.1, ckoSinglePotential_eq_pullback a g hz,
    conj_singleStripVelNonSing_eq_mul_potential]; ring
/-- `ckoSingleVelocity a g` is continuous on `singleSpiralComplement a` when `0 < a`. -/
theorem continuousOn_ckoSingleVelocity {a : ℝ} (ha : 0 < a) (g : ℝ) :
    ContinuousOn (ckoSingleVelocity a g) (singleSpiralComplement a) := by
  refine ContinuousOn.congr ?_ fun z hz ↦ ckoSingleVelocity_eq_div_conj_deriv a g hz
  have hcont_vel : Continuous (singleStripVelNonSing a g) :=
    (Complex.continuous_conj.comp
      (differentiable_conj_singleStripVelNonSing a g).continuous).congr
      fun _ ↦ Complex.conj_conj _
  have hderiv_cont : Continuous (deriv (stripToSpiralMap a)) := by
    rw [funext (deriv_stripToSpiralMap a)]
    exact continuous_const.mul (differentiable_stripToSpiralMap a).continuous
  exact (hcont_vel.comp_continuousOn (continuousOn_spiralToStripMap ha)).div
    ((Complex.continuous_conj.comp hderiv_cont).comp_continuousOn
      (continuousOn_spiralToStripMap ha))
    fun _ _ ↦ (map_ne_zero (starRingEnd ℂ)).mpr (deriv_stripToSpiralMap_ne_zero a _)
/-- Global linear norm bound `‖ckoSingleVelocity a g z‖ ≤ C * ‖z‖` on all of `ℂ` for `0 < a`. -/
theorem norm_ckoSingleVelocity_le_mul_norm {a : ℝ} (ha : 0 < a) (g : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖ckoSingleVelocity a g z‖ ≤ C * ‖z‖ := by
  let C₀ : ℝ := Real.sqrt (singleCoeffA₁ a g ^ 2 + singleCoeffA₂ a g ^ 2)
  let C : ℝ := C₀ * Real.exp (2 * spiralStripWidth a) / Real.sqrt (1 + a ^ 2)
  refine ⟨C, by positivity, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [ckoSingleVelocity_eq_div_conj_deriv_of_ne_zero a g hz, norm_div, Complex.norm_conj,
      deriv_stripToSpiralMap, stripToSpiralMap_spiralToStripMap_of_ne_zero a hz, norm_mul,
      norm_singleStripVelNonSing, show ‖(1 : ℂ) - (a : ℂ) * Complex.I‖ = Real.sqrt (1 + a ^ 2) by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [add_comm, pow_two]]
    have hnorm_z : ‖z‖ =
        Real.exp ((spiralToStripMap a z).re + a * (spiralToStripMap a z).im) := by
      conv_lhs => rw [← stripToSpiralMap_spiralToStripMap_of_ne_zero a hz]
      exact norm_stripToSpiralMap a _
    have hre_ge := (TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff.mp
      (spiralToStripMap_mem_verticalClosedStrip ha z)).1
    have hexp_le : C₀ * Real.exp (2 * a * (spiralToStripMap a z).im) ≤
        C₀ * Real.exp (2 * spiralStripWidth a) * ‖z‖ ^ 2 := by
      rw [mul_assoc C₀, hnorm_z, ← Real.exp_nat_mul, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; linarith))
        (Real.sqrt_nonneg _)
    calc _ ≤ (C₀ * Real.exp (2 * spiralStripWidth a) * ‖z‖ ^ 2) / (Real.sqrt (1 + a ^ 2) * ‖z‖) :=
          div_le_div_of_nonneg_right hexp_le
            (mul_pos (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr hz)).le
      _ = C * ‖z‖ := by
          dsimp [C]
          field_simp [(norm_pos_iff.mpr hz).ne', (Real.sqrt_pos.mpr (by positivity)).ne']
end
end Papers.arxiv_2508_03554
