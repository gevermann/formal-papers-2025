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

public import Papers.arxiv_2508_03554.SingleStripAlgebra
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Spiral Strip Algebra and CKO Multi-Spiral Potential-Velocity Formulas

Discrete interaction matrices `A_{mk}`, `B_{mk}`, pressure-matching equations, strip branch fields
(`Prandtl_conformal_508.tex`, arXiv:2508.03554v1, Sec. 7–8), and spiral-frame CKO multi-spiral
potential/velocity formulas (`ckoMultiPotential`, `ckoMultiVelocity`, Theorem 8.2).
-/
@[expose] public section
open Filter Set Topology
open scoped ComplexConjugate
namespace Papers.arxiv_2508_03554
noncomputable section

private lemma exp_ofReal_mul_I_real (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
private lemma rect_re_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧
    ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
private lemma line_re_im (a c y : ℝ) :
    (-(a : ℂ) * (c : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I).re = -a * c / (1 + a ^ 2) ∧
      (-(a : ℂ) * (c : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I).im = y := by
  simpa only [show -(a : ℂ) * (c : ℂ) / (1 + (a : ℂ) ^ 2) = ((-a * c / (1 + a ^ 2) : ℝ) : ℂ) by
    push_cast; rfl] using rect_re_im (-a * c / (1 + a ^ 2)) y
private lemma norm_trig_comb (A₁ A₂ r φ : ℝ) :
    ‖(⟨Real.exp r * (A₁ * Real.sin φ + A₂ * Real.cos φ),
        Real.exp r * (A₂ * Real.sin φ - A₁ * Real.cos φ)⟩ : ℂ)‖ =
      Real.sqrt (A₁ ^ 2 + A₂ ^ 2) * Real.exp r := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp ?_
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
  linear_combination (A₁ ^ 2 + A₂ ^ 2) * Real.exp r ^ 2 * (Real.sin_sq_add_cos_sq φ)
/-- Discrete interaction matrix `A_{mk}` for a family of `M` concentric logarithmic spirals. -/
def multiMatrixA (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m k : Fin M) : ℂ :=
  Complex.exp (spiralParamA a * ((θ k - θ m : ℝ) : ℂ)) * if m < k then
    Complex.exp (-Real.pi * spiralParamA a) else if k = m then
    Complex.cosh (Real.pi * spiralParamA a) else Complex.exp (Real.pi * spiralParamA a)
/-- Definitional unfolding of `multiMatrixA`. -/
theorem multiMatrixA_def (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m k : Fin M) :
    multiMatrixA a θ m k = Complex.exp (spiralParamA a * ((θ k - θ m : ℝ) : ℂ)) * if m < k then
      Complex.exp (-Real.pi * spiralParamA a) else if k = m then
      Complex.cosh (Real.pi * spiralParamA a) else Complex.exp (Real.pi * spiralParamA a) := rfl
/-- Normalized discrete interaction matrix `B_{mk} = A_{mk} / sinh(π A)`. -/
def multiMatrixB (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m k : Fin M) : ℂ :=
  multiMatrixA a θ m k / Complex.sinh (Real.pi * spiralParamA a)
/-- Definitional unfolding of `multiMatrixB`. -/
theorem multiMatrixB_def (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m k : Fin M) :
    multiMatrixB a θ m k = multiMatrixA a θ m k / Complex.sinh (Real.pi * spiralParamA a) := rfl
/-- Discrete pressure-matching system for `M` concentric logarithmic spirals. -/
def multiPressureDiscCond (a μ : ℝ) {M : ℕ} (θ g : Fin M → ℝ) : Prop :=
  ∀ m : Fin M, ∑ k : Fin M, multiMatrixB a θ m k * (g k : ℂ) =
    -((a ^ 2 + 1 - 2 * μ : ℂ) + (2 * a * μ : ℝ) * Complex.I) / (2 * (a : ℂ) ^ 2)
/-- Definitional unfolding of `multiPressureDiscCond`. -/
theorem multiPressureDiscCond_def (a μ : ℝ) {M : ℕ} (θ g : Fin M → ℝ) :
    multiPressureDiscCond a μ θ g ↔ ∀ m : Fin M, ∑ k : Fin M, multiMatrixB a θ m k * (g k : ℂ) =
      -((a ^ 2 + 1 - 2 * μ : ℂ) + (2 * a * μ : ℝ) * Complex.I) / (2 * (a : ℂ) ^ 2) := Iff.rfl
/-- Imaginary part of `multiPressureDiscCond`: `∑ k, (B_{mk}).im * g_k = -μ / a`. -/
theorem multiPressureDiscCond_im {a μ : ℝ} {M : ℕ} {θ g : Fin M → ℝ} (ha : 0 < a)
    (h : multiPressureDiscCond a μ θ g) (m : Fin M) :
    ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a := by
  have him := congrArg Complex.im (h m)
  have hlhs : (∑ k : Fin M, multiMatrixB a θ m k * (g k : ℂ)).im =
      ∑ k : Fin M, (multiMatrixB a θ m k).im * g k := by simp [Complex.im_sum]
  have hrhs : -((a ^ 2 + 1 - 2 * μ : ℂ) + (2 * a * μ : ℝ) * Complex.I) / (2 * (a : ℂ) ^ 2) =
      ((-((a ^ 2 + 1 - 2 * μ) / (2 * a ^ 2)) : ℝ) : ℂ) + ((-μ / a : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [ha.ne']; ring
  rw [hlhs, hrhs] at him
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add] using him
private lemma exp_pi_paramA_div_sinh {a : ℝ} (ha : a ≠ 0) :
    Complex.exp (Real.pi * spiralParamA a) / Complex.sinh (Real.pi * spiralParamA a) =
      2 * (((Real.exp (2 * Real.pi * (spiralParamA a).re) -
          Real.cos (2 * Real.pi * (spiralParamA a).im) : ℝ) : ℂ) +
        ((-Real.sin (2 * Real.pi * (spiralParamA a).im) : ℝ) : ℂ) * Complex.I) /
        (spiralDenomD a : ℂ) := by
  have hsinh := sinh_pi_paramA_ne_zero_of_ne_zero ha
  have hD := Complex.ofReal_ne_zero.mpr (spiralDenomD_pos_of_ne_zero ha).ne'
  rw [show Complex.exp (Real.pi * spiralParamA a) / Complex.sinh (Real.pi * spiralParamA a) =
      Complex.coth (Real.pi * spiralParamA a) + 1 by
        rw [← Complex.cosh_add_sinh, add_div, div_self hsinh, Complex.coth_def],
    coth_pi_paramA, div_add_one hD]; congr 1; rw [spiralDenomD_def]; push_cast; ring
private lemma exp_neg_pi_paramA_div_sinh {a : ℝ} (ha : a ≠ 0) :
    Complex.exp (-Real.pi * spiralParamA a) / Complex.sinh (Real.pi * spiralParamA a) =
      2 * (((Real.cos (2 * Real.pi * (spiralParamA a).im) -
          Real.exp (-2 * Real.pi * (spiralParamA a).re) : ℝ) : ℂ) +
        ((-Real.sin (2 * Real.pi * (spiralParamA a).im) : ℝ) : ℂ) * Complex.I) /
        (spiralDenomD a : ℂ) := by
  have hsinh := sinh_pi_paramA_ne_zero_of_ne_zero ha
  have hdiff : Complex.exp (-Real.pi * spiralParamA a) / Complex.sinh (Real.pi * spiralParamA a) =
      Complex.exp (Real.pi * spiralParamA a) / Complex.sinh (Real.pi * spiralParamA a) - 2 := by
    rw [show -Real.pi * spiralParamA a = -(Real.pi * spiralParamA a) by ring]; field_simp [hsinh]
    rw [mul_comm _ 2, Complex.two_sinh (Real.pi * spiralParamA a)]; ring
  have hD := Complex.ofReal_ne_zero.mpr (spiralDenomD_pos_of_ne_zero ha).ne'
  rw [hdiff, exp_pi_paramA_div_sinh ha, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD,
    spiralDenomD_def]; push_cast; ring
private lemma exp_diff_mul_div_D_im (a dθ c s : ℝ) :
    (Complex.exp (spiralParamA a * (dθ : ℂ)) *
        (2 * ((c : ℂ) + (s : ℂ) * Complex.I) / (spiralDenomD a : ℂ))).im =
      2 * (spiralDenomD a)⁻¹ * Real.exp (dθ * (spiralParamA a).re) *
        (Real.sin (dθ * (spiralParamA a).im) * c + Real.cos (dθ * (spiralParamA a).im) * s) := by
  have hsplit : spiralParamA a * (dθ : ℂ) = ((dθ * (spiralParamA a).re : ℝ) : ℂ) +
      ((dθ * (spiralParamA a).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, hsplit, Complex.exp_add, exp_ofReal_mul_I_real,
    ← Complex.ofReal_exp, mul_div_assoc', Complex.div_ofReal_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
/-- Diagonal imaginary entry `(B_{mm}).im`. -/
theorem multiMatrixB_diag_im (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    (multiMatrixB a θ m m).im =
      -2 * (spiralDenomD a)⁻¹ * Real.sin (2 * Real.pi * (spiralParamA a).im) := by
  rw [show multiMatrixB a θ m m = Complex.coth (Real.pi * spiralParamA a) by
    simp [multiMatrixB, multiMatrixA, Complex.coth_def], coth_pi_paramA,
    Complex.div_ofReal_im]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re]; ring
/-- Subdiagonal imaginary entry `(B_{mk}).im` for `k < m`. -/
theorem multiMatrixB_lt_im (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) {m k : Fin M} (hkm : k < m) :
    (multiMatrixB a θ m k).im =
      2 * (spiralDenomD a)⁻¹ * Real.exp ((θ k - θ m + 2 * Real.pi) * (spiralParamA a).re) *
          Real.sin ((θ k - θ m) * (spiralParamA a).im) -
        2 * (spiralDenomD a)⁻¹ * Real.exp ((θ k - θ m) * (spiralParamA a).re) *
          Real.sin ((θ k - θ m + 2 * Real.pi) * (spiralParamA a).im) := by
  by_cases ha : a = 0
  · subst ha; simp [multiMatrixB, multiMatrixA, spiralParamA_def, spiralDenomD_def]
  · rw [show multiMatrixB a θ m k = Complex.exp (spiralParamA a * ((θ k - θ m : ℝ) : ℂ)) *
        (Complex.exp (Real.pi * spiralParamA a) / Complex.sinh (Real.pi * spiralParamA a)) by
        simp [multiMatrixB, multiMatrixA, not_lt.mpr hkm.le, hkm.ne, mul_div_assoc],
      exp_pi_paramA_div_sinh ha, exp_diff_mul_div_D_im,
      show (θ k - θ m + 2 * Real.pi) * (spiralParamA a).im =
        (θ k - θ m) * (spiralParamA a).im + 2 * Real.pi * (spiralParamA a).im by ring,
      Real.sin_add, show (θ k - θ m + 2 * Real.pi) * (spiralParamA a).re =
        (θ k - θ m) * (spiralParamA a).re + 2 * Real.pi * (spiralParamA a).re by ring,
      Real.exp_add]; ring
/-- Superdiagonal imaginary entry `(B_{mk}).im` for `m < k`. -/
theorem multiMatrixB_gt_im (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) {m k : Fin M} (hmk : m < k) :
    (multiMatrixB a θ m k).im =
      2 * (spiralDenomD a)⁻¹ * Real.exp ((θ k - θ m) * (spiralParamA a).re) *
          Real.sin ((θ k - θ m - 2 * Real.pi) * (spiralParamA a).im) -
        2 * (spiralDenomD a)⁻¹ * Real.exp ((θ k - θ m - 2 * Real.pi) * (spiralParamA a).re) *
          Real.sin ((θ k - θ m) * (spiralParamA a).im) := by
  by_cases ha : a = 0
  · subst ha; simp [multiMatrixB, multiMatrixA, spiralParamA_def, spiralDenomD_def]
  · rw [show multiMatrixB a θ m k = Complex.exp (spiralParamA a * ((θ k - θ m : ℝ) : ℂ)) *
        (Complex.exp (-Real.pi * spiralParamA a) / Complex.sinh (Real.pi * spiralParamA a)) by
        simp [multiMatrixB, multiMatrixA, hmk, mul_div_assoc],
      exp_neg_pi_paramA_div_sinh ha, exp_diff_mul_div_D_im,
      show (θ k - θ m - 2 * Real.pi) * (spiralParamA a).im =
        (θ k - θ m) * (spiralParamA a).im - 2 * Real.pi * (spiralParamA a).im by ring,
      Real.sin_sub, show (θ k - θ m - 2 * Real.pi) * (spiralParamA a).re =
        (θ k - θ m) * (spiralParamA a).re + (-2 * Real.pi * (spiralParamA a).re) by ring,
      Real.exp_add]; ring
/-- Multi-spiral first velocity coefficient `A_{1,k}` for circulation strength `g_k`. -/
def multiCoeffA₁ (a gₖ : ℝ) : ℝ := singleCoeffA₁ a gₖ
/-- Multi-spiral second velocity coefficient `A_{2,k}` for circulation strength `g_k`. -/
def multiCoeffA₂ (a gₖ : ℝ) : ℝ := singleCoeffA₂ a gₖ
/-- Complex coefficient relation `-A_{1,k} + i A_{2,k} = 2 a g_k exp(2π A) / (1 - exp(2π A))`. -/
theorem multiCoeff_complex_eq (a gₖ : ℝ) :
    -(multiCoeffA₁ a gₖ : ℂ) + (multiCoeffA₂ a gₖ : ℂ) * Complex.I =
      (2 * a * gₖ : ℝ) * Complex.exp (2 * Real.pi * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a)) := by
  by_cases ha : a = 0
  · subst ha; simp [multiCoeffA₁, multiCoeffA₂, singleCoeffA₁_def, singleCoeffA₂_def]
  · exact singleCoeff_complex_eq_of_ne_zero ha gₖ
/-- Boundary compatibility identity for `multiCoeffA₁` and `multiCoeffA₂`. -/
theorem multiCoeff_boundary_rel (a gₖ : ℝ) : multiCoeffA₂ a gₖ =
    (multiCoeffA₁ a gₖ * Real.sin (2 * Real.pi * (spiralParamA a).im) +
        multiCoeffA₂ a gₖ * Real.cos (2 * Real.pi * (spiralParamA a).im)) *
      Real.exp (-2 * Real.pi * (spiralParamA a).re) := by
  by_cases ha : a = 0
  · subst ha; simp [multiCoeffA₁, multiCoeffA₂, singleCoeffA₁_def, singleCoeffA₂_def]
  · have hcomb : multiCoeffA₁ a gₖ * Real.sin (2 * Real.pi * (spiralParamA a).im) +
        multiCoeffA₂ a gₖ * Real.cos (2 * Real.pi * (spiralParamA a).im) =
        multiCoeffA₂ a gₖ * Real.exp (2 * Real.pi * (spiralParamA a).re) := by
      rw [multiCoeffA₁, multiCoeffA₂, singleCoeffA₁_def, singleCoeffA₂_def]
      field_simp [(spiralDenomD_pos_of_ne_zero ha).ne']; ring
    rw [hcomb, mul_assoc, ← Real.exp_add, show 2 * Real.pi * (spiralParamA a).re +
      -2 * Real.pi * (spiralParamA a).re = 0 by ring, Real.exp_zero, mul_one]
/-- Tangential jump identity relating `multiCoeffA₁` and `multiCoeffA₂` to `2 a gₖ`. -/
theorem multiCoeff_jump_rel (a gₖ : ℝ) :
    (multiCoeffA₂ a gₖ * Real.sin (2 * Real.pi * (spiralParamA a).im) -
          multiCoeffA₁ a gₖ * Real.cos (2 * Real.pi * (spiralParamA a).im)) *
        Real.exp (-2 * Real.pi * (spiralParamA a).re) + multiCoeffA₁ a gₖ = 2 * a * gₖ :=
  singleCoeff_jump_identity a gₖ
/-- Amplitude exponent `r_l(z)` for the multi-spiral strip field. -/
def multiStripAmpR (a θₗ indDiff : ℝ) (z : ℂ) : ℝ :=
  2 * a * z.im + (θₗ + 2 * Real.pi * indDiff) * (spiralParamA a).re
/-- Definitional unfolding of `multiStripAmpR`. -/
theorem multiStripAmpR_def (a θₗ indDiff : ℝ) (z : ℂ) :
    multiStripAmpR a θₗ indDiff z =
      2 * a * z.im + (θₗ + 2 * Real.pi * indDiff) * (spiralParamA a).re := rfl
/-- Phase function `φ_l(z)` for the multi-spiral strip field. -/
def multiStripPhase (a θₗ indDiff : ℝ) (z : ℂ) : ℝ :=
  2 * a * z.re - (θₗ + 2 * Real.pi * indDiff) * (spiralParamA a).im
/-- Definitional unfolding of `multiStripPhase`. -/
theorem multiStripPhase_def (a θₗ indDiff : ℝ) (z : ℂ) :
    multiStripPhase a θₗ indDiff z =
      2 * a * z.re - (θₗ + 2 * Real.pi * indDiff) * (spiralParamA a).im := rfl
/-- Piecewise strip indicator difference `1_{S_{<l}}(z) - 1_{S_{<0}}(z)`. -/
def multiStripIndDiff (a θₗ : ℝ) (z : ℂ) : ℝ :=
  (if -2 * Real.pi * a / (1 + a ^ 2) < z.re ∧ z.re < -(a * θₗ / (1 + a ^ 2)) then 1 else 0) -
    (if -2 * Real.pi * a / (1 + a ^ 2) < z.re ∧ z.re < 0 then 1 else 0)
/-- Upper angular threshold `θ_{m+1}` (with `θ_M = 2π`) bounding sub-strip `m`. -/
def multiStripUpperTheta {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) : ℝ :=
  if h : (m : ℕ) + 1 < M then θ ⟨(m : ℕ) + 1, h⟩ else 2 * Real.pi
/-- Smooth entire velocity branch on `ℂ` agreeing with `multiStripVel` on sub-strip `m`. -/
def multiStripBranchVel (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M) (z : ℂ) : ℂ :=
  ∑ l : Fin M, let d : ℝ := if m < l then -(1 : ℝ) else 0
    let r := multiStripAmpR a (θ l) d z; let φ := multiStripPhase a (θ l) d z
    ⟨Real.exp r * (multiCoeffA₁ a (g l) * Real.sin φ + multiCoeffA₂ a (g l) * Real.cos φ),
      Real.exp r * (multiCoeffA₂ a (g l) * Real.sin φ - multiCoeffA₁ a (g l) * Real.cos φ)⟩
/-- Real part of `multiStripBranchVel`. -/
@[simp] theorem multiStripBranchVel_re (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M) (z : ℂ) :
    (multiStripBranchVel a θ g m z).re = ∑ l : Fin M,
      Real.exp (multiStripAmpR a (θ l) (if m < l then -(1 : ℝ) else 0) z) *
        (multiCoeffA₁ a (g l) * Real.sin (multiStripPhase a (θ l)
          (if m < l then -(1 : ℝ) else 0) z) + multiCoeffA₂ a (g l) *
          Real.cos (multiStripPhase a (θ l) (if m < l then -(1 : ℝ) else 0) z)) := by
  simp [multiStripBranchVel, Complex.re_sum]
/-- Imaginary part of `multiStripBranchVel`. -/
@[simp] theorem multiStripBranchVel_im (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M) (z : ℂ) :
    (multiStripBranchVel a θ g m z).im = ∑ l : Fin M,
      Real.exp (multiStripAmpR a (θ l) (if m < l then -(1 : ℝ) else 0) z) *
        (multiCoeffA₂ a (g l) * Real.sin (multiStripPhase a (θ l)
          (if m < l then -(1 : ℝ) else 0) z) - multiCoeffA₁ a (g l) *
          Real.cos (multiStripPhase a (θ l) (if m < l then -(1 : ℝ) else 0) z)) := by
  simp [multiStripBranchVel, Complex.im_sum]
/-- Smooth entire holomorphic complex potential branch on `ℂ` for sub-strip `m`. -/
def multiStripBranchPotential (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M) (z : ℂ) : ℂ :=
  ∑ l : Fin M, (g l : ℂ) * Complex.exp (2 * Real.pi * spiralParamA a) /
      (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
    Complex.exp (-2 * (a : ℂ) * Complex.I * z) *
    Complex.exp (((θ l + 2 * Real.pi * if m < l then -(1 : ℝ) else 0 : ℝ) : ℂ) * spiralParamA a)
/-- Piecewise multi-spiral velocity field on the slit strip `multiStrip a θ`. -/
def multiStripVel (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (z : ℂ) : ℂ :=
  ∑ l : Fin M, let d : ℝ := multiStripIndDiff a (θ l) z
    let r := multiStripAmpR a (θ l) d z; let φ := multiStripPhase a (θ l) d z
    ⟨Real.exp r * (multiCoeffA₁ a (g l) * Real.sin φ + multiCoeffA₂ a (g l) * Real.cos φ),
      Real.exp r * (multiCoeffA₂ a (g l) * Real.sin φ - multiCoeffA₁ a (g l) * Real.cos φ)⟩
/-- Real part of `multiStripVel`. -/
@[simp] theorem multiStripVel_re (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (z : ℂ) :
    (multiStripVel a θ g z).re = ∑ l : Fin M,
      Real.exp (multiStripAmpR a (θ l) (multiStripIndDiff a (θ l) z) z) *
        (multiCoeffA₁ a (g l) * Real.sin (multiStripPhase a (θ l)
          (multiStripIndDiff a (θ l) z) z) + multiCoeffA₂ a (g l) *
          Real.cos (multiStripPhase a (θ l) (multiStripIndDiff a (θ l) z) z)) := by
  simp [multiStripVel, Complex.re_sum]
/-- Imaginary part of `multiStripVel`. -/
@[simp] theorem multiStripVel_im (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (z : ℂ) :
    (multiStripVel a θ g z).im = ∑ l : Fin M,
      Real.exp (multiStripAmpR a (θ l) (multiStripIndDiff a (θ l) z) z) *
        (multiCoeffA₂ a (g l) * Real.sin (multiStripPhase a (θ l)
          (multiStripIndDiff a (θ l) z) z) - multiCoeffA₁ a (g l) *
          Real.cos (multiStripPhase a (θ l) (multiStripIndDiff a (θ l) z) z)) := by
  simp [multiStripVel, Complex.im_sum]
/-- Piecewise multi-spiral complex potential on the slit strip `multiStrip a θ`. -/
def multiStripPotential (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (z : ℂ) : ℂ :=
  ∑ l : Fin M, (g l : ℂ) * Complex.exp (2 * Real.pi * spiralParamA a) /
      (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
    Complex.exp (-2 * (a : ℂ) * Complex.I * z) *
    Complex.exp (((θ l + 2 * Real.pi * multiStripIndDiff a (θ l) z : ℝ) : ℂ) * spiralParamA a)
private lemma conj_multiStripBranchTerm_eq (a θₗ d gₗ : ℝ) (z : ℂ) :
    starRingEnd ℂ (⟨Real.exp (multiStripAmpR a θₗ d z) * (multiCoeffA₁ a gₗ *
        Real.sin (multiStripPhase a θₗ d z) + multiCoeffA₂ a gₗ *
        Real.cos (multiStripPhase a θₗ d z)), Real.exp (multiStripAmpR a θₗ d z) *
        (multiCoeffA₂ a gₗ * Real.sin (multiStripPhase a θₗ d z) - multiCoeffA₁ a gₗ *
        Real.cos (multiStripPhase a θₗ d z))⟩ : ℂ) =
      ((multiCoeffA₂ a gₗ : ℂ) + (multiCoeffA₁ a gₗ : ℂ) * Complex.I) *
        Complex.exp (-2 * (a : ℂ) * Complex.I * z) *
        Complex.exp (((θₗ + 2 * Real.pi * d : ℝ) : ℂ) * spiralParamA a) := by
  rw [mul_assoc, ← Complex.exp_add]
  have hre : (-2 * (a : ℂ) * Complex.I * z + ((θₗ + 2 * Real.pi * d : ℝ) : ℂ) *
      spiralParamA a).re = multiStripAmpR a θₗ d z := by simp [multiStripAmpR, Complex.mul_re]
  have him : (-2 * (a : ℂ) * Complex.I * z +
      ((θₗ + 2 * Real.pi * d : ℝ) : ℂ) * spiralParamA a).im = -(multiStripPhase a θₗ d z) := by
    simp [multiStripPhase, Complex.mul_im]; ring
  apply Complex.ext
  · rw [Complex.conj_re, Complex.mul_re, Complex.exp_re, Complex.exp_im, hre, him,
      Real.cos_neg, Real.sin_neg]; simp; ring
  · rw [Complex.conj_im, Complex.mul_im, Complex.exp_re, Complex.exp_im, hre, him,
      Real.cos_neg, Real.sin_neg]; simp; ring
private lemma conj_multiStripBranchVel_eq (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M) (z : ℂ) :
    starRingEnd ℂ (multiStripBranchVel a θ g m z) = ∑ l : Fin M,
      ((multiCoeffA₂ a (g l) : ℂ) + (multiCoeffA₁ a (g l) : ℂ) * Complex.I) *
        Complex.exp (-2 * (a : ℂ) * Complex.I * z) * Complex.exp (((θ l +
          2 * Real.pi * if m < l then -(1 : ℝ) else 0 : ℝ) : ℂ) * spiralParamA a) := by
  simp only [multiStripBranchVel, map_sum, conj_multiStripBranchTerm_eq]
private lemma conj_multiStripVel_eq_mul_potential (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (z : ℂ) :
    starRingEnd ℂ (multiStripVel a θ g z) =
      (-2 * (a : ℂ) * Complex.I) * multiStripPotential a θ g z := by
  rw [multiStripVel, multiStripPotential, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by
    rw [conj_multiStripBranchTerm_eq, multiCoeffA₁, multiCoeffA₂,
      ← singleCoeff_prefactor_mul_neg_two_a_I a (g l)]; ring
/-- Complex derivative of `multiStripBranchPotential` equals `conj (multiStripBranchVel)`. -/
theorem hasDerivAt_multiStripBranchPotential (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M)
    (z : ℂ) : HasDerivAt (multiStripBranchPotential a θ g m)
      (starRingEnd ℂ (multiStripBranchVel a θ g m z)) z := by
  rw [conj_multiStripBranchVel_eq]; apply HasDerivAt.fun_sum; intro l _
  have hcexp : HasDerivAt (fun y : ℂ ↦ Complex.exp (-2 * (a : ℂ) * Complex.I * y))
      (Complex.exp (-2 * (a : ℂ) * Complex.I * z) * (-2 * (a : ℂ) * Complex.I)) z := by
    simpa using ((hasDerivAt_id z).const_mul (-2 * (a : ℂ) * Complex.I)).cexp
  refine ((hcexp.const_mul ((g l : ℂ) * Complex.exp (2 * Real.pi * spiralParamA a) /
      (1 - Complex.exp (2 * Real.pi * spiralParamA a)))).mul_const
    (Complex.exp (((θ l + 2 * Real.pi * if m < l then -(1 : ℝ) else 0 : ℝ) : ℂ) *
      spiralParamA a))).congr_deriv ?_
  rw [multiCoeffA₁, multiCoeffA₂, ← singleCoeff_prefactor_mul_neg_two_a_I a (g l)]; ring
/-- Each conjugate branch velocity `starRingEnd ℂ ∘ multiStripBranchVel a θ g m` is entire. -/
theorem differentiable_conj_multiStripBranchVel (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M) :
    Differentiable ℂ (starRingEnd ℂ ∘ multiStripBranchVel a θ g m) := by
  change Differentiable ℂ fun z ↦ starRingEnd ℂ (multiStripBranchVel a θ g m z)
  simp_rw [conj_multiStripBranchVel_eq]
  exact Differentiable.fun_sum fun l _ ↦
    (((differentiable_id.const_mul (-2 * (a : ℂ) * Complex.I)).cexp).const_mul _).mul_const _
/-- Equivalence between `z ∈ multiSubStrip a θ m` and the `multiStripUpperTheta` inequalities. -/
theorem mem_multiSubStrip_iff_upperTheta (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) (z : ℂ) :
    z ∈ multiSubStrip a θ m ↔
      -(a * multiStripUpperTheta θ m / (1 + a ^ 2)) < z.re ∧ z.re < -(a * θ m / (1 + a ^ 2)) := by
  rw [mem_multiSubStrip_iff, stripAxisBound_of_lt a θ m.isLt,
    show stripAxisBound a θ (m.val + 1) = -(a * multiStripUpperTheta θ m / (1 + a ^ 2)) by
      rw [stripAxisBound_def]; dsimp [multiStripUpperTheta]
      split_ifs <;> first | rfl | (rw [spiralStripWidth_def]; ring)]
private lemma multiStripIndDiff_eq_branch {a : ℝ} {M : ℕ} [NeZero M] {θ : Fin M → ℝ}
    (ha : 0 < a) (hθ₀ : θ 0 = 0) (hmono : StrictMono θ) (hbound : ∀ k : Fin M, θ k < 2 * Real.pi)
    {m : Fin M} {z : ℂ} (hz : -(a * multiStripUpperTheta θ m / (1 + a ^ 2)) < z.re ∧
      z.re < -(a * θ m / (1 + a ^ 2))) (l : Fin M) :
    multiStripIndDiff a (θ l) z = if m < l then -(1 : ℝ) else 0 := by
  have hden : 0 < 1 + a ^ 2 := by positivity
  have hθ0_le : 0 ≤ θ m := by rw [← hθ₀]; exact hmono.monotone (Fin.zero_le m)
  have hupper_le : multiStripUpperTheta θ m ≤ 2 * Real.pi := by
    rw [multiStripUpperTheta]; split_ifs <;> first | exact (hbound _).le | exact le_rfl
  have hz_lt0 : z.re < 0 :=
    lt_of_lt_of_le hz.2 (neg_nonpos.mpr (div_nonneg (mul_nonneg ha.le hθ0_le) hden.le))
  have hz_gt : -2 * Real.pi * a / (1 + a ^ 2) < z.re := by
    have h1 : a * multiStripUpperTheta θ m / (1 + a ^ 2) ≤ 2 * Real.pi * a / (1 + a ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith) hden.le
    have hneg : -2 * Real.pi * a / (1 + a ^ 2) = -(2 * Real.pi * a / (1 + a ^ 2)) := by ring
    linarith [hz.1]
  have h1 : (if -2 * Real.pi * a / (1 + a ^ 2) < z.re ∧ z.re < 0 then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr (absurd ⟨hz_gt, hz_lt0⟩)
  rw [multiStripIndDiff, h1]
  by_cases hml : m < l
  · simp only [hml, ↓reduceIte]; split_ifs with hcond
    · exfalso; have hm1 : (m : ℕ) + 1 < M := Nat.lt_of_le_of_lt (Fin.lt_def.mp hml) l.isLt
      have hup : multiStripUpperTheta θ m = θ ⟨(m : ℕ) + 1, hm1⟩ := by
        simp [multiStripUpperTheta, hm1]
      have hle : θ ⟨(m : ℕ) + 1, hm1⟩ ≤ θ l :=
        hmono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hml)))
      have h2 : a * θ ⟨(m : ℕ) + 1, hm1⟩ / (1 + a ^ 2) ≤ a * θ l / (1 + a ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle ha.le) hden.le
      rw [← hup] at h2; linarith [hz.1, hcond.2]
    · norm_num
  · simp only [hml, ↓reduceIte]; split_ifs with hcond; · norm_num
    · exfalso; have h2 : a * θ l / (1 + a ^ 2) ≤ a * θ m / (1 + a ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmono.monotone (not_lt.mp hml)) ha.le) hden.le
      exact hcond ⟨hz_gt, by linarith [hz.2]⟩
/-- On sub-strip `m`, `multiStripVel` agrees with `multiStripBranchVel`. -/
theorem multiStripVel_eq_branch {a : ℝ} {M : ℕ} [NeZero M] {θ : Fin M → ℝ} (g : Fin M → ℝ)
    (ha : 0 < a) (hθ₀ : θ 0 = 0) (hmono : StrictMono θ) (hbound : ∀ k : Fin M, θ k < 2 * Real.pi)
    {m : Fin M} {z : ℂ} (hz : -(a * multiStripUpperTheta θ m / (1 + a ^ 2)) < z.re ∧
      z.re < -(a * θ m / (1 + a ^ 2))) :
    multiStripVel a θ g z = multiStripBranchVel a θ g m z :=
  Finset.sum_congr rfl fun l _ ↦ by rw [multiStripIndDiff_eq_branch ha hθ₀ hmono hbound hz l]
/-- On `multiSubStrip a θ m`, `multiStripVel` agrees with `multiStripBranchVel`. -/
theorem multiStripVel_eq_branch_of_mem_multiSubStrip {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ k : Fin M, θ k < 2 * Real.pi) {m : Fin M} {z : ℂ} (hz : z ∈ multiSubStrip a θ m) :
    multiStripVel a θ g z = multiStripBranchVel a θ g m z := by
  have : NeZero M := ⟨hM.ne'⟩
  exact multiStripVel_eq_branch g ha hθ₀ hmono hbound
    ((mem_multiSubStrip_iff_upperTheta a θ m z).mp hz)
/-- On sub-strip `m`, `multiStripPotential` agrees with `multiStripBranchPotential`. -/
theorem multiStripPotential_eq_branch {a : ℝ} {M : ℕ} [NeZero M] {θ : Fin M → ℝ} (g : Fin M → ℝ)
    (ha : 0 < a) (hθ₀ : θ 0 = 0) (hmono : StrictMono θ) (hbound : ∀ k : Fin M, θ k < 2 * Real.pi)
    {m : Fin M} {z : ℂ} (hz : -(a * multiStripUpperTheta θ m / (1 + a ^ 2)) < z.re ∧
      z.re < -(a * θ m / (1 + a ^ 2))) :
    multiStripPotential a θ g z = multiStripBranchPotential a θ g m z :=
  Finset.sum_congr rfl fun l _ ↦ by rw [multiStripIndDiff_eq_branch ha hθ₀ hmono hbound hz l]
/-- On `multiSubStrip a θ m`, `multiStripPotential` agrees with `multiStripBranchPotential`. -/
theorem multiStripPotential_eq_branch_of_mem_multiSubStrip {a : ℝ} (ha : 0 < a) {M : ℕ}
    (hM : 0 < M) {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ k : Fin M, θ k < 2 * Real.pi) {m : Fin M} {z : ℂ} (hz : z ∈ multiSubStrip a θ m) :
    multiStripPotential a θ g z = multiStripBranchPotential a θ g m z := by
  have : NeZero M := ⟨hM.ne'⟩
  exact multiStripPotential_eq_branch g ha hθ₀ hmono hbound
    ((mem_multiSubStrip_iff_upperTheta a θ m z).mp hz)
private lemma multiStripAmpR_on_line (a θₗ θₘ d y : ℝ) :
    multiStripAmpR a θₗ d (-a * θₘ / (1 + a ^ 2) + y * Complex.I) =
      2 * a * y + (θₗ + 2 * Real.pi * d) * (spiralParamA a).re := by
  rw [multiStripAmpR, (line_re_im a θₘ y).2]
private lemma multiStripPhase_on_line (a θₗ θₘ d y : ℝ) :
    multiStripPhase a θₗ d (-a * θₘ / (1 + a ^ 2) + y * Complex.I) =
      (θₘ - (θₗ + 2 * Real.pi * d)) * (spiralParamA a).im := by
  rw [multiStripPhase, (line_re_im a θₘ y).1, spiralParamA_im]; ring
private lemma lt_iff_of_succ_eq {M : ℕ} {mPrev m l : Fin M} (hm : (mPrev : ℕ) + 1 = (m : ℕ))
    (hlm : l ≠ m) : mPrev < l ↔ m < l := by
  have := mt Fin.ext hlm; simp only [Fin.lt_def]; omega
private lemma not_last_lt {M : ℕ} [NeZero M] (l : Fin M) :
    ¬ (⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ : Fin M) < l := by
  simp only [Fin.lt_def]; omega
/-- Continuity of the real part across interior line `ℓ_m`. -/
theorem multiStripBranchVel_re_cont (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ)
    {mPrev m : Fin M} (hm : (mPrev : ℕ) + 1 = (m : ℕ)) (y : ℝ) :
    (multiStripBranchVel a θ g m (-a * θ m / (1 + a ^ 2) + y * Complex.I)).re =
      (multiStripBranchVel a θ g mPrev (-a * θ m / (1 + a ^ 2) + y * Complex.I)).re := by
  simp only [multiStripBranchVel_re]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlm : l = m
  · subst hlm; have hmp : mPrev < l := Fin.lt_def.mpr (by omega)
    simp only [lt_irrefl, ↓reduceIte, hmp, multiStripAmpR_on_line, multiStripPhase_on_line,
      mul_zero, add_zero, sub_self, zero_mul, Real.sin_zero, Real.cos_zero, mul_one, mul_neg_one]
    have hexp_sub : Real.exp (2 * a * y + (θ l - 2 * Real.pi) * (spiralParamA a).re) =
        Real.exp (2 * a * y + θ l * (spiralParamA a).re) *
          Real.exp (-2 * Real.pi * (spiralParamA a).re) := by rw [← Real.exp_add]; congr 1; ring
    rw [show θ l + -(2 * Real.pi) = θ l - 2 * Real.pi by ring,
      show θ l - (θ l - 2 * Real.pi) = 2 * Real.pi by ring, hexp_sub]
    linear_combination Real.exp (2 * a * y + θ l * (spiralParamA a).re) *
      multiCoeff_boundary_rel a (g l)
  · simp only [(lt_iff_of_succ_eq hm hlm).symm]
/-- Tangential jump of the imaginary part across interior line `ℓ_m`. -/
theorem multiStripBranchVel_im_jump (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ)
    {mPrev m : Fin M} (hm : (mPrev : ℕ) + 1 = (m : ℕ)) (y : ℝ) :
    (multiStripBranchVel a θ g mPrev (-a * θ m / (1 + a ^ 2) + y * Complex.I)).im -
      (multiStripBranchVel a θ g m (-a * θ m / (1 + a ^ 2) + y * Complex.I)).im =
      2 * a * g m * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) := by
  simp only [multiStripBranchVel_im, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single m (fun l _ hlm ↦ by simp only [lt_iff_of_succ_eq hm hlm, sub_self])
    (fun h ↦ absurd (Finset.mem_univ m) h)]
  have hmp : mPrev < m := Fin.lt_def.mpr (by omega)
  simp only [hmp, ↓reduceIte, lt_irrefl, multiStripAmpR_on_line, multiStripPhase_on_line,
    mul_zero, add_zero, sub_self, zero_mul, Real.sin_zero, Real.cos_zero, mul_one, zero_sub,
    mul_neg_one]
  have h3 : 2 * a * y + θ m * (spiralParamA a).re = 2 * a * (y - θ m / (1 + a ^ 2)) := by
    rw [spiralParamA_re]; ring
  have hexp_sub : Real.exp (2 * a * y + (θ m - 2 * Real.pi) * (spiralParamA a).re) =
      Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) *
        Real.exp (-2 * Real.pi * (spiralParamA a).re) := by
    rw [← Real.exp_add, ← h3]; congr 1; ring
  rw [show θ m + -(2 * Real.pi) = θ m - 2 * Real.pi by ring,
    show θ m - (θ m - 2 * Real.pi) = 2 * Real.pi by ring, h3, hexp_sub]
  linear_combination Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) * multiCoeff_jump_rel a (g m)
/-- Outer-boundary tangential jump identity between `ℓ_M` and `ℓ_0`. -/
theorem multiStripBranchVel_im_outer_jump (a : ℝ) {M : ℕ} [NeZero M] {θ : Fin M → ℝ}
    (g : Fin M → ℝ) (hθ₀ : θ 0 = 0) (y : ℝ) :
    (multiStripBranchVel a θ g ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
        (-2 * Real.pi * a / (1 + a ^ 2) + (y + 2 * Real.pi / (1 + a ^ 2)) * Complex.I)).im -
      (multiStripBranchVel a θ g 0 (y * Complex.I)).im = 2 * a * g 0 * Real.exp (2 * a * y) := by
  conv_lhs => arg 1; arg 1; arg 5; rw [show (-2 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) +
      ((y : ℂ) + 2 * (Real.pi : ℂ) / (1 + (a : ℂ) ^ 2)) * Complex.I) =
    -(a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) / (1 + (a : ℂ) ^ 2) +
      ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  conv_lhs => arg 2; arg 1; arg 5; rw [show (y : ℂ) * Complex.I =
    -(a : ℂ) * ((0 : ℝ) : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I by simp]
  simp only [multiStripBranchVel_im, ← Finset.sum_sub_distrib, multiStripAmpR_on_line,
    multiStripPhase_on_line]
  rw [Finset.sum_eq_single 0 (fun l _ hl0 ↦ by
    simp only [not_last_lt l, ↓reduceIte, Fin.pos_iff_ne_zero.mpr hl0]
    rw [show 2 * a * (y + 2 * Real.pi / (1 + a ^ 2)) +
          (θ l + 2 * Real.pi * 0) * (spiralParamA a).re =
        2 * a * y + (θ l + 2 * Real.pi * -1) * (spiralParamA a).re by rw [spiralParamA_re]; ring,
      show (2 * Real.pi - (θ l + 2 * Real.pi * 0)) * (spiralParamA a).im =
        (0 - (θ l + 2 * Real.pi * -1)) * (spiralParamA a).im by ring, sub_self])
    (fun h ↦ absurd (Finset.mem_univ 0) h)]
  simp only [not_last_lt 0, ↓reduceIte, lt_irrefl, hθ₀, mul_zero, add_zero, sub_self, zero_mul,
    Real.sin_zero, Real.cos_zero, mul_one, zero_sub, sub_zero]
  rw [show Real.exp (2 * a * (y + 2 * Real.pi / (1 + a ^ 2))) =
    Real.exp (2 * a * y) * Real.exp (-2 * Real.pi * (spiralParamA a).re) by
      rw [← Real.exp_add, spiralParamA_re]; congr 1; ring]
  linear_combination Real.exp (2 * a * y) * multiCoeff_jump_rel a (g 0)
/-- Outer-boundary real-part link between `ℓ_M` and `ℓ_0`. -/
theorem multiStripBranchVel_re_outer_rel (a : ℝ) {M : ℕ} [NeZero M] {θ : Fin M → ℝ}
    (g : Fin M → ℝ) (hθ₀ : θ 0 = 0) (y : ℝ) :
    (multiStripBranchVel a θ g ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
        (-2 * Real.pi * a / (1 + a ^ 2) + y * Complex.I)).re =
      (multiStripBranchVel a θ g 0 (y * Complex.I)).re *
        Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) := by
  conv_lhs => arg 1; arg 5; rw [show (-2 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) +
      (y : ℂ) * Complex.I) =
    -(a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I by
    push_cast; ring]
  conv_rhs => arg 1; arg 1; arg 5; rw [show (y : ℂ) * Complex.I =
    -(a : ℂ) * ((0 : ℝ) : ℂ) / (1 + (a : ℂ) ^ 2) + (y : ℂ) * Complex.I by simp]
  simp only [multiStripBranchVel_re, Finset.sum_mul, multiStripAmpR_on_line,
    multiStripPhase_on_line]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [not_last_lt l, ↓reduceIte]
  by_cases hl0 : l = 0
  · subst hl0
    simp only [lt_irrefl, ↓reduceIte, hθ₀, mul_zero, add_zero, sub_self, zero_mul, Real.sin_zero,
      Real.cos_zero, mul_one, sub_zero]
    have hexp_mul : Real.exp (2 * Real.pi * (spiralParamA a).re) *
        Real.exp (-2 * Real.pi * (spiralParamA a).re) = 1 := by rw [← Real.exp_add]; simp
    rw [show Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) =
      Real.exp (2 * Real.pi * (spiralParamA a).re) by rw [spiralParamA_re]; congr 1; ring]
    set S := multiCoeffA₁ a (g 0) * Real.sin (2 * Real.pi * (spiralParamA a).im) +
      multiCoeffA₂ a (g 0) * Real.cos (2 * Real.pi * (spiralParamA a).im)
    linear_combination -Real.exp (2 * a * y) * Real.exp (2 * Real.pi * (spiralParamA a).re) *
        multiCoeff_boundary_rel a (g 0) - Real.exp (2 * a * y) * S * hexp_mul
  · simp only [Fin.pos_iff_ne_zero.mpr hl0, ↓reduceIte]
    rw [show (2 * Real.pi - (θ l + 2 * Real.pi * 0)) * (spiralParamA a).im =
        (0 - (θ l + 2 * Real.pi * -1)) * (spiralParamA a).im by ring,
      show 2 * a * y + (θ l + 2 * Real.pi * 0) * (spiralParamA a).re =
        2 * a * y + (θ l + 2 * Real.pi * -1) * (spiralParamA a).re +
          (-4 * Real.pi * a / (1 + a ^ 2)) by rw [spiralParamA_re]; ring, Real.exp_add]; ring
private lemma multiStripBranchVel_re_offdiag_aux (a θ' θₘ gₗ y : ℝ) :
    Real.exp (2 * a * y + θ' * (spiralParamA a).re) * (2 * a * gₗ *
        (Real.exp (2 * Real.pi * (spiralParamA a).re) -
          Real.cos (2 * Real.pi * (spiralParamA a).im)) / spiralDenomD a *
        Real.sin ((θₘ - θ') * (spiralParamA a).im) + 2 * a * gₗ *
        Real.sin (2 * Real.pi * (spiralParamA a).im) / spiralDenomD a *
        Real.cos ((θₘ - θ') * (spiralParamA a).im)) =
      (-a * (2 * (spiralDenomD a)⁻¹ * Real.exp ((θ' - θₘ + 2 * Real.pi) * (spiralParamA a).re) *
          Real.sin ((θ' - θₘ) * (spiralParamA a).im) - 2 * (spiralDenomD a)⁻¹ *
          Real.exp ((θ' - θₘ) * (spiralParamA a).re) *
          Real.sin ((θ' - θₘ + 2 * Real.pi) * (spiralParamA a).im)) * gₗ) *
        Real.exp (2 * a * y + θₘ * (spiralParamA a).re) := by
  rw [show (θ' - θₘ + 2 * Real.pi) * (spiralParamA a).re =
        (θ' - θₘ) * (spiralParamA a).re + 2 * Real.pi * (spiralParamA a).re by ring,
    show 2 * a * y + θ' * (spiralParamA a).re =
        (θ' - θₘ) * (spiralParamA a).re + (2 * a * y + θₘ * (spiralParamA a).re) by ring,
    Real.exp_add ((θ' - θₘ) * (spiralParamA a).re) (2 * Real.pi * (spiralParamA a).re),
    Real.exp_add ((θ' - θₘ) * (spiralParamA a).re) (2 * a * y + θₘ * (spiralParamA a).re),
    show (θ' - θₘ + 2 * Real.pi) * (spiralParamA a).im =
        2 * Real.pi * (spiralParamA a).im - (θₘ - θ') * (spiralParamA a).im by ring,
    Real.sin_sub, show (θ' - θₘ) * (spiralParamA a).im = -((θₘ - θ') * (spiralParamA a).im) by
      ring, Real.sin_neg, div_eq_mul_inv, div_eq_mul_inv]; ring
private lemma multiStripBranchVel_re_summand (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m l : Fin M)
    (y : ℝ) : Real.exp (multiStripAmpR a (θ l) (if m < l then -(1 : ℝ) else 0)
        (-a * θ m / (1 + a ^ 2) + y * Complex.I)) *
      (multiCoeffA₁ a (g l) * Real.sin (multiStripPhase a (θ l) (if m < l then -(1 : ℝ) else 0)
          (-a * θ m / (1 + a ^ 2) + y * Complex.I)) + multiCoeffA₂ a (g l) *
        Real.cos (multiStripPhase a (θ l) (if m < l then -(1 : ℝ) else 0)
          (-a * θ m / (1 + a ^ 2) + y * Complex.I))) =
      (-a * (multiMatrixB a θ m l).im * g l) *
        Real.exp (2 * a * y + θ m * (spiralParamA a).re) := by
  by_cases ha : a = 0
  · subst ha; simp [multiCoeffA₁, multiCoeffA₂, singleCoeffA₁_def, singleCoeffA₂_def]
  · rw [multiStripAmpR_on_line, multiStripPhase_on_line,
      multiCoeffA₁, multiCoeffA₂, singleCoeffA₁_def, singleCoeffA₂_def]
    rcases lt_trichotomy l m with hlm | rfl | hml
    · simp only [not_lt.mpr hlm.le, ↓reduceIte, mul_zero, add_zero, multiMatrixB_lt_im a θ hlm]
      exact multiStripBranchVel_re_offdiag_aux a (θ l) (θ m) (g l) y
    · simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, sub_self, zero_mul,
        Real.sin_zero, Real.cos_zero, mul_one, zero_add, multiMatrixB_diag_im]; ring
    · simp only [hml, ↓reduceIte, mul_neg_one, multiMatrixB_gt_im a θ hml]
      rw [show θ l + -(2 * Real.pi) = θ l - 2 * Real.pi by ring]
      have haux := multiStripBranchVel_re_offdiag_aux a (θ l - 2 * Real.pi) (θ m) (g l) y
      rw [show θ l - 2 * Real.pi - θ m + 2 * Real.pi = θ l - θ m by ring,
        show θ l - 2 * Real.pi - θ m = θ l - θ m - 2 * Real.pi by ring] at haux
      exact haux
/-- Real part of branch `m` on `ℓ_m` expressed in terms of `∑ k, (B_{mk}).im g_k`. -/
theorem multiStripBranchVel_re_on_line_eq_imSum (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M)
    (y : ℝ) : (multiStripBranchVel a θ g m (-a * θ m / (1 + a ^ 2) + y * Complex.I)).re =
      (-a * ∑ k : Fin M, (multiMatrixB a θ m k).im * g k) *
        Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) := by
  have hexp : Real.exp (2 * a * y + θ m * (spiralParamA a).re) =
      Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) := by rw [spiralParamA_re]; congr 1; ring
  rw [multiStripBranchVel_re]
  calc ∑ l : Fin M, _ = ∑ l : Fin M, (-a * ((multiMatrixB a θ m l).im * g l)) *
        Real.exp (2 * a * y + θ m * (spiralParamA a).re) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [multiStripBranchVel_re_summand a θ g m l y]; ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hexp]
/-- Boundary values on `ℓ_m` under the imaginary discrete pressure condition. -/
theorem multiStripBranchVel_re_on_line_of_imCond {a μ : ℝ} {M : ℕ} {θ g : Fin M → ℝ} (ha : 0 < a)
    (hIm : ∀ m : Fin M, ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a) (m : Fin M)
    (y : ℝ) : (multiStripBranchVel a θ g m (-a * θ m / (1 + a ^ 2) + y * Complex.I)).re =
      μ * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) := by
  rw [multiStripBranchVel_re_on_line_eq_imSum, hIm m,
    show -a * (-μ / a) = μ by field_simp [ha.ne']]
/-- Boundary values on `ℓ_m` under `multiPressureDiscCond`. -/
theorem multiStripBranchVel_re_on_line {a μ : ℝ} {M : ℕ} {θ g : Fin M → ℝ} (ha : 0 < a)
    (hDisc : multiPressureDiscCond a μ θ g) (m : Fin M) (y : ℝ) :
    (multiStripBranchVel a θ g m (-a * θ m / (1 + a ^ 2) + y * Complex.I)).re =
      μ * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) :=
  multiStripBranchVel_re_on_line_of_imCond ha (multiPressureDiscCond_im ha hDisc) m y
/-- Outer-left boundary value on `ℓ_M` under the imaginary discrete pressure condition. -/
theorem multiStripBranchVel_re_outer_left_of_imCond {a μ : ℝ} {M : ℕ} [NeZero M] {θ g : Fin M → ℝ}
    (ha : 0 < a) (hθ₀ : θ 0 = 0)
    (hIm : ∀ m : Fin M, ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a) (y : ℝ) :
    (multiStripBranchVel a θ g ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
        (-2 * Real.pi * a / (1 + a ^ 2) + y * Complex.I)).re =
      μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))) := by
  rw [multiStripBranchVel_re_outer_rel a g hθ₀ y]
  have hb0 := multiStripBranchVel_re_on_line_of_imCond ha hIm 0 y
  simp only [hθ₀, Complex.ofReal_zero, mul_zero, zero_div, zero_add, sub_zero] at hb0
  rw [hb0, mul_assoc, ← Real.exp_add]; congr 2; ring
/-- Outer-left boundary value on `ℓ_M` under `multiPressureDiscCond`. -/
theorem multiStripBranchVel_re_outer_left {a μ : ℝ} {M : ℕ} [NeZero M] {θ g : Fin M → ℝ}
    (ha : 0 < a) (hθ₀ : θ 0 = 0) (hDisc : multiPressureDiscCond a μ θ g) (y : ℝ) :
    (multiStripBranchVel a θ g ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
        (-2 * Real.pi * a / (1 + a ^ 2) + y * Complex.I)).re =
      μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))) :=
  multiStripBranchVel_re_outer_left_of_imCond ha hθ₀ (multiPressureDiscCond_im ha hDisc) y
/-- Explicit trigonometric coefficient sum identity on `ℓ_m` under the imaginary condition. -/
theorem multiCoeff_B4 {a μ : ℝ} {M : ℕ} {θ g : Fin M → ℝ} (ha : 0 < a)
    (hIm : ∀ m : Fin M, ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a) (m : Fin M) :
    μ * Real.exp (θ m * (spiralParamA a).re) =
      ∑ l : Fin M, multiCoeffA₁ a (g l) *
          Real.sin (((if m < l then 2 * Real.pi else 0) + θ m - θ l) * (spiralParamA a).im) *
          Real.exp ((θ l - if m < l then 2 * Real.pi else 0) * (spiralParamA a).re) +
        ∑ l : Fin M, multiCoeffA₂ a (g l) *
          Real.cos (((if m < l then 2 * Real.pi else 0) + θ m - θ l) * (spiralParamA a).im) *
          Real.exp ((θ l - if m < l then 2 * Real.pi else 0) * (spiralParamA a).re) := by
  have hb := multiStripBranchVel_re_on_line_of_imCond ha hIm m 0
  rw [show Real.exp (2 * a * (0 - θ m / (1 + a ^ 2))) =
    Real.exp (θ m * (spiralParamA a).re) by rw [spiralParamA_re]; congr 1; ring] at hb
  rw [← hb, multiStripBranchVel_re, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by
    simp only [multiStripAmpR_on_line, multiStripPhase_on_line, mul_zero, zero_add]
    split_ifs <;> ring_nf
/-- Norm bound on `multiStripBranchVel a θ g m (x + y i)` independent of `x`. -/
theorem norm_multiStripBranchVel_le (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M) (x y : ℝ) :
    ‖multiStripBranchVel a θ g m (x + y * Complex.I)‖ ≤
      (∑ l : Fin M, Real.sqrt (multiCoeffA₁ a (g l) ^ 2 + multiCoeffA₂ a (g l) ^ 2) *
          Real.exp ((θ l + 2 * Real.pi * if m < l then -(1 : ℝ) else 0) * (spiralParamA a).re)) *
        Real.exp (2 * a * y) := by
  rw [multiStripBranchVel, Finset.sum_mul]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  set d : ℝ := if m < l then -(1 : ℝ) else 0
  rw [norm_trig_comb, show Real.exp (multiStripAmpR a (θ l) d (x + y * Complex.I)) =
    Real.exp ((θ l + 2 * Real.pi * d) * (spiralParamA a).re) * Real.exp (2 * a * y) by
      rw [multiStripAmpR, (rect_re_im x y).2, ← Real.exp_add]; congr 1; ring]
  exact le_of_eq (by ring)
/-- Uniform exponential decay bound `‖multiStripBranchVel a θ g m (x + y i)‖ ≤ C * exp(2 a y)`. -/
theorem multiStripBranchVel_decay_uniform (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, x ∈ Set.Icc (-2 * Real.pi * a / (1 + a ^ 2)) 0 →
      ‖multiStripBranchVel a θ g m (x + y * Complex.I)‖ ≤ C * Real.exp (2 * a * y) :=
  ⟨_, Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le,
    fun x y _ ↦ norm_multiStripBranchVel_le a θ g m x y⟩
/-- Uniform exponential decay bound for `multiStripVel` over all `x, y : ℝ`. -/
theorem multiStripVel_decay_uniform (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y : ℝ, ‖multiStripVel a θ g (x + y * Complex.I)‖ ≤ C * Real.exp (2 * a * y) := by
  refine ⟨∑ l : Fin M, Real.sqrt (multiCoeffA₁ a (g l) ^ 2 + multiCoeffA₂ a (g l) ^ 2) *
      (Real.exp (θ l * (spiralParamA a).re) +
        Real.exp ((θ l - 2 * Real.pi) * (spiralParamA a).re) +
        Real.exp ((θ l + 2 * Real.pi) * (spiralParamA a).re)),
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (by positivity), fun x y ↦ ?_⟩
  rw [multiStripVel, Finset.sum_mul]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  set d : ℝ := multiStripIndDiff a (θ l) (x + y * Complex.I)
  have hd : d = 0 ∨ d = -1 ∨ d = 1 := by dsimp [d, multiStripIndDiff]; split_ifs <;> norm_num
  have hpos0 := Real.exp_pos (θ l * (spiralParamA a).re)
  have hposm := Real.exp_pos ((θ l - 2 * Real.pi) * (spiralParamA a).re)
  have hposp := Real.exp_pos ((θ l + 2 * Real.pi) * (spiralParamA a).re)
  have hexp_le : Real.exp ((θ l + 2 * Real.pi * d) * (spiralParamA a).re) ≤
      Real.exp (θ l * (spiralParamA a).re) +
        Real.exp ((θ l - 2 * Real.pi) * (spiralParamA a).re) +
        Real.exp ((θ l + 2 * Real.pi) * (spiralParamA a).re) := by
    rcases hd with h0 | hneg | hpos
    · rw [h0, mul_zero, add_zero]; linarith
    · rw [hneg, show θ l + 2 * Real.pi * -1 = θ l - 2 * Real.pi by ring]; linarith
    · rw [hpos, mul_one]; linarith
  rw [norm_trig_comb, show Real.exp (multiStripAmpR a (θ l) d (x + y * Complex.I)) =
    Real.exp ((θ l + 2 * Real.pi * d) * (spiralParamA a).re) * Real.exp (2 * a * y) by
      rw [multiStripAmpR, (rect_re_im x y).2, ← Real.exp_add]; congr 1; ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
private lemma multiStripTerm_invParam (a θₗ gₗ r φ d : ℝ) (j : ℤ) :
    (gₗ : ℂ) * Complex.exp (2 * Real.pi * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
        Complex.exp (-2 * (a : ℂ) * Complex.I * singleStripInvParam a r φ j) *
        Complex.exp (((θₗ + 2 * Real.pi * d : ℝ) : ℂ) * spiralParamA a) =
      (gₗ : ℂ) * Complex.exp ((θₗ : ℂ) * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
        Complex.exp (Complex.I * spiralParamA a * ((Real.log r : ℂ) +
          ((φ - 2 * Real.pi * ((j : ℝ) + d) : ℝ) : ℂ) * Complex.I)) := by
  rw [singleStripInvParam_eq_inv_form]
  set E := Complex.I * spiralParamA a *
    ((Real.log r : ℂ) + ((φ - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I)
  have hexp : Complex.exp (2 * Real.pi * spiralParamA a) *
      Complex.exp (E - 2 * Real.pi * spiralParamA a) *
      Complex.exp (((θₗ + 2 * Real.pi * d : ℝ) : ℂ) * spiralParamA a) =
      Complex.exp ((θₗ : ℂ) * spiralParamA a) * Complex.exp (Complex.I * spiralParamA a *
        ((Real.log r : ℂ) + ((φ - 2 * Real.pi * ((j : ℝ) + d) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [E]; push_cast; ring_nf; simp
  calc _ = (gₗ : ℂ) / (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
          (Complex.exp (2 * Real.pi * spiralParamA a) *
            Complex.exp (E - 2 * Real.pi * spiralParamA a) *
            Complex.exp (((θₗ + 2 * Real.pi * d : ℝ) : ℂ) * spiralParamA a)) := by ring
    _ = _ := by rw [hexp]; ring
/-- Pullback of `multiStripBranchPotential` along `singleStripInvParam` equals the CKO sum. -/
theorem multiStripBranchPotential_eq_ckoMultiFactor {a : ℝ} {M : ℕ} (θ g : Fin M → ℝ) (m : Fin M)
    (r θ₀ : ℝ) (j : ℤ) : multiStripBranchPotential a θ g m (singleStripInvParam a r θ₀ j) =
      ∑ l : Fin M, (g l : ℂ) * Complex.exp ((θ l : ℂ) * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
        Complex.exp (Complex.I * spiralParamA a * ((Real.log r : ℂ) +
          ((θ₀ - 2 * Real.pi * ((j : ℝ) + if m < l then -(1 : ℝ) else 0) : ℝ) : ℂ) *
            Complex.I)) :=
  Finset.sum_congr rfl fun l _ ↦
    multiStripTerm_invParam a (θ l) (g l) r θ₀ (if m < l then -(1 : ℝ) else 0) j
/-! ### Spiral-frame CKO multi-spiral potential and velocity -/
/-- Polar formula for the CKO multi-spiral complex potential at radius `r` and angle `φ`. -/
def ckoMultiPotentialPolar (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (r φ : ℝ) : ℂ :=
  ∑ l : Fin M, (g l : ℂ) * Complex.exp ((θ l : ℂ) * spiralParamA a) /
      (1 - Complex.exp (2 * Real.pi * spiralParamA a)) *
    Complex.exp (Complex.I * spiralParamA a * ((Real.log r : ℂ) +
      ((φ - 2 * Real.pi * (windingIndex a r φ (θ l) : ℝ) : ℝ) : ℂ) * Complex.I))
/-- Polar formula for the CKO multi-spiral velocity field at radius `r` and angle `φ`. -/
def ckoMultiVelocityPolar (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (r φ : ℝ) : ℂ :=
  Complex.exp ((φ : ℂ) * Complex.I) * ∑ l : Fin M,
    ((2 * a * g l : ℝ) / ((r : ℂ) * ((a : ℂ) - Complex.I))) *
      starRingEnd ℂ ((r : ℂ) ^ ((2 * (a : ℂ)) / ((a : ℂ) + Complex.I)) *
        Complex.exp (spiralParamA a * ((θ l - φ : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * (windingIndex a r φ (θ l) : ℂ) * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a))))
/-- Spiral-frame CKO multi-spiral complex potential `Φ(z)` on `ℂ` (with `Φ(0) = 0`). -/
def ckoMultiPotential (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ckoMultiPotentialPolar a θ g ‖z‖ (Complex.arg z)
/-- Value of `ckoMultiPotential` at the origin `0`. -/
@[simp] theorem ckoMultiPotential_zero (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) :
    ckoMultiPotential a θ g 0 = 0 := by simp [ckoMultiPotential]
/-- Spiral-frame CKO multi-spiral velocity field `w(z)` on `ℂ`. -/
def ckoMultiVelocity (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (z : ℂ) : ℂ :=
  ckoMultiVelocityPolar a θ g ‖z‖ (Complex.arg z)
/-- Value of `ckoMultiVelocity` at the origin `0`. -/
@[simp] theorem ckoMultiVelocity_zero (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) :
    ckoMultiVelocity a θ g 0 = 0 := by simp [ckoMultiVelocity, ckoMultiVelocityPolar]
/-- Polar-angle invariance of `ckoMultiPotential` for `0 < r` and `φ : ℝ`. -/
theorem ckoMultiPotential_polar (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    ckoMultiPotential a θ g ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      ckoMultiPotentialPolar a θ g r φ := by
  set z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  rcases polar_norm_and_arg_shift hr φ with ⟨hnorm, k, harg⟩
  rw [ckoMultiPotential, ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne,
    ckoMultiPotentialPolar, ckoMultiPotentialPolar]
  refine Finset.sum_congr rfl fun l _ ↦ by
    rw [hnorm, harg, windingIndex_add_two_pi_mul_int]
    congr 3; congr 1; congr 1; congr 1; push_cast; ring
/-- Polar-angle invariance of `ckoMultiVelocity` for `0 < r` and `φ : ℝ`. -/
theorem ckoMultiVelocity_polar (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    ckoMultiVelocity a θ g ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      ckoMultiVelocityPolar a θ g r φ := by
  set z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  rcases polar_norm_and_arg_shift hr φ with ⟨hnorm, k, harg⟩
  have hexp_arg : Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [harg, show ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (φ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [ckoMultiVelocity, ckoMultiVelocityPolar, ckoMultiVelocityPolar, hexp_arg, hnorm]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1; congr 1
  have hexp_inner : Complex.exp (spiralParamA a * ((θ l - Complex.arg z : ℝ) : ℂ)) *
      (Complex.exp (2 * Real.pi * (windingIndex a r (Complex.arg z) (θ l) : ℂ) * spiralParamA a) /
        (1 - Complex.exp (2 * Real.pi * spiralParamA a))) =
      Complex.exp (spiralParamA a * ((θ l - φ : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * (windingIndex a r φ (θ l) : ℂ) * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a))) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← Complex.exp_add, ← Complex.exp_add, harg,
      windingIndex_add_two_pi_mul_int]; congr 2; push_cast; ring
  rw [mul_assoc ((r : ℂ) ^ _), hexp_inner, ← mul_assoc ((r : ℂ) ^ _)]
private lemma conj_ckoMultiVelocityPolar_eq (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) {r : ℝ}
    (hr : 0 < r) (φ : ℝ) : starRingEnd ℂ (ckoMultiVelocityPolar a θ g r φ) =
      (-2 * (a : ℂ) * Complex.I) *
        (((1 - (a : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))⁻¹) *
        ckoMultiPotentialPolar a θ g r φ := by
  have hrewrite : ckoMultiVelocityPolar a θ g r φ =
      Complex.exp ((φ : ℂ) * Complex.I) * ((2 * (a : ℂ)) / ((r : ℂ) * ((a : ℂ) - Complex.I))) *
        starRingEnd ℂ (ckoMultiPotentialPolar a θ g r φ) := by
    conv_rhs => rw [ckoMultiPotentialPolar, map_sum, mul_assoc, Finset.mul_sum]
    rw [ckoMultiVelocityPolar]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hinner := cpow_mul_exp_spiralParamA_eq (a := a) hr (θ l) φ (windingIndex a r φ (θ l))
    have hterm : (g l : ℂ) * ((r : ℂ) ^ ((2 * (a : ℂ)) / ((a : ℂ) + Complex.I)) *
        Complex.exp (spiralParamA a * ((θ l - φ : ℝ) : ℂ)) * (Complex.exp (2 * Real.pi *
          (windingIndex a r φ (θ l) : ℂ) * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a)))) =
        (g l : ℂ) * Complex.exp ((θ l : ℂ) * spiralParamA a) /
          (1 - Complex.exp (2 * Real.pi * spiralParamA a)) * Complex.exp (Complex.I *
            spiralParamA a * ((Real.log r : ℂ) +
              ((φ - 2 * Real.pi * (windingIndex a r φ (θ l) : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      rw [hinner]; ring
    conv_rhs => rw [← hterm, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [hrewrite, map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    ← Complex.exp_conj, show starRingEnd ℂ ((φ : ℂ) * Complex.I) = -((φ : ℂ) * Complex.I) by simp,
    Complex.exp_neg, map_div₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_ofReal, show starRingEnd ℂ ((a : ℂ) - Complex.I) =
      Complex.I * (1 - (a : ℂ) * Complex.I) by simp; ring_nf; simp,
    show (2 * (a : ℂ)) / ((r : ℂ) * (Complex.I * (1 - (a : ℂ) * Complex.I))) =
      (-2 * (a : ℂ) * Complex.I) / ((r : ℂ) * (1 - (a : ℂ) * Complex.I)) by
        rw [div_eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
            (mul_ne_zero Complex.I_ne_zero (one_sub_mul_I_ne_zero a)))
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (one_sub_mul_I_ne_zero a))]
        ring_nf; simp; ring, div_eq_mul_inv, mul_inv_rev, mul_inv_rev]; ring
private lemma conj_ckoMultiVelocity_of_ne_zero (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) {z : ℂ}
    (hz : z ≠ 0) : starRingEnd ℂ (ckoMultiVelocity a θ g z) = (-2 * (a : ℂ) * Complex.I) *
      (((1 - (a : ℂ) * Complex.I) * z)⁻¹) * ckoMultiPotential a θ g z := by
  rw [ckoMultiVelocity, ckoMultiPotential, ite_eq_right_iff.mpr fun h ↦ absurd h hz,
    conj_ckoMultiVelocityPolar_eq a θ g (norm_pos_iff.mpr hz) (Complex.arg z),
    Complex.norm_mul_exp_arg_mul_I]
private lemma theta_range_of_mono {M : ℕ} (hM : 0 < M) {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hmono : StrictMono θ) (hbound : ∀ m : Fin M, θ m < 2 * Real.pi) (m : Fin M) :
    0 ≤ θ m ∧ θ m < 2 * Real.pi :=
  ⟨by rw [← hθ₀]; exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.val)), hbound m⟩
private lemma mem_singleSpiralComplement_of_multi {a : ℝ} {M : ℕ} (hM : 0 < M) {θ : Fin M → ℝ}
    (hθ₀ : θ ⟨0, hM⟩ = 0) {z : ℂ} (hz : z ∈ multiSpiralComplement a θ) :
    z ∈ singleSpiralComplement a :=
  ⟨hz.1, fun h0 ↦ hz.2 (mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, by rwa [hθ₀, spiralCurve_zero]⟩)⟩
private lemma multiStripIndDiff_spiralToStripMap {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi) (l : Fin M) {z : ℂ}
    (hz : z ∈ multiSpiralComplement a θ) :
    multiStripIndDiff a (θ l) (spiralToStripMap a z) =
      (windingIndex a ‖z‖ (Complex.arg z) (θ l) : ℝ) -
        (singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) := by
  classical
  have hz_pol := Complex.norm_mul_exp_arg_mul_I z
  have hwind := windingIndex_sub_single_add_one_of_mem_multiSpiralComplement ha hM hθ₀ hθ_range l
    (norm_pos_iff.mpr hz.1) (Complex.arg z) (by rwa [hz_pol]); rw [hz_pol] at hwind
  have hmulti := (bijOn_spiralToStripMap_multiSpiralComplement ha hM hθ₀ hθ_range).mapsTo hz
  have hst : -2 * Real.pi * a / (1 + a ^ 2) < (spiralToStripMap a z).re ∧
      (spiralToStripMap a z).re < 0 := by
    simpa [spiralStripWidth_def, neg_div] using
      mem_singleStrip_iff.mp (mem_multiStrip_iff.mp hmulti).1
  have h1 : (if -2 * Real.pi * a / (1 + a ^ 2) < (spiralToStripMap a z).re ∧
      (spiralToStripMap a z).re < 0 then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr (absurd hst)
  have h2 : (if -2 * Real.pi * a / (1 + a ^ 2) < (spiralToStripMap a z).re ∧
        (spiralToStripMap a z).re < -(a * θ l / (1 + a ^ 2)) then (1 : ℝ) else 0) =
      ((windingIndex a ‖z‖ (Complex.arg z) (θ l) -
        singleWindingIndex a ‖z‖ (Complex.arg z) + 1 : ℤ) : ℝ) := by
    rw [hwind]
    have hiff : (-2 * Real.pi * a / (1 + a ^ 2) < (spiralToStripMap a z).re ∧
          (spiralToStripMap a z).re < -(a * θ l / (1 + a ^ 2))) ↔
        spiralToStripMap a z ∈ multiStrip a θ ∩ stripLess a (θ l) := by
      rw [Set.mem_inter_iff, mem_stripLess_iff, spiralStripWidth_def,
        show -(2 * Real.pi * a / (1 + a ^ 2)) = -2 * Real.pi * a / (1 + a ^ 2) by ring]
      exact ⟨fun h ↦ ⟨hmulti, h⟩, fun h ↦ h.2⟩
    by_cases ha1 : -2 * Real.pi * a / (1 + a ^ 2) < (spiralToStripMap a z).re ∧
        (spiralToStripMap a z).re < -(a * θ l / (1 + a ^ 2))
    · have ha2 := hiff.mp ha1; simp only [ha1, ha2, ↓reduceIte]; norm_num
    · have ha2 : ¬ (spiralToStripMap a z ∈ multiStrip a θ ∩ stripLess a (θ l)) := mt hiff.mpr ha1
      simp only [ha1, ha2, ↓reduceIte]; norm_num
  rw [multiStripIndDiff, h1, h2]; push_cast; ring
/-- Pullback identity on `multiSpiralComplement a θ`. -/
theorem ckoMultiPotential_eq_pullback {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ m : Fin M, θ m < 2 * Real.pi) {z : ℂ} (hz : z ∈ multiSpiralComplement a θ) :
    ckoMultiPotential a θ g z = multiStripPotential a θ g (spiralToStripMap a z) := by
  rw [ckoMultiPotential, ite_eq_right_iff.mpr fun h ↦ absurd h hz.1, ckoMultiPotentialPolar,
    multiStripPotential]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [multiStripIndDiff_spiralToStripMap ha hM hθ₀ (theta_range_of_mono hM hθ₀ hmono hbound) l hz,
    spiralToStripMap_eq_singleStripInvParam, multiStripTerm_invParam]
  congr 4; congr 1; congr 1; ring
/-- Strip pullback identity on `multiStrip a θ`. -/
theorem ckoMultiPotential_stripToSpiralMap {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ m : Fin M, θ m < 2 * Real.pi) {ζ : ℂ} (hζ : ζ ∈ multiStrip a θ) :
    ckoMultiPotential a θ g (stripToSpiralMap a ζ) = multiStripPotential a θ g ζ := by
  have hmap := (bijOn_stripToSpiralMap_multiStrip ha hM hθ₀
    (theta_range_of_mono hM hθ₀ hmono hbound)).mapsTo hζ
  rw [ckoMultiPotential_eq_pullback ha hM g hθ₀ hmono hbound hmap,
    spiralToStripMap_stripToSpiralMap ha (mem_multiStrip_iff.mp hζ).1]
/-- Inverse strip-velocity transform on `multiSpiralComplement a θ`. -/
theorem ckoMultiVelocity_eq_div_conj_deriv {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ m : Fin M, θ m < 2 * Real.pi) {z : ℂ} (hz : z ∈ multiSpiralComplement a θ) :
    ckoMultiVelocity a θ g z = multiStripVel a θ g (spiralToStripMap a z) /
      starRingEnd ℂ (deriv (stripToSpiralMap a) (spiralToStripMap a z)) := by
  apply (starRingEnd ℂ).injective; rw [conj_ckoMultiVelocity_of_ne_zero a θ g hz.1,
    ckoMultiPotential_eq_pullback ha hM g hθ₀ hmono hbound hz,
    map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply,
    conj_multiStripVel_eq_mul_potential, deriv_stripToSpiralMap,
    stripToSpiralMap_spiralToStripMap_of_ne_zero a hz.1, div_eq_mul_inv]; ring
/-- Strip-velocity transform identity on `multiStrip a θ`. -/
theorem ckoMultiVelocity_stripToSpiralMap_mul_conj_deriv {a : ℝ} (ha : 0 < a) {M : ℕ}
    (hM : 0 < M) {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ m : Fin M, θ m < 2 * Real.pi) {ζ : ℂ} (hζ : ζ ∈ multiStrip a θ) :
    ckoMultiVelocity a θ g (stripToSpiralMap a ζ) *
      starRingEnd ℂ (deriv (stripToSpiralMap a) ζ) = multiStripVel a θ g ζ := by
  have hmap := (bijOn_stripToSpiralMap_multiStrip ha hM hθ₀
    (theta_range_of_mono hM hθ₀ hmono hbound)).mapsTo hζ
  rw [ckoMultiVelocity_eq_div_conj_deriv ha hM g hθ₀ hmono hbound hmap,
    spiralToStripMap_stripToSpiralMap ha (mem_multiStrip_iff.mp hζ).1,
    div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr (deriv_stripToSpiralMap_ne_zero a ζ))]
/-- Sub-strip velocity transform identity on `multiSubStrip a θ m`. -/
theorem ckoMultiVelocity_stripToSpiralMap_mul_conj_deriv_branch {a : ℝ} (ha : 0 < a) {M : ℕ}
    (hM : 0 < M) {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ m : Fin M, θ m < 2 * Real.pi) {m : Fin M} {ζ : ℂ} (hζ : ζ ∈ multiSubStrip a θ m) :
    ckoMultiVelocity a θ g (stripToSpiralMap a ζ) *
      starRingEnd ℂ (deriv (stripToSpiralMap a) ζ) = multiStripBranchVel a θ g m ζ := by
  rw [ckoMultiVelocity_stripToSpiralMap_mul_conj_deriv ha hM g hθ₀ hmono hbound
      ((multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hbound).symm ▸ mem_iUnion.mpr ⟨m, hζ⟩),
    multiStripVel_eq_branch_of_mem_multiSubStrip ha hM g hθ₀ hmono hbound hζ]
/-- Complex potential derivative relation `Φ'(z) = (w(z))*` on `multiSpiralComplement a θ`. -/
theorem hasDerivAt_ckoMultiPotential {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ m : Fin M, θ m < 2 * Real.pi) {z : ℂ} (hz : z ∈ multiSpiralComplement a θ) :
    HasDerivAt (ckoMultiPotential a θ g) (starRingEnd ℂ (ckoMultiVelocity a θ g z)) z := by
  have hz_single := mem_singleSpiralComplement_of_multi hM hθ₀ hz
  have hmulti := (bijOn_spiralToStripMap_multiSpiralComplement ha hM hθ₀
    (theta_range_of_mono hM hθ₀ hmono hbound)).mapsTo hz
  rw [multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hbound] at hmulti
  rcases mem_iUnion.mp hmulti with ⟨m, hm⟩
  have hev : ckoMultiPotential a θ g =ᶠ[𝓝 z]
      (multiStripBranchPotential a θ g m ∘ spiralToStripMap a) := by
    filter_upwards [Filter.inter_mem ((isOpen_multiSpiralComplement θ).mem_nhds hz)
      ((hasDerivAt_spiralToStripMap ha hz_single).continuousAt.preimage_mem_nhds
        ((isOpen_multiSubStrip a θ m).mem_nhds hm))] with w ⟨hw_comp, hw_sub⟩
    rw [Function.comp_apply, ckoMultiPotential_eq_pullback ha hM g hθ₀ hmono hbound hw_comp,
      multiStripPotential_eq_branch_of_mem_multiSubStrip ha hM g hθ₀ hmono hbound hw_sub]
  refine (((hasDerivAt_multiStripBranchPotential a θ g m (spiralToStripMap a z)).comp z
      (hasDerivAt_spiralToStripMap ha hz_single)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← multiStripVel_eq_branch_of_mem_multiSubStrip ha hM g hθ₀ hmono hbound hm,
    conj_multiStripVel_eq_mul_potential,
    ← ckoMultiPotential_eq_pullback ha hM g hθ₀ hmono hbound hz,
    conj_ckoMultiVelocity_of_ne_zero a θ g hz.1]; ring
/-- `ckoMultiVelocity a θ g` is continuous on `multiSpiralComplement a θ`. -/
theorem continuousOn_ckoMultiVelocity {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hbound : ∀ m : Fin M, θ m < 2 * Real.pi) :
    ContinuousOn (ckoMultiVelocity a θ g) (multiSpiralComplement a θ) := by
  intro z hz; have hz_single := mem_singleSpiralComplement_of_multi hM hθ₀ hz
  have hmulti := (bijOn_spiralToStripMap_multiSpiralComplement ha hM hθ₀
    (theta_range_of_mono hM hθ₀ hmono hbound)).mapsTo hz
  rw [multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hbound] at hmulti
  rcases mem_iUnion.mp hmulti with ⟨m, hm⟩
  have hcont_br : Continuous (multiStripBranchVel a θ g m) :=
    (Complex.continuous_conj.comp (differentiable_conj_multiStripBranchVel
      a θ g m).continuous).congr fun _ ↦ Complex.conj_conj _
  have hderiv_cont : Continuous (deriv (stripToSpiralMap a)) :=
    (funext (deriv_stripToSpiralMap a)).symm ▸
      continuous_const.mul (differentiable_stripToSpiralMap a).continuous
  have hinv_at := (hasDerivAt_spiralToStripMap ha hz_single).continuousAt
  have hdiv_at : ContinuousAt (fun w ↦ multiStripBranchVel a θ g m (spiralToStripMap a w) /
      starRingEnd ℂ (deriv (stripToSpiralMap a) (spiralToStripMap a w))) z :=
    (hcont_br.continuousAt.comp hinv_at).div
      ((Complex.continuous_conj.comp hderiv_cont).continuousAt.comp hinv_at)
      ((map_ne_zero (starRingEnd ℂ)).mpr (deriv_stripToSpiralMap_ne_zero a _))
  refine (hdiv_at.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [Filter.inter_mem ((isOpen_multiSpiralComplement θ).mem_nhds hz)
    (hinv_at.preimage_mem_nhds ((isOpen_multiSubStrip a θ m).mem_nhds hm))] with w ⟨hwc, hws⟩
  rw [ckoMultiVelocity_eq_div_conj_deriv ha hM g hθ₀ hmono hbound hwc,
    multiStripVel_eq_branch_of_mem_multiSubStrip ha hM g hθ₀ hmono hbound hws]
end
end Papers.arxiv_2508_03554
