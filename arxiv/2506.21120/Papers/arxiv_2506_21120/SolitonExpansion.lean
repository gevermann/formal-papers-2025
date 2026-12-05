module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import TauCeti.Analysis.Complex.Sqrt
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leading-Order Sech Soliton and Complex Singularity Structure

This module formalizes the leading-order solitary wave hierarchy of Section 3 of Lustri,
Aniceto, and Kevrekidis (`arXiv:2506.21120v1`), including the effective dispersion parameter
`β = √(1 + 4 μ)`, the leading-order hyperbolic secant solitary wave `q₀(z)` on canonical
`Real.sech` and `Complex.sech` (`PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`), its
large-`z` exponential tail, its complex singularities `z̃_s`, the local Laurent expansion
`\eqref{e:zsnnn}`, and the recurrence coefficients `c_m = 1 + 2^{2m} μ`.

## Main declarations

- `beta`, `betaC`: effective dispersion scales `β(μ) = √(1 + 4 μ)` (line 215).
- `q0R`, `q0C`: leading-order solitary wave `q₀(z) = √2 sech((z - z₀) / β)` (`\eqref{eq:q0}`).
- `q0R_solves_leading_ode`: proof that `q₀` solves `β² q₀'' + (q₀² - 1) q₀ = 0`.
- `q0R_tendsto_asymptotic_atTop`: large-`z` decay `q₀(z) ~ 2 √2 e^{-(z - z₀)/β}`.
- `singularityPoint`, `cosh_div_beta_eq_zero_iff`, `q0C_laurent_near_singularity`,
  `q0C_laurent_near_singularity_all`: complex poles `z̃_s = ±β (π i / 2 + k π i)` and two-term
  local Laurent expansion (`\eqref{e:zsnnn}`).
- `cm`: recurrence weights `c_m(μ) = 1 + 2^{2m} μ` (`\eqref{e:recur}`).

## Source correspondence

- `Main_ArXiv.tex`, Section 3 (`\eqref{e:series}`–`\eqref{e:recur}`,
  lines 207–226).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- Effective dispersion parameter `β(μ) = √(1 + 4 μ)` (line 215). -/
noncomputable def beta (μ : ℝ) : ℝ :=
  Real.sqrt (1 + 4 * μ)

/-- Complex dispersion parameter `β_ℂ(μ) = √(1 + 4 μ)` extending `beta` across `μ < -1 / 4`. -/
noncomputable def betaC (μ : ℝ) : ℂ :=
  Complex.sqrt (1 + 4 * (μ : ℂ))

/-- Leading-order standing wave `q₀(z) = √2 sech((z - z₀) / β)` on `ℝ` (`\eqref{eq:q0}`). -/
noncomputable def q0R (μ z0 z : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sech ((z - z0) / beta μ)

/-- Complex analytic continuation `q₀(z) = √2 sech((z - z₀) / β)` (`\eqref{eq:q0}`). -/
noncomputable def q0C (μ z0 : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * Complex.sech ((z - (z0 : ℂ)) / (beta μ : ℂ))

/-- Complex singularities `z_s = z₀ ± β (π i / 2 + k π i)` of `q₀` (`\eqref{e:zsnnn}`). -/
noncomputable def singularityPoint (μ z0 : ℝ) (sgn : Bool) (k : ℤ) : ℂ :=
  (z0 : ℂ) + (if sgn then 1 else -1) * (beta μ : ℂ) *
    ((Real.pi : ℂ) * Complex.I / 2 + (k : ℂ) * (Real.pi : ℂ) * Complex.I)

/-- Recurrence weights `c_m(μ) = 1 + 2^{2m} μ` (`\eqref{e:recur}`). -/
noncomputable def cm (μ : ℝ) (m : ℕ) : ℝ :=
  1 + (2 : ℝ) ^ (2 * m) * μ

theorem beta_def (μ : ℝ) : beta μ = Real.sqrt (1 + 4 * μ) := by
  rfl

theorem beta_pos {μ : ℝ} (hμ : -1 / 4 < μ) : 0 < beta μ := by
  rw [beta_def]
  exact Real.sqrt_pos.mpr (by linarith)

theorem beta_ne_zero {μ : ℝ} (hμ : -1 / 4 < μ) : beta μ ≠ 0 :=
  (beta_pos hμ).ne'

theorem beta_sq {μ : ℝ} (hμ : -1 / 4 ≤ μ) : (beta μ) ^ 2 = 1 + 4 * μ := by
  rw [beta_def]
  exact Real.sq_sqrt (by linarith)

theorem betaC_def (μ : ℝ) : betaC μ = Complex.sqrt (1 + 4 * (μ : ℂ)) := by
  rfl

theorem betaC_sq (μ : ℝ) : (betaC μ) ^ 2 = 1 + 4 * (μ : ℂ) := by
  rw [betaC_def, Complex.sq_sqrt]

theorem betaC_of_ge {μ : ℝ} (hμ : -1 / 4 ≤ μ) : betaC μ = (beta μ : ℂ) := by
  have hsq : (betaC μ) ^ 2 = ((beta μ : ℂ)) ^ 2 := by
    rw [betaC_sq]
    have hreal : ((beta μ : ℝ) ^ 2 : ℂ) = ((1 + 4 * μ : ℝ) : ℂ) := by
      exact_mod_cast beta_sq hμ
    push_cast at hreal ⊢
    exact hreal.symm
  have hfac : (betaC μ - (beta μ : ℂ)) * (betaC μ + (beta μ : ℂ)) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have heq : betaC μ = -(beta μ : ℂ) := eq_neg_of_add_eq_zero_left hadd
    have hre_nonneg : 0 ≤ (betaC μ).re := Complex.sqrt_re_nonneg _
    rw [heq, Complex.neg_re, Complex.ofReal_re] at hre_nonneg
    have hb_nonneg : 0 ≤ beta μ := by rw [beta_def]; exact Real.sqrt_nonneg _
    have hb0 : beta μ = 0 := by linarith
    rw [heq, hb0, Complex.ofReal_zero, neg_zero]

theorem q0R_def (μ z0 z : ℝ) : q0R μ z0 z = Real.sqrt 2 * Real.sech ((z - z0) / beta μ) := by
  rfl

theorem q0C_def (μ z0 : ℝ) (z : ℂ) :
    q0C μ z0 z = (Real.sqrt 2 : ℂ) * Complex.sech ((z - (z0 : ℂ)) / (beta μ : ℂ)) := by
  rfl

theorem q0C_ofReal (μ z0 z : ℝ) :
    q0C μ z0 (z : ℂ) = (q0R μ z0 z : ℂ) := by
  rw [q0C_def, q0R_def, Complex.ofReal_mul, Complex.ofReal_sech]
  push_cast
  rfl

theorem singularityPoint_def (μ z0 : ℝ) (sgn : Bool) (k : ℤ) :
    singularityPoint μ z0 sgn k =
      (z0 : ℂ) + (if sgn then 1 else -1) * (beta μ : ℂ) *
        ((Real.pi : ℂ) * Complex.I / 2 + (k : ℂ) * (Real.pi : ℂ) * Complex.I) := by
  rfl

theorem cm_def (μ : ℝ) (m : ℕ) : cm μ m = 1 + (2 : ℝ) ^ (2 * m) * μ := by
  rfl

@[simp]
theorem cm_one (μ : ℝ) : cm μ 1 = 1 + 4 * μ := by
  rw [cm_def]
  norm_num

@[simp]
theorem cm_two (μ : ℝ) : cm μ 2 = 1 + 16 * μ := by
  rw [cm_def]
  norm_num

/-- Derivative of `Real.sech x * Real.tanh x`: `(sech x * tanh x)' = 2 * sech x ^ 3 - sech x`. -/
theorem hasDerivAt_sech_mul_tanh (x : ℝ) :
    HasDerivAt (fun s ↦ Real.sech s * Real.tanh s) (2 * (Real.sech x) ^ 3 - Real.sech x) x := by
  have h1 := Real.hasDerivAt_sech x
  have h2 : HasDerivAt Real.tanh (Real.sech x ^ 2) x := by
    convert Real.hasDerivAt_tanh x using 1
    rw [Real.sech_def, one_div, inv_pow]
  have hprod := h1.mul h2
  convert hprod using 1
  have hid := Real.one_sub_tanh_sq_eq_sech_sq x
  symm
  calc
    (-Real.sech x * Real.tanh x) * Real.tanh x + Real.sech x * Real.sech x ^ 2 =
        Real.sech x * (Real.sech x ^ 2 - Real.tanh x ^ 2) := by ring
    _ = 2 * Real.sech x ^ 3 - Real.sech x := by
      linear_combination Real.sech x * hid

private lemma hasDerivAt_scaled_arg (z0 b z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - z0) / b) b⁻¹ z := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - z0) 1 z := (hasDerivAt_id z).sub_const z0
  simpa [div_eq_mul_inv] using hsub.mul_const b⁻¹

/-- Leading-order standing wave `q₀(z) = √2 sech((z - z₀) / β)` solves
`β² q₀''(z) + (q₀(z)² - 1) q₀(z) = 0` for all `μ > -1 / 4` (`\eqref{eq:q0}`). -/
theorem q0R_solves_leading_ode {μ : ℝ} (hμ : -1 / 4 < μ) (z0 z : ℝ) :
    (beta μ) ^ 2 * deriv (deriv (q0R μ z0)) z +
      ((q0R μ z0 z) ^ 2 - 1) * q0R μ z0 z = 0 := by
  let b := beta μ
  have hb : b ≠ 0 := beta_ne_zero hμ
  have h1 : ∀ s : ℝ, HasDerivAt (q0R μ z0)
      (Real.sqrt 2 * (deriv Real.sech ((s - z0) / b) * b⁻¹)) s := by
    intro s
    have hcomp := (Real.hasDerivAt_sech ((s - z0) / b)).comp s (hasDerivAt_scaled_arg z0 b s)
    rw [← Real.deriv_sech] at hcomp
    have hmul := hcomp.const_mul (Real.sqrt 2)
    have hfun : (fun u : ℝ ↦ Real.sqrt 2 * (Real.sech ∘ fun v : ℝ ↦ (v - z0) / b) u) =
        q0R μ z0 := rfl
    rw [hfun] at hmul
    exact hmul
  have hderiv1 : deriv (q0R μ z0) =
      fun s ↦ (Real.sqrt 2 * b⁻¹) * deriv Real.sech ((s - z0) / b) := by
    ext s
    rw [(h1 s).deriv]
    ring
  have hhas2 : HasDerivAt (deriv Real.sech)
      (Real.sech ((z - z0) / b) - 2 * (Real.sech ((z - z0) / b)) ^ 3) ((z - z0) / b) := by
    have hfun : deriv Real.sech = fun s ↦ -(Real.sech s * Real.tanh s) := by
      ext s; rw [Real.deriv_sech]; ring
    rw [hfun]
    convert (hasDerivAt_sech_mul_tanh ((z - z0) / b)).neg using 1
    ring
  have h2 : HasDerivAt (deriv (q0R μ z0))
      ((Real.sqrt 2 * b⁻¹) *
        ((Real.sech ((z - z0) / b) - 2 * (Real.sech ((z - z0) / b)) ^ 3) * b⁻¹)) z := by
    rw [hderiv1]
    exact (hhas2.comp z (hasDerivAt_scaled_arg z0 b z)).const_mul (Real.sqrt 2 * b⁻¹)
  rw [h2.deriv, q0R_def]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbb : b ^ 2 * (b⁻¹ * b⁻¹) = 1 := by field_simp
  calc
    b ^ 2 * ((Real.sqrt 2 * b⁻¹) *
        ((Real.sech ((z - z0) / b) - 2 * (Real.sech ((z - z0) / b)) ^ 3) * b⁻¹)) +
      ((Real.sqrt 2 * Real.sech ((z - z0) / b)) ^ 2 - 1) *
        (Real.sqrt 2 * Real.sech ((z - z0) / b)) =
      (b ^ 2 * (b⁻¹ * b⁻¹)) * Real.sqrt 2 *
          (Real.sech ((z - z0) / b) - 2 * (Real.sech ((z - z0) / b)) ^ 3) +
        (Real.sqrt 2) ^ 2 * Real.sqrt 2 * (Real.sech ((z - z0) / b)) ^ 3 -
        Real.sqrt 2 * Real.sech ((z - z0) / b) := by ring
    _ = 1 * Real.sqrt 2 * (Real.sech ((z - z0) / b) - 2 * (Real.sech ((z - z0) / b)) ^ 3) +
        2 * Real.sqrt 2 * (Real.sech ((z - z0) / b)) ^ 3 -
        Real.sqrt 2 * Real.sech ((z - z0) / b) := by rw [hbb, hsq2]
    _ = 0 := by ring

/-- Large-`z` exponential tail behavior `q₀(z) ~ 2 √2 exp(-(z - z₀) / β)` as `z → +∞`
(line 223). -/
theorem q0R_tendsto_asymptotic_atTop {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) :
    Tendsto
      (fun z : ℝ ↦ q0R μ z0 z / (2 * Real.sqrt 2 * Real.exp (-((z - z0) / beta μ))))
      atTop (nhds 1) := by
  have hb : 0 < beta μ := beta_pos hμ
  have harg : Tendsto (fun z : ℝ ↦ (z - z0) / beta μ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-z0) tendsto_id).atTop_div_const hb
  have hexp_neg : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (nhds 0) := by
    have h2u : Tendsto (fun u : ℝ ↦ -2 * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
    exact Real.tendsto_exp_atBot.comp h2u
  have hratio : Tendsto (fun u : ℝ ↦ 2 / (1 + Real.exp (-2 * u))) atTop (nhds 2) := by
    have hden : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-2 * u)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hexp_neg
    have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero
    convert hdiv using 1
    simp
  have hident : ∀ u : ℝ,
      Real.sech u / (2 * Real.exp (-u)) = (2 / (1 + Real.exp (-2 * u))) / 2 := by
    intro u
    rw [Real.sech_def, Real.cosh_eq]
    have hexp_ne : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hneg_exp : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
    have hneg2_exp : Real.exp (-2 * u) = ((Real.exp u)⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) * u = (-u) + (-u) by ring, Real.exp_add, hneg_exp, sq]
    rw [hneg_exp, hneg2_exp]
    have hden1 : (Real.exp u + (Real.exp u)⁻¹) / 2 ≠ 0 := by positivity
    have hden2 : 1 + ((Real.exp u)⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp
  have hlim_u : Tendsto (fun u : ℝ ↦ Real.sech u / (2 * Real.exp (-u))) atTop (nhds 1) := by
    simp_rw [hident]
    simpa using hratio.div_const 2
  have hfull : ∀ z : ℝ,
      q0R μ z0 z / (2 * Real.sqrt 2 * Real.exp (-((z - z0) / beta μ))) =
        Real.sech ((z - z0) / beta μ) / (2 * Real.exp (-((z - z0) / beta μ))) := by
    intro z
    rw [q0R_def]
    have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
  simp_rw [hfull]
  exact hlim_u.comp harg

/-- Complex zeros of `cosh((z - z₀) / β)` coincide with `singularityPoint μ z0 sgn k`
(`\eqref{e:zsnnn}`). -/
theorem cosh_div_beta_eq_zero_iff {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) (z : ℂ) :
    Complex.cosh ((z - (z0 : ℂ)) / (beta μ : ℂ)) = 0 ↔
      ∃ (sgn : Bool) (k : ℤ), z = singularityPoint μ z0 sgn k := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  let w : ℂ := (z - (z0 : ℂ)) / (beta μ : ℂ)
  have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hzero_iff : Complex.cosh w = 0 ↔
      ∃ k : ℤ, w = (Real.pi : ℂ) * Complex.I / 2 + (k : ℂ) * (Real.pi : ℂ) * Complex.I := by
    conv_lhs => rw [hw_eq]
    rw [Complex.cosh_eq_zero_iff_re_im, ← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨hre, k, him⟩
      refine ⟨-k, ?_⟩
      have hv : w.im = Real.pi / 2 + ((-k : ℤ) : ℝ) * Real.pi := by
        push_cast
        linarith
      rw [hw_eq, hre, hv]
      push_cast
      ring
    · rintro ⟨k, hk⟩
      have hre : w.re = 0 := by
        have := congrArg Complex.re hk
        simpa using this
      have him : w.im = Real.pi / 2 + (k : ℝ) * Real.pi := by
        have := congrArg Complex.im hk
        simpa using this
      refine ⟨hre, -k, ?_⟩
      push_cast
      linarith
  change Complex.cosh w = 0 ↔ _
  rw [hzero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨true, k, ?_⟩
    simp only [singularityPoint_def, ↓reduceIte, one_mul]
    have hmul : z - (z0 : ℂ) =
        (beta μ : ℂ) * ((Real.pi : ℂ) * Complex.I / 2 + (k : ℂ) * (Real.pi : ℂ) * Complex.I) := by
      have := congrArg (fun u : ℂ ↦ (beta μ : ℂ) * u) hk
      change (beta μ : ℂ) * ((z - (z0 : ℂ)) / (beta μ : ℂ)) = _ at this
      rwa [mul_div_cancel₀ _ hb] at this
    linear_combination hmul
  · rintro ⟨sgn, k, rfl⟩
    dsimp [w]
    simp only [singularityPoint_def]
    rw [add_sub_cancel_left, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hb]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨-1 - k, ?_⟩
      push_cast
      ring
    · simp only [↓reduceIte, one_mul]
      refine ⟨k, ?_⟩
      ring

/-- Exact hyperbolic sine representation of `q₀(z_s + Δ)` around `z_s = z₀ + i β π / 2`
(`\eqref{e:zsnnn}`, line 221). -/
theorem q0C_at_singularity_add {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) (Δ : ℂ) :
    q0C μ z0 (singularityPoint μ z0 true 0 + Δ) =
      -(Complex.I * (Real.sqrt 2 : ℂ)) / Complex.sinh (Δ / (beta μ : ℂ)) := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  simp only [q0C_def, Complex.sech_def, singularityPoint_def, ↓reduceIte, one_mul, Int.cast_zero,
    zero_mul, add_zero]
  have harg : ((z0 : ℂ) + (beta μ : ℂ) * ((Real.pi : ℂ) * Complex.I / 2) + Δ - (z0 : ℂ)) /
      (beta μ : ℂ) = Δ / (beta μ : ℂ) + Complex.I * (Real.pi : ℂ) / 2 := by
    field_simp
    ring
  rw [harg, Complex.cosh_add_I_mul_pi_div_two]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  by_cases hs : Complex.sinh (Δ / (beta μ : ℂ)) = 0
  · simp [hs]
  · field_simp
    rw [hI2]
    norm_num

/-- Two-term local Laurent expansion of `q₀(z)` near `z_s = z₀ + i β π / 2` (`\eqref{e:zsnnn}`,
line 221): `q₀(z_s + Δ) = -i β √2 / Δ + i Δ / (3 β √2) + O(Δ³)` as `Δ → 0`. -/
theorem q0C_laurent_near_singularity {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) :
    (fun Δ : ℂ ↦ q0C μ z0 (singularityPoint μ z0 true 0 + Δ) -
      (-(Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)) / Δ +
        (Complex.I * Δ) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)))) =O[nhds 0]
      fun Δ : ℂ ↦ Δ ^ 3 := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    have : ((Real.sqrt 2 : ℝ) ^ 2 : ℂ) = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num)
    simpa using this
  have hsinh_bound : ∀ δ : ℂ, ‖δ‖ ≤ 1 →
      ‖Complex.sinh δ - (δ + δ ^ 3 / 6)‖ ≤ (1 / 100 : ℝ) * ‖δ‖ ^ 5 := by
    intro δ hδ
    have hb1 := Complex.exp_bound hδ (n := 5) (by norm_num)
    have hb2 := Complex.exp_bound (x := -δ) (by simpa using hδ) (n := 5) (by norm_num)
    have hsplit : Complex.sinh δ - (δ + δ ^ 3 / 6) =
        (1 / 2 : ℂ) * ((Complex.exp δ - ∑ m ∈ Finset.range 5, δ ^ m / (m.factorial : ℂ)) -
          (Complex.exp (-δ) - ∑ m ∈ Finset.range 5, (-δ) ^ m / (m.factorial : ℂ))) := by
      rw [Complex.sinh]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul]
      ring
    rw [hsplit, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hsub := norm_sub_le
      (Complex.exp δ - ∑ m ∈ Finset.range 5, δ ^ m / (m.factorial : ℂ))
      (Complex.exp (-δ) - ∑ m ∈ Finset.range 5, (-δ) ^ m / (m.factorial : ℂ))
    have hb2' : ‖Complex.exp (-δ) - ∑ m ∈ Finset.range 5, (-δ) ^ m / (m.factorial : ℂ)‖ ≤
        ‖δ‖ ^ 5 * (((5 : ℕ).succ : ℝ) * (((5 : ℕ).factorial : ℝ) * (5 : ℝ))⁻¹) := by
      simpa using hb2
    norm_num [Nat.factorial] at hb1 hb2'
    linarith
  have hsinh_deriv : HasDerivAt Complex.sinh 1 0 := by
    simpa using Complex.hasDerivAt_sinh 0
  have hsinh_lim : Tendsto (fun δ : ℂ ↦ Complex.sinh δ / δ) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 1) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hsinh_deriv
    convert hs using 1
    ext δ
    simp [slope_def_field]
  have hratio_lim : Tendsto (fun Δ : ℂ ↦ Complex.sinh (Δ / (beta μ : ℂ)) / (Δ / (beta μ : ℂ)))
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 1) := by
    have ht : Tendsto (fun Δ : ℂ ↦ Δ / (beta μ : ℂ))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun Δ : ℂ ↦ Δ / (beta μ : ℂ)) (nhds (0 : ℂ)) (nhds 0) := by
          simpa using (Filter.tendsto_id (x := nhds (0 : ℂ))).div_const (beta μ : ℂ)
        exact h0.mono_left inf_le_left
      · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hΔ ⊢
        exact div_ne_zero hΔ hb
    exact hsinh_lim.comp ht
  have hlower : ∀ᶠ Δ in nhds (0 : ℂ),
      (1 / 2 : ℝ) * (‖Δ‖ / ‖(beta μ : ℂ)‖) ≤ ‖Complex.sinh (Δ / (beta μ : ℂ))‖ := by
    have hev := Metric.tendsto_nhds.mp hratio_lim (1 / 2 : ℝ) (by norm_num)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with Δ hΔ
    by_cases hΔ0 : Δ = 0
    · simp [hΔ0]
    · have hmem : Δ ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := hΔ0
      have hdist := hΔ hmem
      rw [Complex.dist_eq] at hdist
      have htri : (1 : ℝ) - ‖Complex.sinh (Δ / (beta μ : ℂ)) / (Δ / (beta μ : ℂ)) - 1‖ ≤
          ‖Complex.sinh (Δ / (beta μ : ℂ)) / (Δ / (beta μ : ℂ))‖ := by
        have := norm_sub_norm_le 1 (Complex.sinh (Δ / (beta μ : ℂ)) / (Δ / (beta μ : ℂ)))
        rw [norm_one, norm_sub_rev] at this
        linarith
      rw [norm_div, norm_div] at htri
      have hden_pos : 0 < ‖Δ‖ / ‖(beta μ : ℂ)‖ :=
        div_pos (norm_pos_iff.mpr hΔ0) (norm_pos_iff.mpr hb)
      have hge : (1 / 2 : ℝ) ≤
          ‖Complex.sinh (Δ / (beta μ : ℂ))‖ / (‖Δ‖ / ‖(beta μ : ℂ)‖) := by linarith
      exact (le_div_iff₀ hden_pos).mp hge
  have hsmall_delta : ∀ᶠ Δ in nhds (0 : ℂ), ‖Δ / (beta μ : ℂ)‖ < 1 := by
    have hcont : Continuous (fun Δ : ℂ ↦ ‖Δ / (beta μ : ℂ)‖) :=
      (continuous_id.div_const _).norm
    have h0 : ‖(0 : ℂ) / (beta μ : ℂ)‖ < 1 := by simp
    exact (hcont.tendsto 0).eventually (gt_mem_nhds h0)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * ‖(beta μ : ℂ)‖ ^ 2 * ‖(Real.sqrt 2 : ℂ)‖ *
      (((7 / 6 : ℝ) * (1 / 100 : ℝ) + 1 / 36) / ‖(beta μ : ℂ)‖ ^ 5), ?_⟩
  filter_upwards [hlower, hsmall_delta] with Δ hlowΔ hsmΔ
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, q0C_at_singularity_add hμ]
    simp
  · rw [q0C_at_singularity_add hμ]
    set δ : ℂ := Δ / (beta μ : ℂ)
    set R : ℂ := Complex.sinh δ - (δ + δ ^ 3 / 6)
    have hβ_pos : 0 < ‖(beta μ : ℂ)‖ := norm_pos_iff.mpr hb
    have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ0
    have hsinh_ne : Complex.sinh δ ≠ 0 := by
      intro hs0
      rw [hs0, norm_zero] at hlowΔ
      have : 0 < (1 / 2 : ℝ) * (‖Δ‖ / ‖(beta μ : ℂ)‖) :=
        mul_pos (by norm_num) (div_pos hΔ_pos hβ_pos)
      linarith
    have hsinh_ne' : Complex.sinh (Δ / (beta μ : ℂ)) ≠ 0 := hsinh_ne
    have hident : -(Complex.I * (Real.sqrt 2 : ℂ)) / Complex.sinh δ -
        (-(Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)) / Δ +
          (Complex.I * Δ) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ))) =
        Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) * ((1 - δ ^ 2 / 6) * R - δ ^ 5 / 36) /
          (Δ * Complex.sinh δ) := by
      dsimp [δ, R]
      field_simp
      rw [hrt2_sq]
      ring
    rw [hident, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hR_bound : ‖R‖ ≤ (1 / 100 : ℝ) * ‖δ‖ ^ 5 := hsinh_bound δ hsmΔ.le
    have hpoly_bound :
        ‖(1 - δ ^ 2 / 6) * R - δ ^ 5 / 36‖ ≤
          ((7 / 6 : ℝ) * (1 / 100 : ℝ) + 1 / 36) * ‖δ‖ ^ 5 := by
      have h1 : ‖1 - δ ^ 2 / 6‖ ≤ 7 / 6 := by
        calc
          ‖1 - δ ^ 2 / 6‖ ≤ ‖(1 : ℂ)‖ + ‖δ ^ 2 / 6‖ := norm_sub_le _ _
          _ = 1 + ‖δ‖ ^ 2 / 6 := by simp [norm_pow]
          _ ≤ 1 + 1 ^ 2 / 6 := by gcongr
          _ = 7 / 6 := by norm_num
      have h2 : ‖δ ^ 5 / 36‖ = (1 / 36 : ℝ) * ‖δ‖ ^ 5 := by
        rw [norm_div, norm_pow]
        norm_num
        ring
      calc
        ‖(1 - δ ^ 2 / 6) * R - δ ^ 5 / 36‖ ≤ ‖(1 - δ ^ 2 / 6) * R‖ + ‖δ ^ 5 / 36‖ := norm_sub_le _ _
        _ = ‖1 - δ ^ 2 / 6‖ * ‖R‖ + (1 / 36 : ℝ) * ‖δ‖ ^ 5 := by rw [norm_mul, h2]
        _ ≤ (7 / 6 : ℝ) * ((1 / 100 : ℝ) * ‖δ‖ ^ 5) + (1 / 36 : ℝ) * ‖δ‖ ^ 5 := by gcongr
        _ = ((7 / 6 : ℝ) * (1 / 100 : ℝ) + 1 / 36) * ‖δ‖ ^ 5 := by ring
    have hδ_norm : ‖δ‖ ^ 5 = ‖Δ‖ ^ 5 / ‖(beta μ : ℂ)‖ ^ 5 := by
      dsimp [δ]
      rw [norm_div, div_pow]
    have hden_bound : (1 / 2 : ℝ) * (‖Δ‖ ^ 2 / ‖(beta μ : ℂ)‖) ≤ ‖Δ‖ * ‖Complex.sinh δ‖ := by
      calc
        (1 / 2 : ℝ) * (‖Δ‖ ^ 2 / ‖(beta μ : ℂ)‖) =
            ‖Δ‖ * ((1 / 2 : ℝ) * (‖Δ‖ / ‖(beta μ : ℂ)‖)) := by ring
        _ ≤ ‖Δ‖ * ‖Complex.sinh δ‖ := mul_le_mul_of_nonneg_left hlowΔ (norm_nonneg Δ)
    have hden_pos : 0 < (1 / 2 : ℝ) * (‖Δ‖ ^ 2 / ‖(beta μ : ℂ)‖) := by positivity
    have hnum_le : ‖(Real.sqrt 2 : ℂ)‖ * ‖(beta μ : ℂ)‖ * ‖(1 - δ ^ 2 / 6) * R - δ ^ 5 / 36‖ ≤
        ‖(Real.sqrt 2 : ℂ)‖ * ‖(beta μ : ℂ)‖ *
          (((7 / 6 : ℝ) * (1 / 100 : ℝ) + 1 / 36) * (‖Δ‖ ^ 5 / ‖(beta μ : ℂ)‖ ^ 5)) := by
      gcongr
      rwa [← hδ_norm]
    calc
      ‖(Real.sqrt 2 : ℂ)‖ * ‖(beta μ : ℂ)‖ * ‖(1 - δ ^ 2 / 6) * R - δ ^ 5 / 36‖ /
          (‖Δ‖ * ‖Complex.sinh δ‖) ≤
        ‖(Real.sqrt 2 : ℂ)‖ * ‖(beta μ : ℂ)‖ *
            (((7 / 6 : ℝ) * (1 / 100 : ℝ) + 1 / 36) * (‖Δ‖ ^ 5 / ‖(beta μ : ℂ)‖ ^ 5)) /
          ((1 / 2 : ℝ) * (‖Δ‖ ^ 2 / ‖(beta μ : ℂ)‖)) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_bound
      _ = 2 * ‖(beta μ : ℂ)‖ ^ 2 * ‖(Real.sqrt 2 : ℂ)‖ *
          (((7 / 6 : ℝ) * (1 / 100 : ℝ) + 1 / 36) / ‖(beta μ : ℂ)‖ ^ 5) * ‖Δ ^ 3‖ := by
        rw [norm_pow]
        field_simp

/-- Exact hyperbolic sine representation of `q₀(z_s + Δ)` around any complex singularity
`z_s = z₀ ± β (π i / 2 + k π i)` (`\eqref{e:zsnnn}`, line 221). -/
theorem q0C_at_singularity_add_all {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) (sgn : Bool) (k : ℤ)
    (Δ : ℂ) :
    q0C μ z0 (singularityPoint μ z0 sgn k + Δ) =
      ((if sgn then 1 else -1) * (-1 : ℂ) ^ k) *
        q0C μ z0 (singularityPoint μ z0 true 0 + Δ) := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  let σ : ℂ := (if sgn then 1 else -1) * (-1 : ℂ) ^ k
  have hσ_sq : σ ^ 2 = 1 := by
    have hs : (if sgn then (1 : ℂ) else -1) ^ 2 = 1 := by cases sgn <;> norm_num
    have hk : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
      rw [sq, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]
    dsimp [σ]
    rw [mul_pow, hs, hk, one_mul]
  have hσ_inv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by linear_combination hσ_sq)
  have harg : (singularityPoint μ z0 sgn k + Δ - (z0 : ℂ)) / (beta μ : ℂ) =
      (if sgn then 1 else -1) * ((Real.pi : ℂ) * Complex.I / 2 +
        (k : ℂ) * (Real.pi : ℂ) * Complex.I) + Δ / (beta μ : ℂ) := by
    simp only [singularityPoint_def]
    field_simp
    ring
  have hcosh_base : Complex.cosh ((Real.pi : ℂ) * Complex.I / 2 +
      (k : ℂ) * (Real.pi : ℂ) * Complex.I) = 0 := by
    rw [show (Real.pi : ℂ) * Complex.I / 2 + (k : ℂ) * (Real.pi : ℂ) * Complex.I =
        ((Real.pi / 2 + (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.sin_eq_zero_iff.mpr ⟨k, rfl⟩]
    simp
  have hsinh_base : Complex.sinh ((Real.pi : ℂ) * Complex.I / 2 +
      (k : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ k * Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I / 2 + (k : ℂ) * (Real.pi : ℂ) * Complex.I =
        ((Real.pi / 2 + (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_add, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.cos_int_mul_pi]
    simp [Complex.ofReal_zpow]
  have hcosh_all :
      Complex.cosh ((singularityPoint μ z0 sgn k + Δ - (z0 : ℂ)) / (beta μ : ℂ)) =
        σ * Complex.cosh ((singularityPoint μ z0 true 0 + Δ - (z0 : ℂ)) / (beta μ : ℂ)) := by
    rw [harg, Complex.cosh_add]
    have harg0 : (singularityPoint μ z0 true 0 + Δ - (z0 : ℂ)) / (beta μ : ℂ) =
        Δ / (beta μ : ℂ) + Complex.I * (Real.pi : ℂ) / 2 := by
      simp only [singularityPoint_def, ↓reduceIte, one_mul, Int.cast_zero, zero_mul, add_zero]
      field_simp
      ring
    rw [harg0, Complex.cosh_add_I_mul_pi_div_two]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Complex.cosh_neg,
        Complex.sinh_neg, hcosh_base, hsinh_base, zero_mul, zero_add, σ]
      ring
    · simp only [↓reduceIte, one_mul, hcosh_base, hsinh_base, zero_mul, zero_add, σ]
      ring
  simp only [q0C_def, Complex.sech_def, hcosh_all, mul_inv, hσ_inv]
  ring

/-- Two-term local Laurent expansion of `q₀(z)` near any complex singularity
`z_s = z₀ ± β (π i / 2 + k π i)` (`\eqref{e:zsnnn}`, line 221):
`q₀(z_s + Δ) = ± (-1)^k (-i β √2 / Δ + i Δ / (3 β √2)) + O(Δ³)` as `Δ → 0`. -/
theorem q0C_laurent_near_singularity_all {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) (sgn : Bool) (k : ℤ) :
    (fun Δ : ℂ ↦ q0C μ z0 (singularityPoint μ z0 sgn k + Δ) -
      ((if sgn then 1 else -1) * (-1 : ℂ) ^ k) *
        (-(Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)) / Δ +
          (Complex.I * Δ) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)))) =O[nhds 0]
      fun Δ : ℂ ↦ Δ ^ 3 := by
  let σ : ℂ := (if sgn then 1 else -1) * (-1 : ℂ) ^ k
  have hbase := (q0C_laurent_near_singularity hμ z0).const_mul_left σ
  convert hbase using 1
  ext Δ
  rw [q0C_at_singularity_add_all hμ z0 sgn k Δ]
  dsimp [σ]
  ring

end

end Papers.arxiv_2506_21120
